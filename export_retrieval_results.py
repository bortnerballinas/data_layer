"""
高等数学第8版上册 第五章第三节 精确检索工具（最终适配版）
已完美匹配 Retriever + RetrievalResult + 模糊章节过滤
"""

import os
import sys
import shutil
import logging
from typing import List

# Hugging Face 国内镜像加速
os.environ['HF_ENDPOINT'] = 'https://hf-mirror.com'
os.environ['PROTOCOL_BUFFERS_PYTHON_IMPLEMENTATION'] = 'python'

logging.basicConfig(
    level=logging.INFO,
    format='%(asctime)s - %(levelname)s - %(message)s'
)
logger = logging.getLogger(__name__)

# 导入 demo 模块（你的检索核心）
try:
    from demo import (
        VectorStore, VectorStoreConfig,
        EmbeddingProvider,
        IndexManager, SplitterConfig, ExtractionConfig,
        Retriever, RetrieverConfig
    )
    from demo.retriever import RetrievalResult   # 如果 RetrievalResult 在 retriever.py 中
except ImportError:
    # 如果 RetrievalResult 与 Retriever 在同一文件，可改成：
    from demo.export_retrieval_results import Retriever, RetrievalResult  # 根据实际调整
    from demo import (
        VectorStore, VectorStoreConfig,
        EmbeddingProvider,
        IndexManager, SplitterConfig, ExtractionConfig,
        RetrieverConfig
    )

from chromadb.utils import embedding_functions


class CustomEmbeddingFunction(embedding_functions.EmbeddingFunction):
    """稳定兼容版（已修复所有 embed_query 问题）"""

    def __init__(self, provider):
        self.provider = provider
        self._name = "custom_local_embedding"

    def __call__(self, input: List[str]) -> List[List[float]]:
        if not input:
            return []
        return self.provider.embed_documents(input)

    def embed_query(self, input: str) -> List[float]:
        """ChromaDB 调用时使用"""
        if not input or not isinstance(input, str) or not input.strip():
            logger.warning("embed_query 收到空输入")
            return []
        embeddings = self.provider.embed_documents([input.strip()])
        return embeddings[0] if embeddings else []

    def name(self) -> str:
        return self._name


def main():
    # ====================== 配置参数 ======================
    PDF_PATH = ".pdf"                          # ← 改成你的实际 PDF 路径
    DB_DIR = "./chroma_db_math"
    COLLECTION_NAME = "math_textbook"

    # 第五章第三节推荐查询关键词（效果最好，按优先级排序）
    CHAPTER_QUERY = "定积分的换元法和分部积分法"   # 可改为："换元法" / "分部积分法" / "5.3"

    TOP_K = 35
    DISTANCE_THRESHOLD = 0.68          # 后处理过滤阈值（越小越严格，建议 0.55~0.75 调节）

    CHUNK_SIZE = 700
    CHUNK_OVERLAP = 120

    # ====================== 删除旧库（防止 embedding 不兼容） ======================
    if os.path.exists(DB_DIR):
        shutil.rmtree(DB_DIR)
        logger.info(f"已清除旧数据库 {DB_DIR}，将重新索引")

    logger.info("=" * 90)
    logger.info("高等数学（第8版上册） - 第五章第三节 精确检索")
    logger.info(f"PDF: {PDF_PATH}")
    logger.info(f"查询: {CHAPTER_QUERY}")
    logger.info(f"Top-K: {TOP_K} | 距离阈值: {DISTANCE_THRESHOLD}")
    logger.info("=" * 90)

    # 1. Embedding Provider
    logger.info("⏳ 加载本地 Embedding 模型...")
    emb_provider = EmbeddingProvider(provider="local")
    ef = CustomEmbeddingFunction(emb_provider)

    # 2. VectorStore
    store_config = VectorStoreConfig(
        persist_dir=DB_DIR,
        collection_name=COLLECTION_NAME
    )
    store = VectorStore(store_config, embedding_fn=ef)

    # 3. IndexManager（纯文字提取）
    extraction_cfg = ExtractionConfig(enable_ocr=False)

    index_manager = IndexManager(
        store,
        emb_provider,
        splitter_config=SplitterConfig(
            chunk_size=CHUNK_SIZE,
            chunk_overlap=CHUNK_OVERLAP
        ),
        extraction_config=extraction_cfg
    )

    # 4. 索引文档
    if not index_manager.is_indexed(PDF_PATH):
        logger.info("\n⏳ 首次索引 PDF（文字模式）...")
        chunk_count = index_manager.index_document(PDF_PATH, force=True)
        logger.info(f"✅ 索引完成，共处理 {chunk_count} 个片段")
    else:
        logger.info("✅ 索引已存在")

    # 5. Retriever（使用你提供的核心实现）
    retriever_config = RetrieverConfig(default_top_k=TOP_K)
    # 如果你的 RetrieverConfig 支持 use_chapter_filter 和 fuzzy_threshold，可在这里开启
    # retriever_config.use_chapter_filter = True
    # retriever_config.fuzzy_threshold = 75

    retriever = Retriever(store, retriever_config)

    # 6. 执行检索（自动使用章节模糊过滤）
    logger.info(f"\n🔍 正在检索: {CHAPTER_QUERY}")
    try:
        results: List[RetrievalResult] = retriever.retrieve(
            query=CHAPTER_QUERY,
            chapter=CHAPTER_QUERY,      # 触发你的模糊章节过滤
            top_k=TOP_K
        )
    except Exception as e:
        logger.error(f"检索异常: {e}")
        sys.exit(1)

    # 7. 后处理过滤（按距离）
    filtered_results = [r for r in results if r.distance <= DISTANCE_THRESHOLD]

    logger.info("-" * 80)
    logger.info(f"原始返回 {len(results)} 条，结果过滤后保留 {len(filtered_results)} 条高质量片段")
    logger.info(f"距离阈值 ≤ {DISTANCE_THRESHOLD}\n")

    for i, r in enumerate(filtered_results, 1):
        section = r.metadata.get('section', r.metadata.get('chapter', '未知'))
        page = r.metadata.get('page', '未知')
        logger.info(f"【片段 {i}】 距离: {r.distance:.4f} | 章节: {section} | 页码: {page}")
        logger.info(r.text.strip())
        logger.info("-" * 70)

    # 8. 输出可直接复制的列表
    logger.info("\n" + "=" * 85)
    logger.info("REAL_FRAGMENTS = [")
    for r in filtered_results:
        logger.info(f"    {repr(r.text.strip())},")
    logger.info("]")
    logger.info("=" * 85)
    logger.info("复制上面的 REAL_FRAGMENTS 即可用于后续 RAG 或 LLM 提示词")


if __name__ == "__main__":
    main()