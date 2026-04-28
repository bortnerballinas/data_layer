"""
检索高等数学第8版上册 第五章第三节
支持图片型 PDF 自动 OCR 识别
"""
import os
os.environ['PROTOCOL_BUFFERS_PYTHON_IMPLEMENTATION'] = 'python'
import sys
import logging
# 设置 Hugging Face 镜像（必须）
os.environ['HF_ENDPOINT'] = 'https://hf-mirror.com'

# 配置日志
logging.basicConfig(level=logging.INFO, format='%(asctime)s - %(levelname)s - %(message)s')

# 导入数据底座模块
from demo import (
    VectorStore, VectorStoreConfig,
    EmbeddingProvider,
    IndexManager, SplitterConfig, ExtractionConfig,
    Retriever, RetrieverConfig
)

# Chroma embedding function 适配
from chromadb.utils import embedding_functions


class CustomEmbeddingFunction(embedding_functions.EmbeddingFunction):
    def __init__(self, provider):
        self.provider = provider

    def __call__(self, input):
        return self.provider.embed_documents(input)


def main():
    # ====== 配置参数 ======
    pdf_path = ".pdf"  # 修改为你的实际路径
    chapter_name = ""        # 或 "5.3" 等教材中的实际标题
    top_k = 50                           # 返回片段数

    # 检查文件是否存在
    if not os.path.exists(pdf_path):
        print(f"❌ 错误：找不到 PDF 文件 '{pdf_path}'")
        print("请将 PDF 放在当前目录下，或修改 pdf_path 为正确的绝对路径。")
        sys.exit(1)

    print("=" * 60)
    print(f"检索文档: {pdf_path}")
    print(f"目标章节: {chapter_name}")
    print("=" * 60)

    # 1. 初始化 Embedding 提供者（使用本地模型，无需联网）
    print("\n⏳ 加载 Embedding 模型...")
    emb_provider = EmbeddingProvider(provider="local")
    ef = CustomEmbeddingFunction(emb_provider)

    # 2. 初始化向量库（数据保存在本地 chroma_db_math 目录）
    store_config = VectorStoreConfig(
        persist_dir="./chroma_db_math",
        collection_name="math_textbook"
    )
    store = VectorStore(store_config, embedding_fn=ef)

    # 3. 创建索引管理器 —— 重点：启用 OCR 以处理扫描件
    extraction_cfg = ExtractionConfig(
        enable_ocr=False,                # 启用 OCR
        ocr_lang="ch",                  # 中文识别
        ocr_use_gpu=False,              # CPU 模式，有 NVIDIA 显卡可改为 True
        ocr_resolution=150,             # 渲染分辨率，可适当降低（如 100）提速
        force_ocr_for_empty_pages=True  # 空页强制 OCR
    )

    index_manager = IndexManager(
        store,
        emb_provider,
        splitter_config=SplitterConfig(chunk_size=800),
        extraction_config=extraction_cfg
    )

    # 4. 索引 PDF（如果尚未索引则自动索引，否则跳过）
    if not index_manager.is_indexed(pdf_path):
        print("\n⏳ 首次运行，正  在解析 PDF 并建立向量索引...")
        print("   （图片型 PDF 将进行 OCR 识别，442 页可能需要 15-30 分钟，请耐心等待）")
        chunk_count = index_manager.index_document(pdf_path, force=True)
        print(f"✅ 索引完成，共 {chunk_count} 个片段\n")
    else:
        print("✅ 索引已存在，直接检索\n")

    # 5. 检索
    retriever = Retriever(store, RetrieverConfig(default_top_k=top_k))
    results = retriever.retrieve(chapter_name, chapter=chapter_name)

    # 6. 打印结果
    print("-" * 50)
    print(f"检索到 {len(results)} 个相关片段：\n")
    for i, r in enumerate(results, 1):
        print(f"【片段 {i}】 相似度距离: {r.distance:.4f}  章节标签: {r.metadata.get('section', '未知')}")
        print(r.text)
        print("-" * 50)

    # 7. 输出可复制列表（新增）
    print("\n" + "=" * 50)
    print("=" * 50)
    print("REAL_FRAGMENTS = [")
    for r in results:
        print(f"    {repr(r.text)},")
    print("]")
if __name__ == "__main__":
   main()
