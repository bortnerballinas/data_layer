"""
增量索引管理器
- 基于文件 MD5 判断是否需要重新索引
- 自动解析文档、分块、向量化、存储
"""

import os
import logging

from .embeddings import EmbeddingProvider, file_md5
from .vector_store import VectorStore
from .document_parser import parse_document
from . import test_splitter
from .config import SplitterConfig, ExtractionConfig

logger = logging.getLogger(__name__)


class IndexManager:
    """
    增量索引管理器

    使用示例：
        store = VectorStore(...)
        emb_provider = EmbeddingProvider(...)
        manager = IndexManager(store, emb_provider)
        manager.index_document("math.pdf", force=False)
    """

    def __init__(
        self,
        vector_store: VectorStore,
        embedding_provider: EmbeddingProvider,
        splitter_config: SplitterConfig = None,
        extraction_config: ExtractionConfig = None
    ):
        self.store = vector_store
        self.emb_provider = embedding_provider
        self.splitter_config = splitter_config or SplitterConfig()
        self.extraction_config = extraction_config or ExtractionConfig()

    def is_indexed(self, doc_path: str) -> bool:
        """检查文档是否已被索引（基于 MD5）"""
        md5 = file_md5(doc_path)
        res = self.store.collection.get(where={"doc_md5": md5}, limit=1)
        return len(res['ids']) > 0

    def index_document(self, doc_path: str, force: bool = False) -> int:
        """
        索引单个文档

        Args:
            doc_path: 文档路径
            force: 是否强制重建索引

        Returns:
            索引的分块数量
        """
        doc_md5 = file_md5(doc_path)

        if not force and self.is_indexed(doc_path):
            logger.info(f"文档已索引，跳过: {os.path.basename(doc_path)}")
            return 0

        logger.info(f"开始索引文档: {os.path.basename(doc_path)}")

        # 1. 解析文本
        text = parse_document(doc_path, self.extraction_config)

        # 2. 分块
        chunks = test_splitter.split_text_into_chunks(text, self.splitter_config)

        # 3. 准备元数据
        source_info = {
            "doc_path": doc_path,
            "doc_name": os.path.basename(doc_path),
            "doc_md5": doc_md5
        }

        # 4. 原子 upsert
        self.store.upsert_chunks(chunks, source_info)

        logger.info(f"索引完成: {os.path.basename(doc_path)} ({len(chunks)} 个片段)")
        return len(chunks)