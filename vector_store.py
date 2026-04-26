"""
向量存储模块
- 基于 Chroma 实现持久化
- 线程安全的读写锁分离
- 支持原子 upsert（按 doc_path 删除后插入）
- 元数据自动清洗
"""

import uuid
import logging
import threading
from typing import List, Dict,  Optional
import chromadb
from chromadb.api.types import EmbeddingFunction

from .config import VectorStoreConfig

logger = logging.getLogger(__name__)


class VectorStore:
    """
    Chroma 向量存储封装，线程安全

    使用示例：
        store = VectorStore(VectorStoreConfig(persist_dir="./db"))
        store.upsert_chunks(chunks, {"doc_path": "math.pdf"})
    """

    def __init__(self, config: VectorStoreConfig = None, embedding_fn: Optional[EmbeddingFunction] = None):
        self.config = config or VectorStoreConfig()
        self.embedding_fn = embedding_fn
        self._client: Optional[chromadb.PersistentClient] = None
        self._collection: Optional[chromadb.Collection] = None
        self._write_lock = threading.Lock()
        self._read_lock = threading.RLock()
        logger.info(f"向量存储初始化: {self.config.persist_dir}/{self.config.collection_name}")

    @property
    def client(self) -> chromadb.PersistentClient:
        if self._client is None:
            self._client = chromadb.PersistentClient(path=self.config.persist_dir)
        return self._client

    @property
    def collection(self) -> chromadb.Collection:
        if self._collection is None:
            with self._write_lock:
                if self._collection is None:
                    self._collection = self.client.get_or_create_collection(
                        name=self.config.collection_name,
                        embedding_function=self.embedding_fn,
                        metadata={"hnsw:space": "cosine"}
                    )
        return self._collection

    @staticmethod
    def _sanitize_metadata(meta: Dict) -> Dict:
        """过滤掉 None 值和非基础类型，确保 Chroma 兼容"""
        allowed = (str, int, float, bool)
        return {k: v for k, v in meta.items() if v is not None and isinstance(v, allowed)}

    def add_chunks(self, chunks: List[Dict], source_info: Dict = None) -> None:
        """
        添加分块到向量库（追加模式）
        """
        if not chunks:
            return
        source_info = source_info or {}
        documents, metadatas, ids = [], [], []

        with self._write_lock:
            for chunk in chunks:
                text = chunk.get("text", "")
                if not text:
                    continue
                documents.append(text)

                meta = {k: v for k, v in chunk.items() if k != "text"}
                meta.update(source_info)
                metadatas.append(self._sanitize_metadata(meta))

                ids.append(f"{source_info.get('doc_md5', 'unknown')}_{uuid.uuid4().hex[:8]}")

            if documents:
                self.collection.add(documents=documents, metadatas=metadatas, ids=ids)
                logger.info(f"已添加 {len(documents)} 个片段到向量库")

    def upsert_chunks(self, chunks: List[Dict], source_info: Dict = None) -> None:
        """
        原子 upsert：先删除同一文档的旧分块，再插入新分块
        """
        source_info = source_info or {}
        doc_path = source_info.get("doc_path")
        if doc_path:
            with self._write_lock:
                self.collection.delete(where={"doc_path": doc_path})
                logger.debug(f"已删除旧分块: {doc_path}")
        self.add_chunks(chunks, source_info)

    def delete_by_filter(self, where: Dict) -> None:
        """按条件删除分块"""
        with self._write_lock:
            self.collection.delete(where=where)

    def query(self, query_text: str, top_k: int = 3, where: Dict = None) -> Dict:
        """语义检索"""
        with self._read_lock:
            return self.collection.query(
                query_texts=[query_text],
                n_results=top_k,
                where=where,
                include=["documents", "metadatas", "distances"]
            )

    def get_all_sections(self) -> List[str]:
        """获取库中所有章节名（用于模糊过滤）"""
        with self._read_lock:
            results = self.collection.get(include=["metadatas"])
            sections = set()
            for meta in results.get("metadatas", []):
                if meta and "section" in meta:
                    sections.add(meta["section"])
            return list(sections)

    def count(self) -> int:
        """返回当前集合中的分块数量"""
        with self._read_lock:
            return self.collection.count()

    def clear(self) -> None:
        """清空集合"""
        with self._write_lock:
            self.client.delete_collection(self.config.collection_name)
            self._collection = None
            logger.warning(f"集合 {self.config.collection_name} 已清空")