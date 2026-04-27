"""
检索核心模块
- 支持模糊章节过滤（rapidfuzz）
- 返回包含距离和元数据的结构化结果
- 空库或检索无结果时自动降级 Mock
"""

import logging
from typing import List, Dict, Optional
from dataclasses import dataclass

from rapidfuzz import fuzz

from .vector_store import VectorStore
from .config import RetrieverConfig

logger = logging.getLogger(__name__)


@dataclass
class RetrievalResult:
    """检索结果结构"""
    text: str
    metadata: Dict
    distance: float


class Retriever:
    """
    检索器

    使用示例：
        store = VectorStore(...)
        retriever = Retriever(store)
        results = retriever.retrieve("勾股定理", chapter="第一章")
    """

    def __init__(self, vector_store: VectorStore, config: RetrieverConfig = None):
        self.store = vector_store
        self.config = config or RetrieverConfig()

    def retrieve(
        self,
        query: str,
        chapter: Optional[str] = None,
        top_k: Optional[int] = None
    ) -> List[RetrievalResult]:
        """
        检索相关片段

        Args:
            query: 查询文本
            chapter: 可选的章节过滤（支持模糊匹配）
            top_k: 返回数量，默认使用配置值

        Returns:
            RetrievalResult 列表
        """
        top_k = top_k or self.config.default_top_k

        # 空库降级
        if self.store.count() == 0:
            logger.warning("向量库为空，返回 Mock 数据")
            return self._mock_results(query, top_k)

        # 构建章节过滤条件（模糊匹配）
        where = None
        if self.config.use_chapter_filter and chapter:
            where = self._build_chapter_filter(chapter)

        # 执行检索
        result = self.store.query(query, top_k, where)

        items = []
        docs = result.get('documents', [[]])[0]
        metas = result.get('metadatas', [[]])[0]
        dists = result.get('distances', [[]])[0]

        for i in range(len(docs)):
            items.append(RetrievalResult(
                text=docs[i],
                metadata=metas[i],
                distance=dists[i]
            ))

        if not items:
            logger.warning(f"无检索结果，降级 Mock (query={query[:30]}...)")
            return self._mock_results(query, top_k)

        logger.info(f"检索成功，返回 {len(items)} 条结果")
        return items

    def _build_chapter_filter(self, chapter: str) -> Optional[Dict]:
        """构建基于章节的模糊过滤条件"""
        all_sections = self.store.get_all_sections()
        if not all_sections:
            return None

        matched = [
            s for s in all_sections
            if fuzz.partial_ratio(s, chapter) > self.config.fuzzy_threshold
        ]

        if matched:
            logger.debug(f"章节模糊匹配: {chapter} -> {matched[:3]}")
            return {"section": {"$in": matched}}
        return None

    @staticmethod
    def _mock_results(query: str, top_k: int) -> List[RetrievalResult]:
        """降级 Mock 数据"""
        mock_texts = [
            "第一章 勾股定理：直角三角形两条直角边的平方和等于斜边的平方。",
            "勾股定理的证明方法有多种，常见的有赵爽弦图证法。",
            "在实际应用中，勾股定理常用于计算直角三角形的未知边长。"
        ][:top_k]
        return [
            RetrievalResult(text=t, metadata={"source": "mock"}, distance=0.0)
            for t in mock_texts
        ]
