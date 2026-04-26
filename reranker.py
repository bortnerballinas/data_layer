"""
重排序模块（可选）
使用 FlagEmbedding 的 bge-reranker-base 进行二次精排
"""

import logging
from typing import List
from .retriever import RetrievalResult

logger = logging.getLogger(__name__)

_reranker = None


def _get_reranker():
    global _reranker
    if _reranker is None:
        try:
            from FlagEmbedding import FlagReranker
            _reranker = FlagReranker('BAAI/bge-reranker-base', use_fp16=True)
            logger.info("重排序模型加载完成")
        except ImportError as e:
            logger.warning("重排序模型未安装，将跳过重排")
            raise e
    return _reranker


def rerank(query: str, results: List[RetrievalResult], top_k: int) -> List[RetrievalResult]:
    """
    对检索结果进行重排序

    Args:
        query: 查询文本
        results: 初次检索结果
        top_k: 返回数量

    Returns:
        重排后的结果列表
    """
    if not results:
        return []

    try:
        model = _get_reranker()
    except ImportError:
        return results[:top_k]

    pairs = [[query, r.text] for r in results]
    scores = model.compute_score(pairs)

    sorted_results = [
        r for _, r in sorted(zip(scores, results), key=lambda x: x[0], reverse=True)
    ]
    return sorted_results[:top_k]