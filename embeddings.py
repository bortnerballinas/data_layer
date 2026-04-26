"""
Embedding 提供者模块
- 支持本地 sentence-transformers、OpenAI、阿里 GTE
- 自动文本长度截断（防止 API 拒绝）
- 基于文档 MD5 的本地缓存
- 批量处理与进度显示
"""
import os
import hashlib
import pickle
import logging
from typing import List, Callable, Optional

from tqdm import tqdm
from .exceptions import EmbeddingError,ConfigurationError

logger = logging.getLogger(__name__)

def file_md5(path: str) -> str:
    """计算文件 MD5，用于增量索引判断"""
    hasher = hashlib.md5()
    with open(path, 'rb') as f:
        for chunk in iter(lambda: f.read(65536), b''):
            hasher.update(chunk)
    return hasher.hexdigest()


class EmbeddingProvider:
    """
    统一 Embedding 提供者，支持多后端切换与本地缓存

    使用示例：
        provider = EmbeddingProvider(provider="local", model_name="paraphrase-multilingual-MiniLM-L12-v2")
        vectors = provider.embed_documents(["文本1", "文本2"], doc_identifier="doc_md5")
    """

    def __init__(
        self,
        provider: str = "local",
        model_name: str = None,
        api_key: str = None,
        cache_dir: str = "./embedding_cache"
    ):
        self.provider = provider.lower()
        self.model_name = model_name or "paraphrase-multilingual-MiniLM-L12-v2"
        self.api_key = api_key
        self.cache_dir = cache_dir
        os.makedirs(cache_dir, exist_ok=True)
        self._func = self._build_func()

    def _build_func(self) -> Callable[[List[str]], List[List[float]]]:
        """构建实际的 embedding 函数"""
        if self.provider == "local":
            from sentence_transformers import SentenceTransformer
            model = SentenceTransformer(self.model_name)
            return lambda texts: model.encode(texts, normalize_embeddings=True).tolist()

        elif self.provider == "openai":
            import openai
            openai.api_key = self.api_key
            def embed_openai(texts):
                resp = openai.Embedding.create(model="text-embedding-ada-002", input=texts)
                return [d['embedding'] for d in resp['data']]
            return embed_openai

        elif self.provider == "gte":
            from modelscope.pipelines import pipeline
            nlp = pipeline('feature-extraction', model='damo/nlp_gte_base_zh')
            return lambda texts: [list(map(float, v)) for v in nlp(texts)]

        else:
            raise ConfigurationError(f"未知 Embedding 提供者: {self.provider}")

    def _get_max_input_length(self) -> int:
        """获取各后端的安全输入长度（字符数估算）"""
        if self.provider == "openai":
            return 8000   # ada-002 token 限制约 8191，保守取 8000 字符
        elif self.provider == "gte":
            return 512
        else:  # local
            return 512

    def embed_documents(
        self,
        texts: List[str],
        doc_identifier: Optional[str] = None,
        batch_size: int = 16
    ) -> List[List[float]]:
        """
        批量向量化，支持基于 doc_identifier 的本地缓存

        Args:
            texts: 文本列表
            doc_identifier: 文档唯一标识（如 MD5），用于缓存文件命名
            batch_size: 批处理大小
        """
        # 安全截断
        max_len = self._get_max_input_length()
        truncated = [t[:max_len] for t in texts]

        # 尝试加载缓存
        if doc_identifier:
            cache_file = os.path.join(self.cache_dir, f"{doc_identifier}_{self.provider}_{self.model_name}.pkl")
            if os.path.exists(cache_file):
                logger.info(f"加载 Embedding 缓存: {cache_file}")
                with open(cache_file, 'rb') as f:
                    cached = pickle.load(f)
                    if len(cached) == len(texts):
                        return cached

        results = []
        for i in tqdm(range(0, len(truncated), batch_size), desc="Embedding"):
            batch = truncated[i:i+batch_size]
            try:
                results.extend(self._func(batch))
            except Exception as e:
                logger.error(f"Embedding 失败: {e}", exc_info=True)
                raise EmbeddingError(f"Embedding 失败: {e}") from e

        # 保存缓存
        if doc_identifier:
            with open(cache_file, 'wb') as f:
                pickle.dump(results, f)
            logger.debug(f"Embedding 缓存已保存: {cache_file}")

        return results

    def embed_query(self, text: str) -> List[float]:
        """单条查询向量化（自动截断）"""
        max_len = self._get_max_input_length()
        truncated = text[:max_len]
        return self._func([truncated])[0]