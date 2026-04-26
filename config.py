"""
防御式配置合并，带自动校验
"""

import os
from dataclasses import dataclass, field
from typing import Optional, Dict, Any
class ConfigurationError(ValueError):
    """配置参数错误"""
    pass

@dataclass
class ExtractionConfig:
    """PDF/文档提取配置"""
    skip_bad_pages: bool = True
    min_text_length: int = 10
    image_sample_pages: int = 5
    image_ratio_threshold: float = 0.6
    avg_text_threshold: int = 20

    # OCR 相关
    enable_ocr: bool = False
    ocr_lang: str = "ch"
    ocr_use_gpu: bool = False
    ocr_resolution: int = 150
    force_ocr_for_empty_pages: bool = True
    ocr_image_format: str = "PNG"
    ocr_jpeg_quality: Optional[int] = None

    def __post_init__(self):
        if self.min_text_length < 0:
            raise ConfigurationError(f"min_text_length 不能为负数: {self.min_text_length}")
        if self.image_sample_pages <= 0:
            raise ConfigurationError(f"image_sample_pages 必须为正数: {self.image_sample_pages}")
        if self.ocr_image_format.upper() not in ("PNG", "JPEG"):
            raise ConfigurationError(f"ocr_image_format 仅支持 PNG/JPEG，收到: {self.ocr_image_format}")
        if self.ocr_jpeg_quality is not None and not (1 <= self.ocr_jpeg_quality <= 100):
            raise ConfigurationError(f"ocr_jpeg_quality 必须在 1-100 之间")

    @classmethod
    def from_dict(cls, params: Optional[Dict[str, Any]]) -> "ExtractionConfig":
        if params is None:
            return cls()
        valid_keys = {f.name for f in cls.__dataclass_fields__.values()}
        filtered = {k: v for k, v in params.items() if k in valid_keys}
        return cls(**filtered)


@dataclass
class SplitterConfig:
    """分块配置"""
    chunk_size: int = 800
    chunk_overlap: int = 100
    language: str = "zh"
    section_pattern: str = r"(第[一二三四五六七八九十0-9]+[章节篇])|(Chapter\s+\d+)"

    def __post_init__(self):
        if self.chunk_size <= 0:
            raise ConfigurationError(f"chunk_size 必须为正数: {self.chunk_size}")
        if self.chunk_overlap >= self.chunk_size:
            raise ConfigurationError(
                f"chunk_overlap ({self.chunk_overlap}) 不能 >= chunk_size ({self.chunk_size})"
            )


@dataclass
class VectorStoreConfig:
    """向量库配置"""
    persist_dir: str = "./chroma_db"
    collection_name: str = "textbook_chunks"

    def __post_init__(self):
        if not self.collection_name or not self.collection_name.strip():
            raise ConfigurationError("collection_name 不能为空")
        os.makedirs(self.persist_dir, exist_ok=True)


@dataclass
class RetrieverConfig:
    """检索配置"""
    default_top_k: int = 3
    fuzzy_threshold: int = 60
    enable_rerank: bool = False
    use_chapter_filter: bool = True

    def __post_init__(self):
        if self.default_top_k <= 0:
            raise ConfigurationError(f"default_top_k 必须为正数: {self.default_top_k}")
        if not (0 <= self.fuzzy_threshold <= 100):
            raise ConfigurationError(f"fuzzy_threshold 必须在 0-100 之间")