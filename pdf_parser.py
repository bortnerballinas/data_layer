"""
PDF 解析模块（增强版）
- 使用 pdfplumber 提取文本
- 支持 OCR 降级处理扫描件
- 上下文管理器确保资源释放
- 异常分级与链式追踪
- **新增：OCR 渲染保护，动态分辨率避免卡死**
"""

import os
import logging
from typing import List, Iterator, Optional, Union, Dict,  Tuple, TypedDict

import pdfplumber
from pdfplumber.page import Page
from pdfplumber.pdf import PDF

from .exceptions import *
from .config import ExtractionConfig
from .ocr_helper import OCRHelper

logger = logging.getLogger(__name__)


class PageData(TypedDict):
    page: int
    text: str


class PDFExtractor:
    """
    PDF 文本提取器，支持 OCR 降级
    推荐使用上下文管理器：
        with PDFExtractor("file.pdf") as ext:
            text = ext.extract_text()
    """

    def __init__(self, pdf_path: str):
        self.pdf_path = pdf_path
        self._pdf: Optional[PDF] = None
        self._total_pages: Optional[int] = None
        self._closed: bool = False

    def __repr__(self) -> str:
        status = "closed" if self._closed else "open"
        return f"<PDFExtractor path={os.path.basename(self.pdf_path)!r} status={status}>"

    def _open_pdf(self) -> PDF:
        if self._pdf is not None:
            return self._pdf
        if not os.path.exists(self.pdf_path):
            raise FileNotFoundError(f"PDF 文件不存在: {self.pdf_path}")
        if not os.access(self.pdf_path, os.R_OK):
            raise PermissionError(f"无读取权限: {self.pdf_path}")
        if not self.pdf_path.lower().endswith('.pdf'):
            raise ValueError(f"文件扩展名不是 .pdf: {self.pdf_path}")

        try:
            self._pdf = pdfplumber.open(self.pdf_path)
            _ = len(self._pdf.pages)
        except pdfplumber.pdf.PasswordRequired as e:
            raise EncryptedPDFError(f"PDF 已加密: {self.pdf_path}") from e
        except Exception as e:
            raise DamagedPDFError(f"PDF 可能已损坏: {self.pdf_path}") from e

        self._total_pages = len(self._pdf.pages)
        return self._pdf

    @property
    def pdf(self) -> PDF:
        if self._closed:
            raise PDFExtractionError("PDFExtractor 已关闭，无法再访问")
        return self._open_pdf()

    @property
    def total_pages(self) -> int:
        if self._total_pages is None:
            self._open_pdf()
        return self._total_pages

    def close(self) -> None:
        if self._closed:
            return
        if self._pdf is not None:
            try:
                self._pdf.close()
                logger.debug(f"PDF 文件已关闭: {os.path.basename(self.pdf_path)}")
            except Exception as e:
                logger.warning(f"关闭 PDF 文件时出错: {e}")
            finally:
                self._pdf = None
                self._total_pages = None
        self._closed = True

    def __enter__(self) -> "PDFExtractor":
        self._open_pdf()
        return self

    def __exit__(self, exc_type, exc_val, exc_tb):
        self.close()

    def is_likely_image_based(self, config: ExtractionConfig) -> bool:
        """检测 PDF 是否为图片型（扫描件）"""
        sample = min(config.image_sample_pages, self.total_pages)
        if sample == 0:
            return False

        text_chars = 0
        image_pages = 0

        for i in range(sample):
            page = self.pdf.pages[i]
            try:
                text = page.extract_text() or ""
                text_chars += len(text.strip())
                if hasattr(page, 'images') and page.images:
                    image_pages += 1
            except Exception:
                continue

        image_ratio = image_pages / sample
        avg_text_len = text_chars / sample
        return image_ratio > config.image_ratio_threshold and avg_text_len < config.avg_text_threshold

    def _extract_page_text_direct(self, page: Page, page_num: int, config: ExtractionConfig) -> Optional[str]:
        """直接从 PDF 提取文本"""
        try:
            text = page.extract_text()
            if text:
                text = text.strip()
                return text if len(text) >= config.min_text_length else None
            return None
        except Exception as e:
            if config.skip_bad_pages:
                logger.warning(f"第 {page_num} 页解析失败，已跳过: {e}")
                return None
            raise PageExtractionError(f"第 {page_num} 页解析失败") from e

    def _page_has_images(self, page: Page) -> bool:
        """判断页面是否包含图像对象"""
        try:
            return hasattr(page, 'images') and bool(page.images)
        except Exception:
            return False

    def _ocr_page_safe(self, page: Page, page_num: int, config: ExtractionConfig) -> Optional[str]:
        """
        安全的 OCR 调用，捕获渲染异常并记录，防止单页卡死导致整个流程中断。
        """
        try:
            ocr_text = OCRHelper.ocr_page(page, config)
            return ocr_text.strip() if ocr_text else None
        except KeyboardInterrupt:
            # 用户手动中断，直接抛出
            raise
        except Exception as e:
            logger.warning(f"第 {page_num} 页 OCR 渲染失败，已跳过。错误: {e}")
            return None

    def _extract_page_text_with_fallback(
        self, page: Page, page_num: int, config: ExtractionConfig
    ) -> Optional[str]:
        """提取单页文本，若为空且配置允许，则尝试 OCR"""
        text = self._extract_page_text_direct(page, page_num, config)
        if text and len(text) >= config.min_text_length:
            return text

        if config.enable_ocr:
            if config.force_ocr_for_empty_pages or self._page_has_images(page):
                logger.debug(f"第 {page_num} 页尝试 OCR 降级")
                ocr_text = self._ocr_page_safe(page, page_num, config)
                if ocr_text and len(ocr_text) >= config.min_text_length:
                    return ocr_text
        return None

    @staticmethod
    def _normalize_config(cfg: Optional[Union[ExtractionConfig, Dict]]) -> ExtractionConfig:
        if isinstance(cfg, dict):
            return ExtractionConfig.from_dict(cfg)
        return cfg or ExtractionConfig()

    def extract_text(self, config: Optional[Union[ExtractionConfig, Dict]] = None) -> str:
        """提取全部文本（自动 OCR 降级）"""
        cfg = self._normalize_config(config)
        parts = []
        failed_pages = []

        for page_num, page in enumerate(self.pdf.pages, start=1):
            text = self._extract_page_text_with_fallback(page, page_num, cfg)
            if text:
                parts.append(text)
            else:
                failed_pages.append(page_num)

        if failed_pages:
            if len(failed_pages) > 20:
                logger.warning(f"以下页面提取/OCR 失败: {failed_pages[:20]}... (共{len(failed_pages)}页)")
            else:
                logger.warning(f"以下页面提取/OCR 失败: {failed_pages}")

        if self.is_likely_image_based(cfg) and not cfg.enable_ocr:
            logger.warning("PDF 可能为图片型扫描件，建议启用 OCR (enable_ocr=True)")

        logger.info(f"PDF 提取完成: {len(parts)}/{self.total_pages} 页有效")
        return "\n\n".join(parts)

    def extract_text_with_metadata(self, config=None) -> List[PageData]:
        """提取文本并保留页码元数据"""
        cfg = self._normalize_config(config)
        pages = []
        for page_num, page in enumerate(self.pdf.pages, start=1):
            text = self._extract_page_text_with_fallback(page, page_num, cfg)
            if text:
                pages.append({"page": page_num, "text": text})
        return pages

    def iter_pages(self, config=None) -> Iterator[Tuple[int, str]]:
        """生成器：逐页返回 (页码, 文本)"""
        cfg = self._normalize_config(config)
        for page_num, page in enumerate(self.pdf.pages, start=1):
            text = self._extract_page_text_with_fallback(page, page_num, cfg)
            if text:
                yield page_num, text