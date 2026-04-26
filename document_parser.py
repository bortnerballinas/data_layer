"""
统一文档解析入口
根据文件扩展名自动路由到对应解析器，返回清洗后的文本
"""

import os
import logging
from .pdf_parser import PDFExtractor, ExtractionConfig
from .docx_parser import extract_text_from_docx
from .exceptions import DocumentParseError

logger = logging.getLogger(__name__)


def parse_document(file_path: str, config: ExtractionConfig = None) -> str:
    """
    解析 PDF 或 Word 文档，返回清洗后的文本

    Args:
        file_path: 文档路径
        config: PDF 提取配置（Word 忽略）

    Returns:
        清洗后的完整文本
    """
    if not os.path.exists(file_path):
        raise FileNotFoundError(f"文件不存在: {file_path}")

    ext = os.path.splitext(file_path)[-1].lower()

    if ext == '.pdf':
        with PDFExtractor(file_path) as extractor:
            text = extractor.extract_text(config or ExtractionConfig())
    elif ext in ('.docx', '.doc'):
        if ext == '.doc':
            logger.warning(".doc 格式支持有限，建议转换为 .docx")
        text = extract_text_from_docx(file_path)
    else:
        raise DocumentParseError(f"不支持的文件类型: {ext}")

    # 统一清洗：去空行、去首尾空格
    lines = [line.strip() for line in text.splitlines() if line.strip()]
    return "\n".join(lines)