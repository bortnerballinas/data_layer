"""
Word 文档解析模块
支持 .docx 格式（.doc 需通过 python-docx 间接处理或转换为 .docx）
"""

import os
import logging
from docx import Document
from .exceptions import DocumentParseError

logger = logging.getLogger(__name__)


def extract_text_from_docx(file_path: str) -> str:
    """从 Word 文档提取纯文本"""
    if not os.path.exists(file_path):
        raise FileNotFoundError(f"文件不存在: {file_path}")

    try:
        doc = Document(file_path)
        paragraphs = [p.text.strip() for p in doc.paragraphs if p.text.strip()]
        return "\n".join(paragraphs)
    except Exception as e:
        raise DocumentParseError(f"Word 文档解析失败: {e}") from e