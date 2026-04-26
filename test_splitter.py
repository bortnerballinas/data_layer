"""
文本分块模块
- 基于句子边界切割，保证语义完整
- 动态识别章节标题并注入元数据
- 支持重叠区域精确控制
"""

import re
import logging
from typing import List, Dict, Optional
from sentence_splitter import SentenceSplitter
from .config import SplitterConfig

logger = logging.getLogger(__name__)


def split_text_into_chunks(
    text: str,
    config: Optional[SplitterConfig] = None
) -> List[Dict]:
    """
    将长文本切分为若干片段，每个片段包含：
        - text: 片段内容
        - section: 所属章节名
        - start: 在原文本中的起始字符位置
        - end: 结束字符位置
    """
    cfg = config or SplitterConfig()
    splitter = SentenceSplitter(language='en')
    sentences = splitter.split(text)

    section_re = re.compile(cfg.section_pattern) if cfg.section_pattern else None

    chunks = []
    cur_chunk = []
    cur_len = 0
    start_pos = 0
    current_section = "正文"

    for sent in sentences:
        # 检测章节标题
        if section_re:
            match = section_re.search(sent)
            if match:
                current_section = match.group()

        sent_len = len(sent)

        if cur_len + sent_len > cfg.chunk_size:
            chunk_text = ''.join(cur_chunk)
            end_pos = start_pos + len(chunk_text)
            chunks.append({
                "text": chunk_text,
                "section": current_section,
                "start": start_pos,
                "end": end_pos
            })

            # 计算重叠部分（取当前块尾部 overlap 长度字符）
            overlap_text = chunk_text[-cfg.chunk_overlap:] if cfg.chunk_overlap < len(chunk_text) else chunk_text
            cur_chunk = [overlap_text, sent]
            start_pos = end_pos - len(overlap_text)
            cur_len = len(overlap_text) + sent_len
        else:
            cur_chunk.append(sent)
            cur_len += sent_len

    # 处理剩余部分
    if cur_chunk:
        chunk_text = ''.join(cur_chunk)
        chunks.append({
            "text": chunk_text,
            "section": current_section,
            "start": start_pos,
            "end": start_pos + len(chunk_text)
        })

    logger.info(f"分块完成，共 {len(chunks)} 个片段")
    return chunks