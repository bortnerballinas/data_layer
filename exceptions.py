"""
统一异常体系
所有自定义异常均继承自 DataLayerError，并强制携带原始异常链
"""

class DataLayerError(Exception):
    """数据底座异常基类"""
    pass


class PDFExtractionError(DataLayerError):
    """PDF 提取异常"""
    pass


class EncryptedPDFError(PDFExtractionError):
    """加密 PDF 异常"""
    pass


class DamagedPDFError(PDFExtractionError):
    """损坏 PDF 异常"""
    pass


class PageExtractionError(PDFExtractionError):
    """单页解析失败异常"""
    pass


class DocumentParseError(DataLayerError):
    """文档解析异常"""
    pass


class EmbeddingError(DataLayerError):
    """Embedding 异常"""
    pass


class VectorStoreError(DataLayerError):
    """向量库异常"""
    pass


class RetrievalError(DataLayerError):
    """检索异常"""
    pass


class ConfigurationError(DataLayerError):
    """配置错误异常"""
    pass