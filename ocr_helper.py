import logging
import numpy as np
from typing import Any, Dict, Tuple

logger = logging.getLogger(__name__)

def get_safe_resolution(page, max_side: int = 1400, default_resolution: int = 150) -> int:
    """
    防止超大页卡死：返回当前页推荐的安全分辨率。
    """
    w_pt, h_pt = float(page.width), float(page.height)
    max_pt = max(w_pt, h_pt)
    scale = (max_side * 72) / max_pt if max_pt > 0 else default_resolution
    return max(50, int(min(default_resolution, scale)))

class OCRHelper:
    _instances: Dict[Tuple[str, Tuple], Any] = {}

    @classmethod
    def get_ocr(cls, lang: str = "ch", **kwargs) -> Any:
        """
        获取/缓存 OCR 实例，配置组合自动缓存，防止重复初始化。
        """
        cache_key = (lang, tuple(sorted(kwargs.items())))
        if cache_key not in cls._instances:
            try:
                from paddleocr import PaddleOCR
            except ImportError:
                raise ImportError("请先安装 PaddleOCR：pip install paddlepaddle paddleocr")

            # 支持常用加速和检测参数
            paddle_params = {
                "lang": lang,
                "use_angle_cls": True,
                "enable_mkldnn": True,  # CPU自动加速
            }
            # 可扩展更多参数，如 detection/recognition灵敏度
            for k in ["det_db_thresh", "det_db_box_thresh"]:
                if k in kwargs:
                    paddle_params[k] = kwargs[k]

            ocr_instance = PaddleOCR(**paddle_params)
            cls._instances[cache_key] = ocr_instance
            logger.info(f"PaddleOCR实例已初始化: {paddle_params}")
        return cls._instances[cache_key]

    @classmethod
    def ocr_image_from_array(cls, img_array: Any, lang: str = "ch", **kwargs) -> str:
        """
        识别 numpy/PIL图像为文本串。
        """
        ocr = cls.get_ocr(lang, **kwargs)
        try:
            results = ocr.ocr(img_array)
        except Exception as e:
            logger.error(f"OCR 识别异常: {e}")
            return ""
        return cls.parse_ocr_result(results)

    @staticmethod
    def parse_ocr_result(result) -> str:
        """
        解析 PaddleOCR 3.x 结果为纯干净文本（去重）。
        """
        if not result or not isinstance(result, list):
            return ""
        lines = []
        # result: [[[box, (text, score)], ...]]
        for block in result:
            for item in block:
                # item: [box, (text, score)]
                if isinstance(item, list) and len(item) == 2:
                    txt = item[1][0] if isinstance(item[1], (list, tuple)) and len(item[1]) > 0 else ""
                    if txt:
                        lines.append(txt.strip())
        # 按顺序去重
        deduped, prev = [], None
        for line in lines:
            if line and line != prev:
                deduped.append(line)
                prev = line
        return "\n".join(deduped)

    @classmethod
    def ocr_page(cls, page, config) -> str:
        """
        pdfplumber形式页面对象，一页图像安全OCR。
        """
        try:
            default_res = getattr(config, 'ocr_resolution', 150)
            max_side = getattr(config, 'ocr_max_image_side', 1400)
            lang = getattr(config, 'ocr_lang', 'ch')
            det_db_thresh = getattr(config, 'ocr_det_db_thresh', 0.3)
            det_db_box_thresh = getattr(config, 'ocr_det_db_box_thresh', 0.5)

            safe_res = get_safe_resolution(page, max_side, default_res)
            img = page.to_image(resolution=safe_res)
            pil_img = img.original
            w, h = pil_img.size
            if w > max_side * 1.2 or h > max_side * 1.2:
                logger.warning(f"OCR 跳过特大页: {w}x{h}")
                return ""
            img_array = np.array(pil_img)
            return cls.ocr_image_from_array(
                img_array, lang=lang,
                det_db_thresh=det_db_thresh,
                det_db_box_thresh=det_db_box_thresh
            )
        except ImportError as e:
            logger.error(f"OCR 模块未安装/导入异常: {e}")
            return ""
        except Exception as e:
            logger.warning(f"页面 OCR 失败: {e}")
            return ""