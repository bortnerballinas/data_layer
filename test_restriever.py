"""
数据底座模块测试脚本
验证 retrieve 函数可正常导入、调用并返回预期数据结构
"""

import sys
import os

# 将父目录加入 sys.path，确保能导入 data_layer 包（若在其他位置运行）
sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))

from demo.retriever import Retriever


def test_retrieve_mock():
    """测试 Mock 检索函数"""
    print("开始测试 retrieve 函数...")

    # 调用函数（任意参数均可）
    result = Retriever.retrieve(chapter="任意章节", top_k=5)

    # 验证返回值类型和内容
    assert isinstance(result, list), "返回值应为列表类型"
    assert len(result) == 3, "Mock 数据应返回3段原文"
    assert all(isinstance(p, str) for p in result), "列表中所有元素应为字符串"

    print("测试通过！返回的模拟教材原文如下：")
    for idx, passage in enumerate(result, 1):
        print(f"段落 {idx}: {passage}")

    print("\n✅ 数据底座 Mock 函数验证成功，可供后端直接调用。")


if __name__ == "__main__":
    test_retrieve_mock()
