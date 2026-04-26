"""
验收测试脚本
用法: python test_retriever_real.py <PDF文件路径> [章节名]
"""

import sys
import os
import logging

# 配置日志输出到控制台
logging.basicConfig(
    level=logging.INFO,
    format='%(asctime)s - %(name)s - %(levelname)s - %(message)s'
)

sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))

from demo.retriever import Retriever
from demo.vector_store import VectorStore


def test_real_retrieval(pdf_path: str, chapter_name: str) -> bool:
    print("=" * 60)
    print("数据底座真实 RAG 检索验收测试")
    print("=" * 60)

    if not os.path.exists(pdf_path):
        print(f"❌ 错误: PDF 文件不存在: {pdf_path}")
        return False

    print(f"\n📄 PDF 文件: {pdf_path}")
    print(f"📌 检索章节: {chapter_name}")

    print("\n🔨 正在构建向量索引...")
    try:
        chunk_count = Retriever.build_index_from_pdf(pdf_path, force_rebuild=True)
        print(f"✅ 索引构建成功，共 {chunk_count} 个片段")
    except Exception as e:
        print(f"❌ 索引构建失败: {e}")
        return False

    print(f"\n🔍 正在检索章节: {chapter_name}")
    try:
        results = Retriever(chapter=chapter_name, top_k=5, use_chapter_weight=True)

        print(f"\n✅ 检索成功，返回 {len(results)} 个相关片段：")
        print("-" * 40)
        for i, passage in enumerate(results, 1):
            preview = passage[:200] + "..." if len(passage) > 200 else passage
            print(f"\n片段 {i} (长度: {len(passage)} 字符):")
            print(f"{preview}")
        print("-" * 40)

        if len(results) > 0:
            print(f"\n✅ 验收通过！成功召回 {len(results)} 个片段")
            store = VectorStore()
            print(f"\n📊 向量库状态: {store.get_chunk_count()} 个片段")
            return True
        else:
            print("\n⚠️ 警告: 未检索到任何片段，请检查 PDF 内容是否包含该章节")
            return False

    except Exception as e:
        print(f"❌ 检索失败: {e}")
        import traceback
        traceback.print_exc()
        return False


if __name__ == "__main__":
    if len(sys.argv) < 2:
        print("用法: python test_retriever_real.py <PDF文件路径> [章节名]")
        print("示例: python test_retriever_real.py ./数学教材.pdf 第一章")
        sys.exit(1)

    pdf_path = sys.argv[1]
    chapter = sys.argv[2] if len(sys.argv) > 2 else "第一章"

    success = test_real_retrieval(pdf_path, chapter)
    sys.exit(0 if success else 1)