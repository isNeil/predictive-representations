# 从预测中学习

[English](README.md) · [第一篇论文 PDF](papers/I/paper.pdf) · [JEPA 十问](papers/I/QUESTIONS.zh.md) · [Lean 核验](VERIFY.md) · [社区检验](COMMUNITY.zh.md)

**预测分数提高了，模型对世界的了解也更多了吗？**

一只杯子正滑向桌边。你按下暂停键。有人告诉你，新模型的预测误差比旧模型小。你会更放心地让它去接杯子吗？

<details>
<summary>在把机械臂交给它之前，你最想先问什么？</summary>

**两个模型考的是同一道题吗？** 新模型可能很擅长预测下一帧里杯子的颜色。你更关心机械臂伸过去时，杯子会在哪里。

给两个模型看同一段视频，用同样的资源，让它们都回答杯子的位置问题。接着再问一句，如果现在伸手去挡，杯子会不会翻？即使前一道题答对了，后一道题仍可能答不出来。

</details>

换成一段对话也可以这样问。模型越来越会猜下一个词了，它能说清楚谁向谁承诺了什么吗？

模型能记住的东西有限。它从观察中保留下来、可供后续使用的信息，就是我们所说的「表征」。这个系列想弄清楚，在数据和算力有限时，训练最终交到我们手里的**同一个模型**，有多大机会**同时满足所有要求**？

## 围绕同一个模型的四个问题

1. **评分标准奖励了什么？** 两个得分相同的模型，能不能记住完全不同的线索？
2. **训练能找到什么？** 即使存在一个好模型，在给定预算内，训练有多大机会找到它？
3. **最后能留下什么？** 学会一项新技能时，模型可能忘掉另一项。最后拿到手的版本还能做什么？
4. **预测带来了多少好处？** 给其他学习方法同样的信息和资源，它们能做得一样好吗？

## 第一篇

**What Does a Predictive Objective Select?**  
*Why JEPA Alone May Not Be Enough for General-Purpose World Models*

陈添豪 Tianhao (Steins) Chen · 梨刻进化 PearsEVO

**预测目标究竟选择了什么？为什么仅靠 JEPA 可能不足以构建通用世界模型？**

在我们研究的这类 JEPA（联合嵌入预测架构）中，模型参与决定自己要预测什么。分数提高，有可能是题目变容易了。怎么判断它回答原来那道题的能力有没有提高？

**即使让全局最优的模型自己出题，另一个模型也能答得更好。** 在论文给出的平稳高斯过程中，若两个谱隙均为正，同一个竞争者比每个全局最优码更准确地预测该最优码自己的未来特征。两边都能重新拟合最佳仿射预测器。[直接看推论 4.3](papers/I/paper.pdf#page=12)。

**加宽就能解决吗？** 固定世界里可以。在另一族模型中，表征每增加一个坐标，世界也多出一个任务信号和一个更容易预测的背景信号。无论多宽，每个预测最优码仍然只保留背景。给定正的部署噪声和可达到的准确率增益，保住固定数量的任务可以越来越便宜，保住固定比例的任务仍有正的单位代价。[两种扩容的区别](papers/I/paper.pdf#page=16)。

[试着给两个模型出同一道题](papers/I/README.zh.md) · [阅读机器人讨论（英文 PDF）](papers/I/paper.pdf#page=26)

[阅读英文全文与附录（158 页 PDF）](papers/I/paper.pdf) · [核对四格比较的数学证明](proofs/PaperI/FixedTarget/FourCells.md)

论文也给出了正面结论。固定预测目标后，可以精确刻画把预测做到最优时，哪些任务的最优答案一定保留。正文还给出全局最优解、同一模型的多任务门槛及有限样本下共享何时有利或有害。这里附有部分结论的 Lean 源码。

## 第一篇论文的阅读与复核入口

[English](README.md) · [第一篇 PDF](papers/I/paper.pdf) · [第一篇导读](papers/I/README.zh.md) · [证明索引](papers/I/PROOFS.md) · [书证与 Lean 对照](papers/I/LEAN.html) · [证明与复核](VERIFY.md)

[JEPA 的十个问题](papers/I/paper.pdf#page=2) · [按命题查证明](papers/I/STATEMENTS.md) · [全篇证明索引](papers/I/paper.pdf#page=33) · [形式化范围](VERIFY.md) · [推论 4.3 区间证明](proofs/PaperI/Shared/Interval165.lean#L84) · [式（4.4）的 Lean 证明](proofs/PaperI/Shared/Own169.lean#L82) · [十问中文导读](papers/I/QUESTIONS.zh.md) · [扩容与辅助预测的形式化范围](papers/I/LEAN.html#growth)

**欢迎独立检验**　[两条待证猜想](papers/I/paper.pdf#page=28) · [Lean 命题定义](questions/Open172.lean) · [社区研究方向](papers/I/paper.pdf#page=30) · [中文检验指南](COMMUNITY.zh.md) · [空白报告表](community/report.md)

[前作 Why JEPA Can Fail](https://github.com/jsmy-CTH/why-jepa-can-fail) · [论文索引](catalog/papers.tsv)
