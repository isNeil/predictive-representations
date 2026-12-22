# Learning by Prediction

[English](README.md) · [论文 PDF](papers/I/paper.pdf) · [JEPA 十问](#jepa-十问) · [Lean 4](VERIFY.md) · [开放问题](questions/README.md)

## JEPA 自己出题，也会输吗？

**会。在一族平稳高斯过程中，编码器 B 已经把共享 JEPA 损失降到了理论最低值。可要预测 B 的未来特征，A 比 B 自己还准。**

A 和 B 看到的输入相同，输出特征的维数也一样。第一轮，各自预测自己提取的未来特征，B 赢了。第二轮，把 B 提取的未来特征固定下来，让双方预测同一个目标。谁赢？

![第一轮各自预测自己的特征，B 胜出。第二轮都预测 B 的未来特征，A 胜出。](figures/targets.zh.svg)

第一个下标表示谁编码现在，第二个下标表示谁编码未来。误差越低越好。

$$
L_{AB}<L_{BB}<L_{AA}<L_{BA}
$$

**把目标固定成 A 的特征，A 也赢。** 这个排名反转甚至不需要引入任何外部任务。

[第 12 页 · 推论 4.3](papers/I/paper.pdf#page=12) · [书面证明](papers/I/main/global-I.tex#L78) · [核心不等式的 Lean 证明](proofs/PaperI/Shared/Own169.lean#L82)

<details>
<summary><strong>这里的“全局最优”覆盖哪些编码器？</strong></summary>

我们研究一类共享编码器的 JEPA（联合嵌入预测架构）。同一个编码器描述现在和未来。四种比较都允许单独重新拟合平方损失下的最佳仿射预测器。

在满足[两个严格谱隙条件](papers/I/main/global-I.tex#L21)的一族平稳高斯过程中，允许使用给定宽度下所有可测、中心化、白化的编码器。B 可以是其中**任意一个全局最优解**。同一个 A 能在每个 B 自己的目标上胜出。这四种比较的条件均值都是仿射的，换更强的预测头也无法继续降低误差。

这说明仅凭损失无法给出上述保证。这种反转在真实网络训练中有多常见，仍需[独立检验](COMMUNITY.zh.md)。

</details>

### 加宽表征，能解决问题吗？

世界固定时，宽度足够大可以保住所有任务。如果表征每增加一维，世界也多出一个任务信号和一个更容易预测的背景信号呢？在论文给出的增长高斯模型里，**无论多宽，每个最优解在每项任务上都只能达到随机猜测的准确率。**

![固定世界里，宽度达到 R 加 m 后全部任务达标。增长世界里，任意宽度的最优表征都只达到随机猜测水平。](figures/width.zh.svg)

图中的两个高斯模型都有更容易预测的独立背景。固定世界中有 *m* 个任务坐标，*R* 是严格排在它们之前的背景模式数，这里假定背景与任务之间没有谱并列。任务要求判断各坐标未来的正负，准确率门槛固定且可达。这里的宽度指输出特征的维数。增加训练算力会怎样，仍需另外研究。

[第 16–17 页 · 两种扩容](papers/I/paper.pdf#page=16) · [精确条件](papers/I/main/scaling.tex) · [Lean 证明覆盖范围](VERIFY.md#questions-5-and-8)

## 一个模型，多项任务，有限资源

杯子滑向桌边，机器人要识别滑动、预判轨迹、及时接住杯子。三个模型存档，分别通过了其中一项测试。你会把哪一个装进机器人？

整个系列研究同一个问题。在数据和算力有限时，学习算法有多大机会交付**一个同时满足全部要求的模型**？

$$
\sup_{\mathcal A\in\mathfrak A(B)}
\Pr\!\left[\bigcap_{j=1}^{m}
\{R_j(\widehat f_{\mathcal A})\leq\tau_j\}\right]
$$

预算 *B* 限定可用的学习算法。每种算法最终交付一个模型和一组可以同时部署的读出，每项任务各有风险上限。概率来自事先约定的数据抽样和学习过程的随机性。这是全系列的研究目标。第一篇先研究预测目标偏好什么样的解。

![四个研究方向依次是目标选择、训练可达性、能力保留和预测贡献。](figures/series.zh.svg)

**第一篇已公开。** 后续研究将考察训练能否在预算内找到有用的解、交付时还保留哪些能力，以及在信息和资源相同的条件下，预测学习相对其他方法带来了什么。

## 第一篇 · What Does a Predictive Objective Select?

*Why JEPA Alone May Not Be Enough for General-Purpose World Models*

**陈添豪 Tianhao (Steins) Chen** · **梨刻进化 PearsEVO** · 2026 年 12 月

[英文全文与附录](papers/I/paper.pdf) · [中文导读](papers/I/README.zh.md) · [排版源码](papers/I/paper.tex) · [参考文献](papers/I/references.bib)

### 我们证明了什么？

<details>
<summary><strong>01　任务信息 · 什么时候冻结目标就足够？</strong></summary>

在平方损失下，允许任意可测表征和读出。用 $a=\mathbb E[F\mid X]$ 表示最优目标预测，用 $b=\mathbb E[Y\mid X]$ 表示最优任务预测。所有预测最优的表征都能保住任务最优风险，当且仅当 $b$ 是 $a$ 的可测函数。

[完整条件](papers/I/main/fixed-target.tex) · [证明 A.2](papers/I/proofs/A.tex#L127) · [Lean 导读](proofs/PaperI/FixedTarget/FixedTarget.md)

</details>

<details>
<summary><strong>02　自预测 · 分数能分清时间方向吗？</strong></summary>

对平稳过程使用共享白化表征，反转时间只会把跨时刻矩阵转置，Frobenius 范数保持不变。每个表征的最佳仿射自预测损失都保持不变，外部预测的排名却能反转。

[时间反转](papers/I/main/time.tex) · [证明 C.18](papers/I/proofs/C.tex#L977) · [高斯模型中的区间比较机证](proofs/PaperI/Shared/Interval165.lean#L84)

</details>

<details>
<summary><strong>03　容量 · 多保住一些任务要花多少代价？</strong></summary>

在增长高斯模型中，给定正的部署噪声和可达到的正准确率增益。要让 $d$ 个任务中的至少 $k$ 个达标，最小单位超额预测损失为 $\Theta(k/d)$。保住固定数量的任务越来越便宜，保住固定比例的任务仍有正的代价。

[证明 B.13](papers/I/proofs/B.tex#L1091) · [Lean 覆盖范围和边界](VERIFY.md#questions-5-and-8)

</details>

<details>
<summary><strong>04　联合达标 · 多个模型的平均成绩能由一个模型实现吗？</strong></summary>

在实数域的固定秩投影模型中，只有两个线性评分时，能找到一个子空间同时达到或超过凸松弛的两项得分。换成平面中三条等角间隔的直线，混合方案可以每项都得 $1/2$，单一直线的最弱项最高只有 $1/4$。

[两项可实现性](papers/I/proofs/B.tex#L2362) · [三项反例](papers/I/proofs/B.tex#L2487) · [几何模型](papers/I/main/joint-I.tex)

</details>

<details>
<summary><strong>05　局部几何 · 最弱任务还能提高多少？</strong></summary>

在预测风险唯一的内部最小点附近，若海森矩阵正定，在论文的正则性条件下，额外预算 $e$ 对应的最佳共同余量为 $b+\sqrt{2e}\,\rho+o(\sqrt e)$。其中 $b$ 是起始余量，$\rho$ 是在预测代价的对偶范数下，原点到活跃任务梯度凸包的距离。若它为零，二阶项仍可能带来共同改善。

[完整条件](papers/I/main/local-I.tex) · [一阶证明](papers/I/proofs/C.tex#L612) · [二阶证明](papers/I/proofs/C.tex#L758)

</details>

<details>
<summary><strong>06　辅助目标 · 多预测一个目标就有用吗？</strong></summary>

在增长高斯模型中，让模型额外预测已经保留的背景，不论给多大的非负权重，所有最优解在每项任务上仍然只有随机猜测水平。反过来，把自预测用作辅助目标时，同一次更新可以帮助一个任务、损害另一个任务。

[加权风险](papers/I/main/aux-I.tex#L8) · [Lean 风险界](proofs/PaperI/Shared/Growth170.lean#L25) · [方向相反的影响](papers/I/proofs/C.tex#L294)

</details>

### JEPA 十问

点击问题查看正文条件，点击答案后的链接查看对应证明。另有[逐问中文导读](papers/I/QUESTIONS.zh.md)。

1. **[JEPA 的最优码一定最擅长预测自己的未来表征吗？](papers/I/paper.pdf#page=12)** 同一个对手能在每个全局最优解自己的目标上胜出。 [证明，第 12 页](papers/I/paper.pdf#page=12)
2. **[JEPA 的分数分得清未来和过去吗？](papers/I/paper.pdf#page=13)** 反转时间后，所有共享仿射自预测分数都可以保持不变。 [证明，第 113 页](papers/I/paper.pdf#page=113)
3. **[改用概率预测就能避免排名反转吗？](papers/I/paper.pdf#page=13)** 即使使用精确条件分布，自预测的对数评分也能与外部预测表现背离。 [证明，第 61 页](papers/I/paper.pdf#page=61)
4. **[冻结 JEPA 的目标编码器就能保证迁移吗？](papers/I/paper.pdf#page=8)** 需要目标与任务的条件均值满足可测性关系。 [证明，第 35 页](papers/I/paper.pdf#page=35)
5. **[JEPA 能靠加宽表征摆脱冲突吗？](papers/I/paper.pdf#page=16)** 固定世界里可以，增长世界里可能任意宽度都无效。 [证明，第 76 页](papers/I/paper.pdf#page=76)
6. **[如果有一份码能通过全部测试，JEPA 就能吗？](papers/I/paper.pdf#page=12)** 同一个对手可以通过整份清单，而每个预测最优解都全部失败。 [证明，第 12 页](papers/I/paper.pdf#page=12)
7. **[更强的编码器一定能挽救 JEPA 吗？](papers/I/paper.pdf#page=11)** 第一项反例已经允许同宽的非线性编码器。 [证明，第 59 页](papers/I/paper.pdf#page=59)
8. **[辅助目标能够可靠地修复 JEPA 吗？](papers/I/paper.pdf#page=21)** 辅助目标可能只奖励表征已经保留的信息。 [证明，第 21 页](papers/I/paper.pdf#page=21)
9. **[平均通过率高就能证明 JEPA 具有通用性吗？](papers/I/paper.pdf#page=24)** 取有理数 $0<u<1$。相同的平均通过率 $u$，独立抽取 $n$ 次任务全部通过的概率可以是 $u^n$，也可以是 $u$。 [证明，第 156 页](papers/I/paper.pdf#page=156)
10. **[给 JEPA 输入动作就能保证良好控制吗？](papers/I/paper.pdf#page=26)** 前作已有反例。本篇根据计划分差的误差给出控制遗憾上界。 [证明，第 153 页](papers/I/paper.pdf#page=153)

### 从数学命题查到形式化证明

**158 页论文** · **145 组附录陈述与证明** · **43 份 Lean 源文件** · **2 条待证猜想**

[找到命题](papers/I/STATEMENTS.md) → [阅读书证](papers/I/PROOFS.md) → [查阅 Lean 源码](proofs/PaperI) → [复编与公理审计](VERIFY.md)

公开的 Lean 文件覆盖部分结果。[离线证明阅读器](papers/I/LEAN.html)还收录了依赖其他构建环境的摘录，下载仓库后可在本地打开。[两条猜想](questions/Open172.lean)均已写成命题定义，尚未证明。已有证明不依赖它们。

## 你能推翻这些猜想吗？

**数学方向。** 第一项结论的谱隙条件能否放宽？宽度增加、部署噪声趋于零时，保护全部任务的代价是否有统一的首项系数？[完整题面](questions/SPEC.md)写明了哪些结果足以反驳各条猜想。

**实验方向。** 先固定两个编码器，分别用两种现在的表征预测两种未来的表征，在相同的数据划分上拟合全部四种组合。自预测的赢家有多大概率在两个固定目标上都输？欢迎报告排名一致、发生反转或证据不足的情况。也可以改变读出、宽度、辅助目标，或在动态机器人场景中复核。实验能估计指定条件下的发生频率。反驳数学命题需要满足它的全部假设。

[五个社区检验方向](COMMUNITY.zh.md) · [空白报告表](community/report.md) · [机器人讨论](papers/I/paper.pdf#page=26)

## 作者与引用

**陈添豪 Tianhao (Steins) Chen**，**梨刻进化 PearsEVO** 创始人兼 CEO。梨刻进化是一家具身智能公司，面向科研和工业研发打造自主实验室。

[个人邮箱](mailto:tianhao.chen.shu@gmail.com) · [学校邮箱](mailto:52205500028@stu.ecnu.edu.cn) · [前作 Why JEPA Can Fail](https://github.com/jsmy-CTH/why-jepa-can-fail) · [系列索引](catalog/papers.tsv)

~~~bibtex
@misc{chen2026predictiveobjective,
  author = {Chen, Tianhao},
  title = {What Does a Predictive Objective Select? {Why JEPA Alone May Not Be Enough for General-Purpose World Models}},
  year = {2026},
  note = {Learning by Prediction, Paper I. Working paper},
  url = {https://github.com/jsmy-CTH/predictive-representations/blob/c6924acd92cea509a070635bd7b02580abca08a6/papers/I/paper.pdf}
}
~~~
