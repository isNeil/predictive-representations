# Community study report / 社区检验记录表

[English guide](../COMMUNITY.md) · [中文指南](../COMMUNITY.zh.md)

## Protocol / 方案

- Question and conditions that would change the answer / 问题与改变判断的条件
- Model family, target update, horizon, available inputs and controls / 模型、目标更新、时间跨度、可见信息与对照
- Independent units, sampling laws, splits, exclusions and randomization / 独立单位、抽样分布、切分、排除与随机化
- Task list, utility orientation, thresholds, uncertainty method and selection rule / 任务清单、指标方向、合格线、区间与选择规则
- Training, search, readout and deployment budgets / 训练、搜索、读出与部署预算
- Code and data versions, access limits and deviations / 代码数据版本、访问限制与偏离方案的情况

## Observations / 观测

Use [runs.csv](runs.csv) for every training start, [tasks.csv](tasks.csv) for each task on each selected delivery and independent source, and [pairs.csv](pairs.csv) for crossed predictions. Use IDs local to the study. Retain missing outcomes with a reason. Do not store personal data.

每次启动填写运行表。每个交付模型按任务和独立来源填写任务表。成对的四格损失另填对照表。标识仅在本研究内使用，缺失须说明，避免个人数据。

## Results / 结果

| Quantity / 量 | Estimate / 估计 | Interval and units / 区间与单位 | Interpretation / 解读 |
|---|---|---|---|
| Starts, failures, exclusions / 启动、失败与排除 | | | |
| Three paired differences / 三个配对差值 | | | |
| Reversal frequency / 反转频率 | | | |
| Local stability / 局部稳定性 | | | |
| Weakest margin and simultaneous pass rate / 最弱余量与联合通过率 | | | |
| Primary loss difference and reference / 主损失差与基准 | | | |
| Control or auxiliary comparisons / 控制或辅助目标比较 | | | |

Define the population and weights for aggregating source-level observations before forming a task margin. Report per-run minima and joint decisions separately from the mean. A failed run has no fabricated task scores. State how failed or unobserved runs affect the denominator.

按事先约定的总体和权重汇总来源后再判断各任务余量。逐次运行的最小余量和联合达标与均值分列。失败运行不虚构任务分数，交代失败和缺失对分母的影响。

## Limits / 边界

Describe alternative explanations, what remains unidentified and the most informative independent replication. Include opposing and inconclusive outcomes. / 说明其他解释、仍不可辨识的量与最有信息的独立复核方向。保留方向相反和未能判定的结果。