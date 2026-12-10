# 相关工作与待验证假设

LawDiff 的问题横跨规则版本比较、程序语义差分和计算型法规。判断技术贡献时，需要分别对照已有工作的输入、输出以及证明覆盖的性质。

| 工作 | 已有能力与重叠 | LawDiff 要回答的问题 |
| --- | --- | --- |
| Margrave（ICSE 2005） | 在访问控制策略的版本之间分析决策变化，可查询哪些请求会得到不同决定。[论文](https://lmeyerov.github.io/projects/margrave/paper.pdf) | 对分段金额和带过渡条款的法规，能否同时给出影响区域和区域内金额变化？ |
| Verifiable Semantic Difference Languages（PPDP 2017） | 把程序变化表为可核验的执行关系，用 Coq 形式化框架及实例。[论文](https://www.irif.fr/~thib/oracles/paper.pdf) | 如何从任意一对受支持的法规树自动生成面向案件事实的报告，并核验实际输出？ |
| PASDA（JSS 2024） | 按输入分区分析程序语义差异，对未决区域还提供尽力分类。[作者预印本](https://arxiv.org/abs/2311.08071) | 在受限语言中能否始终保有精确的原始报告，把可选简化的成败与报告正确性分开？ |
| Catala 与 CUTECat（ESOP 2025） | Catala 表达一般规则及例外。CUTECat 结合具体执行与符号执行，为这类程序生成覆盖不同分支的输入。[Catala 教程](https://book.catala-lang.org/en/2-2-conditionals-exceptions.html) · [CUTECat 论文](https://rmonat.fr/data/pubs/2025/2025-05-03_esop_cutecat.pdf) | 在跨版本比较中，例外优先关系能否支持有证明的剪枝？ |
| LegalLean 与 lean-cn-law | LegalLean 的公开稿以特定修法前提证明结果变化；lean-cn-law 提供中国成文法的 Lean 模型和立法性质证明。[LegalLean 公开稿](https://legal-lean.aguilar-pelaez.co.uk/paper.html) · [lean-cn-law 项目](https://github.com/YinkaiYu/lean-cn-law) | 可否仅更换两侧模型，发现完整影响条件，并逐项核验旧额、新额和差额？ |
| 法律演化的可废止逻辑 | Governatori 与 Rotolo 研究法律体系随废止、撤销而变化的时间语义。[论文](https://academic.oup.com/jigpal/article-abstract/18/1/157/655276) | 对采用显式日期角色的计算片段，如何约定同一事实在两种制度中的观察量？ |
| MURCIA 与 OpenFisca | MURCIA 分析自然语言法规要求的变动；OpenFisca 支持以原税惠系统为基准建立改革模型并模拟效果。[MURCIA 论文](https://conf.researchr.org/details/RE-2024/RE-2024-Research-Papers/4/AI-enabled-Regulatory-Change-Analysis-of-Legal-Requirements) · [OpenFisca 改革模型](https://openfisca.org/doc/coding-the-legislation/reforms.html) | 输入已是形式模型时，怎样核验对所有有效案件成立的影响条件？文本建模成本和人口模拟指标须按各自任务解释。 |

## 贡献判据

完整集合与逐条差额是有待证明的正确性目标。研究假设是，时间窗口或优先例外含有可供成对分析利用的信息，可能在 B1 的普通结构共享之外减少工作量或缩小报告。须用同一模型和简化器对照 B0、B1、M，归因到所选机制。能否主要通过增加模型迁移到独立历史修法，还需记录法源映射、语法扩展和手写证明。现有文献定位不构成新颖性或性能结论。
