# LawDiff · 法规版本语义差分

给定同一组案件事实和两套已经明确解释的计算型法规，哪些案件的法律效果发生变化，每案变多少，依据哪些条款？LawDiff 研究怎样用通用算法生成这样的报告，并用 Lean 检查报告恰好覆盖全部变化。

**2023 年生效日期错误审计已核验。** 人工把提高标准推迟到 9 月后，实际报告恰好命中少扣且错误税基为正的案件。98,000 元工资见证的精确年度税额由错误的 1,130 元修正为 1,050 元。[审计说明](cases/real/china_deduction_2023/date_audit.md)

**M 与 Bp 的节点对访问关系已核验。** M 表头检查通过时，若两棵编译尾树结构相同，两者各访问一次；否则 Bp 恰好多访问两对节点。首批实测的 211 对 209 是后一种情形。[通用定理](LawDiff/Law/PriorityHeadCompile.lean) · [评价方案](docs/EVALUATION_PLAN.md) · [首批 16 项原始记录](results/2026-12-12-first-batch/README.md)

**法国 AAH 首月改版审计已核验。** 同一组 2023 年 10 月事实分别进入软件版本报告和夫妻口径底线报告。既有受益人跌破底线，恰在保留标志为假且个人额低于夫妻额时发生。一个有效接口见证中，两版软件均给零，底线报告给出 −971.37 欧元。家庭资源的联合可实现性与两版 Python 数值对照待取证。[审计结论与见证](cases/real/fr_aah_2023_transition/audit_notes.md) · [法源与版本](cases/real/fr_aah_2023_transition/sources.md)

**阶段 9B1 已核验。** 2023 年照护案例从同一家庭的年度事实计算旧、新精确税额。主报告取紧凑树 B1 的简化结果，税额及新减旧差额均以百分之一分计。[案例源码](LawDiff/Cases/ChinaDeduction2023Exact.lean) · [核验状态](STATUS.md)

**阶段 9A 文档已完成。** 2023 年婴幼儿照护案例固定父母分配选择，比较同一人的年度综合所得税额。资格、期间和精确公式已有依据，最终整分方法待补证。[法源](cases/real/china_deduction_2023/sources.md) · [建模规格](cases/real/china_deduction_2023/model_notes.md)

**阶段 8B 已核验。** 共同严格最高优先级头规则的一次消去保留完整报告内容。合成补贴的保护规则触发消去，2018 个税的同级税档回退到完整来源 B1。[机制与证明](LawDiff/Law/MaskedDiff.lean) · [案例绑定](LawDiff/Cases/MaskedRules.lean)

**阶段 8A 已核验。** 普通成对遍历 B1 与 B0 在任意输入上保留相同的旧结果、新结果和可选差额。共同简化后的内容等价及两个案例绑定均已通过 Lean 核验。[遍历与证明](LawDiff/Diff/Paired.lean) · [案例绑定](LawDiff/Cases/Paired.lean) · [阶段表](STATUS.md)

**阶段 7B1 已核验。** 2018 年第四季度工资薪金个税案例比较整分转换前的精确公式税额（百分之一分）。实际导出 81 条原始条目、63 条简化候选条目。阶段 7B2 的最终月税整分规则待补证。[精确公式报告](cases/real/china_iit_2018/report-exact.md) · [法源与税表](cases/real/china_iit_2018/sources.md) · [建模规格](cases/real/china_iit_2018/model_notes.md)

**阶段 6 已核验。** 通用简化保持报告覆盖和逐条内容，合成补贴报告由 15 条自动化简为 2 条。[简化报告](cases/synthetic/transitional_benefit/report-simplified.md) · [原始报告](cases/synthetic/transitional_benefit/report.md) · [阶段表](STATUS.md)

## 研究问题与目标成果

1. **报告的精确性。** 在有限规则树和无界整数输入上生成影响条件、旧新结果与金额差额。目标是为同一个报告对象给出可读报告、全域集合等价定理和逐条内容正确性定理。
2. **法律结构的作用。** 以全路径组合作为 B0，以普通结构共享作为 B1，研究过渡时间或优先例外能否进一步减少路径组合、报告复杂度或证明检查成本。这个判断留给同条件评价。
3. **真实修法的适用范围。** 从合成补贴案例起步，随后以历史修法记录法源、解释选择、模型节点、可处理的变化和人工成本。最终成果包括可核验的案例报告、基线比较和有证据支持的论文主张。

## 项目文档

| 查阅内容 | 入口 |
| --- | --- |
| 核心语言、比较口径和报告定理目标 | [研究规格](docs/SPEC.md) |
| 基线、设计理由和后续决策点 | [设计决策](docs/DECISIONS.md) |
| 相关研究、能力重叠和待验证假设 | [相关工作](docs/RELATED_WORK.md) |
| 合成补贴的两套规则与独立预期 | [案例规格](cases/synthetic/transitional_benefit/spec.md) |
| 阶段边界、运行授权与证据记录 | [执行约定](docs/EXECUTION_POLICY.md) |
| 原始研究方案与逐阶段交付要求 | [研究计划](LegalDiff_Research_Plan.md) · [分阶段实施任务](LegalDiff_Implementation_Tasks.md) |
