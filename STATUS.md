# LawDiff 项目状态

## 法国 AAH 首月改版审计与 M/Bp 访问定理 · 已核验（2026-12-12）

起始 `main` 与 `origin/main` 同在 `e1975efd12042bccca57fbcad986dfaa528af777`。起始跟踪文件无修改，未跟踪项为 `.lake/` 及两份既有计划的 `:Zone.Identifier` 下载标记。

- **M/Bp。** 对任意两份通过 `canMaskHead` 的来源表，`priorityHead_visits_of_canMaskHead` 证明 Bp 节点对访问数等于 M 的访问数加上 0（编译尾树结构相同）或 2（不同）。配对遍历、Bp、M 及计数定义沿用原实现。首批 211 对 209 满足第二种情况。[结构计数证明](LawDiff/Law/PriorityHeadCompile.lean) · [首批 16 项原始数据](results/2026-12-12-first-batch/README.md)
- **AAH。** 已核对两个固定软件快照与首月过渡法源。新案例把版本差异、独立夫妻底线和底线报告中的负差额分别绑定到实际树。保护损失精确等于 `S=1 ∧ F=0 ∧ I<C`。有效接口见证的两个软件金额均为零，底线报告给出 −971.37 欧元。[审计说明与待取证事项](cases/real/fr_aah_2023_transition/audit_notes.md) · [模型和主定理](LawDiff/Cases/FrAAH2023Transition.lean)

使用仓库固定的 Lean 4.24.0，在 `/home/hhr/LawDiff` 执行同一定向命令：

```sh
/home/hhr/.elan/bin/lake build +LawDiff.Law.PriorityHeadCompile +LawDiff.Cases.FrAAH2023Transition
```

| 尝试 | 退出码 | 原始诊断或完成行及处理 |
| --- | --- | --- |
| 首次 | 1 | `LawDiff/Cases/FrAAH2023Transition.lean:166:27: unsolved goals`。余下目标为 `⊢ couple k h ≤ max (couple k h) (individual k h)`。在 `protected_floor` 展开规范分支后用 `omega` 证明；同时移除本轮共同头引理中未使用的一个 `simp` 参数。 |
| 同目标重查 | 0 | `Build completed successfully (13 jobs).` 保留了 `MaskedDiff.lean` 原有三处 `List.filter_cons` 未使用提示。首次成功即停止。[完整原始输出及所有公理查询](cases/real/fr_aah_2023_transition/audit.build.log) |

本轮新增公开查询的实际依赖如下：

| Lean 公理集合 | 定理 |
| --- | --- |
| `[propext]` | `flag_matches_law`、`interface_amounts` |
| `[propext, Quot.sound]` | `pairedDiff_self_visits`、`pairedDiff_common_head_visits`、`maskedRulesDiff_eliminated_stats`、`priorityHead_visits_of_canMaskHead`；`coupleTree_eval`、`individualTree_eval`、`v0Tree_eval`、`v1Tree_eval`、`version_content`、`protected_floor` |
| `[propext, Classical.choice, Quot.sound]` | `simplified_version_content`、`versionReport_exact`、`versionReport_entry_correct`、`floorReport_exact`、`floorReport_entry_correct`、`loss_iff_below_floor`、`loss_iff_flags`、`flag_impact_iff`、`interface_reports` |

对照所用上游代码、参数、issue、PR 和法令均只读。家庭资源联合可实现性、两版浮点数值表现及独立评阅待取证。本轮未运行 OpenFisca、完整测试或基准。

## 阶段 10 与 11A · 首批固定评价完成（2026-12-12）

原生入口与输入构造固定于 `9720136f4c4130c762b7d7c7970acb529b99632d`。对三组来源输入分别运行 B0、B1、Bp、M，对两组紧凑树运行 B0/B1。16 个独立进程各运行一次，全部退出 0。共同保护表头上，B1、Bp、M 访问量分别为 337、211、209；改变新版头结果后，Bp 为 211、M 回退为 337。同级税档中三者均为 49。2023 日期错误的紧凑 B0/B1 初始候选分别为 10,769/1,386，简化后均为 602。本段记录首批实测值；成功分支的通用关系见本页首节。阶段 11B 未开始。[定向构建、记录器修复、各项成本及完整结果](results/2026-12-12-first-batch/README.md)

## 投稿研究补充：2023 生效日期错误审计

**已核验（2026-12-12）。** 起始 `main` 与 `origin/main` 同在 `2339a370cab4949ab3041f5c9647ef774ecacd09`。起始跟踪文件无修改，未跟踪项为本地 `.lake/` 缓存及两份计划文档的 `:Zone.Identifier` 下载标记。入口导入新的日期审计模块；9B1 模型仅开放原份额守卫并提供复用同一年度税表的树构造及求值接口。[证明源码](LawDiff/Cases/ChinaDeduction2023DateAudit.lean)

实际报告 `dateReport = simplifyReport (pairedDiff bugTree newTree)` 从人工错误指向正确修订。已证有效域内扣除次序和税额反序、树与独立公式对应、报告覆盖及完整逐条金额。命中恰为漏扣且错误税基为正。`crossBand_date_result` 将两棵树与报告内容 `(value 11300000, value 10500000, some (-800000))` 绑定到同一个有效输入。上述输出单位为百分之一分。[审计说明](cases/real/china_deduction_2023/date_audit.md)

**定向核验。** 在 `/home/hhr/LawDiff` 使用 `leanprover/lean4:v4.24.0`，两次均执行同一条命令：

```sh
/home/hhr/.elan/bin/lake build +LawDiff.Cases.ChinaDeduction2023DateAudit
```

首次退出码 **1**，未解目标位于 `dateReport_impact_iff` 的税基差恒等式。原始错误摘要：

```text
error: LawDiff/Cases/ChinaDeduction2023DateAudit.lean:123:4: omega could not prove the goal:
a possible counterexample may satisfy the constraints
  a - b ≥ 0
  a - c ≥ 1
where
 a := newDeductionFen h
 b := bugDeductionFen h
 c := deductionFen Standard.revised h
```

展开税基使 `omega` 同时看到新版扣除的别名与展开形式。仅把该恒等式写成两侧共享同一个 `newDeductionFen h` 的减法式，再用整数算术消去共同余额。定理前提、模型和差额方向均沿用原定义。重查退出码 **0**，首次成功后停止。以下保留目标模块原始输出，完整 Lake 输出含导入模块消息。[完整成功日志](cases/real/china_deduction_2023/date_audit.build.log)

```text
ℹ [14/14] Built LawDiff.Cases.ChinaDeduction2023DateAudit (1.9s)
info: LawDiff/Cases/ChinaDeduction2023DateAudit.lean:167:0: 'LawDiff.Cases.ChinaDeduction2023DateAudit.lateMonths_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LawDiff/Cases/ChinaDeduction2023DateAudit.lean:168:0: 'LawDiff.Cases.ChinaDeduction2023DateAudit.deduction_order' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LawDiff/Cases/ChinaDeduction2023DateAudit.lean:169:0: 'LawDiff.Cases.ChinaDeduction2023DateAudit.tax_order' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LawDiff/Cases/ChinaDeduction2023DateAudit.lean:170:0: 'LawDiff.Cases.ChinaDeduction2023DateAudit.bugTree_eval' depends on axioms: [propext, Quot.sound]
info: LawDiff/Cases/ChinaDeduction2023DateAudit.lean:171:0: 'LawDiff.Cases.ChinaDeduction2023DateAudit.dateReport_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LawDiff/Cases/ChinaDeduction2023DateAudit.lean:172:0: 'LawDiff.Cases.ChinaDeduction2023DateAudit.dateReport_entry_correct' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: LawDiff/Cases/ChinaDeduction2023DateAudit.lean:173:0: 'LawDiff.Cases.ChinaDeduction2023DateAudit.dateReport_impact_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: LawDiff/Cases/ChinaDeduction2023DateAudit.lean:174:0: 'LawDiff.Cases.ChinaDeduction2023DateAudit.crossBand_date_inputs' depends on axioms: [propext, Quot.sound]
info: LawDiff/Cases/ChinaDeduction2023DateAudit.lean:175:0: 'LawDiff.Cases.ChinaDeduction2023DateAudit.crossBand_date_result' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
Build completed successfully (14 jobs).
```

已修正 9B1 建模说明中的影响摘要状态，更新贡献摘要和后续任务。评测设计固定三组来源输入的四方法比较与两组紧凑树对照，每配置一次。计时与记录入口待实现，评价、基准、报告导出和测试套件未执行。[首批清单及指标](docs/EVALUATION_PLAN.md)

## 投稿研究补充：2023 影响摘要

**已核验。** [审计模块](LawDiff/Cases/ChinaDeduction2023Audit.lean) 复用已核验的 9B1 模型。`newExact_le_oldExact` 陈述有效输入下精确税额不增。`mainReport_impact_iff` 将实际主报告的命中条件刻画为旧制照护扣除和未截断旧税基均为正。`crossBandFacts_result` 将 98,000 元工资、父母各半的跨档见证绑定到两棵树及实际报告，精确税额从 1,130 元减至 1,050 元。[输入、人工摘要与证明边界](cases/real/china_deduction_2023/audit_notes.md)

开始时 `main` 的 HEAD 为 `3e3a9a925e604977a97fa2338832327fdba979c5`。已有未提交修改涉及 `LegalDiff_Implementation_Tasks.md`、`README.md`、`STATUS.md`、2023 年照护案例的 `model_notes.md`、`docs/DECISIONS.md`。已有未跟踪项包括 `cases/real/fr_aah_2023_transition/{audit_task,sources}.md`、`.lake/`、`LawDiff_Contribution_Brief_2026-12-11.md`、`LawDiff_Next_Work_2026-12-11.md` 和两份 `:Zone.Identifier` 文件。

工具链 `leanprover/lean4:v4.24.0`，定向命令 `/home/hhr/.elan/bin/lake build +LawDiff.Cases.ChinaDeduction2023Audit`。首次退出码为 `1`：`annualTax_strict_of_pos` 分税档比较两项任意税基时达到默认的 200,000 心跳上限，依赖该定理的声明随之报错。仅对这一条定理设置 `set_option maxHeartbeats 1000000 in`，用同一命令重查，退出码为 `0`。以下为目标模块的成功输出。

```text
ℹ [13/13] Built LawDiff.Cases.ChinaDeduction2023Audit (18s)
info: LawDiff/Cases/ChinaDeduction2023Audit.lean:124:0: 'LawDiff.Cases.ChinaDeduction2023Audit.oldDeductionFen_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: LawDiff/Cases/ChinaDeduction2023Audit.lean:125:0: 'LawDiff.Cases.ChinaDeduction2023Audit.newBaseFen_eq_sub' depends on axioms: [propext, Quot.sound]
info: LawDiff/Cases/ChinaDeduction2023Audit.lean:126:0: 'LawDiff.Cases.ChinaDeduction2023Audit.annualTax_of_nonpos' depends on axioms: [propext]
info: LawDiff/Cases/ChinaDeduction2023Audit.lean:127:0: 'LawDiff.Cases.ChinaDeduction2023Audit.annualTax_pos' depends on axioms: [propext, Quot.sound]
info: LawDiff/Cases/ChinaDeduction2023Audit.lean:128:0: 'LawDiff.Cases.ChinaDeduction2023Audit.annualTax_strict_of_pos' depends on axioms: [propext, Quot.sound]
info: LawDiff/Cases/ChinaDeduction2023Audit.lean:129:0: 'LawDiff.Cases.ChinaDeduction2023Audit.annualTax_mono' depends on axioms: [propext, Quot.sound]
info: LawDiff/Cases/ChinaDeduction2023Audit.lean:130:0: 'LawDiff.Cases.ChinaDeduction2023Audit.newExact_le_oldExact' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LawDiff/Cases/ChinaDeduction2023Audit.lean:131:0: 'LawDiff.Cases.ChinaDeduction2023Audit.mainReport_impact_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LawDiff/Cases/ChinaDeduction2023Audit.lean:132:0: 'LawDiff.Cases.ChinaDeduction2023Audit.crossBandFacts_inputs' depends on axioms: [propext, Quot.sound]
info: LawDiff/Cases/ChinaDeduction2023Audit.lean:133:0: 'LawDiff.Cases.ChinaDeduction2023Audit.crossBandFacts_result' depends on axioms: [propext, Classical.choice, Quot.sound]
Build completed successfully (13 jobs).
```

## 投稿研究补充：Bp 基线

**已核验。** [PriorityHeadCompile.lean](LawDiff/Law/PriorityHeadCompile.lean) 已接入库入口。Bp 独立编译每个版本的一层严格最高优先级表头，再调用现有 B1。已核验的定理涵盖单版本求值、与来源 B0 和 M 的完整内容等价、覆盖精确性、生效条目的旧值／新值／可选差额，以及 M 检查成功时两侧编译树的形状。[基线设计](docs/DECISIONS.md#独立优先级编译基线-bp)

开始时位于 `main`，HEAD 为 `bf8d4d38513a2861afb8e44693aff4845974fdb1`。已有未提交修改涉及 `LegalDiff_Implementation_Tasks.md`、`README.md`、`STATUS.md`、`cases/real/china_deduction_2023/model_notes.md` 和 `docs/DECISIONS.md`。已有未跟踪项包括法国 AAH 的 `audit_task.md`、`sources.md`，`.lake/`，以及 `LawDiff_Contribution_Brief_2026-12-11.md`、`LawDiff_Next_Work_2026-12-11.md` 和各自的 `:Zone.Identifier` 文件。本次在进度和决策文件中仅插入 Bp 记录。

使用 `leanprover/lean4:v4.24.0` 在仓库根目录执行 `/home/hhr/.elan/bin/lake build +LawDiff.Law.PriorityHeadCompile`。首次退出码为 `1`，`compilePriorityHead_of_strict` 的证明留下未解目标。修正时先用 `List.all_eq_true` 将逐项严格优先级前提转为布尔检查成功，再化简编译分支。相同命令重查退出码为 `0`。遍历计数、端到端耗时仍待评价。

```text
ℹ [12/12] Built LawDiff.Law.PriorityHeadCompile (557ms)
info: LawDiff/Law/PriorityHeadCompile.lean:82:0: 'LawDiff.Law.compilePriorityHead_of_strict' depends on axioms: [propext, Quot.sound]
info: LawDiff/Law/PriorityHeadCompile.lean:83:0: 'LawDiff.Law.compilePriorityHead_correct' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LawDiff/Law/PriorityHeadCompile.lean:84:0: 'LawDiff.Law.compilePriorityHead_of_canMaskHead' depends on axioms: [propext, Quot.sound]
info: LawDiff/Law/PriorityHeadCompile.lean:85:0: 'LawDiff.Law.priorityHeadRulesDiff_content' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LawDiff/Law/PriorityHeadCompile.lean:86:0: 'LawDiff.Law.priorityHeadRulesDiff_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LawDiff/Law/PriorityHeadCompile.lean:87:0: 'LawDiff.Law.priorityHeadRulesDiff_entry_correct' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LawDiff/Law/PriorityHeadCompile.lean:88:0: 'LawDiff.Law.priorityHeadRulesDiff_masked_content' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LawDiff/Law/PriorityHeadCompile.lean:89:0: 'LawDiff.Law.priorityHeadRulesDiff_simplified_masked_content' depends on axioms: [propext, Classical.choice, Quot.sound]
Build completed successfully (12 jobs).
```

**阶段 9C1 任务规格已完成**（2026-12-11）。选定 OpenFisca-France #2218 的法国 AAH 过渡保护审计。9C2 的后续核验见本页首节。

**阶段 9B1 已核验**。2023 年照护扣除的精确年度税额模型、紧凑 B0/B1 报告及主报告正确性证明已通过 Lean 4.24.0 定向检查。

**阶段 9A 文档已完成**（2026-12-11）。2023 年三岁以下婴幼儿照护扣除的年度规格已整理，最终税额的整分规则待补证。

**阶段 8B 已核验**（2026-12-11）。来源层共同严格最高优先级头规则的单次消去已通过定向 Lean 核验，覆盖完整报告内容、合成补贴的保护规则与同级个税规则的回退。

**阶段 8A 已核验**（2026-12-11）。普通成对遍历 B1 的完整内容等价、逐条正确性及两个案例绑定已通过 Lean 核验。

**阶段 7B1 已核验**（2026-12-11）。本阶段观察整分转换前的精确公式税额。阶段 7B2 的最终税额整分规则仍待补证。

**阶段 6 已核验**（2026-12-11）。通用简化保持覆盖和完整条目内容。阶段 4 的 15 条报告已自动简化为 2 条，两条差额和非空见证均已核验。

| 阶段 | 交付 | 状态 |
| --- | --- | --- |
| 0 | 研究规格、决策、相关工作、执行约定与合成案例预期 | 阶段 0 已完成 |
| 1 | Lean 工具链、核心语法与解释器 | 已通过 Lean 类型检查 |
| 2 | 路径提取、路径正确性和覆盖证明 | 已核验 |
| 3 | 通用原始差分、集合精确性和条目正确性 | 已核验 |
| 4 | 合成案例建模、报告绑定与个案证明 | 已核验 |
| 5 | 显式优先级规则及编译保持证明 | 已核验 |
| 6 | 报告简化及保持证明 | 已核验 |
| 7A | 2018 年真实案例的法源与建模规格 | 法源与规则已整理，最终税额整分规则待补证，规格未冻结 |
| 7B1 | 精确公式税额差分、语义证明与报告导出代码 | 已核验 |
| 7B2 | 最终整分税额模型与完整报告 | 未开始，历史整分规则待补证 |
| 8A | 普通成对遍历 B1、内容等价与结构计数 | 已核验 |
| 8B | 共同严格最高优先级头规则的单次消去及保持证明 | 已核验 |
| 9A | 2023 年照护扣除的法源与建模规格 | 文档已完成，最终整分依据待补证 |
| 9B1 | 2023 年照护扣除的精确年度税额与差分报告 | 已核验 |
| 9 后续 | 2023 年度最终整分税额 | 年度整分依据待补证 |
| 9C1 | 法国 AAH 独立改版审计选题与任务规格 | 文档已完成 |
| 9C2 | 法国 AAH 首月模型、两份报告与保护结论 | 精确转写已核验。家庭取证、固定快照数值对照及独立评阅待开展 |
| 10 | 固定评价方案和记录入口 | 首批方案与原生记录入口已完成 |
| 11A | 执行已固定的评价 | 首批 16 个配置全部完成 |
| 11B | 基于实际证据的论文与复现说明 | 未开始 |

## 阶段 9C1 · 独立改版审计规格（已完成）

已登记法国 AAH 2023 年 10 月过渡法源、OpenFisca-France 的两个不可变提交、上游 issue、PR 与测试期望。固定主问题为切换月既有受益人的同月旧法保底。后续以同一组五字段分别审查软件改版与法律底线。2023 年照护案例的文档已统一表述为五段实现等于月份区间交集长度。[版本与法源](cases/real/fr_aah_2023_transition/sources.md) · [审计规格与待取证事项](cases/real/fr_aah_2023_transition/audit_task.md)

9C1 只检索、阅读和编辑文档。9C2 后续已完成转写与证明，跨语言数值核对及实际使用者评阅待开展。

## 阶段 9B1 · 精确年度税额与差分报告（已核验）

- 已接入库入口和[案例模块](LawDiff/Cases/ChinaDeduction2023Exact.lean)。`Valid` 与家庭外部契约沿用 9A。收入和共同扣除以分计，输出是年度公式税额及新减旧差额，单位为百分之一分。
- `monthsByBirth_correct`、`eligibleMonths_bounds` 和 `deductionTree_eval` 连接月份交集、分段和份额。两个版本各用自己的年度扣除选税档。`oldRules_eq_tree`、`newRules_eq_tree`、`compiled_eq_compact` 连接来源规则和两种树。`sourceMask_fallback` 记录同级规则的 M 回退。
- 主报告为 `mainReport := simplifyReport pairedReport`。`mainReport_exact` 与 `mainReport_entry_correct` 陈述有效域内的命中和逐条完整金额语义。`simplifiedReports_content`、`mainReport_source_content` 连接简化 B0 与来源差分。`precisionFacts_result` 将百分之一分的精度例绑定到实际五字段输入及两棵树。
- 定向核验使用 `leanprover/lean4:v4.24.0`，在仓库根目录执行 `/home/hhr/.elan/bin/lake build +LawDiff` 一次，退出码为 `0`。案例模块与库入口均构建成功，无需修正源码。依赖模块 `MaskedDiff.lean` 重放了三条关于 `List.filter_cons` 的既有未使用参数提示（第 30、51、58 行）。
- 下方保留本案例的 23 条公理依赖输出和构建结束行。报告导出及规模统计未执行。2023 年度最终整分依据仍待补证。[建模记录](cases/real/china_deduction_2023/model_notes.md)

```text
ℹ [20/21] Built LawDiff.Cases.ChinaDeduction2023Exact (5.1s)
info: LawDiff/Cases/ChinaDeduction2023Exact.lean:391:0: 'LawDiff.Cases.ChinaDeduction2023Exact.monthsByBirth_correct' depends on axioms: [propext, Quot.sound]
info: LawDiff/Cases/ChinaDeduction2023Exact.lean:392:0: 'LawDiff.Cases.ChinaDeduction2023Exact.eligibleMonths_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LawDiff/Cases/ChinaDeduction2023Exact.lean:393:0: 'LawDiff.Cases.ChinaDeduction2023Exact.deductionTree_eval' depends on axioms: [propext, Quot.sound]
info: LawDiff/Cases/ChinaDeduction2023Exact.lean:394:0: 'LawDiff.Cases.ChinaDeduction2023Exact.deduction_doubles' depends on axioms: [propext]
info: LawDiff/Cases/ChinaDeduction2023Exact.lean:395:0: 'LawDiff.Cases.ChinaDeduction2023Exact.deduction_zero' depends on axioms: [propext]
info: LawDiff/Cases/ChinaDeduction2023Exact.lean:396:0: 'LawDiff.Cases.ChinaDeduction2023Exact.oldRules_eq_tree' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LawDiff/Cases/ChinaDeduction2023Exact.lean:397:0: 'LawDiff.Cases.ChinaDeduction2023Exact.newRules_eq_tree' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LawDiff/Cases/ChinaDeduction2023Exact.lean:398:0: 'LawDiff.Cases.ChinaDeduction2023Exact.source_formula_amounts' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: LawDiff/Cases/ChinaDeduction2023Exact.lean:399:0: 'LawDiff.Cases.ChinaDeduction2023Exact.tax_without_care_deduction' depends on axioms: [propext, Quot.sound]
info: LawDiff/Cases/ChinaDeduction2023Exact.lean:400:0: 'LawDiff.Cases.ChinaDeduction2023Exact.compiled_eq_compact' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LawDiff/Cases/ChinaDeduction2023Exact.lean:401:0: 'LawDiff.Cases.ChinaDeduction2023Exact.oldTree_eval' depends on axioms: [propext, Quot.sound]
info: LawDiff/Cases/ChinaDeduction2023Exact.lean:402:0: 'LawDiff.Cases.ChinaDeduction2023Exact.newTree_eval' depends on axioms: [propext, Quot.sound]
info: LawDiff/Cases/ChinaDeduction2023Exact.lean:403:0: 'LawDiff.Cases.ChinaDeduction2023Exact.sourceMask_fallback' depends on axioms: [propext, Quot.sound]
info: LawDiff/Cases/ChinaDeduction2023Exact.lean:404:0: 'LawDiff.Cases.ChinaDeduction2023Exact.pairedReport_content' depends on axioms: [propext, Quot.sound]
info: LawDiff/Cases/ChinaDeduction2023Exact.lean:405:0: 'LawDiff.Cases.ChinaDeduction2023Exact.simplifiedReports_content' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: LawDiff/Cases/ChinaDeduction2023Exact.lean:406:0: 'LawDiff.Cases.ChinaDeduction2023Exact.mainReport_source_content' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: LawDiff/Cases/ChinaDeduction2023Exact.lean:407:0: 'LawDiff.Cases.ChinaDeduction2023Exact.mainReport_source_holds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: LawDiff/Cases/ChinaDeduction2023Exact.lean:408:0: 'LawDiff.Cases.ChinaDeduction2023Exact.mainReport_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LawDiff/Cases/ChinaDeduction2023Exact.lean:409:0: 'LawDiff.Cases.ChinaDeduction2023Exact.mainReport_entry_correct' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: LawDiff/Cases/ChinaDeduction2023Exact.lean:410:0: 'LawDiff.Cases.ChinaDeduction2023Exact.april2020_months' does not depend on any axioms
info: LawDiff/Cases/ChinaDeduction2023Exact.lean:411:0: 'LawDiff.Cases.ChinaDeduction2023Exact.april2020_half' depends on axioms: [propext, Quot.sound]
info: LawDiff/Cases/ChinaDeduction2023Exact.lean:412:0: 'LawDiff.Cases.ChinaDeduction2023Exact.precision_17' depends on axioms: [propext, Quot.sound]
info: LawDiff/Cases/ChinaDeduction2023Exact.lean:413:0: 'LawDiff.Cases.ChinaDeduction2023Exact.precisionFacts_result' depends on axioms: [propext, Quot.sound]
✔ [21/21] Built LawDiff (293ms)
Build completed successfully (21 jobs).
```

## 阶段 9A · 2023 年照护扣除法源与规格（文档已完成）

[法源登记](cases/real/china_deduction_2023/sources.md)核对了照护扣除从设立到调整的文本、合格月份、父母分配、2023 年度汇算公告及其年度税表、申报表。[建模规格](cases/real/china_deduction_2023/model_notes.md)固定一名居民父母的年度观察量、五个输入、规则映射、证明义务和人工核对情形。

现有语言可以实现资格月份、定额分配、年度税基及精确公式税额。最终整分税额仍缺第 35 行不足一分时转换环节、方向与恰半分处理的依据。历史月份和年度分配目前均有来源。只完成官方资料检索、仓库阅读和文档编辑。Lean 实现、构建、测试、导出、计数、性能实验均未执行。在该次 9A 交付时，独立迁移案例尚未开始。

## 阶段 8B · 来源规则表头剪枝（已核验）

[来源层实现](LawDiff/Law/MaskedDiff.lean)增加 B1 入口 `pairedRulesDiff` 和 M 入口 `maskedRulesDiff`。M 对两个表头做一次检查，通过时只编译尾表，并以共同头守卫的否定限制 B1 报告。其余情况对整表调用 B1。带记录的入口 `maskedRulesDiffWithStats` 返回实际分支、检查结果投影、两侧编译规则数和此次 B1 调用的 `PairStats`。

| 已核验的定理 | 陈述或用途 |
| --- | --- |
| `evalRules_head_inactive`、`evalRules_head_strict` | 从适用规则筛选、最高优先级和同级共识分别推出移除未命中头、命中时唯一胜出。 |
| `restrictReport_content` | 受限报告有三元组见证，当且仅当限制守卫成立且原报告有同一见证。 |
| `maskedRulesDiff_content`、`maskedRulesDiff_paired_content` | 对所有输入和来源列表，M 与来源 B0、B1 分别保持完整条目内容。 |
| `maskedRulesDiff_exact`、`maskedRulesDiff_entry_correct` | 命中当且仅当两个来源解释结果不同。每条成立记录的两侧结果和完整可选差额对应这两个来源求值。 |
| `maskedRulesDiff_simplified_content`、`maskedRulesDiff_fallback` | 三者共同简化后保持内容等价。检查失败时 M 直接返回来源 B1 的原始列表。 |

[案例绑定](LawDiff/Cases/MaskedRules.lean)直接使用既有来源列表。补贴的共同保护规则通过检查，原始和简化的 M 报告分别对应既有 `D`、两侧金额及以分计的新减旧。个税两侧税档均为优先级 0，以头检查失败及通用回退等式衔接来源 B1。该等式的证明无需展开两份默认编译报告。

### 定向 Lean 核验

在 `/home/hhr/LawDiff` 使用 `leanprover/lean4:v4.24.0` 执行一次定向构建。

```sh
/home/hhr/.elan/bin/lake build +LawDiff
```

退出码为 `0`，末行为 `Build completed successfully (20 jobs).`。Lake 复用了现有构建产物，两个阶段 8B 模块均标为 `Replayed`。输出包含 9 个通用定理、5 个合成补贴定理和 3 个个税定理的公理依赖。主定理 `maskedRulesDiff_content`、覆盖精确性、逐条正确性及共同简化后的内容等价均依赖 `propext`、`Classical.choice` 和 `Quot.sound`。补贴头检查通过与个税头检查失败的定理各只依赖 `propext`。个税完整来源 B1 回退等式依赖 `propext` 和 `Quot.sound`。

Lean 在 `LawDiff/Law/MaskedDiff.lean` 的第 30、51、58 行分别提示 `List.filter_cons` 为未使用的 `simp` 参数。本次无需修改 Lean 源码，首次成功后结束构建，仅同步 README 和阶段记录。结构计数、报告导出及性能评价均未执行。

<details>
<summary>本次定向构建的完整原始输出</summary>

```text
ℹ [4/20] Replayed LawDiff.Core.Paths
info: LawDiff/Core/Paths.lean:57:0: 'LawDiff.Core.paths_sound' depends on axioms: [propext, Quot.sound]
info: LawDiff/Core/Paths.lean:58:0: 'LawDiff.Core.paths_complete' depends on axioms: [propext, Quot.sound]
ℹ [6/20] Replayed LawDiff.Diff.Raw
info: LawDiff/Diff/Raw.lean:78:0: 'LawDiff.Diff.leafDifferent_correct' depends on axioms: [propext]
info: LawDiff/Diff/Raw.lean:79:0: 'LawDiff.Diff.rawDiff_exact' depends on axioms: [propext, Quot.sound]
info: LawDiff/Diff/Raw.lean:80:0: 'LawDiff.Diff.rawDiff_entry_correct' depends on axioms: [propext, Quot.sound]
ℹ [7/20] Replayed LawDiff.Cases.TransitionalBenefit
info: LawDiff/Cases/TransitionalBenefit.lean:138:0: 'LawDiff.Cases.TransitionalBenefit.oldTree_eval' depends on axioms: [propext, Quot.sound]
info: LawDiff/Cases/TransitionalBenefit.lean:139:0: 'LawDiff.Cases.TransitionalBenefit.newTree_eval' depends on axioms: [propext, Quot.sound]
info: LawDiff/Cases/TransitionalBenefit.lean:140:0: 'LawDiff.Cases.TransitionalBenefit.caseReport_exact' depends on axioms: [propext, Quot.sound]
info: LawDiff/Cases/TransitionalBenefit.lean:141:0: 'LawDiff.Cases.TransitionalBenefit.caseReport_entry_correct' depends on axioms: [propext, Quot.sound]
info: LawDiff/Cases/TransitionalBenefit.lean:142:0: 'LawDiff.Cases.TransitionalBenefit.report_iff_D' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LawDiff/Cases/TransitionalBenefit.lean:143:0: 'LawDiff.Cases.TransitionalBenefit.region1_amounts' depends on axioms: [propext, Quot.sound]
info: LawDiff/Cases/TransitionalBenefit.lean:144:0: 'LawDiff.Cases.TransitionalBenefit.region2_amounts' depends on axioms: [propext, Quot.sound]
info: LawDiff/Cases/TransitionalBenefit.lean:145:0: 'LawDiff.Cases.TransitionalBenefit.unchanged_outside' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LawDiff/Cases/TransitionalBenefit.lean:146:0: 'LawDiff.Cases.TransitionalBenefit.region1_witness' depends on axioms: [propext]
info: LawDiff/Cases/TransitionalBenefit.lean:147:0: 'LawDiff.Cases.TransitionalBenefit.region2_witness' depends on axioms: [propext]
ℹ [9/20] Replayed LawDiff.Law.Compile
info: LawDiff/Law/Compile.lean:71:0: 'LawDiff.Law.compileRules_correct' depends on axioms: [propext, Quot.sound]
info: LawDiff/Law/Compile.lean:72:0: 'LawDiff.Law.rulesDiff_exact' depends on axioms: [propext, Quot.sound]
info: LawDiff/Law/Compile.lean:73:0: 'LawDiff.Law.rulesDiff_entry_correct' depends on axioms: [propext, Quot.sound]
ℹ [10/20] Replayed LawDiff.Cases.TransitionalBenefitRules
info: LawDiff/Cases/TransitionalBenefitRules.lean:102:0: 'LawDiff.Cases.TransitionalBenefitRules.oldRules_eq_tree' depends on axioms: [propext]
info: LawDiff/Cases/TransitionalBenefitRules.lean:103:0: 'LawDiff.Cases.TransitionalBenefitRules.newRules_eq_tree' depends on axioms: [propext]
info: LawDiff/Cases/TransitionalBenefitRules.lean:104:0: 'LawDiff.Cases.TransitionalBenefitRules.ruleCaseReport_iff_caseReport' depends on axioms: [propext, Quot.sound]
info: LawDiff/Cases/TransitionalBenefitRules.lean:105:0: 'LawDiff.Cases.TransitionalBenefitRules.ruleCaseReport_iff_D' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LawDiff/Cases/TransitionalBenefitRules.lean:106:0: 'LawDiff.Cases.TransitionalBenefitRules.ruleCaseReport_entry_correct' depends on axioms: [propext, Quot.sound]
ℹ [11/20] Replayed LawDiff.Diff.Simplify
info: LawDiff/Diff/Simplify.lean:389:0: 'LawDiff.Diff.simplifyExpr_correct' depends on axioms: [propext, Quot.sound]
info: LawDiff/Diff/Simplify.lean:390:0: 'LawDiff.Diff.simplifyGuard_correct' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LawDiff/Diff/Simplify.lean:391:0: 'LawDiff.Diff.guardUnsat_sound' depends on axioms: [propext, Quot.sound]
info: LawDiff/Diff/Simplify.lean:392:0: 'LawDiff.Diff.simplifyReport_content' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LawDiff/Diff/Simplify.lean:393:0: 'LawDiff.Diff.simplifyReport_holds' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LawDiff/Diff/Simplify.lean:394:0: 'LawDiff.Diff.simplifyReport_entry_correct' depends on axioms: [propext, Classical.choice, Quot.sound]
ℹ [12/20] Replayed LawDiff.Cases.TransitionalBenefitSimplified
info: LawDiff/Cases/TransitionalBenefitSimplified.lean:36:0: 'LawDiff.Cases.TransitionalBenefit.simplified_iff_D' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LawDiff/Cases/TransitionalBenefitSimplified.lean:37:0: 'LawDiff.Cases.TransitionalBenefit.simplified_entry_correct' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LawDiff/Cases/TransitionalBenefitSimplified.lean:38:0: 'LawDiff.Cases.TransitionalBenefit.simplified_deltas' depends on axioms: [propext, Quot.sound]
info: LawDiff/Cases/TransitionalBenefitSimplified.lean:39:0: 'LawDiff.Cases.TransitionalBenefit.simplified_witnesses' depends on axioms: [propext, Quot.sound]
ℹ [15/20] Replayed LawDiff.Cases.ChinaIIT2018Exact
info: LawDiff/Cases/ChinaIIT2018Exact.lean:271:0: 'LawDiff.Cases.ChinaIIT2018Exact.oldRules_eq_tree' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LawDiff/Cases/ChinaIIT2018Exact.lean:272:0: 'LawDiff.Cases.ChinaIIT2018Exact.newRules_eq_tree' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LawDiff/Cases/ChinaIIT2018Exact.lean:273:0: 'LawDiff.Cases.ChinaIIT2018Exact.oldTree_eval' depends on axioms: [propext]
info: LawDiff/Cases/ChinaIIT2018Exact.lean:274:0: 'LawDiff.Cases.ChinaIIT2018Exact.newTree_eval' depends on axioms: [propext]
info: LawDiff/Cases/ChinaIIT2018Exact.lean:275:0: 'LawDiff.Cases.ChinaIIT2018Exact.formula_amounts' depends on axioms: [propext]
info: LawDiff/Cases/ChinaIIT2018Exact.lean:276:0: 'LawDiff.Cases.ChinaIIT2018Exact.rawReport_iff_rulesDiff' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LawDiff/Cases/ChinaIIT2018Exact.lean:277:0: 'LawDiff.Cases.ChinaIIT2018Exact.rawReport_exact' depends on axioms: [propext, Quot.sound]
info: LawDiff/Cases/ChinaIIT2018Exact.lean:278:0: 'LawDiff.Cases.ChinaIIT2018Exact.rawReport_entry_correct' depends on axioms: [propext, Quot.sound]
info: LawDiff/Cases/ChinaIIT2018Exact.lean:279:0: 'LawDiff.Cases.ChinaIIT2018Exact.simplifiedReport_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LawDiff/Cases/ChinaIIT2018Exact.lean:280:0: 'LawDiff.Cases.ChinaIIT2018Exact.simplifiedReport_entry_correct' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: LawDiff/Cases/ChinaIIT2018Exact.lean:281:0: 'LawDiff.Cases.ChinaIIT2018Exact.precision_350017' depends on axioms: [propext]
info: LawDiff/Cases/ChinaIIT2018Exact.lean:282:0: 'LawDiff.Cases.ChinaIIT2018Exact.commonConversion_ne' does not depend on any axioms
ℹ [16/20] Replayed LawDiff.Diff.Paired
info: LawDiff/Diff/Paired.lean:168:0: 'LawDiff.Diff.pairedDiff_content' depends on axioms: [propext, Quot.sound]
info: LawDiff/Diff/Paired.lean:169:0: 'LawDiff.Diff.pairedDiff_holds_iff_raw' depends on axioms: [propext, Quot.sound]
info: LawDiff/Diff/Paired.lean:170:0: 'LawDiff.Diff.pairedDiff_exact' depends on axioms: [propext, Quot.sound]
info: LawDiff/Diff/Paired.lean:171:0: 'LawDiff.Diff.pairedDiff_entry_correct' depends on axioms: [propext, Quot.sound]
info: LawDiff/Diff/Paired.lean:172:0: 'LawDiff.Diff.pairedDiff_simplified_content' depends on axioms: [propext, Classical.choice, Quot.sound]
ℹ [17/20] Replayed LawDiff.Cases.Paired
info: LawDiff/Cases/Paired.lean:46:0: 'LawDiff.Cases.TransitionalBenefit.pairedReport_iff_B0' depends on axioms: [propext, Quot.sound]
info: LawDiff/Cases/Paired.lean:47:0: 'LawDiff.Cases.TransitionalBenefit.pairedReport_iff_D' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LawDiff/Cases/Paired.lean:48:0: 'LawDiff.Cases.TransitionalBenefit.pairedReport_amounts' depends on axioms: [propext, Quot.sound]
info: LawDiff/Cases/Paired.lean:49:0: 'LawDiff.Cases.TransitionalBenefit.simplifiedPairedReport_iff_D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: LawDiff/Cases/Paired.lean:50:0: 'LawDiff.Cases.TransitionalBenefit.simplifiedPairedReport_amounts' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: LawDiff/Cases/Paired.lean:51:0: 'LawDiff.Cases.TransitionalBenefit.simplifiedPairedReport_content' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: LawDiff/Cases/Paired.lean:86:0: 'LawDiff.Cases.ChinaIIT2018Exact.pairedReport_iff_B0' depends on axioms: [propext, Quot.sound]
info: LawDiff/Cases/Paired.lean:87:0: 'LawDiff.Cases.ChinaIIT2018Exact.pairedReport_exact' depends on axioms: [propext, Quot.sound]
info: LawDiff/Cases/Paired.lean:88:0: 'LawDiff.Cases.ChinaIIT2018Exact.pairedReport_amounts' depends on axioms: [propext, Quot.sound]
info: LawDiff/Cases/Paired.lean:89:0: 'LawDiff.Cases.ChinaIIT2018Exact.simplifiedPairedReport_exact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: LawDiff/Cases/Paired.lean:90:0: 'LawDiff.Cases.ChinaIIT2018Exact.simplifiedPairedReport_amounts' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: LawDiff/Cases/Paired.lean:91:0: 'LawDiff.Cases.ChinaIIT2018Exact.simplifiedPairedReport_content' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
⚠ [18/20] Replayed LawDiff.Law.MaskedDiff
warning: LawDiff/Law/MaskedDiff.lean:30:31: This simp argument is unused:
  List.filter_cons

Hint: Omit it from the simp argument list.
  simp [evalRules, applicable, L̵i̵s̵t̵.̵f̵i̵l̵t̵e̵r̵_̵c̵o̵n̵s̵,̵ ̵miss]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
warning: LawDiff/Law/MaskedDiff.lean:51:70: This simp argument is unused:
  List.filter_cons

Hint: Omit it from the simp argument list.
  simp [topRules, List.foldl_cons, foldMax_below rs a.priority below, L̵i̵s̵t̵.̵f̵i̵l̵t̵e̵r̵_̵c̵o̵n̵s̵,̵ ̵drop]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
warning: LawDiff/Law/MaskedDiff.lean:58:22: This simp argument is unused:
  List.filter_cons

Hint: Omit it from the simp argument list.
  simp [applicable, L̵i̵s̵t̵.̵f̵i̵l̵t̵e̵r̵_̵c̵o̵n̵s̵,̵ ̵hit]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
info: LawDiff/Law/MaskedDiff.lean:198:0: 'LawDiff.Law.evalRules_head_inactive' depends on axioms: [propext]
info: LawDiff/Law/MaskedDiff.lean:199:0: 'LawDiff.Law.evalRules_head_strict' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LawDiff/Law/MaskedDiff.lean:200:0: 'LawDiff.Law.restrictReport_content' depends on axioms: [propext, Quot.sound]
info: LawDiff/Law/MaskedDiff.lean:201:0: 'LawDiff.Law.maskedRulesDiff_fallback' depends on axioms: [propext, Quot.sound]
info: LawDiff/Law/MaskedDiff.lean:202:0: 'LawDiff.Law.maskedRulesDiff_content' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LawDiff/Law/MaskedDiff.lean:203:0: 'LawDiff.Law.maskedRulesDiff_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LawDiff/Law/MaskedDiff.lean:204:0: 'LawDiff.Law.maskedRulesDiff_entry_correct' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LawDiff/Law/MaskedDiff.lean:205:0: 'LawDiff.Law.maskedRulesDiff_paired_content' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LawDiff/Law/MaskedDiff.lean:206:0: 'LawDiff.Law.maskedRulesDiff_simplified_content' depends on axioms: [propext, Classical.choice, Quot.sound]
ℹ [19/20] Replayed LawDiff.Cases.MaskedRules
info: LawDiff/Cases/MaskedRules.lean:38:0: 'LawDiff.Cases.TransitionalBenefitRules.commonHead_passes' depends on axioms: [propext]
info: LawDiff/Cases/MaskedRules.lean:39:0: 'LawDiff.Cases.TransitionalBenefitRules.maskedReport_iff_D' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LawDiff/Cases/MaskedRules.lean:40:0: 'LawDiff.Cases.TransitionalBenefitRules.maskedReport_amounts' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LawDiff/Cases/MaskedRules.lean:41:0: 'LawDiff.Cases.TransitionalBenefitRules.simplifiedMaskedReport_iff_D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: LawDiff/Cases/MaskedRules.lean:42:0: 'LawDiff.Cases.TransitionalBenefitRules.simplifiedMaskedReport_amounts' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: LawDiff/Cases/MaskedRules.lean:60:0: 'LawDiff.Cases.ChinaIIT2018Exact.band_priorities_zero' depends on axioms: [propext]
info: LawDiff/Cases/MaskedRules.lean:61:0: 'LawDiff.Cases.ChinaIIT2018Exact.commonHead_fails' depends on axioms: [propext]
info: LawDiff/Cases/MaskedRules.lean:62:0: 'LawDiff.Cases.ChinaIIT2018Exact.maskedReport_fallback' depends on axioms: [propext, Quot.sound]
Build completed successfully (20 jobs).
```

</details>

## 阶段 8A · 普通成对遍历（已核验）

[通用实现](LawDiff/Diff/Paired.lean)提供 `pairedDiff` 和同时返回计数的 `pairedDiffWithStats`。相同子树剪枝，相同守卫同步，其余旧侧优先展开。终止度量是两侧剩余节点数之和。计数记录访问节点对、相同子树剪枝、实际同步分支和简化前生成条目。

`pairedDiff_content` 对任意树和整数输入给出 B1 与 B0 的完整内容等价。`pairedDiff_exact` 及 `pairedDiff_entry_correct` 分别对应覆盖与每条成立记录的旧、新结果及完整 Option 差额。`pairedDiff_simplified_content` 对应共同简化后的内容等价。[案例模块](LawDiff/Cases/Paired.lean)给出补贴的 D、以分计的两侧金额与差额，以及个税的季度有效域、以百分之一分计的两侧精确税额与差额。案例树和已有报告沿用原定义。

### 定向 Lean 核验

在 `/home/hhr/LawDiff` 使用 `leanprover/lean4:v4.24.0` 两次执行同一命令。

```sh
/home/hhr/.elan/bin/lake build +LawDiff
```

| 执行 | 退出码 | 结果 |
| --- | ---: | --- |
| 首次构建 | 1 | `LawDiff/Diff/Paired.lean:113:12: unsolved goals`。共享守卫相等且两侧子树不完全相同时，守卫真、假两支都留下了关于合并报告的目标。 |
| 定向重查 | 0 | `LawDiff.Diff.Paired`、`LawDiff.Cases.Paired` 和库入口构建成功，首次成功后停止。 |

仅修正 [`visit_content` 的共同守卫分支](LawDiff/Diff/Paired.lean#L113)：先对该守卫在输入上的真值分支，再用 `branch_content` 将列表连接的内容见证拆为两个子报告的见证，应用对应的归纳假设。遍历、计数、定理陈述及案例模型均沿用上一轮定义。

成功构建打印 5 个通用定理及两个案例各 6 个定理的公理依赖。原始 B1 的完整内容等价、覆盖等价、差异覆盖精确性和逐条结果正确性依赖 `propext`、`Quot.sound`；两种报告共同简化后的内容等价还依赖 `Classical.choice`。本轮同步 README 和项目状态，未执行报告导出、结构计数、测试、基准或实验。阶段 7B2 的历史整分依据待补证，阶段 8B 未开始。

<details>
<summary>定向重查的完整原始输出</summary>

```text
ℹ [4/18] Replayed LawDiff.Core.Paths
info: LawDiff/Core/Paths.lean:57:0: 'LawDiff.Core.paths_sound' depends on axioms: [propext, Quot.sound]
info: LawDiff/Core/Paths.lean:58:0: 'LawDiff.Core.paths_complete' depends on axioms: [propext, Quot.sound]
ℹ [6/18] Replayed LawDiff.Diff.Raw
info: LawDiff/Diff/Raw.lean:78:0: 'LawDiff.Diff.leafDifferent_correct' depends on axioms: [propext]
info: LawDiff/Diff/Raw.lean:79:0: 'LawDiff.Diff.rawDiff_exact' depends on axioms: [propext, Quot.sound]
info: LawDiff/Diff/Raw.lean:80:0: 'LawDiff.Diff.rawDiff_entry_correct' depends on axioms: [propext, Quot.sound]
ℹ [7/18] Replayed LawDiff.Cases.TransitionalBenefit
info: LawDiff/Cases/TransitionalBenefit.lean:138:0: 'LawDiff.Cases.TransitionalBenefit.oldTree_eval' depends on axioms: [propext, Quot.sound]
info: LawDiff/Cases/TransitionalBenefit.lean:139:0: 'LawDiff.Cases.TransitionalBenefit.newTree_eval' depends on axioms: [propext, Quot.sound]
info: LawDiff/Cases/TransitionalBenefit.lean:140:0: 'LawDiff.Cases.TransitionalBenefit.caseReport_exact' depends on axioms: [propext, Quot.sound]
info: LawDiff/Cases/TransitionalBenefit.lean:141:0: 'LawDiff.Cases.TransitionalBenefit.caseReport_entry_correct' depends on axioms: [propext, Quot.sound]
info: LawDiff/Cases/TransitionalBenefit.lean:142:0: 'LawDiff.Cases.TransitionalBenefit.report_iff_D' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LawDiff/Cases/TransitionalBenefit.lean:143:0: 'LawDiff.Cases.TransitionalBenefit.region1_amounts' depends on axioms: [propext, Quot.sound]
info: LawDiff/Cases/TransitionalBenefit.lean:144:0: 'LawDiff.Cases.TransitionalBenefit.region2_amounts' depends on axioms: [propext, Quot.sound]
info: LawDiff/Cases/TransitionalBenefit.lean:145:0: 'LawDiff.Cases.TransitionalBenefit.unchanged_outside' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LawDiff/Cases/TransitionalBenefit.lean:146:0: 'LawDiff.Cases.TransitionalBenefit.region1_witness' depends on axioms: [propext]
info: LawDiff/Cases/TransitionalBenefit.lean:147:0: 'LawDiff.Cases.TransitionalBenefit.region2_witness' depends on axioms: [propext]
ℹ [9/18] Replayed LawDiff.Law.Compile
info: LawDiff/Law/Compile.lean:71:0: 'LawDiff.Law.compileRules_correct' depends on axioms: [propext, Quot.sound]
info: LawDiff/Law/Compile.lean:72:0: 'LawDiff.Law.rulesDiff_exact' depends on axioms: [propext, Quot.sound]
info: LawDiff/Law/Compile.lean:73:0: 'LawDiff.Law.rulesDiff_entry_correct' depends on axioms: [propext, Quot.sound]
ℹ [10/18] Replayed LawDiff.Cases.TransitionalBenefitRules
info: LawDiff/Cases/TransitionalBenefitRules.lean:102:0: 'LawDiff.Cases.TransitionalBenefitRules.oldRules_eq_tree' depends on axioms: [propext]
info: LawDiff/Cases/TransitionalBenefitRules.lean:103:0: 'LawDiff.Cases.TransitionalBenefitRules.newRules_eq_tree' depends on axioms: [propext]
info: LawDiff/Cases/TransitionalBenefitRules.lean:104:0: 'LawDiff.Cases.TransitionalBenefitRules.ruleCaseReport_iff_caseReport' depends on axioms: [propext, Quot.sound]
info: LawDiff/Cases/TransitionalBenefitRules.lean:105:0: 'LawDiff.Cases.TransitionalBenefitRules.ruleCaseReport_iff_D' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LawDiff/Cases/TransitionalBenefitRules.lean:106:0: 'LawDiff.Cases.TransitionalBenefitRules.ruleCaseReport_entry_correct' depends on axioms: [propext, Quot.sound]
ℹ [11/18] Replayed LawDiff.Diff.Simplify
info: LawDiff/Diff/Simplify.lean:389:0: 'LawDiff.Diff.simplifyExpr_correct' depends on axioms: [propext, Quot.sound]
info: LawDiff/Diff/Simplify.lean:390:0: 'LawDiff.Diff.simplifyGuard_correct' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LawDiff/Diff/Simplify.lean:391:0: 'LawDiff.Diff.guardUnsat_sound' depends on axioms: [propext, Quot.sound]
info: LawDiff/Diff/Simplify.lean:392:0: 'LawDiff.Diff.simplifyReport_content' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LawDiff/Diff/Simplify.lean:393:0: 'LawDiff.Diff.simplifyReport_holds' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LawDiff/Diff/Simplify.lean:394:0: 'LawDiff.Diff.simplifyReport_entry_correct' depends on axioms: [propext, Classical.choice, Quot.sound]
ℹ [12/18] Replayed LawDiff.Cases.TransitionalBenefitSimplified
info: LawDiff/Cases/TransitionalBenefitSimplified.lean:36:0: 'LawDiff.Cases.TransitionalBenefit.simplified_iff_D' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LawDiff/Cases/TransitionalBenefitSimplified.lean:37:0: 'LawDiff.Cases.TransitionalBenefit.simplified_entry_correct' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LawDiff/Cases/TransitionalBenefitSimplified.lean:38:0: 'LawDiff.Cases.TransitionalBenefit.simplified_deltas' depends on axioms: [propext, Quot.sound]
info: LawDiff/Cases/TransitionalBenefitSimplified.lean:39:0: 'LawDiff.Cases.TransitionalBenefit.simplified_witnesses' depends on axioms: [propext, Quot.sound]
ℹ [15/18] Replayed LawDiff.Cases.ChinaIIT2018Exact
info: LawDiff/Cases/ChinaIIT2018Exact.lean:271:0: 'LawDiff.Cases.ChinaIIT2018Exact.oldRules_eq_tree' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LawDiff/Cases/ChinaIIT2018Exact.lean:272:0: 'LawDiff.Cases.ChinaIIT2018Exact.newRules_eq_tree' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LawDiff/Cases/ChinaIIT2018Exact.lean:273:0: 'LawDiff.Cases.ChinaIIT2018Exact.oldTree_eval' depends on axioms: [propext]
info: LawDiff/Cases/ChinaIIT2018Exact.lean:274:0: 'LawDiff.Cases.ChinaIIT2018Exact.newTree_eval' depends on axioms: [propext]
info: LawDiff/Cases/ChinaIIT2018Exact.lean:275:0: 'LawDiff.Cases.ChinaIIT2018Exact.formula_amounts' depends on axioms: [propext]
info: LawDiff/Cases/ChinaIIT2018Exact.lean:276:0: 'LawDiff.Cases.ChinaIIT2018Exact.rawReport_iff_rulesDiff' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LawDiff/Cases/ChinaIIT2018Exact.lean:277:0: 'LawDiff.Cases.ChinaIIT2018Exact.rawReport_exact' depends on axioms: [propext, Quot.sound]
info: LawDiff/Cases/ChinaIIT2018Exact.lean:278:0: 'LawDiff.Cases.ChinaIIT2018Exact.rawReport_entry_correct' depends on axioms: [propext, Quot.sound]
info: LawDiff/Cases/ChinaIIT2018Exact.lean:279:0: 'LawDiff.Cases.ChinaIIT2018Exact.simplifiedReport_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LawDiff/Cases/ChinaIIT2018Exact.lean:280:0: 'LawDiff.Cases.ChinaIIT2018Exact.simplifiedReport_entry_correct' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: LawDiff/Cases/ChinaIIT2018Exact.lean:281:0: 'LawDiff.Cases.ChinaIIT2018Exact.precision_350017' depends on axioms: [propext]
info: LawDiff/Cases/ChinaIIT2018Exact.lean:282:0: 'LawDiff.Cases.ChinaIIT2018Exact.commonConversion_ne' does not depend on any axioms
ℹ [16/18] Built LawDiff.Diff.Paired (924ms)
info: LawDiff/Diff/Paired.lean:161:0: 'LawDiff.Diff.pairedDiff_content' depends on axioms: [propext, Quot.sound]
info: LawDiff/Diff/Paired.lean:162:0: 'LawDiff.Diff.pairedDiff_holds_iff_raw' depends on axioms: [propext, Quot.sound]
info: LawDiff/Diff/Paired.lean:163:0: 'LawDiff.Diff.pairedDiff_exact' depends on axioms: [propext, Quot.sound]
info: LawDiff/Diff/Paired.lean:164:0: 'LawDiff.Diff.pairedDiff_entry_correct' depends on axioms: [propext, Quot.sound]
info: LawDiff/Diff/Paired.lean:165:0: 'LawDiff.Diff.pairedDiff_simplified_content' depends on axioms: [propext, Classical.choice, Quot.sound]
ℹ [17/18] Built LawDiff.Cases.Paired (608ms)
info: LawDiff/Cases/Paired.lean:46:0: 'LawDiff.Cases.TransitionalBenefit.pairedReport_iff_B0' depends on axioms: [propext, Quot.sound]
info: LawDiff/Cases/Paired.lean:47:0: 'LawDiff.Cases.TransitionalBenefit.pairedReport_iff_D' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LawDiff/Cases/Paired.lean:48:0: 'LawDiff.Cases.TransitionalBenefit.pairedReport_amounts' depends on axioms: [propext, Quot.sound]
info: LawDiff/Cases/Paired.lean:49:0: 'LawDiff.Cases.TransitionalBenefit.simplifiedPairedReport_iff_D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: LawDiff/Cases/Paired.lean:50:0: 'LawDiff.Cases.TransitionalBenefit.simplifiedPairedReport_amounts' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: LawDiff/Cases/Paired.lean:51:0: 'LawDiff.Cases.TransitionalBenefit.simplifiedPairedReport_content' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: LawDiff/Cases/Paired.lean:86:0: 'LawDiff.Cases.ChinaIIT2018Exact.pairedReport_iff_B0' depends on axioms: [propext, Quot.sound]
info: LawDiff/Cases/Paired.lean:87:0: 'LawDiff.Cases.ChinaIIT2018Exact.pairedReport_exact' depends on axioms: [propext, Quot.sound]
info: LawDiff/Cases/Paired.lean:88:0: 'LawDiff.Cases.ChinaIIT2018Exact.pairedReport_amounts' depends on axioms: [propext, Quot.sound]
info: LawDiff/Cases/Paired.lean:89:0: 'LawDiff.Cases.ChinaIIT2018Exact.simplifiedPairedReport_exact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: LawDiff/Cases/Paired.lean:90:0: 'LawDiff.Cases.ChinaIIT2018Exact.simplifiedPairedReport_amounts' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: LawDiff/Cases/Paired.lean:91:0: 'LawDiff.Cases.ChinaIIT2018Exact.simplifiedPairedReport_content' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
✔ [18/18] Built LawDiff (187ms)
Build completed successfully (18 jobs).
```

</details>

## 阶段 7B1 · 精确公式税额差分（已核验）

[案例源码](LawDiff/Cases/ChinaIIT2018Exact.lean)已接入库入口。输入沿用 7A 的取得月 m 和以分计的 g、s、k。两套规则和紧凑树分别比较扣除 350000、500000 分后的余额。整数百分数乘税基后扣去 100 倍的速算扣除数（分），得到以百分之一分计的税额。新减旧的差额使用相同单位。

证明文本连接同级来源规则、案例紧凑树与独立公式。覆盖、条目内容和简化保持分别复用现有通用定理，并给出精度例及共同后处理引理。[规格及定理索引](cases/real/china_iit_2018/model_notes.md)

[精确公式报告](cases/real/china_iit_2018/report-exact.md)由[导出脚本](scripts/ExportChinaIIT2018Exact.lean)生成。重新读取 Markdown，两张表分别有 **81** 和 **63** 行数据，与各自报告列表的长度及导出输出一致。每行的条件、旧叶、新叶和可选差额直接由实际条目渲染。输入金额以分计，旧额、新额及新减旧差额以百分之一分计（0.0001 元）。简化表仍标为候选区域，未逐条证明可满足性。

报告中的 11 个定理引用均与案例源码一致。两侧紧凑树由案例构造，规则列表与紧凑树求值相等的定理覆盖任意输入。对有效的第四季度输入，两份报告均精确覆盖公式税额不同的案件，每条成立记录的旧额、新额和差额均正确。共同扣除后为 350017 分时，`precision_350017` 给出的旧额、新额和差额依次为 51、0、−51，均为整分转换前的编码值。

### 定向 Lean 核验

在 `/home/hhr/LawDiff` 使用 `leanprover/lean4:v4.24.0`。构建前确认模型已有 12 项 `#print axioms`。以下命令首次执行成功，退出码 0，无需修改源码或重试。

```sh
/home/hhr/.elan/bin/lake build +LawDiff
```

原始输出含案例定理及导入模块的公理依赖。

```text
ℹ [4/16] Replayed LawDiff.Core.Paths
info: LawDiff/Core/Paths.lean:57:0: 'LawDiff.Core.paths_sound' depends on axioms: [propext, Quot.sound]
info: LawDiff/Core/Paths.lean:58:0: 'LawDiff.Core.paths_complete' depends on axioms: [propext, Quot.sound]
ℹ [6/16] Replayed LawDiff.Diff.Raw
info: LawDiff/Diff/Raw.lean:78:0: 'LawDiff.Diff.leafDifferent_correct' depends on axioms: [propext]
info: LawDiff/Diff/Raw.lean:79:0: 'LawDiff.Diff.rawDiff_exact' depends on axioms: [propext, Quot.sound]
info: LawDiff/Diff/Raw.lean:80:0: 'LawDiff.Diff.rawDiff_entry_correct' depends on axioms: [propext, Quot.sound]
ℹ [7/16] Replayed LawDiff.Cases.TransitionalBenefit
info: LawDiff/Cases/TransitionalBenefit.lean:138:0: 'LawDiff.Cases.TransitionalBenefit.oldTree_eval' depends on axioms: [propext, Quot.sound]
info: LawDiff/Cases/TransitionalBenefit.lean:139:0: 'LawDiff.Cases.TransitionalBenefit.newTree_eval' depends on axioms: [propext, Quot.sound]
info: LawDiff/Cases/TransitionalBenefit.lean:140:0: 'LawDiff.Cases.TransitionalBenefit.caseReport_exact' depends on axioms: [propext, Quot.sound]
info: LawDiff/Cases/TransitionalBenefit.lean:141:0: 'LawDiff.Cases.TransitionalBenefit.caseReport_entry_correct' depends on axioms: [propext, Quot.sound]
info: LawDiff/Cases/TransitionalBenefit.lean:142:0: 'LawDiff.Cases.TransitionalBenefit.report_iff_D' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LawDiff/Cases/TransitionalBenefit.lean:143:0: 'LawDiff.Cases.TransitionalBenefit.region1_amounts' depends on axioms: [propext, Quot.sound]
info: LawDiff/Cases/TransitionalBenefit.lean:144:0: 'LawDiff.Cases.TransitionalBenefit.region2_amounts' depends on axioms: [propext, Quot.sound]
info: LawDiff/Cases/TransitionalBenefit.lean:145:0: 'LawDiff.Cases.TransitionalBenefit.unchanged_outside' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LawDiff/Cases/TransitionalBenefit.lean:146:0: 'LawDiff.Cases.TransitionalBenefit.region1_witness' depends on axioms: [propext]
info: LawDiff/Cases/TransitionalBenefit.lean:147:0: 'LawDiff.Cases.TransitionalBenefit.region2_witness' depends on axioms: [propext]
ℹ [9/16] Replayed LawDiff.Law.Compile
info: LawDiff/Law/Compile.lean:71:0: 'LawDiff.Law.compileRules_correct' depends on axioms: [propext, Quot.sound]
info: LawDiff/Law/Compile.lean:72:0: 'LawDiff.Law.rulesDiff_exact' depends on axioms: [propext, Quot.sound]
info: LawDiff/Law/Compile.lean:73:0: 'LawDiff.Law.rulesDiff_entry_correct' depends on axioms: [propext, Quot.sound]
ℹ [10/16] Replayed LawDiff.Cases.TransitionalBenefitRules
info: LawDiff/Cases/TransitionalBenefitRules.lean:102:0: 'LawDiff.Cases.TransitionalBenefitRules.oldRules_eq_tree' depends on axioms: [propext]
info: LawDiff/Cases/TransitionalBenefitRules.lean:103:0: 'LawDiff.Cases.TransitionalBenefitRules.newRules_eq_tree' depends on axioms: [propext]
info: LawDiff/Cases/TransitionalBenefitRules.lean:104:0: 'LawDiff.Cases.TransitionalBenefitRules.ruleCaseReport_iff_caseReport' depends on axioms: [propext, Quot.sound]
info: LawDiff/Cases/TransitionalBenefitRules.lean:105:0: 'LawDiff.Cases.TransitionalBenefitRules.ruleCaseReport_iff_D' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LawDiff/Cases/TransitionalBenefitRules.lean:106:0: 'LawDiff.Cases.TransitionalBenefitRules.ruleCaseReport_entry_correct' depends on axioms: [propext, Quot.sound]
ℹ [11/16] Replayed LawDiff.Diff.Simplify
info: LawDiff/Diff/Simplify.lean:389:0: 'LawDiff.Diff.simplifyExpr_correct' depends on axioms: [propext, Quot.sound]
info: LawDiff/Diff/Simplify.lean:390:0: 'LawDiff.Diff.simplifyGuard_correct' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LawDiff/Diff/Simplify.lean:391:0: 'LawDiff.Diff.guardUnsat_sound' depends on axioms: [propext, Quot.sound]
info: LawDiff/Diff/Simplify.lean:392:0: 'LawDiff.Diff.simplifyReport_content' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LawDiff/Diff/Simplify.lean:393:0: 'LawDiff.Diff.simplifyReport_holds' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LawDiff/Diff/Simplify.lean:394:0: 'LawDiff.Diff.simplifyReport_entry_correct' depends on axioms: [propext, Classical.choice, Quot.sound]
ℹ [12/16] Replayed LawDiff.Cases.TransitionalBenefitSimplified
info: LawDiff/Cases/TransitionalBenefitSimplified.lean:36:0: 'LawDiff.Cases.TransitionalBenefit.simplified_iff_D' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LawDiff/Cases/TransitionalBenefitSimplified.lean:37:0: 'LawDiff.Cases.TransitionalBenefit.simplified_entry_correct' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LawDiff/Cases/TransitionalBenefitSimplified.lean:38:0: 'LawDiff.Cases.TransitionalBenefit.simplified_deltas' depends on axioms: [propext, Quot.sound]
info: LawDiff/Cases/TransitionalBenefitSimplified.lean:39:0: 'LawDiff.Cases.TransitionalBenefit.simplified_witnesses' depends on axioms: [propext, Quot.sound]
✔ [13/16] Built LawDiff.Diff.Render (1.6s)
✔ [14/16] Built LawDiff.Cases.TransitionalBenefitRender (175ms)
ℹ [15/16] Built LawDiff.Cases.ChinaIIT2018Exact (1.9s)
info: LawDiff/Cases/ChinaIIT2018Exact.lean:271:0: 'LawDiff.Cases.ChinaIIT2018Exact.oldRules_eq_tree' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LawDiff/Cases/ChinaIIT2018Exact.lean:272:0: 'LawDiff.Cases.ChinaIIT2018Exact.newRules_eq_tree' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LawDiff/Cases/ChinaIIT2018Exact.lean:273:0: 'LawDiff.Cases.ChinaIIT2018Exact.oldTree_eval' depends on axioms: [propext]
info: LawDiff/Cases/ChinaIIT2018Exact.lean:274:0: 'LawDiff.Cases.ChinaIIT2018Exact.newTree_eval' depends on axioms: [propext]
info: LawDiff/Cases/ChinaIIT2018Exact.lean:275:0: 'LawDiff.Cases.ChinaIIT2018Exact.formula_amounts' depends on axioms: [propext]
info: LawDiff/Cases/ChinaIIT2018Exact.lean:276:0: 'LawDiff.Cases.ChinaIIT2018Exact.rawReport_iff_rulesDiff' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LawDiff/Cases/ChinaIIT2018Exact.lean:277:0: 'LawDiff.Cases.ChinaIIT2018Exact.rawReport_exact' depends on axioms: [propext, Quot.sound]
info: LawDiff/Cases/ChinaIIT2018Exact.lean:278:0: 'LawDiff.Cases.ChinaIIT2018Exact.rawReport_entry_correct' depends on axioms: [propext, Quot.sound]
info: LawDiff/Cases/ChinaIIT2018Exact.lean:279:0: 'LawDiff.Cases.ChinaIIT2018Exact.simplifiedReport_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LawDiff/Cases/ChinaIIT2018Exact.lean:280:0: 'LawDiff.Cases.ChinaIIT2018Exact.simplifiedReport_entry_correct' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: LawDiff/Cases/ChinaIIT2018Exact.lean:281:0: 'LawDiff.Cases.ChinaIIT2018Exact.precision_350017' depends on axioms: [propext]
info: LawDiff/Cases/ChinaIIT2018Exact.lean:282:0: 'LawDiff.Cases.ChinaIIT2018Exact.commonConversion_ne' does not depend on any axioms
✔ [16/16] Built LawDiff (207ms)
Build completed successfully (16 jobs).
```

### 报告导出

构建成功后，直接执行以下命令检查脚本并运行 `main`。首次执行成功，退出码 0。

```sh
/home/hhr/.elan/bin/lake env lean --run scripts/ExportChinaIIT2018Exact.lean
```

```text
Wrote 81 raw and 63 simplified entries to cases/real/china_iit_2018/report-exact.md
```

本次新增生成的报告，同步状态、README 及案例规格中的核验记录。模型、证明和导出脚本均无需修复。未执行测试、基准或实验。

## 阶段 7A · 2018 年第四季度工资薪金个税过渡

[法源登记及新旧七档月表](cases/real/china_iit_2018/sources.md)记录了法律、实施条例、执行文件、官方问答及当年的扣缴表。两表的速算扣除数均已与官方附件逐档核对。[建模规格](cases/real/china_iit_2018/model_notes.md)固定了普通单一雇主的月度输入、两个制度世界、五种时间角色、规则映射、人工核对情形和后续证明义务。

月税可以精确计算到一分的百分之一。历史扣缴表第 22 列规定税额公式，表头要求金额列至角分。已查材料未确定分以下尾数的取整环节、方法及半分处理。这个缺项能改变报告是否命中。待补齐对两个版本均适用的依据后，再冻结最终月度应纳税额口径并进入 7B2。

本阶段只检索法源、读取附件和编辑文档。Lean 构建、测试、基准、实验及报告生成均未执行。

## 阶段 6 交付与核验记录

[通用简化与保持证明](LawDiff/Diff/Simplify.lean)接受任意 Report。[案例绑定](LawDiff/Cases/TransitionalBenefitSimplified.lean)定义 `simplifiedCaseReport := simplifyReport caseReport`。[简化导出脚本](scripts/ExportTransitionalBenefitSimplified.lean)与原导出脚本共用[行渲染代码](LawDiff/Cases/TransitionalBenefitRender.lean)。本次仅生成[简化报告](cases/synthetic/transitional_benefit/report-simplified.md)，[原报告](cases/synthetic/transitional_benefit/report.md)保留阶段 4 导出内容。

为 Expr、Guard、SymbolicOutcome 增加语法可判定相等实例，公开原有四字段见证构造 facts，去除阶段 5 两处未使用的化简参数。库入口增加简化案例和共享渲染模块，README 更新进度，DECISIONS 记录简化顺序、删除与合并条件。

### 核验性质

以下通用定理对任意字段数、任意适型的表达式、守卫、报告及 h : Env n 成立。令 S = simplifyReport R，δ(q,h) = q.delta.map (fun e => evalExpr e h)。

| 定理 | 陈述 |
| --- | --- |
| simplifyExpr_correct、simplifyGuard_correct | evalExpr (simplifyExpr e) h = evalExpr e h，evalGuard (simplifyGuard g) h = evalGuard g h。 |
| guardUnsat_sound | guardUnsat g = true → evalGuard g h = false。 |
| simplifyReport_content | 对所有 o v : Outcome、d : Option Int，ReportContent S h o v d ↔ ReportContent R h o v d。ReportContent 表示存在一个成立条目，其叶值分别为 o、v 且 δ(q,h) = d。 |
| simplifyReport_holds | ReportHolds S h ↔ ReportHolds R h。 |
| simplifyReport_entry_correct | 若所有 q ∈ R 在条件成立时都满足 evalLeaf q.oldOutcome h = o ∧ evalLeaf q.newOutcome h = v ∧ δ(q,h) = d，则所有 q ∈ S 在条件成立时也满足这三个等式。 |

在案例中，`simplified_iff_original` 对应原报告，`simplified_iff_D` 在原 Valid 域内对应 D。`simplified_entry_correct` 将原有逐条正确性转移到新条目。`simplified_deltas` 直接核验生成列表的差额列为 [some (lit 20000), some (sub (lit 120000) (var 0))]。`simplified_witnesses` 核验两个见证均有效，按报告顺序分别命中 [true,false] 和 [false,true]。

实得 15 → 2 条。第一条保留 y ≤ 100000，第二条保留 100000 < y、y ≤ 120000 及新额非零条件。前者还保留了可由较紧收入上界推出的 y ≤ 120000。在有效域上解读端点时，y = 100000 命中第一条，y = 120000 不命中任何条目。通用简化未读取人工分区。该保持契约同样可用于 rulesDiff 的输出，本次仅导出手写树产生的阶段 4 原始报告的简化结果。

### 执行记录

Ubuntu 项目根目录使用 `leanprover/lean4:v4.24.0`。首次执行 `/home/hhr/.elan/bin/lake build +LawDiff` 退出码 1，未解目标涉及合取展开时的列表成员全称量化，以及整数比较与差值判定的对应。修正证明中列表等价和布尔比较的改写后，同一命令退出码 0。成功输出如下。

```text
ℹ [4/14] Replayed LawDiff.Core.Paths
info: LawDiff/Core/Paths.lean:57:0: 'LawDiff.Core.paths_sound' depends on axioms: [propext, Quot.sound]
info: LawDiff/Core/Paths.lean:58:0: 'LawDiff.Core.paths_complete' depends on axioms: [propext, Quot.sound]
ℹ [6/14] Replayed LawDiff.Diff.Raw
info: LawDiff/Diff/Raw.lean:78:0: 'LawDiff.Diff.leafDifferent_correct' depends on axioms: [propext]
info: LawDiff/Diff/Raw.lean:79:0: 'LawDiff.Diff.rawDiff_exact' depends on axioms: [propext, Quot.sound]
info: LawDiff/Diff/Raw.lean:80:0: 'LawDiff.Diff.rawDiff_entry_correct' depends on axioms: [propext, Quot.sound]
ℹ [7/14] Replayed LawDiff.Cases.TransitionalBenefit
info: LawDiff/Cases/TransitionalBenefit.lean:138:0: 'LawDiff.Cases.TransitionalBenefit.oldTree_eval' depends on axioms: [propext, Quot.sound]
info: LawDiff/Cases/TransitionalBenefit.lean:139:0: 'LawDiff.Cases.TransitionalBenefit.newTree_eval' depends on axioms: [propext, Quot.sound]
info: LawDiff/Cases/TransitionalBenefit.lean:140:0: 'LawDiff.Cases.TransitionalBenefit.caseReport_exact' depends on axioms: [propext, Quot.sound]
info: LawDiff/Cases/TransitionalBenefit.lean:141:0: 'LawDiff.Cases.TransitionalBenefit.caseReport_entry_correct' depends on axioms: [propext, Quot.sound]
info: LawDiff/Cases/TransitionalBenefit.lean:142:0: 'LawDiff.Cases.TransitionalBenefit.report_iff_D' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LawDiff/Cases/TransitionalBenefit.lean:143:0: 'LawDiff.Cases.TransitionalBenefit.region1_amounts' depends on axioms: [propext, Quot.sound]
info: LawDiff/Cases/TransitionalBenefit.lean:144:0: 'LawDiff.Cases.TransitionalBenefit.region2_amounts' depends on axioms: [propext, Quot.sound]
info: LawDiff/Cases/TransitionalBenefit.lean:145:0: 'LawDiff.Cases.TransitionalBenefit.unchanged_outside' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LawDiff/Cases/TransitionalBenefit.lean:146:0: 'LawDiff.Cases.TransitionalBenefit.region1_witness' depends on axioms: [propext]
info: LawDiff/Cases/TransitionalBenefit.lean:147:0: 'LawDiff.Cases.TransitionalBenefit.region2_witness' depends on axioms: [propext]
ℹ [9/14] Replayed LawDiff.Law.Compile
info: LawDiff/Law/Compile.lean:71:0: 'LawDiff.Law.compileRules_correct' depends on axioms: [propext, Quot.sound]
info: LawDiff/Law/Compile.lean:72:0: 'LawDiff.Law.rulesDiff_exact' depends on axioms: [propext, Quot.sound]
info: LawDiff/Law/Compile.lean:73:0: 'LawDiff.Law.rulesDiff_entry_correct' depends on axioms: [propext, Quot.sound]
ℹ [10/14] Replayed LawDiff.Cases.TransitionalBenefitRules
info: LawDiff/Cases/TransitionalBenefitRules.lean:102:0: 'LawDiff.Cases.TransitionalBenefitRules.oldRules_eq_tree' depends on axioms: [propext]
info: LawDiff/Cases/TransitionalBenefitRules.lean:103:0: 'LawDiff.Cases.TransitionalBenefitRules.newRules_eq_tree' depends on axioms: [propext]
info: LawDiff/Cases/TransitionalBenefitRules.lean:104:0: 'LawDiff.Cases.TransitionalBenefitRules.ruleCaseReport_iff_caseReport' depends on axioms: [propext, Quot.sound]
info: LawDiff/Cases/TransitionalBenefitRules.lean:105:0: 'LawDiff.Cases.TransitionalBenefitRules.ruleCaseReport_iff_D' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LawDiff/Cases/TransitionalBenefitRules.lean:106:0: 'LawDiff.Cases.TransitionalBenefitRules.ruleCaseReport_entry_correct' depends on axioms: [propext, Quot.sound]
ℹ [12/14] Built LawDiff.Diff.Simplify (1.4s)
info: LawDiff/Diff/Simplify.lean:389:0: 'LawDiff.Diff.simplifyExpr_correct' depends on axioms: [propext, Quot.sound]
info: LawDiff/Diff/Simplify.lean:390:0: 'LawDiff.Diff.simplifyGuard_correct' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LawDiff/Diff/Simplify.lean:391:0: 'LawDiff.Diff.guardUnsat_sound' depends on axioms: [propext, Quot.sound]
info: LawDiff/Diff/Simplify.lean:392:0: 'LawDiff.Diff.simplifyReport_content' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LawDiff/Diff/Simplify.lean:393:0: 'LawDiff.Diff.simplifyReport_holds' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LawDiff/Diff/Simplify.lean:394:0: 'LawDiff.Diff.simplifyReport_entry_correct' depends on axioms: [propext, Classical.choice, Quot.sound]
ℹ [13/14] Built LawDiff.Cases.TransitionalBenefitSimplified (1.2s)
info: LawDiff/Cases/TransitionalBenefitSimplified.lean:36:0: 'LawDiff.Cases.TransitionalBenefit.simplified_iff_D' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LawDiff/Cases/TransitionalBenefitSimplified.lean:37:0: 'LawDiff.Cases.TransitionalBenefit.simplified_entry_correct' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LawDiff/Cases/TransitionalBenefitSimplified.lean:38:0: 'LawDiff.Cases.TransitionalBenefit.simplified_deltas' depends on axioms: [propext, Quot.sound]
info: LawDiff/Cases/TransitionalBenefitSimplified.lean:39:0: 'LawDiff.Cases.TransitionalBenefit.simplified_witnesses' depends on axioms: [propext, Quot.sound]
✔ [14/14] Built LawDiff (200ms)
Build completed successfully (14 jobs).
```

`/home/hhr/.elan/bin/lake env lean --run scripts/ExportTransitionalBenefitSimplified.lean` 一次导出成功，退出码 0。

```text
Wrote 2 simplified entries from 15 raw entries to cases/synthetic/transitional_benefit/report-simplified.md
```

## 阶段 5 交付与核验记录

[Rules.lean](LawDiff/Law/Rules.lean) 定义带来源的规则和独立解释器。[Compile.lean](LawDiff/Law/Compile.lean) 定义编译、保持定理与来源级差分。[TransitionalBenefitRules.lean](LawDiff/Cases/TransitionalBenefitRules.lean) 定义两组来源规则及其与阶段 4 的对应。库入口改为导入该案例模块；[设计决策](docs/DECISIONS.md) 记录语义、优先级依据和展开规模，[README](README.md) 同步进度。

### 定理与适用范围

通用定理位于 `LawDiff.Law`。对任意 n、两侧规则列表及任意 h : Env n 均成立，无需排序、唯一标识、唯一优先级或 Valid 前提。

```lean
compileRules_correct :
  evalTree (compileRules rules) h = evalRules rules h

rulesDiff_exact :
  ReportHolds (rulesDiff oldRules newRules) h ↔ evalRules oldRules h ≠ evalRules newRules h

rulesDiff_entry_correct :
  q ∈ rulesDiff oldRules newRules → evalGuard q.condition h = true →
    evalLeaf q.oldOutcome h = evalRules oldRules h ∧
    evalLeaf q.newOutcome h = evalRules newRules h ∧
    q.delta.map (fun e => evalExpr e h) = outcomeDelta (evalRules oldRules h) (evalRules newRules h)
```

一致性编译用阶段 3 的 `leafDifferent_correct` 将符号比较对应到实际叶值。对剩余规则归纳时保持不变量：已选列表与剩余适用规则拼接后，其来源求值等于对应子树求值。令初始选择为空得到编译保持定理，再代入 `rawDiff_exact` 和 `rawDiff_entry_correct` 得到来源报告定理。

案例定理位于 `LawDiff.Cases.TransitionalBenefitRules`。`oldRules_eq_tree`、`newRules_eq_tree` 在所有 h : Env 4 上将两侧来源求值对应到原手写树。`ruleCaseReport := rulesDiff oldRules newRules`，`ruleCaseReport_iff_caseReport` 证明每个 h 上两份报告的 ReportHolds 等价。`ruleCaseReport_iff_D` 在原 Valid 域上证明命中当且仅当 D h。`ruleCaseReport_entry_correct` 对每个实际命中的新报告条目证明两叶与原手写树分别等值、差额 Option 与两树的 outcomeDelta 相等。两个区域的金额和区外不变分别由 `rules_region1_amounts`、`rules_region2_amounts`、`rules_unchanged_outside` 直接复用阶段 4 定理。

### 执行记录

在 `/home/hhr/LawDiff` 使用 `leanprover/lean4:v4.24.0` 执行 `/home/hhr/.elan/bin/lake build +LawDiff`。前两次退出码均为 1：首次在 `checkAgainst_correct` 中过早展开了抽象叶的求值，等值假设未能改写目标；调整化简范围后，相异分支仍须归约冲突叶。补上该分支的 `rfl` 后，同一命令退出码为 0。成功后停止。最终输出含两条关于冗余 `List.filter_cons` 参数的 linter 提示，以及同一入口的公理依赖记录。

```text
ℹ [4/11] Replayed LawDiff.Core.Paths
info: LawDiff/Core/Paths.lean:57:0: 'LawDiff.Core.paths_sound' depends on axioms: [propext, Quot.sound]
info: LawDiff/Core/Paths.lean:58:0: 'LawDiff.Core.paths_complete' depends on axioms: [propext, Quot.sound]
ℹ [6/11] Replayed LawDiff.Diff.Raw
info: LawDiff/Diff/Raw.lean:78:0: 'LawDiff.Diff.leafDifferent_correct' depends on axioms: [propext]
info: LawDiff/Diff/Raw.lean:79:0: 'LawDiff.Diff.rawDiff_exact' depends on axioms: [propext, Quot.sound]
info: LawDiff/Diff/Raw.lean:80:0: 'LawDiff.Diff.rawDiff_entry_correct' depends on axioms: [propext, Quot.sound]
ℹ [7/11] Replayed LawDiff.Cases.TransitionalBenefit
info: LawDiff/Cases/TransitionalBenefit.lean:138:0: 'LawDiff.Cases.TransitionalBenefit.oldTree_eval' depends on axioms: [propext, Quot.sound]
info: LawDiff/Cases/TransitionalBenefit.lean:139:0: 'LawDiff.Cases.TransitionalBenefit.newTree_eval' depends on axioms: [propext, Quot.sound]
info: LawDiff/Cases/TransitionalBenefit.lean:140:0: 'LawDiff.Cases.TransitionalBenefit.caseReport_exact' depends on axioms: [propext, Quot.sound]
info: LawDiff/Cases/TransitionalBenefit.lean:141:0: 'LawDiff.Cases.TransitionalBenefit.caseReport_entry_correct' depends on axioms: [propext, Quot.sound]
info: LawDiff/Cases/TransitionalBenefit.lean:142:0: 'LawDiff.Cases.TransitionalBenefit.report_iff_D' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LawDiff/Cases/TransitionalBenefit.lean:143:0: 'LawDiff.Cases.TransitionalBenefit.region1_amounts' depends on axioms: [propext, Quot.sound]
info: LawDiff/Cases/TransitionalBenefit.lean:144:0: 'LawDiff.Cases.TransitionalBenefit.region2_amounts' depends on axioms: [propext, Quot.sound]
info: LawDiff/Cases/TransitionalBenefit.lean:145:0: 'LawDiff.Cases.TransitionalBenefit.unchanged_outside' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LawDiff/Cases/TransitionalBenefit.lean:146:0: 'LawDiff.Cases.TransitionalBenefit.region1_witness' depends on axioms: [propext]
info: LawDiff/Cases/TransitionalBenefit.lean:147:0: 'LawDiff.Cases.TransitionalBenefit.region2_witness' depends on axioms: [propext]
ℹ [9/11] Built LawDiff.Law.Compile (355ms)
info: LawDiff/Law/Compile.lean:71:0: 'LawDiff.Law.compileRules_correct' depends on axioms: [propext, Quot.sound]
info: LawDiff/Law/Compile.lean:72:0: 'LawDiff.Law.rulesDiff_exact' depends on axioms: [propext, Quot.sound]
info: LawDiff/Law/Compile.lean:73:0: 'LawDiff.Law.rulesDiff_entry_correct' depends on axioms: [propext, Quot.sound]
⚠ [10/11] Built LawDiff.Cases.TransitionalBenefitRules (693ms)
warning: LawDiff/Cases/TransitionalBenefitRules.lean:57:72: This simp argument is unused:
  List.filter_cons

Hint: Omit it from the simp argument list.
  simp [evalRules, applicable, oldRules, protectedRule, generalRules, L̵i̵s̵t̵.̵f̵i̵l̵t̵e̵r̵_̵c̵o̵n̵s̵,̵eval_not, hp, hb]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
warning: LawDiff/Cases/TransitionalBenefitRules.lean:69:6: This simp argument is unused:
  List.filter_cons

Hint: Omit it from the simp argument list.
  simp [evalRules, applicable, newRules, protectedRule, adjustmentRules, generalRules, L̵i̵s̵t̵.̵f̵i̵l̵t̵e̵r̵_̵c̵o̵n̵s̵,̵ ̵eval_and,
  ̲  ̲ ̲ ̲ ̲ ̲eval_not, hp, hw, ha, hb]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
info: LawDiff/Cases/TransitionalBenefitRules.lean:102:0: 'LawDiff.Cases.TransitionalBenefitRules.oldRules_eq_tree' depends on axioms: [propext]
info: LawDiff/Cases/TransitionalBenefitRules.lean:103:0: 'LawDiff.Cases.TransitionalBenefitRules.newRules_eq_tree' depends on axioms: [propext]
info: LawDiff/Cases/TransitionalBenefitRules.lean:104:0: 'LawDiff.Cases.TransitionalBenefitRules.ruleCaseReport_iff_caseReport' depends on axioms: [propext, Quot.sound]
info: LawDiff/Cases/TransitionalBenefitRules.lean:105:0: 'LawDiff.Cases.TransitionalBenefitRules.ruleCaseReport_iff_D' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LawDiff/Cases/TransitionalBenefitRules.lean:106:0: 'LawDiff.Cases.TransitionalBenefitRules.ruleCaseReport_entry_correct' depends on axioms: [propext, Quot.sound]
✔ [11/11] Built LawDiff (245ms)
Build completed successfully (11 jobs).
```

## 阶段 4 交付与核验记录

[过渡期补贴模型与定理](LawDiff/Cases/TransitionalBenefit.lean)使用命名空间 `LawDiff.Cases.TransitionalBenefit`。两棵树共用 `Env 4`，索引 0、1、2、3 依次为 y、p、a、t。独立事实契约为 `Valid h ≡ 0 ≤ y ∧ (p = 0 ∨ p = 1) ∧ a ≤ t`。固定同一事实和观察日，旧世界延续原公式，新世界引入限时调整。原始案例规格见[预期区域](cases/synthetic/transitional_benefit/spec.md)。

库入口 [LawDiff.lean](LawDiff.lean) 导入案例模块，项目 [README](README.md) 同步进度。[导出脚本](scripts/ExportTransitionalBenefit.lean)读取唯一的 `caseReport := rawDiff oldTree newTree`，从每个 ReportEntry 的字段渲染 Markdown。旧树 3 条路径与新树 5 条路径产生的 15 个条目全部保留。[生成报告](cases/synthetic/transitional_benefit/report.md)后半部分是有独立证明的人工摘要。Lean 核验覆盖报告数据和摘要定理，文本渲染由该脚本完成。

### 结论与证明依赖

下表的 h 遍历全部 `Env 4`，金额以分计。为便于阅读，表中 O、N 分别表示 `evalTree oldTree h`、`evalTree newTree h`，Δ 表示 `outcomeDelta O N`。

| 定理 | 已核验的陈述 |
| --- | --- |
| `oldTree_eval`、`newTree_eval` | O = value (oldAmount h)，N = value (newAmount h)。两公式在 p = 1 时均为 50000；其余情形旧额为 max(100000 − y, 0)，新额在 100 ≤ t < 200 且 100 ≤ a 时为 max(120000 − y, 0)，否则沿用旧额。 |
| `caseReport_exact` | ReportHolds caseReport h ↔ O ≠ N，直接实例化 rawDiff_exact。 |
| `caseReport_entry_correct` | 对每个 q ∈ caseReport，若 evalGuard q.condition h = true，则两叶分别求值到 O、N，且 q.delta.map (fun e => evalExpr e h) = Δ。直接实例化 rawDiff_entry_correct。 |
| `report_iff_D` | Valid h → (ReportHolds caseReport h ↔ D h)，其中 W ≡ p = 0 ∧ 100 ≤ t < 200 ∧ 100 ≤ a，D ≡ W ∧ y < 120000。 |
| `region1_amounts` | Valid h → (W ∧ 0 ≤ y ∧ y < 100000) → O = value (100000 − y) ∧ N = value (120000 − y) ∧ Δ = some 20000。 |
| `region2_amounts` | Valid h → (W ∧ 100000 ≤ y ∧ y < 120000) → O = value 0 ∧ N = value (120000 − y) ∧ Δ = some (120000 − y)。 |
| `unchanged_outside` | Valid h → ¬D h → O = N。 |
| `region1_witness`、`region2_witness` | (0,0,100,100) 满足 Valid ∧ Region1，(119999,0,100,199) 满足 Valid ∧ Region2。 |

人工步骤包括用 `benefitAt_eval` 将收入阈值两侧对应到 max，用 `adjustmentDates_eval` 解释日期守卫，再按保护标记和窗口判定比较两套公式。`report_iff_D` 在通用集合精确性的基础上用整数算术确定影响上限。区域金额证明用 `amounts_in_window` 代入两棵树的金额，在第一区域消去共同的收入项，在第二区域证明旧额为零。区外不变由 `caseReport_exact` 和 `report_iff_D` 推出。两个具体见证分别用 `decide` 核验。

### 执行记录

在 `/home/hhr/LawDiff` 使用 `leanprover/lean4:v4.24.0`。首次执行 `/home/hhr/.elan/bin/lake build +LawDiff` 退出码为 1：`newTree_eval` 的正窗口条件分支仍有未解目标，`unchanged_outside` 所用的 `by_contra` 在当前导入下不可用。仅修正这两处证明脚本，分别对公式条件显式分支和使用 `Decidable.byContradiction`。同一命令重查退出码为 0，首次成功后停止。成功输出及公理依赖如下。

```text
ℹ [4/8] Replayed LawDiff.Core.Paths
info: LawDiff/Core/Paths.lean:57:0: 'LawDiff.Core.paths_sound' depends on axioms: [propext, Quot.sound]
info: LawDiff/Core/Paths.lean:58:0: 'LawDiff.Core.paths_complete' depends on axioms: [propext, Quot.sound]
ℹ [6/8] Replayed LawDiff.Diff.Raw
info: LawDiff/Diff/Raw.lean:78:0: 'LawDiff.Diff.leafDifferent_correct' depends on axioms: [propext]
info: LawDiff/Diff/Raw.lean:79:0: 'LawDiff.Diff.rawDiff_exact' depends on axioms: [propext, Quot.sound]
info: LawDiff/Diff/Raw.lean:80:0: 'LawDiff.Diff.rawDiff_entry_correct' depends on axioms: [propext, Quot.sound]
ℹ [7/8] Built LawDiff.Cases.TransitionalBenefit (628ms)
info: LawDiff/Cases/TransitionalBenefit.lean:138:0: 'LawDiff.Cases.TransitionalBenefit.oldTree_eval' depends on axioms: [propext, Quot.sound]
info: LawDiff/Cases/TransitionalBenefit.lean:139:0: 'LawDiff.Cases.TransitionalBenefit.newTree_eval' depends on axioms: [propext, Quot.sound]
info: LawDiff/Cases/TransitionalBenefit.lean:140:0: 'LawDiff.Cases.TransitionalBenefit.caseReport_exact' depends on axioms: [propext, Quot.sound]
info: LawDiff/Cases/TransitionalBenefit.lean:141:0: 'LawDiff.Cases.TransitionalBenefit.caseReport_entry_correct' depends on axioms: [propext, Quot.sound]
info: LawDiff/Cases/TransitionalBenefit.lean:142:0: 'LawDiff.Cases.TransitionalBenefit.report_iff_D' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LawDiff/Cases/TransitionalBenefit.lean:143:0: 'LawDiff.Cases.TransitionalBenefit.region1_amounts' depends on axioms: [propext, Quot.sound]
info: LawDiff/Cases/TransitionalBenefit.lean:144:0: 'LawDiff.Cases.TransitionalBenefit.region2_amounts' depends on axioms: [propext, Quot.sound]
info: LawDiff/Cases/TransitionalBenefit.lean:145:0: 'LawDiff.Cases.TransitionalBenefit.unchanged_outside' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LawDiff/Cases/TransitionalBenefit.lean:146:0: 'LawDiff.Cases.TransitionalBenefit.region1_witness' depends on axioms: [propext]
info: LawDiff/Cases/TransitionalBenefit.lean:147:0: 'LawDiff.Cases.TransitionalBenefit.region2_witness' depends on axioms: [propext]
✔ [8/8] Built LawDiff (255ms)
Build completed successfully (8 jobs).
```

随后执行一次 `/home/hhr/.elan/bin/lake env lean --run scripts/ExportTransitionalBenefit.lean`，退出码为 0。

```text
Wrote 15 raw entries to cases/synthetic/transitional_benefit/report.md
```

## 阶段 3 交付与核验记录

新增 [Report.lean](LawDiff/Diff/Report.lean) 和 [Raw.lean](LawDiff/Diff/Raw.lean)。库入口 [LawDiff.lean](LawDiff.lean) 导入 Raw，[README](README.md) 与本阶段表同步进度。条目只包含 condition、oldOutcome、newOutcome 和 delta 四个语义字段。来源引用与追踪留到来源模型接入时实现。

- `Report n = List (ReportEntry n)`。`ReportHolds R h := ∃ q ∈ R, evalGuard q.condition h = true`。
- `leafDifferent` 对两个金额叶生成表达式不等守卫，对两个相同的非金额标签生成 bot，对不同标签生成 top。`rawDiff oldTree newTree` 为两侧路径的每个有序对生成一个条目，条件为旧路径条件、新路径条件及叶差异守卫的合取。保留全部路径对。
- 两个金额叶的符号差额为 `some (Expr.sub newExpr oldExpr)`，其余为 none。语义差额 `outcomeDelta (.value u) (.value v) = some (v - u)`，其余为 none。

以下定理对任意字段数及相应类型的参数成立。h 取遍全部 Env n。

```lean
leafDifferent_correct :
  evalGuard (leafDifferent oldLeaf newLeaf) h = true ↔
    evalLeaf oldLeaf h ≠ evalLeaf newLeaf h

rawDiff_exact :
  ReportHolds (rawDiff oldTree newTree) h ↔ evalTree oldTree h ≠ evalTree newTree h

rawDiff_entry_correct :
  q ∈ rawDiff oldTree newTree → evalGuard q.condition h = true →
    evalLeaf q.oldOutcome h = evalTree oldTree h ∧
    evalLeaf q.newOutcome h = evalTree newTree h ∧
    q.delta.map (fun e => evalExpr e h) = outcomeDelta (evalTree oldTree h) (evalTree newTree h)
```

`leafDifferent_correct` 按两侧标签分类证明。`mem_rawDiff` 将条目成员关系还原为路径对，`entryFor_active` 用叶差异定理解释该条目的守卫。集合精确性的正向用两次 `paths_sound`，反向先用两次 `paths_complete` 取得见证，再用 `paths_sound` 确定叶值。条目内容定理用 `paths_sound` 对应两侧结果，再用 `leafDelta_correct` 证明整个 Option 相等。

在 `/home/hhr/LawDiff` 使用 `leanprover/lean4:v4.24.0` 执行一次 `/home/hhr/.elan/bin/lake build +LawDiff`，退出码 0。原始输出含同一入口的公理依赖记录。

```text
ℹ [4/7] Replayed LawDiff.Core.Paths
info: LawDiff/Core/Paths.lean:57:0: 'LawDiff.Core.paths_sound' depends on axioms: [propext, Quot.sound]
info: LawDiff/Core/Paths.lean:58:0: 'LawDiff.Core.paths_complete' depends on axioms: [propext, Quot.sound]
✔ [5/7] Built LawDiff.Diff.Report (236ms)
ℹ [6/7] Built LawDiff.Diff.Raw (351ms)
info: LawDiff/Diff/Raw.lean:78:0: 'LawDiff.Diff.leafDifferent_correct' depends on axioms: [propext]
info: LawDiff/Diff/Raw.lean:79:0: 'LawDiff.Diff.rawDiff_exact' depends on axioms: [propext, Quot.sound]
info: LawDiff/Diff/Raw.lean:80:0: 'LawDiff.Diff.rawDiff_entry_correct' depends on axioms: [propext, Quot.sound]
✔ [7/7] Built LawDiff (234ms)
Build completed successfully (7 jobs).
```

## 阶段 2 交付与核验记录

- 新增 [Paths.lean](LawDiff/Core/Paths.lean)，由库入口 [LawDiff.lean](LawDiff.lean) 导入。每条路径保留原符号叶。分支提取只给子路径前置守卫或其否定，按真、假分支顺序连接两个列表，保留不可满足的路径。
- `paths_sound` 对树归纳并泛化路径。从成员关系定位子路径，从路径条件取得守卫值及子路径条件，由归纳假设得到整树与叶求值相等。`paths_complete` 在每个分支按输入下的守卫值选取子树，将其覆盖见证提升为父树路径。两条定理均量化全部 `Env n`，无需 Valid 前提。
- 在 `/home/hhr/LawDiff` 使用 `leanprover/lean4:v4.24.0` 执行一次 `/home/hhr/.elan/bin/lake build +LawDiff`，退出码为 0。两条 `#print axioms` 在同一检查中输出。

```text
ℹ [4/5] Built LawDiff.Core.Paths (304ms)
info: LawDiff/Core/Paths.lean:57:0: 'LawDiff.Core.paths_sound' depends on axioms: [propext, Quot.sound]
info: LawDiff/Core/Paths.lean:58:0: 'LawDiff.Core.paths_complete' depends on axioms: [propext, Quot.sound]
✔ [5/5] Built LawDiff (166ms)
Build completed successfully (5 jobs).
```

阶段 3 可对旧、新树各使用一次覆盖性，取得同一输入下成立的路径对，再用正确性把两侧的叶结果对应到各自整树的结果。这为后续证明路径对报告的无误报和无遗漏提供依据。

## 阶段 1 交付记录

- 库配置与入口：[lean-toolchain](lean-toolchain)、[lakefile.toml](lakefile.toml)、[LawDiff.lean](LawDiff.lean)。版本依据与接口约定见[设计决策](docs/DECISIONS.md)。
- [核心语法](LawDiff/Core/Syntax.lean)定义 Env、Expr、Guard、SymbolicOutcome、Outcome 和 DecisionTree。[解释器](LawDiff/Core/Eval.lean)按结构定义 evalExpr、evalGuard、evalLeaf 和 evalTree。本阶段交付定义，无新增定理。
- 阶段 2 可按 `DecisionTree.ret` 和 `DecisionTree.ite` 提取路径，以 `Guard.top` 表示叶路径条件，用 `Guard.and`、`Guard.not` 累积条件，保留 `SymbolicOutcome n`。路径正确性将用 `evalGuard` 陈述前提，用 `evalTree` 与 `evalLeaf` 陈述结论。
- 阶段 1 实现时只读取规范与目录、查阅官方版本记录、写入配置和源码、更新文档并查看 Git 状态。依赖安装、Lake 构建、Lean 类型与证明检查、测试、实验、推送及发布均未执行。

## 阶段 1 定向核验记录（2026-12-10）

- 固定工具链为 `leanprover/lean4:v4.24.0`。库入口导入 `LawDiff.Core.Eval`，后者导入 `LawDiff.Core.Syntax`，覆盖本次指定的三个模块。
- 在 Ubuntu 的 `/home/hhr/LawDiff` 中执行一次 `lake build +LawDiff`。shell 退出码为 `127`，原始输出如下。

```text
zsh:1: command not found: lake
```

- 当前环境无法调用 Lake，Lean 类型检查未启动。源码及库配置均无修正，阶段 1 保持“已实现待核验”。完成核验需要环境中可调用固定版本的 Lake 和 Lean。阶段 2 仍为“未开始”。

## 阶段 1 环境恢复与定向核验（2026-12-10）

- Ubuntu 用户 `hhr` 的命令路径和 `~/.elan/bin` 中均未找到 elan、lean 或 lake。通过官方安装脚本以 `-y --default-toolchain none --no-modify-path` 安装 elan 4.5.0 到 `/home/hhr/.elan`，再执行 `/home/hhr/.elan/bin/elan toolchain install leanprover/lean4:v4.24.0` 安装固定版本。使用绝对路径调用工具，项目的 `lean-toolchain` 保持原值。
- 工作目录为 `/home/hhr/LawDiff`。通过 `/home/hhr/.elan/bin/lean --version` 得到 `Lean (version 4.24.0, x86_64-unknown-linux-gnu, commit 797c613eb9b6d4ec95db23e3e00af9ac6657f24b, Release)`。
- `elan which` 返回的工具链程序为 `/home/hhr/.elan/toolchains/leanprover--lean4---v4.24.0/bin/lean` 和 `/home/hhr/.elan/toolchains/leanprover--lean4---v4.24.0/bin/lake`。
- 实际检查命令为 `"$HOME/.elan/bin/lake" build +LawDiff`，退出状态为 **0**。原始输出如下。

```text
info: lawdiff: no previous manifest, creating one from scratch
info: toolchain not updated; already up-to-date
✔ [2/4] Built LawDiff.Core.Syntax (328ms)
✔ [3/4] Built LawDiff.Core.Eval (258ms)
✔ [4/4] Built LawDiff (179ms)
Build completed successfully (4 jobs).
```

本次首次检查即通过，覆盖 Syntax、Eval 和库入口。源码、导入和库配置均无需修正。Lake 在本次构建中生成了 manifest。阶段 2 保持“未开始”。

## 阶段 0 交付记录

- 项目入口与进度：[README](README.md) 和本文件。
- 通用语义与研究定位：[SPEC](docs/SPEC.md)、[DECISIONS](docs/DECISIONS.md)、[RELATED_WORK](docs/RELATED_WORK.md)。
- 运行纪律与案例依据：[EXECUTION_POLICY](docs/EXECUTION_POLICY.md)、[合成补贴规格](cases/synthetic/transitional_benefit/spec.md)。
- 本阶段仅做文档与资料读写。依赖安装、构建、Lean 核验、测试、报告生成和实验均未执行。规格中的定理均为后续证明目标，案例表为人工预期。
- 阶段 1 以已固定的核心语法和求值规则为输入，届时确定具体 Lean 4 稳定版本。真实税法的聚合与舍入依据、主方法采用的法律结构机制分别在阶段 7A 和 8 决定。[决策记录](docs/DECISIONS.md)
