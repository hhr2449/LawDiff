# LawDiff 项目状态

**阶段 3 已核验**（2026-12-10）。Lean 4.24.0 已检查原始差分的影响集合精确性和逐条内容正确性。

| 阶段 | 交付 | 状态 |
| --- | --- | --- |
| 0 | 研究规格、决策、相关工作、执行约定与合成案例预期 | 阶段 0 已完成 |
| 1 | Lean 工具链、核心语法与解释器 | 已通过 Lean 类型检查 |
| 2 | 路径提取、路径正确性和覆盖证明 | 已核验 |
| 3 | 通用原始差分、集合精确性和条目正确性 | 已核验 |
| 4 | 合成案例建模、报告绑定与个案证明 | 未开始 |
| 5 | 显式优先级规则及编译保持证明 | 未开始 |
| 6 | 报告简化及保持证明 | 未开始 |
| 7A | 2018 年真实案例的法源与建模规格 | 未开始 |
| 7B | 2018 年模型与完整报告 | 未开始 |
| 8 | B1、主方法 M 与优化保持证明 | 未开始 |
| 9 | 2023 年案例与独立迁移案例 | 未开始 |
| 10 | 固定评价方案和记录入口 | 未开始 |
| 11A | 执行已固定的评价 | 未开始 |
| 11B | 基于实际证据的论文与复现说明 | 未开始 |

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
