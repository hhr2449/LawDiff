# LawDiff 项目状态

**阶段 1 已实现待核验**（2026-12-10）。核心语法与四个求值函数已写入 Lean 库，工具链已固定为 Lean 4.24.0。

| 阶段 | 交付 | 状态 |
| --- | --- | --- |
| 0 | 研究规格、决策、相关工作、执行约定与合成案例预期 | 阶段 0 已完成 |
| 1 | Lean 工具链、核心语法与解释器 | 已实现待核验 |
| 2 | 路径提取、路径正确性和覆盖证明 | 未开始 |
| 3 | 通用原始差分、集合精确性和条目正确性 | 未开始 |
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

## 阶段 1 交付记录

- 库配置与入口：[lean-toolchain](lean-toolchain)、[lakefile.toml](lakefile.toml)、[LawDiff.lean](LawDiff.lean)。版本依据与接口约定见[设计决策](docs/DECISIONS.md)。
- [核心语法](LawDiff/Core/Syntax.lean)定义 Env、Expr、Guard、SymbolicOutcome、Outcome 和 DecisionTree。[解释器](LawDiff/Core/Eval.lean)按结构定义 evalExpr、evalGuard、evalLeaf 和 evalTree。本阶段交付定义，无新增定理。
- 阶段 2 可按 `DecisionTree.ret` 和 `DecisionTree.ite` 提取路径，以 `Guard.top` 表示叶路径条件，用 `Guard.and`、`Guard.not` 累积条件，保留 `SymbolicOutcome n`。路径正确性将用 `evalGuard` 陈述前提，用 `evalTree` 与 `evalLeaf` 陈述结论。
- 本阶段只读取规范与目录、查阅官方版本记录、写入配置和源码、更新文档并查看 Git 状态。依赖安装、Lake 构建、Lean 类型与证明检查、测试、实验、推送及发布均未执行。

## 阶段 0 交付记录

- 项目入口与进度：[README](README.md) 和本文件。
- 通用语义与研究定位：[SPEC](docs/SPEC.md)、[DECISIONS](docs/DECISIONS.md)、[RELATED_WORK](docs/RELATED_WORK.md)。
- 运行纪律与案例依据：[EXECUTION_POLICY](docs/EXECUTION_POLICY.md)、[合成补贴规格](cases/synthetic/transitional_benefit/spec.md)。
- 本阶段仅做文档与资料读写。依赖安装、构建、Lean 核验、测试、报告生成和实验均未执行。规格中的定理均为后续证明目标，案例表为人工预期。
- 阶段 1 以已固定的核心语法和求值规则为输入，届时确定具体 Lean 4 稳定版本。真实税法的聚合与舍入依据、主方法采用的法律结构机制分别在阶段 7A 和 8 决定。[决策记录](docs/DECISIONS.md)
