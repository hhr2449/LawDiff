import LawDiff.Cases.TransitionalBenefitSimplified
import LawDiff.Cases.TransitionalBenefitRender

open LawDiff.Cases.TransitionalBenefit

def main : IO Unit := do
  let rows := simplifiedCaseReport.map rowText
  let content := String.intercalate "\n" ([
    "# 过渡期补贴 · 自动简化报告", "",
    s!"原始报告 {caseReport.length} 条，简化后 {rows.length} 条。下表直接读取 `simplifiedCaseReport := simplifyReport caseReport`。旧额、新额、差额均以分计，差额取新减旧。[原始报告与阶段 4 人工摘要](report.md)", "",
    "收入为 y，保护标记为 p，资格取得日为 a，观察日为 t。规则比较同一事实下的旧公式延续世界与限时调整世界。",
    "通用简化对全部整数输入保持语义。案例的有效域为 `0 ≤ y ∧ (p = 0 ∨ p = 1) ∧ a ≤ t`；在该域内，报告命中等价于原规格的 D。", "",
    "| 自动生成的条件 | 旧符号结果 | 新符号结果 | 符号差额（分） |", "| --- | --- | --- | --- |"
  ] ++ rows ++ [
    "", "## 报告与证明", "",
    "表中条件、结果和差额来自同一份生成列表。通用定理 `LawDiff.Diff.simplifyReport_content` 保持每个输入上的全部旧结果、新结果及可选差额组合，`simplifyReport_holds` 保持覆盖，`simplifyReport_entry_correct` 传递逐条正确性。[简化器与保持证明](../../../LawDiff/Diff/Simplify.lean)", "",
    "案例定理位于 `LawDiff.Cases.TransitionalBenefit`。`simplified_iff_D` 对应有效域上的 D，`simplified_entry_correct` 对应两棵原树的求值，`simplified_deltas` 核验列表里的差额表达式。`simplified_witnesses` 核验两个有效输入：按 (y,p,a,t) 顺序，(0,0,100,100) 仅命中第一行，(119999,0,100,199) 仅命中第二行。[案例定义与定理](../../../LawDiff/Cases/TransitionalBenefitSimplified.lean)", "",
    "## 化简规则与边界", "",
    "算术改写包括常量折叠、加减零、双重取负、常数乘法、相同式相减和两和式的共同右项消去。比较式的差化为常量时可直接判定。守卫传播真假、消去双重否定，展开合取以去重、检查互补条件及同一整数变量的上下界矛盾。仅删除条件化为假的条目。旧结果、新结果和可选差额在语法上全部相同的条目可以用析取合并。", "",
    "表中保留了仍有语义的原路径条件，以及本轮规则未消去的冗余界限。按有效域解读，第一行包含收入 100000，第二行从严格大于 100000 开始，收入 120000 已无影响。阶段 4 的人工摘要把 100000 分给第二区域；两种分配在该点均给出旧额 0、新额 20000。", "",
    "区间检查只识别同一字段与整数常量形成的上下界。跨变量推理、在路径前提下求解一般线性约束、全局最少分区均超出本轮规则范围。", ""
  ])
  let output := "cases/synthetic/transitional_benefit/report-simplified.md"
  IO.FS.writeFile output content
  IO.println s!"Wrote {rows.length} simplified entries from {caseReport.length} raw entries to {output}"
