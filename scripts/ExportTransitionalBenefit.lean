import LawDiff.Cases.TransitionalBenefit

open LawDiff.Core LawDiff.Diff LawDiff.Cases.TransitionalBenefit

private def fieldName : Fin 4 → String
  | 0 => "y"
  | 1 => "p"
  | 2 => "a"
  | 3 => "t"

private def exprText : Expr 4 → String
  | .lit z => toString z
  | .var i => fieldName i
  | .add x (.neg y) => s!"({exprText x} − {exprText y})"
  | .add x y => s!"({exprText x} + {exprText y})"
  | .neg x => s!"(−{exprText x})"
  | .scale c x => s!"({c} × {exprText x})"

private def guardText : Guard 4 → String
  | .top => "⊤"
  | .bot => "⊥"
  | .le x y => s!"({exprText x} ≤ {exprText y})"
  | .eq x y => s!"({exprText x} = {exprText y})"
  | .not (.le x y) => s!"({exprText y} < {exprText x})"
  | .not (.eq x y) => s!"({exprText x} ≠ {exprText y})"
  | .not g => s!"(¬{guardText g})"
  | .and g k => s!"({guardText g} ∧ {guardText k})"
  | .or g k => s!"({guardText g} ∨ {guardText k})"

private def outcomeText : SymbolicOutcome 4 → String
  | .value e => s!"Value({exprText e})"
  | .noRule => "NoRule"
  | .conflict => "Conflict"

private def rowText (q : ReportEntry 4) : String :=
  let delta := match q.delta with
    | some e => exprText e
    | none => "无金额差额"
  s!"| `{guardText q.condition}` | `{outcomeText q.oldOutcome}` | `{outcomeText q.newOutcome}` | `{delta}` |"

def main : IO Unit := do
  let rows := caseReport.map rowText
  let content := String.intercalate "\n" ([
    "# 合成补贴 · 过渡期调整影响报告", "",
    "比较同一人在同一观察日的两种制度：旧公式继续适用，或引入限时调整。金额以分计，差额为新额减旧额。",
    "字段依次为收入 `y`、保护标记 `p`（0 或 1）、资格取得日 `a` 和观察日 `t`。收入无上界，日期为同一起点的整数日序。",
    "两侧共用 `Valid(h) ≡ 0 ≤ y ∧ (p = 0 ∨ p = 1) ∧ a ≤ t`。[预先给定的案例规格](spec.md)", "",
    "## 原始报告", "",
    s!"以下 {rows.length} 行按 `LawDiff.Cases.TransitionalBenefit.caseReport` 的列表顺序生成，保留全部路径对。某行只在其条件成立时命中。",
    "定义为 `caseReport := rawDiff oldTree newTree`。同一命名空间内的 `caseReport_exact` 核验命中集合，`caseReport_entry_correct` 核验每个命中条目的旧额、新额和差额。[Lean 定义与证明](../../../LawDiff/Cases/TransitionalBenefit.lean)", "",
    "| 条件 | 旧符号结果 | 新符号结果 | 符号差额（分） |", "| --- | --- | --- | --- |"
  ] ++ rows ++ [
    "", "## 已证明的人工摘要", "",
    "下表只讨论 Valid 域。记 `W ≡ p = 0 ∧ 100 ≤ t < 200 ∧ a ≥ 100`。定理 `report_iff_D` 证明实际报告命中当且仅当 `D ≡ W ∧ y < 120000`。", "",
    "| 有效案件区域 | 旧额（分） | 新额（分） | 新减旧（分） | 依据 |", "| --- | ---: | ---: | ---: | --- |",
    "| W 且 0 ≤ y < 100000 | 100000 − y | 120000 − y | 20000 | `region1_amounts` |",
    "| W 且 100000 ≤ y < 120000 | 0 | 120000 − y | 120000 − y | `region2_amounts` |",
    "| 其余有效案件（¬D） | 按旧公式 | 与旧额相同 | 0 | `unchanged_outside` |", "",
    "人工推导先按保护标记和调整日期分情况。辅助引理 `benefitAt_eval` 将收入阈值分支对应到取正部的金额公式，`adjustmentDates_eval` 对应半开时间窗口；`oldTree_eval` 和 `newTree_eval` 分别对应两棵树的最终金额。在 W 内，`amounts_in_window` 给出两侧正部，再按收入阈值作整数运算。第一区域的两笔金额相减抵消收入项；第二区域的旧额为零。窗口外或收入达到调整上限时均无差额。",
    "两个区域的有效见证分别为 `(0,0,100,100)` 和 `(119999,0,100,199)`，对应 `region1_witness` 和 `region2_witness`。摘要来自上述案例证明，原始条目保留在前表。", ""
  ])
  let output := "cases/synthetic/transitional_benefit/report.md"
  IO.FS.writeFile output content
  IO.println s!"Wrote {rows.length} raw entries to {output}"
