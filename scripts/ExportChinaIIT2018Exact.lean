import LawDiff.Cases.ChinaIIT2018Exact
import LawDiff.Diff.Render

open LawDiff.Core LawDiff.Law LawDiff.Diff LawDiff.Cases.ChinaIIT2018Exact

private def fieldName : Fin 4 → String
  | 0 => "m"
  | 1 => "g"
  | 2 => "s"
  | 3 => "k"

private def ruleLine (r : Rule 4) : String :=
  s!"| `{r.id}` | {r.source.location} | {r.priority} |"

private def reportTable (report : Report 4) : List String :=
  ["| 自动生成的条件 | 旧精确公式税额（百分之一分） | 新精确公式税额（百分之一分） | 精确公式差额（新减旧，百分之一分） |",
   "| --- | --- | --- | --- |"] ++ report.map (reportRowText fieldName)

def main : IO Unit := do
  let raw := rawReport
  let reduced := simplifiedReport
  let lines := [
    "# 2018 年第四季度工资薪金个税过渡 · 精确公式税额差分", "",
    "比较同一普通境内工资收款月的旧制延续与第四季度过渡制度。共同输入为取得月序 m、工资 g、个人准扣三险一金 s、其他共同准扣额 k。金额输入均为分，g、s、k 非负，m 在 10 至 12 之间（含端点）。同一扣缴义务人的月收入和扣除已归集，依法提前支付的特殊人月按规格排除。[输入契约](model_notes.md)", "",
    "**精确公式税额／差额，单位为百分之一分**（1 单位 = 0.0001 元）。两侧分别减去当月基本费用 350000 分和 500000 分，税基非正取零。正税基按本世界税档计算 `ratePct × bFen − 100 × quickDeductionFen`。最终整分转换及其历史依据留待阶段 7B2，以下金额均在该转换之前。", "",
    "## 法源与模型", "",
    "M 的归集与扣除依据见 S1、S2、S3、S4、S7、S8。O0、T0 处理非正余额，O1–O7 对应旧含税表各档，T1–T7 对应过渡月表各档。[法源条款及逐档税表](sources.md)", "",
    "| 规则 | 模型中的条款定位 | 优先级 |", "| --- | --- | --- |"
  ] ++ (oldRules ++ newRules).map ruleLine ++ [
    "", "案例紧凑树每侧先判断第四季度，再依次判断非正余额与含上端点的税档。窗口外返回 NoRule。它由案例直接构造，与来源规则列表的求值对应由 `oldRules_eq_tree`、`newRules_eq_tree` 给出。通用编译器的语义参照见 `rawReport_iff_rulesDiff`。", "",
    s!"## 原始报告（{raw.length} 条）", "",
    "`rawReport := rawDiff oldTree newTree`。条件可以重复或不可满足。", ""
  ] ++ reportTable raw ++ [
    "", s!"## 简化报告（{reduced.length} 条）", "",
    "`simplifiedReport := simplifyReport rawReport`。保留下来的符号条件是候选区域，尚未逐条证明存在满足该条件的有效案件。", ""
  ] ++ reportTable reduced ++ [
    "", "## 公式对应与报告正确性", "",
    "定理位于 `LawDiff.Cases.ChinaIIT2018Exact`。`oldTree_eval`、`newTree_eval` 对应独立整数公式。`rawReport_exact`、`simplifiedReport_exact` 描述有效第四季度案件的精确差异覆盖。`rawReport_entry_correct`、`simplifiedReport_entry_correct` 给出每条成立记录的两侧金额及完整可选差额。[模型及证明](../../../LawDiff/Cases/ChinaIIT2018Exact.lean)", "",
    "`precision_350017` 对应扣除共同项目后为 350017 分的案件。`commonConversion_ne` 说明若两侧分别施加相同转换后金额不同，则精确公式金额必不同。最终差额应在各侧转换完成后以新减旧。", ""
  ]
  let path := "cases/real/china_iit_2018/report-exact.md"
  IO.FS.writeFile path (String.intercalate "\n" lines)
  IO.println s!"Wrote {raw.length} raw and {reduced.length} simplified entries to {path}"
