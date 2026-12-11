import LawDiff.Evaluation.Input
import LawDiff.Cases.TransitionalBenefitRules
import LawDiff.Cases.ChinaIIT2018Exact
import LawDiff.Cases.ChinaDeduction2023DateAudit

open Lean LawDiff.Evaluation LawDiff.Cases

private def save (id : String) (input : Input n) : IO Unit := do
  IO.FS.writeFile (fixturePath id) ((toJson input).compress ++ "\n")

def main : IO Unit := do
  IO.FS.createDirAll ".lake/evaluation-inputs"
  let old := TransitionalBenefitRules.oldRules
  let new := TransitionalBenefitRules.newRules
  let head :: tail := new | throw (IO.userError "expected the benefit protection rule")
  save "benefit-head" (.rules old new)
  save "benefit-head-change" (.rules old ({head with outcome := .value (.lit 50001)} :: tail))
  save "iit2018-two-bands" (.rules (ChinaIIT2018Exact.oldRules.take 2) (ChinaIIT2018Exact.newRules.take 2))
  save "iit2018-compact" (.trees ChinaIIT2018Exact.oldTree ChinaIIT2018Exact.newTree)
  save "care-date-compact" (.trees ChinaDeduction2023DateAudit.bugTree ChinaDeduction2023Exact.newTree)
  IO.println "Prepared five input pairs from the case definitions."
