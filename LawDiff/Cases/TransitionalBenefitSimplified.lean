import LawDiff.Cases.TransitionalBenefit
import LawDiff.Diff.Simplify

namespace LawDiff.Cases.TransitionalBenefit

open LawDiff.Core LawDiff.Diff

def simplifiedCaseReport : Report 4 := simplifyReport caseReport

theorem simplified_iff_original (h : Env 4) :
    ReportHolds simplifiedCaseReport h ↔ ReportHolds caseReport h :=
  simplifyReport_holds caseReport h

theorem simplified_iff_D (h : Env 4) (hv : Valid h) :
    ReportHolds simplifiedCaseReport h ↔ D h :=
  (simplified_iff_original h).trans (report_iff_D h hv)

theorem simplified_entry_correct (q : ReportEntry 4) (h : Env 4)
    (hm : q ∈ simplifiedCaseReport) (hc : evalGuard q.condition h = true) :
    evalLeaf q.oldOutcome h = evalTree oldTree h ∧ evalLeaf q.newOutcome h = evalTree newTree h ∧
    q.delta.map (fun e => evalExpr e h) = outcomeDelta (evalTree oldTree h) (evalTree newTree h) :=
  simplifyReport_entry_correct caseReport h _ _ _ (fun p => caseReport_entry_correct p h) q hm hc

theorem simplified_deltas :
    simplifiedCaseReport.map ReportEntry.delta =
      [some (.lit 20000), some (Expr.sub (.lit 120000) (.var 0))] := by decide

/-- Each witness activates its own row in the generated list, in report order. -/
theorem simplified_witnesses :
    Valid (facts 0 0 100 100) ∧ Valid (facts 119999 0 100 199) ∧
    simplifiedCaseReport.map (fun q => evalGuard q.condition (facts 0 0 100 100)) = [true, false] ∧
    simplifiedCaseReport.map (fun q => evalGuard q.condition (facts 119999 0 100 199)) = [false, true] := by
  unfold Valid
  decide

#print axioms simplified_iff_D
#print axioms simplified_entry_correct
#print axioms simplified_deltas
#print axioms simplified_witnesses

end LawDiff.Cases.TransitionalBenefit
