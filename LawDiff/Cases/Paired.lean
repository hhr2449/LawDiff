import LawDiff.Diff.Paired
import LawDiff.Cases.TransitionalBenefitSimplified
import LawDiff.Cases.ChinaIIT2018Exact

namespace LawDiff.Cases

open LawDiff.Core LawDiff.Diff

namespace TransitionalBenefit

/-- The same handwritten benefit trees used by caseReport. -/
def pairedReport : Report 4 := pairedDiff oldTree newTree
def simplifiedPairedReport : Report 4 := simplifyReport pairedReport

theorem pairedReport_iff_B0 (h : Env 4) :
    ReportHolds pairedReport h ↔ ReportHolds caseReport h :=
  pairedDiff_holds_iff_raw oldTree newTree h

theorem pairedReport_iff_D (h : Env 4) (hv : Valid h) :
    ReportHolds pairedReport h ↔ D h :=
  (pairedReport_iff_B0 h).trans (report_iff_D h hv)

/-- Benefit amounts and their signed difference are in fen. -/
def BenefitAmounts (q : ReportEntry 4) (h : Env 4) : Prop :=
  evalLeaf q.oldOutcome h = .value (oldAmount h) ∧
  evalLeaf q.newOutcome h = .value (newAmount h) ∧
  q.delta.map (fun e => evalExpr e h) = some (newAmount h - oldAmount h)

theorem pairedReport_amounts (q : ReportEntry 4) (h : Env 4)
    (hm : q ∈ pairedReport) (hc : evalGuard q.condition h = true) : BenefitAmounts q h := by
  simpa only [BenefitAmounts, oldTree_eval, newTree_eval, outcomeDelta] using
    pairedDiff_entry_correct oldTree newTree q h hm hc

theorem simplifiedPairedReport_iff_D (h : Env 4) (hv : Valid h) :
    ReportHolds simplifiedPairedReport h ↔ D h :=
  (simplifyReport_holds pairedReport h).trans (pairedReport_iff_D h hv)

theorem simplifiedPairedReport_amounts (q : ReportEntry 4) (h : Env 4)
    (hm : q ∈ simplifiedPairedReport) (hc : evalGuard q.condition h = true) : BenefitAmounts q h :=
  simplifyReport_entry_correct pairedReport h _ _ _ (fun p => pairedReport_amounts p h) q hm hc

theorem simplifiedPairedReport_content (h : Env 4) (o v : Outcome) (d : Option Int) :
    ReportContent simplifiedPairedReport h o v d ↔ ReportContent simplifiedCaseReport h o v d :=
  pairedDiff_simplified_content oldTree newTree h o v d

#print axioms pairedReport_iff_B0
#print axioms pairedReport_iff_D
#print axioms pairedReport_amounts
#print axioms simplifiedPairedReport_iff_D
#print axioms simplifiedPairedReport_amounts
#print axioms simplifiedPairedReport_content

end TransitionalBenefit

namespace ChinaIIT2018Exact

/-- Use the two compact quarter trees used by rawReport. Outputs are in 1/100 fen. -/
def pairedReport : Report 4 := pairedDiff oldTree newTree
def simplifiedPairedReport : Report 4 := simplifyReport pairedReport

theorem pairedReport_iff_B0 (h : Env 4) :
    ReportHolds pairedReport h ↔ ReportHolds rawReport h :=
  pairedDiff_holds_iff_raw oldTree newTree h

theorem pairedReport_exact (h : Env 4) (domain : Valid h ∧ InQuarter h) :
    ReportHolds pairedReport h ↔ oldExact h ≠ newExact h :=
  (pairedReport_iff_B0 h).trans (rawReport_exact h domain)

theorem pairedReport_amounts (q : ReportEntry 4) (h : Env 4) (domain : Valid h ∧ InQuarter h)
    (hm : q ∈ pairedReport) (hc : evalGuard q.condition h = true) : EntryAmounts q h := by
  obtain ⟨ho, hn⟩ := formula_amounts h domain
  simpa only [EntryAmounts, ho, hn, outcomeDelta] using pairedDiff_entry_correct oldTree newTree q h hm hc

theorem simplifiedPairedReport_exact (h : Env 4) (domain : Valid h ∧ InQuarter h) :
    ReportHolds simplifiedPairedReport h ↔ oldExact h ≠ newExact h :=
  (simplifyReport_holds pairedReport h).trans (pairedReport_exact h domain)

theorem simplifiedPairedReport_amounts (q : ReportEntry 4) (h : Env 4) (domain : Valid h ∧ InQuarter h)
    (hm : q ∈ simplifiedPairedReport) (hc : evalGuard q.condition h = true) : EntryAmounts q h :=
  simplifyReport_entry_correct pairedReport h _ _ _ (fun p => pairedReport_amounts p h domain) q hm hc

theorem simplifiedPairedReport_content (h : Env 4) (o v : Outcome) (d : Option Int) :
    ReportContent simplifiedPairedReport h o v d ↔ ReportContent simplifiedReport h o v d :=
  pairedDiff_simplified_content oldTree newTree h o v d

#print axioms pairedReport_iff_B0
#print axioms pairedReport_exact
#print axioms pairedReport_amounts
#print axioms simplifiedPairedReport_exact
#print axioms simplifiedPairedReport_amounts
#print axioms simplifiedPairedReport_content

end ChinaIIT2018Exact
end LawDiff.Cases
