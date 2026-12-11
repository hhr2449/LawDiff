import LawDiff.Law.MaskedDiff
import LawDiff.Cases.TransitionalBenefitRules
import LawDiff.Cases.Paired

namespace LawDiff.Cases

open LawDiff.Core LawDiff.Diff LawDiff.Law

namespace TransitionalBenefitRules

open TransitionalBenefit

/-- Reduce the generic check on the existing source lists, before any tree is constructed. -/
theorem commonHead_passes : canMaskHead oldRules newRules = true := by decide

def maskedReport : Report 4 := maskedRulesDiff oldRules newRules
def simplifiedMaskedReport : Report 4 := simplifyReport maskedReport

theorem maskedReport_iff_D (h : Env 4) (hv : Valid h) : ReportHolds maskedReport h ↔ D h := by
  change ReportHolds (maskedRulesDiff oldRules newRules) h ↔ D h
  rw [maskedRulesDiff_exact, ← rulesDiff_exact]
  exact ruleCaseReport_iff_D h hv

/-- Both benefit amounts and new minus old are in fen. -/
theorem maskedReport_amounts (q : ReportEntry 4) (h : Env 4)
    (hm : q ∈ maskedReport) (hc : evalGuard q.condition h = true) : BenefitAmounts q h := by
  simpa only [BenefitAmounts, oldRules_eq_tree, newRules_eq_tree, oldTree_eval, newTree_eval,
    outcomeDelta] using maskedRulesDiff_entry_correct oldRules newRules q h hm hc

theorem simplifiedMaskedReport_iff_D (h : Env 4) (hv : Valid h) :
    ReportHolds simplifiedMaskedReport h ↔ D h :=
  (simplifyReport_holds maskedReport h).trans (maskedReport_iff_D h hv)

theorem simplifiedMaskedReport_amounts (q : ReportEntry 4) (h : Env 4)
    (hm : q ∈ simplifiedMaskedReport) (hc : evalGuard q.condition h = true) : BenefitAmounts q h :=
  simplifyReport_entry_correct maskedReport h _ _ _ (fun p => maskedReport_amounts p h) q hm hc

#print axioms commonHead_passes
#print axioms maskedReport_iff_D
#print axioms maskedReport_amounts
#print axioms simplifiedMaskedReport_iff_D
#print axioms simplifiedMaskedReport_amounts

end TransitionalBenefitRules

namespace ChinaIIT2018Exact

theorem band_priorities_zero :
    oldRules.all (fun r => r.priority == 0) = true ∧
    newRules.all (fun r => r.priority == 0) = true := by decide

theorem commonHead_fails : canMaskHead oldRules newRules = false := by decide

def maskedReport : Report 4 := maskedRulesDiff oldRules newRules

/-- Equality with source-level B1 follows from the check alone. Neither report is unfolded. -/
theorem maskedReport_fallback : maskedReport = pairedRulesDiff oldRules newRules :=
  maskedRulesDiff_fallback oldRules newRules commonHead_fails

#print axioms band_priorities_zero
#print axioms commonHead_fails
#print axioms maskedReport_fallback

end ChinaIIT2018Exact
end LawDiff.Cases
