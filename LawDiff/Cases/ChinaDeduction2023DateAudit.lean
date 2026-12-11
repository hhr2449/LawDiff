import LawDiff.Cases.ChinaDeduction2023Audit

namespace LawDiff.Cases.ChinaDeduction2023DateAudit

open LawDiff.Core LawDiff.Diff LawDiff.Cases.ChinaDeduction2023Exact
open LawDiff.Cases.ChinaDeduction2023Audit

/-- Length of [9,13) ∩ [b,b+36). January 2023 has index 1. -/
def lateMonths (b : Int) : Int := max 0 (min 13 (b + 36) - max 9 b)

theorem lateMonths_bounds (b : Int) :
    0 ≤ lateMonths b ∧ lateMonths b ≤ eligibleMonths b ∧ lateMonths b ≤ 4 := by
  unfold lateMonths eligibleMonths
  omega

/-- Injected error: apply the old rate all year and the increase only in September–December.
    Both deduction terms are in fen. -/
def bugDeductionFen (h : Env 5) : Int :=
  oldDeductionFen h + (1000 * h 3) * lateMonths (h 2)

def bugBaseFen (h : Env 5) : Int := commonBalanceFen h - bugDeductionFen h

/-- Exact formula tax in hundredths of a fen, before any final conversion. -/
def bugExact (h : Env 5) : Int := annualTax (bugBaseFen h)

private theorem bugDeduction_weighted (h : Env 5) :
    bugDeductionFen h = (1000 * h 3) * (eligibleMonths (h 2) + lateMonths (h 2)) :=
  (Int.mul_add _ _ _).symm

theorem deduction_order (h : Env 5) (hv : Valid h) :
    oldDeductionFen h ≤ bugDeductionFen h ∧ bugDeductionFen h ≤ newDeductionFen h := by
  have k : 0 ≤ 1000 * h 3 := by
    rcases hv.2.2.2 with ⟨hp, _⟩ | ⟨hp, _⟩ | ⟨hp, _⟩ <;> omega
  obtain ⟨nonneg, subset, _⟩ := lateMonths_bounds (h 2)
  have extra := Int.mul_nonneg k nonneg
  have bound : (1000 * h 3) * lateMonths (h 2) ≤ oldDeductionFen h :=
    Int.mul_le_mul_of_nonneg_left subset k
  rw [bugDeductionFen, deduction_doubles]
  omega

theorem tax_order (h : Env 5) (hv : Valid h) :
    newExact h ≤ bugExact h ∧ bugExact h ≤ oldExact h := by
  obtain ⟨lower, upper⟩ := deduction_order h hv
  exact ⟨annualTax_mono _ _ (Int.sub_le_sub_left upper _),
    annualTax_mono _ _ (Int.sub_le_sub_left lower _)⟩

/-- Weighted months: each eligible month contributes one old monthly share,
    with a second share for each eligible month at or after September. -/
private def weightedMonthsByBirth (b : Int) : Int :=
  if b ≤ -35 then 0 else if b ≤ -27 then b + 35
  else if b ≤ -24 then (b + 35) + (b + 27)
  else if b ≤ 1 then 16 else if b ≤ 9 then (13 - b) + 4
  else if b ≤ 12 then 2 * (13 - b) else 0

private theorem weightedMonths_correct (b : Int) :
    weightedMonthsByBirth b = eligibleMonths b + lateMonths b := by
  unfold weightedMonthsByBirth eligibleMonths lateMonths
  (repeat' split) <;> omega

/-- The legal share branch supplies a literal monthly amount k in fen.
    Reuse the original annual schedule at every leaf. -/
private def monthTree (k : Int) : DecisionTree 5 :=
  let b : Expr 5 := .var 2
  let upto := fun (cap : Int) => Guard.le b (.lit cap)
  let charge := fun e => annualTreeForDeduction (.scale k e)
  let remaining := Expr.sub (.lit 13) b
  .ite (upto (-35)) (charge (.lit 0)) <|
  .ite (upto (-27)) (charge (.add b (.lit 35))) <|
  .ite (upto (-24)) (charge (.add (.add b (.lit 35)) (.add b (.lit 27)))) <|
  .ite (upto 1) (charge (.lit 16)) <|
  .ite (upto 9) (charge (.add remaining (.lit 4))) <|
  .ite (upto 12) (charge (.scale 2 remaining)) (charge (.lit 0))

private theorem monthTree_eval (k : Int) (h : Env 5) :
    evalTree (monthTree k) h =
      .value (annualTax (commonBalanceFen h - k * (eligibleMonths (h 2) + lateMonths (h 2)))) := by
  rw [← weightedMonths_correct]
  simp only [monthTree, weightedMonthsByBirth, evalTree, annualTreeForDeduction_eval,
    evalGuard, decide_eq_true_eq, evalExpr, Expr.sub, Int.sub_eq_add_neg]
  (repeat' split) <;> simp_all

def bugTree : DecisionTree 5 :=
  .ite sharesGuard
    (.ite (pairGuard 0 100) (annualTreeForDeduction (.lit 0))
      (.ite (pairGuard 50 50) (monthTree 50000) (monthTree 100000)))
    (.ret .noRule)

theorem bugTree_eval (h : Env 5) (hv : Valid h) :
    evalTree bugTree h = .value (bugExact h) := by
  have legal := (sharesGuard_correct h).mpr hv.2.2.2
  rcases hv.2.2.2 with ⟨hp, hq⟩ | ⟨hp, hq⟩ | ⟨hp, hq⟩ <;>
    simp [bugTree, evalTree, legal, pairGuard, evalGuard, evalExpr, hp, hq, monthTree_eval,
      annualTreeForDeduction_eval, bugExact, bugBaseFen, bugDeduction_weighted]

/-- Old column = injected date error; new column = correct retrospective standard. -/
def dateRawReport : Report 5 := pairedDiff bugTree newTree
def dateReport : Report 5 := simplifyReport dateRawReport

theorem dateReport_exact (h : Env 5) (hv : Valid h) :
    ReportHolds dateReport h ↔ bugExact h ≠ newExact h := by
  rw [dateReport, simplifyReport_holds, dateRawReport, pairedDiff_exact,
    bugTree_eval h hv, newTree_eval h hv]
  simp

theorem dateReport_entry_correct (q : ReportEntry 5) (h : Env 5) (hv : Valid h)
    (hm : q ∈ dateReport) (hc : evalGuard q.condition h = true) :
    evalLeaf q.oldOutcome h = .value (bugExact h) ∧
    evalLeaf q.newOutcome h = .value (newExact h) ∧
    q.delta.map (fun e => evalExpr e h) = some (newExact h - bugExact h) := by
  refine simplifyReport_entry_correct dateRawReport h _ _ _ ?_ q hm hc
  intro p hp active
  simpa only [bugTree_eval h hv, newTree_eval h hv, outcomeDelta] using
    pairedDiff_entry_correct bugTree newTree p h hp active

theorem dateReport_impact_iff (h : Env 5) (hv : Valid h) :
    ReportHolds dateReport h ↔
      bugDeductionFen h < newDeductionFen h ∧ 0 < bugBaseFen h := by
  rw [dateReport_exact h hv]
  change annualTax (bugBaseFen h) ≠ annualTax (newBaseFen h) ↔ _
  have order := (deduction_order h hv).2
  have gap : bugBaseFen h - newBaseFen h = newDeductionFen h - bugDeductionFen h := by
    change (commonBalanceFen h - bugDeductionFen h) - (commonBalanceFen h - newDeductionFen h) =
      newDeductionFen h - bugDeductionFen h
    omega
  constructor
  · intro diff
    have unequal : bugBaseFen h ≠ newBaseFen h := fun eq => diff (congrArg annualTax eq)
    have taxable : ¬ bugBaseFen h ≤ 0 := by
      intro zero
      exact diff ((annualTax_of_nonpos _ zero).trans (annualTax_of_nonpos _ (by omega)).symm)
    exact ⟨by omega, by omega⟩
  · rintro ⟨missed, taxable⟩
    by_cases zero : newBaseFen h ≤ 0
    · rw [annualTax_of_nonpos _ zero]
      exact Int.ne_of_gt (annualTax_pos _ taxable)
    · exact Int.ne_of_gt (annualTax_strict_of_pos _ _ (by omega) (by omega))

theorem crossBand_date_inputs :
    Valid crossBandFacts ∧ eligibleMonths (crossBandFacts 2) = 3 ∧ lateMonths (crossBandFacts 2) = 0 ∧
    bugDeductionFen crossBandFacts = 150000 ∧ newDeductionFen crossBandFacts = 300000 ∧
    bugBaseFen crossBandFacts = 3650000 ∧ newBaseFen crossBandFacts = 3500000 := by
  obtain ⟨hv, months, oldDed, newDed, oldBase, newBase⟩ := crossBandFacts_inputs
  have late : lateMonths (crossBandFacts 2) = 0 := by decide
  have ded : bugDeductionFen crossBandFacts = oldDeductionFen crossBandFacts := by
    simp [bugDeductionFen, late]
  exact ⟨hv, months, late, ded.trans oldDed, newDed, by simpa only [bugBaseFen, ded] using oldBase,
    newBase⟩

theorem crossBand_date_result :
    evalTree bugTree crossBandFacts = .value 11300000 ∧
    evalTree newTree crossBandFacts = .value 10500000 ∧
    outcomeDelta (evalTree bugTree crossBandFacts) (evalTree newTree crossBandFacts) = some (-800000) ∧
    ReportHolds dateReport crossBandFacts ∧
    ReportContent dateReport crossBandFacts (.value 11300000) (.value 10500000) (some (-800000)) := by
  obtain ⟨hv, _, _, _, _, bugBase, newBase⟩ := crossBand_date_inputs
  have bugTax : bugExact crossBandFacts = 11300000 := by rw [bugExact, bugBase] <;> decide
  have newTax : newExact crossBandFacts = 10500000 := by rw [newExact, newBase] <;> decide
  have bugEval := (bugTree_eval crossBandFacts hv).trans (congrArg Outcome.value bugTax)
  have newEval := (newTree_eval crossBandFacts hv).trans (congrArg Outcome.value newTax)
  have hit := (dateReport_exact crossBandFacts hv).mpr (by rw [bugTax, newTax] <;> decide)
  refine ⟨bugEval, newEval, ?_, hit, ?_⟩
  · rw [bugEval, newEval] <;> decide
  · obtain ⟨q, member, active⟩ := hit
    refine ⟨q, member, active, ?_⟩
    simpa only [bugTax, newTax] using dateReport_entry_correct q crossBandFacts hv member active

#print axioms lateMonths_bounds
#print axioms deduction_order
#print axioms tax_order
#print axioms bugTree_eval
#print axioms dateReport_exact
#print axioms dateReport_entry_correct
#print axioms dateReport_impact_iff
#print axioms crossBand_date_inputs
#print axioms crossBand_date_result

end LawDiff.Cases.ChinaDeduction2023DateAudit
