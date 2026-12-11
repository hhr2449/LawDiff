import LawDiff.Cases.ChinaDeduction2023Exact

namespace LawDiff.Cases.ChinaDeduction2023Audit

open LawDiff.Core LawDiff.Diff LawDiff.Cases.ChinaDeduction2023Exact

theorem oldDeductionFen_nonneg (h : Env 5) (hv : Valid h) : 0 ≤ oldDeductionFen h := by
  have share : 0 ≤ h 3 := by
    rcases hv.2.2.2 with ⟨hp, _⟩ | ⟨hp, _⟩ | ⟨hp, _⟩ <;> omega
  change 0 ≤ (1000 * h 3) * eligibleMonths (h 2)
  exact Int.mul_nonneg (Int.mul_nonneg (by decide) share) (eligibleMonths_bounds (h 2)).1

/-- Both bases are signed balances in fen, before the zero-tax branch. -/
theorem newBaseFen_eq_sub (h : Env 5) : newBaseFen h = oldBaseFen h - oldDeductionFen h := by
  change commonBalanceFen h - newDeductionFen h =
    (commonBalanceFen h - oldDeductionFen h) - oldDeductionFen h
  rw [deduction_doubles h]
  omega

theorem annualTax_of_nonpos (b : Int) (hb : b ≤ 0) : annualTax b = 0 := by
  simp [annualTax, hb]

theorem annualTax_pos (b : Int) (hb : 0 < b) : 0 < annualTax b := by
  unfold annualTax
  (repeat' split) <;> omega

set_option maxHeartbeats 1000000 in
/-- Split on tax bands for arbitrary bases, including pairs in different bands. -/
theorem annualTax_strict_of_pos (a b : Int) (ha : 0 < a) (hab : a < b) :
    annualTax a < annualTax b := by
  unfold annualTax
  (repeat' split) <;> omega

theorem annualTax_mono (a b : Int) (hab : a ≤ b) : annualTax a ≤ annualTax b := by
  by_cases ha : a ≤ 0
  · rw [annualTax_of_nonpos a ha]
    by_cases hb : b ≤ 0
    · simp [annualTax_of_nonpos b hb]
    · exact Int.le_of_lt (annualTax_pos b (by omega))
  · by_cases same : a = b
    · subst b
      exact Int.le_refl _
    · exact Int.le_of_lt (annualTax_strict_of_pos a b (by omega) (by omega))

/-- Amounts are exact annual formula taxes in hundredths of a fen. -/
theorem newExact_le_oldExact (h : Env 5) (hv : Valid h) : newExact h ≤ oldExact h := by
  change annualTax (newBaseFen h) ≤ annualTax (oldBaseFen h)
  apply annualTax_mono
  rw [newBaseFen_eq_sub]
  have nonneg := oldDeductionFen_nonneg h hv
  omega

theorem mainReport_impact_iff (h : Env 5) (hv : Valid h) :
    ReportHolds mainReport h ↔ 0 < oldDeductionFen h ∧ 0 < oldBaseFen h := by
  rw [mainReport_exact h hv]
  change annualTax (oldBaseFen h) ≠ annualTax (newBaseFen h) ↔ _
  have nonneg := oldDeductionFen_nonneg h hv
  have bases := newBaseFen_eq_sub h
  constructor
  · intro changed
    have nonzero : oldDeductionFen h ≠ 0 := by
      intro zero
      apply changed
      exact congrArg annualTax (show oldBaseFen h = newBaseFen h by omega)
    have taxable : ¬ oldBaseFen h ≤ 0 := by
      intro oldNonpos
      have newNonpos : newBaseFen h ≤ 0 := by omega
      exact changed ((annualTax_of_nonpos _ oldNonpos).trans (annualTax_of_nonpos _ newNonpos).symm)
    exact ⟨by omega, by omega⟩
  · rintro ⟨deductionPos, oldPos⟩
    by_cases newNonpos : newBaseFen h ≤ 0
    · rw [annualTax_of_nonpos _ newNonpos]
      exact Int.ne_of_gt (annualTax_pos _ oldPos)
    · exact Int.ne_of_gt (annualTax_strict_of_pos (newBaseFen h) (oldBaseFen h) (by omega) (by omega))

/-- Wages 98,000 yuan, no other common deductions, April 2020 birth, 50/50 allocation. -/
def crossBandFacts : Env 5 := fun i =>
  match i.val with
  | 0 => 9800000
  | 1 => 0
  | 2 => monthIndex 2020 4
  | _ => 50

theorem crossBandFacts_inputs :
    Valid crossBandFacts ∧ eligibleMonths (crossBandFacts 2) = 3 ∧
    oldDeductionFen crossBandFacts = 150000 ∧ newDeductionFen crossBandFacts = 300000 ∧
    oldBaseFen crossBandFacts = 3650000 ∧ newBaseFen crossBandFacts = 3500000 := by
  have valid : Valid crossBandFacts := by unfold Valid LegalShares; decide
  have months : eligibleMonths (crossBandFacts 2) = 3 := april2020_months
  have oldDed : oldDeductionFen crossBandFacts = 150000 := by
    change (1000 * 50 : Int) * eligibleMonths (crossBandFacts 2) = 150000
    rw [months] <;> decide
  have newDed : newDeductionFen crossBandFacts = 300000 := by
    rw [deduction_doubles, oldDed] <;> decide
  have oldBase : oldBaseFen crossBandFacts = 3650000 := by
    change (9800000 - 0 - 6000000 : Int) - oldDeductionFen crossBandFacts = 3650000
    rw [oldDed] <;> decide
  have newBase : newBaseFen crossBandFacts = 3500000 := by
    rw [newBaseFen_eq_sub, oldBase, oldDed] <;> decide
  exact ⟨valid, months, oldDed, newDed, oldBase, newBase⟩

theorem crossBandFacts_result :
    evalTree oldTree crossBandFacts = .value 11300000 ∧
    evalTree newTree crossBandFacts = .value 10500000 ∧
    outcomeDelta (evalTree oldTree crossBandFacts) (evalTree newTree crossBandFacts) = some (-800000) ∧
    ReportHolds mainReport crossBandFacts ∧
    ReportContent mainReport crossBandFacts (.value 11300000) (.value 10500000) (some (-800000)) := by
  obtain ⟨valid, _, oldDed, _, oldBase, newBase⟩ := crossBandFacts_inputs
  have oldTax : oldExact crossBandFacts = 11300000 := by
    rw [oldExact, oldBase] <;> decide
  have newTax : newExact crossBandFacts = 10500000 := by
    rw [newExact, newBase] <;> decide
  have oldEval := (oldTree_eval crossBandFacts valid).trans (congrArg Outcome.value oldTax)
  have newEval := (newTree_eval crossBandFacts valid).trans (congrArg Outcome.value newTax)
  have hit : ReportHolds mainReport crossBandFacts :=
    (mainReport_impact_iff crossBandFacts valid).mpr
      ⟨by rw [oldDed] <;> decide, by rw [oldBase] <;> decide⟩
  refine ⟨oldEval, newEval, ?_, hit, ?_⟩
  · rw [oldEval, newEval] <;> decide
  · obtain ⟨q, member, active⟩ := hit
    refine ⟨q, member, active, ?_⟩
    simpa only [oldTax, newTax] using mainReport_entry_correct q crossBandFacts valid member active

#print axioms oldDeductionFen_nonneg
#print axioms newBaseFen_eq_sub
#print axioms annualTax_of_nonpos
#print axioms annualTax_pos
#print axioms annualTax_strict_of_pos
#print axioms annualTax_mono
#print axioms newExact_le_oldExact
#print axioms mainReport_impact_iff
#print axioms crossBandFacts_inputs
#print axioms crossBandFacts_result

end LawDiff.Cases.ChinaDeduction2023Audit
