import LawDiff.Diff.Raw

namespace LawDiff.Cases.TransitionalBenefit

open LawDiff.Core LawDiff.Diff

abbrev y (h : Env 4) := h 0
abbrev p (h : Env 4) := h 1
abbrev a (h : Env 4) := h 2
abbrev t (h : Env 4) := h 3

def Valid (h : Env 4) : Prop :=
  0 ≤ y h ∧ (p h = 0 ∨ p h = 1) ∧ a h ≤ t h

private def protectedGroup : Guard 4 := .eq (.var 1) (.lit 1)

private def adjustmentDates : Guard 4 :=
  .and (.le (.lit 100) (.var 3))
    (.and (.not (.le (.lit 200) (.var 3))) (.le (.lit 100) (.var 2)))

private def benefitAt (c : Int) : DecisionTree 4 :=
  .ite (.le (.var 0) (.lit c))
    (.ret (.value (Expr.sub (.lit c) (.var 0))))
    (.ret (.value (.lit 0)))

def oldTree : DecisionTree 4 :=
  .ite protectedGroup (.ret (.value (.lit 50000))) (benefitAt 100000)

def newTree : DecisionTree 4 :=
  .ite protectedGroup (.ret (.value (.lit 50000)))
    (.ite adjustmentDates (benefitAt 120000) (benefitAt 100000))

abbrev InWindow (h : Env 4) := 100 ≤ t h ∧ t h < 200 ∧ 100 ≤ a h

def oldAmount (h : Env 4) : Int :=
  if p h = 1 then 50000 else max (100000 - y h) 0

def newAmount (h : Env 4) : Int :=
  if p h = 1 then 50000
  else if InWindow h then max (120000 - y h) 0 else max (100000 - y h) 0

private theorem benefitAt_eval (c : Int) (h : Env 4) :
    evalTree (benefitAt c) h = .value (max (c - y h) 0) := by
  change (if decide (y h ≤ c) then Outcome.value (c - y h) else .value 0) = _
  by_cases hy : y h ≤ c
  · simp [hy, Int.max_eq_left (show 0 ≤ c - y h by omega)]
  · simp [hy, Int.max_eq_right (show c - y h ≤ 0 by omega)]

private theorem adjustmentDates_eval (h : Env 4) :
    evalGuard adjustmentDates h = true ↔ InWindow h := by
  simp [adjustmentDates, InWindow, evalGuard, evalExpr, t, a, Int.not_le]

theorem oldTree_eval (h : Env 4) : evalTree oldTree h = .value (oldAmount h) := by
  change (if decide (p h = 1) then Outcome.value 50000 else evalTree (benefitAt 100000) h) = _
  by_cases hp : p h = 1 <;> simp [oldAmount, hp, benefitAt_eval]

theorem newTree_eval (h : Env 4) : evalTree newTree h = .value (newAmount h) := by
  change (if decide (p h = 1) then Outcome.value 50000
    else if evalGuard adjustmentDates h then evalTree (benefitAt 120000) h
    else evalTree (benefitAt 100000) h) = _
  simp only [decide_eq_true_eq, adjustmentDates_eval, benefitAt_eval, newAmount]
  split
  · rfl
  · split <;> rfl

def caseReport : Report 4 := rawDiff oldTree newTree

theorem caseReport_exact (h : Env 4) :
    ReportHolds caseReport h ↔ evalTree oldTree h ≠ evalTree newTree h :=
  rawDiff_exact oldTree newTree h

theorem caseReport_entry_correct (q : ReportEntry 4) (h : Env 4)
    (hm : q ∈ caseReport) (hc : evalGuard q.condition h = true) :
    evalLeaf q.oldOutcome h = evalTree oldTree h ∧
    evalLeaf q.newOutcome h = evalTree newTree h ∧
    q.delta.map (fun e => evalExpr e h) = outcomeDelta (evalTree oldTree h) (evalTree newTree h) :=
  rawDiff_entry_correct oldTree newTree q h hm hc

/-- Independently specified conditions for comparison with the generated report. -/
def W (h : Env 4) := p h = 0 ∧ InWindow h
def D (h : Env 4) := W h ∧ y h < 120000
def Region1 (h : Env 4) := W h ∧ 0 ≤ y h ∧ y h < 100000
def Region2 (h : Env 4) := W h ∧ 100000 ≤ y h ∧ y h < 120000

theorem report_iff_D (h : Env 4) (hv : Valid h) : ReportHolds caseReport h ↔ D h := by
  rw [caseReport_exact, oldTree_eval, newTree_eval]
  rcases hv.2.1 with hp | hp
  · by_cases hw : InWindow h
    · simp [oldAmount, newAmount, D, W, hp, hw]
      omega
    · simp [oldAmount, newAmount, D, W, hp, hw]
  · simp [oldAmount, newAmount, D, W, hp]

private theorem amounts_in_window (h : Env 4) (hw : W h) :
    evalTree oldTree h = .value (max (100000 - y h) 0) ∧
    evalTree newTree h = .value (max (120000 - y h) 0) := by
  obtain ⟨hp, hd⟩ := hw
  simp [oldTree_eval, newTree_eval, oldAmount, newAmount, hp, hd]

theorem region1_amounts (h : Env 4) (_hv : Valid h) (hr : Region1 h) :
    evalTree oldTree h = .value (100000 - y h) ∧
    evalTree newTree h = .value (120000 - y h) ∧
    outcomeDelta (evalTree oldTree h) (evalTree newTree h) = some 20000 := by
  obtain ⟨hw, _, hy⟩ := hr
  obtain ⟨ho, hn⟩ := amounts_in_window h hw
  simp [ho, hn, outcomeDelta, Int.max_eq_left (show 0 ≤ 100000 - y h by omega),
    Int.max_eq_left (show 0 ≤ 120000 - y h by omega)] <;> omega

theorem region2_amounts (h : Env 4) (_hv : Valid h) (hr : Region2 h) :
    evalTree oldTree h = .value 0 ∧
    evalTree newTree h = .value (120000 - y h) ∧
    outcomeDelta (evalTree oldTree h) (evalTree newTree h) = some (120000 - y h) := by
  obtain ⟨hw, hlo, hhi⟩ := hr
  obtain ⟨ho, hn⟩ := amounts_in_window h hw
  simp [ho, hn, outcomeDelta, Int.max_eq_right (show 100000 - y h ≤ 0 by omega),
    Int.max_eq_left (show 0 ≤ 120000 - y h by omega)]

theorem unchanged_outside (h : Env 4) (hv : Valid h) (hd : ¬ D h) :
    evalTree oldTree h = evalTree newTree h := by
  exact Decidable.byContradiction fun hne =>
    hd ((report_iff_D h hv).mp ((caseReport_exact h).mpr hne))

private def facts (income protection acquired observed : Int) : Env 4
  | 0 => income
  | 1 => protection
  | 2 => acquired
  | 3 => observed

theorem region1_witness : Valid (facts 0 0 100 100) ∧ Region1 (facts 0 0 100 100) := by
  unfold Valid Region1 W
  decide

theorem region2_witness :
    Valid (facts 119999 0 100 199) ∧ Region2 (facts 119999 0 100 199) := by
  unfold Valid Region2 W
  decide

#print axioms oldTree_eval
#print axioms newTree_eval
#print axioms caseReport_exact
#print axioms caseReport_entry_correct
#print axioms report_iff_D
#print axioms region1_amounts
#print axioms region2_amounts
#print axioms unchanged_outside
#print axioms region1_witness
#print axioms region2_witness

end LawDiff.Cases.TransitionalBenefit
