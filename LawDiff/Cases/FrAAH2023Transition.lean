import LawDiff.Diff.Paired

namespace LawDiff.Cases.FrAAH2023Transition

open LawDiff.Core LawDiff.Diff

/-- October 2023, one recipient in a childless couple. S, F, E are flags.
    Rc and Ri are signed monthly resource amounts from a common household.
    One unit is 1/(10000*k) euros at any chosen positive scale k. -/
def Valid (h : Env 5) : Prop :=
  (h 0 = 0 ∨ h 0 = 1) ∧ (h 1 = 0 ∨ h 1 = 1) ∧ (h 2 = 0 ∨ h 2 = 1)

def maximum (k : Nat) : Int := 9713700 * (k : Int)
def coupleCeiling (k : Nat) : Int := 17581797 * (k : Int)

/-- Monthly base award after eligibility, the zero floor and the benefit cap.
    Non-cumulative benefits are zero in this subdomain. -/
def award (k : Nat) (eligible ceiling resources : Int) : Int :=
  if eligible = 0 then 0 else min (maximum k) (max 0 (ceiling - resources))

def couple (k : Nat) (h : Env 5) := award k (h 2) (coupleCeiling k) (h 3)
def individual (k : Nat) (h : Env 5) := award k (h 2) (maximum k) (h 4)

/-- V0 reads October's individual base and the still-conjugal resource ceiling. -/
def v0 (k : Nat) (h : Env 5) := award k (h 2) (coupleCeiling k) (h 4)

/-- V1 reads the individual/month flag (default false) at its final selection. -/
def v1 (k : Nat) (h : Env 5) :=
  if h 1 = 1 then max (couple k h) (individual k h) else individual k h

/-- Article 2 of decree 2022-1694, using September rights at the transition. -/
def lawExpectation (k : Nat) (h : Env 5) :=
  if h 0 = 1 then max (couple k h) (individual k h) else individual k h

private def margin (ceiling : Int) (resource : Fin 5) : Expr 5 :=
  Expr.sub (.lit ceiling) (.var resource)

private def awardTree (k : Nat) (ceiling : Int) (resource : Fin 5) : DecisionTree 5 :=
  let gap := margin ceiling resource
  let zero := DecisionTree.ret (.value (.lit 0))
  .ite (.eq (.var 2) (.lit 0)) zero <|
  .ite (.le gap (.lit 0)) zero <|
  .ite (.le gap (.lit (maximum k))) (.ret (.value gap)) (.ret (.value (.lit (maximum k))))

private theorem margin_eval (ceiling : Int) (resource : Fin 5) (h : Env 5) :
    evalExpr (margin ceiling resource) h = ceiling - h resource := rfl

private theorem awardTree_eval (k : Nat) (ceiling : Int) (resource : Fin 5) (h : Env 5) :
    evalTree (awardTree k ceiling resource) h = .value (award k (h 2) ceiling (h resource)) := by
  have cap : 0 ≤ maximum k := by unfold maximum; omega
  simp only [awardTree, evalTree, evalLeaf, evalGuard, margin_eval, evalExpr, decide_eq_true_eq, award]
  (repeat' split) <;> simp_all <;> omega

def coupleTree (k : Nat) := awardTree k (coupleCeiling k) 3
def individualTree (k : Nat) := awardTree k (maximum k) 4
def v0Tree (k : Nat) := awardTree k (coupleCeiling k) 4

/-- Both awards clip the margin with the same eligibility, zero and cap.
    Thus the larger margin selects a largest award, also on either plateau. -/
def v1Tree (k : Nat) : DecisionTree 5 :=
  .ite (.eq (.var 1) (.lit 1))
    (.ite (.le (margin (coupleCeiling k) 3) (margin (maximum k) 4))
      (individualTree k) (coupleTree k))
    (individualTree k)

theorem coupleTree_eval (k : Nat) (h : Env 5) :
    evalTree (coupleTree k) h = .value (couple k h) := awardTree_eval _ _ _ _

theorem individualTree_eval (k : Nat) (h : Env 5) :
    evalTree (individualTree k) h = .value (individual k h) := awardTree_eval _ _ _ _

theorem v0Tree_eval (k : Nat) (h : Env 5) :
    evalTree (v0Tree k) h = .value (v0 k h) := awardTree_eval _ _ _ _

private theorem award_mono_margin (k : Nat) (e p r q s : Int) (le : p-r ≤ q-s) :
    award k e p r ≤ award k e q s := by
  unfold award
  split <;> omega

theorem v1Tree_eval (k : Nat) (h : Env 5) :
    evalTree (v1Tree k) h = .value (v1 k h) := by
  simp only [v1Tree, evalTree, evalGuard, evalExpr, margin_eval, decide_eq_true_eq,
    individualTree_eval, coupleTree_eval, v1]
  by_cases flag : h 1 = 1
  · simp only [flag, if_true]
    split
    · rename_i le
      have order : couple k h ≤ individual k h := award_mono_margin _ _ _ _ _ _ le
      rw [Int.max_eq_right order]
    · rename_i gt
      have order : individual k h ≤ couple k h := award_mono_margin _ _ _ _ _ _ (by omega)
      rw [Int.max_eq_left order]
  · simp [flag]

def versionB0 (k : Nat) := rawDiff (v0Tree k) (v1Tree k)
def versionB1 (k : Nat) := pairedDiff (v0Tree k) (v1Tree k)
def simplifiedVersionB0 (k : Nat) := simplifyReport (versionB0 k)
def versionReport (k : Nat) := simplifyReport (versionB1 k)
def floorReport (k : Nat) := simplifyReport (pairedDiff (coupleTree k) (v1Tree k))

theorem version_content (k : Nat) (h : Env 5) (o v : Outcome) (d : Option Int) :
    ReportContent (versionB1 k) h o v d ↔ ReportContent (versionB0 k) h o v d :=
  pairedDiff_content _ _ _ _ _ _

theorem simplified_version_content (k : Nat) (h : Env 5) (o v : Outcome) (d : Option Int) :
    ReportContent (versionReport k) h o v d ↔ ReportContent (simplifiedVersionB0 k) h o v d :=
  pairedDiff_simplified_content _ _ _ _ _ _

theorem versionReport_exact (k : Nat) (h : Env 5) :
    ReportHolds (versionReport k) h ↔ v0 k h ≠ v1 k h := by
  rw [versionReport, simplifyReport_holds, versionB1, pairedDiff_exact, v0Tree_eval, v1Tree_eval]
  simp

theorem floorReport_exact (k : Nat) (h : Env 5) :
    ReportHolds (floorReport k) h ↔ couple k h ≠ v1 k h := by
  rw [floorReport, simplifyReport_holds, pairedDiff_exact, coupleTree_eval, v1Tree_eval]
  simp

private theorem active_amounts (old new : DecisionTree 5) (h : Env 5) (u v : Int)
    (oldEval : evalTree old h = .value u) (newEval : evalTree new h = .value v)
    (q : ReportEntry 5) (hm : q ∈ simplifyReport (pairedDiff old new))
    (hc : evalGuard q.condition h = true) :
    evalLeaf q.oldOutcome h = .value u ∧ evalLeaf q.newOutcome h = .value v ∧
    q.delta.map (fun e => evalExpr e h) = some (v-u) := by
  refine simplifyReport_entry_correct (pairedDiff old new) h _ _ _ ?_ q hm hc
  intro p hp hit
  simpa only [oldEval, newEval, outcomeDelta] using pairedDiff_entry_correct old new p h hp hit

theorem versionReport_entry_correct (k : Nat) (h : Env 5) (q : ReportEntry 5)
    (hm : q ∈ versionReport k) (hc : evalGuard q.condition h = true) :
    evalLeaf q.oldOutcome h = .value (v0 k h) ∧ evalLeaf q.newOutcome h = .value (v1 k h) ∧
    q.delta.map (fun e => evalExpr e h) = some (v1 k h - v0 k h) :=
  active_amounts _ _ h _ _ (v0Tree_eval k h) (v1Tree_eval k h) q hm hc

theorem floorReport_entry_correct (k : Nat) (h : Env 5) (q : ReportEntry 5)
    (hm : q ∈ floorReport k) (hc : evalGuard q.condition h = true) :
    evalLeaf q.oldOutcome h = .value (couple k h) ∧ evalLeaf q.newOutcome h = .value (v1 k h) ∧
    q.delta.map (fun e => evalExpr e h) = some (v1 k h - couple k h) :=
  active_amounts _ _ h _ _ (coupleTree_eval k h) (v1Tree_eval k h) q hm hc

def LossHolds (k : Nat) (h : Env 5) : Prop :=
  h 0 = 1 ∧ ∃ q ∈ floorReport k, evalGuard q.condition h = true ∧
    ∃ d : Int, q.delta.map (fun e => evalExpr e h) = some d ∧ d < 0

theorem loss_iff_below_floor (k : Nat) (h : Env 5) :
    LossHolds k h ↔ h 0 = 1 ∧ v1 k h < couple k h := by
  constructor
  · rintro ⟨rights, q, hm, hc, d, hd, neg⟩
    have delta := (floorReport_entry_correct k h q hm hc).2.2
    rw [hd] at delta
    have eq := Option.some.inj delta
    exact ⟨rights, by omega⟩
  · rintro ⟨rights, below⟩
    obtain ⟨q, hm, hc⟩ := (floorReport_exact k h).mpr (Int.ne_of_gt below)
    exact ⟨rights, q, hm, hc, _, (floorReport_entry_correct k h q hm hc).2.2, by omega⟩

theorem loss_iff_flags (k : Nat) (h : Env 5) (hv : Valid h) :
    LossHolds k h ↔ h 0 = 1 ∧ h 1 = 0 ∧ individual k h < couple k h := by
  rw [loss_iff_below_floor]
  rcases hv.2.1 with flag | flag <;> simp [v1, flag] <;> omega

theorem flag_matches_law (k : Nat) (h : Env 5) (eq : h 1 = h 0) :
    v1 k h = lawExpectation k h := by simp only [v1, lawExpectation, eq]

theorem protected_floor (k : Nat) (h : Env 5) (eq : h 1 = h 0) (rights : h 0 = 1) :
    couple k h ≤ v1 k h := by
  rw [flag_matches_law k h eq]
  simp only [lawExpectation, rights, if_true]
  omega

theorem flag_impact_iff (k : Nat) (h : Env 5) (hv : Valid h) :
    v1 k h ≠ lawExpectation k h ↔ h 1 ≠ h 0 ∧ individual k h < couple k h := by
  rcases hv.1 with rights | rights <;> rcases hv.2.1 with flag | flag <;>
    simp [v1, lawExpectation, flag, rights] <;> omega

/-- Valid interface tuple; joint realizability from an income history is external. -/
def interfaceFacts : Env 5 := fun i =>
  match i.val with
  | 0 | 2 => 1
  | 4 => 17581797
  | _ => 0

theorem interface_amounts :
    Valid interfaceFacts ∧ couple 1 interfaceFacts = 9713700 ∧ individual 1 interfaceFacts = 0 ∧
    v0 1 interfaceFacts = 0 ∧ v1 1 interfaceFacts = 0 ∧ lawExpectation 1 interfaceFacts = 9713700 :=
  by unfold Valid; decide

theorem interface_reports :
    evalTree (v0Tree 1) interfaceFacts = .value 0 ∧
    evalTree (v1Tree 1) interfaceFacts = .value 0 ∧
    ¬ ReportHolds (versionReport 1) interfaceFacts ∧
    evalTree (coupleTree 1) interfaceFacts = .value 9713700 ∧
    ReportHolds (floorReport 1) interfaceFacts ∧ LossHolds 1 interfaceFacts ∧
    ReportContent (floorReport 1) interfaceFacts (.value 9713700) (.value 0) (some (-9713700)) := by
  obtain ⟨_, c, _, old, revised, _⟩ := interface_amounts
  have diff : v1 1 interfaceFacts < couple 1 interfaceFacts := by rw [revised, c]; decide
  have hit := (floorReport_exact 1 interfaceFacts).mpr (Int.ne_of_gt diff)
  refine ⟨by rw [v0Tree_eval, old], by rw [v1Tree_eval, revised],
    by simp [versionReport_exact, old, revised], by rw [coupleTree_eval, c], hit,
    (loss_iff_below_floor 1 interfaceFacts).mpr ⟨rfl, diff⟩, ?_⟩
  obtain ⟨q, hm, hc⟩ := hit
  exact ⟨q, hm, hc, by simpa only [c, revised] using floorReport_entry_correct 1 interfaceFacts q hm hc⟩

#print axioms coupleTree_eval
#print axioms individualTree_eval
#print axioms v0Tree_eval
#print axioms v1Tree_eval
#print axioms version_content
#print axioms simplified_version_content
#print axioms versionReport_exact
#print axioms versionReport_entry_correct
#print axioms floorReport_exact
#print axioms floorReport_entry_correct
#print axioms loss_iff_below_floor
#print axioms loss_iff_flags
#print axioms flag_matches_law
#print axioms protected_floor
#print axioms flag_impact_iff
#print axioms interface_amounts
#print axioms interface_reports

end LawDiff.Cases.FrAAH2023Transition
