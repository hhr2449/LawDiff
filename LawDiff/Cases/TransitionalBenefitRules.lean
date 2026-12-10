import LawDiff.Cases.TransitionalBenefit
import LawDiff.Law.Compile

namespace LawDiff.Cases.TransitionalBenefitRules

open LawDiff.Core LawDiff.Diff LawDiff.Law LawDiff.Cases.TransitionalBenefit

private def source (row basis : String) (dates : List (TimeField 4) := []) : RuleSource 4 where
  document := "cases/synthetic/transitional_benefit/spec.md"
  location := "两个制度世界 / " ++ row
  timeFields := dates
  priorityBasis := basis

private def protection : Guard 4 := .eq (.var 1) (.lit 1)
private def atMost (c : Int) : Guard 4 := .le (.var 0) (.lit c)
private def remainder (c : Int) : SymbolicOutcome 4 := .value (Expr.sub (.lit c) (.var 0))
private def zero : SymbolicOutcome 4 := .value (.lit 0)

private def window : Guard 4 :=
  .and (.le (.lit 100) (.var 3))
    (.and (.not (.le (.lit 200) (.var 3))) (.le (.lit 100) (.var 2)))

private def protectedRule : Rule 4 :=
  ⟨"protected", protection, 2, .value (.lit 50000),
    source "两侧的优先例外" "合成制度规定保护金额优先于限时调整和一般公式。"⟩

private def generalSource := source "旧世界的一般规则、新世界的一般规则"
  "一般公式是合成制度的基础待遇，可被保护例外或限时调整覆盖。"

private def adjustmentSource := source "新世界的限时调整"
  "合成制度规定限时调整覆盖一般公式，保护例外仍优先。"
  [⟨3, "观察日，确定是否位于半开调整窗口"⟩, ⟨2, "资格取得日，确定是否保留原待遇"⟩]

private def generalRules : List (Rule 4) :=
  [⟨"general.amount", atMost 100000, 0, remainder 100000, generalSource⟩,
   ⟨"general.zero", .not (atMost 100000), 0, zero, generalSource⟩]

private def adjustmentRules : List (Rule 4) :=
  [⟨"adjustment.amount", .and window (atMost 120000), 1, remainder 120000, adjustmentSource⟩,
   ⟨"adjustment.zero", .and window (.not (atMost 120000)), 1, zero, adjustmentSource⟩]

def oldRules : List (Rule 4) := protectedRule :: generalRules
def newRules : List (Rule 4) := protectedRule :: (adjustmentRules ++ generalRules)

-- Keep the shared guard evaluations symbolic while reducing the concrete rule lists.
private theorem eval_not (g : Guard 4) (h : Env 4) :
    evalGuard (.not g) h = !(evalGuard g h) := rfl

private theorem eval_and (g k : Guard 4) (h : Env 4) :
    evalGuard (.and g k) h = (evalGuard g h && evalGuard k h) := rfl

theorem oldRules_eq_tree (h : Env 4) : evalRules oldRules h = evalTree oldTree h := by
  change evalRules oldRules h =
    (if evalGuard protection h then .value 50000 else
     if evalGuard (atMost 100000) h then evalLeaf (remainder 100000) h else .value 0)
  cases hp : evalGuard protection h <;> cases hb : evalGuard (atMost 100000) h <;>
    simp [evalRules, applicable, oldRules, protectedRule, generalRules, List.filter_cons,
      eval_not, hp, hb] <;> rfl

theorem newRules_eq_tree (h : Env 4) : evalRules newRules h = evalTree newTree h := by
  change evalRules newRules h =
    (if evalGuard protection h then .value 50000 else
     if evalGuard window h then
       (if evalGuard (atMost 120000) h then evalLeaf (remainder 120000) h else .value 0)
     else if evalGuard (atMost 100000) h then evalLeaf (remainder 100000) h else .value 0)
  cases hp : evalGuard protection h <;> cases hw : evalGuard window h <;>
    cases ha : evalGuard (atMost 120000) h <;> cases hb : evalGuard (atMost 100000) h <;>
    simp [evalRules, applicable, newRules, protectedRule, adjustmentRules, generalRules,
      List.filter_cons, eval_and, eval_not, hp, hw, ha, hb] <;> rfl

def ruleCaseReport : Report 4 := rulesDiff oldRules newRules

theorem ruleCaseReport_iff_caseReport (h : Env 4) :
    ReportHolds ruleCaseReport h ↔ ReportHolds caseReport h := by
  rw [ruleCaseReport, rulesDiff_exact, oldRules_eq_tree, newRules_eq_tree, caseReport_exact]

theorem ruleCaseReport_iff_D (h : Env 4) (hv : Valid h) :
    ReportHolds ruleCaseReport h ↔ D h :=
  (ruleCaseReport_iff_caseReport h).trans (report_iff_D h hv)

theorem ruleCaseReport_entry_correct (q : ReportEntry 4) (h : Env 4)
    (hm : q ∈ ruleCaseReport) (hc : evalGuard q.condition h = true) :
    evalLeaf q.oldOutcome h = evalTree oldTree h ∧
    evalLeaf q.newOutcome h = evalTree newTree h ∧
    q.delta.map (fun e => evalExpr e h) = outcomeDelta (evalTree oldTree h) (evalTree newTree h) := by
  simpa only [oldRules_eq_tree, newRules_eq_tree] using rulesDiff_entry_correct oldRules newRules q h hm hc

theorem rules_region1_amounts (h : Env 4) (hv : Valid h) (hr : Region1 h) :
    evalRules oldRules h = .value (100000 - y h) ∧ evalRules newRules h = .value (120000 - y h) ∧
    outcomeDelta (evalRules oldRules h) (evalRules newRules h) = some 20000 := by
  simpa only [oldRules_eq_tree, newRules_eq_tree] using region1_amounts h hv hr

theorem rules_region2_amounts (h : Env 4) (hv : Valid h) (hr : Region2 h) :
    evalRules oldRules h = .value 0 ∧ evalRules newRules h = .value (120000 - y h) ∧
    outcomeDelta (evalRules oldRules h) (evalRules newRules h) = some (120000 - y h) := by
  simpa only [oldRules_eq_tree, newRules_eq_tree] using region2_amounts h hv hr

theorem rules_unchanged_outside (h : Env 4) (hv : Valid h) (hd : ¬ D h) :
    evalRules oldRules h = evalRules newRules h := by
  simpa only [oldRules_eq_tree, newRules_eq_tree] using unchanged_outside h hv hd

#print axioms oldRules_eq_tree
#print axioms newRules_eq_tree
#print axioms ruleCaseReport_iff_caseReport
#print axioms ruleCaseReport_iff_D
#print axioms ruleCaseReport_entry_correct

end LawDiff.Cases.TransitionalBenefitRules
