import LawDiff.Law.MaskedDiff

namespace LawDiff.Law

open LawDiff.Core LawDiff.Diff

variable {n : Nat}

/-- Compile once and expose the single-version decision to the evaluation recorder. -/
def compilePriorityHeadWithFlag : List (Rule n) → DecisionTree n × Bool
  | [] => (compileRules [], false)
  | a :: rs =>
      if rs.all (fun r => decide (r.priority < a.priority)) then
        (.ite a.condition (.ret a.outcome) (compileRules rs), true)
      else
        (compileRules (a :: rs), false)

/-- Compile at most one strictly highest-priority head in this version. -/
def compilePriorityHead (rules : List (Rule n)) : DecisionTree n :=
  (compilePriorityHeadWithFlag rules).1

theorem compilePriorityHead_of_strict (a : Rule n) (rs : List (Rule n))
    (below : ∀ r ∈ rs, r.priority < a.priority) :
    compilePriorityHead (a :: rs) = .ite a.condition (.ret a.outcome) (compileRules rs) := by
  have pass : rs.all (fun r => decide (r.priority < a.priority)) = true := by
    simpa only [List.all_eq_true, decide_eq_true_eq] using below
  simp [compilePriorityHead, compilePriorityHeadWithFlag, pass]

theorem compilePriorityHead_correct (rules : List (Rule n)) (h : Env n) :
    evalTree (compilePriorityHead rules) h = evalRules rules h := by
  cases rules with
  | nil => exact compileRules_correct [] h
  | cons a rs =>
      by_cases below : ∀ r ∈ rs, r.priority < a.priority
      · rw [compilePriorityHead_of_strict a rs below]
        cases hit : evalGuard a.condition h with
        | false => simp [evalTree, hit, compileRules_correct, evalRules_head_inactive a rs h hit]
        | true => simp [evalTree, hit, evalRules_head_strict a rs h hit below]
      · simp [compilePriorityHead, compilePriorityHeadWithFlag, List.all_eq_true, below, compileRules_correct]

/-- A successful joint mask exposes the same root guard and true leaf in both
    independently compiled trees. The false subtrees compile the respective tails. -/
theorem compilePriorityHead_of_canMaskHead (a b : Rule n) (rs ss : List (Rule n))
    (pass : canMaskHead (a :: rs) (b :: ss) = true) :
    compilePriorityHead (a :: rs) = .ite a.condition (.ret a.outcome) (compileRules rs) ∧
    compilePriorityHead (b :: ss) = .ite a.condition (.ret a.outcome) (compileRules ss) := by
  obtain ⟨guards, leaves, oldBelow, newBelow⟩ := (canMaskHead_iff a b rs ss).mp pass
  refine ⟨compilePriorityHead_of_strict a rs oldBelow, ?_⟩
  rw [compilePriorityHead_of_strict b ss newBelow, guards, leaves]

/-- Node-pair visits only. Tree equality is the traversal's syntactic equality. -/
theorem priorityHead_visits_of_canMaskHead (a b : Rule n) (rs ss : List (Rule n))
    (pass : canMaskHead (a :: rs) (b :: ss) = true) :
    (pairedDiffWithStats (compilePriorityHead (a :: rs))
      (compilePriorityHead (b :: ss))).stats.visitedPairs =
      (maskedRulesDiffWithStats (a :: rs) (b :: ss)).pairStats.visitedPairs +
        (if compileRules rs = compileRules ss then 0 else 2) := by
  obtain ⟨oldHead, newHead⟩ := compilePriorityHead_of_canMaskHead a b rs ss pass
  rw [oldHead, newHead, maskedRulesDiff_eliminated_stats a b rs ss pass]
  exact pairedDiff_common_head_visits _ _ _ _

#print axioms priorityHead_visits_of_canMaskHead

/-- Bp uses the existing B1 traversal after independently compiling each rule list. -/
def priorityHeadRulesDiff (old new : List (Rule n)) : Report n :=
  pairedDiff (compilePriorityHead old) (compilePriorityHead new)

theorem priorityHeadRulesDiff_content (old new : List (Rule n)) (h : Env n)
    (o v : Outcome) (d : Option Int) :
    ReportContent (priorityHeadRulesDiff old new) h o v d ↔
      ReportContent (rulesDiff old new) h o v d := by
  simp only [priorityHeadRulesDiff, rulesDiff, pairedDiff_content, rawDiff_content_iff,
    compilePriorityHead_correct, compileRules_correct]

theorem priorityHeadRulesDiff_exact (old new : List (Rule n)) (h : Env n) :
    ReportHolds (priorityHeadRulesDiff old new) h ↔ evalRules old h ≠ evalRules new h := by
  simp only [priorityHeadRulesDiff, pairedDiff_exact, compilePriorityHead_correct]

theorem priorityHeadRulesDiff_entry_correct (old new : List (Rule n)) (q : ReportEntry n)
    (h : Env n) (hm : q ∈ priorityHeadRulesDiff old new) (hc : evalGuard q.condition h = true) :
    evalLeaf q.oldOutcome h = evalRules old h ∧
    evalLeaf q.newOutcome h = evalRules new h ∧
    q.delta.map (fun e => evalExpr e h) = outcomeDelta (evalRules old h) (evalRules new h) := by
  simpa only [compilePriorityHead_correct] using
    pairedDiff_entry_correct (compilePriorityHead old) (compilePriorityHead new) q h hm hc

theorem priorityHeadRulesDiff_masked_content (old new : List (Rule n)) (h : Env n)
    (o v : Outcome) (d : Option Int) :
    ReportContent (priorityHeadRulesDiff old new) h o v d ↔
      ReportContent (maskedRulesDiff old new) h o v d :=
  (priorityHeadRulesDiff_content old new h o v d).trans (maskedRulesDiff_content old new h o v d).symm

theorem priorityHeadRulesDiff_simplified_masked_content (old new : List (Rule n)) (h : Env n)
    (o v : Outcome) (d : Option Int) :
    ReportContent (simplifyReport (priorityHeadRulesDiff old new)) h o v d ↔
      ReportContent (simplifyReport (maskedRulesDiff old new)) h o v d := by
  simpa only [simplifyReport_content] using priorityHeadRulesDiff_masked_content old new h o v d

#print axioms compilePriorityHead_of_strict
#print axioms compilePriorityHead_correct
#print axioms compilePriorityHead_of_canMaskHead
#print axioms priorityHeadRulesDiff_content
#print axioms priorityHeadRulesDiff_exact
#print axioms priorityHeadRulesDiff_entry_correct
#print axioms priorityHeadRulesDiff_masked_content
#print axioms priorityHeadRulesDiff_simplified_masked_content

end LawDiff.Law
