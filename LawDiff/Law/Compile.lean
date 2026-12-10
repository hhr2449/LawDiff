import LawDiff.Law.Rules
import LawDiff.Diff.Raw

namespace LawDiff.Law

open LawDiff.Core LawDiff.Diff

variable {n : Nat}

private def checkAgainst (reference : SymbolicOutcome n) : List (SymbolicOutcome n) → DecisionTree n
  | [] => .ret reference
  | o :: rest => .ite (leafDifferent reference o) (.ret .conflict) (checkAgainst reference rest)

def compileConsensus : List (SymbolicOutcome n) → DecisionTree n
  | [] => .ret .noRule
  | first :: rest => checkAgainst first rest

private theorem checkAgainst_correct (reference : SymbolicOutcome n)
    (rest : List (SymbolicOutcome n)) (h : Env n) :
    evalTree (checkAgainst reference rest) h =
      (if rest.all (fun o => decide (evalLeaf reference h = evalLeaf o h))
       then evalLeaf reference h else .conflict) := by
  induction rest with
  | nil => rfl
  | cons o rest ih =>
      by_cases he : evalLeaf reference h = evalLeaf o h <;>
        simp [checkAgainst, evalTree, leafDifferent_correct, he, ih] <;> rfl

theorem compileConsensus_correct (leaves : List (SymbolicOutcome n)) (h : Env n) :
    evalTree (compileConsensus leaves) h = evalConsensus leaves h := by
  cases leaves with
  | nil => rfl
  | cons first rest => exact checkAgainst_correct first rest h

private def compileAux : List (Rule n) → List (Rule n) → DecisionTree n
  | [], selected => compileConsensus ((topRules selected).map Rule.outcome)
  | r :: rest, selected =>
      .ite r.condition (compileAux rest (selected ++ [r])) (compileAux rest selected)

def compileRules (rules : List (Rule n)) : DecisionTree n :=
  compileAux rules []

private theorem compileAux_correct (remaining selected : List (Rule n)) (h : Env n) :
    evalTree (compileAux remaining selected) h =
      evalSelected (selected ++ applicable remaining h) h := by
  induction remaining generalizing selected with
  | nil => simp [compileAux, applicable, evalSelected, compileConsensus_correct]
  | cons r rest ih =>
      cases hg : evalGuard r.condition h <;>
        simp [compileAux, evalTree, applicable, hg, ih, List.append_assoc]

theorem compileRules_correct (rules : List (Rule n)) (h : Env n) :
    evalTree (compileRules rules) h = evalRules rules h := by
  simpa [compileRules, evalRules] using compileAux_correct rules [] h

def rulesDiff (oldRules newRules : List (Rule n)) : Report n :=
  rawDiff (compileRules oldRules) (compileRules newRules)

theorem rulesDiff_exact (oldRules newRules : List (Rule n)) (h : Env n) :
    ReportHolds (rulesDiff oldRules newRules) h ↔ evalRules oldRules h ≠ evalRules newRules h := by
  rw [rulesDiff, rawDiff_exact, compileRules_correct, compileRules_correct]

theorem rulesDiff_entry_correct (oldRules newRules : List (Rule n)) (q : ReportEntry n)
    (h : Env n) (hm : q ∈ rulesDiff oldRules newRules) (hc : evalGuard q.condition h = true) :
    evalLeaf q.oldOutcome h = evalRules oldRules h ∧
    evalLeaf q.newOutcome h = evalRules newRules h ∧
    q.delta.map (fun e => evalExpr e h) = outcomeDelta (evalRules oldRules h) (evalRules newRules h) := by
  simpa only [compileRules_correct] using
    rawDiff_entry_correct (compileRules oldRules) (compileRules newRules) q h hm hc

#print axioms compileRules_correct
#print axioms rulesDiff_exact
#print axioms rulesDiff_entry_correct

end LawDiff.Law
