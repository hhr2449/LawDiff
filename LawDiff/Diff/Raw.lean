import LawDiff.Core.Paths
import LawDiff.Diff.Report

namespace LawDiff.Diff

open LawDiff.Core

variable {n : Nat}

def leafDifferent : SymbolicOutcome n → SymbolicOutcome n → Guard n
  | .value oldExpr, .value newExpr => .not (.eq oldExpr newExpr)
  | .noRule, .noRule => .bot
  | .conflict, .conflict => .bot
  | _, _ => .top

theorem leafDifferent_correct (oldLeaf newLeaf : SymbolicOutcome n) (h : Env n) :
    evalGuard (leafDifferent oldLeaf newLeaf) h = true ↔
      evalLeaf oldLeaf h ≠ evalLeaf newLeaf h := by
  cases oldLeaf <;> cases newLeaf <;> simp [leafDifferent, evalGuard, evalLeaf]

private def leafDelta : SymbolicOutcome n → SymbolicOutcome n → Option (Expr n)
  | .value oldExpr, .value newExpr => some (Expr.sub newExpr oldExpr)
  | _, _ => none

private theorem leafDelta_correct (oldLeaf newLeaf : SymbolicOutcome n) (h : Env n) :
    (leafDelta oldLeaf newLeaf).map (fun e => evalExpr e h) =
      outcomeDelta (evalLeaf oldLeaf h) (evalLeaf newLeaf h) := by
  cases oldLeaf <;> cases newLeaf <;> rfl

private def entryFor (oldPath newPath : Path n) : ReportEntry n where
  condition := .and oldPath.condition
    (.and newPath.condition (leafDifferent oldPath.outcome newPath.outcome))
  oldOutcome := oldPath.outcome
  newOutcome := newPath.outcome
  delta := leafDelta oldPath.outcome newPath.outcome

def rawDiff (oldTree newTree : DecisionTree n) : Report n :=
  let newPaths := paths newTree
  (paths oldTree).flatMap fun oldPath => newPaths.map (entryFor oldPath)

private theorem mem_rawDiff {oldTree newTree : DecisionTree n} {q : ReportEntry n} :
    q ∈ rawDiff oldTree newTree ↔
      ∃ op ∈ paths oldTree, ∃ np ∈ paths newTree, entryFor op np = q := by
  simp only [rawDiff, List.mem_flatMap, List.mem_map]

private theorem entryFor_active (op np : Path n) (h : Env n) :
    evalGuard (entryFor op np).condition h = true ↔
      evalGuard op.condition h = true ∧ evalGuard np.condition h = true ∧
        evalLeaf op.outcome h ≠ evalLeaf np.outcome h := by
  simp [entryFor, evalGuard, leafDifferent_correct]

theorem rawDiff_exact (oldTree newTree : DecisionTree n) (h : Env n) :
    ReportHolds (rawDiff oldTree newTree) h ↔ evalTree oldTree h ≠ evalTree newTree h := by
  constructor
  · rintro ⟨q, hmem, hcond⟩
    obtain ⟨op, hop, np, hnp, rfl⟩ := mem_rawDiff.mp hmem
    obtain ⟨ho, hn, hdiff⟩ := (entryFor_active op np h).mp hcond
    rwa [paths_sound oldTree op h hop ho, paths_sound newTree np h hnp hn]
  · intro hdiff
    obtain ⟨op, hop, ho⟩ := paths_complete oldTree h
    obtain ⟨np, hnp, hn⟩ := paths_complete newTree h
    rw [paths_sound oldTree op h hop ho, paths_sound newTree np h hnp hn] at hdiff
    exact ⟨entryFor op np, mem_rawDiff.mpr ⟨op, hop, np, hnp, rfl⟩,
      (entryFor_active op np h).mpr ⟨ho, hn, hdiff⟩⟩

theorem rawDiff_entry_correct (oldTree newTree : DecisionTree n) (q : ReportEntry n)
    (h : Env n) (hmem : q ∈ rawDiff oldTree newTree) (hcond : evalGuard q.condition h = true) :
    evalLeaf q.oldOutcome h = evalTree oldTree h ∧
    evalLeaf q.newOutcome h = evalTree newTree h ∧
    q.delta.map (fun e => evalExpr e h) = outcomeDelta (evalTree oldTree h) (evalTree newTree h) := by
  obtain ⟨op, hop, np, hnp, rfl⟩ := mem_rawDiff.mp hmem
  obtain ⟨ho, hn, _⟩ := (entryFor_active op np h).mp hcond
  rw [paths_sound oldTree op h hop ho, paths_sound newTree np h hnp hn]
  exact ⟨rfl, rfl, leafDelta_correct op.outcome np.outcome h⟩

end LawDiff.Diff

#print axioms LawDiff.Diff.leafDifferent_correct
#print axioms LawDiff.Diff.rawDiff_exact
#print axioms LawDiff.Diff.rawDiff_entry_correct
