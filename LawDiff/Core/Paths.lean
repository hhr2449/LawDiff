import LawDiff.Core.Eval

namespace LawDiff.Core

variable {n : Nat}

structure Path (n : Nat) where
  condition : Guard n
  outcome : SymbolicOutcome n

/-- Add the guard for one branch to the front of a path condition. -/
def Path.prepend (g : Guard n) (p : Path n) : Path n :=
  { p with condition := .and g p.condition }

def paths : DecisionTree n → List (Path n)
  | .ret leaf => [⟨.top, leaf⟩]
  | .ite g onTrue onFalse =>
      (paths onTrue).map (Path.prepend g) ++
      (paths onFalse).map (Path.prepend (.not g))

theorem paths_sound (t : DecisionTree n) (p : Path n) (h : Env n)
    (hmem : p ∈ paths t) (hcond : evalGuard p.condition h = true) :
    evalTree t h = evalLeaf p.outcome h := by
  induction t generalizing p with
  | ret leaf =>
      simp only [paths, List.mem_singleton] at hmem
      subst p
      rfl
  | ite g onTrue onFalse ihTrue ihFalse =>
      simp only [paths, List.mem_append, List.mem_map] at hmem
      rcases hmem with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
      · have parts : evalGuard g h = true ∧ evalGuard q.condition h = true := by
          simpa [Path.prepend, evalGuard] using hcond
        simpa [evalTree, parts.1, Path.prepend] using ihTrue q hq parts.2
      · have parts : evalGuard g h = false ∧ evalGuard q.condition h = true := by
          simpa [Path.prepend, evalGuard] using hcond
        simpa [evalTree, parts.1, Path.prepend] using ihFalse q hq parts.2

theorem paths_complete (t : DecisionTree n) (h : Env n) :
    ∃ p ∈ paths t, evalGuard p.condition h = true := by
  induction t with
  | ret leaf =>
      exact ⟨⟨.top, leaf⟩, List.mem_singleton_self _, rfl⟩
  | ite g onTrue onFalse ihTrue ihFalse =>
      cases hg : evalGuard g h with
      | true =>
          obtain ⟨q, hq, hc⟩ := ihTrue
          refine ⟨Path.prepend g q, List.mem_append_left _ (List.mem_map_of_mem hq), ?_⟩
          simp [Path.prepend, evalGuard, hg, hc]
      | false =>
          obtain ⟨q, hq, hc⟩ := ihFalse
          refine ⟨Path.prepend (.not g) q, List.mem_append_right _ (List.mem_map_of_mem hq), ?_⟩
          simp [Path.prepend, evalGuard, hg, hc]

end LawDiff.Core

#print axioms LawDiff.Core.paths_sound
#print axioms LawDiff.Core.paths_complete
