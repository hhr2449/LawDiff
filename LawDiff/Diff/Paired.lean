import LawDiff.Diff.Raw
import LawDiff.Diff.Simplify

namespace LawDiff.Diff

open LawDiff.Core

variable {n : Nat}

/-- Events in one traversal, before report simplification. A pruned pair is visited
    once. A synchronized split counts once for both trees. -/
structure PairStats where
  visitedPairs : Nat
  equalSubtrees : Nat
  sharedGuards : Nat
  emittedEntries : Nat
  deriving Repr

structure PairedResult (n : Nat) where
  report : Report n
  stats : PairStats

private def pruned : PairedResult n :=
  { report := [], stats := ⟨1, 1, 0, 0⟩ }

private def emit (path : Guard n) (a b : SymbolicOutcome n) : PairedResult n :=
  { report := [⟨.and path (leafDifferent a b), a, b, leafDelta a b⟩]
    stats := ⟨1, 0, 0, 1⟩ }

private def branch (shared : Bool) (yes no : PairedResult n) : PairedResult n where
  report := yes.report ++ no.report
  stats := {
    visitedPairs := 1 + yes.stats.visitedPairs + no.stats.visitedPairs
    equalSubtrees := yes.stats.equalSubtrees + no.stats.equalSubtrees
    sharedGuards := (if shared then 1 else 0) + yes.stats.sharedGuards + no.stats.sharedGuards
    emittedEntries := yes.stats.emittedEntries + no.stats.emittedEntries }

private def nodes : DecisionTree n → Nat
  | .ret _ => 1
  | .ite _ yes no => nodes yes + nodes no + 1

/-- Descend on both sides for a shared guard, otherwise on the old side first.
    A branch/branch pair is identical exactly when its guard and both children agree. -/
private def visit (path : Guard n) : DecisionTree n → DecisionTree n → PairedResult n
  | .ret a, .ret b => if a = b then pruned else emit path a b
  | .ret a, .ite k yes no =>
      branch false (visit (.and path k) (.ret a) yes)
        (visit (.and path (.not k)) (.ret a) no)
  | .ite g yes no, .ret b =>
      branch false (visit (.and path g) yes (.ret b))
        (visit (.and path (.not g)) no (.ret b))
  | .ite g a b, .ite k c d =>
      if g = k then
        if a = c ∧ b = d then pruned
        else branch true (visit (.and path g) a c) (visit (.and path (.not g)) b d)
      else branch false (visit (.and path g) a (.ite k c d))
        (visit (.and path (.not g)) b (.ite k c d))
termination_by old new => nodes old + nodes new
decreasing_by all_goals simp_wf <;> simp [nodes] <;> omega

/-- Return the report and the counters produced by the same recursive calls. -/
def pairedDiffWithStats (old new : DecisionTree n) : PairedResult n := visit .top old new

def pairedDiff (old new : DecisionTree n) : Report n := (pairedDiffWithStats old new).report

private theorem branch_content (shared : Bool) (yes no : PairedResult n) (h : Env n)
    (o v : Outcome) (d : Option Int) :
    ReportContent (branch shared yes no).report h o v d ↔
      ReportContent yes.report h o v d ∨ ReportContent no.report h o v d := by
  change ReportContent (yes.report ++ no.report) h o v d ↔ _
  constructor
  · rintro ⟨q, hm, hc⟩
    rcases List.mem_append.mp hm with hy | hn
    · exact Or.inl ⟨q, hy, hc⟩
    · exact Or.inr ⟨q, hn, hc⟩
  · rintro (⟨q, hy, hc⟩ | ⟨q, hn, hc⟩)
    · exact ⟨q, List.mem_append_left _ hy, hc⟩
    · exact ⟨q, List.mem_append_right _ hn, hc⟩

private def Change (a b o v : Outcome) (d : Option Int) : Prop :=
  a ≠ b ∧ a = o ∧ b = v ∧ outcomeDelta a b = d

/-- Invariant for an arbitrary accumulated path. At a split only the child
    selected by the current input can contribute a content witness. -/
private theorem visit_content (old new : DecisionTree n) (path : Guard n) (h : Env n)
    (o v : Outcome) (delta : Option Int) :
    ReportContent (visit path old new).report h o v delta ↔
      evalGuard path h = true ∧ Change (evalTree old h) (evalTree new h) o v delta := by
  induction old generalizing new path with
  | ret a =>
      induction new generalizing path with
      | ret b =>
          by_cases same : a = b
          · subst b
            simp [visit, pruned, ReportContent, Change]
          · simp [visit, same, emit, ReportContent, EntryContent, Change, evalTree, evalGuard,
              leafDifferent_correct, leafDelta_correct, and_assoc]
      | ite k c d hc hd =>
          rw [visit, branch_content]
          cases hit : evalGuard k h <;> simp [hc, hd, evalGuard, evalTree, hit]
  | ite g a b ha hb =>
      cases new with
      | ret c =>
          rw [visit, branch_content]
          cases hit : evalGuard g h <;> simp [ha, hb, evalGuard, evalTree, hit]
      | ite k c d =>
          rw [visit]
          by_cases guards : g = k
          · subst k
            by_cases children : a = c ∧ b = d
            · obtain ⟨rfl, rfl⟩ := children
              simp [pruned, ReportContent, Change]
            · cases hit : evalGuard g h <;>
                simp [children, branch_content, ha, hb, evalGuard, evalTree, hit]
          · rw [if_neg guards, branch_content]
            cases hit : evalGuard g h <;> simp [ha, hb, evalGuard, evalTree, hit]

/-- B0 already proves both the existence of an active entry and its full payload. -/
private theorem raw_content (old new : DecisionTree n) (h : Env n) (o v : Outcome)
    (d : Option Int) : ReportContent (rawDiff old new) h o v d ↔
      Change (evalTree old h) (evalTree new h) o v d := by
  constructor
  · rintro ⟨q, hm, hc, ho, hv, hd⟩
    obtain ⟨qo, qv, qd⟩ := rawDiff_entry_correct old new q h hm hc
    exact ⟨(rawDiff_exact old new h).mp ⟨q, hm, hc⟩,
      qo.symm.trans ho, qv.symm.trans hv, qd.symm.trans hd⟩
  · rintro ⟨hne, ho, hv, hd⟩
    obtain ⟨q, hm, hc⟩ := (rawDiff_exact old new h).mpr hne
    obtain ⟨qo, qv, qd⟩ := rawDiff_entry_correct old new q h hm hc
    exact ⟨q, hm, hc, qo.trans ho, qv.trans hv, qd.trans hd⟩

/-- Public form of the raw report contract for callers comparing different compiled trees. -/
theorem rawDiff_content_iff (old new : DecisionTree n) (h : Env n) (o v : Outcome)
    (d : Option Int) : ReportContent (rawDiff old new) h o v d ↔
      evalTree old h ≠ evalTree new h ∧ evalTree old h = o ∧ evalTree new h = v ∧
      outcomeDelta (evalTree old h) (evalTree new h) = d :=
  raw_content old new h o v d

theorem pairedDiff_content (old new : DecisionTree n) (h : Env n) (o v : Outcome)
    (d : Option Int) : ReportContent (pairedDiff old new) h o v d ↔
      ReportContent (rawDiff old new) h o v d := by
  refine Iff.trans ?_ (raw_content old new h o v d).symm
  simpa [pairedDiff, pairedDiffWithStats, evalGuard] using visit_content old new .top h o v d

theorem pairedDiff_holds_iff_raw (old new : DecisionTree n) (h : Env n) :
    ReportHolds (pairedDiff old new) h ↔ ReportHolds (rawDiff old new) h := by
  simp only [holds_iff_content, pairedDiff_content]

theorem pairedDiff_exact (old new : DecisionTree n) (h : Env n) :
    ReportHolds (pairedDiff old new) h ↔ evalTree old h ≠ evalTree new h :=
  (pairedDiff_holds_iff_raw old new h).trans (rawDiff_exact old new h)

theorem pairedDiff_entry_correct (old new : DecisionTree n) (q : ReportEntry n) (h : Env n)
    (hm : q ∈ pairedDiff old new) (hc : evalGuard q.condition h = true) :
    evalLeaf q.oldOutcome h = evalTree old h ∧ evalLeaf q.newOutcome h = evalTree new h ∧
      q.delta.map (fun e => evalExpr e h) = outcomeDelta (evalTree old h) (evalTree new h) := by
  obtain ⟨p, hp, active, ho, hv, hd⟩ :=
    (pairedDiff_content old new h _ _ _).mp ⟨q, hm, hc, rfl, rfl, rfl⟩
  obtain ⟨po, pv, pd⟩ := rawDiff_entry_correct old new p h hp active
  exact ⟨ho.symm.trans po, hv.symm.trans pv, hd.symm.trans pd⟩

theorem pairedDiff_simplified_content (old new : DecisionTree n) (h : Env n) (o v : Outcome)
    (d : Option Int) : ReportContent (simplifyReport (pairedDiff old new)) h o v d ↔
      ReportContent (simplifyReport (rawDiff old new)) h o v d :=
  (simplifyReport_content _ h o v d).trans ((pairedDiff_content old new h o v d).trans
    (simplifyReport_content (rawDiff old new) h o v d).symm)

#print axioms pairedDiff_content
#print axioms pairedDiff_holds_iff_raw
#print axioms pairedDiff_exact
#print axioms pairedDiff_entry_correct
#print axioms pairedDiff_simplified_content

end LawDiff.Diff
