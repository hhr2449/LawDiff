import LawDiff.Law.Compile
import LawDiff.Diff.Paired

namespace LawDiff.Law

open LawDiff.Core LawDiff.Diff

variable {n : Nat}

/-- Source-level B1. Both input lists go through the same compiler as in rulesDiff. -/
def pairedRulesDiff (old new : List (Rule n)) : Report n :=
  pairedDiff (compileRules old) (compileRules new)

def canMaskHead : List (Rule n) → List (Rule n) → Bool
  | a :: rs, b :: ss =>
      decide (a.condition = b.condition) && decide (a.outcome = b.outcome) &&
      rs.all (fun r => decide (r.priority < a.priority)) &&
      ss.all (fun r => decide (r.priority < b.priority))
  | _, _ => false

theorem canMaskHead_iff (a b : Rule n) (rs ss : List (Rule n)) :
    canMaskHead (a :: rs) (b :: ss) = true ↔
      a.condition = b.condition ∧ a.outcome = b.outcome ∧
      (∀ r ∈ rs, r.priority < a.priority) ∧ (∀ r ∈ ss, r.priority < b.priority) := by
  simp [canMaskHead, Bool.and_eq_true, List.all_eq_true, and_assoc]

theorem evalRules_head_inactive (a : Rule n) (rs : List (Rule n)) (h : Env n)
    (miss : evalGuard a.condition h = false) :
    evalRules (a :: rs) h = evalRules rs h := by
  simp [evalRules, applicable, List.filter_cons, miss]

private theorem foldMax_below (rs : List (Rule n)) (p : Nat)
    (below : ∀ r ∈ rs, r.priority < p) :
    rs.foldl (fun acc r => max acc r.priority) p = p := by
  revert below
  induction rs with
  | nil => intro _; rfl
  | cons r rs ih =>
      intro below
      have hr := below r (by simp)
      rw [List.foldl_cons, Nat.max_eq_left (Nat.le_of_lt hr)]
      exact ih (fun s hs => below s (List.mem_cons_of_mem _ hs))

private theorem topRules_strict_head (a : Rule n) (rs : List (Rule n))
    (below : ∀ r ∈ rs, r.priority < a.priority) :
    topRules (a :: rs) = [a] := by
  have drop : rs.filter (fun r => r.priority == a.priority) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro r hr
    simpa using Nat.ne_of_lt (below r hr)
  simp [topRules, List.foldl_cons, foldMax_below rs a.priority below, List.filter_cons, drop]

/-- A unique highest applicable rule wins even when its leaf evaluates to noRule or conflict. -/
theorem evalRules_head_strict (a : Rule n) (rs : List (Rule n)) (h : Env n)
    (hit : evalGuard a.condition h = true) (below : ∀ r ∈ rs, r.priority < a.priority) :
    evalRules (a :: rs) h = evalLeaf a.outcome h := by
  have selected : applicable (a :: rs) h = a :: applicable rs h := by
    simp [applicable, List.filter_cons, hit]
  have lower : ∀ r ∈ applicable rs h, r.priority < a.priority :=
    fun r hr => below r (List.mem_filter.mp
      (show r ∈ rs.filter (fun s => evalGuard s.condition h) from hr)).1
  rw [evalRules, selected, evalSelected, topRules_strict_head a _ lower] <;> rfl

private def restrictEntry (g : Guard n) (q : ReportEntry n) : ReportEntry n :=
  { q with condition := .and g q.condition }

def restrictReport (g : Guard n) (report : Report n) : Report n :=
  report.map (restrictEntry g)

theorem restrictReport_content (g : Guard n) (report : Report n) (h : Env n)
    (o v : Outcome) (d : Option Int) :
    ReportContent (restrictReport g report) h o v d ↔
      evalGuard g h = true ∧ ReportContent report h o v d := by
  have entry (q : ReportEntry n) :
      EntryContent (restrictEntry g q) h o v d ↔ evalGuard g h = true ∧ EntryContent q h o v d := by
    simp [EntryContent, restrictEntry, evalGuard, and_assoc]
  constructor
  · rintro ⟨p, hp, hc⟩
    change p ∈ report.map (restrictEntry g) at hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    obtain ⟨hg, active⟩ := (entry q).mp hc
    exact ⟨hg, q, hq, active⟩
  · rintro ⟨hg, q, hq, hc⟩
    exact ⟨restrictEntry g q, List.mem_map.mpr ⟨q, hq, rfl⟩, (entry q).mpr ⟨hg, hc⟩⟩

inductive HeadMaskMode where
  | eliminated
  | fallback
  deriving Repr, DecidableEq

structure MaskedResult (n : Nat) where
  report : Report n
  mode : HeadMaskMode
  oldCompiledRules : Nat
  newCompiledRules : Nat
  pairStats : PairStats

/-- The branch records the result of the single head check. -/
def MaskedResult.checkPassed (result : MaskedResult n) : Bool :=
  result.mode == .eliminated

/-- Compile only the lists selected by the caller. The report and counters come from one B1 call. -/
private def runPaired (old new : List (Rule n)) (restriction : Option (Guard n)) : MaskedResult n :=
  let result := pairedDiffWithStats (compileRules old) (compileRules new)
  let (report, mode) := match restriction with
    | some g => (restrictReport g result.report, HeadMaskMode.eliminated)
    | none => (result.report, HeadMaskMode.fallback)
  { report, mode, oldCompiledRules := old.length, newCompiledRules := new.length,
    pairStats := result.stats }

/-- Select the two inputs and optional restriction once, before compilation. -/
def withMaskInputs (run : List (Rule n) → List (Rule n) → Option (Guard n) → α) :
    List (Rule n) → List (Rule n) → α
  | a :: rs, b :: ss =>
      if canMaskHead (a :: rs) (b :: ss) then run rs ss (some (.not a.condition))
      else run (a :: rs) (b :: ss) none
  | [], new => run [] new none
  | old@(_ :: _), [] => run old [] none

def maskedRulesDiffWithStats (old new : List (Rule n)) : MaskedResult n :=
  withMaskInputs runPaired old new

def maskedRulesDiff (old new : List (Rule n)) : Report n :=
  (maskedRulesDiffWithStats old new).report

theorem maskedRulesDiff_fallback (old new : List (Rule n)) (miss : canMaskHead old new = false) :
    maskedRulesDiff old new = pairedRulesDiff old new := by
  cases old <;> cases new <;> simp only [maskedRulesDiff, maskedRulesDiffWithStats, withMaskInputs, miss,
    Bool.false_eq_true, if_false] <;> rfl

theorem maskedRulesDiff_eliminated (a b : Rule n) (rs ss : List (Rule n))
    (pass : canMaskHead (a :: rs) (b :: ss) = true) :
    maskedRulesDiff (a :: rs) (b :: ss) = restrictReport (.not a.condition) (pairedRulesDiff rs ss) := by
  simp only [maskedRulesDiff, maskedRulesDiffWithStats, withMaskInputs, pass, if_true] <;> rfl

theorem maskedRulesDiff_eliminated_stats (a b : Rule n) (rs ss : List (Rule n))
    (pass : canMaskHead (a :: rs) (b :: ss) = true) :
    (maskedRulesDiffWithStats (a :: rs) (b :: ss)).pairStats =
      (pairedDiffWithStats (compileRules rs) (compileRules ss)).stats := by
  simp only [maskedRulesDiffWithStats, withMaskInputs, pass, if_true, runPaired]

#print axioms maskedRulesDiff_eliminated_stats

theorem pairedRulesDiff_content (old new : List (Rule n)) (h : Env n) (o v : Outcome) (d : Option Int) :
    ReportContent (pairedRulesDiff old new) h o v d ↔ ReportContent (rulesDiff old new) h o v d :=
  pairedDiff_content (compileRules old) (compileRules new) h o v d

private theorem rulesDiff_content_iff (old new : List (Rule n)) (h : Env n)
    (o v : Outcome) (d : Option Int) :
    ReportContent (rulesDiff old new) h o v d ↔
      evalRules old h ≠ evalRules new h ∧ evalRules old h = o ∧ evalRules new h = v ∧
      outcomeDelta (evalRules old h) (evalRules new h) = d := by
  simpa only [rulesDiff, compileRules_correct] using
    rawDiff_content_iff (compileRules old) (compileRules new) h o v d

theorem maskedRulesDiff_content (old new : List (Rule n)) (h : Env n) (o v : Outcome) (d : Option Int) :
    ReportContent (maskedRulesDiff old new) h o v d ↔ ReportContent (rulesDiff old new) h o v d := by
  cases pass : canMaskHead old new with
  | false =>
      rw [maskedRulesDiff_fallback old new pass]
      exact pairedRulesDiff_content old new h o v d
  | true =>
      cases old with
      | nil => cases new <;> simp [canMaskHead] at pass
      | cons a rs =>
          cases new with
          | nil => simp [canMaskHead] at pass
          | cons b ss =>
              obtain ⟨guards, leaves, oldLower, newLower⟩ := (canMaskHead_iff a b rs ss).mp pass
              rw [maskedRulesDiff_eliminated a b rs ss pass, restrictReport_content,
                pairedRulesDiff_content]
              simp only [rulesDiff_content_iff]
              cases hit : evalGuard a.condition h with
              | false =>
                  have miss : evalGuard b.condition h = false := guards ▸ hit
                  simp [evalGuard, hit, evalRules_head_inactive a rs h hit,
                    evalRules_head_inactive b ss h miss]
              | true =>
                  have active : evalGuard b.condition h = true := guards ▸ hit
                  simp [evalGuard, hit, evalRules_head_strict a rs h hit oldLower,
                    evalRules_head_strict b ss h active newLower, leaves]

theorem maskedRulesDiff_exact (old new : List (Rule n)) (h : Env n) :
    ReportHolds (maskedRulesDiff old new) h ↔ evalRules old h ≠ evalRules new h := by
  rw [← rulesDiff_exact old new h]
  simp only [holds_iff_content, maskedRulesDiff_content]

theorem maskedRulesDiff_entry_correct (old new : List (Rule n)) (q : ReportEntry n) (h : Env n)
    (hm : q ∈ maskedRulesDiff old new) (hc : evalGuard q.condition h = true) :
    evalLeaf q.oldOutcome h = evalRules old h ∧ evalLeaf q.newOutcome h = evalRules new h ∧
    q.delta.map (fun e => evalExpr e h) = outcomeDelta (evalRules old h) (evalRules new h) := by
  obtain ⟨p, hp, active, ho, hv, hd⟩ :=
    (maskedRulesDiff_content old new h _ _ _).mp ⟨q, hm, hc, rfl, rfl, rfl⟩
  obtain ⟨po, pv, pd⟩ := rulesDiff_entry_correct old new p h hp active
  exact ⟨ho.symm.trans po, hv.symm.trans pv, hd.symm.trans pd⟩

theorem maskedRulesDiff_paired_content (old new : List (Rule n)) (h : Env n)
    (o v : Outcome) (d : Option Int) :
    ReportContent (maskedRulesDiff old new) h o v d ↔ ReportContent (pairedRulesDiff old new) h o v d :=
  (maskedRulesDiff_content old new h o v d).trans (pairedRulesDiff_content old new h o v d).symm

theorem maskedRulesDiff_simplified_content (old new : List (Rule n)) (h : Env n)
    (o v : Outcome) (d : Option Int) :
    (ReportContent (simplifyReport (maskedRulesDiff old new)) h o v d ↔
      ReportContent (simplifyReport (rulesDiff old new)) h o v d) ∧
    (ReportContent (simplifyReport (maskedRulesDiff old new)) h o v d ↔
      ReportContent (simplifyReport (pairedRulesDiff old new)) h o v d) := by
  simp only [simplifyReport_content]
  exact ⟨maskedRulesDiff_content old new h o v d, maskedRulesDiff_paired_content old new h o v d⟩

#print axioms evalRules_head_inactive
#print axioms evalRules_head_strict
#print axioms restrictReport_content
#print axioms maskedRulesDiff_fallback
#print axioms maskedRulesDiff_content
#print axioms maskedRulesDiff_exact
#print axioms maskedRulesDiff_entry_correct
#print axioms maskedRulesDiff_paired_content
#print axioms maskedRulesDiff_simplified_content

end LawDiff.Law
