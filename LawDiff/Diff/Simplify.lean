import LawDiff.Diff.Report

namespace LawDiff.Diff

open LawDiff.Core

variable {n : Nat}

private def negExpr : Expr n → Expr n
  | .lit c => .lit (-c)
  | .neg x => x
  | x => .neg x

private def addExpr : Expr n → Expr n → Expr n
  | .lit a, .lit b => .lit (a + b)
  | .lit 0, x | x, .lit 0 => x
  | x, y => .add x y

private theorem negExpr_eval (x : Expr n) (h : Env n) :
    evalExpr (negExpr x) h = -evalExpr x h := by
  unfold negExpr
  split <;> simp [evalExpr]

private theorem addExpr_eval (x y : Expr n) (h : Env n) :
    evalExpr (addExpr x y) h = evalExpr x h + evalExpr y h := by
  unfold addExpr
  split <;> simp [evalExpr]

private def basicSub (x y : Expr n) : Expr n :=
  if x = y then .lit 0 else addExpr x (negExpr y)

private theorem basicSub_eval (x y : Expr n) (h : Env n) :
    evalExpr (basicSub x y) h = evalExpr x h - evalExpr y h := by
  unfold basicSub
  split <;> simp_all [evalExpr, addExpr_eval, negExpr_eval, Int.sub_eq_add_neg]

-- The shared summand can itself be any expression, including a negated field.
private def subExpr (x y : Expr n) : Expr n :=
  match x, y with
  | .add a u, .add b v => if u = v then basicSub a b else basicSub x y
  | _, _ => basicSub x y

private theorem subExpr_eval (x y : Expr n) (h : Env n) :
    evalExpr (subExpr x y) h = evalExpr x h - evalExpr y h := by
  unfold subExpr
  split
  · split <;> simp_all [basicSub_eval, evalExpr] <;> omega
  · exact basicSub_eval _ _ _

private def scaleExpr (c : Int) (x : Expr n) : Expr n :=
  if c = 0 then .lit 0 else if c = 1 then x else if c = -1 then negExpr x
  else match x with
    | .lit k => .lit (c * k)
    | _ => .scale c x

private theorem scaleExpr_eval (c : Int) (x : Expr n) (h : Env n) :
    evalExpr (scaleExpr c x) h = c * evalExpr x h := by
  unfold scaleExpr
  repeat' split
  all_goals simp_all [evalExpr, negExpr_eval]

def simplifyExpr : Expr n → Expr n
  | .lit c => .lit c
  | .var i => .var i
  | .add a (.neg b) => subExpr (simplifyExpr a) (simplifyExpr b)
  | .add a b => addExpr (simplifyExpr a) (simplifyExpr b)
  | .neg x => negExpr (simplifyExpr x)
  | .scale c x => scaleExpr c (simplifyExpr x)

theorem simplifyExpr_correct (e : Expr n) (h : Env n) :
    evalExpr (simplifyExpr e) h = evalExpr e h := by
  fun_induction simplifyExpr e <;>
    simp_all [subExpr_eval, addExpr_eval, negExpr_eval, scaleExpr_eval,
      evalExpr, Int.sub_eq_add_neg]

private def truth (b : Bool) : Guard n := if b then .top else .bot

private theorem truth_eval (b : Bool) (h : Env n) : evalGuard (truth b) h = b := by
  cases b <;> rfl

-- A constant difference decides either comparison, including reflexive comparisons.
private def compareExpr (mk : Expr n → Expr n → Guard n) (test : Int → Bool)
    (a b : Expr n) : Guard n :=
  match subExpr a b with
  | .lit z => truth (test z)
  | _ => mk a b

private theorem compareExpr_eval (mk : Expr n → Expr n → Guard n) (test : Int → Bool)
    (h : Env n) (compat : ∀ a b, evalGuard (mk a b) h = test (evalExpr a h - evalExpr b h))
    (a b : Expr n) : evalGuard (compareExpr mk test a b) h = evalGuard (mk a b) h := by
  unfold compareExpr
  split <;> try rfl
  rename_i z hz
  have eqv := subExpr_eval a b h
  rw [hz] at eqv
  rw [truth_eval, compat, ← eqv]
  rfl

private def notGuard : Guard n → Guard n
  | .top => .bot
  | .bot => .top
  | .not g => g
  | g => .not g

private def andGuard : Guard n → Guard n → Guard n
  | .bot, _ | _, .bot => .bot
  | .top, g | g, .top => g
  | g, k => .and g k

private def orGuard : Guard n → Guard n → Guard n
  | .top, _ | _, .top => .top
  | .bot, g | g, .bot => g
  | g, k => .or g k

private theorem notGuard_eval (g : Guard n) (h : Env n) :
    evalGuard (notGuard g) h = !(evalGuard g h) := by
  unfold notGuard
  split <;> simp [evalGuard]

private theorem andGuard_eval (g k : Guard n) (h : Env n) :
    evalGuard (andGuard g k) h = (evalGuard g h && evalGuard k h) := by
  unfold andGuard
  split <;> simp [evalGuard]

private theorem orGuard_eval (g k : Guard n) (h : Env n) :
    evalGuard (orGuard g k) h = (evalGuard g h || evalGuard k h) := by
  unfold orGuard
  split <;> simp [evalGuard]

private def factors : Guard n → List (Guard n)
  | .and g k => factors g ++ factors k
  | .top => []
  | g => [g]

private theorem factors_true (g : Guard n) (h : Env n) :
    (∀ k ∈ factors g, evalGuard k h = true) ↔ evalGuard g h = true := by
  induction g with
  | and g k hg hk =>
    rw [factors, List.forall_mem_append, hg, hk]
    simp [evalGuard]
  | top => simp [factors, evalGuard]
  | _ => simp [factors]

-- Strict integer bounds are shifted by one; the proof travels with the extracted bound.
private abbrev BoundFor (g : Guard n) (rel : Int → Int → Prop) :=
  { b : Fin n × Int // ∀ h, evalGuard g h = true → rel (h b.1) b.2 }

private def upper : (g : Guard n) → Option (BoundFor g (· ≤ ·))
  | .le (.var i) (.lit c) => some ⟨(i, c), by intro h hg; simpa [evalGuard, evalExpr] using hg⟩
  | .not (.le (.lit c) (.var i)) => some ⟨(i, c-1), by
      intro h hg
      simp [evalGuard, evalExpr] at hg
      change h i ≤ c - 1
      omega⟩
  | _ => none

private def lower : (g : Guard n) → Option (BoundFor g (· ≥ ·))
  | .le (.lit c) (.var i) => some ⟨(i, c), by intro h hg; simpa [evalGuard, evalExpr] using hg⟩
  | .not (.le (.var i) (.lit c)) => some ⟨(i, c+1), by
      intro h hg
      simp [evalGuard, evalExpr] at hg
      change c + 1 ≤ h i
      omega⟩
  | _ => none

private def clash (g k : Guard n) : Bool :=
  match upper g, lower k with
  | some u, some l => decide (u.val.1 = l.val.1 ∧ u.val.2 < l.val.2)
  | _, _ => false

private theorem clash_false (g k : Guard n) (h : Env n)
    (hg : evalGuard g h = true) (hk : evalGuard k h = true) : clash g k = false := by
  apply Bool.eq_false_iff.mpr
  intro hc
  cases hu : upper g with
  | none => simp [clash, hu] at hc
  | some u =>
    cases hl : lower k with
    | none => simp [clash, hu, hl] at hc
    | some l =>
      have pair : u.val.1 = l.val.1 ∧ u.val.2 < l.val.2 := by simpa [clash, hu, hl] using hc
      have ub := u.property h hg
      have lb := l.property h hk
      rw [pair.1] at ub
      omega

private def refuted (xs : List (Guard n)) : Guard n → Bool
  | .bot => true
  | .not k => (factors k).all fun a => decide (a ∈ xs)
  | _ => false

private theorem refuted_false (xs : List (Guard n)) (g : Guard n) (h : Env n)
    (hx : ∀ k ∈ xs, evalGuard k h = true) (hg : evalGuard g h = true) :
    refuted xs g = false := by
  unfold refuted
  split
  · contradiction
  · rename_i k
    apply Bool.eq_false_iff.mpr
    intro hall
    have hf : ∀ a ∈ factors k, evalGuard a h = true := by
      intro a ha
      exact hx a (of_decide_eq_true (List.all_eq_true.mp hall a ha))
    have := (factors_true k h).mp hf
    simp [evalGuard, this] at hg
  · rfl

def guardUnsat (g : Guard n) : Bool :=
  let xs := factors g
  xs.any fun k => refuted xs k || xs.any (clash k)

theorem guardUnsat_sound (g : Guard n) (bad : guardUnsat g = true) (h : Env n) :
    evalGuard g h = false := by
  apply Bool.eq_false_iff.mpr
  intro hg
  have hx := (factors_true g h).mpr hg
  obtain ⟨k, hk, hit⟩ := List.any_eq_true.mp bad
  have he := hx k hk
  rcases Bool.or_eq_true_iff.mp hit with hneg | hbounds
  · rw [refuted_false _ _ h hx he] at hneg
    contradiction
  · obtain ⟨j, hj, hc⟩ := List.any_eq_true.mp hbounds
    rw [clash_false _ _ h he (hx j hj)] at hc
    contradiction

private def joinFactors : List (Guard n) → Guard n
  | [] => .top
  | g :: gs => if g ∈ gs then joinFactors gs else andGuard g (joinFactors gs)

private theorem joinFactors_true (xs : List (Guard n)) (h : Env n) :
    evalGuard (joinFactors xs) h = true ↔ ∀ g ∈ xs, evalGuard g h = true := by
  induction xs with
  | nil => simp [joinFactors, evalGuard]
  | cons g gs ih =>
    by_cases hg : g ∈ gs
    · simp [joinFactors, hg, ih]
      exact fun hall => hall g hg
    · simp [joinFactors, hg, andGuard_eval, ih]

private def normalizeAnd (g : Guard n) : Guard n :=
  if guardUnsat g then .bot else joinFactors (factors g)

private theorem normalizeAnd_eval (g : Guard n) (h : Env n) :
    evalGuard (normalizeAnd g) h = evalGuard g h := by
  unfold normalizeAnd
  split
  · rename_i bad
    rw [guardUnsat_sound g bad h]
    rfl
  · exact Bool.eq_iff_iff.mpr ((joinFactors_true _ h).trans (factors_true g h))

def simplifyGuard : Guard n → Guard n
  | .top => .top
  | .bot => .bot
  | .le a b => compareExpr .le (fun z => decide (z ≤ 0)) (simplifyExpr a) (simplifyExpr b)
  | .eq a b => compareExpr .eq (fun z => decide (z = 0)) (simplifyExpr a) (simplifyExpr b)
  | .not g => notGuard (simplifyGuard g)
  | .and g k => normalizeAnd (.and (simplifyGuard g) (simplifyGuard k))
  | .or g k => orGuard (simplifyGuard g) (simplifyGuard k)

theorem simplifyGuard_correct (g : Guard n) (h : Env n) :
    evalGuard (simplifyGuard g) h = evalGuard g h := by
  have leCompat (a b : Expr n) : evalGuard (.le a b) h = decide (evalExpr a h - evalExpr b h ≤ 0) := by
    apply Bool.eq_iff_iff.mpr
    simp only [evalGuard, decide_eq_true_eq]
    omega
  have eqCompat (a b : Expr n) : evalGuard (.eq a b) h = decide (evalExpr a h - evalExpr b h = 0) := by
    apply Bool.eq_iff_iff.mpr
    simp only [evalGuard, decide_eq_true_eq]
    omega
  induction g with
  | le a b => simp [simplifyGuard, compareExpr_eval Guard.le (fun z => decide (z ≤ 0)) h leCompat, evalGuard, simplifyExpr_correct]
  | eq a b => simp [simplifyGuard, compareExpr_eval Guard.eq (fun z => decide (z = 0)) h eqCompat, evalGuard, simplifyExpr_correct]
  | and a b ha hb => simp [simplifyGuard, normalizeAnd_eval, evalGuard, ha, hb]
  | or a b ha hb => simp [simplifyGuard, orGuard_eval, evalGuard, ha, hb]
  | not a ha => simp [simplifyGuard, notGuard_eval, evalGuard, ha]
  | top | bot => rfl

/-- All three evaluated payload fields of one active entry. -/
def EntryContent (q : ReportEntry n) (h : Env n) (o v : Outcome) (d : Option Int) : Prop :=
  evalGuard q.condition h = true ∧ evalLeaf q.oldOutcome h = o ∧ evalLeaf q.newOutcome h = v ∧
    q.delta.map (fun e => evalExpr e h) = d

def ReportContent (r : Report n) (h : Env n) (o v : Outcome) (d : Option Int) : Prop :=
  ∃ q ∈ r, EntryContent q h o v d

private def simplifyLeaf : SymbolicOutcome n → SymbolicOutcome n
  | .value e => .value (simplifyExpr e)
  | .noRule => .noRule
  | .conflict => .conflict

private theorem simplifyLeaf_eval (s : SymbolicOutcome n) (h : Env n) :
    evalLeaf (simplifyLeaf s) h = evalLeaf s h := by
  cases s <;> simp [simplifyLeaf, evalLeaf, simplifyExpr_correct]

private def rewriteEntry (q : ReportEntry n) : ReportEntry n where
  condition := simplifyGuard q.condition
  oldOutcome := simplifyLeaf q.oldOutcome
  newOutcome := simplifyLeaf q.newOutcome
  delta := q.delta.map simplifyExpr

private theorem rewrite_content (q : ReportEntry n) (h : Env n) (o v : Outcome) (d : Option Int) :
    EntryContent (rewriteEntry q) h o v d ↔ EntryContent q h o v d := by
  cases hd : q.delta <;>
    simp [EntryContent, rewriteEntry, hd, simplifyGuard_correct, simplifyExpr_correct, simplifyLeaf_eval]

private def insertEntry (q : ReportEntry n) : Report n → Report n
  | [] => [q]
  | r :: rs =>
    if q.oldOutcome = r.oldOutcome ∧ q.newOutcome = r.newOutcome ∧ q.delta = r.delta then
      { r with condition := .or r.condition q.condition } :: rs
    else r :: insertEntry q rs

private theorem content_cons (q : ReportEntry n) (rs : Report n) (h : Env n) (o v : Outcome)
    (d : Option Int) : ReportContent (q :: rs) h o v d ↔ EntryContent q h o v d ∨ ReportContent rs h o v d := by
  simp [ReportContent]

private theorem insert_content (q : ReportEntry n) (rs : Report n) (h : Env n)
    (o v : Outcome) (d : Option Int) :
    ReportContent (insertEntry q rs) h o v d ↔ EntryContent q h o v d ∨ ReportContent rs h o v d := by
  induction rs with
  | nil => simp [insertEntry, ReportContent]
  | cons r rs ih =>
    simp only [insertEntry]
    split
    · rename_i same
      obtain ⟨ho, hv, hd⟩ := same
      have hor : evalGuard (.or r.condition q.condition) h =
          (evalGuard r.condition h || evalGuard q.condition h) := rfl
      simp only [content_cons, EntryContent, hor, Bool.or_eq_true, ho, hv, hd]
      grind
    · simp only [content_cons, ih]
      grind

private def addEntry (acc : Report n) (q : ReportEntry n) : Report n :=
  let r := rewriteEntry q
  if r.condition = .bot then acc else insertEntry r acc

private theorem add_content (acc : Report n) (q : ReportEntry n) (h : Env n)
    (o v : Outcome) (d : Option Int) :
    ReportContent (addEntry acc q) h o v d ↔ EntryContent q h o v d ∨ ReportContent acc h o v d := by
  unfold addEntry
  dsimp only
  split
  · rename_i dead
    have inactive : ¬ EntryContent (rewriteEntry q) h o v d := by
      intro active
      have ha := active.1
      rw [dead] at ha
      contradiction
    simp [← rewrite_content q h o v d, inactive]
  · rw [insert_content, rewrite_content]

def simplifyReport (r : Report n) : Report n := r.foldl addEntry []

theorem simplifyReport_content (r : Report n) (h : Env n) (o v : Outcome) (d : Option Int) :
    ReportContent (simplifyReport r) h o v d ↔ ReportContent r h o v d := by
  have fold (rs acc : Report n) : ReportContent (rs.foldl addEntry acc) h o v d ↔
      ReportContent rs h o v d ∨ ReportContent acc h o v d := by
    induction rs generalizing acc with
    | nil => simp [ReportContent]
    | cons q qs ih =>
      simp only [List.foldl_cons, ih, add_content, content_cons]
      grind
  simpa [simplifyReport, ReportContent] using fold r []

private theorem holds_iff_content (r : Report n) (h : Env n) :
    ReportHolds r h ↔ ∃ o v d, ReportContent r h o v d := by
  constructor
  · rintro ⟨q, hq, active⟩
    exact ⟨_, _, _, q, hq, active, rfl, rfl, rfl⟩
  · rintro ⟨_, _, _, q, hq, active, _, _, _⟩
    exact ⟨q, hq, active⟩

theorem simplifyReport_holds (r : Report n) (h : Env n) :
    ReportHolds (simplifyReport r) h ↔ ReportHolds r h := by
  simp only [holds_iff_content, simplifyReport_content]

theorem simplifyReport_entry_correct (r : Report n) (h : Env n) (o v : Outcome) (d : Option Int)
    (correct : ∀ p ∈ r, evalGuard p.condition h = true →
      evalLeaf p.oldOutcome h = o ∧ evalLeaf p.newOutcome h = v ∧ p.delta.map (fun e => evalExpr e h) = d)
    (q : ReportEntry n) (hq : q ∈ simplifyReport r) (active : evalGuard q.condition h = true) :
    evalLeaf q.oldOutcome h = o ∧ evalLeaf q.newOutcome h = v ∧ q.delta.map (fun e => evalExpr e h) = d := by
  obtain ⟨p, hp, ha, ho, hv, hd⟩ :=
    (simplifyReport_content r h _ _ _).mp ⟨q, hq, active, rfl, rfl, rfl⟩
  obtain ⟨eo, ev, ed⟩ := correct p hp ha
  exact ⟨ho.symm.trans eo, hv.symm.trans ev, hd.symm.trans ed⟩

#print axioms simplifyExpr_correct
#print axioms simplifyGuard_correct
#print axioms guardUnsat_sound
#print axioms simplifyReport_content
#print axioms simplifyReport_holds
#print axioms simplifyReport_entry_correct

end LawDiff.Diff
