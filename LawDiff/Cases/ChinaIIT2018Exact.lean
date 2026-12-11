import LawDiff.Law.Compile
import LawDiff.Diff.Simplify

namespace LawDiff.Cases.ChinaIIT2018Exact

open LawDiff.Core LawDiff.Law LawDiff.Diff

/-- Stage 7A monthly facts: receipt month index, wages, deductible contributions,
    other common deductions. All three monetary inputs are in fen. -/
def Valid (h : Env 4) : Prop := 0 ≤ h 1 ∧ 0 ≤ h 2 ∧ 0 ≤ h 3

abbrev InQuarter (h : Env 4) := 10 ≤ h 0 ∧ h 0 ≤ 12

def netFen (h : Env 4) : Int := h 1 - h 2 - h 3

/-- One output unit is 1/100 fen (0.0001 yuan). Both monetary arguments are in fen. -/
def exactTaxUnits (bFen ratePct quickDeductionFen : Int) : Int :=
  ratePct * bFen - 100 * quickDeductionFen

/-- Independent scalar specification, S1 and S6. Thresholds and deductions are in fen. -/
def oldExact (h : Env 4) : Int :=
  let b := netFen h - 350000
  if b ≤ 0 then 0
  else if b ≤ 150000 then exactTaxUnits b 3 0
  else if b ≤ 450000 then exactTaxUnits b 10 10500
  else if b ≤ 900000 then exactTaxUnits b 20 55500
  else if b ≤ 3500000 then exactTaxUnits b 25 100500
  else if b ≤ 5500000 then exactTaxUnits b 30 275500
  else if b ≤ 8000000 then exactTaxUnits b 35 550500
  else exactTaxUnits b 45 1350500

/-- Independent scalar specification, S2 and S3, on the same monthly facts. -/
def newExact (h : Env 4) : Int :=
  let b := netFen h - 500000
  if b ≤ 0 then 0
  else if b ≤ 300000 then exactTaxUnits b 3 0
  else if b ≤ 1200000 then exactTaxUnits b 10 21000
  else if b ≤ 2500000 then exactTaxUnits b 20 141000
  else if b ≤ 3500000 then exactTaxUnits b 25 266000
  else if b ≤ 5500000 then exactTaxUnits b 30 441000
  else if b ≤ 8000000 then exactTaxUnits b 35 716000
  else exactTaxUnits b 45 1516000

private def quarter : Guard 4 := .and (.le (.lit 10) (.var 0)) (.le (.var 0) (.lit 12))

private def fen (yuan : Int) : Int := 100 * yuan

private def base (feeFen : Int) : Expr 4 :=
  Expr.sub (Expr.sub (Expr.sub (.var 1) (.var 2)) (.var 3)) (.lit feeFen)

private def charge (b : Expr 4) (ratePct quickDeductionFen : Int) : Expr 4 :=
  Expr.sub (.scale ratePct b) (.lit (100 * quickDeductionFen))

/-- Each bounded row includes its upper endpoint. The last row has no upper limit. -/
private inductive Bands where
  | last (id : String) (amount : Expr 4)
  | upto (id : String) (capFen : Int) (amount : Expr 4) (rest : Bands)

/-- S1 monthly fee and S6 annex 1, tax-inclusive column. Table amounts in yuan
    are converted to fen before constructing a guard or a charge. -/
private def oldBands (b : Expr 4) : Bands :=
  .upto "O0" 0 (.lit 0) <|
  .upto "O1" (fen 1500) (charge b 3 0) <|
  .upto "O2" (fen 4500) (charge b 10 (fen 105)) <|
  .upto "O3" (fen 9000) (charge b 20 (fen 555)) <|
  .upto "O4" (fen 35000) (charge b 25 (fen 1005)) <|
  .upto "O5" (fen 55000) (charge b 30 (fen 2755)) <|
  .upto "O6" (fen 80000) (charge b 35 (fen 5505)) <|
  .last "O7" (charge b 45 (fen 13505))

/-- S2 transition clause and S3 annex 1, monthly wage schedule. -/
private def newBands (b : Expr 4) : Bands :=
  .upto "T0" 0 (.lit 0) <|
  .upto "T1" (fen 3000) (charge b 3 0) <|
  .upto "T2" (fen 12000) (charge b 10 (fen 210)) <|
  .upto "T3" (fen 25000) (charge b 20 (fen 1410)) <|
  .upto "T4" (fen 35000) (charge b 25 (fen 2660)) <|
  .upto "T5" (fen 55000) (charge b 30 (fen 4410)) <|
  .upto "T6" (fen 80000) (charge b 35 (fen 7160)) <|
  .last "T7" (charge b 45 (fen 15160))

private def wageRule (citation id : String) (condition : Guard 4) (amount : Expr 4) : Rule 4 where
  id := id
  condition := condition
  priority := 0
  outcome := .value amount
  source := {
    document := "cases/real/china_iit_2018/sources.md"
    location := citation ++ " · " ++ id
    timeFields := [⟨0, "普通工资实际取得月"⟩]
    priorityBasis := "同一世界的零额和七档正税基区间互斥，全部同级。" }

/-- For each row, the remaining interval excludes all preceding upper bounds.
    Combined with the quarter guard this gives disjoint, equal-priority rules. -/
private def bandRules (citation : String) (b : Expr 4) (active : Guard 4) :
    Bands → List (Rule 4)
  | .last id e => [wageRule citation id active e]
  | .upto id cap e rest =>
      let atMost := Guard.le b (.lit cap)
      wageRule citation id (.and active atMost) e ::
        bandRules citation b (.and active (.not atMost)) rest

private def bandTree (b : Expr 4) : Bands → DecisionTree 4
  | .last _ e => .ret (.value e)
  | .upto _ cap e rest =>
      .ite (.le b (.lit cap)) (.ret (.value e)) (bandTree b rest)

private def quarterTree (b : Expr 4) (rows : Bands) : DecisionTree 4 :=
  .ite quarter (bandTree b rows) (.ret .noRule)

private def oldBase := base (fen 3500)
private def newBase := base (fen 5000)

private def oldCitation := "S1 第三、六条及表一，S6 附件 1"
private def newCitation := "S2 过渡条款，S3 第一条及附件 1"

def oldRules : List (Rule 4) := bandRules oldCitation oldBase quarter (oldBands oldBase)
def newRules : List (Rule 4) := bandRules newCitation newBase quarter (newBands newBase)

def oldTree : DecisionTree 4 := quarterTree oldBase (oldBands oldBase)
def newTree : DecisionTree 4 := quarterTree newBase (newBands newBase)

private theorem eval_and (g k : Guard 4) (h : Env 4) :
    evalGuard (.and g k) h = (evalGuard g h && evalGuard k h) := rfl

private theorem eval_not (g : Guard 4) (h : Env 4) :
    evalGuard (.not g) h = !(evalGuard g h) := rfl

private theorem applicable_cons (r : Rule 4) (rs : List (Rule 4)) (h : Env 4) :
    applicable (r :: rs) h =
      (if evalGuard r.condition h then r :: applicable rs h else applicable rs h) := by
  simp [applicable, List.filter_cons]

private theorem applicable_nil (h : Env 4) : applicable ([] : List (Rule 4)) h = [] := rfl

private theorem inactive_rows (citation : String) (b : Expr 4) (rows : Bands) (h : Env 4)
    (active : Guard 4) (off : evalGuard active h = false) :
    applicable (bandRules citation b active rows) h = [] := by
  induction rows generalizing active with
  | last id e => simp [bandRules, applicable_cons, wageRule, off, applicable_nil]
  | upto id cap e rest ih =>
      have tailOff : evalGuard (.and active (.not (.le b (.lit cap)))) h = false := by
        simp [eval_and, off]
      simp [bandRules, applicable_cons, wageRule, eval_and, off, ih _ tailOff]

private theorem active_row (citation : String) (b : Expr 4) (rows : Bands) (h : Env 4)
    (active : Guard 4) (onPath : evalGuard active h = true) :
    ∃ r, applicable (bandRules citation b active rows) h = [r] ∧
      evalLeaf r.outcome h = evalTree (bandTree b rows) h := by
  induction rows generalizing active with
  | last id e =>
      refine ⟨wageRule citation id active e, ?_, rfl⟩
      simp [bandRules, applicable_cons, wageRule, onPath, applicable_nil]
  | upto id cap e rest ih =>
      cases hit : evalGuard (.le b (.lit cap)) h with
      | false =>
          have tailOn : evalGuard (.and active (.not (.le b (.lit cap)))) h = true := by
            simp [eval_and, eval_not, onPath, hit]
          obtain ⟨r, hr, he⟩ := ih _ tailOn
          refine ⟨r, ?_, ?_⟩
          · simpa [bandRules, applicable_cons, wageRule, eval_and, onPath, hit] using hr
          · simpa [bandTree, evalTree, hit] using he
      | true =>
          have tailOff : evalGuard (.and active (.not (.le b (.lit cap)))) h = false := by
            simp [eval_and, eval_not, onPath, hit]
          refine ⟨wageRule citation id (.and active (.le b (.lit cap))) e, ?_, ?_⟩
          · simp [bandRules, applicable_cons, wageRule, eval_and, onPath, hit,
              inactive_rows citation b rest h _ tailOff]
          · simp [wageRule, bandTree, evalTree, hit]

private theorem selected_one (r : Rule 4) (h : Env 4) :
    evalSelected [r] h = evalLeaf r.outcome h := by
  simp [evalSelected, topRules, evalConsensus]

private theorem rules_eq_tree (citation : String) (b : Expr 4) (rows : Bands) (h : Env 4) :
    evalRules (bandRules citation b quarter rows) h = evalTree (quarterTree b rows) h := by
  unfold evalRules
  cases hw : evalGuard quarter h with
  | false =>
      rw [inactive_rows citation b rows h quarter hw]
      simp [quarterTree, evalTree, hw, evalSelected, topRules, evalConsensus, evalLeaf]
  | true =>
      obtain ⟨r, hr, he⟩ := active_row citation b rows h quarter hw
      rw [hr, selected_one]
      simpa [quarterTree, evalTree, hw] using he

theorem oldRules_eq_tree (h : Env 4) : evalRules oldRules h = evalTree oldTree h :=
  rules_eq_tree oldCitation oldBase (oldBands oldBase) h

theorem newRules_eq_tree (h : Env 4) : evalRules newRules h = evalTree newTree h :=
  rules_eq_tree newCitation newBase (newBands newBase) h

/-- Scalar interpretation of a band, used only to relate the tree to the two
    independent integer specifications above. -/
private def bandAmount (bFen : Int) (h : Env 4) : Bands → Int
  | .last _ e => evalExpr e h
  | .upto _ cap e rest => if bFen ≤ cap then evalExpr e h else bandAmount bFen h rest

private theorem bandTree_eval (b : Expr 4) (rows : Bands) (h : Env 4) :
    evalTree (bandTree b rows) h = .value (bandAmount (evalExpr b h) h rows) := by
  induction rows with
  | last id e => rfl
  | upto id cap e rest ih =>
      by_cases le : evalExpr b h ≤ cap <;>
        simp [bandTree, bandAmount, evalTree, evalGuard, evalExpr, evalLeaf, le, ih]

private theorem quarter_eval (h : Env 4) : evalGuard quarter h = true ↔ InQuarter h := by
  simp [quarter, evalGuard, evalExpr, InQuarter]

private theorem quarterTree_eval (b : Expr 4) (rows : Bands) (h : Env 4) :
    evalTree (quarterTree b rows) h =
      (if InQuarter h then .value (bandAmount (evalExpr b h) h rows) else .noRule) := by
  simp only [quarterTree, evalTree, quarter_eval, bandTree_eval, evalLeaf]

theorem oldTree_eval (h : Env 4) :
    evalTree oldTree h = (if InQuarter h then .value (oldExact h) else .noRule) :=
  quarterTree_eval oldBase (oldBands oldBase) h

theorem newTree_eval (h : Env 4) :
    evalTree newTree h = (if InQuarter h then .value (newExact h) else .noRule) :=
  quarterTree_eval newBase (newBands newBase) h

theorem formula_amounts (h : Env 4) (domain : Valid h ∧ InQuarter h) :
    evalTree oldTree h = .value (oldExact h) ∧ evalTree newTree h = .value (newExact h) := by
  simp [oldTree_eval, newTree_eval, domain.2]

def rawReport : Report 4 := rawDiff oldTree newTree
def simplifiedReport : Report 4 := simplifyReport rawReport

/-- Semantic reference only. Export uses the compact trees. -/
theorem rawReport_iff_rulesDiff (h : Env 4) :
    ReportHolds rawReport h ↔ ReportHolds (rulesDiff oldRules newRules) h := by
  rw [rawReport, rawDiff_exact, rulesDiff_exact, oldRules_eq_tree, newRules_eq_tree]

theorem rawReport_exact (h : Env 4) (domain : Valid h ∧ InQuarter h) :
    ReportHolds rawReport h ↔ oldExact h ≠ newExact h := by
  obtain ⟨ho, hn⟩ := formula_amounts h domain
  simpa [ho, hn] using rawDiff_exact oldTree newTree h

/-- All three reported amounts use units of 1/100 fen, including a negative delta. -/
def EntryAmounts (q : ReportEntry 4) (h : Env 4) : Prop :=
  evalLeaf q.oldOutcome h = .value (oldExact h) ∧
  evalLeaf q.newOutcome h = .value (newExact h) ∧
  q.delta.map (fun e => evalExpr e h) = some (newExact h - oldExact h)

theorem rawReport_entry_correct (q : ReportEntry 4) (h : Env 4) (domain : Valid h ∧ InQuarter h)
    (hm : q ∈ rawReport) (hc : evalGuard q.condition h = true) : EntryAmounts q h := by
  obtain ⟨ho, hn⟩ := formula_amounts h domain
  simpa only [EntryAmounts, ho, hn, outcomeDelta] using rawDiff_entry_correct oldTree newTree q h hm hc

theorem simplifiedReport_exact (h : Env 4) (domain : Valid h ∧ InQuarter h) :
    ReportHolds simplifiedReport h ↔ oldExact h ≠ newExact h :=
  (simplifyReport_holds rawReport h).trans (rawReport_exact h domain)

theorem simplifiedReport_entry_correct (q : ReportEntry 4) (h : Env 4) (domain : Valid h ∧ InQuarter h)
    (hm : q ∈ simplifiedReport) (hc : evalGuard q.condition h = true) : EntryAmounts q h :=
  simplifyReport_entry_correct rawReport h _ _ _ (fun p hp active =>
    rawReport_entry_correct p h domain hp active) q hm hc

theorem precision_350017 (h : Env 4) (domain : Valid h ∧ InQuarter h)
    (hx : netFen h = 350017) :
    evalTree oldTree h = .value 51 ∧ evalTree newTree h = .value 0 ∧
    outcomeDelta (evalTree oldTree h) (evalTree newTree h) = some (-51) := by
  simp only [oldTree_eval, newTree_eval, if_pos domain.2, oldExact, newExact, hx] <;> decide

/-- If both sides apply the same postprocessing function to their respective tax,
    a change in the final amounts requires a change in the exact amounts. -/
theorem commonConversion_ne (R : Int → Int) (a b : Int) (different : R a ≠ R b) : a ≠ b :=
  fun equal => different (congrArg R equal)

#print axioms oldRules_eq_tree
#print axioms newRules_eq_tree
#print axioms oldTree_eval
#print axioms newTree_eval
#print axioms formula_amounts
#print axioms rawReport_iff_rulesDiff
#print axioms rawReport_exact
#print axioms rawReport_entry_correct
#print axioms simplifiedReport_exact
#print axioms simplifiedReport_entry_correct
#print axioms precision_350017
#print axioms commonConversion_ne

end LawDiff.Cases.ChinaIIT2018Exact
