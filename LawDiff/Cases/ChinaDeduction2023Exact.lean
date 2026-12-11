import LawDiff.Law.MaskedDiff

namespace LawDiff.Cases.ChinaDeduction2023Exact

open LawDiff.Core LawDiff.Diff LawDiff.Law

/-- The parent and spouse make one fixed allocation for the year (S3, S6). -/
def LegalShares (h : Env 5) : Prop :=
  (h 3 = 0 ∧ h 4 = 100) ∨ (h 3 = 50 ∧ h 4 = 50) ∨ (h 3 = 100 ∧ h 4 = 0)

/-- Annual wages (fen), common deductions (fen), birth month, own and spouse percentages.
    The single-child household, continuous care, residence, and wage classification are
    external facts. Common deductions exclude the basic allowance and this care deduction. -/
def Valid (h : Env 5) : Prop :=
  0 ≤ h 0 ∧ 0 ≤ h 1 ∧ h 2 ≤ 12 ∧ LegalShares h

def monthIndex (year month : Int) : Int := 12 * (year - 2023) + month

/-- Length of [1,13) ∩ [birth,birth+36). S4 counts the birth month and
    excludes the month of the third birthday. January 2023 has index 1. -/
def eligibleMonths (birth : Int) : Int :=
  max 0 (min 13 (birth + 36) - max 1 birth)

def monthsByBirth (b : Int) : Int :=
  if b ≤ -35 then 0 else if b ≤ -24 then b + 35 else if b ≤ 1 then 12
  else if b ≤ 12 then 13 - b else 0

theorem monthsByBirth_correct (b : Int) : monthsByBirth b = eligibleMonths b := by
  simp only [monthsByBirth, eligibleMonths, Int.max_def, Int.min_def]
  (repeat' split) <;> omega

theorem eligibleMonths_bounds (b : Int) : 0 ≤ eligibleMonths b ∧ eligibleMonths b ≤ 12 := by
  rw [← monthsByBirth_correct]
  unfold monthsByBirth
  (repeat' split) <;> omega

inductive Standard where
  | old
  | revised

/-- S3 and S5 give the per-child standard in yuan. Multiplying by an
    integer percentage gives the parent's monthly share in fen:
    the conversion to fen cancels the denominator 100 of the percentage. -/
private def standardYuan : Standard → Int
  | .old => 1000
  | .revised => 2000

def deductionFen (s : Standard) (h : Env 5) : Int :=
  (standardYuan s * h 3) * eligibleMonths (h 2)

abbrev oldDeductionFen := deductionFen .old
abbrev newDeductionFen := deductionFen .revised

theorem deduction_doubles (h : Env 5) : newDeductionFen h = 2 * oldDeductionFen h := by
  change (2000 * h 3) * eligibleMonths (h 2) = 2 * ((1000 * h 3) * eligibleMonths (h 2))
  simp only [← Int.mul_assoc] <;> rfl

theorem deduction_zero (s : Standard) (h : Env 5) (hz : h 3 = 0 ∨ eligibleMonths (h 2) = 0) :
    deductionFen s h = 0 := by
  rcases hz with hs | hm
  · simp [deductionFen, hs]
  · simp [deductionFen, hm]

def commonBalanceFen (h : Env 5) : Int := h 0 - h 1 - 6000000

def baseFen (s : Standard) (h : Env 5) : Int := commonBalanceFen h - deductionFen s h

abbrev oldBaseFen := baseFen .old
abbrev newBaseFen := baseFen .revised

/-- S7 annex 1. The signed base and quick deduction are in fen.
    The result is the exact annual tax in hundredths of a fen (0.0001 yuan). -/
def annualTax (b : Int) : Int :=
  if b ≤ 0 then 0
  else if b ≤ 3600000 then 3 * b
  else if b ≤ 14400000 then 10 * b - 100 * 252000
  else if b ≤ 30000000 then 20 * b - 100 * 1692000
  else if b ≤ 42000000 then 25 * b - 100 * 3192000
  else if b ≤ 66000000 then 30 * b - 100 * 5292000
  else if b ≤ 96000000 then 35 * b - 100 * 8592000
  else 45 * b - 100 * 18192000

def oldExact (h : Env 5) : Int := annualTax (oldBaseFen h)
def newExact (h : Env 5) : Int := annualTax (newBaseFen h)

/-- Each row has an identifier for its legal sources. Erasing the identifier
    gives the compact tree; accumulating its branch guards gives a source rule. -/
private inductive Partition where
  | row (id : String) (amount : Expr 5)
  | branch (guard : Guard 5) (yes no : Partition)

private def toTree : Partition → DecisionTree 5
  | .row _ amount => .ret (.value amount)
  | .branch g yes no => .ite g (toTree yes) (toTree no)

def pairGuard (own spouse : Int) : Guard 5 :=
  .and (.eq (.var 3) (.lit own)) (.eq (.var 4) (.lit spouse))

def sharesGuard : Guard 5 :=
  .or (pairGuard 0 100) (.or (pairGuard 50 50) (pairGuard 100 0))

theorem sharesGuard_correct (h : Env 5) :
    evalGuard sharesGuard h = true ↔ LegalShares h := by
  simp [sharesGuard, pairGuard, LegalShares, evalGuard, evalExpr]

/-- H0–H3 from the case specification. H4 extends the count to future births. -/
private def monthRows (share : String) (k : Int) : Partition :=
  let b : Expr 5 := .var 2
  let upto := fun (cap : Int) => Guard.le b (.lit cap)
  .branch (upto (-35)) (.row (share ++ "/H0") (.lit 0)) <|
  .branch (upto (-24)) (.row (share ++ "/H1") (.scale k (.add b (.lit 35)))) <|
  .branch (upto 1) (.row (share ++ "/H2") (.scale k (.lit 12))) <|
  .branch (upto 12) (.row (share ++ "/H3") (.scale k (Expr.sub (.lit 13) b))) <|
  .row (share ++ "/H4") (.lit 0)

/-- The amount in every row is in fen. S0 combines all birth months because
    the observed parent takes no share. The enclosing guard checks both parents. -/
private def shareRows (half full : Int) : Partition :=
  .branch (pairGuard 0 100) (.row "S0/H*" (.lit 0)) <|
  .branch (pairGuard 50 50) (monthRows "S50" half) (monthRows "S100" full)

private def deductionRows : Standard → Partition
  | .old => shareRows 50000 100000
  | .revised => shareRows 100000 200000

private theorem monthRows_eval (share : String) (k : Int) (h : Env 5) :
    evalTree (toTree (monthRows share k)) h = .value (k * eligibleMonths (h 2)) := by
  rw [← monthsByBirth_correct]
  simp only [monthRows, toTree, evalTree, evalGuard, evalLeaf, evalExpr,
    Expr.sub, decide_eq_true_eq, monthsByBirth, Int.sub_eq_add_neg]
  (repeat' split) <;> simp_all

private theorem deductionRows_eval (s : Standard) (h : Env 5) (hs : LegalShares h) :
    evalTree (toTree (deductionRows s)) h = .value (deductionFen s h) := by
  rcases hs with ⟨hp, hq⟩ | ⟨hp, hq⟩ | ⟨hp, hq⟩ <;> cases s <;>
    simp [deductionRows, shareRows, toTree, evalTree, pairGuard, evalGuard,
      evalExpr, evalLeaf, hp, hq, monthRows_eval, deductionFen, standardYuan]

def deductionTree (s : Standard) : DecisionTree 5 :=
  .ite sharesGuard (toTree (deductionRows s)) (.ret .noRule)

theorem deductionTree_eval (s : Standard) (h : Env 5) (hv : Valid h) :
    evalTree (deductionTree s) h = .value (deductionFen s h) := by
  have hs := hv.2.2.2
  simp [deductionTree, evalTree, (sharesGuard_correct h).mpr hs, deductionRows_eval s h hs]

private def baseExpr (deduction : Expr 5) : Expr 5 :=
  Expr.sub (Expr.sub (Expr.sub (.var 0) (.var 1)) (.lit 6000000)) deduction

/-- S7 annex 1 in its published units (yuan). Convert both thresholds and
    quick deductions to fen before constructing comparisons and tax leaves. -/
private def taxRows (rowId : String) (b : Expr 5) : Partition :=
  let row := fun (id : String) (e : Expr 5) => Partition.row (rowId ++ "/" ++ id) e
  let upto := fun (yuan : Int) => Guard.le b (.lit (100 * yuan))
  let charge := fun (rate quickYuan : Int) =>
    Expr.sub (.scale rate b) (.lit (100 * (100 * quickYuan)))
  .branch (upto 0) (row "T0" (.lit 0)) <|
  .branch (upto 36000) (row "T1" (charge 3 0)) <|
  .branch (upto 144000) (row "T2" (charge 10 2520)) <|
  .branch (upto 300000) (row "T3" (charge 20 16920)) <|
  .branch (upto 420000) (row "T4" (charge 25 31920)) <|
  .branch (upto 660000) (row "T5" (charge 30 52920)) <|
  .branch (upto 960000) (row "T6" (charge 35 85920)) <|
  row "T7" (charge 45 181920)

private theorem value_ite (c : Prop) [Decidable c] (x y : Int) :
    Outcome.value (if c then x else y) = (if c then .value x else .value y) := by
  by_cases hc : c <;> simp [hc]

private theorem taxRows_eval (rowId : String) (b : Expr 5) (h : Env 5) :
    evalTree (toTree (taxRows rowId b)) h = .value (annualTax (evalExpr b h)) := by
  simp only [taxRows, toTree, evalTree, evalLeaf, evalGuard, evalExpr, Expr.sub,
    decide_eq_true_eq, annualTax, value_ite, Int.sub_eq_add_neg, Int.mul_zero, Int.neg_zero,
    Int.add_zero] <;> rfl

/-- Apply the same annual schedule to an annual care deduction expressed in fen. -/
def annualTreeForDeduction (deduction : Expr 5) : DecisionTree 5 :=
  toTree (taxRows "" (baseExpr deduction))

theorem annualTreeForDeduction_eval (deduction : Expr 5) (h : Env 5) :
    evalTree (annualTreeForDeduction deduction) h =
      .value (annualTax (commonBalanceFen h - evalExpr deduction h)) :=
  taxRows_eval "" (baseExpr deduction) h

private def annualRows : Partition → Partition
  | .row id deduction => taxRows id (baseExpr deduction)
  | .branch g yes no => .branch g (annualRows yes) (annualRows no)

private def taxAfterDeduction (h : Env 5) : Outcome → Outcome
  | .value amount => .value (annualTax (commonBalanceFen h - amount))
  | .noRule => .noRule
  | .conflict => .conflict

private theorem annualRows_eval (p : Partition) (h : Env 5) :
    evalTree (toTree (annualRows p)) h = taxAfterDeduction h (evalTree (toTree p) h) := by
  induction p with
  | row id e => exact taxRows_eval id (baseExpr e) h
  | branch g yes no hy hn =>
      cases hit : evalGuard g h <;> simp [annualRows, toTree, evalTree, hit, hy, hn]

private def schedule (s : Standard) : Partition := annualRows (deductionRows s)

private def compactTree (s : Standard) : DecisionTree 5 :=
  .ite sharesGuard (toTree (schedule s)) (.ret .noRule)

def oldTree := compactTree .old
def newTree := compactTree .revised

private theorem compactTree_eval (s : Standard) (h : Env 5) (hv : Valid h) :
    evalTree (compactTree s) h = .value (annualTax (baseFen s h)) := by
  have hs := hv.2.2.2
  simp [compactTree, evalTree, (sharesGuard_correct h).mpr hs, schedule,
    annualRows_eval, deductionRows_eval s h hs, taxAfterDeduction, baseFen]

theorem oldTree_eval (h : Env 5) (hv : Valid h) :
    evalTree oldTree h = .value (oldExact h) := compactTree_eval .old h hv

theorem newTree_eval (h : Env 5) (hv : Valid h) :
    evalTree newTree h = .value (newExact h) := compactTree_eval .revised h hv

/-- S3/S5 change the monthly standard. S4 supplies the month boundary,
    S3/S6 the share pair, and S1/S7 the annual tax base and schedule. -/
private def sourceRule (s : Standard) (id : String) (g : Guard 5) (e : Expr 5) : Rule 5 where
  id := (match s with | .old => "old/" | .revised => "new/") ++ id
  condition := g
  priority := 0
  outcome := .value e
  source := {
    document := "cases/real/china_deduction_2023/sources.md"
    location := (match s with
      | .old => "S3 第一、二项（旧标准延续）"
      | .revised => "S5 第一、五项及 S6 第一项（2023 年全年）") ++
      "；S3 第二项、S6 第一项（份额），S4 第三条第七项（月份），" ++
      "S1 第六条及税率表一、S2 第三十条、S7 第一项及附件 1、2（年度税额）；" ++ id
    timeFields := [⟨2, "子女出生月序，2023 年 1 月为 1"⟩]
    priorityBasis := "份额、出生月与年度税档共同划分互斥区域，全部同级。" }

private def ruleRows (s : Standard) (p : Partition) (path : Guard 5) : List (Rule 5) :=
  match p with
  | .row id e => [sourceRule s id path e]
  | .branch g yes no =>
      ruleRows s yes (.and path g) ++ ruleRows s no (.and path (.not g))

def oldRules := ruleRows .old (schedule .old) sharesGuard
def newRules := ruleRows .revised (schedule .revised) sharesGuard

private theorem applicable_append (a b : List (Rule 5)) (h : Env 5) :
    applicable (a ++ b) h = applicable a h ++ applicable b h := by simp [applicable]

/-- An inactive region selects no row. An active region selects exactly one
    row, whose symbolic amount agrees with the compact tree at this input. -/
private theorem partition_selection (s : Standard) (p : Partition) (h : Env 5) (path : Guard 5) :
    (evalGuard path h = false → applicable (ruleRows s p path) h = []) ∧
    (evalGuard path h = true → ∃ r, applicable (ruleRows s p path) h = [r] ∧
      evalLeaf r.outcome h = evalTree (toTree p) h) := by
  induction p generalizing path with
  | row id e =>
      constructor
      · intro off
        simp [ruleRows, applicable, sourceRule, off]
      · intro onPath
        refine ⟨sourceRule s id path e, ?_, rfl⟩
        simp [ruleRows, applicable, sourceRule, onPath]
  | branch g yes no hy hn =>
      constructor
      · intro off
        have y := (hy (.and path g)).1 (by simp [evalGuard, off])
        have n := (hn (.and path (.not g))).1 (by simp [evalGuard, off])
        simp only [ruleRows, applicable_append, y, n, List.nil_append]
      · intro onPath
        cases hit : evalGuard g h with
        | false =>
            have y := (hy (.and path g)).1 (by simp [evalGuard, onPath, hit])
            obtain ⟨r, n, amount⟩ := (hn (.and path (.not g))).2 (by simp [evalGuard, onPath, hit])
            exact ⟨r, by simp [ruleRows, applicable_append, y, n],
              by simpa [toTree, evalTree, hit] using amount⟩
        | true =>
            obtain ⟨r, y, amount⟩ := (hy (.and path g)).2 (by simp [evalGuard, onPath, hit])
            have n := (hn (.and path (.not g))).1 (by simp [evalGuard, onPath, hit])
            exact ⟨r, by simp [ruleRows, applicable_append, y, n],
              by simpa [toTree, evalTree, hit] using amount⟩

private theorem rules_eq_compact (s : Standard) (h : Env 5) :
    evalRules (ruleRows s (schedule s) sharesGuard) h = evalTree (compactTree s) h := by
  obtain ⟨inactive, active⟩ := partition_selection s (schedule s) h sharesGuard
  cases hit : evalGuard sharesGuard h with
  | false =>
      simp [evalRules, inactive hit, evalSelected, topRules, evalConsensus, compactTree,
        evalTree, evalLeaf, hit]
  | true =>
      obtain ⟨r, selected, amount⟩ := active hit
      simpa [evalRules, selected, evalSelected, topRules, evalConsensus, compactTree,
        evalTree, hit] using amount

theorem oldRules_eq_tree (h : Env 5) : evalRules oldRules h = evalTree oldTree h :=
  rules_eq_compact .old h

theorem newRules_eq_tree (h : Env 5) : evalRules newRules h = evalTree newTree h :=
  rules_eq_compact .revised h

theorem source_formula_amounts (h : Env 5) (hv : Valid h) :
    evalRules oldRules h = .value (oldExact h) ∧ evalRules newRules h = .value (newExact h) :=
  ⟨(oldRules_eq_tree h).trans (oldTree_eval h hv), (newRules_eq_tree h).trans (newTree_eval h hv)⟩

theorem tax_without_care_deduction (h : Env 5) (hv : Valid h)
    (hz : h 3 = 0 ∨ eligibleMonths (h 2) = 0) :
    evalTree oldTree h = .value (annualTax (commonBalanceFen h)) ∧
    evalTree newTree h = .value (annualTax (commonBalanceFen h)) := by
  simp [oldTree_eval h hv, newTree_eval h hv, oldExact, newExact, oldBaseFen, newBaseFen,
    baseFen, deduction_zero .old h hz, deduction_zero .revised h hz]

theorem compiled_eq_compact (h : Env 5) :
    evalTree (compileRules oldRules) h = evalTree oldTree h ∧
    evalTree (compileRules newRules) h = evalTree newTree h :=
  ⟨(compileRules_correct oldRules h).trans (oldRules_eq_tree h),
   (compileRules_correct newRules h).trans (newRules_eq_tree h)⟩

/-- Only the head check is reduced. Equal-priority tax bands prevent elimination. -/
theorem commonHead_fails : canMaskHead oldRules newRules = false := by decide

theorem sourceMask_fallback : maskedRulesDiff oldRules newRules = pairedRulesDiff oldRules newRules :=
  maskedRulesDiff_fallback oldRules newRules commonHead_fails

def rawReport : Report 5 := rawDiff oldTree newTree
def pairedReport : Report 5 := pairedDiff oldTree newTree
def simplifiedRawReport : Report 5 := simplifyReport rawReport
/-- Primary display report. Every monetary column is in hundredths of a fen. -/
def mainReport : Report 5 := simplifyReport pairedReport

theorem pairedReport_content (h : Env 5) (o v : Outcome) (d : Option Int) :
    ReportContent pairedReport h o v d ↔ ReportContent rawReport h o v d :=
  pairedDiff_content oldTree newTree h o v d

theorem simplifiedReports_content (h : Env 5) (o v : Outcome) (d : Option Int) :
    ReportContent mainReport h o v d ↔ ReportContent simplifiedRawReport h o v d :=
  pairedDiff_simplified_content oldTree newTree h o v d

/-- The source B0 report is used through the compilation theorem only. -/
theorem mainReport_source_content (h : Env 5) (o v : Outcome) (d : Option Int) :
    ReportContent mainReport h o v d ↔ ReportContent (rulesDiff oldRules newRules) h o v d := by
  calc
    ReportContent mainReport h o v d ↔ ReportContent pairedReport h o v d :=
      simplifyReport_content pairedReport h o v d
    _ ↔ ReportContent rawReport h o v d := pairedReport_content h o v d
    _ ↔ ReportContent (rulesDiff oldRules newRules) h o v d := by
      simp only [rawReport, rulesDiff, rawDiff_content_iff, compileRules_correct,
        oldRules_eq_tree, newRules_eq_tree]

theorem mainReport_source_holds (h : Env 5) :
    ReportHolds mainReport h ↔ ReportHolds (rulesDiff oldRules newRules) h := by
  simp only [holds_iff_content, mainReport_source_content]

theorem mainReport_exact (h : Env 5) (hv : Valid h) :
    ReportHolds mainReport h ↔ oldExact h ≠ newExact h := by
  rw [mainReport_source_holds, rulesDiff_exact, oldRules_eq_tree, newRules_eq_tree,
    oldTree_eval h hv, newTree_eval h hv] <;> simp

theorem mainReport_entry_correct (q : ReportEntry 5) (h : Env 5) (hv : Valid h)
    (hm : q ∈ mainReport) (hc : evalGuard q.condition h = true) :
    evalLeaf q.oldOutcome h = .value (oldExact h) ∧
    evalLeaf q.newOutcome h = .value (newExact h) ∧
    q.delta.map (fun e => evalExpr e h) = some (newExact h - oldExact h) := by
  refine simplifyReport_entry_correct pairedReport h _ _ _ ?_ q hm hc
  intro p hp active
  simpa only [oldTree_eval h hv, newTree_eval h hv, outcomeDelta] using
    pairedDiff_entry_correct oldTree newTree p h hp active

theorem april2020_months : eligibleMonths (monthIndex 2020 4) = 3 := by decide

theorem april2020_half (h : Env 5) (hv : Valid h) (birth : h 2 = monthIndex 2020 4)
    (half : h 3 = 50) :
    evalTree (deductionTree .old) h = .value 150000 ∧
    evalTree (deductionTree .revised) h = .value 300000 := by
  simp [deductionTree_eval .old h hv, deductionTree_eval .revised h hv, deductionFen,
    standardYuan, birth, half, april2020_months]

theorem precision_17 (h : Env 5) (hv : Valid h) (ho : oldBaseFen h = 17) (hn : newBaseFen h ≤ 0) :
    evalTree oldTree h = .value 51 ∧ evalTree newTree h = .value 0 ∧
    outcomeDelta (evalTree oldTree h) (evalTree newTree h) = some (-51) := by
  simp [oldTree_eval h hv, newTree_eval h hv, oldExact, newExact, ho, annualTax, hn, outcomeDelta]

/-- Annual wages of 6,150,017 fen, no other deductions, April 2020 birth,
    and a fixed 50/50 split. These facts witness both premises of precision_17. -/
def precisionFacts : Env 5 := fun i =>
  match i.val with
  | 0 => 6150017
  | 1 => 0
  | 2 => monthIndex 2020 4
  | _ => 50

theorem precisionFacts_result :
    Valid precisionFacts ∧ oldBaseFen precisionFacts = 17 ∧ newBaseFen precisionFacts = -149983 ∧
    evalTree oldTree precisionFacts = .value 51 ∧ evalTree newTree precisionFacts = .value 0 ∧
    outcomeDelta (evalTree oldTree precisionFacts) (evalTree newTree precisionFacts) = some (-51) := by
  have hv : Valid precisionFacts := by unfold Valid LegalShares; decide
  have ho : oldBaseFen precisionFacts = 17 := by decide
  have hn : newBaseFen precisionFacts = -149983 := by decide
  exact ⟨hv, ho, hn, precision_17 precisionFacts hv ho (by rw [hn] <;> decide)⟩

#print axioms monthsByBirth_correct
#print axioms eligibleMonths_bounds
#print axioms deductionTree_eval
#print axioms deduction_doubles
#print axioms deduction_zero
#print axioms oldRules_eq_tree
#print axioms newRules_eq_tree
#print axioms source_formula_amounts
#print axioms tax_without_care_deduction
#print axioms compiled_eq_compact
#print axioms oldTree_eval
#print axioms newTree_eval
#print axioms sourceMask_fallback
#print axioms pairedReport_content
#print axioms simplifiedReports_content
#print axioms mainReport_source_content
#print axioms mainReport_source_holds
#print axioms mainReport_exact
#print axioms mainReport_entry_correct
#print axioms april2020_months
#print axioms april2020_half
#print axioms precision_17
#print axioms precisionFacts_result

end LawDiff.Cases.ChinaDeduction2023Exact
