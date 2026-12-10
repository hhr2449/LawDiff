import LawDiff.Diff.Report

namespace LawDiff.Cases.TransitionalBenefit

open LawDiff.Core LawDiff.Diff

private def fieldName : Fin 4 → String
  | 0 => "y"
  | 1 => "p"
  | 2 => "a"
  | 3 => "t"

private def exprText : Expr 4 → String
  | .lit z => toString z
  | .var i => fieldName i
  | .add x (.neg y) => s!"({exprText x} − {exprText y})"
  | .add x y => s!"({exprText x} + {exprText y})"
  | .neg x => s!"(−{exprText x})"
  | .scale c x => s!"({c} × {exprText x})"

private def guardText : Guard 4 → String
  | .top => "⊤"
  | .bot => "⊥"
  | .le x y => s!"({exprText x} ≤ {exprText y})"
  | .eq x y => s!"({exprText x} = {exprText y})"
  | .not (.le x y) => s!"({exprText y} < {exprText x})"
  | .not (.eq x y) => s!"({exprText x} ≠ {exprText y})"
  | .not g => s!"(¬{guardText g})"
  | .and g k => s!"({guardText g} ∧ {guardText k})"
  | .or g k => s!"({guardText g} ∨ {guardText k})"

private def outcomeText : SymbolicOutcome 4 → String
  | .value e => s!"Value({exprText e})"
  | .noRule => "NoRule"
  | .conflict => "Conflict"

def rowText (q : ReportEntry 4) : String :=
  let delta := match q.delta with
    | some e => exprText e
    | none => "无金额差额"
  s!"| `{guardText q.condition}` | `{outcomeText q.oldOutcome}` | `{outcomeText q.newOutcome}` | `{delta}` |"

end LawDiff.Cases.TransitionalBenefit
