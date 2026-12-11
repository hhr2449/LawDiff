import LawDiff.Diff.Report

namespace LawDiff.Diff

open LawDiff.Core

variable {n : Nat}

private def exprText (fieldName : Fin n → String) : Expr n → String
  | .lit z => toString z
  | .var i => fieldName i
  | .add x (.neg y) => s!"({exprText fieldName x} − {exprText fieldName y})"
  | .add x y => s!"({exprText fieldName x} + {exprText fieldName y})"
  | .neg x => s!"(−{exprText fieldName x})"
  | .scale c x => s!"({c} × {exprText fieldName x})"

private def guardText (fieldName : Fin n → String) : Guard n → String
  | .top => "⊤"
  | .bot => "⊥"
  | .le x y => s!"({exprText fieldName x} ≤ {exprText fieldName y})"
  | .eq x y => s!"({exprText fieldName x} = {exprText fieldName y})"
  | .not (.le x y) => s!"({exprText fieldName y} < {exprText fieldName x})"
  | .not (.eq x y) => s!"({exprText fieldName x} ≠ {exprText fieldName y})"
  | .not g => s!"(¬{guardText fieldName g})"
  | .and g k => s!"({guardText fieldName g} ∧ {guardText fieldName k})"
  | .or g k => s!"({guardText fieldName g} ∨ {guardText fieldName k})"

private def outcomeText (fieldName : Fin n → String) : SymbolicOutcome n → String
  | .value e => s!"Value({exprText fieldName e})"
  | .noRule => "NoRule"
  | .conflict => "Conflict"

def reportRowText (fieldName : Fin n → String) (q : ReportEntry n) : String :=
  let delta := match q.delta with
    | some e => exprText fieldName e
    | none => "无金额差额"
  s!"| `{guardText fieldName q.condition}` | `{outcomeText fieldName q.oldOutcome}` | `{outcomeText fieldName q.newOutcome}` | `{delta}` |"

end LawDiff.Diff
