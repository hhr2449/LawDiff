import LawDiff.Core.Eval

namespace LawDiff.Diff

open LawDiff.Core

variable {n : Nat}

structure ReportEntry (n : Nat) where
  condition : Guard n
  oldOutcome : SymbolicOutcome n
  newOutcome : SymbolicOutcome n
  delta : Option (Expr n)

abbrev Report (n : Nat) := List (ReportEntry n)

def ReportHolds (report : Report n) (h : Env n) : Prop :=
  ∃ q ∈ report, evalGuard q.condition h = true

def outcomeDelta : Outcome → Outcome → Option Int
  | .value u, .value v => some (v - u)
  | _, _ => none

end LawDiff.Diff
