import LawDiff.Core.Eval

namespace LawDiff.Law

open LawDiff.Core

structure TimeField (n : Nat) where
  index : Fin n
  role : String

structure RuleSource (n : Nat) where
  document : String
  location : String
  timeFields : List (TimeField n)
  priorityBasis : String

structure Rule (n : Nat) where
  id : String
  condition : Guard n
  priority : Nat
  outcome : SymbolicOutcome n
  source : RuleSource n

variable {n : Nat}

def applicable (rules : List (Rule n)) (h : Env n) : List (Rule n) :=
  rules.filter fun r => evalGuard r.condition h

/-- Larger priorities take precedence. Filtering an empty selection gives no winners. -/
def topRules (selected : List (Rule n)) : List (Rule n) :=
  let highest := selected.foldl (fun acc r => max acc r.priority) 0
  selected.filter fun r => r.priority == highest

def evalConsensus (leaves : List (SymbolicOutcome n)) (h : Env n) : Outcome :=
  match leaves with
  | [] => .noRule
  | first :: rest =>
      let reference := evalLeaf first h
      if rest.all (fun o => decide (reference = evalLeaf o h)) then reference else .conflict

def evalSelected (selected : List (Rule n)) (h : Env n) : Outcome :=
  evalConsensus ((topRules selected).map Rule.outcome) h

def evalRules (rules : List (Rule n)) (h : Env n) : Outcome :=
  evalSelected (applicable rules h) h

end LawDiff.Law
