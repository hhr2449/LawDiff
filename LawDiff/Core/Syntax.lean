namespace LawDiff.Core

/-- An integer assignment to the fields of a model. -/
abbrev Env (n : Nat) := Fin n → Int

inductive Expr (n : Nat) where
  | lit (value : Int)
  | var (index : Fin n)
  | add (left right : Expr n)
  | neg (arg : Expr n)
  | scale (coefficient : Int) (arg : Expr n)
  deriving DecidableEq

def Expr.sub {n : Nat} (left right : Expr n) : Expr n :=
  .add left (.neg right)

inductive Guard (n : Nat) where
  | top
  | bot
  | le (left right : Expr n)
  | eq (left right : Expr n)
  | not (arg : Guard n)
  | and (left right : Guard n)
  | or (left right : Guard n)
  deriving DecidableEq

/-- A decision-tree leaf, before its amount is evaluated. -/
inductive SymbolicOutcome (n : Nat) where
  | value (amount : Expr n)
  | noRule
  | conflict
  deriving DecidableEq

/-- The observable result for one assignment of the input fields. -/
inductive Outcome where
  | value (amount : Int)
  | noRule
  | conflict
  deriving DecidableEq

inductive DecisionTree (n : Nat) where
  | ret (leaf : SymbolicOutcome n)
  | ite (condition : Guard n) (onTrue onFalse : DecisionTree n)
  deriving DecidableEq

end LawDiff.Core
