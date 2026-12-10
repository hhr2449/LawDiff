import LawDiff.Core.Syntax

namespace LawDiff.Core

variable {n : Nat}

def evalExpr : Expr n → Env n → Int
  | .lit value, _ => value
  | .var index, h => h index
  | .add left right, h => evalExpr left h + evalExpr right h
  | .neg arg, h => -(evalExpr arg h)
  | .scale coefficient arg, h => coefficient * evalExpr arg h

def evalGuard : Guard n → Env n → Bool
  | .top, _ => true
  | .bot, _ => false
  | .le left right, h => decide (evalExpr left h ≤ evalExpr right h)
  | .eq left right, h => decide (evalExpr left h = evalExpr right h)
  | .not arg, h => !(evalGuard arg h)
  | .and left right, h => evalGuard left h && evalGuard right h
  | .or left right, h => evalGuard left h || evalGuard right h

def evalLeaf : SymbolicOutcome n → Env n → Outcome
  | .value amount, h => .value (evalExpr amount h)
  | .noRule, _ => .noRule
  | .conflict, _ => .conflict

def evalTree : DecisionTree n → Env n → Outcome
  | .ret leaf, h => evalLeaf leaf h
  | .ite condition onTrue onFalse, h =>
      if evalGuard condition h then evalTree onTrue h else evalTree onFalse h

end LawDiff.Core
