import Lean.Data.Json
import LawDiff.Law.Rules

namespace LawDiff.Evaluation

open Lean (ToJson FromJson)
open LawDiff.Core LawDiff.Law

-- Only the evaluation interchange needs codecs. The case modules are loaded
-- by the fixture writer, never by a timed worker.
local instance : ToJson (Fin n) := ⟨fun i => Lean.toJson i.val⟩
local instance : FromJson (Fin n) where
  fromJson? j := do
    let i : Nat ← Lean.fromJson? j
    if h : i < n then return ⟨i, h⟩
    else throw s!"variable index {i} outside Env {n}"

deriving instance ToJson, FromJson for Expr
deriving instance ToJson, FromJson for Guard
deriving instance ToJson, FromJson for SymbolicOutcome
deriving instance ToJson, FromJson for DecisionTree
deriving instance ToJson, FromJson for TimeField
deriving instance ToJson, FromJson for RuleSource
deriving instance ToJson, FromJson for Rule

inductive Input (n : Nat) where
  | rules (old new : List (Rule n))
  | trees (old new : DecisionTree n)
  deriving ToJson, FromJson

def fixturePath (id : String) : System.FilePath :=
  System.FilePath.mk ".lake/evaluation-inputs" / (id ++ ".json")

end LawDiff.Evaluation
