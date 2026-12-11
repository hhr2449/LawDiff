import LawDiff.Evaluation.Input
import LawDiff.Law.PriorityHeadCompile

open LawDiff.Core LawDiff.Diff LawDiff.Law LawDiff.Evaluation
open Lean (Json ToJson toJson)

namespace EvaluationRunner

inductive Method where
  | b0 | b1 | bp | mask
  deriving DecidableEq

structure Prepared (n : Nat) where
  old : DecisionTree n
  new : DecisionTree n
  restriction : Option (Guard n) := none
  oldCompiled : Option (List (Rule n)) := none
  newCompiled : Option (List (Rule n)) := none
  bpFlags : Option (Bool × Bool) := none

private def compilePair (old new : List (Rule n)) (g : Option (Guard n)) : Prepared n :=
  { old := compileRules old, new := compileRules new, restriction := g,
    oldCompiled := some old, newCompiled := some new }

private def prepare (method : Method) (old new : List (Rule n)) : Prepared n :=
  match method with
  | .mask => withMaskInputs compilePair old new
  | .bp =>
    let (a, passedA) := compilePriorityHeadWithFlag old
    let (b, passedB) := compilePriorityHeadWithFlag new
    { old := a, new := b, bpFlags := some (passedA, passedB),
      oldCompiled := some (if passedA then old.tail else old),
      newCompiled := some (if passedB then new.tail else new) }
  | .b0 | .b1 => compilePair old new none

private def generate (method : Method) (p : Prepared n) : Report n × Option PairStats :=
  match method with
  | .b0 => (rawDiff p.old p.new, none)
  | _ =>
    let pair := pairedDiffWithStats p.old p.new
    (pair.report, some pair.stats)

private def restrictIfNeeded (p : Prepared n) (raw : Report n) : Report n :=
  match p.restriction with
  | some g => restrictReport g raw
  | none => raw

private def leaves : DecisionTree n → Nat
  | .ret _ => 1
  | .ite _ yes no => leaves yes + leaves no

private def atoms : Guard n → Nat
  | .top | .bot => 0
  | .le _ _ | .eq _ _ => 1
  | .not g => atoms g
  | .and a b | .or a b => atoms a + atoms b

private def atomCount (r : Report n) : Nat :=
  r.foldl (fun acc q => acc + atoms q.condition) 0

private def statsJson (s : PairStats) : Json := Json.mkObj [
  ("visitedPairs", toJson s.visitedPairs), ("equalSubtrees", toJson s.equalSubtrees),
  ("sharedGuards", toJson s.sharedGuards), ("emittedEntries", toJson s.emittedEntries)]

-- Keep the application inside an IO call between the two clock reads.
@[noinline] private def applyNow (f : α → β) (x : α) : IO β := pure (f x)

@[noinline] private def timed (f : α → β) (x : α) : IO (β × Nat) := do
  let before ← IO.monoNanosNow
  let result ← applyNow f x
  let after ← IO.monoNanosNow
  return (result, after - before)

-- Checkpoints survive timeouts. Keep formatting, scans and stderr I/O out of timing.
@[noinline] private def checkpoint (message : Unit → String) : IO Unit := do
  let stream ← IO.getStderr
  stream.putStrLn (message ())
  stream.flush

private def run (id methodName : String) (method : Method) (input : Input n) : IO Json := do
  let begin ← IO.monoNanosNow
  let (p, compileNs) ← match input with
    | .rules old new => do
      let (p, ns) ← timed (prepare method old) new
      pure (p, some ns)
    | .trees old new =>
      if method == .b0 || method == .b1 then
        pure ({old, new}, none)
      else throw (IO.userError "compact fixtures accept B0 or B1")
  let beforeTrace ← IO.monoNanosNow
  checkpoint fun _ => s!"trees ready; compile_ns={compileNs}; start traversal"
  let afterTrace ← IO.monoNanosNow
  let ((generated, stats), traversalNs) ← timed (generate method) p
  let beforeRawTrace ← IO.monoNanosNow
  checkpoint fun _ => s!"traversal complete; entries={generated.length}; stats={repr stats}; traversal_ns={traversalNs}"
  let afterRawTrace ← IO.monoNanosNow
  let (raw, restrictionNs) ←
    if p.restriction.isSome then do
      let (raw, ns) ← timed (restrictIfNeeded p) generated
      pure (raw, some ns)
    else pure (generated, none)
  let beforeSimplifyTrace ← IO.monoNanosNow
  checkpoint fun _ => s!"raw report ready; restriction_ns={restrictionNs}; start simplification"
  let afterSimplifyTrace ← IO.monoNanosNow
  let (reduced, simplifyNs) ← timed simplifyReport raw
  let endTime ← IO.monoNanosNow
  let paused := (afterTrace - beforeTrace) + (afterRawTrace - beforeRawTrace) +
    (afterSimplifyTrace - beforeSimplifyTrace)
  checkpoint fun _ => s!"simplification complete; entries={reduced.length}; simplify_ns={simplifyNs}"

  let oldLeaves := leaves p.old
  let newLeaves := leaves p.new
  let maskMode := if method == .mask then
    some (if p.restriction.isSome then "eliminated" else "fallback") else none
  return Json.mkObj [
    ("input", toJson id), ("method", toJson methodName),
    ("compile_ns", toJson compileNs), ("traversal_ns", toJson traversalNs),
    ("restrict_ns", toJson restrictionNs), ("diff_ns", toJson (traversalNs + restrictionNs.getD 0)),
    ("simplify_ns", toJson simplifyNs), ("end_to_end_ns", toJson (endTime - begin - paused)),
    ("old_compileRules_count", toJson (p.oldCompiled.map List.length)),
    ("new_compileRules_count", toJson (p.newCompiled.map List.length)),
    ("bp_passed", toJson p.bpFlags), ("mask_mode", toJson maskMode),
    ("old_branches", toJson (oldLeaves - 1)), ("old_leaves", toJson oldLeaves),
    ("new_branches", toJson (newLeaves - 1)), ("new_leaves", toJson newLeaves),
    ("possible_path_pairs", toJson (oldLeaves * newLeaves)),
    ("b0_generated_pairs", toJson (if method == .b0 then some raw.length else none)),
    ("pair_stats", toJson (stats.map statsJson)), ("raw_entries", toJson raw.length),
    ("simplified_entries", toJson reduced.length), ("raw_atoms", toJson (atomCount raw)),
    ("simplified_atoms", toJson (atomCount reduced))]

def runFixture (n : Nat) (id methodName : String) (method : Method) : IO Unit := do
  let json ← IO.ofExcept (Json.parse (← IO.FS.readFile (fixturePath id)))
  let input : Input n ← IO.ofExcept (Lean.fromJson? json)
  let result ← run id methodName method input
  IO.println result.compress

end EvaluationRunner

def main (args : List String) : IO Unit := do
  let [id, name] := args | throw (IO.userError "usage: lawdiff-eval INPUT METHOD")
  let method : EvaluationRunner.Method ← match name with
    | "B0" => pure .b0 | "B1" => pure .b1 | "Bp" => pure .bp | "M" => pure .mask
    | _ => throw (IO.userError s!"unknown method: {name}")
  match id with
  | "benefit-head" | "benefit-head-change" | "iit2018-two-bands" | "iit2018-compact" =>
    EvaluationRunner.runFixture 4 id name method
  | "care-date-compact" => EvaluationRunner.runFixture 5 id name method
  | _ => throw (IO.userError s!"unknown input: {id}")
