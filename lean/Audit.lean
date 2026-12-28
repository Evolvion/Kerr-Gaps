import Lean
import KerrGaps

/-!
Run after compiling the library. Inspect all imported declarations from
this project's modules. The proof files themselves contain no metaprograms.
-/

open Lean

run_cmd do
  let env ← getEnv
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut modules : Nat := 0
  let mut count : Nat := 0
  let mut used : Array Name := #[]
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if (`KerrGaps).isPrefixOf mod then
      if mod != `KerrGaps then modules := modules + 1
      for info in data.constants do
        if let .axiomInfo _ := info then
          throwError "Unexpected axiom {info.name}"
        if info.isTheorem then
          count := count + 1
          let axioms ← collectAxioms info.name
          for dep in axioms do
            unless allowed.contains dep do
              throwError "Unexpected dependency of {info.name} on {dep}"
            unless used.contains dep do used := used.push dep
  if count == 0 || modules == 0 then throwError "No KerrGaps theorems found"
  logInfo m!"Audited {modules} modules, {count} theorem declarations including generated lemmas. Axioms {used}."
