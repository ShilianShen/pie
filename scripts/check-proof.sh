#!/bin/sh
set -eu

cd "$(dirname "$0")/.."
lake build
lake env lean --stdin <<'LEAN'
import PiE
import Lean.Util.CollectAxioms

-- State the target independently of the project's definitions.
private theorem checkedPiE :
    AlgebraicIndependent ℚ (![Real.pi, Real.exp 1] : Fin 2 → ℝ) :=
  PiE.independent

run_cmd do
  unless (← Lean.getEnv).contains `PiE.independent do return
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let axioms ← Lean.collectAxioms ``checkedPiE
  for ax in axioms do
    unless allowed.contains ax do
      throwError "Unexpected axiom in the proof of π/e independence: {ax}"
LEAN
