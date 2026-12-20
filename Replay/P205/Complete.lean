import ErdosProblems.Erdos232
import Replay.P205.Audit

/-- No premises: instantiate with the periodic theorem, not the final decimal bound. -/
theorem Closure205.complete : Closure205.Conclusion :=
  Closure205.transfer (fun hS hL hfree =>
    Erdos232.torus_density_le_dualTarget hS hL hfree)

open Lean
run_elab do
  for n in [``Erdos232.torus_density_le_dualTarget, ``Erdos232.upperDensity_le_dualTarget,
      ``Erdos232.erdos_232_lebesgue_exact, ``Erdos232.erdos_232_lebesgue_quarter,
      ``Closure205.complete] do
    let deps ← collectAxioms n
    logInfo m!"{n}: {deps}"
    for dep in deps do
      unless [`propext, `Quot.sound, `Classical.choice].contains dep do
        throwError "{n} depends on {dep}"
