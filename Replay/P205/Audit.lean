import Lean
import Replay.P205.Bridge

open Lean

run_elab do
  for n in [``Closure205.sameMaximum, ``Closure205.sameBall, ``Closure205.sameDensity, ``Closure205.sameFree,
      ``JustinSunPrize.JSP000205.maximum, ``Erdos232.torusCrop_unitDistanceFree,
      ``Erdos232.volumeReal_torusCrop, ``Erdos232.upperDensity_le_of_all_local_bounds,
      ``Closure205.transfer] do
    let deps ← collectAxioms n
    logInfo m!"{n}: {deps}"
    for dep in deps do
      unless [`propext, `Quot.sound, `Classical.choice].contains dep do
        throwError "{n} depends on {dep}"
