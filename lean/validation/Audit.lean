import Perko
import Lean.Util.CollectAxioms

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let std := #[`propext, `Classical.choice, `Quot.sound]
  let mut names : Array Name := #[]
  for (n,ci) in env.constants do
    if (`Perko).isPrefixOf n && ci matches .thmInfo _ then names := names.push n
  names := names.qsort Name.quickLt
  for n in names do
    let xs ← collectAxioms n
    let extra := xs.filter (fun x => !std.contains x)
    unless extra.isEmpty do throwError "unexpected axioms for {n}: {extra}"
  IO.println s!"AUDIT public Perko theorems={names.size}; depend on sorryAx=0; no other nonstandard axioms"
  for n in #[`Perko.theorem1_1, `Perko.sharpness, `Perko.Standard.theorem6_1,
             `Perko.NormalForms.dicksonPerko, `Perko.External.collGasullLlibre_Ci,
             `Perko.Standard.Setup.atMostOne_of_negative_divergence, `Perko.perko_two_cycle_example, `Perko.theorem6_2, `Perko.Standard.canonicalWitnessSupply, `Perko.lemma3_1, `Perko.Geometry.noPeriodicUpperLogNonposTrace,
             `Perko.Standard.noPeriodic_standard_largeB, `Perko.QuadraticModel.fit_existsUnique,
             `Perko.QuadraticModel.coefficient_deriv_neg, `Perko.Standard.normalized_atMostTwo_of_arches] do
    let xs ← collectAxioms n
    if !(env.contains n) || xs.contains `sorryAx then throwError "missing or admitted certificate: {n}"
    IO.println s!"CHECKED {n}: {xs}"
#check Perko.theorem1_1
#check Perko.limitCycles_encard_le_two
#check Perko.Standard.theorem6_1
#check Perko.theorem6_2
#check Perko.sharpness
#print Perko.PerkoConjecture
#print axioms Perko.theorem1_1
#print axioms Perko.limitCycles_encard_le_two
#print axioms Perko.theorem6_2
#print axioms Perko.Standard.actual_smallB_axis_order
#print axioms Perko.sharpness
