import Perko.Paper
import Perko.External
import Lean.Util.FoldConsts
import Lean.Util.CollectAxioms

/- Walk checked proof terms, including private intermediate declarations.
Only descend into a branch carrying sorryAx, so mathlib itself is not
rescanned. A detected direct sorryAx use not on this list fails the audit. -/
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  for target in #[`Perko.theorem1_1, `Perko.sharpness, `Perko.theorem6_2, `Perko.Standard.theorem6_1,
                  `Perko.NormalForms.dicksonPerko, `Perko.External.collGasullLlibre_Ci,
                  `Perko.perko_two_cycle_example] do
    unless env.contains target do throwError "missing theorem {target}"
    let mut todo := #[target]
    let mut seen : NameSet := {}
    let mut found : NameSet := {}
    while !todo.isEmpty do
      let n := todo.back!
      todo := todo.pop
      if seen.contains n then continue
      seen := seen.insert n
      unless (← collectAxioms n).contains `sorryAx do continue
      let some ci := env.find? n | throwError "cannot read proof: {n}"
      let cs := ci.getUsedConstantsAsSet
      if cs.contains `sorryAx then found := found.insert n
      for child in cs do
        if child != `sorryAx && !seen.contains child then todo := todo.push child
    let result := found.toList.toArray.qsort Name.quickLt
    IO.println s!"DIRECTLY ADMITTED LEAVES OF {target}: {result}"
    unless result.isEmpty do
      throwError "unexpected or inaccessible admission leaves for {target}: {result}"
