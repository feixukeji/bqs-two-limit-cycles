import Perko.DPAssembly
import Perko.CGLREZero
import Perko.CGLREClassification

namespace Perko.External
open NormalForms

/-- The limit-cycle count from Coll, Gasull and Llibre, J. Differential
Equations 67 (1987), 372–399, Theorem C(i), as used in §2.1. This proof uses
the Dickson–Perko classification and internal dynamical arguments. The
additional hyperbolicity assertion from the paper is not part of this
statement. The equilibrium bound counts distinct finite equilibria. -/
theorem collGasullLlibre_Ci (s : System) (hq : s.quadratic)
    (hb : ForwardBounded s.field) (he : OneOrTwoEquilibria s.field) :
    AtMostOne (IsLimitCycle s.field) := by
  obtain ⟨_,hforms⟩ := dicksonPerko s hq hb
  rcases hforms with ⟨p,d,e,_,_,⟨h⟩⟩ |
    ⟨p,b,e,_,_,_,⟨h⟩⟩ | ⟨p,b,d,e,c,hc,hcases,⟨h⟩⟩
  · apply h.count_le_one
    intro a _ ha _
    exact (formI_no_periodic p d e a ha.1).elim
  · apply h.count_le_one
    intro a _ ha _
    exact (formII_no_periodic p b e a ha.1).elim
  · rcases hcases with hp | ⟨rfl, rfl⟩ | ⟨rfl, hd, rfl, hE⟩
    · exact h.count_le_one (CGLRE.formIII_small_count hp hc (h.symm.atMostTwo_eq he.2))
    · apply h.count_le_one
      intro a _ ha _
      exact (formIII_p0_d0_no_cycle b e c a ha).elim
    · by_cases hz : e+c*d = 0
      · apply h.count_le_one
        intro a _ ha _
        exact (formIII_p0_shift_no_cycle d e c hz a ha).elim
      · exact h.count_le_one (CGLRE.p0_count hd (lt_of_le_of_ne hE hz))

end Perko.External
