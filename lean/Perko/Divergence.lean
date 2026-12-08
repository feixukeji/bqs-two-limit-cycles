import Perko.Dynamics

namespace Perko.Standard

noncomputable def divergence (X : Field) (z : Plane) : ℝ :=
  (fderiv ℝ X z (1,0)).1 + (fderiv ℝ X z (0,1)).2

end Perko.Standard
