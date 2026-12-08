import Perko.EquilibriumExistence
import Perko.DPAlgebra
import Perko.DPAffine

namespace Perko.Homogeneous
open NormalForms
noncomputable section

theorem homogeneousPart_ne_zero (s : System) (hs : s.quadratic) : homogeneousPart s ≠ 0 := by
  intro h
  have hx := congrFun h (1,0)
  have hy := congrFun h (0,1)
  have hs' := congrFun h (1,1)
  have hxP := congrArg Prod.fst hx
  have hxQ := congrArg Prod.snd hx
  have hyP := congrArg Prod.fst hy
  have hyQ := congrArg Prod.snd hy
  have hxyP := congrArg Prod.fst hs'
  have hxyQ := congrArg Prod.snd hs'
  simp [homogeneousPart,poly] at hxP hxQ hyP hyQ hxyP hxyQ
  unfold System.quadratic Quad.hasDegreeTwo at hs
  simp [hxP,hxQ,hyP,hyQ] at hxyP hxyQ hs
  simp [hxyP,hxyQ] at hs

theorem centered_withLinear_field_eq (s : System) (z : Plane) (hz : Equilibrium s.field z) (w : Plane) :
    withLinear (s.P.shift z).x (s.P.shift z).y (s.Q.shift z).x (s.Q.shift z).y
      (homogeneousPart s) w = s.field (w+z) := by
  rw [← s.shift_field z w]
  have hP : s.P.eval z=0 := congrArg Prod.fst hz
  have hQ : s.Q.eval z=0 := congrArg Prod.snd hz
  unfold Quad.eval at hP hQ
  apply Prod.ext
  · simp [withLinear,linearPart,homogeneousPart,poly,System.field,System.shift,Quad.shift,Quad.eval]
    linear_combination -hP
  · simp [withLinear,linearPart,homogeneousPart,poly,System.field,System.shift,Quad.shift,Quad.eval]
    linear_combination -hQ

/-- Reduce a bounded quadratic field to a centered linear part plus its
unchanged homogeneous quadratic part. -/
theorem exists_centered_withLinear (s : System) (hb : ForwardBounded s.field) :
    ∃ a b d e, Nonempty (AffineTime s.field (withLinear a b d e (homogeneousPart s))) ∧
      ForwardBounded (withLinear a b d e (homogeneousPart s)) := by
  obtain ⟨z,hz⟩ := system_forwardBounded_has_equilibrium s hb
  let a := (s.P.shift z).x
  let b := (s.P.shift z).y
  let d := (s.Q.shift z).x
  let e := (s.Q.shift z).y
  let J : AffineTime s.field (withLinear a b d e (homogeneousPart s)) :=
    {A := ContinuousLinearEquiv.refl ℝ Plane
     b := -z
     r := 1
     hr := zero_lt_one
     fieldEq := fun w => by
       simp only [one_smul,ContinuousLinearEquiv.refl_apply]
       rw [centered_withLinear_field_eq s z hz]
       congr 1
       abel}
  exact ⟨a,b,d,e,⟨J⟩,J.forwardBounded_one rfl hb⟩

end
end Perko.Homogeneous
