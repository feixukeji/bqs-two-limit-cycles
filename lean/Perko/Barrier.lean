import Perko.NormalForms
import Perko.HalfOrbits
import Perko.Dulac

namespace Perko
open Set NormalForms
/-- The crossing argument only requires a real periodic observable.
All its zeros cannot be crossed at the same nonzero velocity. -/
theorem periodic_no_hit {f : ℝ → ℝ} {T a : ℝ} (hT : 0 < T) (hper : Function.Periodic f T)
    (hf : Continuous f) (ha : a ≠ 0) (hroot : ∀ t, f t = 0 → HasDerivAt f a t) :
    ∀ t, f t ≠ 0 := by
  intro t ht
  have hlt : t < t+T := by linarith
  have hend : f (t+T) = 0 := (hper t).trans ht
  rcases lt_or_gt_of_ne ha with h | h
  · exact HalfOrbits.strictDowncross_no_two (I := univ) inferInstance hf.continuousOn
      (fun u _ hu => ⟨a,h,hroot u hu⟩) (mem_univ t) (mem_univ _) hlt ht hend
  · exact HalfOrbits.strictDowncross_no_two (I := univ) inferInstance hf.neg.continuousOn
      (Q := -f) (fun u _ hu => ⟨-a,neg_lt_zero.mpr h,
        (hroot u (by simpa using hu)).neg⟩) (mem_univ t) (mem_univ _) hlt
      (by simpa using ht) (by simpa using hend)

/-- The invariant-line case: uniqueness for the scalar homogeneous linear
ODE with a continuous time-varying coefficient, by a true integrating factor. -/
theorem homogeneous_zero {a f : ℝ → ℝ} (ha : Continuous a)
    (hf : ∀ t, HasDerivAt f (a t*f t) t) {t₀ : ℝ} (h0 : f t₀ = 0) : ∀ t, f t = 0 := by
  obtain ⟨A,_,hA⟩ := open_interval_primitive isOpen_univ convex_univ univ_nonempty ha.continuousOn
  let F (u : ℝ) := Real.exp (-A u)*f u
  have h (t : ℝ) : HasDerivAt F 0 t := by
    convert ((hA t trivial).neg.exp.mul (hf t)) using 1 <;> first | rfl | ring
  have eq := is_const_of_deriv_eq_zero (fun t => (h t).differentiableAt) (fun t => (h t).deriv)
  intro t
  have hz : F t = 0 := (eq t t₀).trans (by simp [F,h0])
  exact (mul_eq_zero.mp hz).resolve_left (Real.exp_pos _).ne'

/-- Lemma 2.1(1), orbit part, for actual nonconstant periodic solutions:
includes the invariant cases d=0, d=S and d=B, without a uniqueness admission. -/
theorem formIII_one_side {p b d e c : ℝ} {C : Set Plane} (hC : IsPeriodicOrbit (formIII p b d e c) C) :
    (∀ z ∈ C, z.2 < d) ∨ (∀ z ∈ C, d < z.2) := by
  obtain ⟨γ,T,hT,hper,sol,⟨u,hu⟩,rfl⟩ := hC
  let x := fun t => (γ t).1
  let y := fun t => (γ t).2
  let f := fun t => y t-d
  have hx (t) : HasDerivAt x (p*x t+b*y t+(y t)^2) t := (sol t).fst
  have hy (t) : HasDerivAt y ((d-y t)*x t+e*y t+c*(y t)^2) t := (sol t).snd
  have hcx : Continuous x := continuous_iff_continuousAt.mpr (fun t => (hx t).continuousAt)
  have hcy : Continuous y := continuous_iff_continuousAt.mpr (fun t => (hy t).continuousAt)
  have hc : Continuous f := hcy.sub continuous_const
  have hfp : Function.Periodic f T := fun t => by simp [f,y,hper t]
  let A (t : ℝ) := -x t+e+c*(y t+d)
  have hdf (t) : HasDerivAt f (A t*f t + d*(e+c*d)) t := by
    convert (hy t).sub_const d using 1 <;> dsimp [A,f] <;> ring
  have hno : ∀ t, f t ≠ 0 := by
    by_cases hE : d*(e+c*d) = 0
    · intro t ht
      have hA : Continuous A := (hcx.neg.add continuous_const).add (continuous_const.mul (hcy.add continuous_const))
      have hz := homogeneous_zero hA (fun a => by simpa only [hE,add_zero] using hdf a) ht
      have hyd (a) : y a = d := sub_eq_zero.mp (hz a)
      have hxx := periodic_scalar_affine_constant (a:=p) (b:=b*d+d^2) hT
        (f:=x) (fun a => congrArg Prod.fst (hper a)) (fun a => by simpa [hyd,add_assoc] using hx a)
      exact hu (Prod.ext (hxx u) ((hyd u).trans (hyd 0).symm))
    · apply periodic_no_hit hT hfp hc hE
      intro t h
      simpa [h] using hdf t
  by_cases h : y 0 < d
  · left
    rintro _ ⟨t,rfl⟩
    change y t < d
    by_contra! h'
    obtain ⟨s,hs⟩ := intermediate_value_univ 0 t hcy (show d ∈ Icc (y 0) (y t) from ⟨h.le,h'⟩)
    exact hno s (sub_eq_zero.mpr hs)
  · right
    rintro _ ⟨t,rfl⟩
    change d < y t
    by_contra! h'
    obtain ⟨s,hs⟩ := intermediate_value_univ t 0 hcy (show d ∈ Icc (y t) (y 0) from ⟨h',le_of_not_gt h⟩)
    exact hno s (sub_eq_zero.mpr hs)
end Perko
