import Perko.CGLREAngular
import Perko.TimeChange
import Mathlib.Algebra.QuadraticDiscriminant

namespace Perko.CGLRE
open Set Perko.NormalForms Perko.TimeChange

private theorem eigenline_avoided {p b d e c m T : ℝ} {γ : ℝ → Plane}
    (hpoly : d*m*m+(e-p)*m+(-b)=0) (hc : c^2 < 4)
    (hT : 0 < T) (hper : Function.Periodic γ T)
    (hsol : Solves (formIII p b d e c) γ)
    (hn : ∀ t, γ t ≠ 0) :
    ∀ t, (γ t).1-m*(γ t).2 ≠ 0 := by
  let W := fun t => (γ t).1-m*(γ t).2
  let D := fun t => (formIII p b d e c (γ t)).1-m*(formIII p b d e c (γ t)).2
  have hgc : Continuous γ := (show Differentiable ℝ γ from fun t =>
    (hsol t).differentiableAt).continuous
  have hD : Continuous D := by unfold D formIII; fun_prop
  have hW t : HasDerivAt W (D t) t := by
    have hX : HasDerivAt (fun t => (γ t).1) (formIII p b d e c (γ t)).1 t := by
      simpa using (hsol t).hasFDerivAt.fst.hasDerivAt
    have hY : HasDerivAt (fun t => (γ t).2) (formIII p b d e c (γ t)).2 t := by
      simpa using (hsol t).hasFDerivAt.snd.hasDerivAt
    exact hX.sub (hY.const_mul m)
  have hWP : Function.Periodic W T := fun t => by simp [W,hper t]
  apply periodic_no_zero_of_pos_derivative hT hWP hD hW
  intro t ht
  have hxy : (γ t).1=m*(γ t).2 := sub_eq_zero.mp ht
  have hy : (γ t).2 ≠ 0 := by
    intro hy
    exact hn t (Prod.ext (by simp [hxy,hy]) hy)
  have hcoef : 0 < m^2+(-c)*m+1 := by
    simpa only [one_mul,mul_one,one_pow] using
      quadratic_pos (a:=1) (b:=-c) (c:=1) (x:=m) (y:=1) (by norm_num)
        (by nlinarith) (Or.inr one_ne_zero)
  have heq : D t=(m^2+(-c)*m+1)*(γ t).2^2 := by
    unfold D formIII
    simp only
    rw [hxy]
    linear_combination -(γ t).2*hpoly
  rw [heq]
  exact mul_pos hcoef (sq_pos_of_ne_zero hy)

/-- Real eigenvalues and nonpositive equilibrium discriminant leave no periodic
orbits. The proof uses periodic one-way crossing barriers at every eigenline
and the fixed sign of the angular derivative between those lines. -/
theorem formIII_real_eig_no_periodic {p b d e c : ℝ}
    (hp : p < 0) (hd : d ≠ 0) (hc : |c| < 2)
    (hF : 0 ≤ (e-p)^2+4*b*d)
    (hΔ : (b-d+p*c)^2-4*(p*e-d*b) ≤ 0)
    (C : Set Plane) : ¬ IsPeriodicOrbit (formIII p b d e c) C := by
  intro hC
  have hc' : c^2 < 4 := by
    obtain ⟨ha,hb⟩ := abs_lt.mp hc
    nlinarith [mul_pos (show 0 < 2+c by linarith) (show 0 < 2-c by linarith)]
  have hreg : ContDiff ℝ 1 (formIII p b d e c) := by unfold formIII; fun_prop
  have havoid := periodic_avoids_zero hreg hC
  obtain ⟨γ,T,hT,hP,hsol,_,hCr⟩ := hC
  have hγavoid t : formIII p b d e c (γ t) ≠ 0 :=
    havoid (γ t) (hCr ▸ mem_range_self t)
  have hn (t : ℝ) : γ t ≠ 0 := fun h => hγavoid t (by simp [h,formIII])
  have hA (t : ℝ) : formIIILinearAngular p b d e (γ t) ≠ 0 := by
    intro ht
    have hy : (γ t).2 ≠ 0 := by
      intro hz
      have hx : (γ t).1 ≠ 0 := fun hx => hn t (Prod.ext hx hz)
      unfold formIIILinearAngular at ht
      simp only [hz,zero_mul,mul_zero,add_zero,sub_zero] at ht
      exact (mul_ne_zero hx (mul_ne_zero hd hx)) ht
    let m := (γ t).1/(γ t).2
    have hxy : (γ t).1=m*(γ t).2 := by
      dsimp [m]
      rw [div_mul_cancel₀ _ hy]
    have hmul : (d*m*m+(e-p)*m+(-b))*(γ t).2^2=0 := by
      unfold formIIILinearAngular at ht
      rw [hxy] at ht
      linear_combination ht
    have hm : d*m*m+(e-p)*m+(-b)=0 :=
      (mul_eq_zero.mp hmul).resolve_right (pow_ne_zero _ hy)
    exact eigenline_avoided hm hc' hT hP hsol hn t (sub_eq_zero.mpr hxy)
  have hH := formIII_angular_nonzero_of_linear_angular_nonzero hp hc' hΔ hT hP hsol hγavoid hA
  obtain ⟨m,hm⟩ : ∃ m : ℝ, d*m*m+(e-p)*m+(-b)=0 := by
    have hdisc : ∃ s, discrim d (e-p) (-b) = s*s := by
      refine ⟨Real.sqrt ((e-p)^2+4*b*d),?_⟩
      rw [← pow_two,Real.sq_sqrt hF]
      unfold discrim
      ring
    simpa only [mul_assoc] using exists_quadratic_eq_zero hd hdisc
  let W := fun t => (γ t).1-m*(γ t).2
  have hWn : ∀ t, W t ≠ 0 := eigenline_avoided hm hc' hT hP hsol hn
  let Z := fun t => (γ t).2/W t
  let D := fun t => formIIIAngular p b d e c (γ t)/(W t)^2
  have hd (t : ℝ) : HasDerivAt Z (D t) t := by
    have hX : HasDerivAt (fun t => (γ t).1) (formIII p b d e c (γ t)).1 t := by
      simpa using (hsol t).hasFDerivAt.fst.hasDerivAt
    have hY : HasDerivAt (fun t => (γ t).2) (formIII p b d e c (γ t)).2 t := by
      simpa using (hsol t).hasFDerivAt.snd.hasDerivAt
    have hW := hX.sub (hY.const_mul m)
    have hf := hY.div hW (hWn t)
    convert hf using 1
    simp only [D,W,formIIIAngular,Pi.sub_apply]
    ring
  have hper : Function.Periodic Z T := fun t => by simp [Z,W,hP t]
  have h0 : Z T = Z 0 := by simpa using hper 0
  obtain ⟨t,ht,hz⟩ := exists_deriv_eq_zero hT
    (fun t _ => (hd t).continuousAt.continuousWithinAt) h0.symm
  rw [(hd t).deriv] at hz
  exact (div_ne_zero (hH t) (pow_ne_zero _ (hWn t))) hz

end Perko.CGLRE
