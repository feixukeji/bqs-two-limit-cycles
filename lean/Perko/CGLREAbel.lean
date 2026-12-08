import Mathlib
import Perko.Dynamics

/-! The elementary scalar count behind CGL Theorem 8(i).
The proof avoids differentiating a return map with respect to its initial
ordinate. Four closed solutions contradict the cross-ratio law. -/
namespace Perko.CGLRE
open Set Filter
open scoped Topology
noncomputable section

def abel (A B C : ℝ → ℝ) (t p : ℝ) : ℝ :=
  A t*p^3+B t*p^2+C t*p

def divided (A B C : ℝ → ℝ) (t p q : ℝ) : ℝ :=
  A t*(p^2+p*q+q^2)+B t*(p+q)+C t

theorem abel_difference (A B C : ℝ → ℝ) (t p q : ℝ) :
    abel A B C t q-abel A B C t p = divided A B C t p q*(q-p) := by
  unfold abel divided
  ring

theorem abel_order_preserved {A B C u v : ℝ → ℝ}
    (hA : Continuous A) (hB : Continuous B) (hC : Continuous C)
    (hu : ∀ t, HasDerivAt u (abel A B C t (u t)) t)
    (hv : ∀ t, HasDerivAt v (abel A B C t (v t)) t)
    (h0 : u 0 < v 0) : ∀ t, u t < v t := by
  let G := fun t => divided A B C t (u t) (v t)
  have hg : Continuous G := by
    have h1 : Continuous u := continuous_iff_continuousAt.2 fun t => (hu t).continuousAt
    have h2 : Continuous v := continuous_iff_continuousAt.2 fun t => (hv t).continuousAt
    unfold G divided
    fun_prop
  let w := fun t => v t-u t
  have hw (t : ℝ) : HasDerivAt w (G t*w t) t := by
    have hd := (hv t).sub (hu t)
    rwa [abel_difference] at hd
  let K := fun t => Real.exp (-(∫ s in 0..t, G s))
  have hk (t : ℝ) : HasDerivAt K (-G t*K t) t := by
    have hd := (hg.integral_hasStrictDerivAt 0 t).hasDerivAt.neg.exp
    convert hd using 1
    unfold K
    simp only [Pi.neg_apply]
    ring
  have hwk (t : ℝ) : HasDerivAt (fun t => K t*w t) 0 t := by
    have hd := (hk t).mul (hw t)
    convert hd using 1 <;> ring
  have hc := is_const_of_deriv_eq_zero (fun t => (hwk t).differentiableAt) (fun t => (hwk t).deriv)
  intro t
  have ht := hc t 0
  simp only [K,intervalIntegral.integral_same,neg_zero,Real.exp_zero,one_mul] at ht
  apply sub_pos.1
  have hp : 0 < Real.exp (-(∫ s in 0..t, G s))*w t := by rw [ht]; exact sub_pos.2 h0
  exact pos_of_mul_pos_right hp (Real.exp_pos _).le

theorem abel_no_four_closed {A B C : ℝ → ℝ} {T : ℝ}
    (hT : 0 < T) (hA : Continuous A) (hB : Continuous B) (hC : Continuous C)
    (hn : ∀ t ∈ Ioo 0 T, 0 ≤ A t) (hpos : ∃ t ∈ Ioo 0 T, 0 < A t)
    (p q r s : ℝ → ℝ) (hp : ∀ t, HasDerivAt p (abel A B C t (p t)) t)
    (hq : ∀ t, HasDerivAt q (abel A B C t (q t)) t)
    (hr : ∀ t, HasDerivAt r (abel A B C t (r t)) t)
    (hs : ∀ t, HasDerivAt s (abel A B C t (s t)) t)
    (hpT : p T=p 0) (hqT : q T=q 0) (hrT : r T=r 0) (hsT : s T=s 0)
    (h1 : p 0<q 0) (h2 : q 0<r 0) (h3 : r 0<s 0) : False := by
  have h₁ := abel_order_preserved hA hB hC hp hq h1
  have h₂ := abel_order_preserved hA hB hC hq hr h2
  have h₃ := abel_order_preserved hA hB hC hr hs h3
  let L := fun t => Real.log (r t-p t)+Real.log (s t-q t)-
    Real.log (s t-p t)-Real.log (r t-q t)
  have dlog {x y : ℝ → ℝ} (hx : ∀ t, HasDerivAt x (abel A B C t (x t)) t)
      (hy : ∀ t, HasDerivAt y (abel A B C t (y t)) t)
      (hxy : ∀ t, x t<y t) (t : ℝ) :
      HasDerivAt (fun t => Real.log (y t-x t)) (divided A B C t (x t) (y t)) t := by
    have h := ((hy t).sub (hx t)).log (sub_ne_zero.2 (hxy t).ne')
    have hx := sub_ne_zero.2 (hxy t).ne'
    simp only [Pi.sub_apply] at h
    rw [abel_difference, mul_div_cancel_right₀ _ hx] at h
    exact h
  have hL (t : ℝ) : HasDerivAt L (A t*(q t-p t)*(s t-r t)) t := by
    have h := (((dlog hp hr (fun t => (h₁ t).trans (h₂ t)) t).add
      (dlog hq hs (fun t => (h₂ t).trans (h₃ t)) t)).sub
      (dlog hp hs (fun t => (h₁ t).trans ((h₂ t).trans (h₃ t))) t)).sub
      (dlog hq hr h₂ t)
    convert h using 1
    unfold divided
    ring
  have hM : MonotoneOn L (Icc 0 T) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc ..)
      (fun t _ => (hL t).continuousAt.continuousWithinAt)
      (fun t _ => (hL t).differentiableAt.differentiableWithinAt)
    intro t ht
    rw [interior_Icc] at ht
    rw [(hL t).deriv]
    exact mul_nonneg (mul_nonneg (hn t ht) (sub_pos.2 (h₁ t)).le) (sub_pos.2 (h₃ t)).le
  obtain ⟨t,ht,ht'⟩ := hpos
  have hD := mul_pos (mul_pos ht' (sub_pos.2 (h₁ t))) (sub_pos.2 (h₃ t))
  have hloc : IsLocalMax L t := (isOpen_Ioo.eventually_mem ht).mono (fun x hx => by
    by_cases h : x ≤ t
    · exact hM (Ioo_subset_Icc_self hx) (Ioo_subset_Icc_self ht) h
    · have hT' : L T = L 0 := by simp [L,hpT,hqT,hrT,hsT]
      have he := hM (Ioo_subset_Icc_self hx) ⟨hT.le,le_rfl⟩ hx.2.le
      rw [hT'] at he
      exact he.trans (hM ⟨le_rfl,hT.le⟩ (Ioo_subset_Icc_self ht) ht.1.le))
  exact hD.ne' ((hL t).deriv.symm.trans hloc.deriv_eq_zero)

set_option maxHeartbeats 2000000 in
/-- Half-turn symmetry turns any strictly negative periodic solution into a positive
solution. Together with zero, this leaves at most one negative initial value. -/
theorem abel_halfturn_negative_unique {A B C : ℝ → ℝ} {T σ : ℝ}
    (hT : 0 < T) (hA : Continuous A) (hB : Continuous B) (hC : Continuous C)
    (hn : ∀ t ∈ Ioo 0 T, 0 ≤ A t) (hpos : ∃ t ∈ Ioo 0 T, 0 < A t)
    (hAs : ∀ t, A (t+σ)=A t) (hBs : ∀ t, B (t+σ) = -B t)
    (hCs : ∀ t, C (t+σ)=C t)
    (p q : ℝ → ℝ) (hp : ∀ t, HasDerivAt p (abel A B C t (p t)) t)
    (hq : ∀ t, HasDerivAt q (abel A B C t (q t)) t)
    (hpT : Function.Periodic p T) (hqT : Function.Periodic q T)
    (hp₀ : p 0 < 0) (hq₀ : q 0 < 0) : p 0 = q 0 := by
  let z : ℝ → ℝ := fun _ => 0
  have hz (t : ℝ) : HasDerivAt z (abel A B C t (z t)) t := by
    simpa [z,abel] using hasDerivAt_const t (0 : ℝ)
  let s : ℝ → ℝ := fun t => -p (t+σ)
  have hs (t : ℝ) : HasDerivAt s (abel A B C t (s t)) t := by
    have hc : HasDerivAt (fun x : ℝ => x+σ) 1 t := (hasDerivAt_id t).add_const _
    have hcomp : HasDerivAt (fun x : ℝ => p (x+σ))
        (abel A B C (t+σ) (p (t+σ)) * 1) t :=
      HasDerivAt.comp_of_eq (h := fun x : ℝ => x+σ) t (hp (t+σ)) hc rfl
    have hd := hcomp.neg
    rw [mul_one] at hd
    convert hd using 1
    simp only [abel,s,hAs,hBs,hCs]
    ring
  have hsT : s T = s 0 := by
    have hh := hpT (σ)
    dsimp [s]
    rw [zero_add, add_comm T, hh]
  have hs₀ : 0 < s 0 := by
    have hh := abel_order_preserved hA hB hC hp hz hp₀ (σ)
    simpa [s,z] using neg_pos.mpr hh
  rcases lt_trichotomy (p 0) (q 0) with h | h | h
  · exact (abel_no_four_closed hT hA hB hC hn hpos p q z s hp hq hz hs
      (by simpa using hpT 0) (by simpa using hqT 0) rfl hsT h hq₀ hs₀).elim
  · exact h
  · exact (abel_no_four_closed hT hA hB hC hn hpos q p z s hq hp hz hs
      (by simpa using hqT 0) (by simpa using hpT 0) rfl hsT h hp₀ hs₀).elim

/-- Cherkas radial change of variables at a regular angular coordinate. -/
theorem cherkas_derivative {u f v g vd gd : ℝ} {V G R : ℝ → ℝ} {t : ℝ}
    (hV : HasDerivAt V vd t) (hG : HasDerivAt G gd t)
    (hv : V t = v) (hg : G t = g)
    (hv₀ : v ≠ 0) (hden : v+g*R t ≠ 0)
    (hR : HasDerivAt R ((u*R t+f*(R t)^2)/(v+g*R t)) t) :
    HasDerivAt (fun a => R a/(V a+G a*R a))
      (((u*g-v*f)*g/v)*(R t/(v+g*R t))^3+
        (f-gd+g*(vd-2*u)/v)*(R t/(v+g*R t))^2+
        ((u-vd)/v)*(R t/(v+g*R t))) t := by
  have hD := hV.add (hG.mul hR)
  have hDn : V t+G t*R t ≠ 0 := by simpa [hv,hg] using hden
  have h := hR.div hD hDn
  convert h using 1
  simp only [Pi.add_apply, Pi.mul_apply, hv, hg]
  field_simp
  ring

set_option maxHeartbeats 2000000 in
/-- Two periodic positive radial graphs in a regular negatively oriented polar
chart have the same initial radius under the CGL coefficient hypotheses. -/
theorem cherkas_radial_initial_unique {T σ : ℝ} (hT : 0 < T)
    (U F V G Vd Gd : ℝ → ℝ)
    (hV : ∀ t, HasDerivAt V (Vd t) t) (hG : ∀ t, HasDerivAt G (Gd t) t)
    (hv : ∀ t, V t ≠ 0)
    (hVper : Function.Periodic V T) (hGper : Function.Periodic G T)
    (hU : ∀ t, U (t+σ)=U t) (hF : ∀ t, F (t+σ) = -F t)
    (hVs : ∀ t, V (t+σ)=V t) (hGs : ∀ t, G (t+σ) = -G t)
    (hVds : ∀ t, Vd (t+σ)=Vd t) (hGds : ∀ t, Gd (t+σ) = -Gd t)
    (hcontU : Continuous U) (hcontF : Continuous F)
    (hcontVd : Continuous Vd) (hcontGd : Continuous Gd)
    (hn : ∀ t ∈ Ioo 0 T, 0 ≤ (U t*G t-V t*F t)*G t/V t)
    (hpos : ∃ t ∈ Ioo 0 T, 0 < (U t*G t-V t*F t)*G t/V t)
    (R S : ℝ → ℝ) (hRp : Function.Periodic R T) (hSp : Function.Periodic S T)
    (hRpos : 0 < R 0) (hSpos : 0 < S 0)
    (hRD : ∀ t, V t+G t*R t < 0) (hSD : ∀ t, V t+G t*S t < 0)
    (hR : ∀ t, HasDerivAt R ((U t*R t+F t*(R t)^2)/(V t+G t*R t)) t)
    (hS : ∀ t, HasDerivAt S ((U t*S t+F t*(S t)^2)/(V t+G t*S t)) t) :
    R 0 = S 0 := by
  let A := fun t => (U t*G t-V t*F t)*G t/V t
  let B := fun t => F t-Gd t+G t*(Vd t-2*U t)/V t
  let C := fun t => (U t-Vd t)/V t
  let P := fun t => R t/(V t+G t*R t)
  let Q := fun t => S t/(V t+G t*S t)
  have hcv := continuous_iff_continuousAt.mpr (fun t => (hV t).continuousAt)
  have hcg := continuous_iff_continuousAt.mpr (fun t => (hG t).continuousAt)
  have hcA : Continuous A := (((hcontU.mul hcg).sub (hcv.mul hcontF)).mul hcg).div hcv hv
  have hcB : Continuous B := (hcontF.sub hcontGd).add
    ((hcg.mul (hcontVd.sub (continuous_const.mul hcontU))).div hcv hv)
  have hcC : Continuous C := (hcontU.sub hcontVd).div hcv hv
  have hAs t : A (t+σ)=A t := by simp [A,hU,hF,hVs,hGs]; ring
  have hBs t : B (t+σ) = -B t := by simp [B,hU,hF,hVs,hGs,hVds,hGds]; ring
  have hCs t : C (t+σ)=C t := by simp [C,hU,hVs,hVds]
  have hP t : HasDerivAt P (abel A B C t (P t)) t :=
    cherkas_derivative (hV t) (hG t) rfl rfl (hv t) (hRD t).ne (hR t)
  have hQ t : HasDerivAt Q (abel A B C t (Q t)) t :=
    cherkas_derivative (hV t) (hG t) rfl rfl (hv t) (hSD t).ne (hS t)
  have hPper t : P (t+T)=P t := by simp [P,hRp t,hVper t,hGper t]
  have hQper t : Q (t+T)=Q t := by simp [Q,hSp t,hVper t,hGper t]
  have he := abel_halfturn_negative_unique hT hcA hcB hcC hn hpos hAs hBs hCs
    P Q hP hQ hPper hQper (div_neg_of_pos_of_neg hRpos (hRD 0))
    (div_neg_of_pos_of_neg hSpos (hSD 0))
  change R 0/(V 0+G 0*R 0)=S 0/(V 0+G 0*S 0) at he
  have he' := (div_eq_div_iff (hRD 0).ne (hSD 0).ne).mp he
  have hm : (R 0-S 0)*V 0=0 := by linear_combination he'
  exact sub_eq_zero.mp ((mul_eq_zero.mp hm).resolve_right (hv 0))

end
end Perko.CGLRE
