import Perko.DPProgress

namespace Perko.NormalForms

open Set
noncomputable section

def formC (p b d e : ℝ) : Field :=
  fun z => (p*z.1+b*z.2+z.1*z.2+z.2^2,d*z.1+e*z.2+z.2^2)

/-- Dickson–Perko Type C cannot be forward bounded for any linear part.
The parabolic region 0 ≤ x ≤ k y², y ≥ M traps an actual forward
trajectory and gives y′ ≥ 1. -/
theorem typeC_not_forwardBounded (p b d e : ℝ) : ¬ForwardBounded (formC p b d e) := by
  let k := 1/(4*(|d|+1))
  have hk : 0 < k := by dsimp [k]; positivity
  have hdk : |d| *k ≤ 1/4 := by
    dsimp [k]
    rw [mul_one_div]
    apply (div_le_iff₀ (by positivity : 0 < 4*(|d|+1))).2
    linarith
  let X := formC p b d e
  let C := |1+p*k-2*k*e|+|b|
  have hC : 0 ≤ C := by dsimp [C]; positivity
  let M := 2+2*(|e|+|b|+1)+2*C/k
  have hM : 1 < M := by dsimp [M]; linarith [div_nonneg (show 0 ≤ 2*C by positivity) hk.le,abs_nonneg b,abs_nonneg e]
  have hM₁ : 2*(|e|+1) ≤ M := by dsimp [M]; linarith [div_nonneg (show 0 ≤ 2*C by positivity) hk.le,abs_nonneg b]
  have hM₂ : |b|<M := by dsimp [M]; linarith [div_nonneg (show 0 ≤ 2*C by positivity) hk.le,abs_nonneg b,abs_nonneg e]
  have hM₃ : 2*C/k < M := by dsimp [M]; linarith [abs_nonneg b,abs_nonneg e]
  let f : Fin 3 → Plane → ℝ := ![fun z => M-z.2,fun z => -z.1,fun z => z.1-k*z.2^2]
  let D : Fin 3 → Plane → ℝ := ![fun z => -(X z).2,fun z => -(X z).1,fun z => (X z).1-2*k*z.2*(X z).2]
  let y₀ := M+1
  let z : Plane := (k*y₀^2/2,y₀)
  have hy₀ : 0 < y₀ := by dsimp [y₀]; linarith
  have lower {z : Plane} (hy : M ≤ z.2) (hx : 0 ≤ z.1) (hxy : z.1 ≤ k*z.2^2) :
      1 ≤ (X z).2 := by
    have hY : 0 < z.2 := (show 0 < M by linarith).trans_le hy
    have hb := (neg_le_neg (mul_le_mul_of_nonneg_left hxy (abs_nonneg d))).trans
      (by simpa only [neg_mul] using mul_le_mul_of_nonneg_right (neg_abs_le d) hx)
    have he := mul_le_mul_of_nonneg_right (neg_abs_le e) hY.le
    have hd := mul_le_mul_of_nonneg_right hdk (sq_nonneg z.2)
    have hY₂ : 1 ≤ z.2*(z.2/2-|e|) := by
      have h₁ : 1 ≤ z.2 := by linarith
      have h₂ : 1 ≤ z.2/2-|e| := by linarith
      exact one_le_mul_of_one_le_of_one_le h₁ h₂
    change 1 ≤ d*z.1+e*z.2+z.2^2
    nlinarith only [hb,he,hd,hY₂,sq_nonneg z.2]
  apply dp_progress_excludes_forwardBounded (X:=X) f D true zero_lt_one
    (fun i => by fin_cases i <;> dsimp [f] <;> fun_prop)
    (fun i γ t H => by
      have hx : HasDerivAt (fun t => (γ t).1) (X (γ t)).1 t := H.fst
      have hy : HasDerivAt (fun t => (γ t).2) (X (γ t)).2 t := H.snd
      fin_cases i
      · exact hy.const_sub M
      · exact hx.neg
      · convert hx.sub ((hy.pow 2).const_mul k) using 1
        · rfl
        · change (X (γ t)).1-2*k*(γ t).2*(X (γ t)).2 =
            (X (γ t)).1-k*(↑(2:ℕ)*(γ t).2^(2-1:ℕ)*(X (γ t)).2)
          push_cast
          norm_num
          ring)
    (z:=z) ?_ ?_ ?_
  · intro i
    have hh : 0 < k*y₀^2 := mul_pos hk (sq_pos_of_pos hy₀)
    fin_cases i <;> dsimp [f,z,y₀] at * <;> linarith only [hh]
  · intro w hw i hi
    have hy : M ≤ w.2 := sub_nonpos.mp (hw 0)
    have hx : 0 ≤ w.1 := neg_nonpos.mp (hw 1)
    have hxy : w.1 ≤ k*w.2^2 := sub_nonpos.mp (hw 2)
    have hy0 : 0 < w.2 := (show 0 < M by linarith).trans_le hy
    have hy1 : 1 ≤ w.2 := hM.le.trans hy
    fin_cases i
    · exact neg_neg_of_pos (zero_lt_one.trans_le (lower hy hx hxy))
    · have he : w.1=0 := neg_eq_zero.mp hi
      change -(X w).1 < 0
      dsimp [X,formC]
      rw [he]
      have hp : 0 < b+w.2 := by linarith [neg_abs_le b]
      nlinarith only [mul_pos hy0 hp]
    · have he : w.1=k*w.2^2 := sub_eq_zero.mp hi
      have h_1 : 0 ≤ 2*C/k := div_nonneg (by positivity) hk.le
      have hR : 2*C < k*w.2 := by
        have hh := (div_lt_iff₀ hk).mp (hM₃.trans_le hy)
        simpa only [mul_comm] using hh
      have hY := mul_pos (show 0 < k*w.2/2-C by linarith) (sq_pos_of_pos hy0)
      have hdk₀ := (mul_le_mul_of_nonneg_right (neg_abs_le d) hk.le)
      have hK : -k-2*d*k^2 ≤ -k/2 := by
        have ht := mul_le_mul_of_nonneg_right hdk₀ hk.le
        have hv := mul_le_mul_of_nonneg_right hdk hk.le
        nlinarith only [ht,hv]
      have hK' := mul_le_mul_of_nonneg_right hK (pow_nonneg hy0.le 3)
      have hC1 := mul_le_mul_of_nonneg_right (le_abs_self (1+p*k-2*k*e)) (sq_nonneg w.2)
      have hC2 := mul_le_mul_of_nonneg_right (le_abs_self b) hy0.le
      have hC3 := mul_le_mul_of_nonneg_left (show w.2 ≤ w.2^2 by nlinarith only [mul_nonneg hy0.le (sub_nonneg.mpr hy1)]) (abs_nonneg b)
      change (X w).1-2*k*w.2*(X w).2 < 0
      dsimp [X,formC]
      rw [he]
      dsimp [C] at hY
      nlinarith only [hK',hC1,hC2,hC3,hY]
  · intro w hw
    exact lower (sub_nonpos.mp (hw 0)) (neg_nonpos.mp (hw 1)) (sub_nonpos.mp (hw 2))

end
end Perko.NormalForms
