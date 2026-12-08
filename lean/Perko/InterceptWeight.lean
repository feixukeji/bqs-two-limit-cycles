import Perko.LargeB
import Perko.PotentialProfiles

/-! W1, §6.2: strict logarithmic derivative of S(z) H₀(z), proved
without differentiating an integral in a parameter. -/
namespace Perko.Intercept
open Set Filter MeasureTheory Perko.Standard Perko.Residues
open scoped Topology Interval
noncomputable section
def weight (s j z : ℝ) := (z-s)*(z+j)/z^2
def seg (t z : ℝ) := 1+(z-1)*t
def H0 (s j z : ℝ) := ∫ t in (0 : ℝ)..1, t*weight s j (seg t z)
def S (s j z : ℝ) := (z-s)*(z+j)

theorem seg_inside {s z t : ℝ} (hs : s < 1) (hz : s < z) (ht : t ∈ Icc 0 1) :
    s < seg t z := by
  have h := min_le_left 1 z
  have h' := min_le_right 1 z
  have := mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr ht.2)
  have := mul_nonneg (sub_nonneg.mpr h') ht.1
  have hm := lt_min hs hz
  unfold seg; nlinarith

theorem h0_identity {s j z : ℝ} (hs : 0 < s) (hs1 : s < 1) (hz : s < z) :
    potentialV s j z = (z-1)^2*H0 s j z := by
  let G := g s j
  have hFTC : ∫ x in (1 : ℝ)..z, G x = potentialV s j z - potentialV s j 1 := by
    have hseg := (ordConnected_Ioi : OrdConnected (Ioi s)).uIcc_subset hs1 hz
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    · intro x hx; exact potentialV_deriv (hs.trans (hseg hx))
    · apply ContinuousOn.intervalIntegrable
      intro x hx
      have h := hs.trans (hseg hx)
      unfold G g; fun_prop (disch := positivity)
  have hsub := intervalIntegral.smul_integral_comp_add_mul (a:=0) (b:=1) G (z-1) 1
  simp only [mul_zero, add_zero,mul_one,smul_eq_mul] at hsub
  have hid (t : ℝ) : G (seg t z) = (z-1)*(t*weight s j (seg t z)) := by
    unfold G g weight seg; ring
  rw [show 1+(z-1)=z by ring] at hsub
  change (z-1)*(∫ t in (0:ℝ)..1, G (seg t z)) = ∫ t in (1:ℝ)..z, G t at hsub
  simp_rw [hid] at hsub
  rw [intervalIntegral.integral_const_mul] at hsub
  have hf : potentialV s j 1 = 0 := by simp [potentialV]
  rw [hf, sub_zero] at hFTC
  rw [← hFTC, ← hsub]; unfold H0; ring

/-- Since z/(1+(z−1)t) and v w(v)=(1−s/v)(v+j) both increase,
z H₀(z) is nondecreasing, even across z=1. -/
theorem zH_mono {s j : ℝ} (hs : 0 < s) (hs1 : s < 1) (hj : 0 < j) :
    MonotoneOn (fun z => z*H0 s j z) (Ioi s) := by
  intro x hx y hy hxy
  change s < x at hx; change s < y at hy
  have H (z : ℝ) (hz : s < z) : IntervalIntegrable (fun t => z*(t*weight s j (seg t z))) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le (by norm_num)]
    intro t ht
    have hn := (hs.trans (seg_inside hs1 hz ht)).ne'
    dsimp [seg] at hn
    unfold weight seg
    fun_prop (disch := first | positivity | exact hn)
  change x*H0 s j x ≤ y*H0 s j y
  unfold H0
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on (by norm_num) (H x hx) (H y hy)
  intro t ht
  let L := seg t x
  let R := seg t y
  have hsL : s < L := seg_inside hs1 hx ht
  have hsR : s < R := seg_inside hs1 hy ht
  have hl := hs.trans hsL; have hr := hs.trans hsR
  have hlr : L ≤ R := by dsimp [L,R,seg]; nlinarith [mul_nonneg (sub_nonneg.mpr hxy) ht.1]
  have hrat : x/L ≤ y/R := (div_le_div_iff₀ hl hr).2 (by
    dsimp [L,R,seg]; nlinarith [mul_nonneg (sub_nonneg.mpr hxy) (sub_nonneg.mpr ht.2)])
  have hw : (1-s/L)*(L+j) ≤ (1-s/R)*(R+j) := by
    apply mul_le_mul
    · linarith [div_le_div_of_nonneg_left hs.le hl hlr]
    · linarith
    · linarith
    · linarith [(div_lt_one hr).mpr hsR]
  have ha : 0 ≤ (1-s/L)*(L+j) := mul_nonneg (by linarith [(div_lt_one hl).mpr hsL]) (by linarith)
  have hprod := mul_le_mul hrat hw ha (div_nonneg (hs.trans hy).le hr.le)
  apply le_trans (b := t*(x/L*((1-s/L)*(L+j))))
  · apply le_of_eq; change x*(t*weight s j L) = _; unfold weight; field_simp
  apply le_trans (mul_le_mul_of_nonneg_left hprod ht.1)
  apply le_of_eq; change _ = y*(t*weight s j R); unfold weight; field_simp

theorem h0_pos {s j z : ℝ} (hs : 0 < s) (hs1 : s < 1) (hj : 0 < j) (hz : s < z)
    (hne : z ≠ 1) : 0 < H0 s j z := by
  have hV : 0 < potentialV s j z := by
    have S := normalized_setup (k:=0) (η:=0) (ξ:=0) hs hs1 hj false
    exact S.potential_pos hz hne
  have he := h0_identity (j:=j) hs hs1 hz
  exact pos_of_mul_pos_right (he ▸ hV) (sq_nonneg _)

theorem h0_deriv {s j z : ℝ} (hs : 0 < s) (hs1 : s < 1) (hz : s < z) (hn : z ≠ 1) :
    HasDerivAt (H0 s j)
      ((g s j z*(z-1)^2-potentialV s j z*(2*(z-1)))/(z-1)^4) z := by
  have h := (potentialV_deriv (s:=s) (j:=j) (hs.trans hz)).div
    (((hasDerivAt_id z).sub_const 1).pow 2) (pow_ne_zero _ (sub_ne_zero.mpr hn))
  have he : (H0 s j) =ᶠ[𝓝 z] (fun x => potentialV s j x / (x-1)^2) := by
    filter_upwards [Ioi_mem_nhds hz,continuousAt_id.eventually_ne hn] with x hx hx₁
    rw [h0_identity hs hs1 hx]
    have hx1 : x ≠ 1 := hx₁
    exact ((eq_div_iff (pow_ne_zero 2 (sub_ne_zero.mpr hx1))).2 (by ring))
  apply HasDerivAt.congr_of_eventuallyEq _ he
  convert h using 1
  · rfl
  · dsimp; ring

/-- ℓ_V = (log(S_z H₀))' is strictly positive off z=1; this is
precisely where formula (6.4) is used. -/
theorem log_weight_deriv_pos {s j z : ℝ} (hs : 0 < s) (hs1 : s < 1)
    (hj : 0 < j) (hz : s < z) (hn : z ≠ 1) :
    0 < deriv (fun u => Real.log (S s j u * H0 s j u)) z := by
  have h1 := h0_deriv (j:=j) hs hs1 hz hn
  let H := H0 s j z
  let A := deriv (H0 s j) z
  have Hpos : 0 < H := h0_pos hs hs1 hj hz hn
  have hH : HasDerivAt (H0 s j) A z := h1.differentiableAt.hasDerivAt
  have hm := (zH_mono hs hs1 hj).derivWithin_nonneg (x:=z)
  rw [derivWithin_of_isOpen isOpen_Ioi hz] at hm
  change 0 ≤ deriv (id * H0 s j) z at hm
  rw [((hasDerivAt_id z).mul hH).deriv] at hm
  change 0 ≤ 1*H+z*A at hm
  have hz₀ := hs.trans hz
  have hS : HasDerivAt (S s j) ((z+j)+(z-s)) z := by
    convert ((hasDerivAt_id z).sub_const s).mul ((hasDerivAt_id z).add_const j) using 1
    · rfl
    · dsimp; ring
  have Spos : 0 < S s j z := mul_pos (sub_pos.mpr hz) (add_pos hz₀ hj)
  have hlog := (hS.mul hH).log (mul_pos Spos Hpos).ne'
  change 0 < deriv (fun y => Real.log ((S s j * H0 s j) y)) z
  rw [hlog.deriv]
  apply div_pos _ (mul_pos Spos Hpos)
  have hx : 0 < z*((z+j)+(z-s))-S s j z := by unfold S; nlinarith [sq_pos_of_pos hz₀, mul_pos hs hj]
  have hh := add_pos_of_pos_of_nonneg (mul_pos Hpos hx) (mul_nonneg Spos.le hm)
  apply pos_of_mul_pos_right (a:=z) _ hz₀.le
  nlinarith only [hh]


def intercept (s j B C : ℝ) := C/(1+j) - B/(1-s)
def cut (s j B C : ℝ) := (C*s/(1+j)+B*j/(1-s))/intercept s j B C

theorem cut_order {s j B C : ℝ} (hs : 0 < s) (hs1 : s < 1) (hj : 0 < j)
    (hB : 0 < B) (hC : 0 < C) (hsmall : B < C*(theta s j)^2) :
    0 < intercept s j B C ∧ s < cut s j B C ∧ cut s j B C < 1 := by
  have hδ := sub_pos.mpr hsmall
  have h₀ := sub_pos.mpr hs1
  have h₁ : 0 < 1+j := by linarith
  have hd : intercept s j B C = C*(j+s)/(1+j)^2+(C*(theta s j)^2-B)/(1-s) := by
    unfold intercept theta; field_simp; ring
  have hp : 0 < intercept s j B C := hd ▸ (by positivity : 0 < C*(j+s)/(1+j)^2+(C*(theta s j)^2-B)/(1-s))
  refine ⟨hp,?_,?_⟩
  · apply (lt_div_iff₀ hp).2
    unfold intercept
    field_simp
    nlinarith [mul_pos (mul_pos h₁ hB) (add_pos hj hs)]
  · apply (div_lt_iff₀ hp).2
    unfold intercept
    unfold theta at hsmall
    field_simp at hsmall ⊢
    nlinarith only [hsmall]

/-- Equation (6.3), with exactly the cut used in the text. -/
theorem regular_difference {s j B C z : ℝ} (h1 : 1+j ≠ 0) (h₂ : 1-s ≠ 0)
    (hd : intercept s j B C ≠ 0) (hz₁ : z-s ≠ 0) (hz₂ : z+j ≠ 0) :
    -B/(z-s)+C/(z+j)-intercept s j B C =
    -intercept s j B C * (z-1)*(z-cut s j B C)/S s j z := by
  let d := intercept s j B C
  have hc : d*cut s j B C = C*s/(1+j)+B*j/(1-s) := by
    unfold cut; dsimp [d]; field_simp [hd]
  change -B/(z-s)+C/(z+j)-d = -d*(z-1)*(z-cut s j B C)/((z-s)*(z+j))
  field_simp [hz₁,hz₂]
  have hcalc : C-B-d*(j-s+1) = d*cut s j B C := by
    rw [hc]; dsimp [d,intercept]; field_simp [h1,h₂]; ring
  have hcalc2 : -B*j-C*s+d*s*j = -(d*cut s j B C) := by
    rw [hc]; dsimp [d,intercept]; field_simp [h1,h₂]; ring
  linear_combination z*hcalc + hcalc2

/-- The strict (6.4) conclusion, at every open-branch z for which
(z−z_c)(z−1)≥0. Includes z=z_c. -/
theorem normalized_intercept_increasing {s j A B C z : ℝ}
    (hs : 0 < s) (hs1 : s < 1) (hj : 0 < j) (hA : A ≤ 0) (hB : 0 < B) (hC : 0 < C)
    (hsmall : B < C*(theta s j)^2) (hz : s < z) (hn : z ≠ 1)
    (hside : 0 ≤ (z-cut s j B C)*(z-1)) :
    0 < deriv (fun u => (Rz s j A B C u-intercept s j B C)/potentialV s j u) z := by
  let d := intercept s j B C
  let a := cut s j B C
  obtain ⟨hd,_,ha⟩ := cut_order hs hs1 hj hB hC hsmall
  have hz0 := hs.trans hz
  have hn' := sub_ne_zero.mpr hn
  have hS : 0 < S s j z := mul_pos (sub_pos.mpr hz) (add_pos hz0 hj)
  have hp := h0_pos hs hs1 hj hz hn
  let P := fun u => S s j u * H0 s j u
  have hpP : 0 < P z := mul_pos hS hp
  have H1 := h0_deriv (j:=j) hs hs1 hz hn
  have HS : DifferentiableAt ℝ (S s j) z := by unfold S; fun_prop
  have HP : HasDerivAt P (deriv P z) z := (HS.mul H1.differentiableAt).hasDerivAt
  have Hlog := HP.log hpP.ne'
  have hp' : 0 < deriv P z := by
    have hpos := log_weight_deriv_pos hs hs1 hj hz hn
    change 0 < deriv (fun y => Real.log (P y)) z at hpos
    rw [Hlog.deriv] at hpos
    exact (div_pos_iff.mp hpos).resolve_right (fun q => hpP.not_gt q.2) |>.1
  have hv : 0 < potentialV s j z := (normalized_setup (k:=0) (η:=0) (ξ:=0) hs hs1 hj false).potential_pos hz hn
  have hV := potentialV_deriv (s:=s) (j:=j) hz0
  have hmain := (((hasDerivAt_id z).sub_const a).const_mul (-d)).div
    (((hasDerivAt_id z).sub_const 1).mul HP) (mul_ne_zero hn' hpP.ne')
  have hc := (hasDerivAt_const z A).div (((hasDerivAt_id z).sub_const 1).mul hV) (mul_ne_zero hn' hv.ne')
  have he : (fun u => (Rz s j A B C u-d)/potentialV s j u) =ᶠ[𝓝 z]
      (fun u => (-d*(u-a))/((u-1)*P u) + A/((u-1)*potentialV s j u)) := by
    filter_upwards [Ioi_mem_nhds hz,continuousAt_id.eventually_ne hn] with u hu hu'
    have hune : u ≠ 1 := hu'
    have hsu : u-s ≠ 0 := (sub_pos.mpr hu).ne'
    have huj : u+j ≠ 0 := (add_pos (hs.trans hu) hj).ne'
    have HR := regular_difference (B:=B) (C:=C) (z:=u) (by positivity : 1+j ≠ 0)
      (sub_pos.mpr hs1).ne' hd.ne' hsu huj
    have hH := h0_pos hs hs1 hj hu hune
    have hSu : S s j u ≠ 0 := mul_ne_zero hsu huj
    have hsimp : Rz s j A B C u-d = A/(u-1)+(-d*(u-1)*(u-a)/S s j u) := by
      change A/(u-1)-B/(u-s)+C/(u+j)-d = _
      rw [← HR]
      ring
    rw [hsimp,h0_identity hs hs1 hu]
    dsimp [P]
    field_simp [sub_ne_zero.mpr hune,hSu,hH.ne']; ring
  have hsum := (hmain.add hc).congr_of_eventuallyEq he
  rw [hsum.deriv]
  apply add_pos_of_pos_of_nonneg
  · apply div_pos _ (sq_pos_of_ne_zero (mul_ne_zero hn' hpP.ne'))
    dsimp
    have Hpos := mul_pos hd (mul_pos (sub_pos.mpr ha) hpP)
    have Hnon := mul_nonneg hd.le (mul_nonneg hside hp'.le)
    change 0 < -d*1*((z-1)*P z)-(-d*(z-a))*(1*P z+(z-1)*deriv P z)
    change 0 < d*((1-a)*P z) at Hpos
    change 0 ≤ d*((z-a)*(z-1)*deriv P z) at Hnon
    nlinarith only [Hpos,Hnon]
  · apply div_nonneg _ (sq_nonneg _)
    dsimp
    have hterm : 0 ≤ (z-1)*g s j z := by
      unfold g
      have := div_nonneg (mul_nonneg (mul_nonneg (sq_nonneg (z-1)) (sub_pos.mpr hz).le)
        (add_pos hz0 hj).le) (sq_nonneg z)
      convert this using 1 <;> ring
    nlinarith only [mul_nonpos_of_nonpos_of_nonneg hA (add_nonneg hv.le hterm)]
/-- The left reflected and right slope estimates in §6.2 use the same
positive function d(z−zc)/S_z in a full neighborhood of z=1. -/
theorem slope_difference {s j A B C z : ℝ} (hs : 0 < s) (hs1 : s < 1)
    (hj : 0 < j) (hB : 0 < B) (hC : 0 < C) (hsmall : B < C*(theta s j)^2) (hz : s < z) :
    Rz s j A B C z-intercept s j B C =
      A/(z-1) - (z-1)*(intercept s j B C*(z-cut s j B C)/S s j z) := by
  have hd := cut_order hs hs1 hj hB hC hsmall
  have he := regular_difference (z:=z) (by positivity : 1+j ≠ 0) (sub_pos.mpr hs1).ne' hd.1.ne'
    (sub_pos.mpr hz).ne' (add_pos (hs.trans hz) hj).ne'
  unfold Rz
  rw [show A/(z-1)-B/(z-s)+C/(z+j)-intercept s j B C =
    A/(z-1)+(-B/(z-s)+C/(z+j)-intercept s j B C) by ring,he]
  ring

theorem slope_sides {s j A B C z : ℝ} (hs : 0 < s) (hs1 : s < 1) (hj : 0 < j)
    (hA : A ≤ 0) (hB : 0 < B) (hC : 0 < C) (hsmall : B < C*(theta s j)^2) (hz : s < z) :
    (1 < z → Rz s j A B C z < intercept s j B C) ∧
    (cut s j B C < z → z < 1 → intercept s j B C < Rz s j A B C z) := by
  obtain ⟨hd,_,hc⟩ := cut_order hs hs1 hj hB hC hsmall
  have he := slope_difference (A:=A) hs hs1 hj hB hC hsmall hz
  have hS : 0 < S s j z := mul_pos (sub_pos.mpr hz) (add_pos (hs.trans hz) hj)
  constructor
  · intro h
    have hρ := div_pos (mul_pos hd (sub_pos.mpr (hc.trans h))) hS
    rw [← sub_neg] 
    rw [he]
    linarith [div_nonpos_of_nonpos_of_nonneg hA (sub_pos.mpr h).le, mul_pos (sub_pos.mpr h) hρ]
  · intro hz' h
    have hρ := div_pos (mul_pos hd (sub_pos.mpr hz')) hS
    rw [← sub_pos]
    rw [he]
    linarith [div_nonneg_of_nonpos hA (sub_neg.mpr h).le, mul_neg_of_neg_of_pos (sub_neg.mpr h) hρ]

/-- A concrete version of the axis expansion needed in §6.2. There is a
single neighbourhood and strictly positive constants on BOTH branches.
It includes A=0 (ξ=1) and all A<0; no asymptotic big-O is needed. -/
theorem axis_gap {s j A B C : ℝ} (hs : 0 < s) (hs1 : s < 1) (hj : 0 < j)
    (hA : A ≤ 0) (hB : 0 < B) (hC : 0 < C) (hsmall : B < C*(theta s j)^2) :
    ∃ c M : ℝ, 0 < c ∧ 0 < M ∧ ∀ᶠ z in 𝓝 (1:ℝ),
      potentialV s j z ≤ M*(z-1)^2 ∧
      (1 < z → Rz s j A B C z ≤ intercept s j B C - c*(z-1)) ∧
      (z < 1 → -Rz s j A B C z ≤ -intercept s j B C - c*(1-z)) := by
  obtain ⟨hd,_,hc⟩ := cut_order hs hs1 hj hB hC hsmall
  let L (z : ℝ) := intercept s j B C*(z-cut s j B C)/S s j z
  have hp : 0 < L 1 := div_pos (mul_pos hd (sub_pos.mpr hc)) (mul_pos (sub_pos.mpr hs1) (by linarith))
  have hCL : ContinuousAt L 1 := by
    have hn : S s j 1 ≠ 0 := mul_ne_zero (sub_pos.mpr hs1).ne' (by positivity)
    change ContinuousAt (fun z => intercept s j B C*(z-cut s j B C)/S s j z) 1
    apply ContinuousAt.div _ _ hn
    · exact continuousAt_const.mul (continuousAt_id.sub continuousAt_const)
    · change ContinuousAt (S s j) 1
      unfold S; fun_prop
  have hL : ∀ᶠ z in 𝓝 (1:ℝ), L 1/2 < L z := hCL.eventually (lt_mem_nhds (by linarith))
  let M := 2*(|H0 s j 2|+1)
  have hM : 0 < M := by dsimp [M]; positivity
  refine ⟨L 1/2,2*M,half_pos hp,by positivity,?_⟩
  filter_upwards [hL, Ioi_mem_nhds hs1, Iio_mem_nhds (show (1:ℝ)<2 by norm_num),
    Ioi_mem_nhds (show (1:ℝ)/2<1 by norm_num)] with z hl hz hz2 hz0
  change s < z at hz; change z < 2 at hz2; change 1/2 < z at hz0
  change L 1/2 < L z at hl
  have hzH := zH_mono hs hs1 hj (a:=z) (b:=2) hz (show s < (2:ℝ) by linarith) hz2.le
  have hle : z*H0 s j z ≤ M := by
    dsimp at hzH; dsimp [M]; linarith [le_abs_self (H0 s j 2)]
  have hHH : H0 s j z ≤ 2*M := by
    by_contra! h
    nlinarith [mul_pos (sub_pos.mpr hz0) (show 0 < H0 s j z by linarith)]
  have hsl := slope_difference (A:=A) hs hs1 hj hB hC hsmall hz
  change Rz s j A B C z-intercept s j B C = A/(z-1)-(z-1)*L z at hsl
  refine ⟨?_,?_,?_⟩
  · rw [h0_identity hs hs1 hz]
    exact (mul_le_mul_of_nonneg_left hHH (sq_nonneg _)).trans_eq (mul_comm _ _)
  · intro h
    linarith [hsl,div_nonpos_of_nonpos_of_nonneg hA (sub_pos.mpr h).le,
      mul_le_mul_of_nonneg_left hl.le (sub_pos.mpr h).le]
  · intro h
    nlinarith only [hsl,div_nonneg_of_nonpos hA (sub_neg.mpr h).le,
      mul_le_mul_of_nonneg_left hl.le (sub_pos.mpr h).le]
end
end Perko.Intercept
