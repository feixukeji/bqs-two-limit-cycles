import Perko.NormalForms

namespace Perko.NormalForms

open Set Filter
open scoped Topology
noncomputable section

/-- First-contact lemma for the actual forward solution domain; no
extension to negative time is needed. -/
theorem dp_forward_barriers {ι : Type*} [Finite ι]
    {f D : ι → ℝ → ℝ}
    (hc : ∀ i, ContinuousOn (f i) (Ici 0))
    (hd : ∀ i t, 0<t → HasDerivAt (f i) (D i t) t)
    (h0 : ∀ i, f i 0<0)
    (hin : ∀ t>0, (∀ i, f i t≤0) → ∀ i, f i t=0 → D i t<0) :
    ∀ t≥0, ∀ i, f i t<0 := by
  intro t ht i
  by_contra! hf
  let bad := ⋃ j, (f j) ⁻¹' Ici (0:ℝ)
  let K := Icc 0 t ∩ bad
  have he : K = ⋃ j, Icc 0 t ∩ (f j) ⁻¹' Ici (0:ℝ) := inter_iUnion _ _
  have hK : IsCompact K := by
    rw [he]
    exact isCompact_iUnion (fun j => isCompact_Icc.of_isClosed_subset
      (((hc j).mono (show Icc (0:ℝ) t ⊆ Ici 0 from fun _ hs => hs.1)).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici)
      inter_subset_left)
  obtain ⟨s,hsK,hmin⟩ := hK.exists_isLeast ⟨t,⟨ht,le_rfl⟩,mem_iUnion.mpr ⟨i,hf⟩⟩
  obtain ⟨j,hj⟩ := mem_iUnion.mp hsK.2
  change 0 ≤ f j s at hj
  have hsp : 0<s := by
    refine lt_of_le_of_ne hsK.1.1 ?_
    intro h
    have H : 0 ≤ f j 0 := by simpa only [← h] using hj
    exact H.not_gt (h0 j)
  have hprev (j) : ∀ u ∈ Ico 0 s, f j u<0 := by
    intro u hu
    by_contra! h
    exact hu.2.not_ge (hmin ⟨⟨hu.1,hu.2.le.trans hsK.1.2⟩,mem_iUnion.mpr ⟨j,h⟩⟩)
  have hz : ∀ᶠ u in 𝓝[<] s, 0<u := nhdsWithin_le_nhds (Ioi_mem_nhds hsp)
  have hle (i) : f i s ≤ 0 := by
    by_contra! h
    have hleft : Tendsto (f i) (𝓝[<] s) (𝓝 (f i s)) :=
      (hd i s hsp).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hf' : ∀ᶠ u in 𝓝[<] s, 0 < f i u := (tendsto_order.mp hleft).1 _ h
    obtain ⟨u,hu,hu',hu''⟩ := (hf'.and (hz.and self_mem_nhdsWithin)).exists
    exact (hprev i u ⟨hu'.le,hu''⟩).not_gt hu
  have he := (hle j).antisymm hj
  have hl := (hd j s hsp).tendsto_slope.mono_left (nhdsLT_le_nhdsNE s)
  have hslope : ∀ᶠ u in 𝓝[<] s, slope (f j) s u < 0 :=
    (tendsto_order.mp hl).2 _ (hin s hsp hle j he)
  obtain ⟨u,hu,hu',hu''⟩ := (hslope.and (hz.and self_mem_nhdsWithin)).exists
  have hp := hprev j u ⟨hu'.le,hu''⟩
  rw [slope_def_field] at hu
  exact (div_pos_of_neg_of_neg (by linarith) (sub_neg.mpr hu'')).not_gt hu

theorem dp_no_bounded_linear_growth {γ : ℝ → Plane} {x' : ℝ → ℝ} {K : ℝ}
    (hγ : ContinuousOn γ (Ici 0)) (hD : ∀ t>0, HasDerivAt (fun s => (γ s).1) (x' t) t)
    (hK : 0<K) (hg : ∀ t>0, K ≤ x' t) :
    ¬∃ B, ∀ t≥0, ‖γ t‖≤B := by
  rintro ⟨B,hB⟩
  let f (t : ℝ) := (γ t).1-K*t
  have hDd (t : ℝ) (ht : 0<t) : HasDerivAt f (x' t-K) t := by
    convert (hD t ht).sub ((hasDerivAt_id t).const_mul K) using 1
    · rfl
    · simp
  have hM : MonotoneOn f (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (f:=f) (convex_Ici _)
      (hγ.fst.sub ((continuous_id.const_mul K).continuousOn))
    · intro t ht
      rw [interior_Ici] at ht
      exact (hDd t ht).differentiableAt.differentiableWithinAt
    intro t ht
    rw [interior_Ici] at ht
    rw [(hDd t ht).deriv]
    exact sub_nonneg.mpr (hg t ht)
  let t := max 0 ((B-(γ 0).1)/K)+1
  have ht : 0≤t := by dsimp [t]; positivity
  have hBt : (γ t).1≤B := by
    have h := norm_fst_le (γ t)
    rw [Real.norm_eq_abs] at h
    exact (le_abs_self _).trans (h.trans (hB t ht))
  have hgt : B-(γ 0).1<K*t := by
    rw [mul_comm K]
    apply (div_lt_iff₀ hK).mp
    dsimp [t]
    exact lt_add_of_le_of_pos (le_max_right _ _) zero_lt_one
  have h := hM (by simp : (0:ℝ) ∈ Ici 0) (show t ∈ Ici 0 from ht) ht
  dsimp [f] at h
  linarith

private theorem large_horizontal_strip_escape {p b d e c a A M k : ℝ}
    (hA : a<A) (hk : 0<k)
    (hx : ∀ x≥M, ∀ y∈Icc a A, k ≤ p*x+b*y+y^2)
    (ha : ∀ x≥M, 0 < (d-a)*x+e*a+c*a^2)
    (hA' : ∀ x≥M, (d-A)*x+e*A+c*A^2 < 0) :
    ¬ ForwardBounded (formIII p b d e c) := by
  intro H
  obtain ⟨⟨γ,h0,hsol⟩,hBound⟩ := H (M+1,(a+A)/2)
  let x (t : ℝ) := (γ t).1
  let y (t : ℝ) := (γ t).2
  let dx (t : ℝ) := p*x t+b*y t+y t^2
  let dy (t : ℝ) := (d-y t)*x t+e*y t+c*y t^2
  have hC : ContinuousOn γ (Ici 0) := fun t ht => (hsol t ht).continuousWithinAt
  have hS (t : ℝ) (ht : 0<t) : HasDerivAt γ (formIII p b d e c (γ t)) t :=
    (hsol t ht.le).hasDerivAt (Ici_mem_nhds ht)
  have hxd (t : ℝ) (ht : 0<t) : HasDerivAt x (dx t) t := (hS t ht).fst
  have hyd (t : ℝ) (ht : 0<t) : HasDerivAt y (dy t) t := (hS t ht).snd
  let f : Fin 3 → ℝ → ℝ := ![fun t => M-x t,fun t => a-y t,fun t => y t-A]
  let D : Fin 3 → ℝ → ℝ := ![fun t => -dx t,fun t => -dy t,dy]
  have hs' := dp_forward_barriers (f:=f) (D:=D)
    (fun i => by
      fin_cases i
      · exact continuousOn_const.sub hC.fst
      · exact continuousOn_const.sub hC.snd
      · exact hC.snd.sub continuousOn_const)
    (fun i t ht => by
      fin_cases i
      · exact (hxd t ht).const_sub M
      · exact (hyd t ht).const_sub a
      · exact (hyd t ht).sub_const A)
    (fun i => by
      fin_cases i <;> dsimp [f,x,y] <;> rw [h0] <;> dsimp <;> linarith)
    (fun t _ all i hi => by
      have hL : M ≤ x t := sub_nonpos.mp (all 0)
      have hY : y t ∈ Icc a A := ⟨sub_nonpos.mp (all 1),sub_nonpos.mp (all 2)⟩
      fin_cases i
      · exact neg_neg_of_pos (hk.trans_le (hx (x t) hL (y t) hY))
      · change a-y t=0 at hi
        have he : y t=a := (sub_eq_zero.mp hi).symm
        exact neg_neg_of_pos (show 0 < dy t by dsimp only [dy]; rw [he]; exact ha _ hL)
      · change y t-A=0 at hi
        have he : y t=A := sub_eq_zero.mp hi
        change dy t<0
        dsimp only [dy]
        rw [he]
        exact hA' _ hL)
  apply dp_no_bounded_linear_growth hC hxd hk _ (hBound γ ⟨h0,hsol⟩)
  intro t ht
  exact hx _ (sub_nonpos.mp (hs' t ht.le 0).le) _
    ⟨sub_nonpos.mp (hs' t ht.le 1).le,sub_nonpos.mp (hs' t ht.le 2).le⟩

/-- Ordinary horizontal escape on the attracting side of the slow line.
No restriction on the quadratic angular discriminant is needed. -/
theorem formIII_p_nonpos_of_forwardBounded {p b d e c : ℝ}
    (hB : ForwardBounded (formIII p b d e c)) : p ≤ 0 := by
  by_contra! hp
  let J := |d|+1
  let L := |e| *J+|c| *J^2
  let M := max ((1+|b| *J)/p) (L+1)
  have hJ : 0≤J := by dsimp [J]; positivity
  have hyj (y : ℝ) (hy : y ∈ Icc (d-1) (d+1)) : |y|≤J := by
    apply abs_le.mpr
    constructor <;> dsimp [J] <;> linarith [hy.1,hy.2,neg_abs_le d,le_abs_self d]
  have hLy (y : ℝ) (hy : y ∈ Icc (d-1) (d+1)) : |e*y+c*y^2|≤L := by
    calc
      _ ≤ |e*y|+|c*y^2| := abs_add_le _ _
      _ = |e| *|y|+|c| *|y|^2 := by rw [abs_mul e,abs_mul c,abs_pow]
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (hyj y hy) (abs_nonneg e))
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg y) (hyj y hy) _) (abs_nonneg c))
  apply (large_horizontal_strip_escape (a:=d-1) (A:=d+1) (M:=M) (k:=1)
    (by linarith) zero_lt_one ?_ ?_ ?_) hB
  · intro x hx y hy
    have hpx : 1+|b| *J≤p*x := by
      have hm : (1+|b| *J)/p≤x := (le_max_left _ _).trans hx
      exact (by simpa only [mul_comm] using (div_le_iff₀ hp).mp hm)
    have hby : -( |b| *J ) ≤ b*y := by
      have he : |b*y|≤|b| *J := by rw [abs_mul]; gcongr; exact hyj y hy
      exact (neg_le_neg he).trans (neg_abs_le _)
    linarith [sq_nonneg y]
  · intro x hx
    have hm : L+1≤x := (le_max_right _ _).trans hx
    have h := (neg_le_neg (hLy (d-1) ⟨le_rfl,by linarith⟩)).trans (neg_abs_le _)
    rw [show d-(d-1)=1 by ring,one_mul]
    linarith
  · intro x hx
    have hm : L+1≤x := (le_max_right _ _).trans hx
    have h := (le_abs_self _).trans (hLy (d+1) ⟨by linarith,le_rfl⟩)
    rw [show d-(d+1) = -1 by ring,neg_one_mul]
    linarith

/-- If the horizontal linear coefficient is zero, a strictly positive
horizontal speed on the slow line also causes ordinary attracting-strip escape. -/
theorem formIII_slowSpeed_nonpos_of_forwardBounded {b d e c : ℝ}
    (hB : ForwardBounded (formIII 0 b d e c)) : b*d+d^2 ≤ 0 := by
  by_contra! hP
  let P (y : ℝ) := b*y+y^2
  have hPc : Continuous P := by dsimp [P]; fun_prop
  have hNear : ∀ᶠ y in 𝓝 d, P d/2<P y :=
    hPc.continuousAt.eventually_const_lt (by change (b*d+d^2)/2 < b*d+d^2; linarith)
  obtain ⟨r,hr,hN⟩ := Metric.eventually_nhds_iff.mp hNear
  let δ := r/2
  have hδ : 0<δ := half_pos hr
  let a := d-δ
  let A := d+δ
  have hOrd : a<A := by dsimp [a,A]; linarith
  let M := (|e*a+c*a^2|+|e*A+c*A^2|+1)/δ
  apply (large_horizontal_strip_escape (a:=a) (A:=A) (M:=M) (k:=P d/2)
    hOrd (half_pos hP) ?_ ?_ ?_) hB
  · intro x _ y hy
    have hdist : dist y d<r := by rw [Real.dist_eq,abs_lt]; dsimp [a,A,δ] at hy; constructor <;> linarith [hy.1,hy.2]
    simpa [P] using (hN hdist).le
  · intro x hx
    have hM := (div_le_iff₀ hδ).mp hx
    have hh := neg_abs_le (e*a+c*a^2)
    rw [show d-a=δ by dsimp [a]; ring]
    linarith [abs_nonneg (e*A+c*A^2)]
  · intro x hx
    have hM := (div_le_iff₀ hδ).mp hx
    have hh := le_abs_self (e*A+c*A^2)
    rw [show d-A = -δ by dsimp [A]; ring,neg_mul]
    linarith [abs_nonneg (e*a+c*a^2)]

/-- The next slow-line coefficient also has a necessary sign: if the
constant drift vanishes but the restoring offset is positive, a curved
strip still gives forward escape. -/
theorem formIII_slowOffset_nonpos_of_forwardBounded {d e c : ℝ} (hd : d ≠ 0)
    (hB : ForwardBounded (formIII 0 (-d) d e c)) : e+c*d ≤ 0 := by
  by_contra! he
  let E := e+c*d
  have hE : 0<E := he
  let a := E/2
  let A := 3*E/2
  have hAa : a<A := by dsimp [a,A]; linarith
  have ha : 0<a := half_pos hE
  have hA : 0<A := by linarith
  let P (y : ℝ) := y*(y-d)
  let Q (y : ℝ) := (e*y+c*y^2)/d
  have hQ : Q d=E := by
    dsimp [Q,E]
    field_simp [hd]
  have hQc : Continuous Q := by dsimp [Q]; fun_prop
  have hNear : ∀ᶠ y in 𝓝 d, |Q y-E|<E/4 ∧ d^2/2<d*y := by
    have h1 : Continuous (fun y => |Q y-E|) := (hQc.sub continuous_const).abs
    have h2 : Continuous (fun y => d*y) := continuous_const.mul continuous_id
    have hm1 : |Q d-E|<E/4 := by rw [hQ,sub_self,abs_zero]; positivity
    have hm2 : d^2/2<d*d := by nlinarith only [sq_pos_of_ne_zero hd]
    have hh1 := (h1.continuousAt (x:=d)).eventually_lt_const hm1
    have hh2 := (h2.continuousAt (x:=d)).eventually_const_lt hm2
    exact hh1.and hh2
  obtain ⟨r,hr,hN⟩ := Metric.eventually_nhds_iff.mp hNear
  let J := |d|+r
  let H := J*r^2/|d|
  have hH : 0≤H := by dsimp [H,J]; positivity
  let M := 1 + |d| *A/r + H/(E/4)
  have hMr : 0<M := by dsimp [M]; positivity
  have hM1 : |d| *A/r < M := by dsimp [M]; linarith [div_nonneg hH (show 0≤E/4 by positivity)]
  have hM2 : H/(E/4) < M := by dsimp [M]; linarith [div_nonneg (show 0≤|d| *A by positivity) hr.le]
  have control {x y w : ℝ} (hx : M≤x) (hw : w∈Icc a A) (hY : (y-d)*x = d*w) :
      |Q y-E|<E/4 ∧ d^2/2<d*y ∧ |(y/d)*(y-d)^2|≤H := by
    have hhx : 0<x := hMr.trans_le hx
    have hy : y-d=d*w/x := (eq_div_iff hhx.ne').mpr hY
    have hwa : |w|≤A := by rw [abs_of_nonneg (ha.le.trans hw.1)]; exact hw.2
    have hr' : |y-d|<r := by
      rw [hy,abs_div,abs_mul,abs_of_pos hhx,div_lt_iff₀ hhx]
      exact (mul_le_mul_of_nonneg_left hwa (abs_nonneg _)).trans_lt (by
        have hh := (div_lt_iff₀ hr).mp (hM1.trans_le hx)
        simpa only [mul_comm] using hh)
    have hC := hN (show dist y d<r by rwa [Real.dist_eq])
    refine ⟨hC.1,hC.2,?_⟩
    have hyJ : |y|≤J := by
      have he := abs_add_le d (y-d)
      rw [show d+(y-d)=y by ring] at he
      exact he.trans (add_le_add_right hr'.le _)
    rw [abs_mul,abs_div,abs_pow]
    dsimp [H]
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right
      (mul_le_mul hyJ (pow_le_pow_left₀ (abs_nonneg _) hr'.le 2) (by positivity)
        (by dsimp [J]; positivity))
      (abs_nonneg _)
  let z : Plane := (M+1,d+d*E/(M+1))
  obtain ⟨⟨γ,hz,hsol⟩,hbounded⟩ := hB z
  let x (t : ℝ) := (γ t).1
  let y (t : ℝ) := (γ t).2
  let w (t : ℝ) := (y t-d)*x t/d
  let dx (t : ℝ) := P (y t)
  let dw (t : ℝ) := (y t/d)*(y t-d)^2 + x t*(Q (y t)-w t)
  have hC : ContinuousOn γ (Ici 0) := fun t ht => (hsol t ht).continuousWithinAt
  have hcW : ContinuousOn w (Ici 0) := ((hC.snd.sub continuousOn_const).mul hC.fst).div_const d
  have hS (t : ℝ) (ht : 0<t) : HasDerivAt γ (formIII 0 (-d) d e c (γ t)) t :=
    (hsol t ht.le).hasDerivAt (Ici_mem_nhds ht)
  have hxd (t : ℝ) (ht : 0<t) : HasDerivAt x (dx t) t := by
    have hh : HasDerivAt x (0*x t+(-d)*y t+(y t)^2) t := (hS t ht).fst
    convert hh using 1
    change P (y t) = 0*x t+(-d)*y t+(y t)^2
    dsimp [P]
    ring
  have hwd (t : ℝ) (ht : 0<t) : HasDerivAt w (dw t) t := by
    have hy : HasDerivAt y ((d-y t)*x t+e*y t+c*(y t)^2) t := (hS t ht).snd
    convert (((hy.sub_const d).mul (hxd t ht)).div_const d) using 1
    dsimp [dx,dw,P,Q,w]
    ring
  have hY (t : ℝ) : (y t-d)*x t=d*w t := by
    dsimp [w]
    rw [mul_comm d,div_mul_cancel₀ _ hd]
  have hinitX : x 0=M+1 := congrArg Prod.fst hz
  have hinitY : y 0=d+d*E/(M+1) := congrArg Prod.snd hz
  have hinitW : w 0=E := by
    dsimp only [w]
    rw [hinitX,hinitY,add_sub_cancel_left,div_mul_cancel₀ _ (by positivity : M+1≠0)]
    exact mul_div_cancel_left₀ E hd
  have hxW {t : ℝ} (hx : M≤x t) (hw : w t∈Icc a A) :
      d^2*E/4 ≤ dx t * x t := by
    have hh := (control hx hw (hY t)).2.1.le
    have hu : 0≤w t := ha.le.trans hw.1
    have hmul := (mul_le_mul_of_nonneg_right hh hu).trans'
      (mul_le_mul_of_nonneg_left hw.1 (show 0≤d^2/2 by positivity))
    have eq : dx t*x t = d*y t*w t := by
      dsimp only [dx,P]
      rw [mul_assoc,hY t]
      ring
    rw [eq]
    dsimp [a] at hmul
    linarith only [hmul]
  let f : Fin 3 → ℝ → ℝ := ![fun t => M-x t,fun t => a-w t,fun t => w t-A]
  let D : Fin 3 → ℝ → ℝ := ![fun t => -dx t,fun t => -dw t,dw]
  have hs := dp_forward_barriers (f:=f) (D:=D)
    (fun i => by
      fin_cases i
      · exact continuousOn_const.sub hC.fst
      · exact continuousOn_const.sub hcW
      · exact hcW.sub continuousOn_const)
    (fun i t ht => by
      fin_cases i
      · exact (hxd t ht).const_sub M
      · exact (hwd t ht).const_sub a
      · exact (hwd t ht).sub_const A)
    (fun i => by
      fin_cases i
      · change M-x 0<0
        rw [hinitX]
        linarith
      · change a-w 0<0
        rw [hinitW]
        dsimp [a]
        linarith
      · change w 0-A<0
        rw [hinitW]
        dsimp [A]
        linarith)
    (fun t _ hall i hi => by
      have hx : M≤x t := sub_nonpos.mp (hall 0)
      have hw : w t∈Icc a A := ⟨sub_nonpos.mp (hall 1),sub_nonpos.mp (hall 2)⟩
      have hhx : 0<x t := hMr.trans_le hx
      have hh := control hx hw (hY t)
      have hmul := (div_lt_iff₀ (show 0<E/4 by positivity)).mp (hM2.trans_le hx)
      have hn := abs_lt.mp hh.1
      fin_cases i
      · exact neg_neg_of_pos (pos_of_mul_pos_left
          ((by positivity : 0<d^2*E/4).trans_le (hxW hx hw)) hhx.le)
      · change a-w t=0 at hi
        have hwa : w t=a := (sub_eq_zero.mp hi).symm
        have hL : E/4 ≤ Q (y t)-w t := by rw [hwa]; dsimp [a]; linarith [hn.1]
        have hL' := mul_le_mul_of_nonneg_left hL hhx.le
        have hsmall := (neg_le_neg hh.2.2).trans (neg_abs_le _)
        change -dw t<0
        dsimp only [dw]
        linarith only [hsmall,hL',hmul]
      · change w t-A=0 at hi
        have hwA : w t=A := sub_eq_zero.mp hi
        have hL : Q (y t)-w t ≤ -(E/4) := by rw [hwA]; dsimp [A]; linarith [hn.2]
        have hL' := mul_le_mul_of_nonneg_left hL hhx.le
        have hsmall := (le_abs_self _).trans hh.2.2
        change dw t<0
        dsimp only [dw]
        linarith only [hsmall,hL',hmul])
  obtain ⟨B,hB⟩ := hbounded γ ⟨hz,hsol⟩
  let k := (d^2*E/4)/(|B|+1)
  have hk : 0<k := by dsimp [k]; positivity
  apply dp_no_bounded_linear_growth hC hxd hk _ ⟨B,hB⟩
  intro t ht
  have hx : M≤x t := sub_nonpos.mp (hs t ht.le 0).le
  have hw : w t∈Icc a A := ⟨sub_nonpos.mp (hs t ht.le 1).le,sub_nonpos.mp (hs t ht.le 2).le⟩
  have hh := hxW hx hw
  have hkx : 0<dx t := pos_of_mul_pos_left
    ((by positivity : 0<d^2*E/4).trans_le hh) (hMr.trans_le hx).le
  have htx : x t ≤ |B|+1 := by
    have hb := norm_fst_le (γ t)
    rw [Real.norm_eq_abs] at hb
    exact (le_abs_self _).trans (hb.trans ((hB t ht.le).trans (by linarith [le_abs_self B])))
  apply (div_le_iff₀ (by positivity : 0 < |B|+1)).mpr
  exact hh.trans (mul_le_mul_of_nonneg_left htx hkx.le)

end
end Perko.NormalForms
