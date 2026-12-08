import Perko.PositiveFitAtlas

/-! Axis fitted curvature and its derivative, with limits expressed
only for the actual midpoint and its first two width derivatives. -/

namespace Perko.ArcComparison

open OAI.QuinticLienard
open QuadraticCoordinates QuadraticFit PartialCalculus
open Perko.QuadraticModel
open Filter Set
open scoped Topology ContDiff

structure AxisFitGeometry {cap : ℝ} (A : PositiveFitAtlas cap) (t : ℝ) where
  r0 : ℝ
  midpoint0 : ℝ → ℝ
  v0 : ℝ → ℝ
  vr0 : ℝ
  rpos : 0 < r0
  midpointDom : |midpoint0 r0| < r0
  vDom : |v0 r0| < 1
  midDer : HasDerivAt midpoint0 (v0 r0) r0
  vDer : HasDerivAt v0 vr0 r0
  radiusLimit : Tendsto (fun h => A.r h t) (𝓝[>] (0:ℝ)) (𝓝 r0)
  midpointLimit : Tendsto (fun h => A.chart.M (A.pt h t)) (𝓝[>] (0:ℝ)) (𝓝 (midpoint0 r0))
  vLimit : Tendsto (fun h => A.chart.v (A.pt h t)) (𝓝[>] (0:ℝ)) (𝓝 (v0 r0))
  vrLimit : Tendsto (fun h => second A.chart.v (A.pt h t)) (𝓝[>] (0:ℝ)) (𝓝 vr0)

namespace AxisFitGeometry

variable {cap t : ℝ} {A : PositiveFitAtlas cap} (B : AxisFitGeometry A t)

noncomputable def axisCurv (r : ℝ) := fitK ((r,B.midpoint0 r),B.v0 r)
noncomputable def axisLam (r : ℝ) := fitD ((r,B.midpoint0 r),B.v0 r)
noncomputable def fitAxis : (ℝ × ℝ) × ℝ := ((B.axisLam B.r0,B.axisCurv B.r0),B.r0)
noncomputable def dataAxis : (ℝ × ℝ) × ℝ := ((B.r0,B.midpoint0 B.r0),B.v0 B.r0)

private theorem data_limit :
    Tendsto (fun h => ((A.r h t,A.chart.M (A.pt h t)),A.chart.v (A.pt h t)))
      (𝓝[>] (0:ℝ)) (𝓝 B.dataAxis) :=
  (B.radiusLimit.prodMk_nhds B.midpointLimit).prodMk_nhds B.vLimit

theorem axis_curvature_limit :
    Tendsto (fun h => A.curv h t) (𝓝[>] (0:ℝ)) (𝓝 (B.axisCurv B.r0)) := by
  have hc : ContinuousAt fitK B.dataAxis :=
    (fitK_analytic B.rpos B.midpointDom B.vDom).continuousAt
  exact hc.tendsto.comp B.data_limit

theorem axis_slope_limit :
    Tendsto (fun h => A.lam h t) (𝓝[>] (0:ℝ)) (𝓝 (B.axisLam B.r0)) := by
  have hc : ContinuousAt fitD B.dataAxis :=
    (fitD_analytic B.rpos B.midpointDom B.vDom).continuousAt
  exact hc.tendsto.comp B.data_limit

theorem fitted_model_limit :
    Tendsto (fun h => A.fit h t) (𝓝[>] (0:ℝ)) (𝓝 B.fitAxis) :=
  (B.axis_slope_limit.prodMk_nhds B.axis_curvature_limit).prodMk_nhds B.radiusLimit

private noncomputable def widthDerivativeValue (q v : (ℝ × ℝ) × ℝ) :=
  fderiv ℝ fitK q v

theorem axis_derivative_formula :
    HasDerivAt B.axisCurv (widthDerivativeValue B.dataAxis ((1,B.v0 B.r0),B.vr0)) B.r0 := by
  have hd : DifferentiableAt ℝ fitK B.dataAxis :=
    (fitK_analytic B.rpos B.midpointDom B.vDom).differentiableAt (by simp)
  exact hd.hasFDerivAt.comp_hasDerivAt
    (f := fun r => ((r,B.midpoint0 r),B.v0 r)) B.r0
    (((hasDerivAt_id B.r0).prodMk B.midDer).prodMk B.vDer)

theorem axis_width_derivative_limit (ht : 0 < t) (htc : t < cap) :
    Tendsto (fun h => A.widthDerivative h t)
      (𝓝[>] (0:ℝ)) (𝓝 (deriv B.axisCurv B.r0)) := by
  have hdC : ContinuousAt (fderiv ℝ fitK) B.dataAxis :=
    (fitK_analytic B.rpos B.midpointDom B.vDom).continuousAt_fderiv (by simp)
  have hCoef := hdC.tendsto.comp B.data_limit
  have hVec : Tendsto (fun h => (((1:ℝ),A.chart.v (A.pt h t)),second A.chart.v (A.pt h t)))
      (𝓝[>] (0:ℝ)) (𝓝 ((1,B.v0 B.r0),B.vr0)) :=
    (tendsto_const_nhds.prodMk_nhds B.vLimit).prodMk_nhds B.vrLimit
  rw [B.axis_derivative_formula.deriv]
  have hLim : Tendsto (fun h => widthDerivativeValue
      ((A.r h t,A.chart.M (A.pt h t)),A.chart.v (A.pt h t))
      ((1,A.chart.v (A.pt h t)),second A.chart.v (A.pt h t)))
      (𝓝[>] (0:ℝ)) (𝓝 (widthDerivativeValue B.dataAxis ((1,B.v0 B.r0),B.vr0))) :=
    by
      have hc : Continuous (fun x : (((ℝ × ℝ) × ℝ) →L[ℝ] ℝ) × ((ℝ × ℝ) × ℝ) =>
          x.1 x.2) := continuous_fst.clm_apply continuous_snd
      exact hc.continuousAt.tendsto.comp (hCoef.prodMk_nhds hVec)
  apply hLim.congr'
  filter_upwards [Ioo_mem_nhdsGT ht] with h hh
  have hp := A.regular h t hh.1 hh.2 htc
  have ⟨hr,hM,hv⟩ := A.chart.domain _ hp
  have hm := second_hasDerivAt ((A.chart.Mreg _ hp).differentiableAt (by simp))
  have hvm := second_hasDerivAt ((A.chart.vreg _ hp).differentiableAt (by simp))
  rw [A.chart.widthEq _ hp] at hm
  have hd := (fitK_analytic hr hM hv).differentiableAt (by simp)
    |>.hasFDerivAt.comp_hasDerivAt
    (f := fun r => ((r,A.chart.M (h,r)),A.chart.v (h,r))) (A.r h t)
    (((hasDerivAt_id (A.r h t)).prodMk hm).prodMk hvm)
  exact ((second_hasDerivAt ((A.chart.curv_analytic hp).differentiableAt (by simp))).unique hd).symm


private noncomputable def alphaWidth (x : (ℝ × ℝ) × ℝ) : ℝ :=
  let r := x.1.1
  let m := x.1.2
  let v := x.2
  let w := r^2-m^2
  (w-r*(2*r-2*m*v))/w^2

private theorem gap_pos_of_data {r m : ℝ} (h : |m| < r) : 0 < r^2-m^2 := by
  obtain ⟨hL,hR⟩ := abs_lt.mp h
  nlinarith [mul_pos (sub_pos.mpr hR) (by linarith : 0 < r+m)]

private theorem alpha_width_data {U : Set (ℝ × ℝ)} (C : AnalyticFitChart U)
    {h r : ℝ} (hp : (h,r) ∈ U) :
    second C.alpha (h,r)=alphaWidth ((r,C.M (h,r)),C.v (h,r)) := by
  have hr := (C.domain (h,r) hp).1
  have hq := gap_pos_of_data (C.domain (h,r) hp).2.1
  have hM := second_hasDerivAt ((C.Mreg _ hp).differentiableAt (by simp))
  rw [C.widthEq _ hp] at hM
  have hDen : HasDerivAt (fun s => s^2-C.M (h,s)^2)
      (2*r-2*C.M (h,r)*C.v (h,r)) r := by
    convert ((hasDerivAt_id r).pow 2).sub (hM.pow 2) using 1
    all_goals first | rfl | (simp only [id_eq,Nat.reduceSub,Nat.cast_ofNat,pow_one,mul_one]; try ring)
  have hh := (hasDerivAt_id r).div hDen hq.ne'
  have hDer := second_hasDerivAt ((C.alpha_analytic hp).differentiableAt (by simp))
  simpa only [alphaWidth,id_eq,one_mul] using hDer.unique hh

include B in
theorem transport_eventual_bound (ht : 0 < t) (htc : t < cap) :
    ∃ C : ℝ, ∀ᶠ h in 𝓝[>] (0:ℝ), |A.T h t| ≤ C*(1+|A.chart.slope h|) := by
  let data (h : ℝ) : (ℝ × ℝ) × ℝ := ((A.r h t,A.chart.M (A.pt h t)),A.chart.v (A.pt h t))
  let f (h : ℝ) := A.fit h t
  let Cl (x : (ℝ × ℝ) × ℝ) := direction ((1,0),0) modelCoefficient x
  let Ck (x : (ℝ × ℝ) × ℝ) := direction ((0,1),0) modelCoefficient x
  let coeff (x : (ℝ × ℝ) × ℝ) := Ck x-Cl x*Q x/P x
  let term (h : ℝ) := alphaWidth (data h)+modelCoefficient (f h)*Q (f h)/P (f h)-
    coeff (f h)*A.lam h t
  let f0 := B.fitAxis
  let term0 := alphaWidth B.dataAxis+modelCoefficient f0*Q f0/P f0-coeff f0*B.axisLam B.r0
  have hgap : 0 < B.r0^2-(B.midpoint0 B.r0)^2 := gap_pos_of_data B.midpointDom
  have hac : ContinuousAt alphaWidth B.dataAxis := by
    unfold alphaWidth
    dsimp only [dataAxis]
    fun_prop (disch := positivity)
  have hP : P f0 ≠ 0 := (QuadraticVariation.P_pos B.rpos).ne'
  have hCoeff : ContinuousAt coeff f0 := by
    have hCl : ContinuousAt Cl f0 :=
      (direction_contDiffAt (modelCoefficient_analytic B.rpos) _).continuousAt
    have hCk : ContinuousAt Ck f0 :=
      (direction_contDiffAt (modelCoefficient_analytic B.rpos) _).continuousAt
    exact hCk.sub ((hCl.mul (Q_analytic B.rpos).continuousAt).div (P_analytic B.rpos).continuousAt hP)
  have hCoeffLim : Tendsto (fun h => coeff (f h)) (𝓝[>] (0:ℝ)) (𝓝 (coeff f0)) :=
    hCoeff.tendsto.comp B.fitted_model_limit
  have hNum : Tendsto (fun h => modelCoefficient (f h)*Q (f h)/P (f h))
      (𝓝[>] (0:ℝ)) (𝓝 (modelCoefficient f0*Q f0/P f0)) :=
    (((modelCoefficient_analytic B.rpos).continuousAt.tendsto.comp B.fitted_model_limit).mul
      ((Q_analytic B.rpos).continuousAt.tendsto.comp B.fitted_model_limit)).div
      ((P_analytic B.rpos).continuousAt.tendsto.comp B.fitted_model_limit) hP
  have hTerm : Tendsto term (𝓝[>] (0:ℝ)) (𝓝 term0) :=
    ((hac.tendsto.comp B.data_limit).add hNum).sub (hCoeffLim.mul B.axis_slope_limit)
  let M := |term0|+|coeff f0|+1
  have h₁ : |term0|<M := by dsimp [M]; linarith [abs_nonneg (coeff f0)]
  have h₂ : |coeff f0|<M := by dsimp [M]; linarith [abs_nonneg term0]
  refine ⟨M,?_⟩
  filter_upwards [Ioo_mem_nhdsGT ht,hTerm.abs (gt_mem_nhds h₁),hCoeffLim.abs (gt_mem_nhds h₂)]
    with h hh hT hC
  have hp := A.regular h t hh.1 hh.2 htc
  have hEq : A.T h t = term h + coeff (f h)*A.chart.slope h := by
    unfold PositiveFitAtlas.T PositiveFitAtlas.Tparam term coeff f
    have hAl := alpha_width_data A.chart hp
    change second A.chart.alpha (A.pt h t) = alphaWidth (data h) at hAl
    rw [hAl]
    unfold AnalyticFitChart.err AnalyticFitChart.effC PositiveFitAtlas.lam PositiveFitAtlas.fit
    dsimp only [Cl,Ck,PositiveFitAtlas.pt]
    ring
  rw [hEq]
  calc
    |term h+coeff (f h)*A.chart.slope h| ≤ |term h|+|coeff (f h)*A.chart.slope h| :=
      abs_add_le _ _
    _ = |term h|+|coeff (f h)| * |A.chart.slope h| := by rw [abs_mul]
    _ ≤ M+M*|A.chart.slope h| := add_le_add hT.le
      (mul_le_mul_of_nonneg_right hC.le (abs_nonneg _))
    _ = M*(1+|A.chart.slope h|) := by ring


set_option maxHeartbeats 600000 in
include B in
/-- Proposition 6.4, Step 3. Positive fitted axis curvature on the left
forces a nonnegative width derivative there. -/
theorem conditional_axis_sign (ht : 0 < t) (htc : t < cap)
    (hQ : ∀ u ∈ Ioo 0 cap, 0 ≤ A.q u → 0 < A.dq u)
    (hK0 : 0 < B.axisCurv B.r0) :
    0 ≤ deriv B.axisCurv B.r0 := by
  have hΦ (h : ℝ) (hh : h ∈ Ioo 0 t) (hK : 0 < A.curv h t) :
      A.error h t < 0 ∧ A.curv h t < A.q t :=
    A.conditional_arc hh.1 hh.2 htc hK
      (fun u hu => hQ u ⟨hh.1.trans_le hu.1,hu.2.trans_lt htc⟩)
  have hKevent : ∀ᶠ h in 𝓝[>] (0:ℝ), 0 < A.curv h t :=
    B.axis_curvature_limit (lt_mem_nhds hK0)
  have hKall (h : ℝ) (hh : h ∈ Ioo 0 t) : 0 < A.curv h t := by
    have hex : ∃ a ∈ Ioo (0:ℝ) h, 0 < A.curv a t := by
      have he : ∀ᶠ a in 𝓝[>] (0:ℝ), a ∈ Ioo 0 h ∧ 0 < A.curv a t := by
        filter_upwards [Ioo_mem_nhdsGT hh.1,hKevent] with a ha hP
        exact ⟨ha,hP⟩
      exact he.exists
    obtain ⟨a,ha,hP⟩ := hex
    refine positive_curvature_forward (K := fun u => A.curv u t)
      (dK := fun u => -A.chart.effC (A.pt u t)*A.error u t) ha.2 hP
      (fun u hu => A.curvature_base_der (ha.1.trans_le hu.1) (hu.2.trans_lt hh.2) htc) ?_
    intro u hu hKu
    have hm : u ∈ Ioo 0 t := ⟨ha.1.trans_le hu.1,hu.2.trans_lt hh.2⟩
    have hp := A.regular u t hm.1 hm.2 htc
    have hr := (A.chart.domain _ hp).1
    have hC : 0 < A.chart.effC (A.pt u t) := div_pos (R_pos hr) (G_pos hr)
    exact mul_pos_of_neg_of_neg (neg_neg_of_pos hC) (hΦ u hm hKu).1
  have hQT : 0 < A.q t :=
    (hKall (t/2) ⟨half_pos ht,half_lt_self ht⟩).trans
      (hΦ (t/2) ⟨half_pos ht,half_lt_self ht⟩ (hKall _ ⟨half_pos ht,half_lt_self ht⟩)).2
  have he : ∀ᶠ u in 𝓝 t, u ∈ Ioo 0 cap ∧ 0 < A.q u := by
    have hc := (A.qDer t ⟨ht,htc⟩).continuousAt
    filter_upwards [Ioo_mem_nhds ht htc,hc.eventually (lt_mem_nhds hQT)] with u hu hqu
    exact ⟨hu,hqu⟩
  obtain ⟨a,b,hab,hSub⟩ := mem_nhds_iff_exists_Ioo_subset.mp he
  let hSeed := (a+t)/2
  let U := (t+b)/2
  have hSeedMem : hSeed ∈ Ioo a b := ⟨by dsimp [hSeed]; linarith [hab.1],
    by dsimp [hSeed]; linarith [hab.1,hab.2]⟩
  have hUMem : U ∈ Ioo a b := ⟨by dsimp [U]; linarith [hab.1,hab.2],
    by dsimp [U]; linarith [hab.2]⟩
  have hSeedPos := (hSub hSeedMem).1.1
  have hSeedLt : hSeed<t := by dsimp [hSeed]; linarith [hab.1]
  have htU : t<U := by dsimp [U]; linarith [hab.2]
  have hUCap := (hSub hUMem).1.2
  have hq : StrictMonoOn A.q (Icc hSeed U) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc hSeed U) (A.q_continuousOn hSeedPos hUCap)
    intro u hu
    rw [interior_Icc] at hu
    have hm := hSub (show u ∈ Ioo a b from ⟨hSeedMem.1.trans hu.1,hu.2.trans hUMem.2⟩)
    rw [(A.qDer u hm.1).deriv]
    exact hQ u hm.1 hm.2.le
  have hSeedP := A.convex_seed hSeedPos hSeedLt htU hUCap hq
  refine transport_axis_nonneg (p := fun u => A.widthDerivative u t) (T := fun u => A.T u t)
    (source := fun u => A.source u t) hSeedPos ?_ hSeedP ?_ ?_ ?_ (B.axis_width_derivative_limit ht htc)
  · intro u hu
    exact (A.widthDerivative_base_der hu.1 (hu.2.trans_lt hSeedLt) htc).continuousAt.continuousWithinAt
  · intro u hu
    exact (A.T_base_continuousAt hu.1 (hu.2.trans_lt hSeedLt) htc).continuousWithinAt
  · intro u hu
    exact A.widthDerivative_base_der hu.1 (hu.2.trans hSeedLt) htc
  · intro u hu
    have hM : u ∈ Ioo 0 t := ⟨hu.1,hu.2.trans hSeedLt⟩
    exact A.convex_source hM.1 hM.2 htc (hΦ u hM (hKall u hM)).1.le

set_option maxHeartbeats 600000 in
include B in
/-- Proposition 6.4, Step 1, including the strict derivative at the
axis. All estimates are derived from true axis endpoint limits. -/
theorem right_axis_sign (ht : 0 < t) (htc : t < cap)
    (hQpos : ∀ u ∈ Ioo 0 cap, 0 < A.q u)
    (hQneg : ∀ u ∈ Ioo 0 cap, A.dq u < 0) :
    0 < B.axisCurv B.r0 ∧ deriv B.axisCurv B.r0 < 0 := by
  have hQ {h u : ℝ} (hh : 0 < h) (hu : u < cap) : StrictAntiOn A.q (Icc h u) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc h u) (A.q_continuousOn hh hu)
    intro x hx
    rw [interior_Icc] at hx
    have hX : x ∈ Ioo 0 cap := ⟨hh.trans hx.1,hx.2.trans hu⟩
    rw [(A.qDer x hX).deriv]
    exact hQneg x hX
  have hR (h : ℝ) (hh : h ∈ Ioo 0 t) :
      A.q t < A.curv h t ∧ A.curv h t < A.q h ∧ 0 < A.error h t :=
    A.concave_arc hh.1 hh.2 htc (hQ hh.1 htc)
  have hQ0 := hQpos t ⟨ht,htc⟩
  have hAxis : A.q t ≤ B.axisCurv B.r0 := by
    apply ge_of_tendsto B.axis_curvature_limit
    filter_upwards [Ioo_mem_nhdsGT ht] with h hh
    exact (hR h hh).1.le
  refine ⟨hQ0.trans_le hAxis,?_⟩
  obtain ⟨C,hBound⟩ := B.transport_eventual_bound ht htc
  obtain ⟨ε,hε,hεB⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hBound
  let b := min ε t/2
  have hb : 0 < b := half_pos (lt_min hε ht)
  have hbε : b < ε := (half_lt_self (lt_min hε ht)).trans_le (min_le_left ..)
  have hbt : b < t := (half_lt_self (lt_min hε ht)).trans_le (min_le_right ..)
  have hbc := hbt.trans htc
  have hSeed : A.widthDerivative b t ≤ 0 := by
    let U := (t+cap)/2
    have htU : t<U := by dsimp [U]; linarith
    have hUc : U<cap := by dsimp [U]; linarith
    exact A.concave_seed hb hbt htU hUc (hQ hb hUc)
  have hUpper (u : ℝ) (hu : u ∈ Ioo 0 b) :
      A.chart.slope u ≤ A.chart.slope b := by
    have hD (x : ℝ) (hx : x ∈ Icc u b) : HasDerivAt A.chart.slope (A.q x) x :=
      A.slopeDer x ⟨hu.1.trans_le hx.1,hx.2.trans_lt hbc⟩
    have hm : StrictMonoOn A.chart.slope (Icc u b) := by
      apply strictMonoOn_of_deriv_pos (convex_Icc u b)
        (fun x hx => (hD x hx).continuousAt.continuousWithinAt)
      intro x hx
      rw [interior_Icc] at hx
      rw [(hD x (Ioo_subset_Icc_self hx)).deriv]
      exact hQpos x ⟨hu.1.trans hx.1,hx.2.trans hbc⟩
    exact (hm ⟨le_rfl,hu.2.le⟩ ⟨hu.2.le,le_rfl⟩ hu.2).le
  have hSlope : IntervalIntegrable A.chart.slope MeasureTheory.volume 0 b := by
    have hh := axis_slope_intervalIntegrable (φ := -A.profile)
      (k := -A.chart.slope) (L := A.chart.slope b) hb
      ((A.profileContAtAxis b ⟨hb,hbc⟩).neg)
      (fun u hu => (A.profileDer u ⟨hu.1,hu.2.trans hbc⟩).neg)
      (fun u hu => neg_le_neg (hUpper u hu))
    simpa only [neg_neg] using hh.neg
  have hTc : ContinuousOn (fun u => A.T u t) (Ioo 0 b) := fun u hu =>
    (A.T_base_continuousAt hu.1 (hu.2.trans hbt) htc).continuousWithinAt
  have hTInt := axis_transport_coefficient_intervalIntegrable hb hSlope hTc
    (fun u hu => hεB ⟨hu.1,hu.2.trans hbε⟩)
  let p (u : ℝ) := if 0<u then -A.widthDerivative u t else -deriv B.axisCurv B.r0
  have hp0 : p 0 = -deriv B.axisCurv B.r0 := by simp [p]
  have hp : ContinuousOn p (Icc 0 b) := contOn_extend_top
    (fun u hu => (A.widthDerivative_base_der hu.1 (hu.2.trans_lt hbt) htc).continuousAt.neg)
    (B.axis_width_derivative_limit ht htc).neg
  have hpB : 0 ≤ p b := by simpa [p,hb] using neg_nonneg.mpr hSeed
  have hSource (u : ℝ) (hu : u ∈ Ioo 0 b) : 0 < -A.source u t := by
    have hR' := hR u ⟨hu.1,hu.2.trans hbt⟩
    exact A.concave_source_strict hu.1 (hu.2.trans hbt) htc hR'.2.2 (hQ0.trans hR'.1).ne'
  have hpDer (u : ℝ) (hu : u ∈ Ioo 0 b) :
      HasDerivAt p (A.T u t*p u-(-A.source u t)) u := by
    have hd := FixedTop.locally_extend_deriv (c := -deriv B.axisCurv B.r0) hu.1
      (A.widthDerivative_base_der hu.1 (hu.2.trans hbt) htc).neg
    simp only [p,ite_eq_left hu.1]
    convert hd using 1
    ring
  have hn := transport_axis_pos_of_strict_source
    (p := p) (T := fun u => A.T u t) (source := fun u => -A.source u t)
    hb hp hpB hTc hTInt hpDer (fun _ hu => (hSource _ hu).le)
    ⟨b/2,⟨half_pos hb,half_lt_self hb⟩,hSource (b/2) ⟨half_pos hb,half_lt_self hb⟩⟩
  rw [hp0] at hn
  exact neg_pos.mp hn

end AxisFitGeometry
end Perko.ArcComparison
