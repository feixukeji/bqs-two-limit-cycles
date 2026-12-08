import Perko.AnalyticFitTransport

/-! Combine the local actual endpoint charts and the fixed-peak
comparison. The atlas carries actual scalar half-orbit data, not
fitted-curvature sign assumptions. -/

namespace Perko.ArcComparison

open OAI.QuinticLienard
open QuadraticCoordinates QuadraticFit PartialCalculus
open Perko.QuadraticModel
open Filter Set
open scoped Topology ContDiff

structure PositiveFitAtlas (cap : ℝ) where
  U : Set (ℝ × ℝ)
  chart : AnalyticFitChart U
  profile : ℝ → ℝ
  q : ℝ → ℝ
  dq : ℝ → ℝ
  r : ℝ → ℝ → ℝ
  rt : ℝ → ℝ → ℝ
  regular : ∀ h t, 0 < h → h < t → t < cap → (h,r h t) ∈ U
  widthBaseDer : ∀ h t, 0 < h → h < t → t < cap →
    HasDerivAt (fun u => r u t) (-chart.alpha (h,r h t)) h
  widthTopDer : ∀ h t, 0 < h → h < t → t < cap →
    HasDerivAt (r h) (rt h t) t ∧ 0 < rt h t
  qDer : ∀ u ∈ Ioo 0 cap, HasDerivAt q (dq u) u
  slopeDer : ∀ u ∈ Ioo 0 cap, HasDerivAt chart.slope (q u) u
  profileDer : ∀ u ∈ Ioo 0 cap, HasDerivAt profile (chart.slope u) u
  profileContAtAxis : ∀ b ∈ Ioo 0 cap, ContinuousOn profile (Icc 0 b)
  fixedTop : ∀ h t, 0 < h → h < t → t < cap →
    ∃ d : FixedTop (r h t),
      d.height 0=t ∧ d.height (r h t)=h ∧ d.q=q ∧ d.slope (r h t)=chart.slope h ∧
      r h t*d.ratio (r h t)=chart.M (h,r h t) ∧ d.v (r h t)=chart.v (h,r h t)

namespace PositiveFitAtlas

variable {cap : ℝ} (A : PositiveFitAtlas cap)

def pt (h t : ℝ) := (h,A.r h t)
noncomputable def curv (h t : ℝ) := A.chart.curv (A.pt h t)
noncomputable def lam (h t : ℝ) := A.chart.lam (A.pt h t)
noncomputable def widthDerivative (h t : ℝ) := second A.chart.curv (A.pt h t)
noncomputable def fit (h t : ℝ) := A.chart.fit (A.pt h t)
noncomputable def error (h t : ℝ) := A.chart.err (A.pt h t)
noncomputable def source (h t : ℝ) :=
  direction ((0,0),1) modelCoefficient (A.fit h t)*A.error h t

noncomputable def Tparam (p : ℝ × ℝ) :=
  let f := A.chart.fit p
  let Cl := direction ((1,0),0) modelCoefficient f
  let Ck := direction ((0,1),0) modelCoefficient f
  second A.chart.alpha p+A.chart.effC p*Q f/P f-(Ck-Cl*Q f/P f)*A.chart.err p

noncomputable def T (h t : ℝ) := A.Tparam (A.pt h t)

private theorem fit_eq {h t : ℝ} (hh : 0 < h) (hht : h < t) (ht : t < cap) :
    H (A.fit h t) = A.chart.M (A.pt h t) ∧ Hr (A.fit h t) = A.chart.v (A.pt h t) := by
  have ⟨hr,hM,hv⟩ := A.chart.domain _ (A.regular _ _ hh hht ht)
  exact fit_spec hr hM hv

theorem q_continuousOn {h t : ℝ} (hh : 0 < h) (ht : t < cap) :
    ContinuousOn A.q (Icc h t) := fun u hu =>
  (A.qDer u ⟨hh.trans_le hu.1,hu.2.trans_lt ht⟩).continuousAt.continuousWithinAt

theorem conditional_arc {h t : ℝ} (hh : 0 < h) (hht : h < t) (ht : t < cap)
    (hK : 0 < A.curv h t)
    (hq : ∀ u ∈ Icc h t, 0 ≤ A.q u → 0 < A.dq u) :
    A.error h t < 0 ∧ A.curv h t < A.q t := by
  obtain ⟨d,h0,hR,hQ,hS,hM,hV⟩ := A.fixedTop h t hh hht ht
  have hm := (A.fit_eq hh hht ht).1.trans hM.symm
  have hv := (A.fit_eq hh hht ht).2.trans hV.symm
  have hcond := d.conditional_fit (K := A.curv h t) (lam := A.lam h t) hK hm hv A.dq
    (by rw [h0,hR,hQ]; exact fun u hu => A.qDer u ⟨hh.trans_le hu.1,hu.2.trans_lt ht⟩)
    (by rw [h0,hR,hQ]; exact hq)
  rw [hS,hQ,h0] at hcond
  exact ⟨sub_neg.mpr hcond.1,hcond.2⟩

theorem convex_arc {h t : ℝ} (hh : 0 < h) (hht : h < t) (ht : t < cap)
    (hq : StrictMonoOn A.q (Icc h t)) :
    A.q h < A.curv h t ∧ A.curv h t < A.q t ∧ A.error h t < 0 := by
  obtain ⟨d,h0,hR,hQ,hS,hM,hV⟩ := A.fixedTop h t hh hht ht
  have hm := (A.fit_eq hh hht ht).1.trans hM.symm
  have hv := (A.fit_eq hh hht ht).2.trans hV.symm
  have hcond := d.convex_fit (K := A.curv h t) (lam := A.lam h t) hm hv
    (by rw [h0,hR,hQ]; exact A.q_continuousOn hh ht)
    (by rw [h0,hR,hQ]; exact hq)
  rw [hS,hQ,h0,hR] at hcond
  exact ⟨hcond.1,hcond.2.1,sub_neg.mpr hcond.2.2⟩

theorem concave_arc {h t : ℝ} (hh : 0 < h) (hht : h < t) (ht : t < cap)
    (hq : StrictAntiOn A.q (Icc h t)) :
    A.q t < A.curv h t ∧ A.curv h t < A.q h ∧ 0 < A.error h t := by
  obtain ⟨d,h0,hR,hQ,hS,hM,hV⟩ := A.fixedTop h t hh hht ht
  have hm := (A.fit_eq hh hht ht).1.trans hM.symm
  have hv := (A.fit_eq hh hht ht).2.trans hV.symm
  have hcond := d.concave_fit (K := A.curv h t) (lam := A.lam h t) hm hv
    (by rw [h0,hR,hQ]; exact A.q_continuousOn hh ht)
    (by rw [h0,hR,hQ]; exact hq)
  rw [hS,hQ,h0,hR] at hcond
  exact ⟨hcond.1,hcond.2.1,sub_pos.mpr hcond.2.2⟩

theorem curvature_base_der {h t : ℝ} (hh : 0 < h) (hht : h < t) (ht : t < cap) :
    HasDerivAt (fun u => A.curv u t) (-A.chart.effC (A.pt h t)*A.error h t) h := by
  have hp := A.regular h t hh hht ht
  have hd := along_top_derivative ((A.chart.curv_analytic hp).differentiableAt (by simp))
    (A.widthBaseDer h t hh hht ht)
  rwa [(A.chart.width_fit_derivs hp).2] at hd

theorem widthDerivative_base_der {h t : ℝ} (hh : 0 < h) (hht : h < t) (ht : t < cap) :
    HasDerivAt (fun u => A.widthDerivative u t)
      (A.T h t*A.widthDerivative h t-A.source h t) h := by
  have hp := A.regular h t hh hht ht
  have hp' := (second_contDiffAt (A.chart.curv_analytic hp)).differentiableAt (by simp)
  have hd := along_top_derivative hp' (A.widthBaseDer h t hh hht ht)
  rw [A.chart.actual_width_equation hp] at hd
  exact hd

theorem curvature_top_der {h t : ℝ} (hh : 0 < h) (hht : h < t) (ht : t < cap) :
    HasDerivAt (A.curv h) (A.widthDerivative h t*A.rt h t) t := by
  have hp := A.regular h t hh hht ht
  have h := second_hasDerivAt ((A.chart.curv_analytic hp).differentiableAt (by simp))
  exact h.comp (h := A.r _) (h₂ := fun u => A.chart.curv (_,u)) t (A.widthTopDer _ _ hh hht ht).1

theorem widthDeriv_top_continuous {h t : ℝ} (hh : 0 < h) (hht : h < t) (ht : t < cap) :
    ContinuousAt (A.widthDerivative h) t := by
  have hp := A.regular h t hh hht ht
  have hw := (second_contDiffAt (A.chart.curv_analytic hp)).continuousAt
  have hpt : ContinuousAt (A.pt h) t :=
    continuousAt_const.prodMk (A.widthTopDer h t hh hht ht).1.continuousAt
  exact hw.comp (f := A.pt h) (g := second A.chart.curv) hpt

theorem Tparam_continuousAt {p : ℝ × ℝ} (hp : p ∈ A.U) :
    ContinuousAt A.Tparam p := by
  have hfit : ContinuousAt A.chart.fit p :=
    (((A.chart.lam_analytic hp).continuousAt.prodMk (A.chart.curv_analytic hp).continuousAt).prodMk continuousAt_snd)
  have hr := (A.chart.domain p hp).1
  have hP₀ : ContinuousAt P (A.chart.fit p) := (P_analytic hr).continuousAt
  have hQ₀ : ContinuousAt Q (A.chart.fit p) := (Q_analytic hr).continuousAt
  have hCl₀ : ContinuousAt (direction ((1,0),0) modelCoefficient) (A.chart.fit p) :=
    (direction_contDiffAt (modelCoefficient_analytic hr) _).continuousAt
  have hCk₀ : ContinuousAt (direction ((0,1),0) modelCoefficient) (A.chart.fit p) :=
    (direction_contDiffAt (modelCoefficient_analytic hr) _).continuousAt
  have hP : ContinuousAt (fun u => P (A.chart.fit u)) p := hP₀.comp (f:=A.chart.fit) hfit
  have hQ : ContinuousAt (fun u => Q (A.chart.fit u)) p := hQ₀.comp (f:=A.chart.fit) hfit
  have hCl : ContinuousAt (fun u => direction ((1,0),0) modelCoefficient (A.chart.fit u)) p :=
    hCl₀.comp (f:=A.chart.fit) hfit
  have hCk : ContinuousAt (fun u => direction ((0,1),0) modelCoefficient (A.chart.fit u)) p :=
    hCk₀.comp (f:=A.chart.fit) hfit
  have hPos : P (A.chart.fit p) ≠ 0 := (QuadraticVariation.P_pos hr).ne'
  have hE : ContinuousAt A.chart.err p :=
    (A.chart.lam_analytic hp).continuousAt.sub ((A.chart.slopeReg p hp).continuousAt.comp continuousAt_fst)
  have hAl : ContinuousAt (second A.chart.alpha) p := (second_contDiffAt (A.chart.alpha_analytic hp)).continuousAt
  unfold Tparam
  exact (hAl.add (((A.chart.effC_analytic hp).continuousAt.mul hQ).div hP hPos)).sub
    ((hCk.sub ((hCl.mul hQ).div hP hPos)).mul hE)

theorem T_base_continuousAt {h t : ℝ} (hh : 0 < h) (hht : h < t) (ht : t < cap) :
    ContinuousAt (fun u => A.T u t) h := by
  have hpt : ContinuousAt (fun u => A.pt u t) h :=
    continuousAt_id.prodMk (A.widthBaseDer h t hh hht ht).continuousAt
  exact (A.Tparam_continuousAt (A.regular h t hh hht ht)).comp
    (f := fun u : ℝ => A.pt u t) (g := A.Tparam) hpt

theorem convex_source {h t : ℝ} (hh : 0 < h) (hht : h < t) (ht : t < cap)
    (he : A.error h t ≤ 0) : 0 ≤ A.source h t :=
  A.chart.convex_transport_source_nonneg (A.regular h t hh hht ht) he

theorem concave_source_strict {h t : ℝ} (hh : 0 < h) (hht : h < t) (ht : t < cap)
    (he : 0 < A.error h t) (hK : A.curv h t ≠ 0) : 0 < -A.source h t :=
  A.chart.concave_reflected_source_pos (A.regular h t hh hht ht) he hK


/-- Local convexity supplies the initial sign on this actual top. -/
theorem convex_seed {h t U' : ℝ} (hh : 0 < h) (hht : h<t) (htU : t<U')
    (hU : U'<cap) (hMono : StrictMonoOn A.q (Icc h U')) :
    0 ≤ A.widthDerivative h t := by
  have hsub {a b : ℝ} (ha : h ≤ a) (hb : b ≤ U') : Icc a b ⊆ Icc h U' :=
    fun _ hz => ⟨ha.trans hz.1,hz.2.trans hb⟩
  have hq := (A.qDer t ⟨hh.trans hht,htU.trans hU⟩).continuousAt
  refine seed_nonneg_of_strict_fit (p:=A.widthDerivative) (K:=A.curv) (T:=A.T) (source:=A.source)
    (widthRate:=A.rt) hht htU (A.widthDeriv_top_continuous hh hht (htU.trans hU)) hq
    ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro u hu a ha
    exact (A.widthDerivative_base_der (hh.trans_le ha.1) (ha.2.trans_lt hu.1)
      (hu.2.trans hU)).continuousAt.continuousWithinAt
  · intro u hu a ha
    exact (A.T_base_continuousAt (hh.trans_le ha.1) (ha.2.trans_lt hu.1)
      (hu.2.trans hU)).continuousWithinAt
  · intro u hu a ha
    exact A.widthDerivative_base_der (hh.trans ha.1) (ha.2.trans hu.1) (hu.2.trans hU)
  · intro u hu a ha
    have he := (A.convex_arc (hh.trans ha.1) (ha.2.trans hu.1) (hu.2.trans hU)
      (hMono.mono (hsub ha.1.le hu.2.le))).2.2
    exact A.convex_source (hh.trans ha.1) (ha.2.trans hu.1) (hu.2.trans hU) he.le
  · intro u hu
    have hf := A.convex_arc (hh.trans hht) hu.1 (hu.2.trans hU)
      (hMono.mono (hsub hht.le hu.2.le))
    exact ⟨hf.1,hf.2.1⟩
  · intro u hu
    exact A.curvature_top_der (hh.trans hht) hu.1 (hu.2.trans hU)
  · intro u hu
    exact (A.widthTopDer _ _ (hh.trans hht) hu.1 (hu.2.trans hU)).2

/-- Reflected local concavity seed. The fit itself is unchanged;
the scalar transport is applied to its reflected curvature. -/
theorem concave_seed {h t U' : ℝ} (hh : 0 < h) (hht : h<t) (htU : t<U')
    (hU : U'<cap) (hMono : StrictAntiOn A.q (Icc h U')) :
    A.widthDerivative h t ≤ 0 := by
  have hsub {a b : ℝ} (ha : h ≤ a) (hb : b ≤ U') : Icc a b ⊆ Icc h U' :=
    fun _ hz => ⟨ha.trans hz.1,hz.2.trans hb⟩
  have hq := (A.qDer t ⟨hh.trans hht,htU.trans hU⟩).continuousAt.neg
  apply neg_nonneg.mp
  refine seed_nonneg_of_strict_fit (p:=fun a u => -A.widthDerivative a u)
    (K:=fun a u => -A.curv a u) (q:=fun a => -A.q a) (T:=A.T)
    (source:=fun a u => -A.source a u) (widthRate:=A.rt)
    hht htU (A.widthDeriv_top_continuous hh hht (htU.trans hU)).neg hq ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro u hu a ha
    exact (A.widthDerivative_base_der (hh.trans_le ha.1) (ha.2.trans_lt hu.1)
      (hu.2.trans hU)).continuousAt.neg.continuousWithinAt
  · intro u hu a ha
    exact (A.T_base_continuousAt (hh.trans_le ha.1) (ha.2.trans_lt hu.1)
      (hu.2.trans hU)).continuousWithinAt
  · intro u hu a ha
    convert (A.widthDerivative_base_der (hh.trans ha.1) (ha.2.trans hu.1) (hu.2.trans hU)).neg using 1
    ring
  · intro u hu a ha
    have he := (A.concave_arc (hh.trans ha.1) (ha.2.trans hu.1) (hu.2.trans hU)
      (hMono.mono (hsub ha.1.le hu.2.le))).2.2
    exact neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg
      (coefficient_width_nonpos (A.chart.domain _ (A.regular _ _
        (hh.trans ha.1) (ha.2.trans hu.1) (hu.2.trans hU))).1) he.le)
  · intro u hu
    have hf := A.concave_arc (hh.trans hht) hu.1 (hu.2.trans hU)
      (hMono.mono (hsub hht.le hu.2.le))
    exact ⟨neg_lt_neg hf.2.1,neg_lt_neg hf.1⟩
  · intro u hu
    convert (A.curvature_top_der (hh.trans hht) hu.1 (hu.2.trans hU)).neg using 1
    ring
  · intro u hu
    exact (A.widthTopDer _ _ (hh.trans hht) hu.1 (hu.2.trans hU)).2

end PositiveFitAtlas
end Perko.ArcComparison
