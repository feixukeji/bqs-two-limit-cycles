import Perko.FitSeed

/-! Commuting the fit transport with the width derivative in a local
analytic arc chart. The analytic hypothesis is imposed on the local
data only; it does not require extending the original profile past a
finite potential boundary. -/

namespace Perko.QuadraticModel

open OAI.QuinticLienard
open QuadraticCoordinates QuadraticFit PartialCalculus
open Filter Set
open scoped Topology ContDiff

/-- Restrict a two-variable derivative to a fixed-top characteristic
h ↦ (h,r(h)). -/
theorem along_top_derivative {f : ℝ × ℝ → ℝ} {r : ℝ → ℝ} {h α : ℝ}
    (hf : DifferentiableAt ℝ f (h,r h)) (hr : HasDerivAt r (-α) h) :
    HasDerivAt (fun u => f (u,r u)) (advect α f (h,r h)) h := by
  have hd := hf.hasFDerivAt.comp_hasDerivAt h ((hasDerivAt_id h).prodMk hr)
  rw [fderiv_pair] at hd
  simpa only [Function.comp_def,id_eq,one_mul,advect,neg_mul,sub_eq_add_neg] using hd

/-- Differentiate the curvature transport in r. This is the analytic
version of the characteristic variation in Lemma 5.16. -/
theorem differentiated_transport
    {α K C e : ℝ × ℝ → ℝ} {q : ℝ × ℝ}
    (hα : DifferentiableAt ℝ α q) (hK : ContDiffAt ℝ ω K q)
    (hC : DifferentiableAt ℝ C q) (he : DifferentiableAt ℝ e q)
    (hD : ∀ᶠ u in 𝓝 q, advect (α u) K u = -C u*e u) :
    advect (α q) (second K) q - second α q*second K q =
      -second C q*e q-C q*second e q := by
  have hKD := second_hasDerivAt ((first_contDiffAt hK).differentiableAt (by simp))
  rw [← mixed_comm hK] at hKD
  have hKDD := second_hasDerivAt ((second_contDiffAt hK).differentiableAt (by simp))
  have hl := hKD.sub ((second_hasDerivAt hα).mul hKDD)
  have hr := (second_hasDerivAt hC).neg.mul (second_hasDerivAt he)
  have hE : ∀ᶠ s in 𝓝 q.2,
      first K (q.1,s)-α (q.1,s)*second K (q.1,s) = -(C (q.1,s))*e (q.1,s) := by
    have hu : ContinuousAt (fun s : ℝ => (q.1,s)) q.2 :=
      continuousAt_const.prodMk continuousAt_id
    simpa only [advect,Prod.mk.eta] using hu.eventually hD
  have hh := hl.unique (hr.congr_of_eventuallyEq hE)
  change first (second K) q - (second α q*second K q + α q*second (second K) q) =
    -second C q*e q + (-C q)*second e q at hh
  unfold advect
  linarith only [hh]

/-- Version (5.20) ready for any analytic actual fit chart. The term
partialC_r is the derivative with model coefficients fixed. The
assumptions hCr and he_r are the ordinary chain rule and the fact that
the underlying branch slope is independent of width. -/
theorem analytic_curvature_width_transport
    {α K C e : ℝ × ℝ → ℝ} {q : ℝ × ℝ}
    {P Q Clam Ckap partialC_r lambda_r : ℝ}
    (hα : DifferentiableAt ℝ α q) (hK : ContDiffAt ℝ ω K q)
    (hC : DifferentiableAt ℝ C q) (he : DifferentiableAt ℝ e q)
    (hD : ∀ᶠ u in 𝓝 q, advect (α u) K u = -C u*e u)
    (hP : P ≠ 0) (hL : P*lambda_r+Q*second K q=0)
    (hCr : second C q = Clam*lambda_r+Ckap*second K q+partialC_r)
    (he_r : second e q = lambda_r) :
    advect (α q) (second K) q =
      (second α q+C q*Q/P-(Ckap-Clam*Q/P)*e q)*second K q-partialC_r*e q := by
  have hD' := differentiated_transport hα hK hC he hD
  rw [hCr,he_r] at hD'
  exact curvature_width_transport_algebra hP hL hD'


/-- Analytic actual data on any open positive-level chart. This is the
local output needed from the actual two-parameter endpoint family. -/
structure AnalyticFitChart (U : Set (ℝ × ℝ)) where
  M : ℝ × ℝ → ℝ
  v : ℝ × ℝ → ℝ
  slope : ℝ → ℝ
  open_domain : IsOpen U
  domain : ∀ p ∈ U, 0 < p.2 ∧ |M p| < p.2 ∧ |v p| < 1
  Mreg : ∀ p ∈ U, ContDiffAt ℝ ω M p
  vreg : ∀ p ∈ U, ContDiffAt ℝ ω v p
  slopeReg : ∀ p ∈ U, DifferentiableAt ℝ slope p.1
  widthEq : ∀ p ∈ U, second M p=v p
  midpointTransport : ∀ p ∈ U, advect (p.2/(p.2^2-M p^2)) M p =
    M p/(p.2^2-M p^2)-slope p.1
  vTransport : ∀ p ∈ U, advect (p.2/(p.2^2-M p^2)) v p =
    -2*M p*p.2*(1-v p^2)/(p.2^2-M p^2)^2

noncomputable def modelCoefficient (q : (ℝ × ℝ) × ℝ) := R q/G q

theorem modelCoefficient_analytic {d k r : ℝ} (hr : 0 < r) :
    ContDiffAt ℝ ω modelCoefficient ((d,k),r) := by
  unfold modelCoefficient G
  exact (R_analytic hr).div
    (((P_analytic hr).mul (S_analytic hr)).sub ((Q_analytic hr).mul (R_analytic hr)))
    (G_pos hr).ne'

theorem coefficient_width_nonpos {d k r : ℝ} (hr : 0 < r) :
    direction ((0,0),1) modelCoefficient ((d,k),r) ≤ 0 := by
  have h := slice_r ((modelCoefficient_analytic (d:=d) (k:=k) hr).differentiableAt (by simp))
  rw [←h.deriv]
  exact coefficient_deriv_nonpos hr

theorem coefficient_width_neg {d k r : ℝ} (hr : 0 < r) (hk : k ≠ 0) :
    direction ((0,0),1) modelCoefficient ((d,k),r) < 0 := by
  have h := slice_r ((modelCoefficient_analytic (d:=d) (k:=k) hr).differentiableAt (by simp))
  rw [←h.deriv]
  exact coefficient_deriv_neg hr hk

namespace AnalyticFitChart

variable {U : Set (ℝ × ℝ)} (A : AnalyticFitChart U)

noncomputable def lam : ℝ × ℝ → ℝ := actualSlope A.M A.v
noncomputable def curv : ℝ × ℝ → ℝ := actualCurvature A.M A.v
noncomputable def fit (p : ℝ × ℝ) := ((A.lam p,A.curv p),p.2)
noncomputable def alpha (p : ℝ × ℝ) := p.2/(p.2^2-A.M p^2)
noncomputable def effC (p : ℝ × ℝ) := modelCoefficient (A.fit p)
noncomputable def err (p : ℝ × ℝ) := A.lam p-A.slope p.1

private theorem parameters_analytic {p : ℝ × ℝ} (hp : p ∈ U) :
    ContDiffAt ℝ ω (fun q : ℝ × ℝ => ((q.2,A.M q),A.v q)) p :=
  (contDiffAt_snd.prodMk (A.Mreg p hp)).prodMk (A.vreg p hp)

theorem lam_analytic {p : ℝ × ℝ} (hp : p ∈ U) : ContDiffAt ℝ ω A.lam p := by
  have ⟨hr,hM,hv⟩ := A.domain p hp
  exact (fitD_analytic hr hM hv).comp (f := fun q : ℝ × ℝ => ((q.2,A.M q),A.v q))
    p (A.parameters_analytic hp)

theorem curv_analytic {p : ℝ × ℝ} (hp : p ∈ U) : ContDiffAt ℝ ω A.curv p := by
  have ⟨hr,hM,hv⟩ := A.domain p hp
  exact (fitK_analytic hr hM hv).comp (f := fun q : ℝ × ℝ => ((q.2,A.M q),A.v q))
    p (A.parameters_analytic hp)

theorem alpha_analytic {p : ℝ × ℝ} (hp : p ∈ U) : ContDiffAt ℝ ω A.alpha p := by
  have ⟨hr,hM,_⟩ := A.domain p hp
  have hn : p.2^2-A.M p^2 ≠ 0 := by
    have h := abs_lt.mp hM
    nlinarith [mul_pos (sub_pos.mpr h.2) (show 0 < p.2+A.M p by linarith)]
  unfold alpha
  exact contDiffAt_snd.div ((contDiffAt_snd.pow 2).sub ((A.Mreg p hp).pow 2)) hn

theorem effC_analytic {p : ℝ × ℝ} (hp : p ∈ U) : ContDiffAt ℝ ω A.effC p := by
  have hr := (A.domain p hp).1
  exact (modelCoefficient_analytic (d:=A.lam p) (k:=A.curv p) hr).comp
    (f := A.fit) (g := modelCoefficient) p
    (((A.lam_analytic hp).prodMk (A.curv_analytic hp)).prodMk contDiffAt_snd)

theorem width_fit_derivs {p : ℝ × ℝ} (hp : p ∈ U) :
    P (A.fit p)*second A.lam p+Q (A.fit p)*second A.curv p=0 ∧
      advect (A.alpha p) A.curv p = -A.effC p*A.err p := by
  rcases p with ⟨h,r⟩
  have ⟨hr,hM,hv⟩ := A.domain _ hp
  have hFit := actual_fit_transport (h := h) (r := r) (k := A.slope h) hr
    ((A.Mreg _ hp).differentiableAt (by simp))
    ((A.vreg _ hp).differentiableAt (by simp)) hM hv (A.widthEq _ hp)
    (A.midpointTransport _ hp) (A.vTransport _ hp)
  refine ⟨hFit.1,?_⟩
  have h₂ := hFit.2.2
  change advect (A.alpha (h,r)) A.curv (h,r) =
    -R (A.fit (h,r))*A.err (h,r)/G (A.fit (h,r)) at h₂
  unfold effC modelCoefficient
  rw [h₂]
  ring

/-- Genuine fitted-model coefficient chain rule, at fixed base. -/
theorem effC_width_derivative {p : ℝ × ℝ} (hp : p ∈ U) :
    second A.effC p =
      direction ((1,0),0) modelCoefficient (A.fit p) * second A.lam p +
      direction ((0,1),0) modelCoefficient (A.fit p) * second A.curv p +
      direction ((0,0),1) modelCoefficient (A.fit p) := by
  have hr := (A.domain p hp).1
  have hl := second_hasDerivAt ((A.lam_analytic hp).differentiableAt (by simp))
  have hk := second_hasDerivAt ((A.curv_analytic hp).differentiableAt (by simp))
  have hc := ((modelCoefficient_analytic (d := A.lam p) (k := A.curv p) hr).differentiableAt (by simp)).hasFDerivAt
  have h := hc.comp_hasDerivAt (f := fun r => A.fit (p.1,r)) p.2
    ((hl.prodMk hk).prodMk (hasDerivAt_id p.2))
  rw [fderiv_model] at h
  have he := (second_hasDerivAt ((A.effC_analytic hp).differentiableAt (by simp))).unique h
  simpa only [fit,Prod.mk.eta,mul_comm,one_mul,mul_one,add_comm,add_left_comm,add_assoc] using he

theorem err_width_derivative {p : ℝ × ℝ} (hp : p ∈ U) :
    second A.err p=second A.lam p := by
  have h := second_hasDerivAt ((A.lam_analytic hp).differentiableAt (by simp))
  have he := (h.sub_const (A.slope p.1))
  have hs : DifferentiableAt ℝ A.err p :=
    ((A.lam_analytic hp).differentiableAt (by simp)).sub ((A.slopeReg p hp).comp p differentiableAt_fst)
  exact (second_hasDerivAt hs).unique he

/-- Formula (5.20) for a genuine fitted model on an analytic actual arc
chart. The model coefficient supplies all three partial derivatives. -/
theorem actual_width_equation {p : ℝ × ℝ} (hp : p ∈ U) :
    let fit := A.fit p
    let Clam := direction ((1,0),0) modelCoefficient fit
    let Ckap := direction ((0,1),0) modelCoefficient fit
    let Cr := direction ((0,0),1) modelCoefficient fit
    advect (A.alpha p) (second A.curv) p =
      (second A.alpha p+A.effC p*Q fit/P fit-(Ckap-Clam*Q fit/P fit)*A.err p)*second A.curv p-
      Cr*A.err p := by
  intro fit Clam Ckap Cr
  have hα := (A.alpha_analytic hp).differentiableAt (by simp)
  have hC := (A.effC_analytic hp).differentiableAt (by simp)
  have he : DifferentiableAt ℝ A.err p :=
    ((A.lam_analytic hp).differentiableAt (by simp)).sub ((A.slopeReg p hp).comp p differentiableAt_fst)
  have hLoc : ∀ᶠ q in 𝓝 p, advect (A.alpha q) A.curv q = -A.effC q*A.err q := by
    filter_upwards [A.open_domain.mem_nhds hp] with q hq
    exact (A.width_fit_derivs hq).2
  have hP : P fit ≠ 0 := (QuadraticVariation.P_pos (A.domain p hp).1).ne'
  exact analytic_curvature_width_transport hα (A.curv_analytic hp) hC he hLoc hP
    (A.width_fit_derivs hp).1 (A.effC_width_derivative hp) (A.err_width_derivative hp)

/-- Sign of the source in a convex actual arc comparison. -/
theorem convex_transport_source_nonneg {p : ℝ × ℝ} (hp : p ∈ U)
    (he : A.err p ≤ 0) : 0 ≤ direction ((0,0),1) modelCoefficient (A.fit p)*A.err p :=
  mul_nonneg_of_nonpos_of_nonpos (coefficient_width_nonpos (A.domain p hp).1) he

/-- Reflected source used for the strict right-axis estimate. -/
theorem concave_reflected_source_pos {p : ℝ × ℝ} (hp : p ∈ U)
    (he : 0 < A.err p) (hK : A.curv p ≠ 0) :
    0 < -(direction ((0,0),1) modelCoefficient (A.fit p)*A.err p) :=
  neg_pos.mpr (mul_neg_of_neg_of_pos (coefficient_width_neg (A.domain p hp).1 hK) he)


/-- The transport of the fitted intercept along a fixed actual top,
formula (5.26). -/
theorem along_top_intercept_derivative {r : ℝ → ℝ} {h d : ℝ}
    (hp : (h,r h) ∈ U) (hr : HasDerivAt r (-A.alpha (h,r h)) h) :
    let a := A.fit (h,r h)
    HasDerivAt (fun u => A.lam (u,r u)-u*A.curv (u,r u)-d)
      ((S a+h*R a)/G a*A.err (h,r h)) h := by
  intro a
  have ⟨hrp,hMc,hvc⟩ := A.domain _ hp
  have hFit := actual_fit_transport (h := h) (r := r h) (k := A.slope h) hrp
    ((A.Mreg _ hp).differentiableAt (by simp)) ((A.vreg _ hp).differentiableAt (by simp))
    hMc hvc (A.widthEq _ hp) (A.midpointTransport _ hp) (A.vTransport _ hp)
  have hL := along_top_derivative ((A.lam_analytic hp).differentiableAt (by simp)) hr
  have hK := along_top_derivative ((A.curv_analytic hp).differentiableAt (by simp)) hr
  have hTransport := (hL.sub ((hasDerivAt_id h).mul hK)).sub_const d
  simp only [id_eq,one_mul] at hTransport
  change HasDerivAt (fun u => A.lam (u,r u)-u*A.curv (u,r u)-d)
    (advect (A.alpha (h,r h)) A.lam (h,r h) -
      (A.curv (h,r h)+h*advect (A.alpha (h,r h)) A.curv (h,r h))) h at hTransport
  have hL' : advect (A.alpha (h,r h)) A.lam (h,r h) - A.curv (h,r h) =
    S a*A.err (h,r h)/G a := hFit.2.1
  have hK' : advect (A.alpha (h,r h)) A.curv (h,r h) =
    -R a*A.err (h,r h)/G a := hFit.2.2
  rw [hK'] at hTransport
  convert hTransport using 1
  have hG : G a ≠ 0 := (G_pos hrp).ne'
  field_simp [hG] at hL' ⊢
  linear_combination -hL'

end AnalyticFitChart

end Perko.QuadraticModel
