import OAI.Analysis.LienardCycles.GlobalFit
import OAI.Analysis.LienardCycles.PositiveFit
import OAI.Analysis.LienardCycles.PositiveTransport

/-! Interfaces to OpenAI's kernel-checked quadratic-comparison library.
These declarations give the coefficients and scope in the notation of
Sun–Li–Xia §§5.3–5.4. They do not assert that every C² profile is analytic. -/

namespace Perko.QuadraticModel

open OAI.QuinticLienard
open QuadraticCoordinates QuadraticFit PartialCalculus
open scoped Topology ContDiff
open Filter

noncomputable abbrev midpoint (d k r : ℝ) := H ((d,k),r)
noncomputable abbrev midpointDeriv (d k r : ℝ) := Hr ((d,k),r)
noncomputable abbrev determinant (d k r : ℝ) := G ((d,k),r)
noncomputable abbrev coefficient (d k r : ℝ) := R ((d,k),r) / determinant d k r
noncomputable abbrev fitSlope (r m v : ℝ) := fitD ((r,m),v)
noncomputable abbrev fitCurvature (r m v : ℝ) := fitK ((r,m),v)

/-- Global top-label parametrization (Lemma 5.6) in the equivalent
coordinate M/r in (-1,1), before applying artanh. -/
theorem reference_label_existsUnique {k r a : ℝ} (hr : 0 < r) (ha : |a| < 1) :
    ∃! z : ℝ, ReferenceCharacteristic.A ((z,k),r)=a := by
  obtain ⟨z,hz⟩ := reference_midpoint_exists (k := k) hr ha
  exact ⟨z,hz,fun z' hz' => (reference_midpoint_strictMono k hr).injective
    (hz'.trans hz.symm)⟩

theorem reference_label_positive_derivatives {z k r : ℝ} (hr : 0 < r) :
    0 < deriv (fun u => ReferenceCharacteristic.A ((u,k),r)) z ∧
    0 < deriv (fun u => ReferenceCharacteristic.J ((u,k),r)) z := by
  rw [(ReferenceCharacteristic.Az_hasDerivAt hr).deriv,
    (ReferenceCharacteristic.Jz_hasDerivAt hr).deriv]
  exact ⟨ReferenceCharacteristic.Az_pos hr, ReferenceCharacteristic.Jz_pos hr⟩

private theorem angle_surjective_on {t : ℝ} : ∃ a, |a| < 1 ∧ angle a = t := by
  let e := Real.exp (2*t)
  have he : 0 < e := Real.exp_pos _
  have hd : 0 < e+1 := by linarith
  let a := (e-1)/(e+1)
  have h₁ : 1+a = 2*e/(e+1) := by
    dsimp only [a]
    field_simp [hd.ne']; ring
  have h₂ : 1-a = 2/(e+1) := by
    dsimp only [a]
    field_simp [hd.ne']; ring
  have hp : 0 < 1+a := by rw [h₁]; positivity
  have hn : 0 < 1-a := by rw [h₂]; positivity
  refine ⟨a, abs_lt.mpr ⟨by linarith, by linarith⟩, ?_⟩
  have hquot : (1+a)/(1-a)=e := by
    rw [h₁,h₂]
    field_simp [hd.ne']
  unfold angle
  rw [← Real.log_div hp.ne' hn.ne', hquot, show Real.log e = 2*t from Real.log_exp _]
  ring

theorem reference_angle_bijective {k r : ℝ} (hr : 0 < r) :
    Function.Bijective (fun z => angle (ReferenceCharacteristic.A ((z,k),r))) := by
  constructor
  · intro x y hx
    have hxa : ReferenceCharacteristic.A ((x,k),r) ∈ Set.Ioo (-1 : ℝ) 1 :=
      abs_lt.mp (ReferenceCharacteristic.A_abs_lt hr)
    have hya : ReferenceCharacteristic.A ((y,k),r) ∈ Set.Ioo (-1 : ℝ) 1 :=
      abs_lt.mp (ReferenceCharacteristic.A_abs_lt hr)
    exact (reference_midpoint_strictMono k hr).injective (angle_strictMono.injOn hxa hya hx)
  · intro t
    obtain ⟨a,ha,hat⟩ := angle_surjective_on (t := t)
    obtain ⟨z,hz⟩ := reference_midpoint_exists (k := k) hr ha
    exact ⟨z, by change angle (ReferenceCharacteristic.A ((z,k),r)) = t; rw [hz,hat]⟩

/-- The fitted base slope increases with the prescribed relative midpoint.
This is the derivative sign in Lemma 5.6 written in the coordinate M/r;
artanh itself has positive derivative on this interval. -/
theorem reference_slope_ratio_derivative {k r a : ℝ} (hr : 0 < r) (ha : |a| < 1) :
    let z := label ((k,r),a)
    let d := ReferenceCharacteristic.Jz ((z,k),r) / ReferenceCharacteristic.Az ((z,k),r)
    0 < d ∧ HasDerivAt (fun b => ReferenceCharacteristic.J ((label ((k,r),b),k),r)) d a := by
  intro z d
  have hA := ReferenceCharacteristic.Az_pos (z := z) (k := k) hr
  have hJ := ReferenceCharacteristic.Jz_pos (z := z) (k := k) hr
  have hc : ContinuousAt (fun b : ℝ => label ((k,r),b)) a :=
    (label_analytic hr ha).continuousAt.comp (continuousAt_const.prodMk continuousAt_id)
  have hInv : ∀ᶠ b in 𝓝 a, ReferenceCharacteristic.A ((label ((k,r),b),k),r) = b := by
    filter_upwards [continuousAt_id.abs.eventually_lt continuousAt_const ha] with b hb
    exact label_spec hr hb
  have hlabel := HasDerivAt.of_local_left_inverse hc
    (ReferenceCharacteristic.Az_hasDerivAt (z := z) (k := k) hr) hA.ne' hInv
  refine ⟨div_pos hJ hA, ?_⟩
  simpa only [d, div_eq_mul_inv, Function.comp_def] using
    (ReferenceCharacteristic.Jz_hasDerivAt (z := z) (k := k) hr).comp a hlabel

/-- The fit of Lemma 5.8 exists and is unique for every finite admissible
(r,M,v). In particular the curvature parameter is not bounded in advance. -/
theorem fit_existsUnique {r m v : ℝ} (hr : 0 < r) (hm : |m| < r) (hv : |v| < 1) :
    ∃! p : ℝ × ℝ, midpoint p.1 p.2 r = m ∧ midpointDeriv p.1 p.2 r = v := by
  refine ⟨(fitSlope r m v, fitCurvature r m v), fit_spec hr hm hv, ?_⟩
  intro p hp
  obtain ⟨hd, hk⟩ := fit_unique hr hm hv hp.1 hp.2
  exact Prod.ext hd.symm hk.symm

/-- The inverse fit is analytic locally at every point of the open fit domain. -/
theorem fit_contDiffAt {r m v : ℝ} (hr : 0 < r) (hm : |m| < r) (hv : |v| < 1) :
    ContDiffAt ℝ ω (fun q : (ℝ × ℝ) × ℝ => (fitD q, fitK q)) ((r,m),v) :=
  (fitD_analytic hr hm hv).prodMk (fitK_analytic hr hm hv)

theorem model_in_domain {d k r : ℝ} (hr : 0 < r) :
    |midpoint d k r| < r ∧ |midpointDeriv d k r| < 1 :=
  ⟨H_abs_lt hr, Hr_abs_lt hr⟩

theorem model_jacobian_signs {d k r : ℝ} (hr : 0 < r) :
    0 < P ((d,k),r) ∧ 0 < Q ((d,k),r) ∧
    0 < R ((d,k),r) ∧ 0 < S ((d,k),r) ∧ 0 < determinant d k r :=
  ⟨QuadraticVariation.P_pos hr, QuadraticVariation.Q_pos hr,
    R_pos hr, S_pos hr, G_pos hr⟩

/-- Weak inequality of Lemma 5.13 for all real model parameters. -/
theorem coefficient_deriv_nonpos {d k r : ℝ} (hr : 0 < r) :
    deriv (coefficient d k) r ≤ 0 :=
  model_inequality hr

/-- Quotient derivative in Lemma 5.9, at fixed model parameters. -/
theorem coefficient_deriv_eq {d k r : ℝ} (hr : 0 < r) :
    deriv (coefficient d k) r = -(P ((d,k),r)*W ((d,k),r))/(G ((d,k),r))^2 := by
  have hG := G_pos (d := d) (k := k) hr
  have hd := (Rr_hasDerivAt (d := d) (k := k) hr).div (G_deriv hr) hG.ne'
  change deriv ((fun a => R ((d,k),a)) / (fun a => G ((d,k),a))) r = _
  rw [hd.deriv]
  have he :
      Rr ((d,k),r)*G ((d,k),r) -
        R ((d,k),r)*(P ((d,k),r)*Sr ((d,k),r)-Q ((d,k),r)*Rr ((d,k),r)) =
      -(P ((d,k),r)*W ((d,k),r)) := by dsimp [G,W]; ring
  rw [he]

/-- Strict part of Lemma 5.13. Fixed-parameter differentiation is essential. -/
theorem coefficient_deriv_neg {d k r : ℝ} (hr : 0 < r) (hk : k ≠ 0) :
    deriv (coefficient d k) r < 0 := by
  have hG := G_pos (d := d) (k := k) hr
  have hp := QuadraticVariation.P_pos (d := d) (k := k) hr
  have hW : 0 < W ((d,k),r) := by
    rcases lt_or_gt_of_ne hk with hn | hpos
    · rw [← W_reflection d k hr]
      exact W_pos_of_curvature_pos (neg_pos.mpr hn) hr
    · exact W_pos_of_curvature_pos hpos hr
  rw [coefficient_deriv_eq hr]
  exact div_neg_of_neg_of_pos (neg_neg_of_pos (mul_pos hp hW)) (sq_pos_of_ne_zero hG.ne')

/-- Derivative formula (5.7) for the conditional width derivative. -/
theorem conditional_v_curvature {k r m : ℝ} (hr : 0 < r) (hm : |m| < r) :
    HasDerivAt (fun a => conditionalV ((a,r),m))
      (G ((slope ((k,r),m),k),r) / P ((slope ((k,r),m),k),r)) k :=
  conditionalV_deriv hr hm

section AnalyticProfiles

variable {PType : Type*} [NormedAddCommGroup PType] [NormedSpace ℝ PType]
  [FiniteDimensional ℝ PType]
variable (Φ : PType × ℝ → ℝ) (hΦ : ∀ q, 0 < q.2 → ContDiffAt ℝ ω Φ q)
    (hloc : ∀ x : ArcFamilies.State PType, 0 < x.2.1 →
      ∃ f : ArcFamilies.State PType × ℝ → ArcFamilies.State PType,
      ContDiffAt ℝ ω f (x,0) ∧ ∀ᶠ q in 𝓝 (x,(0:ℝ)),
        f (q.1,0)=q.1 ∧ HasDerivAt (fun s => f (q.1,s)) (ArcFamilies.field Φ (f q)) q.2)
include hΦ hloc

/-- In the analytically parameterized positive-flow setting, fitting an exact
quadratic profile recovers its slope and curvature. -/
theorem fit_on_quadratic_profile {p : PType} {h r d k : ℝ}
    (hh : 0 < h) (hr : 0 < r)
    (hq : ∀ x, Φ (p,h+x)=Φ (p,h)+d*x+k*x^2/2) :
    PositiveFit.d Φ h r p = d ∧ PositiveFit.k Φ h r p = k :=
  PositiveFit.fit_quadratic Φ hΦ hloc hh hr hq

/-- Positive-level transport identities in the analytic-flow setting.
Each 'first' and 'second' denotes a coordinate partial derivative. -/
theorem transports {p : PType} {h r : ℝ} (hh : 0 < h) (hr : 0 < r) :
    let M := PositiveTransport.M Φ p
    let v := PositiveTransport.v Φ p
    let q := r^2 - M (h,r)^2
    (first M (h,r) - r/q*v (h,r) = M (h,r)/q-deriv (fun u => Φ (p,u)) h) ∧
    (first v (h,r) - r/q*second v (h,r) =
      -2*M (h,r)*r*(1-v (h,r)^2)/q^2) :=
  ⟨PositiveTransport.transport_midpoint Φ hΦ hloc hh hr,
   PositiveTransport.transport_v Φ hΦ hloc hh hr⟩

end AnalyticProfiles

/-- Algebraic part of (5.19), given the two actual matching identities. -/
theorem fit_transport_solve {P Q R S a b e : ℝ}
    (h₁ : P*a+Q*b=e) (h₂ : R*a+S*b=0) (hJ : P*S-Q*R ≠ 0) :
    a = S*e/(P*S-Q*R) ∧ b = -R*e/(P*S-Q*R) := by
  constructor
  · apply (eq_div_iff hJ).2
    linear_combination S*h₁-Q*h₂
  · apply (eq_div_iff hJ).2
    linear_combination P*h₂-R*h₁

end Perko.QuadraticModel
