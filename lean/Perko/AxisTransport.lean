import Perko.ActualComparison

/-! Scalar propagation to the axis and along heights. All open-branch
derivatives are separate from the continuous endpoint limits. -/

namespace Perko.ArcComparison

open Set Filter
open scoped Topology

/-- Backward form of the scalar barrier, without a derivative at endpoints. -/
theorem nonpos_of_right_barrier {f : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hc : ContinuousOn f (Icc a b)) (hb : f b ≤ 0)
    (hd : ∀ x ∈ Ioo a b, 0 < f x → 0 ≤ deriv f x)
    (hf : ∀ x ∈ Ioo a b, DifferentiableAt ℝ f x) :
    f a ≤ 0 := by
  let g (x : ℝ) := f (a+b-x)
  have hm : MapsTo (fun x : ℝ => a+b-x) (Icc a b) (Icc a b) := by
    intro x hx
    constructor <;> linarith [hx.1,hx.2]
  have hgc : ContinuousOn g (Icc a b) := hc.comp (by fun_prop) hm
  have hmd : ∀ x ∈ Ioo a b, a+b-x ∈ Ioo a b := by
    intro x hx
    constructor <;> linarith [hx.1,hx.2]
  have hgd (x : ℝ) (hx : x ∈ Ioo a b) :
      HasDerivAt g (-deriv f (a+b-x)) x := by
    have h := ((hf (a+b-x) (hmd x hx)).hasDerivAt.comp x
      ((hasDerivAt_id x).const_sub (a+b)))
    convert h using 1
    · rfl
    · ring
  have hga : g a ≤ 0 := by
    change f (a+b-a) ≤ 0
    rwa [show a+b-a=b by ring]
  have hgb := nonpos_of_deriv_nonpos_on_pos hab hgc hga (fun x hx hx' => by
    rw [(hgd x hx).deriv]
    exact neg_nonpos.mpr (hd (a+b-x) (hmd x hx) hx'))
    (fun x hx => (hgd x hx).differentiableAt.differentiableWithinAt)
  change f (a+b-b) ≤ 0 at hgb
  rwa [show a+b-b=a by ring] at hgb

/-- The weak sign propagation in Proposition 6.4 Step 3. Only a
finite positive-base interval is used. -/
theorem transport_nonneg_backward {p T source : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hp : ContinuousOn p (Icc a b)) (hB : 0 ≤ p b)
    (hD : ∀ x ∈ Ioo a b, HasDerivAt p (T x*p x-source x) x)
    (hS : ∀ x ∈ Ioo a b, 0 ≤ source x)
    (hT : BddBelow (T '' Ioo a b)) :
    0 ≤ p a := by
  obtain ⟨c,hc⟩ := hT
  let w (x : ℝ) := -Real.exp (-c*x)*p x
  have hw (x : ℝ) (hx : x ∈ Ioo a b) :
      HasDerivAt w (Real.exp (-c*x)*(source x-(T x-c)*p x)) x := by
    have hneg : HasDerivAt (fun u : ℝ => -Real.exp (-c*u)) (c*Real.exp (-c*x)) x := by
      have h := ((hasDerivAt_id x).const_mul (-c)).exp.neg
      convert h using 1
      all_goals first | rfl | (simp only [id_eq, mul_one]; ring)
    convert hneg.mul (hD x hx) using 1
    all_goals first | rfl | ring
  have hwCont : ContinuousOn w (Icc a b) :=
    (by fun_prop : ContinuousOn (fun x : ℝ => -Real.exp (-c*x)) (Icc a b)).mul hp
  have hwb : w b ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Real.exp_nonneg _)) hB
  have hw' (x : ℝ) (hx : x ∈ Ioo a b) (hpw : 0 < w x) : 0 ≤ deriv w x := by
    have hcx : c ≤ T x := hc ⟨x,hx,rfl⟩
    have hpx : p x < 0 := neg_of_mul_pos_right hpw (neg_nonpos.mpr (Real.exp_nonneg _))
    rw [(hw x hx).deriv]
    exact mul_nonneg (Real.exp_nonneg _) (sub_nonneg.mpr
      ((mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hcx) hpx.le).trans (hS x hx)))
  have hwa := nonpos_of_right_barrier hab hwCont hwb hw'
    (fun x hx => (hw x hx).differentiableAt)
  exact nonneg_of_mul_nonpos_right hwa (neg_neg_of_pos (Real.exp_pos _))

/-- The positive-curvature region persists along positive base levels.
It suffices to have positivity on some previous positive segment; nothing
is required of the differentiability at the axis. -/
theorem positive_curvature_forward {K dK : ℝ → ℝ} {a b : ℝ}
    (hab : a < b) (ha : 0 < K a)
    (hder : ∀ x ∈ Icc a b, HasDerivAt K (dK x) x)
    (hpos : ∀ x ∈ Icc a b, 0 < K x → 0 < dK x) :
    0 < K b := by
  let f (x : ℝ) := K x-K a/2
  have hf (x : ℝ) (hx : x ∈ Icc a b) : HasDerivAt f (dK x) x :=
    (hder x hx).sub_const _
  have hfc : ContinuousOn f (Icc a b) := fun x hx =>
    (hf x hx).continuousAt.continuousWithinAt
  have hn := OAI.QuinticLienard.RealAnalysis.positive_of_deriv_pos_at_zero
    hab hfc hf (by dsimp [f]; linarith)
    (fun x hx hx0 => hpos x hx (by dsimp [f] at hx0; linarith))
  dsimp [f] at hn
  linarith

/-- Scalar intercept barrier in Lemma 5.20. The proof uses the crossing
of actual and fitted slopes, as provided by matching arc endpoints. -/
theorem intercept_nonpos_of_crossing {k lam K z coeff : ℝ → ℝ} {a t d : ℝ}
    (ha : 0 < a) (hat : a < t)
    (hC : ContinuousOn (fun h => lam h-h*K h-d) (Icc a t))
    (ht : lam t-t*K t-d ≤ 0)
    (hmono : MonotoneOn (fun h => (k h-d)/h) (Ioo 0 t))
    (hz : ∀ h ∈ Ioo a t, z h ∈ Ioo h t)
    (hcross : ∀ h ∈ Ioo a t, lam h+K h*(z h-h)=k (z h))
    (hc : ∀ h ∈ Ioo a t, 0 < coeff h)
    (hD : ∀ h ∈ Ioo a t, HasDerivAt (fun u => lam u-u*K u-d)
      (coeff h*(lam h-k h)) h) :
    lam a-a*K a-d ≤ 0 := by
  apply nonpos_of_right_barrier hat.le hC ht _ (fun u hu => (hD u hu).differentiableAt)
  intro u hu hInt
  rw [(hD u hu).deriv]
  have he : 0 < lam u-k u := by
    by_contra! hne
    have hu0 := ha.trans hu.1
    have hm := hmono ⟨hu0,hu.2⟩ ⟨hu0.trans (hz u hu).1,(hz u hu).2⟩ (hz u hu).1.le
    have hgap := HalfOrbits.positive_intercept_slope_gap hu0 (hz u hu).1 hm hInt
      (sub_nonpos.mp hne)
    exact hgap.ne (hcross u hu)
  exact (mul_pos (hc u hu) he).le

/-- Strict axis intercept under eventual positive fitting error. This
covers the pole case once the finite limit of the fitted slope is known. -/
theorem strict_intercept_axis {b derivB : ℝ → ℝ} {t b0 : ℝ}
    (ht : 0 < t) (hb0 : Tendsto b (𝓝[>] (0:ℝ)) (𝓝 b0))
    (hB : ∀ h ∈ Ioo 0 t, b h ≤ 0)
    (hd : ∀ h ∈ Ioo 0 t, HasDerivAt b (derivB h) h)
    (hpos : ∀ᶠ h in 𝓝[>] (0:ℝ), 0 < derivB h) :
    b0 < 0 := by
  obtain ⟨ε,hε,hεpos⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hpos
  let δ := min ε t
  have hδ : 0 < δ := lt_min hε ht
  have hu : Ioo (0:ℝ) δ ⊆ Ioo 0 t := fun _ hx => ⟨hx.1,hx.2.trans_le (min_le_right ..)⟩
  have hv : Ioo (0:ℝ) δ ⊆ Ioo 0 ε := fun _ hx => ⟨hx.1,hx.2.trans_le (min_le_left ..)⟩
  have hMono : StrictMonoOn b (Ioo (0:ℝ) δ) := by
    apply strictMonoOn_of_deriv_pos (convex_Ioo 0 δ)
      (fun x hx => (hd x (hu hx)).continuousAt.continuousWithinAt)
    intro x hx
    rw [interior_Ioo] at hx
    rw [(hd x (hu hx)).deriv]
    exact hεpos (hv hx)
  have h₁ : δ/3 ∈ Ioo (0:ℝ) δ := ⟨by linarith,by linarith⟩
  have h₂ : 2*δ/3 ∈ Ioo (0:ℝ) δ := ⟨by linarith,by linarith⟩
  have hle : b0 ≤ b (δ/3) := by
    apply le_of_tendsto hb0
    filter_upwards [Ioo_mem_nhdsGT h₁.1] with x hx
    exact hMono.monotoneOn ⟨hx.1,hx.2.trans h₁.2⟩ h₁ hx.2.le
  exact hle.trans_lt ((hMono h₁ h₂ (by linarith)).trans_le (hB _ (hu h₂)))


/-- With an integrable coefficient at the transversal axis, the
positive integrating factor survives at height zero. A strictly
positive source anywhere gives a strict axis sign. -/
theorem transport_axis_pos_of_strict_source {p T source : ℝ → ℝ} {b : ℝ}
    (hb : 0 < b) (hp : ContinuousOn p (Icc 0 b)) (hpB : 0 ≤ p b)
    (hT : ContinuousOn T (Ioo 0 b)) (hInt : IntervalIntegrable T MeasureTheory.volume 0 b)
    (hD : ∀ h ∈ Ioo 0 b, HasDerivAt p (T h*p h-source h) h)
    (hS : ∀ h ∈ Ioo 0 b, 0 ≤ source h)
    (hStrict : ∃ h ∈ Ioo 0 b, 0 < source h) :
    0 < p 0 := by
  let A (u : ℝ) := ∫ v in (0:ℝ)..u, T v
  let μ (u : ℝ) := Real.exp (-A u)
  let w (u : ℝ) := μ u*p u
  have hAc : ContinuousOn A (Icc 0 b) := by
    rw [← uIcc_of_le hb.le]
    exact intervalIntegral.continuousOn_primitive_interval' hInt left_mem_uIcc
  have hWc : ContinuousOn w (Icc 0 b) := (Real.continuous_exp.comp_continuousOn hAc.neg).mul hp
  have hW (u : ℝ) (hu : u ∈ Ioo 0 b) :
      HasDerivAt w (-μ u*source u) u := by
    have hsub : uIcc 0 u ⊆ uIcc 0 b := by
      rw [uIcc_of_le hu.1.le,uIcc_of_le hb.le]
      exact Icc_subset_Icc_right hu.2.le
    have hA : HasDerivAt A (T u) u := intervalIntegral.integral_hasDerivAt_right
      (hInt.mono_set hsub) (hT.stronglyMeasurableAtFilter isOpen_Ioo u hu)
      (hT.continuousAt (isOpen_Ioo.mem_nhds hu))
    convert hA.neg.exp.mul (hD u hu) using 1
    simp only [μ,Pi.neg_apply]
    ring
  have hm : AntitoneOn w (Icc 0 b) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 b) hWc
    · intro x hx
      rw [interior_Icc] at hx
      exact (hW x hx).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      rw [(hW x hx).deriv]
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Real.exp_nonneg _)) (hS x hx)
  have hW0 : w 0 = p 0 := by simp [w,μ,A]
  have hwb : 0 ≤ w b := mul_nonneg (Real.exp_nonneg _) hpB
  by_contra! hn
  rw [← hW0] at hn
  have hc (u : ℝ) (hu : u ∈ Ioo 0 b) : w u = 0 := by
    refine le_antisymm ?_ ?_
    · exact (hm ⟨le_rfl,hb.le⟩ (Ioo_subset_Icc_self hu) hu.1.le).trans hn
    · exact hwb.trans (hm (Ioo_subset_Icc_self hu) ⟨hb.le,le_rfl⟩ hu.2.le)
  obtain ⟨x,hx,hs⟩ := hStrict
  have heq : w =ᶠ[𝓝 x] (fun _ => 0) := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with u hu
    exact hc u hu
  have he := (hW x hx).unique ((hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq heq)
  have hneg : -μ x*source x < 0 := mul_neg_of_neg_of_pos (neg_neg_of_pos (Real.exp_pos _)) hs
  exact hneg.ne he

/-- Weak sign at the axis, even if T is only locally bounded on
positive height intervals. -/
theorem transport_axis_nonneg {p T source : ℝ → ℝ} {b p0 : ℝ}
    (hb : 0 < b) (hp : ContinuousOn p (Ioc 0 b)) (hpB : 0 ≤ p b)
    (hT : ContinuousOn T (Ioc 0 b))
    (hD : ∀ h ∈ Ioo 0 b, HasDerivAt p (T h*p h-source h) h)
    (hS : ∀ h ∈ Ioo 0 b, 0 ≤ source h)
    (h0 : Tendsto p (𝓝[>] (0:ℝ)) (𝓝 p0)) :
    0 ≤ p0 := by
  apply ge_of_tendsto h0
  filter_upwards [Ioo_mem_nhdsGT hb] with a ha
  have hsub : Icc a b ⊆ Ioc 0 b := fun _ hu => ⟨ha.1.trans_le hu.1,hu.2⟩
  have hTBound : BddBelow (T '' Ioo a b) :=
    ((isCompact_Icc.image_of_continuousOn (hT.mono hsub)).bddBelow).mono
      (image_mono Ioo_subset_Icc_self)
  apply transport_nonneg_backward (source := source) ha.2.le (hp.mono hsub) hpB _ _ hTBound
  · intro x hx
    exact hD x ⟨ha.1.trans hx.1,hx.2⟩
  · intro x hx
    exact hS x ⟨ha.1.trans hx.1,hx.2⟩


/-- A slope with a lower bound is integrable up to a finite axis when
the primitive is continuous there. An upper bound follows by reflection. -/
theorem axis_slope_intervalIntegrable {φ k : ℝ → ℝ} {b L : ℝ}
    (hb : 0 < b) (hφ : ContinuousOn φ (Icc 0 b))
    (hd : ∀ h ∈ Ioo 0 b, HasDerivAt φ (k h) h)
    (hl : ∀ h ∈ Ioo 0 b, -L ≤ k h) :
    IntervalIntegrable k MeasureTheory.volume 0 b := by
  let f (h : ℝ) := φ h+L*h
  have hfc : ContinuousOn f (uIcc 0 b) := by
    rw [uIcc_of_le hb.le]
    exact hφ.add (by fun_prop)
  have hfd (h : ℝ) (hh : h ∈ Ioo (min 0 b) (max 0 b)) :
      HasDerivAt f (k h+L) h := by
    have hh' : h ∈ Ioo 0 b := by
      simpa only [min_eq_left hb.le,max_eq_right hb.le] using hh
    have hL : HasDerivAt (fun u : ℝ => L*u) L h := by
      simpa only [id_eq,mul_one] using ((hasDerivAt_id h).const_mul L)
    exact (hd h hh').add hL
  have hint := intervalIntegral.intervalIntegrable_deriv_of_nonneg hfc hfd (fun h hh => by
    have h := hl h (by simpa only [min_eq_left hb.le,max_eq_right hb.le] using hh)
    linarith)
  simpa only [add_sub_cancel_right] using hint.sub (intervalIntegrable_const (c:=L))

/-- The local bound by an integrable slope suffices for the transport
coefficient at the axis. Values at the two endpoints do not matter. -/
theorem axis_transport_coefficient_intervalIntegrable {T k : ℝ → ℝ} {b C : ℝ}
    (hb : 0 < b) (hk : IntervalIntegrable k MeasureTheory.volume 0 b)
    (hT : ContinuousOn T (Ioo 0 b))
    (hB : ∀ h ∈ Ioo 0 b, |T h| ≤ C*(1+|k h|)) :
    IntervalIntegrable T MeasureTheory.volume 0 b := by
  have hμ : MeasureTheory.volume.restrict (Ioo (0:ℝ) b) =
      MeasureTheory.volume.restrict (Ioc 0 b) :=
    MeasureTheory.Measure.restrict_congr_set MeasureTheory.Ioo_ae_eq_Ioc
  have hMeas : MeasureTheory.AEStronglyMeasurable T
      (MeasureTheory.volume.restrict (Ioc 0 b)) := by
    rw [← hμ]
    exact hT.aestronglyMeasurable measurableSet_Ioo
  have hBnd : IntervalIntegrable (fun h => C*(1+|k h|)) MeasureTheory.volume 0 b :=
    (((intervalIntegrable_const (c:=(1:ℝ))).add hk.abs).const_mul C)
  have hEI : ∀ᵐ h ∂MeasureTheory.volume.restrict (Ioc (0:ℝ) b), h ∈ Ioo 0 b := by
    rw [← hμ]
    exact MeasureTheory.ae_restrict_mem measurableSet_Ioo
  apply (intervalIntegrable_iff_integrableOn_Ioc_of_le hb.le).mpr
  apply ((intervalIntegrable_iff_integrableOn_Ioc_of_le hb.le).mp hBnd).mono' hMeas
  filter_upwards [hEI] with h hh
  rw [Real.norm_eq_abs]
  exact hB h hh

end Perko.ArcComparison
