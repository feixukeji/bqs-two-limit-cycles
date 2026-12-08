import Perko.InterceptWeight

namespace Perko.SmallBEndpoints
open Set Filter
open scoped Topology
open Perko.Standard Perko.Residues
noncomputable section

/-- Quantitative endpoint estimate replacing the formal need to use a
square-root expansion. The potential is bounded above by a multiple of
the square of displacement, and the regular residue drops linearly in
that displacement. -/
theorem eventual_slope_gap
    {p z : ℝ → ℝ} {d c M D δ : ℝ}
    (hc : 0 < c) (hM : 0 < M) (hD : 0 ≤ D) (hδ : 0 < δ)
    (hz : ∀ u ∈ Ioo 0 δ, 0 < z u)
    (henergy : ∀ u ∈ Ioo 0 δ, u ≤ M*(z u)^2)
    (hdrop : ∀ u ∈ Ioo 0 δ, p u ≤ d-c*z u)
    {lam : ℝ → ℝ} (hfit : ∀ u ∈ Ioo 0 δ, d-D*u ≤ lam u)
    (hz0 : Tendsto z (𝓝[>] (0:ℝ)) (𝓝 0)) :
    ∀ᶠ u in 𝓝[>] (0:ℝ), 0 < lam u-p u := by
  have htmp : 0 < c/(D*M+1) := div_pos hc (by positivity)
  filter_upwards [Ioo_mem_nhdsGT hδ, hz0.eventually (gt_mem_nhds htmp)] with u hu hsmall
  have ho := hz u hu
  have hh := (lt_div_iff₀ (by positivity : 0 < D*M+1)).1 hsmall
  have hc' : D*M*z u < c := by nlinarith
  have hg : D*(M*(z u)^2) < c*z u := by
    nlinarith only [mul_lt_mul_of_pos_right hc' ho]
  have hle := mul_le_mul_of_nonneg_left (henergy u hu) hD
  linarith [hfit u hu,hdrop u hu]

/-- The pole case also gives strict fitting error whenever the fitted slope
has a finite axis limit. -/
theorem eventual_slope_gap_of_pole {p lam : ℝ → ℝ} {a : ℝ}
    (hp : Tendsto p (𝓝[>] (0:ℝ)) atBot)
    (hl : Tendsto lam (𝓝[>] (0:ℝ)) (𝓝 a)) :
    ∀ᶠ u in 𝓝[>] (0:ℝ), 0 < lam u-p u := by
  filter_upwards [hp.eventually (eventually_lt_atBot (a-1)),hl.eventually (lt_mem_nhds (show a-1<a by linarith))]
    with u hp hu
  linarith

/-- Bounded derivative and finite endpoint value give the required O(u)
bound without an endpoint derivative hypothesis. -/
theorem fit_from_lower_derivative {lam : ℝ → ℝ} {d D δ : ℝ}
    (hδ : 0 < δ) (hD : 0 ≤ D)
    (hlim : Tendsto lam (𝓝[>] (0:ℝ)) (𝓝 d))
    (hd : DifferentiableOn ℝ lam (Ioo 0 δ))
    (hbd : ∀ u ∈ Ioo 0 δ, -D ≤ deriv lam u) :
    ∀ u ∈ Ioo 0 δ, d-D*u ≤ lam u := by
  have hmono : MonotoneOn (fun u => lam u+D*u) (Ioo 0 δ) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ioo _ _)
      (hd.continuousOn.add (by fun_prop))
    · exact (hd.add (by fun_prop)).mono interior_subset
    · intro u hu
      have hmem : u ∈ Ioo 0 δ := interior_subset hu
      have h : HasDerivAt lam (deriv lam u) u :=
        ((hd u hmem).differentiableAt (isOpen_Ioo.mem_nhds hmem)).hasDerivAt
      have h₂ : HasDerivAt (fun u => lam u+D*u) (deriv lam u+D) u := by
        convert h.add ((hasDerivAt_id u).const_mul D) using 1
        · rfl
        · ring
      change 0 ≤ deriv (fun u => lam u+D*u) u
      rw [h₂.deriv]
      linarith [hbd u hmem]
  intro u hu
  have h0 : Tendsto (fun u => lam u+D*u) (𝓝[>] (0:ℝ)) (𝓝 d) := by
    have hh : Tendsto (fun u : ℝ => D*u) (𝓝[>] (0:ℝ)) (𝓝 (D*0)) :=
      (continuous_const.mul continuous_id).continuousAt.continuousWithinAt
    simpa using hlim.add hh
  have hh : d ≤ lam u+D*u := by
    apply le_of_tendsto h0
    filter_upwards [Ioo_mem_nhdsGT hu.1] with t ht
    exact hmono ⟨ht.1,ht.2.trans hu.2⟩ hu ht.2.le
  linarith

theorem fit_from_bounded_derivative {lam : ℝ → ℝ} {d D δ : ℝ}
    (hδ : 0 < δ) (hD : 0 ≤ D)
    (hlim : Tendsto lam (𝓝[>] (0:ℝ)) (𝓝 d))
    (hd : DifferentiableOn ℝ lam (Ioo 0 δ))
    (hbd : ∀ u ∈ Ioo 0 δ, |deriv lam u| ≤ D) :
    ∀ u ∈ Ioo 0 δ, d-D*u ≤ lam u := by
  have hmono : MonotoneOn (fun u => lam u+D*u) (Ioo 0 δ) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ioo _ _)
      (hd.continuousOn.add (by fun_prop))
    · exact (hd.add (by fun_prop)).mono interior_subset
    · intro u hu
      have hmem : u ∈ Ioo 0 δ := interior_subset hu
      have h : HasDerivAt lam (deriv lam u) u :=
        ((hd u hmem).differentiableAt (isOpen_Ioo.mem_nhds hmem)).hasDerivAt
      have h₂ : HasDerivAt (fun u => lam u+D*u) (deriv lam u+D) u := by
        convert h.add ((hasDerivAt_id u).const_mul D) using 1
        · rfl
        · ring
      change 0 ≤ deriv (fun u => lam u+D*u) u
      rw [h₂.deriv]
      linarith [(abs_le.1 (hbd u hmem)).1]
  intro u hu
  have h0 : Tendsto (fun u => lam u+D*u) (𝓝[>] (0:ℝ)) (𝓝 d) := by
    have hh : Tendsto (fun u : ℝ => D*u) (𝓝[>] (0:ℝ)) (𝓝 (D*0)) :=
      (continuous_const.mul continuous_id).continuousAt.continuousWithinAt
    simpa using hlim.add hh
  have hh : d ≤ lam u+D*u := by
    apply le_of_tendsto h0
    filter_upwards [Ioo_mem_nhdsGT hu.1] with t ht
    exact hmono ⟨ht.1,ht.2.trans hu.2⟩ hu ht.2.le
  linarith

private theorem strict_intercept_axis {b derivB : ℝ → ℝ} {t b0 : ℝ}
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

theorem strict_axis_intercept_of_eventual_gap
    {p lam κ coef Dβ : ℝ → ℝ} {t d ℓ κ₀ : ℝ}
    (ht : 0 < t) (hlam : Tendsto lam (𝓝[>] (0:ℝ)) (𝓝 ℓ))
    (hκ : Tendsto κ (𝓝[>] (0:ℝ)) (𝓝 κ₀))
    (hB : ∀ u ∈ Ioo 0 t, lam u-u*κ u-d ≤ 0)
    (hDer : ∀ u ∈ Ioo 0 t, HasDerivAt (fun u => lam u-u*κ u-d) (Dβ u) u)
    (hprod : ∀ u ∈ Ioo 0 t, Dβ u = coef u*(lam u-p u) ∧ 0 < coef u)
    (hgap : ∀ᶠ u in 𝓝[>] (0:ℝ), 0 < lam u-p u) :
    ℓ < d := by
  have hid : Tendsto (id : ℝ → ℝ) (𝓝[>] (0:ℝ)) (𝓝 0) :=
    continuousWithinAt_id
  have htend : Tendsto (fun u => lam u-u*κ u-d) (𝓝[>] (0:ℝ)) (𝓝 (ℓ-d)) := by
    simpa only [id_eq,zero_mul,sub_zero] using (hlam.sub (hid.mul hκ)).sub_const d
  have hdp : ∀ᶠ u in 𝓝[>] (0:ℝ), 0 < Dβ u := by
    filter_upwards [Ioo_mem_nhdsGT ht,hgap] with u hu hgap'
    rw [(hprod u hu).1]
    exact mul_pos (hprod u hu).2 hgap'
  exact sub_neg.1 (strict_intercept_axis ht htend hB hDer hdp)

/-- The square-root case of the axis-intercept step, with the actual
local inequalities in place of asymptotic notation. This only requires a
bounded fitted-slope derivative under the hypothetical equality λ(0)=d. -/
theorem strict_axis_intercept_of_local_drop
    {p z lam κ coef Dβ : ℝ → ℝ} {t d ℓ κ₀ c M D δ : ℝ}
    (ht : 0 < t) (hlam : Tendsto lam (𝓝[>] (0:ℝ)) (𝓝 ℓ))
    (hκ : Tendsto κ (𝓝[>] (0:ℝ)) (𝓝 κ₀))
    (hB : ∀ u ∈ Ioo 0 t, lam u-u*κ u-d ≤ 0)
    (hDer : ∀ u ∈ Ioo 0 t, HasDerivAt (fun u => lam u-u*κ u-d) (Dβ u) u)
    (hprod : ∀ u ∈ Ioo 0 t, Dβ u = coef u*(lam u-p u) ∧ 0 < coef u)
    (hc : 0 < c) (hM : 0 < M) (hD : 0 ≤ D) (hδ : 0 < δ)
    (hz : ∀ u ∈ Ioo 0 δ, 0 < z u)
    (henergy : ∀ u ∈ Ioo 0 δ, u ≤ M*(z u)^2)
    (hdrop : ∀ u ∈ Ioo 0 δ, p u ≤ d-c*z u)
    (hd : DifferentiableOn ℝ lam (Ioo 0 δ))
    (hbd : ∀ u ∈ Ioo 0 δ, |deriv lam u| ≤ D)
    (hz0 : Tendsto z (𝓝[>] (0:ℝ)) (𝓝 0)) :
    ℓ < d := by
  have hid : Tendsto (id : ℝ → ℝ) (𝓝[>] (0:ℝ)) (𝓝 0) :=
    continuousWithinAt_id
  have htend : Tendsto (fun u => lam u-u*κ u-d) (𝓝[>] (0:ℝ)) (𝓝 (ℓ-d)) := by
    simpa only [id_eq,zero_mul,sub_zero] using (hlam.sub (hid.mul hκ)).sub_const d
  have hl : ℓ ≤ d := by
    apply sub_nonpos.1 (le_of_tendsto htend _)
    filter_upwards [Ioo_mem_nhdsGT ht] with u hu
    exact hB u hu
  rcases hl.lt_or_eq with hl | hl
  · exact hl
  subst ℓ
  exact strict_axis_intercept_of_eventual_gap ht hlam hκ hB hDer hprod
    (eventual_slope_gap hc hM hD hδ hz henergy hdrop
      (fit_from_bounded_derivative hδ hD hlam hd hbd) hz0)

/-- The pole version of the same strict-intercept endpoint. -/
theorem strict_axis_intercept_of_pole
    {p lam κ coef Dβ : ℝ → ℝ} {t d ℓ κ₀ : ℝ}
    (ht : 0 < t) (hlam : Tendsto lam (𝓝[>] (0:ℝ)) (𝓝 ℓ))
    (hκ : Tendsto κ (𝓝[>] (0:ℝ)) (𝓝 κ₀))
    (hB : ∀ u ∈ Ioo 0 t, lam u-u*κ u-d ≤ 0)
    (hDer : ∀ u ∈ Ioo 0 t, HasDerivAt (fun u => lam u-u*κ u-d) (Dβ u) u)
    (hprod : ∀ u ∈ Ioo 0 t, Dβ u = coef u*(lam u-p u) ∧ 0 < coef u)
    (hp : Tendsto p (𝓝[>] (0:ℝ)) atBot) :
    ℓ < d :=
  strict_axis_intercept_of_eventual_gap ht hlam hκ hB hDer hprod (eventual_slope_gap_of_pole hp hlam)

open Perko.Intercept in
/-- Instantiates the strict-intercept boundary argument with an actual
right potential branch, or the reflected left branch, and their true
rational slope, uniformly including A=0 and A<0. -/
theorem strict_axis_intercept_of_actual_branch
    {s j A B C : ℝ} (hs : 0 < s) (hs1 : s < 1) (hj : 0 < j)
    (hA : A ≤ 0) (hB : 0 < B) (hC : 0 < C) (hsmall : B < C*(theta s j)^2)
    (side : Bool) {Z lam κ coef Dβ : ℝ → ℝ} {t δ ℓ κ₀ D : ℝ}
    (ht : 0 < t) (hδ : 0 < δ) (hD : 0 ≤ D)
    (hZ : Tendsto Z (𝓝[>] (0:ℝ)) (𝓝 1))
    (hZside : ∀ u ∈ Ioo 0 δ, if side then 1 < Z u else Z u < 1)
    (hZpot : ∀ u ∈ Ioo 0 δ, potentialV s j (Z u) = u)
    (hlam : Tendsto lam (𝓝[>] (0:ℝ)) (𝓝 ℓ))
    (hκ : Tendsto κ (𝓝[>] (0:ℝ)) (𝓝 κ₀))
    (hd : DifferentiableOn ℝ lam (Ioo 0 δ))
    (hbd : ∀ u ∈ Ioo 0 δ, |deriv lam u| ≤ D) :
    let d := if side then intercept s j B C else -intercept s j B C
    let p := fun u => if side then Rz s j A B C (Z u) else -Rz s j A B C (Z u)
    (∀ u ∈ Ioo 0 t, lam u-u*κ u-d ≤ 0) →
    (∀ u ∈ Ioo 0 t, HasDerivAt (fun u => lam u-u*κ u-d) (Dβ u) u) →
    (∀ u ∈ Ioo 0 t, Dβ u = coef u*(lam u-p u) ∧ 0 < coef u) →
    ℓ < d := by
  intro d p hBd hDer hprod
  obtain ⟨gap,M,hgap,hM,hnear⟩ := axis_gap hs hs1 hj hA hB hC hsmall
  obtain ⟨ε,hε,hεgap⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (hZ.eventually hnear)
  let ρ := min δ ε
  have hρ : 0 < ρ := lt_min hδ hε
  have hD' : Ioo 0 ρ ⊆ Ioo 0 δ := fun u hu => ⟨hu.1,hu.2.trans_le (min_le_left ..)⟩
  have hε' : Ioo 0 ρ ⊆ Ioo 0 ε := fun u hu => ⟨hu.1,hu.2.trans_le (min_le_right ..)⟩
  rcases side with _|_
  · let dis := fun u => 1-Z u
    have hdis : Tendsto dis (𝓝[>] (0:ℝ)) (𝓝 0) := by
      simpa only [sub_self] using (tendsto_const_nhds (x := (1:ℝ))).sub hZ
    exact strict_axis_intercept_of_local_drop ht hlam hκ hBd hDer hprod hgap hM hD hρ
      (fun u hu => sub_pos.2 (hZside u (hD' hu)))
      (fun u hu => by
        have hh := (hεgap (hε' hu)).1
        rw [hZpot u (hD' hu)] at hh
        change u ≤ M*(1-Z u)^2
        nlinarith only [hh])
      (fun u hu => (hεgap (hε' hu)).2.2 (hZside u (hD' hu)))
      (hd.mono hD') (fun u hu => hbd u (hD' hu)) hdis
  · let dis := fun u => Z u-1
    have hdis : Tendsto dis (𝓝[>] (0:ℝ)) (𝓝 0) := by
      simpa only [sub_self] using hZ.sub (tendsto_const_nhds (x := (1:ℝ)))
    exact strict_axis_intercept_of_local_drop ht hlam hκ hBd hDer hprod hgap hM hD hρ
      (fun u hu => sub_pos.2 (hZside u (hD' hu)))
      (fun u hu => by
        have hh := (hεgap (hε' hu)).1
        rwa [hZpot u (hD' hu)] at hh)
      (fun u hu => (hεgap (hε' hu)).2.1 (hZside u (hD' hu)))
      (hd.mono hD') (fun u hu => hbd u (hD' hu)) hdis

end
end Perko.SmallBEndpoints
