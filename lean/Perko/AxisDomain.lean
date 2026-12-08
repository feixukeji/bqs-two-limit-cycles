import Perko.CommonWidth
import Perko.CanonicalEndpoints
namespace Perko.Standard
open Set Filter OAI.QuinticLienard.PartialCalculus OAI.QuinticLienard.ScalarArcs
open scoped Topology ContDiff
noncomputable section

def axisLower (φ : ℝ → ℝ) (t : ℝ) := sInf ((fun h => finiteLower φ h t) '' Ioo 0 t)
def axisUpper (φ : ℝ → ℝ) (t : ℝ) := sSup ((fun h => finiteUpper φ h t) '' Ioo 0 t)
def axisHalfWidth (φ : ℝ → ℝ) (t : ℝ) := (axisUpper φ t-axisLower φ t)/2
def axisMid (φ : ℝ → ℝ) (t : ℝ) := (axisUpper φ t+axisLower φ t)/2
def transverseTops (φ : ℝ → ℝ) (cap : ℝ) : Set ℝ :=
  {t | t ∈ Ioo 0 cap ∧ axisLower φ t < 0 ∧ 0 < axisUpper φ t}
def widthDomain (φ : ℝ → ℝ) (cap : ℝ) := axisHalfWidth φ '' transverseTops φ cap
def selectedTop (φ : ℝ → ℝ) (cap r : ℝ) := Function.invFunOn (axisHalfWidth φ) (transverseTops φ cap) r
def actualMidpoint (φ : ℝ → ℝ) (cap r : ℝ) := axisMid φ (selectedTop φ cap r)

/-- Because the physical potential is strictly monotone to either side,
its true inverse is continuous on every closed attained height range,
including height zero. -/
theorem Setup.inverse_continuousOn_closed {F g V : ℝ → ℝ} {I : Set ℝ}
    (S : Setup F g V I) {z : ℝ} (hz : z ∈ I) (side : Bool)
    (hside : if side then 1 < z else z < 1) :
    let H := V z
    ContinuousOn (branchInverse V I side) (Icc 0 H) ∧
    MapsTo (branchInverse V I side) (Icc 0 H) (Branch I side) := by
  intro H
  have hsub {x y : ℝ} (hx : x ∈ I) (hy : y ∈ I) := S.convex.ordConnected.out hx hy
  have vc : ContinuousOn V I := fun x hx => (S.potential x hx).continuousAt.continuousWithinAt
  cases side
  · change z < 1 at hside
    have hv := S.branch_anti
    have HI (v : ℝ) (hv : v ∈ Icc (-1) (-z)) : -v ∈ Branch I false := by
      refine ⟨hsub hz S.one_mem ⟨?_,?_⟩,?_⟩ <;> change _ ≤ _ <;> linarith [hv.1,hv.2]
    have HM : StrictMonoOn (fun v => V (-v)) (Icc (-1) (-z)) := by
      intro a ha b hb hab; exact hv (HI b hb) (HI a ha) (neg_lt_neg hab)
    obtain ⟨w,hw,hwi,_,_⟩ := intervalInverse (neg_lt_neg hside)
      (vc.comp continuous_neg.continuousOn (fun _ h => (HI _ h).1)) HM
      (by simpa using S.v1) (show V (-(-z))=H by simp [H])
    have HE (u) (hu : u ∈ Icc 0 H) : branchInverse V I false u = -w u := by
      obtain ⟨h,hh⟩ := hwi u hu
      exact (congrArg (branchInverse V I false) hh.symm).trans (S.branchInverse_value (HI _ h))
    exact ⟨hw.neg.congr (fun u hu => HE _ hu),
      fun u hu => HE u hu ▸ HI _ (hwi _ hu).1⟩
  · change 1 < z at hside
    have HI (v : ℝ) (hv : v ∈ Icc 1 z) : v ∈ Branch I true := ⟨hsub S.one_mem hz hv,hv.1⟩
    obtain ⟨w,hw,hwi,_,_⟩ := intervalInverse hside (vc.mono (hsub S.one_mem hz))
      (S.branch_mono.mono (fun _ h => HI _ h)) S.v1 (rfl : V z = H)
    have HE (u) (hu : u ∈ Icc 0 H) : branchInverse V I true u = w u := by
      obtain ⟨h,hh⟩ := hwi u hu
      exact (congrArg (branchInverse V I true) hh.symm).trans (S.branchInverse_value (HI _ h))
    exact ⟨hw.congr (fun u hu => HE _ hu),
      fun u hu => HE u hu ▸ HI _ (hwi _ hu).1⟩

theorem finite_end_order {φ : ℝ → ℝ} {cap t : ℝ} (hφ : ContDiffOn ℝ 1 φ (Ioo 0 cap))
    (ht : t ∈ Ioo 0 cap) :
    StrictMonoOn (fun h => finiteLower φ h t) (Ioo 0 t) ∧
    StrictAntiOn (fun h => finiteUpper φ h t) (Ioo 0 t) := by
  have both {a b : ℝ} (ha : a ∈ Ioo 0 t) (hb : b ∈ Ioo 0 t) (hab : a < b) :
      finiteLower φ a t < finiteLower φ b t ∧ finiteUpper φ b t < finiteUpper φ a t := by
    have U := finiteArch_spec (positive_arch_exists_finite hφ ha.1 ha.2 ht.2)
    obtain ⟨c,d,hl,hr,V⟩ := subarch_finite hφ ha.1 hab hb.2 ht.2 U
    have W := finiteArch_spec (positive_arch_exists_finite hφ hb.1 hb.2 ht.2)
    obtain ⟨rfl,rfl,_⟩ := positive_arch_unique_finite hφ hb.1 hb.2 ht.2 V W
    exact ⟨hl,hr⟩
  exact ⟨fun _ ha _ hb hab => (both ha hb hab).1, fun _ ha _ hb hab => (both ha hb hab).2⟩

theorem finite_end_axis_limits {φ : ℝ → ℝ} {cap t : ℝ} (hφ : ContDiffOn ℝ 1 φ (Ioo 0 cap))
    (ht : t ∈ Ioo 0 cap) (hpc : ContinuousOn φ (Icc 0 t)) (hzero : φ 0 = 0) :
    Tendsto (fun h => finiteLower φ h t) (𝓝[>] 0) (𝓝 (axisLower φ t)) ∧
    Tendsto (fun h => finiteUpper φ h t) (𝓝[>] 0) (𝓝 (axisUpper φ t)) ∧
    axisLower φ t ≤ 0 ∧ 0 ≤ axisUpper φ t := by
  let A h := finiteLower φ h t
  let B h := finiteUpper φ h t
  have hs (h) (hh : h ∈ Ioo 0 t) := finiteArch_spec (positive_arch_exists_finite hφ hh.1 hh.2 ht.2)
  have o := finite_end_order hφ ht
  obtain ⟨c,hc⟩ := isCompact_Icc.exists_bound_of_continuousOn hpc
  have hb (h) (hh : h ∈ Ioo 0 t) := endpoint_bounds (hs h hh) hh.1.le hh.2
    (fun z hz => (show |φ z| ≤ c by simpa [Real.norm_eq_abs] using hc z ⟨hh.1.le.trans hz.1,hz.2⟩))
  have n := nonempty_Ioo.mpr ht.1
  have hA := o.1.monotoneOn.tendsto_nhdsWithin_Ioo_right n
    ⟨-c-Real.sqrt (2*t),fun _ ⟨h,hh,he⟩ => he ▸ (hb h hh).1⟩
  have hB := o.2.antitoneOn.tendsto_nhdsWithin_Ioo_right n
    ⟨c+Real.sqrt (2*t),fun _ ⟨h,hh,he⟩ => he ▸ (hb h hh).2⟩
  have hf : Tendsto φ (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have h := (hpc 0 ⟨le_rfl,ht.1.le⟩).mono_of_mem_nhdsWithin (Icc_mem_nhdsGT ht.1)
    simpa only [ContinuousWithinAt,hzero] using h
  refine ⟨hA,hB,le_of_tendsto_of_tendsto hA hf ?_,le_of_tendsto_of_tendsto hf hB ?_⟩
  · filter_upwards [Ioo_mem_nhdsGT ht.1] with h hh using (hs h hh).lower_transverse.le
  · filter_upwards [Ioo_mem_nhdsGT ht.1] with h hh using (hs h hh).upper_transverse.le

/-- Canonical positive endpoints: increasing the top pushes the lower
endpoint down and the upper endpoint up, strictly on each admissible interval. -/
theorem normalized_end_top_order {s j k η ξ zCap h : ℝ}
    (hs : 0 < s) (hs1 : s < 1) (hj : 0 < j) (hz : s < zCap)
    (side rev : Bool) (hzside : if side then 1 < zCap else zCap < 1) (hh : 0 < h) :
    let φ := profile (fun z => if rev then primitiveF k η ξ z else -primitiveF k η ξ z)
      (potentialV s j) (Ioi s) side
    StrictAntiOn (finiteLower φ h) (Ioo h (potentialV s j zCap)) ∧
      StrictMonoOn (finiteUpper φ h) (Ioo h (potentialV s j zCap)) := by
  intro φ
  have H (t) (ht : t ∈ Ioo h (potentialV s j zCap)) :
      (∃ l < 0, HasDerivAt (finiteLower φ h) l t) ∧ (∃ u > 0, HasDerivAt (finiteUpper φ h) u t) := by
    obtain ⟨lh,uh,ls,us,_⟩ := canonical_endpoints_analytic (k:=k) (η:=η) (ξ:=ξ) hs hs1 hj hz
      side rev hzside hh ht.1 ht.2
    exact ⟨⟨_,ls,first_hasDerivAt (lh.differentiableAt (by simp))⟩,
      ⟨_,us,first_hasDerivAt (uh.differentiableAt (by simp))⟩⟩
  refine ⟨strictAntiOn_of_deriv_neg (convex_Ioo ..) ?_ ?_,strictMonoOn_of_deriv_pos (convex_Ioo ..) ?_ ?_⟩
  · exact fun t ht => (H t ht).1.choose_spec.2.continuousAt.continuousWithinAt
  · intro t ht; obtain ⟨l,hl,d⟩ := (H t (interior_subset ht)).1; rw [d.deriv]; exact hl
  · exact fun t ht => (H t ht).2.choose_spec.2.continuousAt.continuousWithinAt
  · intro t ht; obtain ⟨u,hu,d⟩ := (H t (interior_subset ht)).2; rw [d.deriv]; exact hu

theorem normalized_axis_data {s j k η ξ zCap : ℝ}
    (hs : 0 < s) (hs1 : s < 1) (hj : 0 < j) (hz : s < zCap)
    (side rev : Bool) (hzside : if side then 1 < zCap else zCap < 1) :
    let V := potentialV s j
    let F := fun z => if rev then primitiveF k η ξ z else -primitiveF k η ξ z
    let φ := profile F V (Ioi s) side
    let cap := V zCap
    (∀ t ∈ Ioo 0 cap,
      Tendsto (fun h => finiteLower φ h t) (𝓝[>] 0) (𝓝 (axisLower φ t)) ∧
      Tendsto (fun h => finiteUpper φ h t) (𝓝[>] 0) (𝓝 (axisUpper φ t)) ∧
      axisLower φ t ≤ 0 ∧ 0 ≤ axisUpper φ t) ∧
      OrdConnected (transverseTops φ cap) := by
  intro V F φ cap
  let S := normalized_setup (k:=k) (η:=η) (ξ:=ξ) hs hs1 hj rev
  obtain ⟨Ω,oΩ,hΩ,cd⟩ := normalized_profile_open_of_top (k:=k) (η:=η) (ξ:=ξ) hs hs1 hj hz side rev hzside
  have Hcd : ContDiffOn ℝ 1 φ (Ioo 0 cap) := (cd.of_le (by norm_num)).mono
    (fun _ h => hΩ ⟨h.1,h.2.le⟩)
  obtain ⟨hcI,hmI⟩ := S.inverse_continuousOn_closed hz side hzside
  have hpc : ContinuousOn φ (Icc 0 cap) :=
    S.smoothF.continuousOn.comp hcI (fun u hu => (hmI hu).1)
  have hφ0 : φ 0 = 0 := S.profile_zero side
  have H (t) (ht : t ∈ Ioo 0 cap) := finite_end_axis_limits Hcd ht
    (hpc.mono (Icc_subset_Icc_right ht.2.le)) hφ0
  refine ⟨H,axis_transverse_interval (fun t ht => (H t ht).1) (fun t ht => (H t ht).2.1) ?_⟩
  intro t ht T hT h hh
  obtain ⟨lo,up⟩ := normalized_end_top_order (k:=k) (η:=η) (ξ:=ξ) hs hs1 hj hz side rev hzside hh.1
  have h₁ : t ∈ Ioo h cap := ⟨hh.2,ht.2⟩
  have h₂ : T ∈ Ioo h cap := ⟨hh.2.trans hT.1,hT.2⟩
  exact ⟨(lo h₁ h₂ hT.1).le,(up h₁ h₂ hT.1).le⟩
end
end Perko.Standard
