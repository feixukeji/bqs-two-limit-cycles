import Perko.FixedTopCharts
import Perko.StandardAnalyticFlow

namespace Perko.Standard
open Set Filter
open scoped Topology ContDiff

/-- Every strictly attained positive potential of the finite standard branch
is in an open set of genuinely analytic profile points. The witness need
not extend through the boundary of the branch. -/
theorem normalized_profile_open_of_top
    {s j k η ξ zT : ℝ}
    (hs : 0 < s) (hs1 : s < 1) (hj : 0 < j) (hZ : s < zT)
    (side rev : Bool) (hside : if side then 1 < zT else zT < 1) :
    let V := potentialV s j
    let F := fun z => if rev then primitiveF k η ξ z else -primitiveF k η ξ z
    let φ := profile F V (Ioi s) side
    ∃ Ω : Set ℝ, IsOpen Ω ∧ Ioc 0 (V zT) ⊆ Ω ∧ ContDiffOn ℝ 2 φ Ω := by
  intro V F φ
  let S := normalized_setup (k:=k) (η:=η) (ξ:=ξ) hs hs1 hj rev
  have hV1 : V 1 = 0 := S.v1
  let Ω := {x : ℝ | ContDiffAt ℝ 2 φ x}
  have hΩ : IsOpen Ω := isOpen_iff_mem_nhds.mpr (fun x hx => hx.eventually (by norm_num))
  refine ⟨Ω,hΩ,?_,fun _ hx => hx.contDiffWithinAt⟩
  have hVc : ContinuousOn V (Ioi s) :=
    fun z hz => (S.potential z hz).continuousAt.continuousWithinAt
  intro u hu
  cases side
  · have hbelow : zT < 1 := hside
    have hv : ContinuousOn V (Icc zT 1) := hVc.mono (fun x hx => hZ.trans_le hx.1)
    obtain ⟨z,hz,hvEq⟩ := intermediate_value_Icc' hbelow.le hv
      (show u ∈ Icc (V 1) (V zT) by rw [hV1]; exact ⟨hu.1.le,hu.2⟩)
    have hside' : z < 1 := lt_of_le_of_ne hz.2 (by
      intro he
      rw [he,hV1] at hvEq
      exact hu.1.ne hvEq)
    have ha := StandardAnalyticFlow.normalized_profile_contDiffAt (k:=k) (η:=η) (ξ:=ξ)
      hs hs1 hj (hZ.trans_le hz.1) false rev hside'
    change ContDiffAt ℝ 2 φ u
    rw [← hvEq]
    exact ha.of_le (by norm_num)
  · have habove : 1 < zT := hside
    have hv : ContinuousOn V (Icc 1 zT) := hVc.mono (fun x hx => hs1.trans_le hx.1)
    obtain ⟨z,hz,hvEq⟩ := intermediate_value_Icc habove.le hv
      (show u ∈ Icc (V 1) (V zT) by rw [hV1]; exact ⟨hu.1.le,hu.2⟩)
    have hside' : 1 < z := lt_of_le_of_ne hz.1 (by
      intro he
      rw [← he,hV1] at hvEq
      exact hu.1.ne hvEq)
    have ha := StandardAnalyticFlow.normalized_profile_contDiffAt (k:=k) (η:=η) (ξ:=ξ)
      hs hs1 hj (hs1.trans_le hz.1) true rev hside'
    change ContDiffAt ℝ 2 φ u
    rw [← hvEq]
    exact ha.of_le (by norm_num)

/-- For every true arm of the standard normalized field the finite
positive-base fixed-top chart exists. Its moment is transported by the
same scalar equation as the width derivative and is defined by an
explicit integral along the true arm. -/
theorem normalized_arm_fixedTop {s j k η ξ a b base : ℝ}
    (hs : 0 < s) (hs1 : s < 1) (hj : 0 < j) (side rev : Bool)
    (ha : a < 0) (hb : 0 < b)
    (arm : AxisArm (fun z => if rev then primitiveF k η ξ z else -primitiveF k η ξ z)
      (potentialV s j) (Ioi s) a b side)
    (hbase : 0 < base)
    (hbaseTop : ∃ y ∈ Ioo a b, base < potentialV s j (arm.z y)) :
    let V := potentialV s j
    let F := fun z => if rev then primitiveF k η ξ z else -primitiveF k η ξ z
    let φ := profile F V (Ioi s) side
    ∃ t : ℝ, ∃ e : FixedTopEndpoints φ t, ∃ d : Perko.ArcComparison.FixedTop (e.radius base),
      IsAxisArch φ (V ∘ arm.z) t a b ∧
      (∀ h ∈ Ioo 0 t, (V ∘ arm.z) (e.A h) = h ∧ (V ∘ arm.z) (e.B h) = h) ∧
      d.height 0 = t ∧ d.height (e.radius base) = base ∧
      (∀ w ∈ Ioc 0 (e.radius base),
        d.height w ∈ Ioo 0 t ∧ e.radius (d.height w) = w ∧
        d.ratio w = e.ratio (d.height w) ∧
        d.v w = FixedTopEndpoints.untanh (e.moment (V ∘ arm.z) (d.height w))) ∧
      d.slope = deriv φ ∘ d.height ∧ d.q = deriv (deriv φ) := by
  intro V F φ
  let S := normalized_setup (k:=k) (η:=η) (ξ:=ξ) hs hs1 hj rev
  obtain ⟨t,U⟩ := S.arm_isAxisArch arm ha hb
  have hZ := arm.lives (Ioo_subset_Icc_self U.peak_mem)
  have hSide := arm.side (φ t) U.peak_mem
  have hEQ : V (arm.z (φ t)) = t := U.peak
  obtain ⟨Ω,hΩ,hmem,hφ⟩ := normalized_profile_open_of_top (k:=k) (η:=η) (ξ:=ξ)
    hs hs1 hj hZ side rev hSide
  change Ioc 0 (V (arm.z (φ t))) ⊆ Ω at hmem
  have hmem' : Ioc 0 t ⊆ Ω := by rwa [hEQ] at hmem
  have hbt : base < t := by
    obtain ⟨y,hy,hb'⟩ := hbaseTop
    exact hb'.trans_le (U.range_mem y (Ioo_subset_Icc_self hy)).2
  obtain ⟨e,d,hits,h0,hr,hE,hs',hq⟩ := U.fixedTop hΩ hmem' hφ ⟨hbase,hbt⟩
  exact ⟨t,e,d,U,hits,h0,hr,hE,hs',hq⟩

end Perko.Standard
