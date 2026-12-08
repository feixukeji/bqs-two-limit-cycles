import Perko.ReparametrizeAxisArc
import Perko.ScalarMatches

/-! Lift the canonical normalized scalar axis arch to a genuine compact
piece of the original physical vector field. -/

namespace Perko.StandardAnalyticFlow

open Perko.Standard Perko.Residues
open Filter Set
open scoped Topology

theorem lift_standard_axis_arch
    {s j k η ξ zCap t a b : ℝ} {u : ℝ → ℝ}
    (hs : 0<s) (hs1 : s<1) (hj : 0<j) (hz : s<zCap)
    (side : Bool) (hzside : if side then 1<zCap else zCap<1)
    (hCap : t<potentialV s j zCap)
    (hArc : IsAxisArch (profile (fun z => -primitiveF k η ξ z)
      (potentialV s j) (Ioi s) side) u t a b) :
    let z (y : ℝ) := branchInverse (potentialV s j) (Ioi s) side (u y)
    ∃ p0 : ℝ, s<p0 ∧ (if side then 1<p0 else p0<1) ∧ potentialV s j p0=t ∧
      Nonempty (TimedAxisArc s j k η ξ a b p0 z) := by
  intro z
  let V := potentialV s j
  let S := normalized_setup (k := k) (η := η) (ξ := ξ) hs hs1 hj false
  let ψ := profile (fun x => -primitiveF k η ξ x) V (Ioi s) side
  have hzdata (w : ℝ) (hw : w ∈ Ioc (0:ℝ) t) :
      let x := branchInverse V (Ioi s) side w
      s<x ∧ (if side then 1<x else x<1) ∧ V x=w := by
    intro x
    obtain ⟨v,hvs,hvside,hvV⟩ := finite_profile_at (k:=k) (η:=η) (ξ:=ξ)
      hs hs1 hj hz side false hzside ⟨hw.1,hw.2.trans hCap.le⟩
    have hbranch : v ∈ Branch (Ioi s) side := by
      refine ⟨hvs,?_⟩
      cases side
      · exact hvside.le
      · exact hvside.le
    have hvX := S.branchInverse_value hbranch
    change branchInverse V (Ioi s) side (V v) = v at hvX
    change V v=w at hvV
    rw [hvV] at hvX
    change x=v at hvX
    rw [hvX]
    exact ⟨hvs,hvside,hvV⟩
  let p0 := branchInverse V (Ioi s) side t
  have hp := hzdata t ⟨hArc.top_pos,le_rfl⟩
  have hbranch : p0 ∈ Branch (Ioi s) side := by
    refine ⟨hp.1,?_⟩
    cases side
    · exact hp.2.1.le
    · exact hp.2.1.le
  have hZc : ContinuousOn z (Icc a b) := by
    have hI := S.inverse_continuousOn_closed (show p0 ∈ Ioi s from hp.1) side hp.2.1
    change ContinuousOn (branchInverse V (Ioi s) side) (Icc 0 (V p0)) ∧ _ at hI
    rw [hp.2.2] at hI
    exact hI.1.comp hArc.continuous hArc.range_mem
  have hEnds : z a=1 ∧ z b=1 := by
    constructor
    · change branchInverse V (Ioi s) side (u a)=1
      rw [hArc.lower]; exact S.branchInverse_of_one side
    · change branchInverse V (Ioi s) side (u b)=1
      rw [hArc.upper]; exact S.branchInverse_of_one side
  have hc := hArc.peak_mem
  have hU (y : ℝ) (hy : y ∈ Ioo a b) : u y ∈ Ioc 0 t := by
    refine ⟨?_,(hArc.range_mem y (Ioo_subset_Icc_self hy)).2⟩
    rcases le_total y (ψ t) with h | h
    · have hh := hArc.inc ⟨le_rfl,hc.1.le⟩ ⟨hy.1.le,h⟩ hy.1
      rwa [hArc.lower] at hh
    · have hh := hArc.dec ⟨h,hy.2.le⟩ ⟨hc.2.le,le_rfl⟩ hy.2
      rwa [hArc.upper] at hh
  have hDom (y : ℝ) (hy : y ∈ Icc a b) : s<z y := by
    rcases hy.1.lt_or_eq with h|h
    · rcases hy.2.lt_or_eq with hh|hh
      · exact (hzdata (u y) (hU y ⟨h,hh⟩)).1
      · rwa [hh,hEnds.2]
    · rwa [←h,hEnds.1]
  have hβ (y : ℝ) (hy : y ∈ Ioo a b) :
      HasDerivAt z ((y+primitiveF k η ξ (z y))*(-(g s j (z y))⁻¹)) y := by
    have h := hzdata (u y) (hU y hy)
    have hbr : z y ∈ Branch (Ioi s) side := by
      refine ⟨h.1,?_⟩
      cases side
      · exact h.2.1.le
      · exact h.2.1.le
    have hne : z y≠1 := by
      cases side
      · exact h.2.1.ne
      · exact h.2.1.ne'
    have hJ := S.branchInverse_deriv hbr hne
    change HasDerivAt (branchInverse V (Ioi s) side) (g s j (z y))⁻¹ (V (z y)) at hJ
    have H : V (z y)=u y := h.2.2
    rw [H] at hJ
    have h₂ := hJ.comp (h:=u) y (hArc.equation y hy)
    convert h₂ using 1
    · rfl
    · change (y+primitiveF k η ξ (z y))*(-(g s j (z y))⁻¹) =
        (g s j (z y))⁻¹*((-primitiveF k η ξ (z y))-y)
      ring
  refine ⟨p0,hp.1,hp.2.1,hp.2.2,?_⟩
  let orient : ℝ := if side then -1 else 1
  have hSign (y : ℝ) (hy : y ∈ Ioo a b) : 0<orient*(-(g s j (z y))⁻¹) := by
    have h := hzdata (u y) (hU y hy)
    cases side
    · simp only [orient,Bool.false_eq_true,ite_false,one_mul,neg_pos,inv_lt_zero]
      exact S.gLeft _ h.1 h.2.1
    · simp only [orient,ite_true,neg_one_mul,neg_neg,inv_pos]
      exact S.gRight _ h.1 h.2.1
  have hOrient : orient=1 ∨ orient= -1 := by cases side <;> simp [orient]
  exact reparametrize_axis_arc (orient := orient) hs hc.1 hc.2 hZc hDom hEnds
    ⟨hArc.lowerTransverse,hArc.upperTransverse⟩
    ⟨by change branchInverse V (Ioi s) side (u (ψ t))=p0; rw [hArc.peak],rfl⟩
    hOrient hSign hβ

end Perko.StandardAnalyticFlow
