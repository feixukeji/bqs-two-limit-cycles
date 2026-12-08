import Perko.AxisGermsFromTimedArc

/-! Convert the analytic physical endpoint germs into the real
canonical axis fit witness. Positive-base agreement, even with
shrinking local neighborhoods, determines the axis germ by the
analytic identity theorem in the physical peak parameter. -/

namespace Perko.StandardAnalyticFlow

open Perko.Standard Perko.Residues ArcComparison
open Set Filter
open scoped Topology ContDiff

/-- Positive endpoint equality in a possibly shrinking peak
neighborhood determines a uniform axis endpoint germ. Analytic
uniqueness is used only in a common finite local peak interval,
separately for each strictly positive base. -/
theorem canonical_axis_ends_of_positive_germs
    {s j k η ξ zCap p0 : ℝ} {L U : ℝ × ℝ → ℝ}
    (hs : 0<s) (hs1 : s<1) (hj : 0<j) (hz : s<zCap)
    (side : Bool) (hSide : if side then 1<zCap else zCap<1)
    (hp : 0<p0) (ht : potentialV s j p0 ∈ Ioo 0 (potentialV s j zCap))
    (hL : ContDiffAt ℝ ω L (1,p0)) (hU : ContDiffAt ℝ ω U (1,p0))
    {Z : ℝ → ℝ} (hZ : Tendsto Z (𝓝[>] (0:ℝ)) (𝓝 1))
    (hMatches : let φ := profile (fun z => -primitiveF k η ξ z) (potentialV s j) (Ioi s) side
      ∀ᶠ h in 𝓝[>] (0:ℝ),
        (fun p => L (Z h,p)) =ᶠ[𝓝 p0] (fun p => finiteLower φ h (potentialV s j p)) ∧
        (fun p => U (Z h,p)) =ᶠ[𝓝 p0] (fun p => finiteUpper φ h (potentialV s j p))) :
    let φ := profile (fun z => -primitiveF k η ξ z) (potentialV s j) (Ioi s) side
    ∀ᶠ p in 𝓝 p0, potentialV s j p ∈ Ioo 0 (potentialV s j zCap) ∧
      L (1,p)=axisLower φ (potentialV s j p) ∧ U (1,p)=axisUpper φ (potentialV s j p) := by
  intro φ
  let V := potentialV s j
  let cap := V zCap
  let t0 := V p0
  have ht0 : t0 ∈ Ioo 0 cap := ht
  have hRect : {q : ℝ × ℝ | ContDiffAt ℝ ω L q ∧ ContDiffAt ℝ ω U q} ∈ 𝓝 (1,p0) :=
    hL.eventually (by simp) |>.and (hU.eventually (by simp))
  obtain ⟨Zset,hZset,Pset,hPset,hRect⟩ := mem_nhds_prod_iff.mp hRect
  have h₁ : (1:ℝ) ∈ Zset := mem_of_mem_nhds hZset
  have hBound : {p | 0<p ∧ V p ∈ Ioo (t0/2) cap} ∈ 𝓝 p0 := by
    filter_upwards [lt_mem_nhds hp,(potentialV_deriv hp).continuousAt
      (Ioo_mem_nhds (half_lt_self ht0.1) ht0.2)] with p hP hV
    exact ⟨hP,hV⟩
  obtain ⟨a,b,hab,hBand⟩ := mem_nhds_iff_exists_Ioo_subset.mp (Filter.inter_mem hPset hBound)
  let J := Ioo a b
  have hP0 : p0 ∈ J := hab
  have hGood (p : ℝ) (hp : p ∈ J) :
      p ∈ Pset ∧ 0<p ∧ V p ∈ Ioo (t0/2) cap := hBand hp
  have hZevent : ∀ᶠ h in 𝓝[>] (0:ℝ), Z h ∈ Zset := hZ hZset
  have hUniform : ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ p ∈ J,
      L (Z h,p)=finiteLower φ h (V p) ∧ U (Z h,p)=finiteUpper φ h (V p) := by
    filter_upwards [hZevent,Ioo_mem_nhdsGT (half_pos ht0.1),hMatches] with h hZ' hh hM
    have Ha (p : ℝ) (hp : p ∈ J) :
        ContDiffAt ℝ ω (fun p => finiteLower φ h (V p)) p ∧
        ContDiffAt ℝ ω (fun p => finiteUpper φ h (V p)) p := by
      have hV' := hGood p hp
      have hab := canonical_endpoints_analytic (k:=k) (η:=η) (ξ:=ξ) hs hs1 hj hz
        side false hSide hh.1 (hh.2.trans hV'.2.2.1) hV'.2.2.2
      have hg : ContDiffAt ℝ ω (fun p' : ℝ => (V p',h)) p :=
        (potential_contDiffAt (s:=s) (j:=j) hV'.2.1.ne').prodMk contDiffAt_const
      exact ⟨hab.1.comp (f:=fun p' : ℝ => (V p',h)) (g:=fun q => finiteLower φ q.2 q.1) p hg,
        hab.2.1.comp (f:=fun p' : ℝ => (V p',h)) (g:=fun q => finiteUpper φ q.2 q.1) p hg⟩
    have Hb (p : ℝ) (hp : p ∈ J) :
        ContDiffAt ℝ ω (fun p => L (Z h,p)) p ∧ ContDiffAt ℝ ω (fun p => U (Z h,p)) p := by
      have hReg := hRect (show (Z h,p) ∈ Zset ×ˢ Pset from ⟨hZ',(hGood p hp).1⟩)
      have hI : ContDiffAt ℝ ω (fun p : ℝ => (Z h,p)) p :=
        contDiffAt_const.prodMk contDiffAt_id
      exact ⟨hReg.1.comp (f:=fun p : ℝ => (Z h,p)) (g:=L) p hI,
        hReg.2.comp (f:=fun p : ℝ => (Z h,p)) (g:=U) p hI⟩
    have hJP : IsPreconnected J := isPreconnected_Ioo
    have heL := (show AnalyticOnNhd ℝ (fun p => L (Z h,p)) J from
        fun p hp => (Hb p hp).1.analyticAt).eqOn_of_preconnected_of_eventuallyEq
      (fun p hp => (Ha p hp).1.analyticAt) hJP hP0 hM.1
    have heU := (show AnalyticOnNhd ℝ (fun p => U (Z h,p)) J from
        fun p hp => (Hb p hp).2.analyticAt).eqOn_of_preconnected_of_eventuallyEq
      (fun p hp => (Ha p hp).2.analyticAt) hJP hP0 hM.2
    exact fun p hp => ⟨heL hp,heU hp⟩
  have hAxisData := normalized_axis_data (k:=k) (η:=η) (ξ:=ξ) hs hs1 hj hz side false hSide
  filter_upwards [Ioo_mem_nhds hab.1 hab.2] with p hpJ
  have hV : V p ∈ Ioo 0 cap := ⟨(half_pos ht0.1).trans (hGood p hpJ).2.2.1,(hGood p hpJ).2.2.2⟩
  have hLim := hAxisData.1 (V p) hV
  have hReg := hRect (show ((1:ℝ),p) ∈ Zset ×ˢ Pset from ⟨h₁,(hGood p hpJ).1⟩)
  have hComp : Tendsto (fun h => (Z h,p)) (𝓝[>] (0:ℝ)) (𝓝 (1,p)) := hZ.prodMk_nhds tendsto_const_nhds
  have heL : (fun h => finiteLower φ h (V p)) =ᶠ[𝓝[>] (0:ℝ)] (fun h => L (Z h,p)) :=
    hUniform.mono (fun h hU => (hU p hpJ).1.symm)
  have heU : (fun h => finiteUpper φ h (V p)) =ᶠ[𝓝[>] (0:ℝ)] (fun h => U (Z h,p)) :=
    hUniform.mono (fun h hU => (hU p hpJ).2.symm)
  exact ⟨hV,tendsto_nhds_unique (hReg.1.continuousAt.tendsto.comp hComp) (hLim.1.congr' heL),
    tendsto_nhds_unique (hReg.2.continuousAt.tendsto.comp hComp) (hLim.2.1.congr' heU)⟩

end Perko.StandardAnalyticFlow
