import Perko.AnalyticFitTransport

/-! Glue chosen actual midpoint functions from their genuine local
analytic charts. No global analytic extension is used. -/

namespace Perko.QuadraticModel

open OAI.QuinticLienard.PartialCalculus
open Set Filter
open scoped Topology

private theorem derivatives_eq_of_germ {f g : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (he : f =ᶠ[𝓝 p] g) : first f p=first g p ∧ second f p=second g p := by
  unfold first second direction
  rw [he.fderiv_eq]
  exact ⟨rfl,rfl⟩

/-- Only midpoint-germ agreement is needed to identify the canonical
width derivative with the actual chart's width derivative. -/
theorem local_width_derivative_germ {V : Set (ℝ × ℝ)}
    (C : AnalyticFitChart V) {M : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hp : p ∈ V) (he : M =ᶠ[𝓝 p] C.M) :
    second M =ᶠ[𝓝 p] C.v := by
  filter_upwards [he.fderiv (𝕜 := ℝ), C.open_domain.mem_nhds hp] with q hq hV
  unfold second direction
  rw [hq]
  exact C.widthEq q hV

/-- Actual canonical data with analytic germs of midpoint, width
derivative and common branch slope admit a single fit chart. -/
noncomputable def analyticFitChart_of_germs
    {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (M v : ℝ × ℝ → ℝ) (slope : ℝ → ℝ)
    (hgerm : ∀ p ∈ U, ∃ V, ∃ C : AnalyticFitChart V,
      p ∈ V ∧ M =ᶠ[𝓝 p] C.M ∧ v =ᶠ[𝓝 p] C.v ∧ slope =ᶠ[𝓝 p.1] C.slope) :
    AnalyticFitChart U where
  M := M
  v := v
  slope := slope
  open_domain := hU
  domain := by
    intro p hp
    obtain ⟨V,C,hV,hM,hv,hs⟩ := hgerm p hp
    rw [hM.self_of_nhds,hv.self_of_nhds]
    exact C.domain p hV
  Mreg := by
    intro p hp
    obtain ⟨V,C,hV,hM,_,_⟩ := hgerm p hp
    exact (C.Mreg p hV).congr_of_eventuallyEq hM
  vreg := by
    intro p hp
    obtain ⟨V,C,hV,_,hv,_⟩ := hgerm p hp
    exact (C.vreg p hV).congr_of_eventuallyEq hv
  slopeReg := by
    intro p hp
    obtain ⟨V,C,hV,_,_,hs⟩ := hgerm p hp
    exact (C.slopeReg p hV).congr_of_eventuallyEq hs
  widthEq := by
    intro p hp
    obtain ⟨V,C,hV,hM,hv,_⟩ := hgerm p hp
    rw [(derivatives_eq_of_germ hM).2,hv.self_of_nhds]
    exact C.widthEq p hV
  midpointTransport := by
    intro p hp
    obtain ⟨V,C,hV,hM,_,hs⟩ := hgerm p hp
    unfold advect
    rw [(derivatives_eq_of_germ hM).1,(derivatives_eq_of_germ hM).2,
      hM.self_of_nhds,hs.self_of_nhds]
    exact C.midpointTransport p hV
  vTransport := by
    intro p hp
    obtain ⟨V,C,hV,hM,hv,_⟩ := hgerm p hp
    unfold advect
    rw [(derivatives_eq_of_germ hv).1,(derivatives_eq_of_germ hv).2,
      hM.self_of_nhds,hv.self_of_nhds]
    exact C.vTransport p hV

/-- Variant when the actual canonical width derivative is defined by
differentiating the canonical midpoint. -/
noncomputable def analyticFitChart_of_midpoint_germs
    {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (M : ℝ × ℝ → ℝ) (slope : ℝ → ℝ)
    (hgerm : ∀ p ∈ U, ∃ V, ∃ C : AnalyticFitChart V,
      p ∈ V ∧ M =ᶠ[𝓝 p] C.M ∧ slope =ᶠ[𝓝 p.1] C.slope) :
    AnalyticFitChart U :=
  analyticFitChart_of_germs hU M (second M) slope (by
    intro p hp
    obtain ⟨V,C,hV,hM,hs⟩ := hgerm p hp
    exact ⟨V,C,hV,hM,local_width_derivative_germ C hV hM,hs⟩)

end Perko.QuadraticModel
