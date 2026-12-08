import Perko.GlobalReturnCount
import Perko.LargeBUniqueness
namespace Perko.Standard
open Set Filter MeasureTheory Perko.Residues
open scoped Topology
noncomputable section

def AxisOrder (s j k η ξ : ℝ) : Prop :=
  ∀ {γ : ℝ → Plane} (_hsol : Solves (field (primitiveF k η ξ) (g s j)) γ)
    (hstrip : ∀ t, γ t ∈ InStrip (Ioi s))
    (p : Passage γ true) (q : Passage γ false)
    (hp : PassageGraph p) (hq : PassageGraph q)
    (hl : q.lower = p.lower) (_hu : q.upper = p.upper),
    let F := primitiveF k η ξ
    let V := potentialV s j
    let phiL := profile F V (Ioi s) false
    let phiR := profile F V (Ioi s) true
    let cL := fun y => deriv phiL (V (hq.x y))
    let cR := fun y => deriv phiR (V (hp.x y))
    let a := p.lower
    let b := p.upper
    let v := fun c : ℝ → ℝ => FixedTopEndpoints.untanh
      (((∫ y in a..b, c y) + Real.log (-a)-Real.log b)/2)
    v cL < v cR

theorem period_divergence_of_matching_axis_order
    {s j k η ξ : ℝ} (hs : 0 < s) (hs1 : s < 1) (hj : 0 < j) (order : AxisOrder s j k η ξ)
    {γ : ℝ → Plane} (J : PeriodicSol (F := primitiveF k η ξ) (g := g s j) (Ioi s) γ) :
    ∃ t₀ T : ℝ, 0 < T ∧ Function.Periodic γ T ∧
      (∫ t in t₀..t₀+T, -damping k η ξ (γ t).1) < 0 := by
  let F := primitiveF k η ξ
  let f := damping k η ξ
  let S := normalized_setup (k := k) (η := η) (ξ := ξ) hs hs1 hj true
  obtain ⟨p,q,hjoin,hU,hL,hper⟩ := S.onePair J
  obtain ⟨P,_,_⟩ := S.graphAndArm J.1 J.2.2.2 p
  obtain ⟨Q,_,_⟩ := S.graphAndArm J.1 J.2.2.2 q
  have hR := order J.1 J.2.2.2 p q P Q hL.symm hU.symm
  have horder := untanh_strictMono.lt_iff_lt.mp hR
  have hf : ContinuousOn f (Ioi s) := by
    intro z hz
    change s < z at hz
    have hz' := hs.trans hz
    unfold f damping
    fun_prop (disch := positivity)
  have hF (z : ℝ) (hz : z ∈ Ioi s) : HasDerivAt F (f z) z := primitiveF_deriv (hs.trans hz)
  have hPR := S.graph_axis_integral J.1 J.2.2.2 P hf hF
  have hQL := S.graph_axis_integral J.1 J.2.2.2 Q hf hF
  let CR := fun y => deriv (profile F (potentialV s j) (Ioi s) true) (potentialV s j (P.x y))
  let CL := fun y => deriv (profile F (potentialV s j) (Ioi s) false) (potentialV s j (Q.x y))
  change (∫ y in p.lower..p.upper, CR y) = 1*(∫ t in p.first..p.last, f (γ t).1) at hPR
  change (∫ y in q.lower..q.upper, CL y) = -1*(∫ t in q.first..q.last, f (γ t).1) at hQL
  rw [← hL,← hU] at hQL
  change (((∫ y in p.lower..p.upper, CL y) + Real.log (-p.lower) - Real.log p.upper)/2) <
    (((∫ y in p.lower..p.upper, CR y) + Real.log (-p.lower) - Real.log p.upper)/2) at horder
  rw [hPR,hQL] at horder
  rw [hjoin] at horder
  have hcγ : Continuous γ := (show Differentiable ℝ γ from fun t => (J.1 t).differentiableAt).continuous
  have hc : Continuous (fun t => f (γ t).1) :=
    hf.comp_continuous hcγ.fst fun t => J.2.2.2 t
  have hsum := intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable (μ := volume) p.first p.last)
    (hc.intervalIntegrable (μ := volume) p.last q.last)
  rw [hjoin] at hsum
  have hpos : p.first < q.last := p.before.trans (hjoin.symm ▸ q.before)
  refine ⟨p.first,q.last-p.first,sub_pos.2 hpos,hper,?_⟩
  rw [show p.first+(q.last-p.first)=q.last by ring,intervalIntegral.integral_neg,← hsum]
  linarith

theorem atMostOne_standard_of_matching_axis_order
    {s j k η ξ : ℝ} (hs : 0 < s) (hs1 : s < 1) (hj : 0 < j) (order : AxisOrder s j k η ξ) :
    AtMostOne (fun C => IsPeriodicOrbit (standardField s j k η ξ) C ∧ ∀ p ∈ C, s < p.1) := by
  let F := primitiveF k η ξ
  let G := g s j
  let S := normalized_setup (k := k) (η := η) (ξ := ξ) hs hs1 hj true
  have hC := S.field_smooth
  have neg (C : Set Plane) (hPer : IsPeriodicOrbit (field F G) C)
      (hmem : C ⊆ InStrip (Ioi s)) :
      ∃ (γ : ℝ → Plane) (t₀ T : ℝ), 0 < T ∧ Function.Periodic γ T ∧
        Solves (field F G) γ ∧ range γ = C ∧ (∫ t in t₀..t₀+T, divergence (field F G) (γ t)) < 0 := by
    obtain ⟨γ,T,hT,hper,hsol,⟨a,ha⟩,hR⟩ := hPer
    have hU (t : ℝ) : γ t ∈ InStrip (Ioi s) := hmem (hR ▸ mem_range_self t)
    have hjj : PeriodicSol (F := F) (g := G) (Ioi s) γ :=
      ⟨hsol,⟨T,hT,hper⟩,⟨a,0,ha⟩,hU⟩
    obtain ⟨t₀,P,hP,hPper,hneg⟩ := period_divergence_of_matching_axis_order hs hs1 hj order hjj
    refine ⟨γ,t₀,P,hP,hPper,hsol,hR,?_⟩
    convert hneg using 1
    apply intervalIntegral.integral_congr
    intro t _
    have hF := primitiveF_deriv (k := k) (η := η) (ξ := ξ) (hs.trans (hU t))
    have hgD := (S.smoothG.contDiffAt (isOpen_Ioi.mem_nhds (hU t))).differentiableAt (by decide)
    exact divergence_field hF hgD
  have cnt := S.atMostOne_of_negative_divergence neg
  intro A B ha hb
  have ha' := normalized_periodic_image hs true ha.2 ha.1
  have hb' := normalized_periodic_image hs true hb.2 hb.1
  exact Set.image_injective.mpr (normalizedTransformation_injective k η ξ true) (cnt _ _ ha' hb')


end
end Perko.Standard
