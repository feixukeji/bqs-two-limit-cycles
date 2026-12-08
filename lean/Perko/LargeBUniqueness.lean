import Perko.GlobalReturnCount
import Perko.NormalizedAxisComparison

namespace Perko.Standard
open Set Filter MeasureTheory Perko.Residues
open scoped Topology
noncomputable section

theorem untanh_strictMono : StrictMono FixedTopEndpoints.untanh := by
  apply strictMono_of_deriv_pos
  intro t
  rw [(FixedTopEndpoints.untanh_deriv t).deriv]
  obtain ⟨hl,hr⟩ := abs_lt.mp (FixedTopEndpoints.untanh_abs t)
  nlinarith [mul_pos (show 0 < 1+FixedTopEndpoints.untanh t by linarith)
    (show 0 < 1-FixedTopEndpoints.untanh t by linarith)]

/-- The reversed first-order Liénard field has negative divergence
integral over a complete period of each actual orbit. -/
theorem actual_largeB_period_divergence
    {s j k η ξ : ℝ} (hs : 0 < s) (hj : 0 < j) (hk : 0 < k)
    (hη : s < η) (hη1 : η < 1) (hξ : 1 ≤ ξ)
    (hB : residueC s j k η ξ * (theta s j)^2 ≤ residueB s j k η ξ)
    {γ : ℝ → Plane} (J : PeriodicSol (F := primitiveF k η ξ) (g := g s j) (Ioi s) γ) :
    ∃ t₀ T : ℝ, 0 < T ∧ Function.Periodic γ T ∧
      (∫ t in t₀..t₀+T, -damping k η ξ (γ t).1) < 0 := by
  let F := primitiveF k η ξ
  let f := damping k η ξ
  let S := normalized_setup (k := k) (η := η) (ξ := ξ) hs (hη.trans hη1) hj true
  obtain ⟨p,q,hjoin,hU,hL,hper⟩ := S.onePair J
  obtain ⟨P,_,_⟩ := S.graphAndArm J.1 J.2.2.2 p
  obtain ⟨Q,_,_⟩ := S.graphAndArm J.1 J.2.2.2 q
  have hR := actual_largeB_matching_axis hs hj hk hη hη1 hξ hB J.1 J.2.2.2 p q P Q hL.symm hU.symm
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


theorem divergence_field {F g : ℝ → ℝ} {p : Plane} {f : ℝ}
    (hF : HasDerivAt F f p.1) (hg : DifferentiableAt ℝ g p.1) :
    divergence (field F g) p = -f := by
  have h₁ := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x := p)
  have h₂ := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x := p)
  have h := (h₂.sub (hF.hasFDerivAt.comp p h₁)).prodMk
    (hg.hasFDerivAt.neg.comp p h₁)
  have hfd := h.fderiv
  change fderiv ℝ (field F g) p = _ at hfd
  unfold divergence
  rw [hfd]
  simp

/-- The actual large-residue branch of W1, with no fixed-curvature preprint
input. Relative to the classical planar-flow admission above this is
unconditional; the conclusion counts geometric periodic orbits. -/
theorem atMostOne_standard_largeB_unconditional
    {s j k η ξ : ℝ} (hs : 0 < s) (hj : 0 < j) (hk : 0 < k)
    (hη : s < η) (hη1 : η < 1) (hξ : 1 ≤ ξ)
    (hB : residueC s j k η ξ * (theta s j)^2 ≤ residueB s j k η ξ) :
    AtMostOne (fun C => IsPeriodicOrbit (standardField s j k η ξ) C ∧ ∀ p ∈ C, s < p.1) := by
  let F := primitiveF k η ξ
  let G := g s j
  let S := normalized_setup (k := k) (η := η) (ξ := ξ) hs (hη.trans hη1) hj true
  have hC := S.field_smooth
  have neg (C : Set Plane) (hPer : IsPeriodicOrbit (field F G) C)
      (hmem : C ⊆ InStrip (Ioi s)) :
      ∃ (γ : ℝ → Plane) (t₀ T : ℝ), 0 < T ∧ Function.Periodic γ T ∧
        Solves (field F G) γ ∧ range γ = C ∧ (∫ t in t₀..t₀+T, divergence (field F G) (γ t)) < 0 := by
    obtain ⟨γ,T,hT,hper,hsol,⟨a,ha⟩,hR⟩ := hPer
    have hU (t : ℝ) : γ t ∈ InStrip (Ioi s) := hmem (hR ▸ mem_range_self t)
    have hjj : PeriodicSol (F := F) (g := G) (Ioi s) γ :=
      ⟨hsol,⟨T,hT,hper⟩,⟨a,0,ha⟩,hU⟩
    obtain ⟨t₀,P,hP,hPper,hneg⟩ := actual_largeB_period_divergence hs hj hk hη hη1 hξ hB hjj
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


/-- The large-residue Case 6 count in the original quadratic time and
coordinates, without an input from the fixed-curvature preprint. -/
theorem original_case6_largeB_unconditional
    {q b d e c S B σ ℓ h r η ξ : ℝ} (row : Chart.Row d S B σ ℓ h r)
    (hq : 0 < q) (hℓ : 0 < ℓ) (hℓh : ℓ < h) (hr : 0 < r) (hk : 0 < σ*c)
    (hL : b-d-q*c = -(S+B)) (hD : -q*e-d*b = S*B)
    (hη : ℓ/h < η) (hη1 : η < 1) (hξ : 1 ≤ ξ)
    (hfac : ∀ z : ℝ, (σ*c)*z^2-(q/h)*z+(-σ*d*(e+c*d)/h^2) = (σ*c)*(z-η)*(z-ξ))
    (hB : residueC (ℓ/h) (r/h) (σ*c) η ξ * (theta (ℓ/h) (r/h))^2 ≤
      residueB (ℓ/h) (r/h) (σ*c) η ξ) :
    AtMostOne (IsLimitCycle (NormalForms.formIII (-q) b d e c)) := by
  intro A D hA hD'
  have hh := hℓ.trans hℓh
  have hs := row.elim (fun t => Or.inl t.1) (fun t => Or.inr t.1)
  have hs' : σ ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
  apply Set.image_injective.mpr (Chart.inj (e := e) (c := c) (d := d) hs' hh.ne')
  have convert_one (C : Set Plane) (hC : IsLimitCycle (NormalForms.formIII (-q) b d e c) C) :
      IsPeriodicOrbit (standardField (ℓ/h) (r/h) (σ*c) η ξ) (Chart.map e c d σ h '' C) ∧
        ∀ p ∈ Chart.map e c d σ h '' C, ℓ/h < p.1 := by
    have hi := Chart.interior_cycle_image row hq hℓ hℓh hr hk.le hL hD hC
    refine ⟨Chart.orbit_congr_on ?_ hi.1.1, hi.2⟩
    intro p hp
    unfold OneRoot.damping OneRoot.normalizedG standardField g damping
    dsimp only
    rw [hfac]
    simp [sub_eq_add_neg,neg_mul]
  exact atMostOne_standard_largeB_unconditional (div_pos hℓ hh) (div_pos hr hh) hk hη hη1 hξ hB
    _ _ (convert_one A hA) (convert_one D hD')

end
end Perko.Standard
