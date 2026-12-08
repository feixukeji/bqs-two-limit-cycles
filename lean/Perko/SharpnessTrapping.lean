import Perko.Annulus

namespace Perko
open Set Filter TuriMath.PoincareBendixson
open scoped Topology
noncomputable section

theorem periodic_omega_forward {X : Field} {U K : Set Plane} {γ : ℝ → Plane}
    (ho : IsOpen U) (hx : ContDiffOn ℝ 1 X U) (hK : IsCompact K) (hKU : K ⊆ U)
    (htrap : ∀ t ≥ 0, γ t ∈ K) (hs : ∀ t ≥ 0, HasDerivAt γ (X (γ t)) t) (hfree : ∀ p ∈ K, X p ≠ 0) :
    ∃ δ, A.IsFullSolution X U δ ∧ (∃ T > 0, Function.Periodic δ T) ∧
      (∃ a b, δ a ≠ δ b) ∧ A.omegaLim γ = range δ := by
  have hmem : ∀ᶠ t in atTop, γ t ∈ K := (eventually_ge_atTop (0:ℝ)).mono htrap
  have sub : A.omegaLim γ ⊆ K := by
    intro p hp
    exact hK.isClosed.mem_of_mapClusterPt (A.mem_omegaLim_iff _ _ |>.mp hp) hmem
  have hcl : IsClosed (A.omegaLim γ) := isClosed_omegaLimit _ _ _
  have compact := hK.of_isClosed_subset hcl sub
  have nonempty : (A.omegaLim γ).Nonempty := by
    have hμ : Filter.map γ atTop ≤ 𝓟 K := le_principal_iff.mpr (hmem)
    obtain ⟨p,_,hp⟩ := hK.exists_mapClusterPt hμ
    exact ⟨p,(A.mem_omegaLim_iff _ _).mpr hp⟩
  have nope (p) (hp : p ∈ A.omegaLim γ) := hfree p (sub hp)
  have empty : {p | p ∈ A.omegaLim γ ∧ X p = 0} = ∅ := by
    ext p; simp only [mem_ofPred_eq,notMem_empty,iff_false,not_and]
    exact nope p
  have forward : A.IsForwardSolution X U γ := fun t ht => ⟨hKU (htrap t ht),(hs t ht).hasDerivWithinAt⟩
  rcases TuriMath.PoincareBendixson.main U X γ ho hx forward nonempty compact (sub.trans hKU)
    (empty ▸ finite_empty) with ⟨p,hp,eq⟩|h|⟨_,E,O,_,hE,hO,eq⟩
  · exact (nope p (eq ▸ mem_singleton p) hp).elim
  · exact h
  · have en : E = ∅ := eq_empty_iff_forall_notMem.mpr (fun p hp =>
        nope p (eq ▸ Or.inl hp) (hE _ hp))
    have on : O = ∅ := eq_empty_iff_forall_notMem.mpr fun δ hδ => by
      obtain ⟨_,e,he,_⟩ := hO δ hδ
      simp only [en,notMem_empty] at he
    simp [en,on] at eq
    exact (nonempty.ne_empty eq).elim

private theorem forward_barriers {ι : Type*} [Finite ι]
    {f d : ι → ℝ → ℝ} (hs : ∀ i t, HasDerivAt (f i) (d i t) t)
    (h0 : ∀ i, f i 0 < 0)
    (hin : ∀ t ≥ 0, (∀ i, f i t ≤ 0) → ∀ i, f i t = 0 → d i t < 0) :
    ∀ t ≥ 0, ∀ i, f i t < 0 := by
  intro t ht i
  by_contra! hf
  let bad := ⋃ j, (f j) ⁻¹' Ici (0:ℝ)
  let K := Icc 0 t ∩ bad
  have hc (i) : Continuous (f i) := continuous_iff_continuousAt.mpr fun t => (hs i t).continuousAt
  have hk : IsCompact K := isCompact_Icc.inter_right
    (isClosed_iUnion_of_finite (fun j => isClosed_Ici.preimage (hc j)))
  obtain ⟨s,hsK,hmin⟩ := hk.exists_isLeast ⟨t,⟨ht,le_rfl⟩,mem_iUnion.mpr ⟨i,hf⟩⟩
  obtain ⟨j,hj⟩ := mem_iUnion.mp hsK.2
  change 0 ≤ f j s at hj
  have hsp : 0<s := by
    refine lt_of_le_of_ne hsK.1.1 ?_
    intro h
    have H : 0 ≤ f j 0 := by simpa only [← h] using hj
    exact H.not_gt (h0 j)
  have hprev (j) : ∀ u ∈ Ico 0 s, f j u<0 := by
    intro u hu
    by_contra! h
    exact hu.2.not_ge (hmin ⟨⟨hu.1,hu.2.le.trans hsK.1.2⟩,mem_iUnion.mpr ⟨j,h⟩⟩)
  have hz : ∀ᶠ u in 𝓝[<] s, 0<u := nhdsWithin_le_nhds (Ioi_mem_nhds hsp)
  have hle (i) : f i s ≤ 0 := by
    by_contra! h
    have hleft : Tendsto (f i) (𝓝[<] s) (𝓝 (f i s)) :=
      (hc i).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hf' : ∀ᶠ u in 𝓝[<] s, 0 < f i u := (tendsto_order.mp hleft).1 _ h
    obtain ⟨u,hu,hu',hu''⟩ := (hf'.and (hz.and self_mem_nhdsWithin)).exists
    exact (hprev i u ⟨hu'.le,hu''⟩).not_gt hu
  have he := (hle j).antisymm hj
  have hl := (hs j s).tendsto_slope.mono_left (nhdsLT_le_nhdsNE s)
  have hd : ∀ᶠ u in 𝓝[<] s, slope (f j) s u < 0 :=
    (tendsto_order.mp hl).2 _ (hin s hsp.le hle j he)
  obtain ⟨u,hu,hu',hu''⟩ := (hd.and (hz.and self_mem_nhdsWithin)).exists
  have hp := hprev j u ⟨hu'.le,hu''⟩
  rw [slope_def_field] at hu
  exact (div_pos_of_neg_of_neg (by linarith) (sub_neg.mpr hu'')).not_gt hu

/-- Inward derivative at every active inequality of a compact region gives
a periodic orbit, provided the region has no zero of the vector field. -/
theorem periodic_of_inward {ι : Type*} [Finite ι] {X : Field}
    (hX : ContDiff ℝ 1 X) (f : ι → Plane → ℝ)
    (hf : ∀ i, Differentiable ℝ (f i))
    (hK : IsCompact {z | ∀ i, f i z ≤ 0})
    (hin : ∀ z, (∀ i, f i z ≤ 0) → ∀ i, f i z = 0 →
      fderiv ℝ (f i) z (X z) < 0)
    (hnz : ∀ z, (∀ i, f i z ≤ 0) → X z ≠ 0)
    (x : Plane) (hx : ∀ i, f i x < 0) :
    ∃ C, IsPeriodicOrbit X C ∧ C ⊆ {z | ∀ i, f i z ≤ 0} := by
  let K := {z : Plane | ∀ i, f i z ≤ 0}
  obtain ⟨W,k,l,hk,hl,he⟩ := OAI.QuinticLienard.GlobalODE.exists_bounded_lipschitz_cutoff_on
    X hK isOpen_univ (subset_univ K) hX.contDiffOn
  let γ := OAI.QuinticLienard.GlobalODE.flow W hk hl x
  have hzero : γ 0 = x := OAI.QuinticLienard.GlobalODE.flow_zero W hk hl x
  have hγ (t) : HasDerivAt γ (W (γ t)) t := OAI.QuinticLienard.GlobalODE.flow_deriv W hk hl x t
  have htrap : ∀ t ≥ 0, γ t ∈ K := by
    have hd (i) (t : ℝ) : HasDerivAt (fun t => f i (γ t))
        (fderiv ℝ (f i) (γ t) (W (γ t))) t := by
      simpa [Function.comp_def] using (((hf i (γ t)).hasFDerivAt).comp t (hγ t).hasFDerivAt).hasDerivAt
    have H := forward_barriers hd (by simpa [hzero] using hx)
      (fun t _ ht i hi => by
        rw [(he _ ht).self_of_nhds]
        exact hin _ ht i hi)
    exact fun t ht i => (H t ht i).le
  obtain ⟨δ,hs,⟨T,hT,hper⟩,⟨a,b,hn⟩,hδ⟩ :=
    periodic_omega_forward isOpen_univ hX.contDiffOn hK (subset_univ K)
      htrap (fun t ht => by rw [← (he _ (htrap t ht)).self_of_nhds]; exact hγ t) hnz
  refine ⟨range δ,⟨δ,T,hT,hper,fun t => ?_,?_,rfl⟩,?_⟩
  · exact (hs t).2
  · by_contra! h
    exact hn ((h a).trans (h b).symm)
  · intro z hz
    exact hK.isClosed.mem_of_mapClusterPt ((A.mem_omegaLim_iff _ _).mp (hδ ▸ hz))
      ((eventually_ge_atTop (0:ℝ)).mono htrap)

end
end Perko
