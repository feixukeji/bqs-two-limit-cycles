import Perko.MatchingGeometry
import OAI.Analysis.LienardCycles.GlobalODE
import Theorems.PoincareBendixson.Proof

/-! The return on an annular region: a compact invariant region with no
equilibrium forces repeated passages across the physical z=1 section. -/
namespace Perko.Standard
open Set Filter TuriMath.PoincareBendixson
open scoped Topology
noncomputable section

theorem periodic_omega_of_trapped {X : Field} {U K : Set Plane} {γ : ℝ → Plane}
    (ho : IsOpen U) (hx : ContDiffOn ℝ 1 X U) (hK : IsCompact K) (hKU : K ⊆ U)
    (htrap : ∀ t, γ t ∈ K) (hs : Solves X γ) (hfree : ∀ p ∈ K, X p ≠ 0) :
    ∃ δ, A.IsFullSolution X U δ ∧ (∃ T > 0, Function.Periodic δ T) ∧
      (∃ a b, δ a ≠ δ b) ∧ A.omegaLim γ = range δ := by
  have sub := (Lemmas.omegaLim_subset_of_forall_mem hK.isClosed htrap).1
  have hcl : IsClosed (A.omegaLim γ) := isClosed_omegaLimit _ _ _
  have compact := hK.of_isClosed_subset hcl sub
  have nonempty : (A.omegaLim γ).Nonempty := by
    have hμ : Filter.map γ atTop ≤ 𝓟 K := le_principal_iff.mpr (mem_map.mpr (univ_mem' htrap))
    obtain ⟨p,_,hp⟩ := hK.exists_mapClusterPt hμ
    exact ⟨p,(A.mem_omegaLim_iff _ _).mpr hp⟩
  have nope (p) (hp : p ∈ A.omegaLim γ) := hfree p (sub hp)
  have empty : {p | p ∈ A.omegaLim γ ∧ X p = 0} = ∅ := by
    ext p; simp only [mem_setOf_eq,notMem_empty,iff_false,not_and]
    exact nope p
  have forward : A.IsForwardSolution X U γ := fun t _ => ⟨hKU (htrap t),(hs t).hasDerivWithinAt⟩
  rcases TuriMath.PoincareBendixson.main U X γ ho hx forward nonempty compact (sub.trans hKU)
    (empty ▸ finite_empty) with ⟨p,hp,eq⟩|h|⟨_,E,O,_,hE,hO,eq⟩
  · exact (nope p (eq ▸ mem_singleton p) hp).elim
  · exact h
  · have en : E = ∅ := eq_empty_iff_forall_notMem.mpr (fun p hp =>
        nope p (eq ▸ Or.inl hp) (hE _ hp))
    have on : O = ∅ := eq_empty_iff_forall_notMem.mpr fun δ hδ => by
      obtain ⟨_,e,he,_⟩ := hO δ hδ
      simpa only [en,notMem_empty] using he
    simp [en,on] at eq
    exact (nonempty.ne_empty eq).elim

theorem Setup.frequent_sides {F g V : ℝ → ℝ} {I : Set ℝ} (S : Setup F g V I)
    {γ : ℝ → Plane} {K : Set Plane} (hK : IsCompact K) (hKI : K ⊆ InStrip I)
    (htrap : ∀ t, γ t ∈ K) (hs : Solves (field F g) γ) (hfree : ∀ p ∈ K, field F g p ≠ 0) :
    (∃ᶠ t in atTop, 1 < (γ t).1) ∧ (∃ᶠ t in atTop, (γ t).1 < 1) := by
  obtain ⟨δ,hδ,⟨T,hT,hper⟩,hn,he⟩ := periodic_omega_of_trapped (S.isOpen.preimage continuous_fst)
    S.field_smooth hK hKI htrap hs hfree
  have J : PeriodicSol (F:=F) (g:=g) I δ :=
    ⟨fun t => (hδ t).2,⟨T,hT,hper⟩,hn,fun t => (hδ t).1⟩
  obtain ⟨⟨t,ht,hv⟩,hR,hL,_⟩ := S.axisPassages J
  obtain ⟨R,h₀⟩ := hR t ht hv
  have hnR : (δ R.last).2 < 0 := R.signLast
  obtain ⟨L,h₁⟩ := hL R.last R.onLast hnR
  have hmem (t : ℝ) : MapClusterPt (δ t) atTop γ :=
    (A.mem_omegaLim_iff _ _).mp (he ▸ mem_range_self t)
  obtain ⟨p,hp,hp'⟩ := exists_between R.before
  obtain ⟨q,hq,hq'⟩ := exists_between L.before
  have gp : δ p ∈ {p : Plane | 1 < p.1} := R.side p ⟨hp,hp'⟩
  have gq : δ q ∈ {p : Plane | p.1 < 1} := L.side q ⟨hq,hq'⟩
  exact ⟨(mapClusterPt_iff_frequently.mp (hmem p)) {p : Plane | 1 < p.1}
      ((isOpen_lt continuous_const continuous_fst).mem_nhds gp),
    (mapClusterPt_iff_frequently.mp (hmem q)) {p : Plane | p.1 < 1}
      ((isOpen_lt continuous_fst continuous_const).mem_nhds gq)⟩

/-- In particular every such solution revisits the section after any given time. -/
theorem Setup.cross_section_later {F g V : ℝ → ℝ} {I : Set ℝ} (S : Setup F g V I)
    {γ : ℝ → Plane} {K : Set Plane} (hK : IsCompact K) (hKI : K ⊆ InStrip I)
    (htrap : ∀ t, γ t ∈ K) (hs : Solves (field F g) γ) (hfree : ∀ p ∈ K, field F g p ≠ 0)
    (t : ℝ) : ∃ u > t, (γ u).1 = 1 := by
  obtain ⟨above,below⟩ := S.frequent_sides hK hKI htrap hs hfree
  obtain ⟨a,ha,ha'⟩ := (frequently_atTop.mp below) (t+1)
  obtain ⟨b,hb,hb'⟩ := (frequently_atTop.mp above) a
  have hc : Continuous (fun s => (γ s).1) := (show Differentiable ℝ γ from
    fun s => (hs s).differentiableAt).continuous.fst
  obtain ⟨v,hv,he⟩ := intermediate_value_Icc hb hc.continuousOn
    (show 1 ∈ Icc (γ a).1 (γ b).1 from ⟨ha'.le,hb'.le⟩)
  exact ⟨v,by linarith [hv.1],he⟩

/-- Geometric trapping without a completeness assumption on the strip field.
A cutoff supplies a complete flow, and uniqueness prevents meeting or
crossing either of the periodic boundary components. -/
theorem trapped_solution_between_cycles {X : Field} {U K C D : Set Plane}
    (ho : IsOpen U) (hX : ContDiffOn ℝ 1 X U) (hK : IsCompact K)
    (hKU : K ⊆ U) (hc : IsPeriodicOrbit X C) (hd : IsPeriodicOrbit X D)
    (hcK : C ⊆ K) (hdK : D ⊆ K) (hfr : frontier K ⊆ C ∪ D)
    {x : Plane} (hx : x ∈ K) (hxd : x ∉ C ∪ D) :
    ∃ γ : ℝ → Plane, γ 0 = x ∧ Solves X γ ∧ ∀ t, γ t ∈ K := by
  obtain ⟨W,k,l,hk,hl,he⟩ := OAI.QuinticLienard.GlobalODE.exists_bounded_lipschitz_cutoff_on X hK ho hKU hX
  let γ := OAI.QuinticLienard.GlobalODE.flow W hk hl x
  have hzero : γ 0 = x := OAI.QuinticLienard.GlobalODE.flow_zero W hk hl x
  have hγ (t) : HasDerivAt γ (W (γ t)) t := OAI.QuinticLienard.GlobalODE.flow_deriv W hk hl x t
  have hv : Continuous γ := continuous_iff_continuousAt.mpr fun t => (hγ t).continuousAt
  have avoid {P : Set Plane} (hp : IsPeriodicOrbit X P) (hpk : P ⊆ K) (hxP : x ∉ P) (t : ℝ) : γ t ∉ P := by
    obtain ⟨δ,T,hT,hδ,sol,hn,rfl⟩ := hp
    rintro ⟨s,hs⟩
    have δd (u : ℝ) : HasDerivAt δ (W (δ u)) u := by
      rw [(he _ (hpk (mem_range_self u))).self_of_nhds]
      exact sol u
    have claim : (fun v => γ (v+t)) = (fun v => δ (v+s)) := by
      apply ODE_solution_unique_univ (v:=fun _ : ℝ => W) (s:=fun _ => univ) (t₀:=0)
      · exact fun _ => hk.lipschitzOnWith
      · exact fun u => ⟨(hγ (u+t)).comp_add_const u t,trivial⟩
      · exact fun u => ⟨(δd (u+s)).comp_add_const u s,trivial⟩
      · simpa using hs.symm
    have hit := congrFun claim (-t)
    exact hxP ⟨-t+s,by simpa [hzero] using hit.symm⟩
  have hnever (t : ℝ) : γ t ∉ frontier K := fun ht => (hfr ht).elim
    (avoid hc hcK (fun hp => hxd (Or.inl hp)) t)
    (avoid hd hdK (fun hp => hxd (Or.inr hp)) t)
  have hno : frontier (γ ⁻¹' K) = ∅ := Set.eq_empty_iff_forall_notMem.mpr
    fun t ht => hnever t ((hv.frontier_preimage_subset K) ht)
  have allK : γ ⁻¹' K = univ := (frontier_eq_empty_iff.mp hno).resolve_left
    (fun hempty => by
      have H : (0:ℝ) ∈ γ ⁻¹' K := (show γ 0 ∈ K from hzero ▸ hx)
      rw [hempty] at H; exact H)
  have ht (t : ℝ) : γ t ∈ K := (Set.eq_univ_iff_forall.mp allK) t
  refine ⟨γ,hzero,?_,ht⟩
  intro u; rw [← (he _ (ht u)).self_of_nhds]; exact hγ u

end
end Perko.Standard
