import Perko.CoppelREAnnulus
import Perko.Annulus
import Perko.HalfOrbits
namespace Perko.Standard
open Set Filter OAI.QuinticLienard.GlobalODE
open scoped Topology NNReal
noncomputable section

/-- First return to the *positive* half of the vertical section,
excluding earlier hits of that half (not earlier hits of the entire line). -/
def FirstPositiveHit (γ : ℝ → Plane) (T : ℝ) : Prop :=
  0<T ∧ (γ T).1=1 ∧ 0<(γ T).2 ∧ ∀ t ∈ Ioo 0 T, (γ t).1=1 → (γ t).2<0

theorem Setup.exists_first_positive_hit {F g V : ℝ → ℝ} {I : Set ℝ} (S : Setup F g V I)
    {K : Set Plane} (hK : IsCompact K) (hKI : K⊆InStrip I)
    (hfree : ∀ z∈K, field F g z ≠ 0) {γ : ℝ → Plane} (H : Solves (field F g) γ)
    (htrap : ∀ t, γ t∈K) (hz : (γ 0).1=1) (hv : 0<(γ 0).2) :
    ∃ T, FirstPositiveHit γ T := by
  let f (t : ℝ) := (γ t).1-1
  have df (t) : HasDerivAt f ((γ t).2-F (γ t).1) t := by
    have hh : HasDerivAt (fun t => (γ t).1) ((γ t).2-F (γ t).1) t := (H t).fst
    exact hh.sub_const 1
  have haxis {t : ℝ} (ht : (γ t).1=1) : (γ t).2 ≠ 0 := by
    intro hy; apply hfree _ (htrap t); simp [field,ht,hy,S.f1,S.g1]
  have hdf : Differentiable ℝ f := fun t => (df t).differentiableAt
  obtain ⟨u,hu,hue⟩ := S.cross_section_later hK hKI htrap H hfree 0
  obtain ⟨a,ha,ha₀,hright,hdown⟩ := Geometry.followingRoot hdf hu (sub_eq_zero.mpr hz)
    (sub_eq_zero.mpr hue) (by rw [(df 0).deriv,hz,S.f1,sub_zero]; exact hv)
  have hxa : (γ a).1=1 := sub_eq_zero.mp ha₀
  rw [(df a).deriv,hxa,S.f1,sub_zero] at hdown
  have hya : (γ a).2<0 := lt_of_le_of_ne hdown (haxis hxa)
  obtain ⟨b,hab,hbe⟩ := S.cross_section_later hK hKI htrap H hfree a
  obtain ⟨T,haT,hT0,hleft,hup⟩ := Geometry.followingRoot hdf.neg hab
    (by simpa using ha₀) (by simpa using (sub_eq_zero.mpr hbe : f b=0))
    (by rw [deriv.neg,(df a).deriv,hxa,S.f1,sub_zero]; exact neg_pos.mpr hya)
  have hxt : (γ T).1=1 := sub_eq_zero.mp (neg_eq_zero.mp hT0)
  rw [deriv.neg,(df T).deriv,hxt,S.f1,sub_zero] at hup
  refine ⟨T,ha.trans haT,hxt,lt_of_le_of_ne (neg_nonpos.mp hup) (haxis hxt).symm,?_⟩
  intro t ht hx
  rcases lt_trichotomy t a with h|rfl|h
  · exact False.elim ((hright t ⟨ht.1,h⟩).ne' (sub_eq_zero.mpr hx))
  · exact hya
  · exact False.elim ((hleft t ⟨h,ht.2⟩).ne' (show (-f) t=0 by simp [f,hx]))

/-- One and the same globally Lipschitz extension supplies every orbit of
the annulus, including its boundary curves. A different flow cannot be
chosen at different section ordinates. -/
theorem trapped_cutoff_family {X : Field} {U K C D : Set Plane}
    (ho : IsOpen U) (hX : ContDiffOn ℝ 1 X U) (hK : IsCompact K) (hKU : K ⊆ U)
    (hc : IsPeriodicOrbit X C) (hd : IsPeriodicOrbit X D)
    (hcK : C⊆K) (hdK : D⊆K) (hfr : frontier K⊆C∪D) :
    ∃ (W : Field) (k b : ℝ≥0) (hk : LipschitzWith k W) (hb : ∀ x, ‖W x‖ ≤ b),
      (∀ x∈K, W =ᶠ[𝓝 x] X) ∧ ∀ x∈K, ∀ t, flow W hk hb x t ∈ K := by
  obtain ⟨W,k,b,hk,hb,H⟩ := exists_bounded_lipschitz_cutoff_on X hK ho hKU hX
  refine ⟨W,k,b,hk,hb,H,?_⟩
  have stay {P : Set Plane} (hP : IsPeriodicOrbit X P) (hpk : P⊆K) {x} (hx : x∈P) (t) :
      flow W hk hb x t ∈ P := by
    obtain ⟨γ,T,hT,hper,hγ,hne,rfl⟩ := hP
    obtain ⟨s,rfl⟩ := hx
    have key : (fun t => γ (t+s)) = flow W hk hb (γ s) := by
      apply flow_unique
      · intro u; rw [(H _ (hpk (mem_range_self (u+s)))).self_of_nhds]
        exact (hγ (u+s)).comp_add_const u s
      · simp
    exact ⟨_,congrFun key t⟩
  intro x hx
  by_cases hC : x ∈ C
  · exact fun t => hcK (stay hc hcK hC t)
  by_cases hD : x ∈ D
  · exact fun t => hdK (stay hd hdK hD t)
  let γ := flow W hk hb x
  have noHit (t : ℝ) : γ t ∉ frontier K := by
    intro h
    have mem := hfr h
    have back : flow W hk hb (γ t) (-t)=x := by
      change flow W hk hb (flow W hk hb x t) (-t)=_
      rw [←flow_add,add_neg_cancel,flow_zero]
    rcases mem with h|h
    · exact hC (back ▸ stay hc hcK h (-t))
    · exact hD (back ▸ stay hd hdK h (-t))
  have cγ : Continuous γ := continuous_iff_continuousAt.mpr fun t => (flow_deriv W hk hb x t).continuousAt
  have hf : frontier (γ ⁻¹' K) = ∅ := eq_empty_iff_forall_notMem.mpr (fun t ht => noHit t (cγ.frontier_preimage_subset K ht))
  have hmem : 0 ∈ γ ⁻¹' K := by change flow W hk hb x 0 ∈ K; simpa using hx
  have univ := (frontier_eq_empty_iff.mp hf).resolve_left (fun he => (show (0:ℝ)∉(∅:Set ℝ) from id) (he ▸ hmem))
  exact fun t => eq_univ_iff_forall.mp univ t

end
end Perko.Standard
