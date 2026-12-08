import Perko.ReparametrizeAxisArc
import Perko.SectionMap
/-! Glue two actual finite-time half-arcs of the same autonomous field to obtain a
complete periodic solution. Only the endpoint equalities are used for closure. -/
namespace Perko.StandardAnalyticFlow
open Set Filter OAI.QuinticLienard.GlobalODE Perko.Standard
noncomputable section

theorem glue_timed_arms {s j k η ξ a b pR pL : ℝ} {zR zL : ℝ → ℝ}
    (R : TimedAxisArc s j k η ξ a b pR zR) (L : TimedAxisArc s j k η ξ a b pL zL)
    (hs : 0 < s) (join : R.γ R.hi = L.γ L.lo) (close : L.γ L.hi = R.γ R.lo) :
    let d := R.hi-R.lo
    let T := d+(L.hi-L.lo)
    ∃ γ : ℝ → Plane, Solves (standardField s j k η ξ) γ ∧ Function.Periodic γ T ∧ 0 < T ∧
      (∀ t ∈ Icc 0 d, γ t = R.γ (R.lo+t)) ∧
      (∀ t ∈ Icc d T, γ t = L.γ (L.lo+(t-d))) ∧
      ∀ t, s < (γ t).1 := by
  intro d T
  let X := standardField s j k η ξ
  let K := (R.γ '' Icc R.lo R.hi) ∪ (L.γ '' Icc L.lo L.hi)
  have hK : IsCompact K := (isCompact_Icc.image R.continuous).union (isCompact_Icc.image L.continuous)
  have inside : ∀ z ∈ K, s < z.1 := by
    rintro _ (⟨t,ht,rfl⟩ | ⟨t,ht,rfl⟩)
    · exact R.positions t ht
    · exact L.positions t ht
  obtain ⟨W,k₀,l,hk,hl,he⟩ := exists_bounded_lipschitz_cutoff_on X hK
    (U:={z : Plane | 0 < z.1}) (isOpen_lt continuous_const continuous_fst)
    (fun z hz => hs.trans (inside z hz)) (Perko.SectionMap.physical_smooth _ _ _ _ _)
  let γ := flow W hk hl (R.γ R.lo)
  have hd : 0 < d := sub_pos.mpr (R.lo_neg.trans R.hi_pos)
  have hdT : d < T := lt_add_of_pos_right _ (sub_pos.mpr (L.lo_neg.trans L.hi_pos))
  have dγ (t) : HasDerivAt γ (W (γ t)) t := flow_deriv W hk hl _ _
  have cγ := (show Differentiable ℝ γ from fun t => (dγ t).differentiableAt).continuous
  have γ0 : γ 0=R.γ R.lo := flow_zero W hk hl _
  have rmem (t : ℝ) (ht : t ∈ Icc 0 d) : R.lo+t ∈ Icc R.lo R.hi := by
    dsimp [d] at ht; constructor <;> linarith [ht.1, ht.2]
  have lmem (t : ℝ) (ht : t ∈ Icc d T) : L.lo+(t-d) ∈ Icc L.lo L.hi := by
    dsimp [T] at ht; constructor <;> linarith [ht.1,ht.2]
  have dR : EqOn γ (fun t => R.γ (R.lo+t)) (Icc 0 d) := by
    apply ODE_solution_unique (v:=fun _ => W) (fun _ => hk) cγ.continuousOn
      (fun t _ => (dγ t).hasDerivWithinAt) (R.continuous.comp (continuous_const.add continuous_id)).continuousOn
    · intro t ht
      have h := rmem t ⟨ht.1,ht.2.le⟩
      have hm : R.γ (R.lo+t) ∈ K := Or.inl ⟨_,h,rfl⟩
      change HasDerivWithinAt (fun x => R.γ (R.lo+x)) (W (R.γ (R.lo+t))) (Ici t) t
      rw [(he _ hm).self_of_nhds]
      have hv : HasDerivAt (fun v : ℝ => R.lo+v) 1 t := (hasDerivAt_id t).const_add R.lo
      have H := (R.trueODE _ h).scomp (h := fun v : ℝ => R.lo+v) t hv
      exact (by simpa only [one_smul,Function.comp_def] using H : HasDerivAt (fun x => R.γ (R.lo+x)) _ t).hasDerivWithinAt
    · simpa using γ0
  have γd : γ d = L.γ L.lo := by
    calc
      γ d = R.γ (R.lo+d) := dR ⟨hd.le,le_rfl⟩
      _ = L.γ L.lo := by rw [show R.lo+d=R.hi by dsimp [d]; ring]; exact join
  have dL : EqOn γ (fun t => L.γ (L.lo+(t-d))) (Icc d T) := by
    apply ODE_solution_unique (v:=fun _ => W) (fun _ => hk) cγ.continuousOn
      (fun t _ => (dγ t).hasDerivWithinAt)
      (L.continuous.comp (continuous_const.add (continuous_id.sub continuous_const))).continuousOn
    · intro t ht
      have h := lmem t ⟨ht.1,ht.2.le⟩
      have hm : L.γ (L.lo+(t-d)) ∈ K := Or.inr ⟨_,h,rfl⟩
      change HasDerivWithinAt (fun x => L.γ (L.lo+(x-d))) (W (L.γ (L.lo+(t-d)))) (Ici t) t
      rw [(he _ hm).self_of_nhds]
      have hv : HasDerivAt (fun v : ℝ => L.lo+(v-d)) 1 t := ((hasDerivAt_id t).sub_const d).const_add L.lo
      have H := (L.trueODE _ h).scomp (h := fun v : ℝ => L.lo+(v-d)) t hv
      exact (by simpa only [one_smul,Function.comp_def] using H : HasDerivAt (fun x => L.γ (L.lo+(x-d))) _ t).hasDerivWithinAt
    · change γ d = L.γ (L.lo+(d-d)); simpa using γd
  have hγT : γ T=R.γ R.lo := by
    calc
      γ T = L.γ (L.lo+(T-d)) := dL ⟨hdT.le,le_rfl⟩
      _ = R.γ R.lo := by rw [show L.lo+(T-d)=L.hi by dsimp [T]; ring]; exact close
  have hper : Function.Periodic γ T := by
    intro x
    change flow W hk hl (R.γ R.lo) (x+T) = _
    rw [add_comm x T,flow_add,show flow W hk hl (R.γ R.lo) T=R.γ R.lo from hγT]
  have hT := hd.trans hdT
  have mem (t : ℝ) : γ t ∈ K := by
    obtain ⟨n,hn,_⟩ := existsUnique_sub_zsmul_mem_Ico hT t 0
    simp only [zero_add] at hn
    let u := t-n • T
    have hu : u ∈ Icc 0 T := Ico_subset_Icc_self hn
    have heq : γ t=γ u := by
      have hh := hper.zsmul n u
      simpa [u] using hh
    rw [heq]
    rcases le_total u d with H|H
    · have hh := rmem _ ⟨hu.1,H⟩
      exact Or.inl ⟨_,hh,(dR ⟨hu.1,H⟩).symm⟩
    · have hh := lmem _ ⟨H,hu.2⟩
      exact Or.inr ⟨_,hh,(dL ⟨H,hu.2⟩).symm⟩
  refine ⟨γ,?_,hper,hT,fun t ht => dR ht,
    fun t ht => dL ht,fun t => inside _ (mem t)⟩
  intro t; change HasDerivAt γ (X (γ t)) t; rw [← (he _ (mem t)).self_of_nhds]; exact dγ t

end
end Perko.StandardAnalyticFlow
