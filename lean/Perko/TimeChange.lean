import Perko.Dynamics

namespace Perko.TimeChange

open Set Function

theorem clock_exists {a : ℝ → ℝ} {T : ℝ} (ha : Continuous a)
    (hap : ∀ t, 0 < a t) (haper : Periodic a T) (hT : 0 < T) :
    ∃ (τ : ℝ ≃o ℝ) (P : ℝ), 0 < P ∧ τ 0 = 0 ∧
      (∀ t : ℝ, HasDerivAt τ (a t) t) ∧ (∀ t : ℝ, τ (t+T) = τ t+P) := by
  let A : ℝ → ℝ := fun t => ∫ u in 0..t, a u
  have hAd (t : ℝ) : HasDerivAt A (a t) t :=
    intervalIntegral.integral_hasDerivAt_right (ha.intervalIntegrable _ _)
      ha.aestronglyMeasurable.stronglyMeasurableAtFilter ha.continuousAt
  have hA : StrictMono A := strictMono_of_deriv_pos fun t => by
    rw [(hAd t).deriv]
    exact hap t
  have hA0 : A 0 = 0 := by simp [A]
  let P := A T
  have hP : 0 < P := hA0 ▸ hA hT
  have hstep (t : ℝ) : A (t+T) = A t+P := by
    simpa [A,P] using haper.intervalIntegral_add_eq_add 0 t ha.intervalIntegrable
  have hm (n : ℤ) : A (n • T) = n • P := by
    simpa [A,P] using haper.intervalIntegral_add_zsmul_eq n 0 ha.intervalIntegrable
  have hsurj : Surjective A := by
    intro y
    obtain ⟨n, hn⟩ := exists_nat_gt (|y|/P)
    have hnp : |y| < n*P := (div_lt_iff₀ hP).1 hn
    have hL : A ((-(n : ℤ)) • T) ≤ y := by
      rw [hm]
      simp only [neg_zsmul, natCast_zsmul, nsmul_eq_mul]
      linarith [neg_abs_le y]
    have hR : y ≤ A ((n : ℤ) • T) := by
      rw [hm]
      simp only [natCast_zsmul, nsmul_eq_mul]
      linarith [le_abs_self y]
    have hord : (-(n : ℤ)) • T ≤ (n : ℤ) • T := by
      apply hA.le_iff_le.1
      exact hL.trans hR
    exact (intermediate_value_Icc hord (fun t _ => (hAd t).continuousAt.continuousWithinAt)
      ⟨hL, hR⟩ : y ∈ A '' Icc _ _).elim (fun t ht => ⟨t, ht.2⟩)
  let τ := OrderIso.ofSurjective (OrderEmbedding.ofStrictMono A hA) hsurj
  exact ⟨τ,P,hP,hA0,hAd,hstep⟩

theorem positive_periodic_image {X Y : Field} {C : Set Plane} {ρ : Plane → ℝ}
    (hρ : ContinuousOn ρ C) (hpp : ∀ z ∈ C, 0 < ρ z)
    (hXY : ∀ z ∈ C, Y z = ρ z • X z) (hC : IsPeriodicOrbit X C) :
    IsPeriodicOrbit Y C := by
  obtain ⟨γ,T,hT,hper,hγ,⟨s,hs⟩,rfl⟩ := hC
  have hγcont : Continuous γ := continuous_iff_continuousAt.2 fun t => (hγ t).continuousAt
  let a : ℝ → ℝ := fun t => (ρ (γ t))⁻¹
  have hap (t : ℝ) : 0 < a t := inv_pos.2 (hpp _ ⟨t,rfl⟩)
  have ha : Continuous a := (hρ.comp_continuous hγcont (fun t => ⟨t,rfl⟩)).inv₀ (fun t => (hpp _ ⟨t,rfl⟩).ne')
  have haper : Periodic a T := fun t => congrArg (fun z => (ρ z)⁻¹) (hper t)
  obtain ⟨τ,P,hP,hτ0,hτd,hτper⟩ := clock_exists ha hap haper hT
  have hσper (t : ℝ) : τ.symm (t+P) = τ.symm t+T := by
    apply τ.injective
    rw [OrderIso.apply_symm_apply, hτper, OrderIso.apply_symm_apply]
  have hσ0 : τ.symm 0 = 0 := τ.symm_apply_eq.2 hτ0.symm
  have hσd (t : ℝ) : HasDerivAt τ.symm (ρ (γ (τ.symm t))) t := by
    have h := (hτd (τ.symm t)).of_local_left_inverse τ.symm.continuous.continuousAt
      (hap (τ.symm t)).ne' (Filter.Eventually.of_forall τ.apply_symm_apply)
    simpa [a] using h
  refine ⟨γ ∘ τ.symm, P, hP, ?_, ?_, ?_, ?_⟩
  · intro t
    dsimp [Function.comp_def]
    rw [hσper,hper]
  · intro t
    have h := (hγ (τ.symm t)).scomp t (hσd t)
    simpa only [Function.comp_def, hXY _ ⟨τ.symm t,rfl⟩] using h
  · refine ⟨τ s, ?_⟩
    simpa [Function.comp_def, hσ0] using hs
  · rw [Set.range_comp, τ.symm.surjective.range_eq, Set.image_univ]

theorem reverse_periodic {X : Field} {C : Set Plane} (hC : IsPeriodicOrbit X C) :
    IsPeriodicOrbit (fun z => -X z) C := by
  obtain ⟨γ,T,hT,hper,hγ,⟨s,hs⟩,rfl⟩ := hC
  refine ⟨fun t => γ (-t), T, hT, ?_, ?_, ⟨-s,by simpa using hs⟩, ?_⟩
  · intro t
    dsimp only
    rw [neg_add_rev, add_comm, hper.neg]
  · intro t
    have h := (hγ (-t)).scomp t ((hasDerivAt_id t).neg)
    simpa [Function.comp_def] using h
  · ext z
    constructor
    · intro ⟨t,ht⟩
      exact ⟨-t,ht⟩
    · intro ⟨t,ht⟩
      exact ⟨-t, by simpa using ht⟩

theorem periodic_image {X Y : Field} {C : Set Plane} {ρ : Plane → ℝ}
    (hρ : ContinuousOn ρ C) (hne : ∀ z ∈ C, ρ z ≠ 0)
    (hXY : ∀ z ∈ C, Y z = ρ z • X z) (hC : IsPeriodicOrbit X C) :
    IsPeriodicOrbit Y C := by
  obtain ⟨γ,T,hT,hper,hγ,⟨s,hs⟩,rfl⟩ := hC
  have hC : IsPeriodicOrbit X (range γ) := ⟨γ,T,hT,hper,hγ,⟨s,hs⟩,rfl⟩
  have hγcont : Continuous γ := continuous_iff_continuousAt.2 fun t => (hγ t).continuousAt
  have hposneg : ∀ t, (0 < ρ (γ t)) = (0 < ρ (γ 0)) := by
    intro t
    apply propext
    constructor
    · intro hp
      by_contra! hn
      obtain ⟨u, hu⟩ := intermediate_value_univ₂ (hρ.comp_continuous hγcont (fun t => ⟨t,rfl⟩)) continuous_const
        (a := 0) (b := t) hn hp.le
      exact hne _ ⟨u,rfl⟩ hu
    · intro hp
      by_contra! hn
      obtain ⟨u, hu⟩ := intermediate_value_univ₂ (hρ.comp_continuous hγcont (fun t => ⟨t,rfl⟩)) continuous_const
        (a := t) (b := 0) hn hp.le
      exact hne _ ⟨u,rfl⟩ hu
  rcases lt_or_gt_of_ne (hne _ ⟨0,rfl⟩) with hn | hp
  · apply positive_periodic_image hρ.neg (X := fun z => -X z) _ _ (reverse_periodic hC)
    · rintro _ ⟨t,rfl⟩
      have h₀ : ¬ 0 < ρ (γ t) := by rw [hposneg]; exact not_lt_of_gt hn
      exact neg_pos.2 (lt_of_le_of_ne (le_of_not_gt h₀) (hne _ ⟨t,rfl⟩))
    · intro z hz
      change Y z = (-ρ z) • (-X z)
      simpa only [neg_smul, smul_neg, neg_neg] using hXY z hz
  · exact positive_periodic_image hρ (by rintro _ ⟨t,rfl⟩; rw [hposneg]; exact hp) hXY hC

theorem periodic_compact {X : Field} {C : Set Plane} (hc : IsPeriodicOrbit X C) :
    IsCompact C ∧ C.Nonempty ∧ ∃ x y, x ∈ C ∧ y ∈ C ∧ x ≠ y := by
  obtain ⟨γ,T,hT,hper,hγ,⟨s,hs⟩,rfl⟩ := hc
  have hcon : Continuous γ := continuous_iff_continuousAt.2 fun t => (hγ t).continuousAt
  exact ⟨hper.compact_of_continuous hT.ne' hcon, ⟨γ 0,0,rfl⟩,
    γ s,γ 0,⟨s,rfl⟩,⟨0,rfl⟩,hs⟩

theorem periodic_avoids_zero {X : Field} {C : Set Plane}
    (hX : ContDiff ℝ 1 X) (hc : IsPeriodicOrbit X C) :
    ∀ z ∈ C, X z ≠ 0 := by
  obtain ⟨hcomp, _, _⟩ := periodic_compact hc
  obtain ⟨γ,T,hT,hper,hγ,⟨s,hs⟩,rfl⟩ := hc
  rintro _ ⟨t,rfl⟩ hzero
  have hlip : ∃ K, LipschitzOnWith K X (range γ) := by
    apply LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hcomp
    intro x hx
    obtain ⟨K, S, hS, hK⟩ := (hX.contDiffAt (x := x)).exists_lipschitzOnWith
    exact ⟨K, range γ ∩ S, Filter.inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds hS), hK.mono inter_subset_right⟩
  obtain ⟨K,hK⟩ := hlip
  have hconst : γ = fun _ => γ t := by
    apply ODE_solution_unique_univ (v := fun _ => X) (s := fun _ => range γ) (K := K)
      (fun _ => hK) (fun u => ⟨hγ u, ⟨u,rfl⟩⟩)
      (fun u => ⟨by simpa only [hzero] using hasDerivAt_const u (γ t), ⟨t,rfl⟩⟩)
      (t₀ := t) rfl
  exact hs ((congrFun hconst s).trans (congrFun hconst 0).symm)

theorem periodic_homothety {X : Field} {C : Set Plane} {center : Plane} {a : ℝ}
    (ha : a ≠ 0)
    (hX : ∀ z, X (a • (z-center)+center) = a • X z)
    (hc : IsPeriodicOrbit X C) :
    IsPeriodicOrbit X ((fun z => a • (z-center)+center) '' C) := by
  obtain ⟨γ,T,hT,hper,hγ,⟨s,hs⟩,rfl⟩ := hc
  let f : Plane → Plane := fun z => a • (z-center)+center
  refine ⟨f ∘ γ,T,hT,fun t => congrArg f (hper t),?_,⟨s,?_⟩,Set.range_comp f γ⟩
  · intro t
    convert (((hγ t).sub_const center).const_smul a).add_const center using 1
    · rfl
    · exact hX _
  · change f (γ s) ≠ f (γ 0)
    intro h
    have h' : a • (γ s-center) = a • (γ 0-center) := add_right_cancel h
    have hz : γ s-center = γ 0-center := smul_right_injective _ ha h'
    exact hs (by simpa only [sub_add_cancel] using congrArg (fun z => z+center) hz)

/-- Multiplying an affine field by a scalar factor cannot isolate an orbit.
The affine center only enters through its homothety identities; no
assumptions are required concerning its eigenvalues. -/
theorem affine_factor_no_cycle {F X : Field} {ρ : Plane → ℝ} (center : Plane)
    (hρ : Continuous ρ) (hX : ContDiff ℝ 1 X)
    (hEq : ∀ z, X z = ρ z • F z)
    (hF : ∀ a : ℝ, ∀ z, F (a • (z-center)+center) = a • F z)
    (C : Set Plane) : ¬ IsLimitCycle X C := by
  rintro ⟨hC,U,hU,hCU,hIso⟩
  have hn : ∀ z ∈ C, ρ z ≠ 0 := by
    intro z hz he
    exact periodic_avoids_zero hX hC z hz (by rw [hEq,he,zero_smul])
  have hfC : IsPeriodicOrbit F C := by
    apply periodic_image (ρ := fun z => (ρ z)⁻¹)
      (hρ.continuousOn.inv₀ hn) (fun z hz => inv_ne_zero (hn z hz)) _ hC
    intro z hz
    rw [hEq, smul_smul, inv_mul_cancel₀ (hn z hz), one_smul]
  let V := U ∩ {z : Plane | ρ z ≠ 0}
  have hV : IsOpen V := hU.inter (isOpen_ne_fun hρ continuous_const)
  have hCV : C ⊆ V := fun z hz => ⟨hCU hz,hn z hz⟩
  obtain ⟨hcomp,hne,x,y,hx,hy,hxy⟩ := periodic_compact hC
  obtain ⟨ε,hε,hVε⟩ := hcomp.exists_thickening_subset_open hV hCV
  obtain ⟨zₘ,hzₘ,hmax⟩ := hcomp.exists_isMaxOn hne
    (continuous_norm.comp (continuous_id.sub continuous_const) |>.continuousOn)
  let R := ‖zₘ-center‖
  have hbound (z : Plane) (hz : z ∈ C) : ‖z-center‖ ≤ R := hmax hz
  have hR : 0 < R := by
    by_contra! hR'
    apply hxy
    have hx' : x-center = 0 := norm_eq_zero.1 (le_antisymm ((hbound x hx).trans hR') (norm_nonneg _))
    have hy' : y-center = 0 := norm_eq_zero.1 (le_antisymm ((hbound y hy).trans hR') (norm_nonneg _))
    exact (sub_eq_zero.1 hx').trans (sub_eq_zero.1 hy').symm
  let a := 1+ε/(2*(R+1))
  have ha : 1 < a := by dsimp [a]; linarith [div_pos hε (show 0 < 2*(R+1) by positivity)]
  have ha0 : 0 < a := zero_lt_one.trans ha
  have hscale (z : Plane) : ‖(a • (z-center)+center)-center‖ = a*‖z-center‖ := by
    rw [add_sub_cancel_right, norm_smul, Real.norm_eq_abs, abs_of_pos ha0]
  let f : Plane → Plane := fun z => a • (z-center)+center
  have hD : f '' C ⊆ V := by
    rintro _ ⟨z,hz,rfl⟩
    apply hVε
    apply Metric.mem_thickening_iff.2
    refine ⟨z,hz,?_⟩
    have hid : f z - z = (a-1) • (z-center) := by
      simp only [f, sub_smul, one_smul]
      abel
    rw [dist_eq_norm, hid, norm_smul, Real.norm_eq_abs, abs_of_pos (sub_pos.2 ha)]
    have hle := mul_le_mul_of_nonneg_left (hbound z hz) (sub_nonneg.2 ha.le)
    apply lt_of_le_of_lt hle
    dsimp [a]
    have hp : 0 < 2*(R+1) := by positivity
    have hp' : ε/(2*(R+1))*R < ε := by
      rw [div_mul_eq_mul_div]
      apply (div_lt_iff₀ hp).2
      nlinarith [mul_pos hε hR]
    linarith
  have hfD : IsPeriodicOrbit F (f '' C) :=
    periodic_homothety ha0.ne' (hF a) hfC
  have hxD : IsPeriodicOrbit X (f '' C) :=
    periodic_image hρ.continuousOn (fun z hz => (hD hz).2) (fun z _ => hEq z) hfD
  have he := hIso (f '' C) hxD (fun z hz => (hD hz).1)
  have hzD : f zₘ ∈ f '' C := ⟨zₘ,hzₘ,rfl⟩
  rw [he] at hzD
  have hh := hbound (f zₘ) hzD
  change ‖(a • (zₘ-center)+center)-center‖ ≤ R at hh
  rw [hscale] at hh
  exact (not_lt_of_ge hh) (show R < a*R by nlinarith [mul_pos (sub_pos.2 ha) hR])

end Perko.TimeChange
