import Perko.AnalyticEndpoints

namespace Perko.Standard
open Set Filter
open scoped Topology ContDiff NNReal
open OAI.QuinticLienard.ScalarArcs

/-- Only a compact subinterval of the positive profile branch needs to be
smooth. The cutoff changes the equation outside a neighborhood of [h,t]. -/
theorem profile_extension_on_compact {φ : ℝ → ℝ} {low h t cap : ℝ}
    (hl : low < h) (hht : h < t) (hcap : t < cap)
    (hφ : ContDiffOn ℝ 1 φ (Ioo low cap)) :
    ∃ (ψ : ℝ → ℝ) (K B : ℝ≥0), ContDiff ℝ 1 ψ ∧ LipschitzWith K ψ ∧
      (∀ x, |ψ x| ≤ B) ∧ EqOn ψ φ (Icc h t) := by
  let c := (h+t)/2
  let d := (t-h)/2
  have hd : 0 < d := by dsimp [d]; linarith
  have hl' : d < c-low := by dsimp [d,c]; linarith
  have hr' : d < cap-c := by dsimp [d,c]; linarith
  obtain ⟨R,hR,hR'⟩ := exists_between (lt_min hl' hr')
  let b : ContDiffBump c := ⟨d,R,hd,hR⟩
  let ψ (x : ℝ) := b x*φ x
  have hcd : ContDiff ℝ 1 ψ := by
    apply contDiff_iff_contDiffAt.mpr
    intro x
    by_cases hx : x ∈ Ioo low cap
    · exact b.contDiff.contDiffAt.mul (hφ.contDiffAt (Ioo_mem_nhds hx.1 hx.2))
    · have hx' : |x-c| > R := by
        by_contra! hh
        have h := abs_le.mp hh
        have h₁ := hR'.trans_le (min_le_left _ _)
        have h₂ := hR'.trans_le (min_le_right _ _)
        exact hx ⟨by linarith [h.1],by linarith [h.2]⟩
      apply (contDiffAt_const (c:=(0:ℝ))).congr_of_eventuallyEq
      have hN : ∀ᶠ y in 𝓝 x, R < |y-c| :=
        (continuousAt_const (y:=R)).eventually_lt
          ((continuous_id.sub continuous_const).abs.continuousAt) hx'
      filter_upwards [hN] with y hy
      have hB : b y=0 := b.zero_of_le_dist (by simpa [Real.dist_eq] using hy.le)
      simp [ψ,hB]
  have hs : HasCompactSupport ψ := b.hasCompactSupport.mul_right
  obtain ⟨K,hK⟩ := hcd.lipschitzWith_of_hasCompactSupport hs (by norm_num)
  obtain ⟨B,hB⟩ := hs.exists_bound_of_continuous hcd.continuous
  refine ⟨ψ,K,⟨max B 0,le_max_right _ _⟩,hcd,hK,fun x => ?_,?_⟩
  · exact (show |ψ x| ≤ B by simpa [Real.norm_eq_abs] using hB x).trans (le_max_left _ _)
  · intro x hx
    have hb : b x=1 := b.one_of_mem_closedBall (by
      change dist x c ≤ d
      rw [Real.dist_eq,abs_le]
      constructor <;> dsimp [c,d] <;> linarith [hx.1,hx.2])
    simp [ψ,hb]

theorem positive_arch_exists_finite {φ : ℝ → ℝ} {h t cap : ℝ}
    (hφ : ContDiffOn ℝ 1 φ (Ioo 0 cap)) (hh : 0 < h) (hht : h < t) (ht : t < cap) :
    ∃ u a b, IsArch φ u h t a b := by
  obtain ⟨ψ,K,B,hs,hK,hB,he⟩ := profile_extension_on_compact hh hht ht hφ
  exact arch_of_extension hs hK hB he hht

theorem positive_arch_unique_finite {φ u v : ℝ → ℝ} {h t cap a b c d : ℝ}
    (hφ : ContDiffOn ℝ 1 φ (Ioo 0 cap)) (hh : 0 < h) (hht : h < t) (ht : t < cap)
    (hu : IsArch φ u h t a b) (hv : IsArch φ v h t c d) :
    a=c ∧ b=d ∧ EqOn u v (Icc a b) := by
  obtain ⟨ψ,K,_,_,hK,_,he⟩ := profile_extension_on_compact hh hht ht hφ
  exact hu.unique hv hK he


noncomputable def finiteArchChoices (φ : ℝ → ℝ) (h t : ℝ) : (ℝ → ℝ) × ℝ × ℝ := by
  classical
  exact if H : ∃ u a b, IsArch φ u h t a b then
      (Classical.choose H,Classical.choose (Classical.choose_spec H),
      Classical.choose (Classical.choose_spec (Classical.choose_spec H)))
    else (fun _ => 0,0,0)

noncomputable def finiteLower (φ : ℝ → ℝ) (h t : ℝ) : ℝ := (finiteArchChoices φ h t).2.1
noncomputable def finiteUpper (φ : ℝ → ℝ) (h t : ℝ) : ℝ := (finiteArchChoices φ h t).2.2

noncomputable def finiteRadius (φ : ℝ → ℝ) (h t : ℝ) : ℝ :=
  (finiteUpper φ h t-finiteLower φ h t)/2

theorem finiteArch_spec {φ : ℝ → ℝ} {h t : ℝ}
    (H : ∃ u a b, IsArch φ u h t a b) :
    IsArch φ (finiteArchChoices φ h t).1 h t (finiteLower φ h t) (finiteUpper φ h t) := by
  unfold finiteLower finiteUpper finiteArchChoices
  rw [dite_eq_left H]
  exact Classical.choose_spec (Classical.choose_spec (Classical.choose_spec H))

/-- A canonical positive arch truncated at a higher base remains canonical. -/
theorem subarch_finite {φ u : ℝ → ℝ} {h₀ h t cap a b : ℝ}
    (hφ : ContDiffOn ℝ 1 φ (Ioo 0 cap)) (hh₀ : 0 < h₀)
    (h₀h : h₀ < h) (hht : h < t) (ht : t < cap)
    (A : IsArch φ u h₀ t a b) :
    ∃ c d, a < c ∧ d < b ∧ IsArch φ u h t c d := by
  obtain ⟨ψ,_,_,hψ,_,_,he⟩ := profile_extension_on_compact hh₀ (h₀h.trans hht) ht hφ
  have U := A.congr_profile (h₀h.trans hht).le he
  obtain ⟨c,d,hc,hd,hA⟩ := U.subarch hψ h₀h hht
  exact ⟨c,d,hc,hd,hA.congr_profile hht.le (fun x hx => (he ⟨h₀h.le.trans hx.1,hx.2⟩).symm)⟩

theorem finite_endpoints_agree {φ W₀ : ℝ → ℝ} {W : ℝ × ℝ → ℝ}
    {h t cap a b A B : ℝ} (hφ : ContDiffOn ℝ 1 φ (Ioo 0 cap))
    (hh : 0 < h) (hht : h < t) (ht : t < cap)
    (U : IsArch φ W₀ h t a b)
    (hw : ∀ y ∈ Icc A B, ContDiffAt ℝ ω W (t,y))
    (he : ∀ y ∈ Icc A B, ∀ᶠ q in 𝓝 (t,y),
      HasDerivAt (fun s => W (q.1,s)) (φ (W q)-q.2) q.2)
    (_hslice : ∀ y ∈ Icc a b, W (t,y)=W₀ y)
    (hPeak : ∀ᶠ q in 𝓝 t, W (q,φ q)=q)
    (hla : A < a) (hub : b < B)
    (hφt : ContinuousAt φ t)
    (hRange : ∀ y ∈ Icc A B, W (t,y) ∈ Ioo 0 cap) :
    {L R : ℝ × ℝ → ℝ} →
    ContDiffAt ℝ ω L (t,h) → ContDiffAt ℝ ω R (t,h) → L (t,h)=a → R (t,h)=b →
    (∀ᶠ q in 𝓝 (t,h), W (q.1,L q) = q.2) →
    (∀ᶠ q in 𝓝 (t,h), W (q.1,R q) = q.2) →
    ∀ᶠ q in 𝓝 (t,h), L q=finiteLower φ q.2 q.1 ∧ R q=finiteUpper φ q.2 q.1 := by
  intro L R hL hR hL0 hR0 hLhit hRhit
  have hODE : ∀ᶠ x in 𝓝 t, ∀ y ∈ Icc A B,
      HasDerivAt (fun s => W (x,s)) (φ (W (x,y))-y) y :=
    isCompact_Icc.eventually_forall_of_forall_eventually he
  have hcRange : ∀ᶠ x in 𝓝 t, ∀ y ∈ Icc A B, W (x,y) ∈ Ioo 0 cap := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro y hy
    exact (hw y hy).continuousAt (Ioo_mem_nhds (hRange y hy).1 (hRange y hy).2)
  have hNear : ∀ᶠ q in 𝓝 (t,h), A < L q ∧ L q < φ q.1 ∧ φ q.1 < R q ∧ R q < B := by
    have hφC := hφt.comp (f:=(@Prod.fst ℝ ℝ)) (continuousAt_fst (p:=(t,h)))
    have h₁ : A < L (t,h) := hL0.symm ▸ hla
    have h₂ : L (t,h) < φ (t,h).1 := hL0.symm ▸ U.lower_lt_peak
    have h₃ : φ (t,h).1 < R (t,h) := hR0.symm ▸ U.peak_lt_upper
    have h₄ : R (t,h) < B := hR0.symm ▸ hub
    filter_upwards [continuousAt_const.eventually_lt hL.continuousAt h₁,
      hL.continuousAt.eventually_lt hφC h₂,hφC.eventually_lt hR.continuousAt h₃,
      hR.continuousAt.eventually_lt continuousAt_const h₄] with q h₁ h₂ h₃ h₄
    exact ⟨h₁,h₂,h₃,h₄⟩
  have hParam : ∀ᶠ q in 𝓝 (t,h), 0 < q.2 ∧ q.2 < q.1 ∧ q.1 < cap := by
    filter_upwards [continuousAt_const.eventually_lt (continuousAt_snd (p:=(t,h))) hh,
      (continuousAt_snd (p:=(t,h))).eventually_lt continuousAt_fst hht,
      (continuousAt_fst (p:=(t,h))).eventually_lt continuousAt_const ht] with q h1 h2 h3
    exact ⟨h1,h2,h3⟩
  have hEq : ∀ᶠ q in 𝓝 (t,h), L q = finiteLower φ q.2 q.1 ∧ R q = finiteUpper φ q.2 q.1 := by
    filter_upwards [hNear,hParam,hLhit,hRhit,continuousAt_fst.eventually hODE,
      continuousAt_fst.eventually hcRange,continuousAt_fst.eventually hPeak]
      with q hN hP hLt hRt hD hRange hp
    have hsub : Icc (L q) (R q) ⊆ Icc A B := Icc_subset_Icc hN.1.le hN.2.2.2.le
    let wc (y : ℝ) := W (q.1,max A (min B y))
    have hAB : A ≤ B := hN.1.le.trans (hN.2.1.le.trans (hN.2.2.1.le.trans hN.2.2.2.le))
    have hcd : ContinuousOn (fun y => W (q.1,y)) (Icc A B) := fun y hy =>
      (hD y hy).continuousAt.continuousWithinAt
    have hwc : Continuous wc := hcd.comp_continuous (by fun_prop)
      (fun y => ⟨le_max_left _ _,max_le hAB (min_le_left _ _)⟩)
    have heq₀ (y : ℝ) (hy : y ∈ Ioo A B) : wc =ᶠ[𝓝 y] (fun x => W (q.1,x)) := by
      filter_upwards [Icc_mem_nhds hy.1 hy.2] with x hx
      simp [wc,min_eq_right hx.2,max_eq_right hx.1]
    have hEQ (y : ℝ) (hy : y ∈ Ioo A B) : wc y = W (q.1,y) := (heq₀ y hy).self_of_nhds
    have hnon : (Icc A B).Nonempty := nonempty_Icc.mpr hAB
    obtain ⟨m,hm,hmin⟩ := isCompact_Icc.exists_isMinOn hnon hcd
    obtain ⟨M,hM,hmax⟩ := isCompact_Icc.exists_isMaxOn hnon hcd
    have hpIn : φ q.1 ∈ Icc A B := ⟨hN.1.le.trans hN.2.1.le,hN.2.2.1.le.trans hN.2.2.2.le⟩
    have hlower : W (q.1,m) ≤ q.2 := (hmin (hsub ⟨le_rfl,(hN.2.1.trans hN.2.2.1).le⟩)).trans_eq hLt
    have hUpper : q.1 ≤ W (q.1,M) := hp.symm.trans_le (hmax hpIn)
    have hlower0 := (hRange m hm).1
    have hUpperCap := (hRange M hM).2
    obtain ⟨ψ,_,_,hψ,_,_,heq⟩ := profile_extension_on_compact hlower0
      (hlower.trans_lt (hP.2.1.trans_le hUpper)) hUpperCap hφ
    have heVal (y : ℝ) (hy : y ∈ Icc A B) : ψ (W (q.1,y)) = φ (W (q.1,y)) :=
      heq ⟨hmin hy,hmax hy⟩
    have hψt : ψ q.1 = φ q.1 := heq ⟨hlower.trans hP.2.1.le,hUpper⟩
    have hψh : ψ q.2 = φ q.2 := heq ⟨hlower,hP.2.1.le.trans hUpper⟩
    have ha₀ : wc (L q)=q.2 := (hEQ _ ⟨hN.1,hN.2.1.trans (hN.2.2.1.trans hN.2.2.2)⟩).trans hLt
    have hb₀ : wc (R q)=q.2 := (hEQ _ ⟨hN.1.trans (hN.2.1.trans hN.2.2.1),hN.2.2.2⟩).trans hRt
    have hp₀ : wc (ψ q.1)=q.1 := by
      rw [hψt,hEQ _ ⟨hN.1.trans hN.2.1,hN.2.2.1.trans hN.2.2.2⟩]
      exact hp
    have arch : IsArch ψ wc q.2 q.1 (L q) (R q) := by
      apply IsArch.of_solution_and_hits hψ hwc _ _ _ hp₀ ha₀ hb₀
      · intro y hy
        have hy' : y ∈ Ioo A B := ⟨hN.1.trans_le hy.1,hy.2.trans_lt hN.2.2.2⟩
        rw [hEQ _ hy',heVal _ (hsub hy)]
        exact (hD _ (hsub hy)).congr_of_eventuallyEq (heq₀ _ hy')
      · simpa [hψt] using hN.2.1
      · simpa [hψt] using hN.2.2.1
    have arch' : IsArch φ wc q.2 q.1 (L q) (R q) :=
      arch.congr_profile hP.2.1.le (fun x hx => (heq ⟨hlower.trans hx.1,hx.2.trans hUpper⟩).symm)
    have hv := finiteArch_spec (positive_arch_exists_finite hφ hP.1 hP.2.1 hP.2.2)
    have H := positive_arch_unique_finite hφ hP.1 hP.2.1 hP.2.2 arch' hv
    exact ⟨H.1,H.2.1⟩
  exact hEq

/-- The analytic endpoints of a finite-profile positive arch are locally
canonical; uniqueness patches them to the chosen global endpoints. -/
theorem finite_endpoints_eq_germs {φ W₀ : ℝ → ℝ} {W : ℝ × ℝ → ℝ}
    {h t cap a b A B : ℝ} (hφ : ContDiffOn ℝ 1 φ (Ioo 0 cap))
    (hh : 0 < h) (hht : h < t) (ht : t < cap)
    (U : IsArch φ W₀ h t a b)
    (hw : ∀ y ∈ Icc A B, ContDiffAt ℝ ω W (t,y))
    (he : ∀ y ∈ Icc A B, ∀ᶠ q in 𝓝 (t,y),
      HasDerivAt (fun s => W (q.1,s)) (φ (W q)-q.2) q.2)
    (hslice : ∀ y ∈ Icc a b, W (t,y)=W₀ y)
    (hPeak : ∀ᶠ q in 𝓝 t, W (q,φ q)=q)
    (hla : A < a) (hub : b < B)
    (hφt : ContinuousAt φ t)
    (hRange : ∀ y ∈ Icc A B, W (t,y) ∈ Ioo 0 cap) :
    let L := (fun p : ℝ × ℝ => finiteLower φ p.2 p.1)
    let R := (fun p : ℝ × ℝ => finiteUpper φ p.2 p.1)
    ContDiffAt ℝ ω L (t,h) ∧ ContDiffAt ℝ ω R (t,h) ∧ L (t,h)=a ∧ R (t,h)=b ∧
      ∀ᶠ q in 𝓝 (t,h), W (q.1,L q) = q.2 ∧ W (q.1,R q) = q.2 := by
  let wₐ := (a:ℝ)
  have hAb : A ≤ a := hla.le
  have hba : a < b := U.lower_lt_peak.trans U.peak_lt_upper
  have haAB : a ∈ Icc A B := ⟨hla.le,(hba.trans hub).le⟩
  have hbAB : b ∈ Icc A B := ⟨(hla.trans hba).le,hub.le⟩
  have hWa : W (t,a)=h := (hslice a ⟨le_rfl,hba.le⟩).trans U.lower
  have hWb : W (t,b)=h := (hslice b ⟨hba.le,le_rfl⟩).trans U.upper
  have hDa : HasDerivAt (fun y => W (t,y)) (φ h-a) a := by
    have H := (he a haAB).self_of_nhds
    rwa [hWa] at H
  have hDb : HasDerivAt (fun y => W (t,y)) (φ h-b) b := by
    have H := (he b hbAB).self_of_nhds
    rwa [hWb] at H
  obtain ⟨L,hL,hL0,hLhit⟩ := OAI.QuinticLienard.ArcEndpoints.level_hit
    (hw _ haAB) hDa hWa (sub_pos.mpr U.lower_transverse).ne'
  obtain ⟨R,hR,hR0,hRhit⟩ := OAI.QuinticLienard.ArcEndpoints.level_hit
    (hw _ hbAB) hDb hWb (sub_neg.mpr U.upper_transverse).ne
  have hEq := finite_endpoints_agree hφ hh hht ht U hw he hslice hPeak hla hub hφt hRange
    hL hR hL0 hR0 hLhit hRhit
  refine ⟨hL.congr_of_eventuallyEq (hEq.mono fun _ h => h.1.symm),
    hR.congr_of_eventuallyEq (hEq.mono fun _ h => h.2.symm),
    (hEq.self_of_nhds.1).symm.trans hL0,(hEq.self_of_nhds.2).symm.trans hR0,?_⟩
  filter_upwards [hEq,hLhit,hRhit] with q hE hL' hR'
  exact ⟨hE.1 ▸ hL',hE.2 ▸ hR'⟩

end Perko.Standard
