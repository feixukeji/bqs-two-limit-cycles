import Perko.ZhangREClock

/-! The primitive in the paired-width comparison comes from the
compact physical elapsed time of the two actual velocity graphs. -/

namespace Perko.OneRoot.ZhangRE

open Set Filter MeasureTheory
open scoped Topology

/-- An actual traversal between consecutive physical turning points.
The return time need not be the smallest period for this lemma. -/
theorem graphs_of_velocity_passages
    {x v g f : ℝ → ℝ} {t₀ t₁ t₂ l r : ℝ}
    (h01 : t₀<t₁) (h12 : t₁<t₂)
    (hxl : x t₀=l) (hxr : x t₁=r) (hxl' : x t₂=l)
    (hVl : v t₀=0) (hVr : v t₁=0) (hVl' : v t₂=0)
    (hVp : ∀ t ∈ Ioo t₀ t₁, 0<v t)
    (hVn : ∀ t ∈ Ioo t₁ t₂, v t<0)
    (hX : ∀ t ∈ Icc t₀ t₂, HasDerivAt x (v t) t)
    (hV : ∀ t ∈ Icc t₀ t₂, HasDerivAt v (-g (x t)-f (x t)*v t) t)
    (hf : ContinuousOn f (Icc l r)) :
    ∃ S : DampingGraphs g f l r,
      S.moment r-S.moment l=∫ t in t₀..t₂, f (x t) := by
  have h02 := h01.trans h12
  have hcX : ContinuousOn x (Icc t₀ t₂) := fun t ht => (hX t ht).continuousAt.continuousWithinAt
  have hcV : ContinuousOn v (Icc t₀ t₂) := fun t ht => (hV t ht).continuousAt.continuousWithinAt
  have c01 : Icc t₀ t₁ ⊆ Icc t₀ t₂ := Icc_subset_Icc_right h12.le
  have c12 : Icc t₁ t₂ ⊆ Icc t₀ t₂ := Icc_subset_Icc_left h01.le
  have hMp : StrictMonoOn x (Icc t₀ t₁) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc t₀ t₁) (hcX.mono c01)
    intro t ht
    rw [interior_Icc] at ht
    rw [(hX t (c01 (Ioo_subset_Icc_self ht))).deriv]
    exact hVp t ht
  have hMn : StrictAntiOn x (Icc t₁ t₂) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc t₁ t₂) (hcX.mono c12)
    intro t ht
    rw [interior_Icc] at ht
    rw [(hX t (c12 (Ioo_subset_Icc_self ht))).deriv]
    exact hVn t ht
  have hlr : l<r := by
    have h := hMp ⟨le_rfl,h01.le⟩ ⟨h01.le,le_rfl⟩ h01
    rwa [hxl,hxr] at h
  have hxdom : MapsTo x (Icc t₀ t₂) (Icc l r) := by
    intro t ht
    rcases le_total t t₁ with h | h
    · have hT : t ∈ Icc t₀ t₁ := ⟨ht.1,h⟩
      exact ⟨hxl ▸ hMp.monotoneOn ⟨le_rfl,h01.le⟩ hT ht.1,
        hxr ▸ hMp.monotoneOn hT ⟨h01.le,le_rfl⟩ h⟩
    · have hT : t ∈ Icc t₁ t₂ := ⟨h,ht.2⟩
      exact ⟨hxl' ▸ hMn.antitoneOn hT ⟨h12.le,le_rfl⟩ ht.2,
        hxr ▸ hMn.antitoneOn ⟨le_rfl,h12.le⟩ hT h⟩
  obtain ⟨L,hLCont,hL,hLl,hLr⟩ := Perko.Standard.intervalInverse h01 (hcX.mono c01)
    hMp hxl hxr
  obtain ⟨R0,hRCont,hR,hRr,hRl⟩ := Perko.Standard.intervalInverse h12 (hcX.mono c12).neg
    (fun a ha b hb hab => neg_lt_neg (hMn ha hb hab))
    (show (-x) t₁= -r by rw [Pi.neg_apply,hxr])
    (show (-x) t₂= -l by rw [Pi.neg_apply,hxl'])
  let R (y : ℝ) := R0 (-y)
  have hmap : MapsTo Neg.neg (Icc l r) (Icc (-r) (-l)) := fun y hy =>
    ⟨neg_le_neg hy.2,neg_le_neg hy.1⟩
  have hRc : ContinuousOn R (Icc l r) := hRCont.comp continuous_neg.continuousOn hmap
  have hR' (y : ℝ) (hy : y ∈ Icc l r) : R y ∈ Icc t₁ t₂ ∧ x (R y)=y := by
    have h := hR _ (hmap hy)
    exact ⟨h.1,neg_injective h.2⟩
  have hRa : R l=t₂ := hRl
  have hRb : R r=t₁ := hRr
  have hiL (y : ℝ) (hy : y ∈ Ioo l r) : L y ∈ Ioo t₀ t₁ := by
    have h := hL y (Ioo_subset_Icc_self hy)
    refine ⟨lt_of_le_of_ne h.1.1 ?_,lt_of_le_of_ne h.1.2 ?_⟩
    · intro he
      rw [←he,hxl] at h
      exact hy.1.ne h.2
    · intro he
      rw [he,hxr] at h
      exact hy.2.ne' h.2
  have hiR (y : ℝ) (hy : y ∈ Ioo l r) : R y ∈ Ioo t₁ t₂ := by
    have h := hR' y (Ioo_subset_Icc_self hy)
    refine ⟨lt_of_le_of_ne h.1.1 ?_,lt_of_le_of_ne h.1.2 ?_⟩
    · intro he
      rw [←he,hxr] at h
      exact hy.2.ne' h.2
    · intro he
      rw [he,hxl'] at h
      exact hy.1.ne h.2
  have hLd (y : ℝ) (hy : y ∈ Ioo l r) : HasDerivAt L (v (L y))⁻¹ y := by
    have hc := hLCont.continuousAt (Icc_mem_nhds hy.1 hy.2)
    refine HasDerivAt.of_local_left_inverse hc (hX _ (c01 (Ioo_subset_Icc_self (hiL y hy))))
      (hVp _ (hiL y hy)).ne' ?_
    filter_upwards [Icc_mem_nhds hy.1 hy.2] with u hu
    exact (hL u hu).2
  have hRd (y : ℝ) (hy : y ∈ Ioo l r) : HasDerivAt R (v (R y))⁻¹ y := by
    have hc := hRc.continuousAt (Icc_mem_nhds hy.1 hy.2)
    refine HasDerivAt.of_local_left_inverse hc (hX _ (c12 (Ioo_subset_Icc_self (hiR y hy))))
      (hVn _ (hiR y hy)).ne ?_
    filter_upwards [Icc_mem_nhds hy.1 hy.2] with u hu
    exact (hR' u hu).2
  let p (y : ℝ) := v (L y)
  let n (y : ℝ) := -v (R y)
  have hpC : ContinuousOn p (Icc l r) := hcV.comp hLCont (fun y hy => c01 (hL y hy).1)
  have hnC : ContinuousOn n (Icc l r) := (hcV.comp hRc (fun y hy => c12 (hR' y hy).1)).neg
  have hp (y : ℝ) (hy : y ∈ Ioo l r) : 0<p y := hVp _ (hiL y hy)
  have hn (y : ℝ) (hy : y ∈ Ioo l r) : 0<n y := neg_pos.mpr (hVn _ (hiR y hy))
  have hpD (y : ℝ) (hy : y ∈ Ioo l r) : HasDerivAt p (-f y-g y/p y) y := by
    have hd := (hV (L y) (c01 (Ioo_subset_Icc_self (hiL y hy)))).comp y (hLd y hy)
    rw [(hL y (Ioo_subset_Icc_self hy)).2] at hd
    convert hd using 1
    · rfl
    · change -f y-g y/p y=(-g y-f y*p y)*(p y)⁻¹
      field_simp [(hp y hy).ne']
      ring
  have hnD (y : ℝ) (hy : y ∈ Ioo l r) : HasDerivAt n (f y-g y/n y) y := by
    have hd := ((hV (R y) (c12 (Ioo_subset_Icc_self (hiR y hy)))).comp y (hRd y hy)).neg
    rw [(hR' y (Ioo_subset_Icc_self hy)).2] at hd
    have hneg : v (R y)=-n y := by simp [n]
    rw [hneg] at hd
    convert hd using 1
    · rfl
    · field_simp [(hn y hy).ne']
      ring
  let d (t : ℝ) := f (x t)
  let F (t : ℝ) := ∫ s in t₀..t, d s
  have hdC : ContinuousOn d (Icc t₀ t₂) := hf.comp hcX hxdom
  have hdi : IntervalIntegrable d volume t₀ t₂ := hdC.intervalIntegrable_of_Icc h02.le
  have hFC : ContinuousOn F (Icc t₀ t₂) := by
    rw [←uIcc_of_le h02.le]
    exact intervalIntegral.continuousOn_primitive_interval' hdi left_mem_uIcc
  have hFD (t : ℝ) (ht : t ∈ Ioo t₀ t₂) : HasDerivAt F (d t) t := by
    have hSub : uIcc t₀ t ⊆ uIcc t₀ t₂ := by
      rw [uIcc_of_le ht.1.le,uIcc_of_le h02.le]
      exact Icc_subset_Icc_right ht.2.le
    have hc : ContinuousOn d (Ioo t₀ t₂) := hdC.mono Ioo_subset_Icc_self
    exact intervalIntegral.integral_hasDerivAt_right (hdi.mono_set hSub)
      (hc.stronglyMeasurableAtFilter isOpen_Ioo t ht)
      (hc.continuousAt (isOpen_Ioo.mem_nhds ht))
  let J (y : ℝ) := F (L y)+F t₂-F (R y)
  have hJC : ContinuousOn J (Icc l r) :=
    ((hFC.comp hLCont (fun y hy => c01 (hL y hy).1)).add continuousOn_const).sub
      (hFC.comp hRc (fun y hy => c12 (hR' y hy).1))
  have hJD (y : ℝ) (hy : y ∈ Ioo l r) :
      HasDerivAt J (f y*(p y+n y)/(p y*n y)) y := by
    have h₁ := (hFD (L y) ⟨(hiL y hy).1,(hiL y hy).2.trans h12⟩).comp y (hLd y hy)
    have h₂ := (hFD (R y) ⟨h01.trans (hiR y hy).1,(hiR y hy).2⟩).comp y (hRd y hy)
    have h := (h₁.add_const (F t₂)).sub h₂
    have hv : v (R y)=-n y := by simp [n]
    have hLx := (hL y (Ioo_subset_Icc_self hy)).2
    have hRx := (hR' y (Ioo_subset_Icc_self hy)).2
    dsimp only [d] at h
    rw [hLx,hRx,hv] at h
    convert h using 1
    · rfl
    · change f y*(p y+n y)/(p y*n y)= f y*(p y)⁻¹-f y*(-n y)⁻¹
      field_simp [(hp y hy).ne',(hn y hy).ne']
      ring
  let S : DampingGraphs g f l r :=
    { p := p, n := n, moment := J, pCont := hpC, nCont := hnC, momentCont := hJC
      pLeft := by simp [p,hLl,hVl]
      pRight := by simp [p,hLr,hVr]
      nLeft := by simp [n,hRa,hVl']
      nRight := by simp [n,hRb,hVr]
      pPos := hp, nPos := hn, pODE := hpD, nODE := hnD, momentODE := hJD }
  use S
  change J r-J l=F t₂
  have hF0 : F t₀=0 := by simp [F]
  dsimp only [J]
  rw [hLr,hRb,hLl,hRa,hF0]
  ring

end Perko.OneRoot.ZhangRE
