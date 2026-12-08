import Perko.PhysicalClockLift

/-! A continuous, transverse axis arch, with its nonsingular interior
profile in ordinate coordinates, has a finite compact physical-time
realization. -/

namespace Perko.StandardAnalyticFlow

open Perko.Standard Perko.Residues
open Set Filter MeasureTheory
open scoped Topology

structure TimedAxisArc (s j k η ξ a b p0 : ℝ) (z : ℝ → ℝ) where
  lo : ℝ
  hi : ℝ
  γ : ℝ → Plane
  clock : ℝ → ℝ
  lo_neg : lo<0
  hi_pos : 0<hi
  peak : γ 0=(p0,0)
  continuous : Continuous γ
  trueODE : ∀ t ∈ Icc lo hi, HasDerivAt γ (standardField s j k η ξ (γ t)) t
  positions : ∀ t ∈ Icc lo hi, s<(γ t).1
  clock_peak : clock (-primitiveF k η ξ p0)=0
  clock_order : (g s j p0<0 → StrictMonoOn clock (Icc a b)) ∧
    (0<g s j p0 → StrictAntiOn clock (Icc a b))
  clock_lo : lo=min (clock a) (clock b)
  clock_hi : hi=max (clock a) (clock b)
  clock_mem : ∀ y ∈ Icc a b, clock y ∈ Icc lo hi
  realizes : ∀ y ∈ Icc a b, γ (clock y)=(z y,y+primitiveF k η ξ (z y))
  covers : ∀ t ∈ Icc lo hi, ∃ y ∈ Icc a b, clock y=t

/-- Reparametrize a genuine scalar axis arch by finite physical time.
At the transverse endpoints finite travel time comes from the physical
position clock, while the interior uses the ordinate clock. -/
theorem reparametrize_axis_arc
    {s j k η ξ a b c p0 orient : ℝ} {z : ℝ → ℝ}
    (hs : 0 < s) (hca : a<c) (hcb : c<b)
    (hZ : ContinuousOn z (Icc a b))
    (hDom : ∀ y ∈ Icc a b, s < z y)
    (hends : z a=1 ∧ z b=1)
    (hendsY : a<0 ∧ 0<b)
    (hPeak : z c=p0 ∧ c= -primitiveF k η ξ p0)
    (ho : orient = 1 ∨ orient = -1)
    (hSign : ∀ y ∈ Ioo a b, 0 < orient*(-(g s j (z y))⁻¹))
    (hD : ∀ y ∈ Ioo a b,
      HasDerivAt z ((y+primitiveF k η ξ (z y))*(-(g s j (z y))⁻¹)) y) :
    Nonempty (TimedAxisArc s j k η ξ a b p0 z) := by
  have hab := hca.trans hcb
  let σ (y : ℝ) := -(g s j (z y))⁻¹
  let β (y : ℝ) := y+primitiveF k η ξ (z y)
  have hG (y : ℝ) (hy : y ∈ Ioo a b) : g s j (z y) ≠ 0 := by
    intro hn
    have hh := hSign y hy
    rw [hn,inv_zero,neg_zero,mul_zero] at hh
    exact (lt_irrefl _ hh)
  have hGc : ContinuousOn (fun y => g s j (z y)) (Icc a b) := by
    have hc : ContinuousOn (g s j) (Ioi (0:ℝ)) := by
      unfold g
      fun_prop (disch := intro x hx; have h : 0<x := hx; positivity)
    exact hc.comp hZ (fun y hy => hs.trans (hDom y hy))
  have hSc : ContinuousOn σ (Ioo a b) := ((hGc.mono Ioo_subset_Icc_self).inv₀ hG).neg
  have hP : ContinuousOn (fun y => primitiveF k η ξ (z y)) (Icc a b) := by
    have hc : ContinuousOn (primitiveF k η ξ) (Ioi (0:ℝ)) := fun x hx =>
      (primitive_contDiffAt (show 0<x from hx).ne').continuousAt.continuousWithinAt
    exact hc.comp hZ (fun y hy => hs.trans (hDom y hy))
  have hB : ContinuousOn β (Icc a b) := continuousOn_id.add hP
  have hBa : β a<0 := by simpa [β,hends.1,primitiveF] using hendsY.1
  have hBb : 0<β b := by simpa [β,hends.2,primitiveF] using hendsY.2
  have hSign' : (∀ y ∈ Ioo a b, 0≤σ y) ∨ (∀ y ∈ Ioo a b, σ y≤0) := by
    rcases ho with ho|ho
    · exact Or.inl (fun y hy => by simpa [ho,σ] using (hSign y hy).le)
    · exact Or.inr (fun y hy => by
        have h : 0 < -σ y := by simpa [ho,σ] using hSign y hy
        exact neg_nonneg.mp h.le)
  have hsInt : IntervalIntegrable σ volume a b := finite_physical_time_density hab hZ hB hBa hBb hD hSign' hSc
  let ρ (y : ℝ) := orient*σ y
  have hρI : IntervalIntegrable ρ volume a b := hsInt.const_mul orient
  have hρc : ContinuousOn ρ (Ioo a b) := hSc.const_mul orient
  let P (y : ℝ) := ∫ w in c..y, ρ w
  have hPc : ContinuousOn P (Icc a b) := by
    rw [←uIcc_of_le hab.le]
    exact intervalIntegral.continuousOn_primitive_interval' hρI
      (by rw [uIcc_of_le hab.le]; exact ⟨hca.le,hcb.le⟩)
  have hPd (y : ℝ) (hy : y ∈ Ioo a b) : HasDerivAt P (ρ y) y := by
    have hs : uIcc c y ⊆ uIcc a b := by
      rw [uIcc_of_le hab.le]
      intro v hv
      exact ⟨(le_min hca.le hy.1.le).trans hv.1,hv.2.trans (max_le hcb.le hy.2.le)⟩
    exact intervalIntegral.integral_hasDerivAt_right (hρI.mono_set hs)
      (hρc.stronglyMeasurableAtFilter isOpen_Ioo y hy) (hρc.continuousAt (isOpen_Ioo.mem_nhds hy))
  have hPm : StrictMonoOn P (Icc a b) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc a b) hPc
    intro y hy
    rw [interior_Icc] at hy
    rw [(hPd y hy).deriv]
    exact hSign y hy
  let L := P a
  let U := P b
  have hP0 : P c=0 := by simp [P]
  have hL : L<0 := by
    have h := hPm ⟨le_rfl,hab.le⟩ ⟨hca.le,hcb.le⟩ hca
    rwa [hP0] at h
  have hU : 0<U := by
    have h := hPm ⟨hca.le,hcb.le⟩ ⟨hab.le,le_rfl⟩ hcb
    rwa [hP0] at h
  obtain ⟨Y,hY,hYin,hYa,hYb⟩ := intervalInverse hab hPc hPm (rfl : P a=L) (rfl : P b=U)
  have hY0 : Y 0=c := hPm.injOn (hYin 0 ⟨hL.le,hU.le⟩).1 ⟨hca.le,hcb.le⟩
    ((hYin 0 ⟨hL.le,hU.le⟩).2.trans hP0.symm)
  have hYint (x : ℝ) (hx : x ∈ Ioo L U) : Y x ∈ Ioo a b := by
    have hm := (hYin x (Ioo_subset_Icc_self hx)).1
    refine ⟨lt_of_le_of_ne hm.1 ?_,lt_of_le_of_ne hm.2 ?_⟩
    · intro he
      have hh := (hYin x (Ioo_subset_Icc_self hx)).2
      rw [←he] at hh
      exact hx.1.ne hh
    · intro he
      have hh := (hYin x (Ioo_subset_Icc_self hx)).2
      rw [he] at hh
      exact hx.2.ne' hh
  have hYD (x : ℝ) (hx : x ∈ Ioo L U) : HasDerivAt Y (ρ (Y x))⁻¹ x := by
    have hC := hY.continuousAt (Icc_mem_nhds hx.1 hx.2)
    have he : ∀ᶠ v in 𝓝 x, P (Y v)=v := by
      filter_upwards [Icc_mem_nhds hx.1 hx.2] with v hv
      exact (hYin v hv).2
    have hy := hYint x hx
    exact HasDerivAt.of_local_left_inverse hC (hPd (Y x) hy) (hSign (Y x) hy).ne' he
  let clock (y : ℝ) := orient*P y
  let l := min (clock a) (clock b)
  let u := max (clock a) (clock b)
  have hOcc : orient*orient=1 := by rcases ho with ho|ho <;> rw [ho] <;> norm_num
  have hlt0 : l<0 := by
    rcases ho with ho|ho
    · exact (min_le_left ..).trans_lt (by simpa [clock,ho,L] using hL)
    · exact (min_le_right ..).trans_lt (by simpa [clock,ho,U] using neg_neg_of_pos hU)
  have hgt0 : 0<u := by
    rcases ho with ho|ho
    · exact (by simpa [clock,ho,U] using hU : 0 < clock b).trans_le (le_max_right ..)
    · exact (by simpa [clock,ho,L] using neg_pos.mpr hL : 0 < clock a).trans_le (le_max_left ..)
  have hPU : P a ≤ P b := hL.le.trans hU.le
  have hPUN : -P b ≤ -P a := neg_le_neg hPU
  have hRangeMon (x : ℝ) (hx : x ∈ Icc l u) : orient*x ∈ Icc L U := by
    rcases ho with ho|ho
    · have hx' : x ∈ Icc L U := by
        simpa only [l,u,clock,ho,one_mul,min_eq_left hPU,max_eq_right hPU]
          using hx
      simpa only [ho,one_mul] using hx'
    · have hx' : x ∈ Icc (-U) (-L) := by
        have ho' : -U≤-L := neg_le_neg (hL.trans hU).le
        simpa only [l,u,clock,ho,neg_one_mul,min_eq_right hPUN,max_eq_left hPUN] using hx
      simpa only [ho,neg_one_mul] using (show -x ∈ Icc L U from ⟨by linarith [hx'.2],by linarith [hx'.1]⟩)
  have hRangeMon' (x : ℝ) (hx : x ∈ Ioo l u) : orient*x ∈ Ioo L U := by
    rcases ho with ho|ho
    · have hx' : x ∈ Ioo L U := by
        simpa only [l,u,clock,ho,one_mul,min_eq_left hPU,max_eq_right hPU]
          using hx
      simpa only [ho,one_mul] using hx'
    · have hx' : x ∈ Ioo (-U) (-L) := by
        have ho' : -U≤-L := neg_le_neg (hL.trans hU).le
        simpa only [l,u,clock,ho,neg_one_mul,min_eq_right hPUN,max_eq_left hPUN] using hx
      simpa only [ho,neg_one_mul] using (show -x ∈ Ioo L U from ⟨by linarith [hx'.2],by linarith [hx'.1]⟩)
  have hClock (y : ℝ) (hy : y ∈ Icc a b) : clock y ∈ Icc l u := by
    have hl := hPm.monotoneOn ⟨le_rfl,hab.le⟩ hy hy.1
    have hu := hPm.monotoneOn hy ⟨hab.le,le_rfl⟩ hy.2
    rcases ho with ho|ho
    · exact ⟨(min_le_left ..).trans (by simpa [clock,ho] using hl),
        (by simpa [clock,ho] using hu : clock y≤clock b).trans (le_max_right ..)⟩
    · exact ⟨(min_le_right ..).trans (by simpa [clock,ho] using neg_le_neg hu),
        (by simpa [clock,ho] using neg_le_neg hl : clock y≤clock a).trans (le_max_left ..)⟩
  let Y' (x : ℝ) := Y (orient*x)
  have hYc : ContinuousOn Y' (Icc l u) := hY.comp (by fun_prop) hRangeMon
  have hYimage (x : ℝ) (hx : x ∈ Icc l u) : Y' x ∈ Icc a b := (hYin _ (hRangeMon x hx)).1
  have hIdentity (y : ℝ) (hy : y ∈ Icc a b) : Y' (clock y)=y := by
    have he : orient*clock y=P y := by unfold clock; rw [←mul_assoc,hOcc,one_mul]
    unfold Y'
    rw [he]
    have hPy : P y ∈ Icc L U :=
      ⟨hPm.monotoneOn ⟨le_rfl,hab.le⟩ hy hy.1,hPm.monotoneOn hy ⟨hab.le,le_rfl⟩ hy.2⟩
    exact hPm.injOn (hYin _ hPy).1 hy (hYin _ hPy).2
  have hYd' (x : ℝ) (hx : x ∈ Ioo l u) :
      HasDerivAt Y' (-g s j (z (Y' x))) x := by
    have h := hRangeMon' x hx
    have hOr : HasDerivAt (fun y : ℝ => orient*y) orient x := by
      simpa only [id_eq,mul_one] using (hasDerivAt_id x).const_mul orient
    have hD := (hYD (orient*x) h).comp (h := fun y : ℝ => orient*y) x hOr
    convert hD using 1
    · rfl
    · have hOr0 : orient≠0 := by rcases ho with ho|ho <;> rw [ho] <;> norm_num
      have hg := hG (Y' x) (hYint _ h)
      change -g s j (z (Y' x)) = (orient*(-(g s j (z (Y' x)))⁻¹))⁻¹*orient
      field_simp [hg,hOr0]
  let γ (x : ℝ) := (z (Y' x), β (Y' x))
  have hγc : ContinuousOn γ (Icc l u) := (hZ.comp hYc hYimage).prodMk (hB.comp hYc hYimage)
  have hXc : ContinuousOn (standardField s j k η ξ ∘ γ) (Icc l u) := by
    have hv : ContinuousOn (fun x => β (Y' x)) (Icc l u) := hB.comp hYc hYimage
    have hg : ContinuousOn (fun x => g s j (z (Y' x))) (Icc l u) := hGc.comp hYc hYimage
    have hb0 : ContinuousOn (damping k η ξ) (Ioi (0:ℝ)) := by
      have hI : ContinuousOn (id : ℝ → ℝ) (Ioi (0:ℝ)) := continuous_id.continuousOn
      unfold damping
      exact ((continuousOn_const.mul (hI.sub continuousOn_const)).mul
        (hI.sub continuousOn_const)).div (hI.pow 2)
          (fun x hx => pow_ne_zero _ (show 0 < x from hx).ne')
    have hB0 : ContinuousOn (fun x => damping k η ξ (z (Y' x))) (Icc l u) :=
      hb0.comp (hZ.comp hYc hYimage) (fun t ht => hs.trans (hDom _ (hYimage t ht)))
    exact hv.prodMk (hg.neg.add (hB0.mul hv))
  have hγD (x : ℝ) (hx : x ∈ Ioo l u) :
      HasDerivAt γ (standardField s j k η ξ (γ x)) x := by
    have hy : Y' x ∈ Ioo a b := hYint _ (hRangeMon' x hx)
    have hg := hG (Y' x) hy
    have hK := (hD (Y' x) hy).comp x (hYd' x hx)
    have hZ' : HasDerivAt (fun x => z (Y' x)) (β (Y' x)) x := by
      convert hK using 1
      · rfl
      · change β (Y' x) = (β (Y' x)*(-(g s j (z (Y' x)))⁻¹))*(-g s j (z (Y' x)))
        field_simp [hg]
    have hVel : HasDerivAt (fun x => β (Y' x))
        (-g s j (z (Y' x))+damping k η ξ (z (Y' x))*β (Y' x)) x := by
      have hPrim := primitiveF_deriv (k := k) (η := η) (ξ := ξ)
        (hs.trans (hDom (Y' x) (Ioo_subset_Icc_self hy)))
      exact (hYd' x hx).add (hPrim.comp (h := fun t => z (Y' t)) (h₂ := primitiveF k η ξ) x hZ')
    exact hZ'.prodMk hVel
  obtain ⟨Γ,hΓ,hEq,hTrue⟩ := extend_compact_solution (hlt0.le.trans hgt0.le) hγc hXc hγD
  have hpeak : Γ 0=(p0,0) := by
    rw [hEq 0 ⟨hlt0.le,hgt0.le⟩]
    have hy : Y' 0=c := by simpa [Y'] using hY0
    change (z (Y' 0),β (Y' 0)) = (p0,0)
    rw [hy]
    unfold β
    rw [hPeak.1,hPeak.2,neg_add_cancel]
  have realizes (y : ℝ) (hy : y ∈ Icc a b) :
      Γ (clock y)=(z y,y+primitiveF k η ξ (z y)) := by
    rw [hEq _ (hClock y hy)]
    simp [γ,β,hIdentity y hy]
  have covers (t : ℝ) (ht : t ∈ Icc l u) : ∃ y ∈ Icc a b, clock y=t := by
    refine ⟨Y' t,hYimage t ht,?_⟩
    change orient*P (Y (orient*t))=t
    rw [(hYin _ (hRangeMon t ht)).2,←mul_assoc,hOcc,one_mul]
  exact ⟨{
    lo := l
    hi := u
    γ := Γ
    clock := clock
    lo_neg := hlt0
    hi_pos := hgt0
    peak := hpeak
    continuous := hΓ
    trueODE := hTrue
    positions := fun t ht => by rw [hEq t ht]; exact hDom _ (hYimage t ht)
    clock_peak := by
      rw [←hPeak.2]
      simp [clock,hP0]
    clock_order := by
      have hS : 0 < orient*(-(g s j p0)⁻¹) := by
        simpa only [hPeak.1] using hSign c ⟨hca,hcb⟩
      constructor
      · intro hG
        have ho1 : orient=1 := by
          rcases ho with h|h
          · exact h
          · have hh : 0 < (g s j p0)⁻¹ := by simpa only [h,neg_one_mul,neg_neg] using hS
            exact (not_lt_of_ge (inv_lt_zero.mpr hG).le hh).elim
        simpa [clock,ho1] using hPm
      · intro hG
        have ho1 : orient= -1 := by
          rcases ho with h|h
          · have hh : 0 < -(g s j p0)⁻¹ := by simpa only [h,one_mul] using hS
            exact (not_lt_of_ge (neg_nonpos.mpr (inv_pos.mpr hG).le) hh).elim
          · exact h
        simpa [clock,ho1] using hPm.neg
    clock_lo := rfl
    clock_hi := rfl
    clock_mem := hClock
    realizes := realizes
    covers := covers }⟩

end Perko.StandardAnalyticFlow
