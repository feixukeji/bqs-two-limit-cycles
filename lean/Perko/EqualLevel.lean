import Perko.Geometry

namespace Perko.Geometry

open Set

theorem potential_antitone {s t h : ℝ} (hs : 0 < s) (ht : 0 < t) :
    StrictAntiOn (potential s t h) (Ioc 0 h) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioc 0 h)
  · intro z hz
    exact (hasDerivAt_potential hz.1).continuousAt.continuousWithinAt
  · intro z hz
    rw [interior_Ioc] at hz
    have hzp : 0 < z := hz.1
    rw [(hasDerivAt_potential hzp).deriv]
    unfold restoring
    exact div_neg_of_neg_of_pos
      (mul_neg_of_neg_of_pos (sub_neg.mpr hz.2) (by positivity)) hz.1

theorem potential_monotone {s t h : ℝ} (hs : 0 < s) (ht : 0 < t) (hh : 0 < h) :
    StrictMonoOn (potential s t h) (Ici h) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici h)
  · intro z hz
    exact (hasDerivAt_potential (hh.trans_le hz)).continuousAt.continuousWithinAt
  · intro z hz
    rw [interior_Ici] at hz
    have hzh : h < z := hz
    have hzp := hh.trans hzh
    rw [(hasDerivAt_potential hzp).deriv]
    unfold restoring
    exact div_pos (mul_pos (sub_pos.mpr hzh) (by positivity)) hzp

/-- Explicit right barrier; this also proves unboundedness of the right branch. -/
private theorem potential_rightBarrier {s t h : ℝ}
    (hs : 0 < s) (hh : 0 < h) (g : ℝ) :
    ∃ z > h, g < potential s t h z := by
  let A := |t-h|
  let B := |s-t*h|
  let z := h + 2*(A+B+|g|+1) + 1
  have hA : 0 ≤ A := abs_nonneg _
  have hB : 0 ≤ B := abs_nonneg _
  have hzg : h < z := by dsimp [z]; linarith [abs_nonneg g]
  have hz1 : 1 < z := by dsimp [z]; linarith [abs_nonneg g]
  have hz : 0 < z := by linarith
  have hlog0 : 0 ≤ Real.log z := Real.log_nonneg hz1.le
  have hlogZ : Real.log z ≤ z := by linarith [Real.log_le_sub_one_of_pos hz]
  have ha : -A*z ≤ (t-h)*z := mul_le_mul_of_nonneg_right (neg_abs_le _) hz.le
  have hb : -B*z ≤ (s-t*h)*Real.log z := by
    calc
      _ ≤ -B * Real.log z := mul_le_mul_of_nonpos_left hlogZ (neg_nonpos.mpr hB)
      _ ≤ _ := mul_le_mul_of_nonneg_right (neg_abs_le _) hlog0
  have hpoly : (|g|+1)*z < z^2/2 - (A+B)*z := by
    nlinarith [mul_pos (show 0 < z/2 - (A+B+|g|+1) by dsimp [z]; linarith) hz]
  have hbig : g < (|g|+1)*z := by
    nlinarith [le_abs_self g, mul_pos (show 0 < |g|+1 by positivity) (sub_pos.mpr hz1)]
  refine ⟨z, hzg, ?_⟩
  unfold potential
  linarith [show 0 < s*h/z by positivity]

/-- Explicit left barrier. Replacing z by 1/w² makes 1/z dominate |log z|. -/
private theorem potential_leftBarrier {s t h : ℝ}
    (hs : 0 < s) (hh : 0 < h) (g : ℝ) :
    ∃ z ∈ Ioo 0 h, g < potential s t h z := by
  let A := s*h
  let B := |s-t*h|
  let C := |t-h|
  let E := C + |g| + 1
  let w := 1 + 1/h + (2*B+E+1)/A
  let z := 1/w^2
  have hA : 0 < A := mul_pos hs hh
  have hB : 0 ≤ B := abs_nonneg _
  have hC : 0 ≤ C := abs_nonneg _
  have hE : 0 < E := by dsimp [E]; positivity
  have hf : 0 < (2*B+E+1)/A := by positivity
  have hw1 : 1 < w := by dsimp [w]; linarith [one_div_pos.mpr hh]
  have hw : 0 < w := by linarith
  have hz : 0 < z := by dsimp [z]; positivity
  have hz1 : z ≤ 1 := by
    apply (div_le_iff₀ (show 0 < w^2 by positivity)).mpr
    nlinarith [mul_pos (sub_pos.mpr hw1) (show 0 < w+1 by positivity)]
  have hwh : 1/h < w := by dsimp [w]; linarith
  have hwh' : 1 < w*h := (div_lt_iff₀ hh).mp hwh
  have hzh : z < h := by
    apply (div_lt_iff₀ (show 0 < w^2 by positivity)).mpr
    nlinarith [mul_pos (sub_pos.mpr hw1) (mul_pos hw hh)]
  have hAw : 2*B+E < A*w := by
    have heq : A*w = A*(1+1/h) + (2*B+E+1) := by
      unfold w
      field_simp [hA.ne', hh.ne']
    linarith [show 0 < A*(1+1/h) by positivity]
  have hlog0 : 0 ≤ Real.log w := Real.log_nonneg hw1.le
  have hlogw : Real.log w ≤ w := by linarith [Real.log_le_sub_one_of_pos hw]
  have hlogz : Real.log z = -(2:ℝ)*Real.log w := by
    simp [z, one_div, Real.log_inv, Real.log_pow, neg_mul]
  have hb : -(2*B*w) ≤ (s-t*h)*Real.log z := by
    rw [hlogz]
    have hB' : s-t*h ≤ B := le_abs_self _
    have h₁ := mul_le_mul_of_nonpos_right hB' (show -(2:ℝ)*Real.log w ≤ 0 by linarith)
    have h₂ := mul_le_mul_of_nonpos_left hlogw (show -(2*B) ≤ 0 by linarith)
    nlinarith
  have hc : -C ≤ (t-h)*z := by
    have h₁ := mul_le_mul_of_nonpos_left hz1 (neg_nonpos.mpr hC)
    have h₂ := mul_le_mul_of_nonneg_right (neg_abs_le (t-h)) hz.le
    linarith
  have hquad : E*w < A*w^2 - 2*B*w := by
    nlinarith [mul_pos (sub_pos.mpr hAw) hw]
  have hbig : g+C < E*w := by
    nlinarith [le_abs_self g, mul_pos hE (sub_pos.mpr hw1)]
  have hinv : s*h/z = A*w^2 := by
    change A/(1/w^2) = _
    field_simp [hw.ne']
  refine ⟨z, ⟨hz,hzh⟩, ?_⟩
  unfold potential
  rw [hinv]
  linarith [sq_nonneg z]

/-- Every positive energy above the minimum has a unique left and right point. -/
theorem eqLevel_existsUnique {s t h e : ℝ}
    (hs : 0 < s) (ht : 0 < t) (hh : 0 < h) (he : 0 < e) :
    (∃! i : ℝ, 0 < i ∧ i < h ∧ potential s t h i = potential s t h h + e) ∧
    (∃! j : ℝ, h < j ∧ potential s t h j = potential s t h h + e) := by
  let F := potential s t h
  let H := F h+e
  have hH : F h < H := by dsimp [H]; linarith
  have hcont {a b : ℝ} (ha : 0 < a) : ContinuousOn F (Icc a b) := by
    intro z hz
    exact (hasDerivAt_potential (ha.trans_le hz.1)).continuousAt.continuousWithinAt
  obtain ⟨a, ha, hFa⟩ := potential_leftBarrier hs hh H
  obtain ⟨b, hb, hFb⟩ := potential_rightBarrier hs hh H
  obtain ⟨i, hi, hFi⟩ := intermediate_value_Icc' ha.2.le (hcont ha.1)
    (show H ∈ Icc (F h) (F a) from ⟨hH.le,hFa.le⟩)
  obtain ⟨j, hj, hFj⟩ := intermediate_value_Icc hb.le (hcont hh)
    (show H ∈ Icc (F h) (F b) from ⟨hH.le,hFb.le⟩)
  have hip : 0 < i := ha.1.trans_le hi.1
  have hih : i < h := lt_of_le_of_ne hi.2 (by
    intro hEq
    rw [hEq] at hFi
    exact hH.ne hFi)
  have hhj : h < j := lt_of_le_of_ne hj.1 (by
    intro hEq
    rw [← hEq] at hFj
    exact hH.ne hFj)
  constructor
  · refine ⟨i, ⟨hip, hih, hFi⟩, ?_⟩
    rintro k ⟨hk,hkh,hFk⟩
    exact (potential_antitone hs ht).injOn
      (show k ∈ Ioc 0 h from ⟨hk,hkh.le⟩)
      (show i ∈ Ioc 0 h from ⟨hip,hih.le⟩) (hFk.trans hFi.symm)
  · refine ⟨j, ⟨hhj,hFj⟩, ?_⟩
    rintro k ⟨hk,hFk⟩
    exact (potential_monotone hs ht hh).injOn (show k ∈ Ici h from hk.le)
      (show j ∈ Ici h from hhj.le) (hFk.trans hFj.symm)


open MeasureTheory

/-- Integrating factor with an actual continuous coefficient on the compact initial segment.
    The forcing may be singular at zero. -/
private theorem negativeDifference_of_continuous
    {x : ℝ} {D coeff force : ℝ → ℝ}
    (hx : 0 < x) (hDc : ContinuousOn D (Icc 0 x))
    (hCc : ContinuousOn coeff (Icc 0 x)) (hD0 : D 0 = 0)
    (hD : ∀ z ∈ Ioo 0 x, HasDerivAt D (force z + coeff z * D z) z)
    (hforce : ∀ z ∈ Ioo 0 x, force z < 0) :
    D x < 0 := by
  let clamp (z : ℝ) := max 0 (min x z)
  let f := coeff ∘ clamp
  have hc : Continuous clamp := by unfold clamp; fun_prop
  have hf : Continuous f := hCc.comp_continuous hc (fun z => by
    exact ⟨le_max_left _ _, max_le hx.le (min_le_left _ _)⟩)
  let A (z : ℝ) := ∫ y in 0..z, f y
  have hAc : ContinuousOn A (Icc 0 x) := by
    have h := intervalIntegral.continuousOn_primitive_interval'
      (hf.intervalIntegrable (μ := volume) 0 x) (left_mem_uIcc (a := (0:ℝ)) (b := x))
    rwa [uIcc_of_le hx.le] at h
  apply negativeDifference_of_integratingFactor hx hDc hAc hD0 _ hD hforce
  intro z hz
  have h := intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable 0 z)
    (hf.aestronglyMeasurable.stronglyMeasurableAtFilter) hf.continuousAt
  change HasDerivAt A (f z) z at h
  have hcl : f z = coeff z := by
    dsimp [f, clamp]
    rw [min_eq_right hz.2.le, max_eq_right hz.1.le]
  rwa [hcl] at h

/-- An arm on either side of the minimum, described in the potential coordinate.
    The sign includes the section at energy zero and excludes the turning point. -/
structure EnergyArm (d a h c endpoint : ℝ) (side : Bool) (positive : Bool) where
  position : ℝ → ℝ
  speed : ℝ → ℝ
  continuousSpeed : ContinuousOn speed (Icc 0 endpoint)
  signSpeed : ∀ e ∈ Ico 0 endpoint, if positive then 0 < speed e else speed e < 0
  turning : speed endpoint = 0
  position_pos : ∀ e ∈ Ioo 0 endpoint, 0 < position e
  flank : ∀ e ∈ Ioo 0 endpoint, if side then h < position e else position e < h
  energy : ∀ e ∈ Ioo 0 endpoint,
    potential (d*a) (d+a) h (position e) = potential (d*a) (d+a) h h + e
  ode : ∀ e ∈ Ioo 0 endpoint, HasDerivAt speed
    (gain c (d*a) h (position e) / restoring (d*a) (d+a) h (position e) -
      1 / speed e) e

/-- Signed difference of the right and left speeds is strictly negative at the
    first turning level, on both the upper and lower arcs. -/
private theorem energyArms_turn_difference
    {d a h c L R : ℝ} {positive : Bool}
    (hd : 0 < d) (ha : 0 < a) (hc : c ≤ 2) (hB : c*h ≤ 1+d*a)
    (hL : 0 < L) (hR : 0 < R)
    (l : EnergyArm d a h c L false positive) (r : EnergyArm d a h c R true positive)
    (hsection : l.speed 0 = r.speed 0) :
    r.speed (min L R) < l.speed (min L R) := by
  let M := min L R
  let D (e : ℝ) := r.speed e - l.speed e
  let coeff (e : ℝ) := 1 / (r.speed e*l.speed e)
  let K (z : ℝ) := gain c (d*a) h z / restoring (d*a) (d+a) h z
  let forcing (e : ℝ) := K (r.position e) - K (l.position e)
  have hM : 0 < M := lt_min hL hR
  have hML : M ≤ L := min_le_left _ _
  have hMR : M ≤ R := min_le_right _ _
  have hD0 : D 0 = 0 := sub_eq_zero.mpr hsection.symm
  have hDc : ContinuousOn D (Icc 0 M) :=
    (r.continuousSpeed.mono (Icc_subset_Icc_right hMR)).sub
    (l.continuousSpeed.mono (Icc_subset_Icc_right hML))
  have hprod (e : ℝ) (he : e ∈ Ico 0 M) : 0 < r.speed e*l.speed e := by
    have hl := l.signSpeed e ⟨he.1, he.2.trans_le hML⟩
    have hr := r.signSpeed e ⟨he.1, he.2.trans_le hMR⟩
    cases positive <;> simp_all only [Bool.false_eq_true, ↓reduceIte]
    · exact mul_pos_of_neg_of_neg hr hl
    · exact mul_pos hr hl
  have hforce (e : ℝ) (he : e ∈ Ioo 0 M) : forcing e < 0 := by
    have hel : e ∈ Ioo 0 L := ⟨he.1, he.2.trans_le hML⟩
    have her : e ∈ Ioo 0 R := ⟨he.1, he.2.trans_le hMR⟩
    have hil : l.position e < h := l.flank e hel
    have hjr : h < r.position e := r.flank e her
    have hs := equalPotential_gainRatio (l.position_pos e hel) hil hjr hd ha hc hB
      ((l.energy e hel).trans (r.energy e her).symm)
    exact sub_neg.mpr hs
  have hD (e : ℝ) (he : e ∈ Ioo 0 M) :
      HasDerivAt D (forcing e + coeff e*D e) e := by
    have hel : e ∈ Ioo 0 L := ⟨he.1, he.2.trans_le hML⟩
    have her : e ∈ Ioo 0 R := ⟨he.1, he.2.trans_le hMR⟩
    convert (r.ode e her).sub (l.ode e hel) using 1
    dsimp [forcing, coeff, D, K]
    have hp := hprod e ⟨he.1.le, he.2⟩
    obtain ⟨hr, hl⟩ := mul_ne_zero_iff.mp hp.ne'
    field_simp [hr,hl]; ring
  have hneg (x : ℝ) (hx : x ∈ Ioo 0 M) : D x < 0 := by
    have hCL := l.continuousSpeed.mono (Icc_subset_Icc_right (hx.2.le.trans hML))
    have hCR := r.continuousSpeed.mono (Icc_subset_Icc_right (hx.2.le.trans hMR))
    have hC : ContinuousOn coeff (Icc 0 x) := by
      unfold coeff
      exact continuousOn_const.div (hCR.mul hCL)
        (fun z hz => (hprod z ⟨hz.1, hz.2.trans_lt hx.2⟩).ne')
    apply negativeDifference_of_continuous hx.1
      (hDc.mono (Icc_subset_Icc_right hx.2.le)) hC hD0
    · intro e he
      exact hD e ⟨he.1, he.2.trans hx.2⟩
    · intro e he
      exact hforce e ⟨he.1, he.2.trans hx.2⟩
  have hD' (e : ℝ) (he : e ∈ Ioo 0 M) : deriv D e < 0 := by
    rw [(hD e he).deriv]
    exact add_neg (hforce e he) (mul_neg_of_pos_of_neg
      (one_div_pos.mpr (hprod e ⟨he.1.le,he.2⟩)) (hneg e he))
  let x := M/2
  have hx : x ∈ Ioo 0 M := ⟨by dsimp [x]; linarith, by dsimp [x]; linarith⟩
  have hanti : StrictAntiOn D (Icc x M) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc x M)
      (hDc.mono (Icc_subset_Icc_left hx.1.le))
    intro e he
    rw [interior_Icc] at he
    exact hD' e ⟨hx.1.trans he.1,he.2⟩
  have hlt := hanti (show x ∈ Icc x M from ⟨le_rfl,hx.2.le⟩)
    (show M ∈ Icc x M from ⟨hx.2.le,le_rfl⟩) hx.2
  exact sub_neg.mp (hlt.trans (hneg x hx))

theorem positiveArms_turnOrder
    {d a h c L R : ℝ} (hd : 0 < d) (ha : 0 < a) (hc : c ≤ 2)
    (hB : c*h ≤ 1+d*a) (hL : 0 < L) (hR : 0 < R)
    (l : EnergyArm d a h c L false true) (r : EnergyArm d a h c R true true)
    (hsection : l.speed 0 = r.speed 0) : R < L := by
  have hp := energyArms_turn_difference hd ha hc hB hL hR l r hsection
  by_contra! hn
  rcases lt_or_eq_of_le hn with hlt|heq
  · rw [min_eq_left hlt.le,l.turning] at hp
    exact (not_lt_of_ge (r.signSpeed L ⟨hL.le,hlt⟩).le) hp
  · rw [min_eq_left heq.le,l.turning,heq,r.turning] at hp
    exact (lt_irrefl _ hp)

theorem negativeArms_turnOrder
    {d a h c L R : ℝ} (hd : 0 < d) (ha : 0 < a) (hc : c ≤ 2)
    (hB : c*h ≤ 1+d*a) (hL : 0 < L) (hR : 0 < R)
    (l : EnergyArm d a h c L false false) (r : EnergyArm d a h c R true false)
    (hsection : l.speed 0 = r.speed 0) : L < R := by
  have hp := energyArms_turn_difference hd ha hc hB hL hR l r hsection
  by_contra! hn
  rcases lt_or_eq_of_le hn with hlt|heq
  · rw [min_eq_right hlt.le,r.turning] at hp
    exact (not_lt_of_ge (l.signSpeed R ⟨hR.le,hlt⟩).le) hp
  · rw [min_eq_right heq.le,r.turning,heq,l.turning] at hp
    exact (lt_irrefl _ hp)

/-- Analytic part of Proposition 4.4. Positive arcs force the right turning
    energy to be smaller; negative arcs force the opposite. -/
theorem no_sharedTurningEnergyArms
    {d a h c L R : ℝ} (hd : 0 < d) (ha : 0 < a) (hc : c ≤ 2)
    (hB : c*h ≤ 1+d*a) (hL : 0 < L) (hR : 0 < R)
    (lpos : EnergyArm d a h c L false true) (rpos : EnergyArm d a h c R true true)
    (lneg : EnergyArm d a h c L false false) (rneg : EnergyArm d a h c R true false)
    (hpos : lpos.speed 0 = rpos.speed 0) (hneg : lneg.speed 0 = rneg.speed 0) :
    False := by
  exact lt_asymm (positiveArms_turnOrder hd ha hc hB hL hR lpos rpos hpos)
    (negativeArms_turnOrder hd ha hc hB hL hR lneg rneg hneg)

/-- Lemma 4.5 with actual existence, at any chosen positive energy gain. -/
theorem equalEnergy_gainRatio_exists {d a h c e : ℝ}
    (hd : 0 < d) (ha : 0 < a) (hh : 0 < h) (hc : c ≤ 2)
    (hB : c*h ≤ 1+d*a) (he : 0 < e) :
    ∃ i j : ℝ, 0 < i ∧ i < h ∧ h < j ∧
      potential (d*a) (d+a) h i = potential (d*a) (d+a) h h + e ∧
      potential (d*a) (d+a) h j = potential (d*a) (d+a) h h + e ∧
      gain c (d*a) h j / restoring (d*a) (d+a) h j <
        gain c (d*a) h i / restoring (d*a) (d+a) h i := by
  obtain ⟨⟨i, ⟨hi,hih,hiE⟩, _⟩, ⟨j, ⟨hhj,hjE⟩, _⟩⟩ :=
    eqLevel_existsUnique (mul_pos hd ha) (add_pos hd ha) hh he
  exact ⟨i, j, hi, hih, hhj, hiE, hjE,
    equalPotential_gainRatio hi hih hhj hd ha hc hB (hiE.trans hjE.symm)⟩

end Perko.Geometry
