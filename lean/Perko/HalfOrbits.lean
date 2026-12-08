import Mathlib

/-! The scalar zero-count in §6.3 of Sun–Li–Xia.  The matching equation is
taken after multiplication by a positive integrating factor. No existence
or curvature assertion for the fitted quadratic family is assumed as an axiom. -/

namespace Perko.HalfOrbits

open Set Filter
open scoped Topology

private theorem negSlope_right {f : ℝ → ℝ} {d x y : ℝ}
    (h : HasDerivAt f d x) (hd : d < 0) (hxy : x < y) :
    ∃ z ∈ Ioo x y, f z < f x := by
  have hs : ∀ᶠ z in 𝓝[>] x, slope f x z < 0 :=
    (h.tendsto_slope.mono_left (nhdsGT_le_nhdsNE x)).eventually (gt_mem_nhds hd)
  have hl : ∀ᶠ z in 𝓝[>] x, x < z := self_mem_nhdsWithin
  have hu : ∀ᶠ z in 𝓝[>] x, z < y :=
    (gt_mem_nhds hxy).filter_mono nhdsWithin_le_nhds
  obtain ⟨z, hz, hzl, hzu⟩ := (hs.and (hl.and hu)).exists
  rw [slope_def_field] at hz
  exact ⟨z, ⟨hzl, hzu⟩, by
    rcases div_neg_iff.mp hz with h | h
    · exact (not_lt_of_ge (sub_nonneg.mpr hzl.le) h.2).elim
    · exact sub_neg.mp h.1⟩

private theorem negSlope_left {f : ℝ → ℝ} {d x y : ℝ}
    (h : HasDerivAt f d x) (hd : d < 0) (hyx : y < x) :
    ∃ z ∈ Ioo y x, f x < f z := by
  have hs : ∀ᶠ z in 𝓝[<] x, slope f x z < 0 :=
    (h.tendsto_slope.mono_left (nhdsLT_le_nhdsNE x)).eventually (gt_mem_nhds hd)
  have hu : ∀ᶠ z in 𝓝[<] x, z < x := self_mem_nhdsWithin
  have hl : ∀ᶠ z in 𝓝[<] x, y < z :=
    (lt_mem_nhds hyx).filter_mono nhdsWithin_le_nhds
  obtain ⟨z, hz, hzl, hzu⟩ := (hs.and (hl.and hu)).exists
  rw [slope_def_field] at hz
  exact ⟨z, ⟨hzl, hzu⟩, by
    rcases div_neg_iff.mp hz with h | h
    · exact sub_pos.mp h.1
    · exact (not_lt_of_ge (sub_nonpos.mpr hzu.le) h.2).elim⟩

/-- An interval cannot contain two zeros if all its zeros have negative derivative. -/
theorem strictDowncross_no_two {I : Set ℝ} (hI : OrdConnected I)
    {Q : ℝ → ℝ} (hQ : ContinuousOn Q I)
    (hc : ∀ x ∈ I, Q x = 0 → ∃ d < 0, HasDerivAt Q d x)
    {x y : ℝ} (hx : x ∈ I) (hy : y ∈ I) (hxy : x < y)
    (hqx : Q x = 0) (hqy : Q y = 0) : False := by
  obtain ⟨dx, hdx, hDx⟩ := hc x hx hqx
  obtain ⟨dy, hdy, hDy⟩ := hc y hy hqy
  obtain ⟨p, hp, hpQ⟩ := negSlope_right hDx hdx hxy
  obtain ⟨q, hq, hqQ⟩ := negSlope_left hDy hdy hp.2
  rw [hqx] at hpQ
  rw [hqy] at hqQ
  have hsub : Icc p q ⊆ I := fun _ hz =>
    hI.out hx hy ⟨hp.1.le.trans hz.1, hz.2.trans hq.2.le⟩
  have hcont := hQ.mono hsub
  have hex : (Icc p q ∩ Q ⁻¹' {0}).Nonempty := by
    obtain ⟨t, ht, hQt⟩ :=
      intermediate_value_Icc hq.1.le hcont (show (0 : ℝ) ∈ Icc (Q p) (Q q) from
        ⟨hpQ.le, hqQ.le⟩)
    exact ⟨t, ht, hQt⟩
  have hcompact : IsCompact (Icc p q ∩ Q ⁻¹' {0}) :=
    (isCompact_Icc : IsCompact (Icc p q)).of_isClosed_subset
      (hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) inter_subset_left
  obtain ⟨t, ht, hleast⟩ := hcompact.exists_isLeast hex
  have hQt : Q t = 0 := ht.2
  have hpt : p < t := lt_of_le_of_ne ht.1.1 (by
    intro h
    subst t
    exact hpQ.ne hQt)
  obtain ⟨dt, hdt, hDt⟩ := hc t (hsub ht.1) hQt
  obtain ⟨u, hu, huQ⟩ := negSlope_left hDt hdt hpt
  rw [hQt] at huQ
  have hsub' : Icc p u ⊆ Icc p q := fun _ hz =>
    ⟨hz.1, hz.2.trans (hu.2.le.trans ht.1.2)⟩
  obtain ⟨v, hv, hQv⟩ :=
    intermediate_value_Icc hu.1.le (hcont.mono hsub')
      (show (0 : ℝ) ∈ Icc (Q p) (Q u) from ⟨hpQ.le, huQ.le⟩)
  exact (not_lt_of_ge (hleast ⟨hsub' hv, hQv⟩)) (hv.2.trans_lt hu.2)

/-- Proposition 6.4, Step 4, after applying the integrating factor. -/
theorem matching_no_three {I : Set ℝ} (hI : OrdConnected I)
    {w Q β : ℝ → ℝ} (hQ : ContinuousOn Q I)
    (hcross : ∀ x ∈ I, Q x = 0 → ∃ d < 0, HasDerivAt Q d x)
    (hode : ∀ x ∈ I, HasDerivAt w (β x * Q x) x)
    (hβ : ∀ x ∈ I, 0 < β x)
    {x y z : ℝ} (hx : x ∈ I) (hy : y ∈ I) (hz : z ∈ I)
    (hxy : x < y) (hyz : y < z)
    (hwx : w x = 0) (hwy : w y = 0) (hwz : w z = 0) : False := by
  have hrolle {a b : ℝ} (ha : a ∈ I) (hb : b ∈ I)
      (hab : a < b) (hw : w a = w b) : ∃ c ∈ Ioo a b, Q c = 0 := by
    have hseg : Icc a b ⊆ I := hI.out ha hb
    obtain ⟨c, hc, hc'⟩ := exists_hasDerivAt_eq_zero hab
      (fun u hu => (hode u (hseg hu)).continuousAt.continuousWithinAt) hw
      (fun u hu => hode u (hseg (Ioo_subset_Icc_self hu)))
    exact ⟨c, hc, (mul_eq_zero.mp hc').resolve_left
      (hβ c (hseg (Ioo_subset_Icc_self hc))).ne'⟩
  obtain ⟨p, hp, hpQ⟩ := hrolle hx hy hxy (hwx.trans hwy.symm)
  obtain ⟨q, hq, hqQ⟩ := hrolle hy hz hyz (hwy.trans hwz.symm)
  exact strictDowncross_no_two hI hQ hcross
    (hI.out hx hy (Ioo_subset_Icc_self hp))
    (hI.out hy hz (Ioo_subset_Icc_self hq)) (hp.2.trans hq.1) hpQ hqQ

/-- Step 4 in the original variables of (5.22), on the open common interval.
The fitted-model inputs are the crossing condition and the scalar ODE. -/
theorem matching_ode_no_three {I : Set ℝ} (hI : OrdConnected I) (hOpen : IsOpen I)
    {D Q A B : ℝ → ℝ} (hA : ContinuousOn A I) (hQ : ContinuousOn Q I)
    (hcross : ∀ x ∈ I, Q x = 0 → ∃ d < 0, HasDerivAt Q d x)
    (hode : ∀ x ∈ I, HasDerivAt D (A x * D x + B x * Q x) x)
    (hB : ∀ x ∈ I, 0 < B x)
    {x y z : ℝ} (hx : x ∈ I) (hy : y ∈ I) (hz : z ∈ I)
    (hxy : x < y) (hyz : y < z)
    (hDx : D x = 0) (hDy : D y = 0) (hDz : D z = 0) : False := by
  let P (u : ℝ) := ∫ v in x..u, A v
  let w (u : ℝ) := Real.exp (-P u) * D u
  let β (u : ℝ) := Real.exp (-P u) * B u
  have hw (u : ℝ) (hu : u ∈ I) : HasDerivAt w (β u * Q u) u := by
    have hInt : uIcc x u ⊆ I := by
      rcases le_total x u with h | h
      · rw [uIcc_of_le h]
        exact hI.out hx hu
      · rw [uIcc_of_ge h]
        exact hI.out hu hx
    have hP : HasDerivAt P (A u) u :=
      intervalIntegral.integral_hasDerivAt_right (hA.mono hInt).intervalIntegrable
        (hA.stronglyMeasurableAtFilter hOpen u hu)
        (hA.continuousAt (hOpen.mem_nhds hu))
    convert (hP.neg.exp.mul (hode u hu)) using 1
    dsimp [β]
    ring
  have hβ (u : ℝ) (hu : u ∈ I) : 0 < β u := mul_pos (Real.exp_pos _) (hB u hu)
  exact matching_no_three hI hQ hcross hw hβ hx hy hz hxy hyz
    (by simp [w, hDx]) (by simp [w, hDy]) (by simp [w, hDz])

/-- At a stationary matching zero, the local second derivative is strictly
negative. The equation and all derivatives are local on the open interval. -/
theorem matching_ode_second_derivative {I : Set ℝ} (hOpen : IsOpen I)
    {D Q A B : ℝ → ℝ}
    (hode : ∀ x ∈ I, HasDerivAt D (A x * D x + B x * Q x) x)
    {x a b q : ℝ} (hx : x ∈ I) (hA : HasDerivAt A a x) (hB : HasDerivAt B b x)
    (hQ : HasDerivAt Q q x) (hDx : D x = 0) (hstationary : deriv D x = 0)
    (hBpos : 0 < B x) :
    HasDerivAt (deriv D) (B x * q) x := by
  have hD0 : A x * D x + B x * Q x = 0 := (hode x hx).deriv.symm.trans hstationary
  have hQ0 : Q x = 0 := by
    rw [hDx, mul_zero, zero_add] at hD0
    exact (mul_eq_zero.mp hD0).resolve_left hBpos.ne'
  have hD' : HasDerivAt D 0 x := hD0 ▸ hode x hx
  have h := (hA.mul hD').add (hB.mul hQ)
  have hh : HasDerivAt (fun u => A u * D u + B u * Q u) (B x * q) x := by
    convert h using 1
    simp [hDx, hQ0]
  exact hh.congr_of_eventuallyEq
    (Filter.Eventually.mono (hOpen.mem_nhds hx) fun y hy => (hode y hy).deriv)

/-- The signed comparison in Lemma 5.20. If the intercept is positive
and the fitting error is nonpositive, the actual slope is strictly above
the fitted slope at every higher level. -/
theorem positive_intercept_slope_gap {h u d lam κ kh ku : ℝ}
    (hh : 0 < h) (hhu : h < u)
    (hT : (kh - d) / h ≤ (ku - d) / u)
    (hb : 0 < lam - h * κ - d) (he : lam ≤ kh) :
    lam + κ * (u - h) < ku := by
  have hu := hh.trans hhu
  have hCross := (div_le_div_iff₀ hh hu).mp hT
  have hPositive := mul_pos hb (sub_pos.mpr hhu)
  have hError : 0 ≤ u * (kh - lam) := mul_nonneg hu.le (sub_nonneg.mpr he)
  have hGap : h * (ku - (lam + κ * (u - h))) > 0 := by nlinarith only [hCross, hPositive, hError]
  exact sub_pos.mp (pos_of_mul_pos_right hGap hh.le)

/-- The algebraic part of the return derivative sign test in §6. -/
theorem one_sub_returnDerivative (vPlus vMinus : ℝ)
    (hPlus : -1 < vPlus) (hMinus : vMinus < 1) :
    1 - ((1 - vPlus) * (1 + vMinus)) / ((1 + vPlus) * (1 - vMinus)) =
      2 * (vPlus - vMinus) / ((1 + vPlus) * (1 - vMinus)) := by
  have h1 : 1 + vPlus ≠ 0 := by linarith
  have h2 : 1 - vMinus ≠ 0 := by linarith
  field_simp
  ring

end Perko.HalfOrbits
