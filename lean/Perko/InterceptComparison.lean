import Perko.AxisTransport

/-! Same-endpoint comparison in Lemma 5.20. This module deals with one
positive-base pair of arches; no extension of either profile past the
heights reached by that arch is needed. -/

namespace Perko.ArcComparison

open Filter Set
open scoped Topology ContDiff

/-- A scalar linear equation with strictly positive inhomogeneity
cannot start and finish at zero on a finite regular arc. -/
theorem no_two_endpoints_of_strict_source {w a f : ℝ → ℝ} {l u : ℝ}
    (hlu : l < u) (hW : ContinuousOn w (Icc l u)) (hWl : w l = 0) (hWu : w u = 0)
    (hA : ContinuousOn a (Icc l u))
    (hD : ∀ x ∈ Ioo l u, HasDerivAt w (a x*w x+f x) x)
    (hF : ∀ x ∈ Ioo l u, 0 < f x) : False := by
  have hbc := ((isCompact_Icc : IsCompact (Icc l u)).image_of_continuousOn hA.abs).bddAbove
  obtain ⟨C,hC⟩ := hbc
  have ha (x : ℝ) (hx : x ∈ Ioo l u) : -C ≤ a x ∧ a x ≤ C := by
    have h := hC ⟨x,Ioo_subset_Icc_self hx,rfl⟩
    exact abs_le.mp h
  have hExp (k x : ℝ) : HasDerivAt (fun v : ℝ => Real.exp (k*v)) (k*Real.exp (k*x)) x := by
    have h := ((hasDerivAt_id x).const_mul k).exp
    convert h using 1
    all_goals first | rfl | (simp only [id_eq,mul_one,mul_comm])
  let wNeg (x : ℝ) := -(Real.exp (-C*x)*w x)
  have hwNegDer (x : ℝ) (hx : x ∈ Ioo l u) :
      HasDerivAt wNeg (-Real.exp (-C*x)*((a x-C)*w x+f x)) x := by
    have h := ((hExp (-C) x).mul (hD x hx)).neg
    convert h using 1
    all_goals first | rfl | ring
  have hwNegCont : ContinuousOn wNeg (Icc l u) :=
    ((by fun_prop : ContinuousOn (fun x : ℝ => Real.exp (-C*x)) (Icc l u)).mul hW).neg
  have hwNonneg : ∀ x ∈ Icc l u, 0 ≤ w x := by
    intro x hx
    have hsub : Icc l x ⊆ Icc l u := fun _ hy => ⟨hy.1,hy.2.trans hx.2⟩
    have hwneg := nonpos_of_deriv_nonpos_on_pos hx.1 (hwNegCont.mono hsub)
      (by simp [wNeg,hWl]) (fun y hy hpos => by
        have hy' : y ∈ Ioo l u := ⟨hy.1,hy.2.trans_le hx.2⟩
        have hwn : w y < 0 := neg_of_mul_neg_right (neg_pos.mp hpos) (Real.exp_nonneg _)
        rw [(hwNegDer y hy').deriv]
        exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Real.exp_nonneg _))
          (add_nonneg (mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (ha y hy').2) hwn.le) (hF y hy').le))
      (fun y hy => (hwNegDer y ⟨hy.1,hy.2.trans_le hx.2⟩).differentiableAt.differentiableWithinAt)
    exact nonneg_of_mul_nonneg_right (neg_nonpos.mp hwneg) (Real.exp_pos _)
  let wPos (x : ℝ) := Real.exp (C*x)*w x
  have hwPosDer (x : ℝ) (hx : x ∈ Ioo l u) :
      HasDerivAt wPos (Real.exp (C*x)*((a x+C)*w x+f x)) x := by
    convert (hExp C x).mul (hD x hx) using 1
    all_goals first | rfl | ring
  have hwPosCont : ContinuousOn wPos (Icc l u) :=
    (by fun_prop : ContinuousOn (fun x : ℝ => Real.exp (C*x)) (Icc l u)).mul hW
  have hm : StrictMonoOn wPos (Icc l u) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc l u) hwPosCont
    intro x hx
    rw [interior_Icc] at hx
    rw [(hwPosDer x hx).deriv]
    exact mul_pos (Real.exp_pos _) (add_pos_of_nonneg_of_pos
      (mul_nonneg (by linarith only [(ha x hx).1]) (hwNonneg x (Ioo_subset_Icc_self hx))) (hF x hx))
  have hfin := hm ⟨le_rfl,hlu.le⟩ ⟨hlu.le,le_rfl⟩ hlu
  simp [wPos,hWl,hWu] at hfin

/-- Actual slope equals fitted slope at some height strictly above the
base and strictly below the top. This is the crossing used in (5.24). -/
theorem slope_cross_of_same_endpoints {za zp phi slope : ℝ → ℝ}
    {a b t lam K : ℝ}
    (hab : a < b) (ht : 0 < t)
    (hca : ContinuousOn za (Icc a b)) (hcp : ContinuousOn zp (Icc a b))
    (ha : za a = 0 ∧ zp a = 0) (hb : za b = 0 ∧ zp b = 0)
    (hInt : ∀ y ∈ Ioo a b, za y ∈ Ioc 0 t)
    (hφ0 : phi 0 = 0)
    (hφ : ContinuousOn phi (Icc 0 t))
    (hφd : ∀ h ∈ Ioo 0 t, HasDerivAt phi (slope h) h)
    (hsc : ContinuousOn slope (Ioo 0 t))
    (hDa : ∀ y ∈ Ioo a b, HasDerivAt za (phi (za y)-y) y)
    (hDp : ∀ y ∈ Ioo a b,
      HasDerivAt zp (lam*zp y+K*(zp y)^2/2-y) y) :
    ∃ h ∈ Ioo 0 t, slope h=lam+K*h := by
  by_contra! hn
  let δ (z : ℝ) := phi z-(lam*z+K*z^2/2)
  let ds (z : ℝ) := slope z-(lam+K*z)
  have hds0 (z : ℝ) (hz : z ∈ Ioo 0 t) : ds z ≠ 0 := sub_ne_zero.mpr (hn z hz)
  have hdsCont : ContinuousOn ds (Ioo 0 t) := hsc.sub (by fun_prop)
  have hDS (z : ℝ) (hz : z ∈ Ioo 0 t) : HasDerivAt δ (ds z) z := by
    have hd := ((hasDerivAt_id z).const_mul lam).add
      (((hasDerivAt_id z).pow 2).const_mul K |>.div_const 2)
    convert (hφd z hz).sub hd using 1
    all_goals first | rfl | (simp only [id_eq,Nat.reduceSub,Nat.cast_ofNat,pow_one]; ring)
  have hδ0 : δ 0 = 0 := by simp [δ,hφ0]
  have hδc : ContinuousOn δ (Icc 0 t) := hφ.sub (by fun_prop)
  let w (y : ℝ) := za y-zp y
  let coeff (y : ℝ) := lam+K*(za y+zp y)/2
  have hW (y : ℝ) (hy : y ∈ Ioo a b) :
      HasDerivAt w (coeff y*w y+δ (za y)) y := by
    convert (hDa y hy).sub (hDp y hy) using 1
    all_goals first | rfl | (unfold w coeff δ; ring)
  have hwc : ContinuousOn w (Icc a b) := hca.sub hcp
  have hac : ContinuousOn coeff (Icc a b) :=
    continuousOn_const.add ((continuousOn_const.mul (hca.add hcp)).div_const 2)
  have hWa : w a = 0 := by simp [w,ha]
  have hWb : w b = 0 := by simp [w,hb]
  have hsign :
      (∀ x ∈ Ioo 0 t, 0 < ds x) ∨ (∀ x ∈ Ioo 0 t, ds x < 0) := by
    let c := t/2
    have hc : c ∈ Ioo (0:ℝ) t := ⟨by dsimp [c]; linarith,by dsimp [c]; linarith⟩
    have hnPair {x y : ℝ} (hx : x ∈ Ioo 0 t) (hy : y ∈ Ioo 0 t)
        (hdx : ds x < 0) (hdy : 0 < ds y) : False := by
      rcases le_total x y with h | h
      · have hsub : Icc x y ⊆ Ioo 0 t := fun _ hu => ⟨hx.1.trans_le hu.1,hu.2.trans_lt hy.2⟩
        obtain ⟨z,hz,hfz⟩ := intermediate_value_Icc h (hdsCont.mono hsub)
          (show (0:ℝ) ∈ Icc (ds x) (ds y) from ⟨hdx.le,hdy.le⟩)
        exact hds0 z (hsub hz) hfz
      · have hsub : Icc y x ⊆ Ioo 0 t := fun _ hu => ⟨hy.1.trans_le hu.1,hu.2.trans_lt hx.2⟩
        obtain ⟨z,hz,hfz⟩ := intermediate_value_Icc' h (hdsCont.mono hsub)
          (show (0:ℝ) ∈ Icc (ds x) (ds y) from ⟨hdx.le,hdy.le⟩)
        exact hds0 z (hsub hz) hfz
    rcases lt_or_gt_of_ne (hds0 c hc) with h | h
    · exact Or.inr (fun x hx => lt_of_le_of_ne
        (le_of_not_gt (hnPair hc hx h)) (hds0 x hx))
    · exact Or.inl (fun x hx => lt_of_le_of_ne
        (le_of_not_gt (fun hn' => hnPair hx hc hn' h)) (hds0 x hx).symm)
  rcases hsign with hpos | hneg
  · apply no_two_endpoints_of_strict_source hab hwc hWa hWb hac hW
    intro y hy
    have h := hInt y hy
    have hsub : Icc 0 (za y) ⊆ Icc 0 t := Icc_subset_Icc_right h.2
    have hm : StrictMonoOn δ (Icc 0 (za y)) := by
      apply strictMonoOn_of_deriv_pos (convex_Icc 0 _) (hδc.mono hsub)
      intro x hx
      rw [interior_Icc] at hx
      have hx' : x ∈ Ioo 0 t := ⟨hx.1,hx.2.trans_le h.2⟩
      rw [(hDS x hx').deriv]
      exact hpos x hx'
    have hh := hm ⟨le_rfl,h.1.le⟩ ⟨h.1.le,le_rfl⟩ h.1
    simpa only [hδ0] using hh
  · apply no_two_endpoints_of_strict_source (w := fun y => -w y) (a := coeff)
      (f := fun y => -δ (za y)) hab hwc.neg (by simp [hWa]) (by simp [hWb]) hac
    · intro y hy
      convert (hW y hy).neg using 1
      all_goals first | rfl | ring
    · intro y hy
      have h := hInt y hy
      have hsub : Icc 0 (za y) ⊆ Icc 0 t := Icc_subset_Icc_right h.2
      have hm : StrictAntiOn δ (Icc 0 (za y)) := by
        apply strictAntiOn_of_deriv_neg (convex_Icc 0 _) (hδc.mono hsub)
        intro x hx
        rw [interior_Icc] at hx
        have hx' : x ∈ Ioo 0 t := ⟨hx.1,hx.2.trans_le h.2⟩
        rw [(hDS x hx').deriv]
        exact hneg x hx'
      have hh := hm ⟨le_rfl,h.1.le⟩ ⟨h.1.le,le_rfl⟩ h.1
      rw [hδ0] at hh
      exact neg_pos.mpr hh


/-- The affine comparison used before Lemma 6.3. When the actual
midpoint is to the right of the affine-model midpoint, the difference
of ordinates m is positive, and the actual slope must exceed a
somewhere below its top. -/
theorem affine_midpoint_forces_slope {za zp phi slope : ℝ → ℝ}
    {lo hi t m a : ℝ}
    (hlo : lo < hi) (ht : 0 < t) (hm : 0 < m)
    (hca : ContinuousOn za (Icc lo hi)) (hcp : ContinuousOn zp (Icc lo hi))
    (hends : za lo=zp lo ∧ za hi=zp hi)
    (hInt : ∀ y ∈ Ioo lo hi, za y ∈ Ioc 0 t)
    (hφ0 : phi 0=0) (hφ : ContinuousOn phi (Icc 0 t))
    (hφd : ∀ z ∈ Ioo 0 t, HasDerivAt phi (slope z) z)
    (hDa : ∀ y ∈ Ioo lo hi, HasDerivAt za (phi (za y)-y) y)
    (hDp : ∀ y ∈ Ioo lo hi, HasDerivAt zp (a*zp y-y+m) y) :
    ∃ z ∈ Ioo 0 t, a < slope z := by
  by_contra! hle
  let e (z : ℝ) := phi z-a*z
  have hE (z : ℝ) (hz : z ∈ Ioo 0 t) :
      HasDerivAt e (slope z-a) z := by
    have ha : HasDerivAt (fun y : ℝ => a*y) a z := by
      simpa only [id_eq,mul_one] using (hasDerivAt_id z).const_mul a
    exact (hφd z hz).sub ha
  have hEc : ContinuousOn e (Icc 0 t) := hφ.sub (by fun_prop)
  have hEn : ∀ z ∈ Icc 0 t, e z ≤ 0 := by
    have hA : AntitoneOn e (Icc 0 t) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc 0 t) hEc
      · intro z hz
        rw [interior_Icc] at hz
        exact (hE z hz).differentiableAt.differentiableWithinAt
      · intro z hz
        rw [interior_Icc] at hz
        rw [(hE z hz).deriv]
        exact sub_nonpos.mpr (hle z hz)
    intro z hz
    have h := hA ⟨le_rfl,ht.le⟩ hz hz.1
    simpa [e,hφ0] using h
  let w (y : ℝ) := zp y-za y
  have hW : ContinuousOn w (Icc lo hi) := hcp.sub hca
  apply no_two_endpoints_of_strict_source (w := w) (a := fun _ => a)
    (f := fun y => m-e (za y)) hlo hW (by simp [w,hends]) (by simp [w,hends]) continuousOn_const
  · intro y hy
    convert (hDp y hy).sub (hDa y hy) using 1
    unfold w e
    ring
  · intro y hy
    have h := hInt y hy
    exact sub_pos.mpr ((hEn _ ⟨h.1.le,h.2⟩).trans_lt hm)

/-- Conditional intercept transport: a strictly negative top limit, and
positive derivative at any interior zero, exclude nonnegative values
at positive bases (the scalar final step of Lemma 6.3). -/
theorem conditional_intercept_negative
    {b dB : ℝ → ℝ} {t bt : ℝ} (hTop : Tendsto b (𝓝[<] t) (𝓝 bt)) (hBt : bt < 0)
    (hd : ∀ h ∈ Ioo 0 t, HasDerivAt b (dB h) h)
    (hcross : ∀ h ∈ Ioo 0 t, b h=0 → 0 < dB h) :
    ∀ h ∈ Ioo 0 t, b h < 0 := by
  intro h hh
  by_contra! hB
  have hex : ∃ u ∈ Ioo h t, b u < 0 := by
    have he : ∀ᶠ u in 𝓝[<] t, u ∈ Ioo h t ∧ b u < 0 := by
      filter_upwards [Ioo_mem_nhdsLT hh.2,hTop (gt_mem_nhds hBt)] with u hu hm
      exact ⟨hu,hm⟩
    exact he.exists
  obtain ⟨u,hu,hBu⟩ := hex
  have hsub : Icc h u ⊆ Ioo 0 t := fun _ hx =>
    ⟨hh.1.trans_le hx.1,hx.2.trans_lt hu.2⟩
  have hc : ContinuousOn b (Icc h u) := fun x hx =>
    (hd x (hsub hx)).continuousAt.continuousWithinAt
  have hp := OAI.QuinticLienard.RealAnalysis.positive_of_deriv_pos_at_zero hu.1 hc
    (fun x hx => hd x (hsub hx)) hB (fun x hx => hcross x (hsub hx))
  exact hBu.not_gt hp


/-- A slope pole toward minus infinity makes the error strictly positive
at small positive bases if the fitted slope has a finite limit. -/
theorem eventual_positive_error_of_pole {k lam : ℝ → ℝ} {L : ℝ}
    (hk : Tendsto k (𝓝[>] (0:ℝ)) atBot) (hl : Tendsto lam (𝓝[>] (0:ℝ)) (𝓝 L)) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), 0 < lam h-k h := by
  have hp : L-1 < L := by linarith
  filter_upwards [hk (eventually_lt_atBot (L-1)),hl (lt_mem_nhds hp)] with h hK hL
  exact sub_pos.mpr (hK.trans hL)

/-- A negative square-root cusp in the actual slope dominates an
order-h departure of the fitted slope from the same axis intercept. -/
theorem eventual_positive_error_of_sqrt {k lam : ℝ → ℝ} {L c D E : ℝ}
    (hc : 0 < c)
    (hL : ∀ᶠ h in 𝓝[>] (0:ℝ), |lam h-L| ≤ D*h)
    (hK : ∀ᶠ h in 𝓝[>] (0:ℝ), |k h-L+c*Real.sqrt h| ≤ E*h) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), 0 < lam h-k h := by
  let B := |D+E|+1
  have hB : 0 < B := by dsimp [B]; positivity
  have hBE : D+E ≤ B := by
    dsimp [B]
    linarith [le_abs_self (D+E)]
  have hsmall : ∀ᶠ h in 𝓝[>] (0:ℝ), Real.sqrt h < c/B := by
    have ht : Tendsto Real.sqrt (𝓝[>] (0:ℝ)) (𝓝 0) := by
      simpa only [Real.sqrt_zero] using
        ((Real.continuous_sqrt.continuousAt (x := (0:ℝ))).tendsto.mono_left nhdsWithin_le_nhds)
    exact ht (gt_mem_nhds (div_pos hc hB))
  filter_upwards [hL,hK,hsmall,self_mem_nhdsWithin] with h hl hk hs hp
  have hp0 : 0 < h := hp
  have hroot : 0 < Real.sqrt h := Real.sqrt_pos.mpr hp0
  have haux : (D+E)*Real.sqrt h < c := by
    exact (mul_le_mul_of_nonneg_right hBE hroot.le).trans_lt (by simpa only [mul_comm] using (lt_div_iff₀ hB).mp hs)
  have hstrict := mul_pos (sub_pos.mpr haux) hroot
  have hsq := Real.sq_sqrt hp0.le
  linarith only [(abs_le.mp hl).1,(abs_le.mp hk).2,show c*Real.sqrt h>(D+E)*h by
    calc
      c*Real.sqrt h > (D+E)*Real.sqrt h*Real.sqrt h := by linarith only [hstrict]
      _ = (D+E)*h := by rw [mul_assoc,← pow_two,hsq]]


end Perko.ArcComparison
