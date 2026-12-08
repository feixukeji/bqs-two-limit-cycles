import Perko.ArcComparison

/-! Paired-width comparison from §3.2. The argument avoids asymptotic
expansions at the two turning points. -/

namespace Perko.OneRoot.ZhangRE

open Set Filter
open scoped Topology

/-- Differing paired widths satisfy a first-order comparison. The
difference of the two ratios decreases on the initial paired interval,
while on the terminal interval the two ratios have opposite signs. -/
theorem paired_width_order
    {D hR hL δR δL : ℝ → ℝ} {c r : ℝ} (hc : 0 < c) (hcr : c < r)
    (hcD : ContinuousOn D (Icc 0 r)) (hD0 : D 0 = 0) (hDr : D r = 0)
    (hDer : ∀ s ∈ Ioo 0 r, HasDerivAt D (hR s/δR s-hL s/δL s) s)
    (hδ : ∀ s ∈ Ioo 0 r, 0 < δR s ∧ 0 < δL s)
    (hδle : ∀ s ∈ Ioo 0 r, D s ≤ 0 → δR s ≤ δL s)
    (hδeq : ∀ s ∈ Ioo 0 r, D s = 0 → δR s = δL s)
    (hLpos : ∀ s ∈ Ioo 0 r, 0 < hL s)
    (hRneg : ∀ s ∈ Ioo c r, hR s < 0)
    (hAnti : StrictAntiOn (fun s => hR s-hL s) (Icc 0 c)) :
    (∀ s ∈ Icc 0 r, 0 ≤ D s) ∧ ∀ s ∈ Ico c r, 0 < D s := by
  have hr := hc.trans hcr
  have hsub : Icc c r ⊆ Icc (0:ℝ) r := Icc_subset_Icc_left hc.le
  have hEnd : StrictAntiOn D (Icc c r) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc c r) (hcD.mono hsub)
    intro s hs
    rw [interior_Icc] at hs
    have hs' : s ∈ Ioo 0 r := ⟨hc.trans hs.1,hs.2⟩
    rw [(hDer s hs').deriv]
    exact sub_neg.mpr ((div_neg_of_neg_of_pos (hRneg s hs) (hδ s hs').1).trans
      (div_pos (hLpos s hs') (hδ s hs').2))
  have hPos (s : ℝ) (hs : s ∈ Ico c r) : 0 < D s := by
    have h := hEnd (Ico_subset_Icc_self hs) ⟨hcr.le,le_rfl⟩ hs.2
    rwa [hDr] at h
  refine ⟨?_,hPos⟩
  intro s hs
  rcases hs.2.lt_or_eq with h | h
  · by_contra! hn
    have hs0 : 0 < s := by
      rcases eq_or_lt_of_le hs.1 with he|he
      · simp [←he,hD0] at hn
      · exact he
    have hsc : s<c := by
      by_contra! hh
      exact hn.not_gt (hPos s ⟨hh,h⟩)
    have hdif : hR s-hL s<0 := by
      by_contra! hp
      have hC : ContinuousOn (-D) (Icc 0 s) :=
        hcD.neg.mono (Icc_subset_Icc_right h.le)
      have h := ArcComparison.nonpos_of_deriv_nonpos_on_pos hs0.le hC (by simp [hD0])
        (fun u hu hNeg => by
          have hu' : u ∈ Ioo 0 r := ⟨hu.1,hu.2.trans h⟩
          have hDif := (hAnti (Ioo_subset_Icc_self ⟨hu.1,hu.2.trans hsc⟩)
            ⟨hs0.le,hsc.le⟩ hu.2).le
          have hd := (hDer u hu').neg
          rw [hd.deriv]
          apply neg_nonpos.mpr
          have hNeg' : D u<0 := neg_pos.mp hNeg
          have hLe := hδle u hu' hNeg'.le
          have hH : hL u ≤ hR u := by linarith only [hDif,hp]
          exact sub_nonneg.mpr
            ((div_le_div_of_nonneg_left (hLpos u hu').le (hδ u hu').1 hLe).trans
              (div_le_div_of_nonneg_right hH (hδ u hu').1.le)))
        (fun u hu => ((hDer u ⟨hu.1,hu.2.trans h⟩).neg).differentiableAt.differentiableWithinAt)
      exact hn.not_ge (neg_nonpos.mp h)
    let P (u : ℝ) := -D u
    let dP (u : ℝ) := -(hR u/δR u-hL u/δL u)
    have hPCont : ContinuousOn P (Icc s c) :=
      hcD.neg.mono (fun _ hh => ⟨hs0.le.trans hh.1,hh.2.trans hcr.le⟩)
    have hPD (u : ℝ) (hu : u ∈ Icc s c) : HasDerivAt P (dP u) u :=
      (hDer u ⟨hs0.trans_le hu.1,hu.2.trans_lt hcr⟩).neg
    have hPN (u : ℝ) (hu : u ∈ Icc s c) (hpu : P u = 0) : 0 < dP u := by
      have hu' : u ∈ Ioo 0 r := ⟨hs0.trans_le hu.1,hu.2.trans_lt hcr⟩
      have hEq := hδeq u hu' (neg_eq_zero.mp hpu)
      have hDR : hR u - hL u < 0 :=
        (hAnti.antitoneOn ⟨hs0.le,hsc.le⟩ ⟨hs0.le.trans hu.1,hu.2⟩ hu.1).trans_lt hdif
      unfold dP
      rw [hEq,←sub_div]
      exact neg_pos.mpr (div_neg_of_neg_of_pos hDR (hδ u hu').2)
    have h := OAI.QuinticLienard.RealAnalysis.positive_of_deriv_pos_at_zero hsc hPCont hPD (neg_nonneg.mpr hn.le) hPN
    exact (not_lt_of_ge (hPos c ⟨le_rfl,hcr⟩).le) (neg_pos.mp h)
  · rw [h,hDr]


/-- The ratio difference only has to decrease while the width
difference is negative. This version permits a nonnegative common
threshold for the two normalized ratio derivatives. -/
theorem paired_width_order_on_negative
    {D hR hL δR δL : ℝ → ℝ} {c r : ℝ} (hc : 0<c) (hcr : c<r)
    (hcD : ContinuousOn D (Icc 0 r)) (hD0 : D 0=0) (hDr : D r=0)
    (hDer : ∀ s ∈ Ioo 0 r, HasDerivAt D (hR s/δR s-hL s/δL s) s)
    (hδ : ∀ s ∈ Ioo 0 r, 0<δR s ∧ 0<δL s)
    (hδle : ∀ s ∈ Ioo 0 r, D s≤0 → δR s≤δL s)
    (hδeq : ∀ s ∈ Ioo 0 r, D s=0 → δR s=δL s)
    (hLpos : ∀ s ∈ Ioo 0 r, 0<hL s)
    (hRneg : ∀ s ∈ Ioo c r, hR s<0)
    (hDiffCont : ContinuousOn (fun s => hR s-hL s) (Icc 0 c))
    (hDiffDer : ∀ s ∈ Ioo 0 c, D s<0 →
      ∃ d<0, HasDerivAt (fun u => hR u-hL u) d s) :
    (∀ s ∈ Icc 0 r, 0≤D s) ∧ ∀ s ∈ Ico c r, 0<D s := by
  have hEnd : StrictAntiOn D (Icc c r) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc c r) (hcD.mono (Icc_subset_Icc_left hc.le))
    intro s hs
    rw [interior_Icc] at hs
    have hs' : s ∈ Ioo 0 r := ⟨hc.trans hs.1,hs.2⟩
    rw [(hDer s hs').deriv]
    exact sub_neg.mpr ((div_neg_of_neg_of_pos (hRneg s hs) (hδ s hs').1).trans
      (div_pos (hLpos s hs') (hδ s hs').2))
  have hPos (s : ℝ) (hs : s∈Ico c r) : 0<D s := by
    have h := hEnd (Ico_subset_Icc_self hs) ⟨hcr.le,le_rfl⟩ hs.2
    rwa [hDr] at h
  refine ⟨?_,hPos⟩
  intro s hs
  by_contra! hNeg
  have hsR : s<r := lt_of_le_of_ne hs.2 (by intro he; rw [he,hDr] at hNeg; exact (lt_irrefl _ hNeg))
  have hs0 : 0<s := lt_of_le_of_ne hs.1 (by intro he; rw [←he,hD0] at hNeg; exact (lt_irrefl _ hNeg))
  have hsc : s<c := by
    by_contra! h
    exact hNeg.not_gt (hPos s ⟨h,hsR⟩)
  have hCs : ContinuousOn D (Icc 0 s) := hcD.mono (Icc_subset_Icc_right hsR.le)
  have hCa : IsCompact (Icc 0 s ∩ D ⁻¹' {0}) :=
    (isCompact_Icc : IsCompact (Icc 0 s)).of_isClosed_subset
      (hCs.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) inter_subset_left
  obtain ⟨a,ha,haMax⟩ := hCa.exists_isGreatest ⟨0,⟨le_rfl,hs0.le⟩,hD0⟩
  have ha0 : D a=0 := ha.2
  have has : a<s := lt_of_le_of_ne ha.1.2 (by intro he; rw [he] at ha0; exact hNeg.ne ha0)
  have hLeft (u : ℝ) (hu : u∈Ioo a s) : D u<0 := by
    by_contra! h
    have hsub : Icc u s ⊆ Icc 0 s := Icc_subset_Icc_left (ha.1.1.trans hu.1.le)
    obtain ⟨x,hx,hx0⟩ := intermediate_value_Icc' hu.2.le (hCs.mono hsub)
      (show (0:ℝ)∈Icc (D s) (D u) from ⟨hNeg.le,h⟩)
    exact (not_lt_of_ge (haMax ⟨hsub hx,hx0⟩)) (hu.1.trans_le hx.1)
  have hDiffA : StrictAntiOn (fun v => hR v-hL v) (Icc a s) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc a s)
      (hDiffCont.mono (fun _ h => ⟨ha.1.1.trans h.1,h.2.trans hsc.le⟩))
    intro u hu
    rw [interior_Icc] at hu
    obtain ⟨d,hd,hD⟩ := hDiffDer u ⟨ha.1.1.trans_lt hu.1,hu.2.trans hsc⟩ (hLeft u hu)
    rwa [hD.deriv]
  have hDS : hR s-hL s<0 := by
    by_contra! hDiff
    have hM : MonotoneOn D (Icc a s) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc a s)
        (hCs.mono (Icc_subset_Icc_left ha.1.1))
      · intro u hu
        rw [interior_Icc] at hu
        exact (hDer u ⟨ha.1.1.trans_lt hu.1,hu.2.trans hsR⟩).differentiableAt.differentiableWithinAt
      · intro u hu
        rw [interior_Icc] at hu
        have hu' : u∈Ioo 0 r := ⟨ha.1.1.trans_lt hu.1,hu.2.trans hsR⟩
        rw [(hDer u hu').deriv]
        have h1 := hDiffA (Ioo_subset_Icc_self hu) ⟨has.le,le_rfl⟩ hu.2
        have h2 : hL u≤hR u := by linarith only [h1,hDiff]
        have hΔ := hδle u hu' (hLeft u hu).le
        exact sub_nonneg.mpr ((div_le_div_of_nonneg_left (hLpos u hu').le (hδ u hu').1 hΔ).trans
          (div_le_div_of_nonneg_right h2 (hδ u hu').1.le))
    have h := hM ⟨le_rfl,has.le⟩ ⟨has.le,le_rfl⟩ has.le
    rw [ha0] at h
    exact hNeg.not_ge h
  have hCc : ContinuousOn D (Icc s c) := hcD.mono (fun _ h => ⟨hs0.le.trans h.1,h.2.trans hcr.le⟩)
  have hDc := hPos c ⟨le_rfl,hcr⟩
  have hZero : (Icc s c ∩ D ⁻¹' {0}).Nonempty := by
    obtain ⟨x,hx,hx0⟩ := intermediate_value_Icc hsc.le hCc
      (show (0:ℝ)∈Icc (D s) (D c) from ⟨hNeg.le,hDc.le⟩)
    exact ⟨x,hx,hx0⟩
  have hCb : IsCompact (Icc s c ∩ D ⁻¹' {0}) :=
    (isCompact_Icc : IsCompact (Icc s c)).of_isClosed_subset
      (hCc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) inter_subset_left
  obtain ⟨b,hb,hbMin⟩ := hCb.exists_isLeast hZero
  have hb0 : D b=0 := hb.2
  have hsb : s<b := lt_of_le_of_ne hb.1.1 (by intro he; rw [←he] at hb0; exact hNeg.ne hb0)
  have hbc : b<c := lt_of_le_of_ne hb.1.2 (by intro he; rw [he] at hb0; exact hDc.ne' hb0)
  have hRight (u : ℝ) (hu : u∈Ioo s b) : D u<0 := by
    by_contra! h
    have hsub : Icc s u ⊆ Icc s c := Icc_subset_Icc_right (hu.2.trans hbc).le
    obtain ⟨x,hx,hx0⟩ := intermediate_value_Icc hu.1.le (hCc.mono hsub)
      (show (0:ℝ)∈Icc (D s) (D u) from ⟨hNeg.le,h⟩)
    exact (not_lt_of_ge (hbMin ⟨hsub hx,hx0⟩)) (hx.2.trans_lt hu.2)
  have hDiffB : StrictAntiOn (fun v => hR v-hL v) (Icc s b) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc s b)
      (hDiffCont.mono (fun _ h => ⟨hs0.le.trans h.1,h.2.trans hbc.le⟩))
    intro u hu
    rw [interior_Icc] at hu
    obtain ⟨d,hd,hD⟩ := hDiffDer u ⟨hs0.trans hu.1,hu.2.trans hbc⟩ (hRight u hu)
    rwa [hD.deriv]
  have hDB : hR b-hL b<0 :=
    (hDiffB ⟨le_rfl,hsb.le⟩ ⟨hsb.le,le_rfl⟩ hsb).trans hDS
  have hb' : b∈Ioo 0 r := ⟨hs0.trans hsb,hbc.trans hcr⟩
  have he := hδeq b hb' hb0
  have hDb : hR b/δR b-hL b/δL b<0 := by
    rw [he,←sub_div]
    exact div_neg_of_neg_of_pos hDB (hδ b hb').2
  have hD₀ : ∀ u ∈ Icc s b, -(D b) ≤ -(D u) := by
    intro u hu
    rw [hb0,neg_zero]
    apply neg_nonneg.mpr
    rcases hu.1.eq_or_lt with he|he
    · simpa [←he] using hNeg.le
    rcases hu.2.lt_or_eq with h|h
    · exact (hRight u ⟨he,h⟩).le
    · simp [h,hb0]
  have hDneg := OAI.QuinticLienard.RealAnalysis.deriv_nonpos_of_left_min hsb
    (hDer b hb').neg hD₀
  exact hDb.not_ge (neg_nonpos.mp hDneg)

end Perko.OneRoot.ZhangRE
