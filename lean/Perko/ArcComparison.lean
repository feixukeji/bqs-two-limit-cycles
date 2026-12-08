import Perko.FitTransport
import Perko.HalfOrbits

/-! Scalar sign comparison behind Lemma 5.14. The functions in
ComparisonData are evaluated along a fixed top; endpoints require
continuity, not a bound on the coefficient at the top. -/

namespace Perko.ArcComparison

open Set Filter
open scoped Topology

/-- A function starting nonpositive cannot become positive if its derivative
is nonpositive wherever its value is positive. The derivative need not exist
at either endpoint. -/
theorem nonpos_of_deriv_nonpos_on_pos {f : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hc : ContinuousOn f (Icc a b)) (ha : f a ≤ 0)
    (hd : ∀ x ∈ Ioo a b, 0 < f x → deriv f x ≤ 0)
    (hf : DifferentiableOn ℝ f (Ioo a b)) :
    f b ≤ 0 := by
  by_contra! hb
  have hz : (Icc a b ∩ f ⁻¹' {0}).Nonempty := by
    obtain ⟨z,hz,hfz⟩ := intermediate_value_Icc hab hc
      (show (0:ℝ) ∈ Icc (f a) (f b) from ⟨ha,hb.le⟩)
    exact ⟨z,hz,hfz⟩
  have hset : IsCompact (Icc a b ∩ f ⁻¹' {0}) :=
    (isCompact_Icc : IsCompact (Icc a b)).of_isClosed_subset
      (hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) inter_subset_left
  obtain ⟨z,hz,hgreatest⟩ := hset.exists_isGreatest hz
  have hzf : f z = 0 := hz.2
  have hzb : z < b := lt_of_le_of_ne hz.1.2 (by intro h; subst z; exact hb.ne' hzf)
  have hsub : Icc z b ⊆ Icc a b := fun _ hu => ⟨hz.1.1.trans hu.1,hu.2⟩
  have hp : ∀ x ∈ Ioo z b, 0 < f x := by
    intro x hx
    by_contra! hfx
    have hsub' : Icc x b ⊆ Icc a b := fun _ hu => ⟨hz.1.1.trans (hx.1.le.trans hu.1), hu.2⟩
    obtain ⟨u,hu,hfu⟩ := intermediate_value_Icc hx.2.le (hc.mono hsub')
      (show (0:ℝ) ∈ Icc (f x) (f b) from ⟨hfx,hb.le⟩)
    exact (not_lt_of_ge (hgreatest ⟨hsub' hu,hfu⟩)) (hx.1.trans_le hu.1)
  have hm : AntitoneOn f (Icc z b) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc z b) (hc.mono hsub)
    · intro x hx
      rw [interior_Icc] at hx
      have hxa : x ∈ Ioo a b := ⟨hz.1.1.trans_lt hx.1,hx.2⟩
      exact ((hf x hxa).differentiableAt (isOpen_Ioo.mem_nhds hxa)).differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      exact hd x ⟨hz.1.1.trans_lt hx.1,hx.2⟩ (hp x hx)
  have hle := hm ⟨le_rfl,hzb.le⟩ ⟨hzb.le,le_rfl⟩ hzb.le
  linarith only [hb,hzf,hle]

private theorem continuousOn_closed_subinterval {f : ℝ → ℝ} {r a b : ℝ}
    (hc : ContinuousOn f (Icc 0 r)) (ha : 0 ≤ a) (hb : b ≤ r) :
    ContinuousOn f (Icc a b) := hc.mono fun _ hx => ⟨ha.trans hx.1,hx.2.trans hb⟩

private theorem nonpos_of_force_nonpos {E a f : ℝ → ℝ} {r : ℝ}
    (hc : ContinuousOn E (Icc 0 r)) (h0 : E 0 = 0)
    (hE : ∀ x ∈ Ioo 0 r, HasDerivAt E (f x-a x*E x) x)
    (ha : ∀ x ∈ Ioo 0 r, 0 ≤ a x)
    {b : ℝ} (hb : b ∈ Icc 0 r) (hF : ∀ x ∈ Ioo 0 b, f x ≤ 0) :
    E b ≤ 0 := by
  apply nonpos_of_deriv_nonpos_on_pos hb.1 (continuousOn_closed_subinterval hc le_rfl hb.2) h0.le
  · intro x hx hEx
    have hmem : x ∈ Ioo 0 r := ⟨hx.1,hx.2.trans_le hb.2⟩
    rw [(hE x hmem).deriv]
    linarith only [hF x hx, mul_nonneg (ha x hmem) hEx.le]
  · intro x hx
    exact (hE x ⟨hx.1,hx.2.trans_le hb.2⟩).differentiableAt.differentiableWithinAt

private theorem nonpos_before_nonpos_endpoint {E a f : ℝ → ℝ} {r c : ℝ}
    (hc : 0 < c) (_hcr : c ≤ r)
    (hEc : ContinuousOn E (Icc 0 r))
    (hE : ∀ x ∈ Ioo 0 r, HasDerivAt E (f x-a x*E x) x)
    (ha : BddAbove (a '' Ioo c r))
    (hF : ∀ x ∈ Ioo c r, 0 ≤ f x) (hEr : E r ≤ 0) :
    ∀ x ∈ Icc c r, E x ≤ 0 := by
  obtain ⟨A,hA⟩ := ha
  intro x hx
  let w (u : ℝ) := Real.exp (A*(r-u))*E (r-u)
  have hw (u : ℝ) (hu : u ∈ Ioo 0 (r-x)) :
      HasDerivAt w (-(Real.exp (A*(r-u))*(f (r-u)+(A-a (r-u))*E (r-u)))) u := by
    have hm : r-u ∈ Ioo c r := ⟨by linarith [hx.1,hu.2], by linarith [hu.1]⟩
    have hI : r-u ∈ Ioo 0 r := ⟨hc.trans hm.1,hm.2⟩
    have ht : HasDerivAt (fun s : ℝ => r-s) (-1) u := by
      simpa only [id_eq] using (hasDerivAt_id u).const_sub r
    have h := ((ht.const_mul A).exp.mul ((hE (r-u) hI).comp u ht))
    convert h using 1
    · rfl
    · simp only [Function.comp_def]
      ring
  have hc0 : ContinuousOn (fun u : ℝ => r-u) (Icc 0 (r-x)) := by fun_prop
  have hwc : ContinuousOn w (Icc 0 (r-x)) := by
    refine (show ContinuousOn (fun u : ℝ => Real.exp (A*(r-u))) _ by fun_prop).mul
      (hEc.comp hc0 ?_)
    intro u hu
    constructor <;> linarith [hu.1,hu.2,hx.1]
  have hw0 : w 0 ≤ 0 := by
    simpa only [w,sub_zero] using mul_nonpos_of_nonneg_of_nonpos (Real.exp_nonneg (A*r)) hEr
  have hw' (u : ℝ) (hu : u ∈ Ioo 0 (r-x)) (hwu : 0 < w u) : deriv w u ≤ 0 := by
    have hm : r-u ∈ Ioo c r := ⟨by linarith [hx.1,hu.2], by linarith [hu.1]⟩
    have hEu : 0 < E (r-u) := pos_of_mul_pos_right hwu (Real.exp_nonneg _)
    have hAu : 0 ≤ A-a (r-u) := sub_nonneg.mpr (hA ⟨r-u,hm,rfl⟩)
    rw [(hw u hu).deriv]
    exact neg_nonpos.mpr (mul_nonneg (Real.exp_nonneg _) (add_nonneg (hF _ hm) (mul_nonneg hAu hEu.le)))
  have he := nonpos_of_deriv_nonpos_on_pos (sub_nonneg.mpr hx.2) hwc hw0 hw'
    (fun u hu => (hw u hu).differentiableAt.differentiableWithinAt)
  have hexact : r-(r-x)=x := by ring
  change Real.exp (A*(r-(r-x)))*E (r-(r-x)) ≤ 0 at he
  rw [hexact] at he
  exact nonpos_of_mul_nonpos_right he (Real.exp_pos _)

/-- Data along a single fixed top. The scalar ODEs are the differentiated
angle and slope equations; the values of Lgap at either end are fixed by
the common model and actual midpoint derivative. No global convexity or
large-width bound on the actual arc is imposed. -/
structure ComparisonData (r : ℝ) where
  E : ℝ → ℝ
  Z : ℝ → ℝ
  Lgap : ℝ → ℝ
  a : ℝ → ℝ
  b : ℝ → ℝ
  forcing : ℝ → ℝ
  Lrate : ℝ → ℝ
  Econt : ContinuousOn E (Icc 0 r)
  Zcont : ContinuousOn Z (Icc 0 r)
  Lcont : ContinuousOn Lgap (Icc 0 r)
  E0 : E 0 = 0
  L0 : Lgap 0 = 0
  Lr : Lgap r = 0
  apos : ∀ s ∈ Ioo 0 r, 0 ≤ a s
  bpos : ∀ s ∈ Ioo 0 r, 0 < b s
  Eder : ∀ s ∈ Ioo 0 r, HasDerivAt E (forcing s-a s*E s) s
  Zder : ∀ s ∈ Ioo 0 r, HasDerivAt Z (b s*E s) s
  Lder : ∀ s ∈ Ioo 0 r, HasDerivAt Lgap (Lrate s) s
  Lsign : ∀ s ∈ Ioo 0 r,
    (0 ≤ Lrate s ↔ Z r ≤ Z s) ∧ (0 < Lrate s ↔ Z r < Z s)

private theorem hasDerivAt_zero_of_constOn {f : ℝ → ℝ} {d x r c : ℝ}
    (hx : x ∈ Ioo 0 r) (hd : HasDerivAt f d x)
    (hf : ∀ y ∈ Ioo 0 r, f y = c) : d = 0 := by
  apply hd.unique
  exact (hasDerivAt_const x c).congr_of_eventuallyEq
    (Filter.Eventually.mono (isOpen_Ioo.mem_nhds hx) hf)

/-- Vanishing of the width-derivative difference excludes an error that
has one weak sign and is nonzero anywhere in the interior. -/
theorem force_zero_of_error_nonpos {r : ℝ}
    (hr : 0 < r) (c : ComparisonData r)
    (he : ∀ s ∈ Ioo 0 r, c.E s ≤ 0) :
    ∀ s ∈ Ioo 0 r, c.forcing s = 0 := by
  have hZmono : AntitoneOn c.Z (Icc 0 r) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 r) c.Zcont
    · intro s hs
      rw [interior_Icc] at hs
      exact (c.Zder s hs).differentiableAt.differentiableWithinAt
    · intro s hs
      rw [interior_Icc] at hs
      rw [(c.Zder s hs).deriv]
      exact mul_nonpos_of_nonneg_of_nonpos (c.bpos s hs).le (he s hs)
  have hLmono : MonotoneOn c.Lgap (Icc 0 r) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 r) c.Lcont
    · intro s hs
      rw [interior_Icc] at hs
      exact (c.Lder s hs).differentiableAt.differentiableWithinAt
    · intro s hs
      rw [interior_Icc] at hs
      rw [(c.Lder s hs).deriv]
      exact (c.Lsign s hs).1.mpr (hZmono (Ioo_subset_Icc_self hs) ⟨hr.le,le_rfl⟩ hs.2.le)
  have hL0 (s : ℝ) (hs : s ∈ Ioo 0 r) : c.Lgap s = 0 := by
    have h1 := hLmono ⟨le_rfl,hr.le⟩ (Ioo_subset_Icc_self hs) hs.1.le
    have h2 := hLmono (Ioo_subset_Icc_self hs) ⟨hr.le,le_rfl⟩ hs.2.le
    linarith only [h1,h2,c.L0,c.Lr]
  have hZ0 (s : ℝ) (hs : s ∈ Ioo 0 r) : c.Z s = c.Z r := by
    apply le_antisymm _ (hZmono (Ioo_subset_Icc_self hs) ⟨hr.le,le_rfl⟩ hs.2.le)
    by_contra! hlt
    have hd := hasDerivAt_zero_of_constOn hs (c.Lder s hs) hL0
    exact ((c.Lsign s hs).2.mpr hlt).ne' hd
  have hE0 (s : ℝ) (hs : s ∈ Ioo 0 r) : c.E s = 0 :=
    (mul_eq_zero.mp (hasDerivAt_zero_of_constOn hs (c.Zder s hs) hZ0)).resolve_left (c.bpos s hs).ne'
  intro s hs
  simpa [hE0 s hs] using hasDerivAt_zero_of_constOn hs (c.Eder s hs) hE0

/-- The same comparison with both signed differences reversed. -/
def ComparisonData.neg {r : ℝ} (c : ComparisonData r) : ComparisonData r where
  E := fun s => -c.E s
  Z := fun s => -c.Z s
  Lgap := fun s => -c.Lgap s
  a := c.a
  b := c.b
  forcing := fun s => -c.forcing s
  Lrate := fun s => -c.Lrate s
  Econt := c.Econt.neg
  Zcont := c.Zcont.neg
  Lcont := c.Lcont.neg
  E0 := by simp [c.E0]
  L0 := by simp [c.L0]
  Lr := by simp [c.Lr]
  apos := c.apos
  bpos := c.bpos
  Eder := by
    intro s hs
    convert (c.Eder s hs).neg using 1
    ring
  Zder := by
    intro s hs
    convert (c.Zder s hs).neg using 1
    ring
  Lder := fun s hs => (c.Lder s hs).neg
  Lsign := by
    intro s hs
    constructor
    · simpa only [neg_nonneg, neg_le_neg_iff, not_lt] using (not_congr (c.Lsign s hs).2)
    · simpa only [neg_pos, neg_lt_neg_iff, not_le] using (not_congr (c.Lsign s hs).1)

/-- A forcing of one weak sign must vanish everywhere; otherwise the
same terminal width and terminal values cannot coexist. -/
theorem force_zero_of_nonpos {r : ℝ}
    (hr : 0 < r) (c : ComparisonData r)
    (hF : ∀ s ∈ Ioo 0 r, c.forcing s ≤ 0) :
    ∀ s ∈ Ioo 0 r, c.forcing s = 0 := by
  apply force_zero_of_error_nonpos hr c
  intro s hs
  exact nonpos_of_force_nonpos c.Econt c.E0 c.Eder c.apos (Ioo_subset_Icc_self hs)
    (fun u hu => hF u ⟨hu.1,hu.2.trans hs.2⟩)

theorem force_zero_of_nonneg {r : ℝ}
    (hr : 0 < r) (c : ComparisonData r)
    (hF : ∀ s ∈ Ioo 0 r, 0 ≤ c.forcing s) :
    ∀ s ∈ Ioo 0 r, c.forcing s = 0 := by
  intro s hs
  exact neg_eq_zero.mp (force_zero_of_nonpos hr c.neg
    (fun u hu => neg_nonpos.mpr (hF u hu)) s hs)

/-- The endpoint sign of Lemma 5.14: with forcing first nonpositive and
then nonnegative, and nonzero somewhere, the final error is positive. -/
theorem error_endpoint_pos {r q : ℝ} (hq : 0 < q) (hqr : q < r)
    (c : ComparisonData r) (hab : BddAbove (c.a '' Ioo q r))
    (hF1 : ∀ s ∈ Ioo 0 q, c.forcing s ≤ 0)
    (hF2 : ∀ s ∈ Ioo q r, 0 ≤ c.forcing s)
    (hF : ∃ s ∈ Ioo 0 r, c.forcing s ≠ 0) :
    0 < c.E r := by
  by_contra! hEr
  have hEn : ∀ s ∈ Ioo 0 r, c.E s ≤ 0 := by
    intro s hs
    rcases le_total s q with h | h
    · exact nonpos_of_force_nonpos c.Econt c.E0 c.Eder c.apos (Ioo_subset_Icc_self hs)
        (fun u hu => hF1 u ⟨hu.1,hu.2.trans_le h⟩)
    · exact nonpos_before_nonpos_endpoint hq hqr.le c.Econt c.Eder hab hF2 hEr s ⟨h,hs.2.le⟩
  obtain ⟨s,hs,hn⟩ := hF
  exact hn (force_zero_of_error_nonpos (hq.trans hqr) c hEn s hs)

theorem error_endpoint_neg {r q : ℝ} (hq : 0 < q) (hqr : q < r)
    (c : ComparisonData r) (hab : BddAbove (c.a '' Ioo q r))
    (hF1 : ∀ s ∈ Ioo 0 q, 0 ≤ c.forcing s)
    (hF2 : ∀ s ∈ Ioo q r, c.forcing s ≤ 0)
    (hF : ∃ s ∈ Ioo 0 r, c.forcing s ≠ 0) :
    c.E r < 0 := by
  obtain ⟨s,hs,hn⟩ := hF
  exact neg_pos.mp (error_endpoint_pos hq hqr c.neg hab
    (fun u hu => neg_nonpos.mpr (hF1 u hu)) (fun u hu => neg_nonneg.mpr (hF2 u hu))
    ⟨s,hs,fun hn' => hn (neg_eq_zero.mp hn')⟩)


/-- Step 2 of Proposition 6.4. A positive fitted curvature on a left
arc forces a strictly positive final slope error, and lies strictly
below the curvature at the top. All slope hypotheses are local to the
heights of the selected arc. -/
theorem conditional_curvature_endpoint
    {r h t K : ℝ} (hr : 0 < r) (hK : 0 < K)
    (c : ComparisonData r) (height q dq fac : ℝ → ℝ)
    (hheight : ContinuousOn height (Icc 0 r))
    (hanti : StrictAntiOn height (Icc 0 r))
    (h0 : height 0 = t) (hR : height r = h)
    (hq : ∀ u ∈ Icc h t, HasDerivAt q (dq u) u)
    (hqpos : ∀ u ∈ Icc h t, 0 ≤ q u → 0 < dq u)
    (hfac : ∀ s ∈ Ioo 0 r, 0 < fac s)
    (hf : ∀ s ∈ Ioo 0 r, c.forcing s = fac s*(K-q (height s)))
    (hBound : ∀ s ∈ Ioo 0 r, BddAbove (c.a '' Ioo s r)) :
    0 < c.E r ∧ K < q t := by
  have hInt (s : ℝ) (hs : s ∈ Ioo 0 r) : height s ∈ Ioo h t := by
    have hl := hanti (Ioo_subset_Icc_self hs) ⟨hr.le,le_rfl⟩ hs.2
    have hu := hanti ⟨le_rfl,hr.le⟩ (Ioo_subset_Icc_self hs) hs.1
    exact ⟨hR ▸ hl,h0 ▸ hu⟩
  have hright {a b : ℝ} (ha : a ∈ Icc h t) (hb : b ∈ Icc h t)
      (hab : a < b) (haq : K ≤ q a) : K < q b := by
    have hsub : Icc a b ⊆ Icc h t := fun _ hu => ⟨ha.1.trans hu.1,hu.2.trans hb.2⟩
    have hd (u : ℝ) (hu : u ∈ Icc a b) :
        HasDerivAt (fun x => q x-K) (dq u) u := (hq u (hsub hu)).sub_const K
    have hc : ContinuousOn (fun x => q x-K) (Icc a b) := fun u hu =>
      (hd u hu).continuousAt.continuousWithinAt
    have hp := OAI.QuinticLienard.RealAnalysis.positive_of_deriv_pos_at_zero
      hab hc hd (sub_nonneg.mpr haq) (fun u hu hq0 => hqpos u (hsub hu) (by linarith))
    exact sub_pos.mp hp
  have hNontrivial : ∃ s ∈ Ioo 0 r, c.forcing s ≠ 0 := by
    by_contra! hAll
    let a := r/3
    let b := 2*r/3
    have ha : a ∈ Ioo 0 r := ⟨by dsimp [a]; linarith,by dsimp [a]; linarith⟩
    have hb : b ∈ Ioo 0 r := ⟨by dsimp [b]; linarith,by dsimp [b]; linarith⟩
    have hba := hanti (Ioo_subset_Icc_self ha) (Ioo_subset_Icc_self hb)
      (show a<b by dsimp [a,b]; linarith)
    have hv (s : ℝ) (hs : s ∈ Ioo 0 r) : q (height s) = K := by
      have hh := hAll s hs
      rw [hf s hs] at hh
      exact (sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left (hfac s hs).ne')).symm
    have hn := hright (Ioo_subset_Icc_self (hInt b hb)) (Ioo_subset_Icc_self (hInt a ha)) hba
      (by rw [hv b hb])
    exact hn.ne' (hv a ha)
  have existsPos : ∃ s ∈ Ioo 0 r, 0 < c.forcing s := by
    by_contra! hn
    obtain ⟨s,hs,hne⟩ := hNontrivial
    exact hne (force_zero_of_nonpos hr c hn s hs)
  have existsNeg : ∃ s ∈ Ioo 0 r, c.forcing s < 0 := by
    by_contra! hn
    obtain ⟨s,hs,hne⟩ := hNontrivial
    exact hne (force_zero_of_nonneg hr c hn s hs)
  obtain ⟨sp,hsp,hfp⟩ := existsPos
  obtain ⟨sn,hsn,hfn⟩ := existsNeg
  rw [hf sp hsp] at hfp
  rw [hf sn hsn] at hfn
  have hspq : q (height sp) < K := sub_pos.mp (pos_of_mul_pos_right hfp (hfac sp hsp).le)
  have hsnq : K < q (height sn) := sub_neg.mp (neg_of_mul_neg_right hfn (hfac sn hsn).le)
  have ho : height sp < height sn := by
    by_contra! hn
    rcases hn.lt_or_eq with hn | hn
    · exact (not_lt_of_ge hspq.le) (hright (Ioo_subset_Icc_self (hInt sn hsn))
        (Ioo_subset_Icc_self (hInt sp hsp)) hn hsnq.le)
    · rw [hn] at hsnq
      exact (not_lt_of_ge hspq.le) hsnq
  have hsub : Icc (height sp) (height sn) ⊆ Icc h t := fun _ hu =>
    ⟨(hInt sp hsp).1.le.trans hu.1,hu.2.trans (hInt sn hsn).2.le⟩
  obtain ⟨u,hu,huq⟩ := intermediate_value_Icc ho.le
    (fun x hx => (hq x (hsub hx)).continuousAt.continuousWithinAt)
    (show K ∈ Icc (q (height sp)) (q (height sn)) from ⟨hspq.le,hsnq.le⟩)
  have huI : u ∈ Ioo h t :=
    ⟨(hInt sp hsp).1.trans_le hu.1,hu.2.trans_lt (hInt sn hsn).2⟩
  have hRange := intermediate_value_Icc' hr.le hheight
  have hmem : u ∈ Icc (height r) (height 0) := by rw [hR,h0]; exact Ioo_subset_Icc_self huI
  obtain ⟨s,hs,hsH⟩ := hRange hmem
  have hs' : s ∈ Ioo 0 r := by
    constructor
    · apply lt_of_le_of_ne hs.1
      intro hn
      subst s
      rw [h0] at hsH
      exact huI.2.ne hsH.symm
    · apply lt_of_le_of_ne hs.2
      intro hn
      subst s
      rw [hR] at hsH
      exact huI.1.ne hsH
  refine ⟨error_endpoint_pos hs'.1 hs'.2 c (hBound s hs') ?_ ?_ hNontrivial,
      hright (Ioo_subset_Icc_self huI) ⟨huI.1.le.trans huI.2.le,le_rfl⟩ huI.2 huq.symm.le⟩
  · intro x hx
    have hx' : x ∈ Ioo 0 r := ⟨hx.1,hx.2.trans hs'.2⟩
    have hHeight := hanti (Ioo_subset_Icc_self hx') hs hx.2
    rw [hsH] at hHeight
    rw [hf x hx']
    exact mul_nonpos_of_nonneg_of_nonpos (hfac x hx').le
      (sub_nonpos.mpr (hright (Ioo_subset_Icc_self huI) (Ioo_subset_Icc_self (hInt x hx')) hHeight huq.symm.le).le)
  · intro x hx
    have hx' : x ∈ Ioo 0 r := ⟨hs'.1.trans hx.1,hx.2⟩
    have hHeight := hanti hs (Ioo_subset_Icc_self hx') hx.1
    rw [hsH] at hHeight
    have hqx : q (height x) < K := by
      by_contra! hn
      have h := hright (Ioo_subset_Icc_self (hInt x hx')) (Ioo_subset_Icc_self huI) hHeight hn
      exact h.ne' huq
    rw [hf x hx']
    exact mul_nonneg (hfac x hx').le (sub_nonneg.mpr hqx.le)


/-- Comparison with a strictly monotone curvature across an actual arc.
The scaling factor can vary with width, but its sign must be positive. -/
theorem monotone_force_endpoint {r : ℝ} (hr : 0 < r)
    (c : ComparisonData r) (g fac : ℝ → ℝ)
    (hg : ContinuousOn g (Icc 0 r)) (hanti : StrictAntiOn g (Icc 0 r))
    (hfac : ∀ s ∈ Ioo 0 r, 0 < fac s)
    (hf : ∀ s ∈ Ioo 0 r, c.forcing s = fac s*g s)
    (hBound : ∀ s ∈ Ioo 0 r, BddAbove (c.a '' Ioo s r)) :
    c.E r < 0 ∧ 0 < g 0 ∧ g r < 0 := by
  have hNontrivial : ∃ s ∈ Ioo 0 r, c.forcing s ≠ 0 := by
    by_contra! hAll
    let a := r/3
    let b := 2*r/3
    have ha : a ∈ Ioo 0 r := ⟨by dsimp [a]; linarith,by dsimp [a]; linarith⟩
    have hb : b ∈ Ioo 0 r := ⟨by dsimp [b]; linarith,by dsimp [b]; linarith⟩
    have hba := hanti (Ioo_subset_Icc_self ha) (Ioo_subset_Icc_self hb)
      (show a<b by dsimp [a,b]; linarith)
    have hv (s : ℝ) (hs : s ∈ Ioo 0 r) : g s = 0 := by
      have hh := hAll s hs
      rw [hf s hs] at hh
      exact (mul_eq_zero.mp hh).resolve_left (hfac s hs).ne'
    linarith only [hba,hv a ha,hv b hb]
  have existsPos : ∃ s ∈ Ioo 0 r, 0 < c.forcing s := by
    by_contra! hn
    obtain ⟨s,hs,hne⟩ := hNontrivial
    exact hne (force_zero_of_nonpos hr c hn s hs)
  have existsNeg : ∃ s ∈ Ioo 0 r, c.forcing s < 0 := by
    by_contra! hn
    obtain ⟨s,hs,hne⟩ := hNontrivial
    exact hne (force_zero_of_nonneg hr c hn s hs)
  obtain ⟨sp,hsp,hfp⟩ := existsPos
  obtain ⟨sn,hsn,hfn⟩ := existsNeg
  rw [hf sp hsp] at hfp
  rw [hf sn hsn] at hfn
  have hp := (pos_of_mul_pos_right hfp (hfac sp hsp).le).trans
    (hanti ⟨le_rfl,hr.le⟩ (Ioo_subset_Icc_self hsp) hsp.1)
  have hn := (hanti (Ioo_subset_Icc_self hsn) ⟨hr.le,le_rfl⟩ hsn.2).trans
    (neg_of_mul_neg_right hfn (hfac sn hsn).le)
  obtain ⟨u,hu,hgu⟩ := intermediate_value_Icc' hr.le hg
    (show (0:ℝ) ∈ Icc (g r) (g 0) from ⟨hn.le,hp.le⟩)
  have hu' : u ∈ Ioo 0 r := by
    refine ⟨lt_of_le_of_ne hu.1 ?_,lt_of_le_of_ne hu.2 ?_⟩
    · intro he
      subst u
      exact hp.ne' hgu
    · intro he
      subst u
      exact hn.ne hgu
  refine ⟨error_endpoint_neg hu'.1 hu'.2 c (hBound u hu') ?_ ?_ hNontrivial,hp,hn⟩
  · intro s hs
    have hs' : s ∈ Ioo 0 r := ⟨hs.1,hs.2.trans hu'.2⟩
    rw [hf s hs']
    have h := hanti (Ioo_subset_Icc_self hs') hu hs.2
    rw [hgu] at h
    exact mul_nonneg (hfac s hs').le h.le
  · intro s hs
    have hs' : s ∈ Ioo 0 r := ⟨hu'.1.trans hs.1,hs.2⟩
    rw [hf s hs']
    have h := hanti hu (Ioo_subset_Icc_self hs') hs.1
    rw [hgu] at h
    exact mul_nonpos_of_nonneg_of_nonpos (hfac s hs').le h.le

end Perko.ArcComparison
