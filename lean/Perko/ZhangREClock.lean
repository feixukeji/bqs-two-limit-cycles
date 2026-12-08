import Perko.ZhangREWidth
import Perko.StandardNoCycle

/-! The real paired-width clock of the one-root comparison. The
damping primitive is supplied by the finite physical time of the
actual orbit, rather than by an improper integral at turning points. -/

namespace Perko.OneRoot.ZhangRE

open Set Filter
open scoped Topology

structure DampingGraphs (g f : ℝ → ℝ) (l r : ℝ) where
  p : ℝ → ℝ
  n : ℝ → ℝ
  moment : ℝ → ℝ
  pCont : ContinuousOn p (Icc l r)
  nCont : ContinuousOn n (Icc l r)
  momentCont : ContinuousOn moment (Icc l r)
  pLeft : p l=0
  pRight : p r=0
  nLeft : n l=0
  nRight : n r=0
  pPos : ∀ x ∈ Ioo l r, 0<p x
  nPos : ∀ x ∈ Ioo l r, 0<n x
  pODE : ∀ x ∈ Ioo l r, HasDerivAt p (-f x-g x/p x) x
  nODE : ∀ x ∈ Ioo l r, HasDerivAt n (f x-g x/n x) x
  momentODE : ∀ x ∈ Ioo l r, HasDerivAt moment (f x*(p x+n x)/(p x*n x)) x

namespace DampingGraphs

variable {g f : ℝ → ℝ} {l r : ℝ} (S : DampingGraphs g f l r)
noncomputable def width (x : ℝ) := S.p x+S.n x
noncomputable def tau (x : ℝ) := ((S.p x)^2-(S.n x)^2)/2
noncomputable def delta (x : ℝ) := S.p x*S.n x

lemma width_pos {x : ℝ} (hx : x ∈ Ioo l r) : 0 < S.width x := add_pos (S.pPos x hx) (S.nPos x hx)
lemma delta_pos {x : ℝ} (hx : x ∈ Ioo l r) : 0 < S.delta x := mul_pos (S.pPos x hx) (S.nPos x hx)
lemma tau_cont : ContinuousOn S.tau (Icc l r) := ((S.pCont.pow 2).sub (S.nCont.pow 2)).div_const 2
lemma width_cont : ContinuousOn S.width (Icc l r) := S.pCont.add S.nCont
lemma tau_l : S.tau l=0 := by simp [tau,S.pLeft,S.nLeft]
lemma tau_r : S.tau r=0 := by simp [tau,S.pRight,S.nRight]
lemma width_l : S.width l=0 := by simp [width,S.pLeft,S.nLeft]
lemma width_r : S.width r=0 := by simp [width,S.pRight,S.nRight]

lemma tau_der {x : ℝ} (hx : x ∈ Ioo l r) :
    HasDerivAt S.tau (-f x*S.width x) x := by
  have hh := (((S.pODE x hx).pow 2).sub ((S.nODE x hx).pow 2)).div_const 2
  convert hh using 1
  · rfl
  · simp only [Pi.pow_apply,Nat.reduceSub,pow_one,Nat.cast_ofNat]
    unfold width
    field_simp [(S.pPos x hx).ne',(S.nPos x hx).ne']
    ring

lemma width_der {x : ℝ} (hx : x ∈ Ioo l r) :
    HasDerivAt S.width (-g x*S.width x/S.delta x) x := by
  convert (S.pODE x hx).add (S.nODE x hx) using 1
  · rfl
  · unfold width delta
    field_simp [(S.pPos x hx).ne',(S.nPos x hx).ne']
    ring

lemma delta_from_width {x : ℝ} (hx : x ∈ Ioo l r) :
    S.delta x=(S.width x)^2/4-(S.tau x)^2/(S.width x)^2 := by
  have hw := (S.width_pos hx).ne'
  field_simp [hw]
  unfold width tau delta
  ring

private lemma delta_width_mono (τ : ℝ) :
    StrictMonoOn (fun a : ℝ => a^2/4-τ^2/a^2) (Ioi 0) := by
  intro a ha b hb hab
  have haa : 0<a := ha
  have hbb : 0<b := hb
  have hsq : a^2 < b^2 := (sq_lt_sq₀ haa.le hbb.le).mpr hab
  have hfrac := div_le_div_of_nonneg_left (sq_nonneg τ) (sq_pos_of_pos haa) hsq.le
  linarith

/-- Paired width lemma and signed divergence integral, for the real
mechanical upper/lower graphs of a single orbit. -/
theorem moment_decreases_of_threshold {x₀ cut : ℝ}
    (hl : l<x₀) (hx₀ : x₀<0) (hr : 0<r)
    (hg : ContinuousOn g (Icc l r)) (hf : ContinuousOn f (Icc l r))
    (hgneg : ∀ x ∈ Ioo l 0, g x<0)
    (hfneg : ∀ x ∈ Ico l x₀, f x<0)
    (hfpos : ∀ x ∈ Ioc x₀ r, 0<f x)
    (hcut : 0≤cut)
    (hhDer : ∀ x ∈ Ioo l x₀ ∪ Ioo 0 r, DifferentiableAt ℝ (fun t => g t/f t) x)
    (hLeftThreshold : ∀ x ∈ Ioo l x₀, deriv (fun t => g t/f t) x/f x < cut)
    (hRightThreshold : ∀ x ∈ Ioo 0 r, cut < deriv (fun t => g t/f t) x/f x) :
    S.moment r-S.moment l<0 := by
  have hxr := hx₀.trans hr
  have hlr := hl.trans hxr
  have hTl : StrictMonoOn S.tau (Icc l x₀) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc l x₀)
      (S.tau_cont.mono (Icc_subset_Icc_right hxr.le))
    intro u hu
    rw [interior_Icc] at hu
    have hu' : u ∈ Ioo l r := ⟨hu.1,hu.2.trans hxr⟩
    rw [(S.tau_der hu').deriv]
    exact mul_pos (neg_pos.mpr (hfneg u ⟨hu.1.le,hu.2⟩)) (S.width_pos hu')
  have hTr : StrictAntiOn S.tau (Icc x₀ r) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc x₀ r)
      (S.tau_cont.mono (Icc_subset_Icc_left hl.le))
    intro u hu
    rw [interior_Icc] at hu
    have hu' : u ∈ Ioo l r := ⟨hl.trans hu.1,hu.2⟩
    rw [(S.tau_der hu').deriv]
    exact mul_neg_of_neg_of_pos (neg_neg_of_pos (hfpos u ⟨hu.1,hu.2.le⟩)) (S.width_pos hu')
  let T := S.tau x₀
  let c := S.tau 0
  have hc : 0<c := by
    have h := hTr ⟨hx₀.le,hr.le⟩ ⟨hxr.le,le_rfl⟩ hr
    rwa [S.tau_r] at h
  have hcT : c<T := hTr ⟨le_rfl,hxr.le⟩ ⟨hx₀.le,hr.le⟩ hx₀
  have hT := hc.trans hcT
  obtain ⟨xL,hLc,hL,hLa,hLT⟩ := Perko.Standard.intervalInverse hl
    (S.tau_cont.mono (Icc_subset_Icc_right hxr.le)) hTl S.tau_l (rfl : S.tau x₀=T)
  obtain ⟨v,hRc,hR,hRT,hRa⟩ := Perko.Standard.intervalInverse hxr
    ((S.tau_cont.mono (Icc_subset_Icc_left hl.le)).neg)
    (fun a ha b hb hab => neg_lt_neg (hTr ha hb hab))
    (rfl : (-S.tau) x₀ = -T) (show (-S.tau) r=0 by simp [S.tau_r])
  let xR (s : ℝ) := v (-s)
  have hmR : MapsTo Neg.neg (Icc (0:ℝ) T) (Icc (-T) 0) := by
    intro s hs
    exact ⟨neg_le_neg hs.2,neg_nonpos.mpr hs.1⟩
  have hRc' : ContinuousOn xR (Icc 0 T) := hRc.comp continuous_neg.continuousOn hmR
  have hR' (s : ℝ) (hs : s ∈ Icc 0 T) : xR s ∈ Icc x₀ r ∧ S.tau (xR s)=s := by
    have h := hR _ (hmR hs)
    exact ⟨h.1,neg_injective h.2⟩
  have xR0 : xR 0=r := by simpa [xR] using hRa
  have hRtop : xR T=x₀ := hRT
  have hLtop : xL T=x₀ := hLT
  have hXl (s : ℝ) (hs : s ∈ Ioo 0 T) : xL s ∈ Ioo l x₀ := by
    have h := hL s (Ioo_subset_Icc_self hs)
    refine ⟨lt_of_le_of_ne h.1.1 ?_,lt_of_le_of_ne h.1.2 ?_⟩
    · intro he
      rw [←he,S.tau_l] at h
      exact hs.1.ne' h.2.symm
    · intro he
      rw [he] at h
      exact hs.2.ne' h.2
  have hXr (s : ℝ) (hs : s ∈ Ioo 0 T) : xR s ∈ Ioo x₀ r := by
    have h := hR' s (Ioo_subset_Icc_self hs)
    refine ⟨lt_of_le_of_ne h.1.1 ?_,lt_of_le_of_ne h.1.2 ?_⟩
    · intro he
      rw [←he] at h
      exact hs.2.ne' h.2
    · intro he
      rw [he,S.tau_r] at h
      exact hs.1.ne' h.2.symm
  have hRL (s : ℝ) (hs : s ∈ Ioo 0 T) :
      HasDerivAt xL (-f (xL s)*S.width (xL s))⁻¹ s := by
    have hx := hXl s hs
    have hIn : xL s ∈ Ioo l r := ⟨hx.1,hx.2.trans hxr⟩
    apply HasDerivAt.of_local_left_inverse (hLc.continuousAt (Icc_mem_nhds hs.1 hs.2))
      (S.tau_der hIn) (mul_ne_zero (neg_pos.mpr (hfneg _ ⟨hx.1.le,hx.2⟩)).ne'
        (S.width_pos hIn).ne')
    filter_upwards [Icc_mem_nhds hs.1 hs.2] with u hu
    exact (hL u hu).2
  have hRR (s : ℝ) (hs : s ∈ Ioo 0 T) :
      HasDerivAt xR (-f (xR s)*S.width (xR s))⁻¹ s := by
    have hx := hXr s hs
    have hIn : xR s ∈ Ioo l r := ⟨hl.trans hx.1,hx.2⟩
    apply HasDerivAt.of_local_left_inverse (hRc'.continuousAt (Icc_mem_nhds hs.1 hs.2))
      (S.tau_der hIn) (mul_ne_zero (neg_neg_of_pos (hfpos _ ⟨hx.1,hx.2.le⟩)).ne
        (S.width_pos hIn).ne')
    filter_upwards [Icc_mem_nhds hs.1 hs.2] with u hu
    exact (hR' u hu).2
  have hSideR₁ (s : ℝ) (hs : s ∈ Ioo 0 c) : 0<xR s := by
    have h := hR' s ⟨hs.1.le,hs.2.le.trans hcT.le⟩
    by_contra! hn
    have hle := hTr.antitoneOn h.1 ⟨hx₀.le,hr.le⟩ hn
    rw [h.2] at hle
    exact hs.2.not_ge hle
  have hSideR₂ (s : ℝ) (hs : s ∈ Ioo c T) : xR s<0 := by
    have h := hR' s ⟨hc.le.trans hs.1.le,hs.2.le⟩
    by_contra! hn
    have hle := hTr.antitoneOn ⟨hx₀.le,hr.le⟩ h.1 hn
    rw [h.2] at hle
    exact hs.1.not_ge hle
  let δR (s : ℝ) := S.delta (xR s)
  let δL (s : ℝ) := S.delta (xL s)
  let hR0 (s : ℝ) := g (xR s)/f (xR s)
  let hL0 (s : ℝ) := g (xL s)/f (xL s)
  let D (s : ℝ) := S.width (xR s)-S.width (xL s)
  have hcD : ContinuousOn D (Icc 0 T) :=
    (S.width_cont.comp hRc' (fun u hu => Icc_subset_Icc_left hl.le (hR' u hu).1)).sub
      (S.width_cont.comp hLc (fun u hu => Icc_subset_Icc_right hxr.le (hL u hu).1))
  have hD0 : D 0=0 := by simp [D,xR0,hLa,S.width_l,S.width_r]
  have hDT : D T=0 := by simp [D,hRtop,hLtop]
  have hDer (s : ℝ) (hs : s ∈ Ioo 0 T) :
      HasDerivAt D (hR0 s/δR s-hL0 s/δL s) s := by
    have hxL : xL s ∈ Ioo l r := ⟨(hXl s hs).1,(hXl s hs).2.trans hxr⟩
    have hxR : xR s ∈ Ioo l r := ⟨hl.trans (hXr s hs).1,(hXr s hs).2⟩
    have h := ((S.width_der hxR).comp s (hRR s hs)).sub ((S.width_der hxL).comp s (hRL s hs))
    have hfL := (hfneg _ ⟨hxL.1.le,(hXl s hs).2⟩).ne
    have hfR := (hfpos _ ⟨(hXr s hs).1,hxR.2.le⟩).ne'
    convert h using 1
    · rfl
    · unfold hR0 hL0 δR δL
      field_simp [hfL,hfR,(S.width_pos hxL).ne',(S.width_pos hxR).ne',
        (S.delta_pos hxL).ne',(S.delta_pos hxR).ne']
  have hδ (s : ℝ) (hs : s ∈ Ioo 0 T) : 0 < δR s ∧ 0 < δL s :=
    ⟨S.delta_pos ⟨hl.trans (hXr s hs).1,(hXr s hs).2⟩,
     S.delta_pos ⟨(hXl s hs).1,(hXl s hs).2.trans hxr⟩⟩
  have hδform (s : ℝ) (hs : s ∈ Ioo 0 T) :
      δR s = (S.width (xR s))^2/4-s^2/(S.width (xR s))^2 ∧
      δL s = (S.width (xL s))^2/4-s^2/(S.width (xL s))^2 := by
    have hR := S.delta_from_width ⟨hl.trans (hXr s hs).1,(hXr s hs).2⟩
    have hL' := S.delta_from_width ⟨(hXl s hs).1,(hXl s hs).2.trans hxr⟩
    rw [(hR' s (Ioo_subset_Icc_self hs)).2] at hR
    rw [(hL s (Ioo_subset_Icc_self hs)).2] at hL'
    exact ⟨hR,hL'⟩
  have hδW (s : ℝ) (hs : s ∈ Ioo 0 T) :
      let R := S.width (xR s)
      let L := S.width (xL s)
      (R≤L → δR s≤δL s) ∧ (R=L → δR s=δL s) ∧ (L<R → δL s<δR s) := by
    intro R L
    have hR : R ∈ Ioi (0:ℝ) := S.width_pos ⟨hl.trans (hXr s hs).1,(hXr s hs).2⟩
    have hL : L ∈ Ioi (0:ℝ) := S.width_pos ⟨(hXl s hs).1,(hXl s hs).2.trans hxr⟩
    rw [(hδform s hs).1,(hδform s hs).2]
    exact ⟨fun h => (delta_width_mono s).monotoneOn hR hL h,
      fun h => by rw [show S.width (xR s)=S.width (xL s) from h],
      fun h => delta_width_mono s hL hR h⟩
  have hLpos (s : ℝ) (hs : s ∈ Ioo 0 T) : 0<hL0 s :=
    div_pos_of_neg_of_neg (hgneg _ ⟨(hXl s hs).1,(hXl s hs).2.trans hx₀⟩)
      (hfneg _ ⟨(hXl s hs).1.le,(hXl s hs).2⟩)
  have hRneg (s : ℝ) (hs : s ∈ Ioo c T) : hR0 s<0 := by
    have hs' : s ∈ Ioo 0 T := ⟨hc.trans hs.1,hs.2⟩
    exact div_neg_of_neg_of_pos (hgneg _ ⟨hl.trans (hXr s hs').1,hSideR₂ s hs⟩)
      (hfpos _ ⟨(hXr s hs').1,(hXr s hs').2.le⟩)
  have hRatioCont : ContinuousOn (fun s => hR0 s-hL0 s) (Icc 0 c) := by
    have hsub : Icc (0:ℝ) c ⊆ Icc 0 T := Icc_subset_Icc_right hcT.le
    have hLeft (s : ℝ) (hs : s ∈ Icc 0 c) : xL s ∈ Ico l x₀ := by
      have hh := hL s (hsub hs)
      refine ⟨hh.1.1,lt_of_le_of_ne hh.1.2 ?_⟩
      intro he
      rw [he] at hh
      exact (hs.2.trans_lt hcT).ne' hh.2
    have hRight (s : ℝ) (hs : s ∈ Icc 0 c) : xR s ∈ Ioc x₀ r := by
      have hh := hR' s (hsub hs)
      refine ⟨lt_of_le_of_ne hh.1.1 ?_,hh.1.2⟩
      intro he
      rw [←he] at hh
      exact (hs.2.trans_lt hcT).ne' hh.2
    have hmL : MapsTo xL (Icc 0 c) (Icc l r) := fun s hs =>
      Icc_subset_Icc_right hxr.le (hL s (hsub hs)).1
    have hmR : MapsTo xR (Icc 0 c) (Icc l r) := fun s hs =>
      Icc_subset_Icc_left hl.le (hR' s (hsub hs)).1
    have hcL : ContinuousOn hL0 (Icc 0 c) :=
      (hg.comp (hLc.mono hsub) hmL).div (hf.comp (hLc.mono hsub) hmL)
        (fun s hs => (hfneg _ (hLeft s hs)).ne)
    have hcR : ContinuousOn hR0 (Icc 0 c) :=
      (hg.comp (hRc'.mono hsub) hmR).div (hf.comp (hRc'.mono hsub) hmR)
        (fun s hs => (hfpos _ (hRight s hs)).ne')
    exact hcR.sub hcL
  have hRatioDer (s : ℝ) (hs : s ∈ Ioo 0 c) (hN : D s<0) :
      ∃ d<0, HasDerivAt (fun u => hR0 u-hL0 u) d s := by
    have hs' : s ∈ Ioo 0 T := ⟨hs.1,hs.2.trans hcT⟩
    have hxl : xL s ∈ Ioo l x₀ := hXl s hs'
    have hxr' : xR s ∈ Ioo 0 r := ⟨hSideR₁ s hs,(hXr s hs').2⟩
    have hlp : xL s ∈ Ioo l r := ⟨hxl.1,hxl.2.trans hxr⟩
    have hrp : xR s ∈ Ioo l r := ⟨hl.trans (hXr s hs').1,hxr'.2⟩
    have hfL := (hfneg _ ⟨hxl.1.le,hxl.2⟩).ne
    have hfR := (hfpos _ ⟨(hXr s hs').1,hxr'.2.le⟩).ne'
    let HL := deriv (fun t => g t/f t) (xL s)/f (xL s)
    let HR := deriv (fun t => g t/f t) (xR s)/f (xR s)
    let AL := S.width (xL s)
    let AR := S.width (xR s)
    have hdL : HasDerivAt hL0 (-HL/AL) s := by
      have h := ((hhDer _ (Or.inl hxl)).hasDerivAt).comp s (hRL s hs')
      convert h using 1
      · rfl
      · simp only [HL,AL]
        field_simp [hfL,(S.width_pos hlp).ne']
    have hdR : HasDerivAt hR0 (-HR/AR) s := by
      have h := ((hhDer _ (Or.inr hxr')).hasDerivAt).comp s (hRR s hs')
      convert h using 1
      · rfl
      · simp only [HR,AR]
        field_simp [hfR,(S.width_pos hrp).ne']
    have hAR : 0<AR := S.width_pos hrp
    have hAL : 0<AL := S.width_pos hlp
    have hALR : AR<AL := sub_neg.mp hN
    have h1 : cut/AL ≤ cut/AR := div_le_div_of_nonneg_left hcut hAR hALR.le
    have h2 : cut/AR < HR/AR := div_lt_div_of_pos_right (hRightThreshold _ hxr') hAR
    have h3 : HL/AL < cut/AL := div_lt_div_of_pos_right (hLeftThreshold _ hxl) hAL
    have h := h3.trans_le (h1.trans h2.le)
    have hneg : -HR/AR-(-HL/AL)<0 := by
      rw [neg_div,neg_div]
      linarith only [h]
    exact ⟨_,hneg,hdR.sub hdL⟩
  have hdW := paired_width_order_on_negative hc hcT hcD hD0 hDT hDer hδ
    (fun s hs h => (hδW s hs).1 (sub_nonpos.mp h))
    (fun s hs h => (hδW s hs).2.1 (sub_eq_zero.mp h)) hLpos hRneg hRatioCont hRatioDer
  let J (s : ℝ) := S.moment (xR s)-S.moment (xL s)
  have hJc : ContinuousOn J (Icc 0 T) :=
    (S.momentCont.comp hRc' (fun u hu => Icc_subset_Icc_left hl.le (hR' u hu).1)).sub
      (S.momentCont.comp hLc (fun u hu => Icc_subset_Icc_right hxr.le (hL u hu).1))
  have hJD (s : ℝ) (hs : s ∈ Ioo 0 T) :
      HasDerivAt J (1/δL s-1/δR s) s := by
    have hxL : xL s ∈ Ioo l r := ⟨(hXl s hs).1,(hXl s hs).2.trans hxr⟩
    have hxR : xR s ∈ Ioo l r := ⟨hl.trans (hXr s hs).1,(hXr s hs).2⟩
    have h := ((S.momentODE _ hxR).comp s (hRR s hs)).sub ((S.momentODE _ hxL).comp s (hRL s hs))
    have hfL := (hfneg _ ⟨hxL.1.le,(hXl s hs).2⟩).ne
    have hfR := (hfpos _ ⟨(hXr s hs).1,hxR.2.le⟩).ne'
    convert h using 1
    · rfl
    · change 1/S.delta (xL s)-1/S.delta (xR s) =
        f (xR s)*S.width (xR s)/S.delta (xR s)*(-f (xR s)*S.width (xR s))⁻¹ -
          f (xL s)*S.width (xL s)/S.delta (xL s)*(-f (xL s)*S.width (xL s))⁻¹
      field_simp [hfL,hfR,(S.width_pos hxL).ne',(S.width_pos hxR).ne',
        (S.delta_pos hxL).ne',(S.delta_pos hxR).ne']
      ring
  have hM : MonotoneOn J (Icc 0 T) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 T) hJc
    · intro x hx
      rw [interior_Icc] at hx
      exact (hJD x hx).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      rw [(hJD x hx).deriv]
      have hD : S.width (xL x) ≤ S.width (xR x) :=
        sub_nonneg.mp (hdW.1 x (Ioo_subset_Icc_self hx))
      have hd : δL x ≤ δR x := by
        rcases hD.lt_or_eq with h|h
        · exact ((hδW x hx).2.2 h).le
        · exact ((hδW x hx).2.1 h.symm).symm.le
      exact sub_nonneg.mpr (div_le_div_of_nonneg_left zero_le_one (hδ x hx).2 hd)
  have hS : StrictMonoOn J (Icc c T) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc c T) (hJc.mono (Icc_subset_Icc_left hc.le))
    intro x hx
    rw [interior_Icc] at hx
    have hx' : x ∈ Ioo 0 T := ⟨hc.trans hx.1,hx.2⟩
    rw [(hJD x hx').deriv]
    have hd : δL x<δR x := (hδW x hx').2.2 (sub_pos.mp (hdW.2 x ⟨hx.1.le,hx.2⟩))
    exact sub_pos.mpr (div_lt_div_of_pos_left one_pos (hδ x hx').2 hd)
  have hi := (hM ⟨le_rfl,hT.le⟩ ⟨hc.le,hcT.le⟩ hc.le).trans_lt
    (hS ⟨le_rfl,hcT.le⟩ ⟨hcT.le,le_rfl⟩ hcT)
  simpa [J,xR0,hLa,hRtop,hLtop, sub_neg] using hi

end DampingGraphs
end Perko.OneRoot.ZhangRE
