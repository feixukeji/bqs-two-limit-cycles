import Perko.CanonicalEndpoints
import Perko.AnalyticChartGluing
import Perko.PositiveFitAtlas

namespace Perko.Standard
open Set Filter
open scoped Topology ContDiff
open OAI.QuinticLienard OAI.QuinticLienard.ScalarArcs OAI.QuinticLienard.PartialCalculus

noncomputable def finiteMidpoint (φ : ℝ → ℝ) (h t : ℝ) : ℝ :=
  (finiteUpper φ h t+finiteLower φ h t)/2-φ h

def positiveWidthDomain (φ : ℝ → ℝ) (cap : ℝ) : Set (ℝ × ℝ) :=
  {p | 0 < p.1 ∧ ∃ t ∈ Ioo p.1 cap, finiteRadius φ p.1 t=p.2}

noncomputable def canonicalTop (φ : ℝ → ℝ) (cap : ℝ) (p : ℝ × ℝ) : ℝ := by
  classical
  exact if H : ∃ t ∈ Ioo p.1 cap, finiteRadius φ p.1 t=p.2
    then Classical.choose H else 0

noncomputable def canonicalMidpoint (φ : ℝ → ℝ) (cap : ℝ) (p : ℝ × ℝ) : ℝ :=
  finiteMidpoint φ p.1 (canonicalTop φ cap p)

theorem finiteRadius_top_strictMono
    {s j k η ξ zCap h : ℝ}
    (hs : 0 < s) (hs1 : s < 1) (hj : 0 < j) (hz : s < zCap)
    (side rev : Bool) (hzside : if side then 1 < zCap else zCap < 1)
    (hh : 0 < h) :
    let φ := profile (fun z => if rev then primitiveF k η ξ z else -primitiveF k η ξ z)
      (potentialV s j) (Ioi s) side
    StrictMonoOn (finiteRadius φ h) (Ioo h (potentialV s j zCap)) := by
  intro φ
  have hd : ∀ t ∈ Ioo h (potentialV s j zCap), 0 < deriv (finiteRadius φ h) t := by
    intro t ht
    obtain ⟨hl,hr,hlt,hrt,_,_⟩ := canonical_endpoints_analytic
      (k:=k) (η:=η) (ξ:=ξ) hs hs1 hj hz side rev hzside hh ht.1 ht.2
    have hL := first_hasDerivAt (hl.differentiableAt (by simp))
    have hR := first_hasDerivAt (hr.differentiableAt (by simp))
    have HD := ((hR.sub hL).div_const 2).deriv
    change deriv (finiteRadius φ h) t = _ at HD
    rw [HD]
    exact div_pos (sub_pos.mpr (hlt.trans hrt)) (by norm_num)
  have hC : ContinuousOn (finiteRadius φ h) (Ioo h (potentialV s j zCap)) := by
    intro t ht
    obtain ⟨hl,hr,_,_,_,_⟩ := canonical_endpoints_analytic
      (k:=k) (η:=η) (ξ:=ξ) hs hs1 hj hz side rev hzside hh ht.1 ht.2
    exact (((first_hasDerivAt (hr.differentiableAt (by simp))).sub
      (first_hasDerivAt (hl.differentiableAt (by simp)))).div_const 2).continuousAt.continuousWithinAt
  exact strictMonoOn_of_deriv_pos (convex_Ioo _ _) hC (by simpa only [interior_Ioo] using hd)

/-- The width chart at each attained positive pair is a genuine germ of the
canonical midpoint, with the same slope as the physical scalar branch. -/
theorem canonical_fit_local
    {s j k η ξ zCap h t : ℝ}
    (hs : 0 < s) (hs1 : s < 1) (hj : 0 < j) (hz : s < zCap)
    (side rev : Bool) (hzside : if side then 1 < zCap else zCap < 1)
    (hh : 0 < h) (hht : h < t) (ht : t < potentialV s j zCap) :
    let φ := profile (fun z => if rev then primitiveF k η ξ z else -primitiveF k η ξ z)
      (potentialV s j) (Ioi s) side
    let cap := potentialV s j zCap
    let r := finiteRadius φ h t
    positiveWidthDomain φ cap ∈ 𝓝 (h,r) ∧
      ∃ S : Set (ℝ × ℝ), ∃ C : Perko.QuadraticModel.AnalyticFitChart S,
        (h,r) ∈ S ∧ canonicalMidpoint φ cap =ᶠ[𝓝 (h,r)] C.M ∧ C.slope=deriv φ ∧
        C.v (h,r)=((first (fun p : ℝ × ℝ => finiteUpper φ p.2 p.1) (t,h) +
          first (fun p : ℝ × ℝ => finiteLower φ p.2 p.1) (t,h))/2) *
            (((first (fun p : ℝ × ℝ => finiteUpper φ p.2 p.1) (t,h) -
              first (fun p : ℝ × ℝ => finiteLower φ p.2 p.1) (t,h))/2)⁻¹) := by
  intro φ cap r
  let p := (h,r)
  let L := (fun p : ℝ × ℝ => finiteLower φ p.2 p.1)
  let R := (fun p : ℝ × ℝ => finiteUpper φ p.2 p.1)
  let a := L (t,h)
  let b := R (t,h)
  let u := (finiteArchChoices φ h t).1
  let w (q : ℝ × ℝ) := (R q-L q)/2
  let N (q : ℝ × ℝ) := (R q+L q)/2-φ q.2
  have hφa (x : ℝ) (hx : x ∈ Ioo 0 cap) : ContDiffAt ℝ ω φ x := by
    obtain ⟨z,hz',hside,hv⟩ := finite_profile_at (k:=k) (η:=η) (ξ:=ξ)
      hs hs1 hj hz side rev hzside ⟨hx.1,hx.2.le⟩
    rw [← hv]
    exact StandardAnalyticFlow.normalized_profile_contDiffAt hs hs1 hj hz' side rev hside
  have hφ : ContDiffOn ℝ 1 φ (Ioo 0 cap) := fun x hx =>
    ((hφa x hx).of_le (by norm_num)).contDiffWithinAt
  have A : IsArch φ u h t a b := finiteArch_spec (positive_arch_exists_finite hφ hh hht ht)
  have hAB := A.lower_lt_peak.trans A.peak_lt_upper
  have ha : a ∈ Icc a b := ⟨le_rfl,hAB.le⟩
  have hb : b ∈ Icc a b := ⟨hAB.le,le_rfl⟩
  have hr : 0 < r := by change 0 < (b-a)/2; linarith
  obtain ⟨hLa,hRa,hLt,hRt,_,_⟩ := canonical_endpoints_analytic
    (k:=k) (η:=η) (ξ:=ξ) hs hs1 hj hz side rev hzside hh hht ht
  have hLa' : ContDiffAt ℝ ω L (t,h) := hLa
  have hRa' : ContDiffAt ℝ ω R (t,h) := hRa
  have hw : ContDiffAt ℝ ω w (t,h) := (hRa'.sub hLa').div_const 2
  have hN : ContDiffAt ℝ ω N (t,h) :=
    ((hRa'.add hLa').div_const 2).sub ((hφa h ⟨hh,hht.trans ht⟩).comp (t,h) contDiffAt_snd)
  have hwd : HasDerivAt (fun x => w (x,h)) ((first R (t,h)-first L (t,h))/2) t :=
    ((first_hasDerivAt (hRa'.differentiableAt (by simp))).sub
      (first_hasDerivAt (hLa'.differentiableAt (by simp)))).div_const 2
  have hpR : 0 < (first R (t,h)-first L (t,h))/2 :=
    div_pos (sub_pos.mpr (hLt.trans hRt)) (by norm_num)
  let J (q : ℝ × ℝ) := w (q.2,q.1)
  have hJ : ContDiffAt ℝ ω J (h,t) := hw.comp (f:=fun q : ℝ × ℝ => (q.2,q.1))
    (g:=w) (h,t) (contDiffAt_snd.prodMk contDiffAt_fst)
  obtain ⟨T,hT,hT0,hTW⟩ := ArcEndpoints.level_hit hJ hwd (show J (h,t)=r from rfl) hpR.ne'
  let K (q : ℝ × ℝ) := (T q,q.1)
  have hKa : ContDiffAt ℝ ω K p := hT.prodMk contDiffAt_fst
  have hK0 : K p = (t,h) := by change (T (h,r),h)=(t,h); rw [hT0]
  let M := N ∘ K
  have hMa : ContDiffAt ℝ ω M p :=
    (show ContDiffAt ℝ ω N (K p) by rw [hK0]; exact hN).comp _ hKa
  have hThi : ∀ᶠ q in 𝓝 p, 0 < q.1 ∧ T q ∈ Ioo q.1 cap := by
    have h₁ : h < T p := by rw [show T p=t from hT0]; exact hht
    have h₂ : T p < cap := by rw [show T p=t from hT0]; exact ht
    filter_upwards [continuousAt_const.eventually_lt (continuousAt_fst (p:=p)) hh,
      (continuousAt_fst (p:=p)).eventually_lt hT.continuousAt h₁,
      hT.continuousAt.eventually_lt continuousAt_const h₂] with q h₀ h₁ h₂
    exact ⟨h₀,h₁,h₂⟩
  have hTcan : ∀ᶠ q in 𝓝 p, q ∈ positiveWidthDomain φ cap ∧ canonicalTop φ cap q = T q := by
    classical
    filter_upwards [hThi,hTW] with q hth htw
    have he : finiteRadius φ q.1 (T q)=q.2 := htw
    have hx : ∃ t ∈ Ioo q.1 cap, finiteRadius φ q.1 t=q.2 := ⟨T q,hth.2,he⟩
    refine ⟨⟨hth.1,hx⟩,?_⟩
    unfold canonicalTop
    rw [dite_eq_left hx]
    have hm := finiteRadius_top_strictMono (k:=k) (η:=η) (ξ:=ξ) hs hs1 hj hz side rev hzside hth.1
    exact hm.injOn (Classical.choose_spec hx).1 hth.2 ((Classical.choose_spec hx).2.trans he.symm)
  refine ⟨hTcan.mono (fun q h => h.1),?_⟩
  have hMcan : canonicalMidpoint φ cap =ᶠ[𝓝 p] M := by
    filter_upwards [hTcan] with q hq
    unfold canonicalMidpoint M
    rw [hq.2]
    rfl
  have hcenter : M p = finiteMidpoint φ h t := by change N (K p)=_; rw [hK0]; rfl
  have hMbound : |M p| < r := by
    rw [hcenter,abs_lt]
    change -((b-a)/2) < (b+a)/2-φ h ∧ (b+a)/2-φ h < (b-a)/2
    constructor <;> linarith [A.lower_transverse,A.upper_transverse]
  have hTws : HasDerivAt (fun x => T (h,x))
      (((first R (t,h)-first L (t,h))/2)⁻¹) r := by
    have hc : ContinuousAt (fun x : ℝ => (h,x)) r := continuousAt_const.prodMk continuousAt_id
    have hTc : ContinuousAt (fun x => T (h,x)) r := hT.continuousAt.comp hc
    have hD : HasDerivAt (fun x => w (x,h)) ((first R (t,h)-first L (t,h))/2) (T (h,r)) := by
      rw [hT0]; exact hwd
    exact HasDerivAt.of_local_left_inverse hTc hD hpR.ne' (hc.eventually hTW)
  have hMT : HasDerivAt (fun x => N (x,h)) ((first R (t,h)+first L (t,h))/2) (T (h,r)) := by
    rw [hT0]
    exact (((first_hasDerivAt (hRa'.differentiableAt (by simp))).add
      (first_hasDerivAt (hLa'.differentiableAt (by simp)))).div_const 2).sub_const (φ h)
  have hMder : second M p =
      ((first R (t,h)+first L (t,h))/2)*(((first R (t,h)-first L (t,h))/2)⁻¹) :=
    (second_hasDerivAt (hMa.differentiableAt (by simp))).unique (hMT.comp r hTws)
  have hVbound : |second M p| < 1 := by
    rw [hMder,← div_eq_mul_inv,abs_lt]
    exact ⟨(lt_div_iff₀ hpR).mpr (by linarith),
      (div_lt_iff₀ hpR).mpr (by linarith)⟩
  -- Obtain one scalar family on a slightly larger compact genuine arc.
  let h₀ := h/2
  have hh₀ : 0 < h₀ := by dsimp [h₀]; linarith
  have h₀h : h₀ < h := by dsimp [h₀]; linarith
  obtain ⟨u₀,a₀,b₀,U₀⟩ := positive_arch_exists_finite hφ hh₀ (h₀h.trans hht) ht
  obtain ⟨a₁,b₁,ha₁,hb₁,U₁⟩ := subarch_finite hφ hh₀ h₀h hht ht U₀
  obtain ⟨ha₀,hb₀,huEq⟩ := positive_arch_unique_finite hφ hh hht ht U₁ A
  subst a₁ b₁
  obtain ⟨W,hPeak,hW⟩ := analytic_family_of_positive_arch hs hs1 hj hz side rev hzside
    hh₀ (h₀h.trans hht) ht U₀
  have hsub : Icc a b ⊆ Icc a₀ b₀ := Icc_subset_Icc ha₁.le hb₁.le
  have hWuv (y : ℝ) (hy : y ∈ Icc a b) : W (t,y)=u y :=
    ((hW y (hsub hy)).1).trans (huEq hy)
  obtain ⟨_,_,_,_,hHit⟩ := finite_endpoints_eq_germs hφ hh hht ht A
    (fun y hy => (hW y hy).2.1) (fun y hy => (hW y hy).2.2)
    hWuv hPeak ha₁ hb₁ (hφa _ ⟨hh.trans hht,ht⟩).continuousAt
    (fun y hy => by
      rw [(hW y hy).1]
      exact ⟨hh₀.trans_le (U₀.range_mem y hy).1,(U₀.range_mem y hy).2.trans_lt ht⟩)
  have hTopDer : first w (t,h) ≠ 0 :=
    ((first_hasDerivAt (hw.differentiableAt (by simp))).unique hwd).symm ▸ hpR.ne'
  obtain ⟨S,C,hS,hCM,hCv,hCφ⟩ := fit_chart_of_width_germ (W:=W) hr hMa hT hT0
    hLa' hRa' (hφa h ⟨hh,hht.trans ht⟩)
    ((hW _ (hsub ha)).2.1) ((hW _ (hsub hb)).2.1)
    ((hW _ (hsub ha)).2.2) ((hW _ (hsub hb)).2.2) hHit
    (hTW.mono fun q hq => ⟨hq,rfl⟩) hMbound hVbound hTopDer
  exact ⟨S,C,hS,by rwa [hCM],hCφ,by rw [hCv]; exact hMder⟩


theorem canonicalTop_at
    {s j k η ξ zCap h t : ℝ}
    (hs : 0 < s) (hs1 : s < 1) (hj : 0 < j) (hz : s < zCap)
    (side rev : Bool) (hzside : if side then 1 < zCap else zCap < 1)
    (hh : 0 < h) (hht : h < t) (ht : t < potentialV s j zCap) :
    let φ := profile (fun z => if rev then primitiveF k η ξ z else -primitiveF k η ξ z)
      (potentialV s j) (Ioi s) side
    canonicalTop φ (potentialV s j zCap) (h,finiteRadius φ h t) = t := by
  classical
  intro φ
  have hx : ∃ y ∈ Ioo h (potentialV s j zCap), finiteRadius φ h y=finiteRadius φ h t :=
    ⟨t,⟨hht,ht⟩,rfl⟩
  unfold canonicalTop
  rw [dite_eq_left hx]
  exact (finiteRadius_top_strictMono (k:=k) (η:=η) (ξ:=ξ) hs hs1 hj hz side rev hzside hh).injOn
    (Classical.choose_spec hx).1 ⟨hht,ht⟩ (Classical.choose_spec hx).2

/-- Fixed-top arc from a strictly positive lower base, with
canonical comparison values at any larger base within its true range. -/
theorem fixedTopArc_of_positive
    {φ u : ℝ → ℝ} {h t a b cap : ℝ} (hh : 0 < h) (hht : h < t) (ht : t < cap)
    (hφ : ContDiffOn ℝ 1 φ (Ioo 0 cap)) (A : IsArch φ u h t a b) :
    FixedTopArc φ u h t a b := by
  obtain ⟨ψ,_,_,hψ,_,_,he⟩ := profile_extension_on_compact hh hht ht hφ
  have H := A.congr_profile hht.le he
  have hp := OAI.QuinticLienard.ScalarArcs.derivative_signs_on_Icc hψ H.continuous H.equation H.peak
    ⟨H.lower_lt_peak.le,H.peak_lt_upper.le⟩
  have hψt := he ⟨hht.le,le_rfl⟩
  refine ⟨A.continuous.continuousOn,hh.trans hht,⟨A.lower_lt_peak,A.peak_lt_upper⟩,
    A.peak,A.lower,A.upper,fun y hy => A.equation y (Ioo_subset_Icc_self hy),A.range_mem,
    A.inc,A.dec,?_,?_⟩
  · intro y hy
    have hy' : y ∈ Icc a b := ⟨hy.1.le,(hy.2.trans A.peak_lt_upper).le⟩
    have hd := hp.1 y hy' (show y < ψ t by rw [hψt]; exact hy.2)
    rw [← (H.equation _ hy').deriv] at hd
    exact hd
  · intro y hy
    have hy' : y ∈ Icc a b := ⟨(A.lower_lt_peak.trans hy.1).le,hy.2.le⟩
    have hd := hp.2 y hy' (show ψ t < y by rw [hψt]; exact hy.1)
    rw [← (H.equation _ hy').deriv] at hd
    exact hd

theorem fixedTopArc_base_isArch
    {φ u : ℝ → ℝ} {floor t a b h cap : ℝ}
    (U : FixedTopArc φ u floor t a b) (hfloor : 0 < floor) (hu : floor < h)
    (hht : h < t) (ht : t < cap) (hφ : ContDiffOn ℝ 1 φ (Ioo 0 cap))
    (e : FixedTopEndpoints φ t floor)
    (he : a < e.A h ∧ e.A h < φ t ∧ φ t < e.B h ∧ e.B h < b ∧
      u (e.A h)=h ∧ u (e.B h)=h) :
    ∃ w, IsArch φ w h t (e.A h) (e.B h) ∧ EqOn w u (Icc (e.A h) (e.B h)) := by
  obtain ⟨ha,ha',hb',hb,huh,hvh⟩ := he
  have hAB : e.A h < e.B h := ha'.trans hb'
  let w (y : ℝ) := u (max (e.A h) (min (e.B h) y))
  -- Clamp outside a slightly larger interval instead, so the derivatives
  -- include both transverse endpoints.
  let A₀ := (a+e.A h)/2
  let B₀ := (b+e.B h)/2
  have hA : a < A₀ := by dsimp [A₀]; linarith
  have hA' : A₀ < e.A h := by dsimp [A₀]; linarith
  have hB : e.B h < B₀ := by dsimp [B₀]; linarith
  have hB' : B₀ < b := by dsimp [B₀]; linarith
  let f (y : ℝ) := u (max A₀ (min B₀ y))
  have hAB₀ := hA'.trans (hAB.trans hB)
  have hfC : Continuous f :=
    (U.continuous.mono (Icc_subset_Icc hA.le hB'.le)).comp_continuous
      (by fun_prop) (fun _ => ⟨le_max_left _ _,max_le hAB₀.le (min_le_left _ _)⟩)
  have hfEq (y : ℝ) (hy : y ∈ Icc (e.A h) (e.B h)) : f =ᶠ[𝓝 y] u := by
    filter_upwards [Icc_mem_nhds (hA'.trans_le hy.1) (hy.2.trans_lt hB)] with x hx
    simp [f,min_eq_right hx.2,max_eq_right hx.1]
  have hfg : EqOn f u (Icc (e.A h) (e.B h)) := fun y hy => (hfEq y hy).self_of_nhds
  obtain ⟨ψ,_,_,hψ,_,_,heq⟩ := profile_extension_on_compact hfloor
    (hu.trans hht) ht hφ
  have hφt := heq ⟨(hu.trans hht).le,le_rfl⟩
  have hub : Icc (e.A h) (e.B h) ⊆ Icc a b := Icc_subset_Icc ha.le hb.le
  have hfD (y : ℝ) (hy : y ∈ Icc (e.A h) (e.B h)) :
      HasDerivAt f (ψ (f y)-y) y := by
    have h := U.equation y ⟨ha.trans_le hy.1,hy.2.trans_lt hb⟩
    rw [hfg hy,heq (U.range_mem y (hub hy))]
    exact h.congr_of_eventuallyEq (hfEq y hy)
  have hp : f (ψ t)=t := by
    rw [hφt,hfg ⟨ha'.le,hb'.le⟩,U.peak]
  have A := IsArch.of_solution_and_hits hψ hfC hfD (hφt.symm ▸ ha') (hφt.symm ▸ hb') hp
    ((hfg ⟨le_rfl,hAB.le⟩).trans huh) ((hfg ⟨hAB.le,le_rfl⟩).trans hvh)
  exact ⟨f,A.congr_profile hht.le (fun x hx => (heq ⟨hu.le.trans hx.1,hx.2⟩).symm),hfg⟩


/-- Actual fixed-top path with terminal coordinates agreeing with the
canonical midpoint chart, not merely the same transport equation. -/
theorem canonical_fixedTop
    {s j k η ξ zCap h t : ℝ}
    (hs : 0 < s) (hs1 : s < 1) (hj : 0 < j) (hz : s < zCap)
    (side rev : Bool) (hzside : if side then 1 < zCap else zCap < 1)
    (hh : 0 < h) (hht : h < t) (ht : t < potentialV s j zCap) :
    let φ := profile (fun z => if rev then primitiveF k η ξ z else -primitiveF k η ξ z)
      (potentialV s j) (Ioi s) side
    let cap := potentialV s j zCap
    let ρ := finiteRadius φ h t
    ∃ d : Perko.ArcComparison.FixedTop ρ,
      d.height 0=t ∧ d.height ρ=h ∧ d.q=deriv (deriv φ) ∧ d.slope ρ=deriv φ h ∧
      ρ*d.ratio ρ=canonicalMidpoint φ cap (h,ρ) ∧
      d.v ρ=second (canonicalMidpoint φ cap) (h,ρ) := by
  intro φ cap ρ
  let floor := h/2
  have hf : 0 < floor := by dsimp [floor]; linarith
  have hfh : floor < h := by dsimp [floor]; linarith
  obtain ⟨Ω,hΩ,hMem,hφc⟩ := normalized_profile_open_of_top (k:=k) (η:=η) (ξ:=ξ)
    hs hs1 hj hz side rev hzside
  have hφ : ContDiffOn ℝ 1 φ (Ioo 0 cap) :=
    (hφc.of_le (by norm_num)).mono (Ioo_subset_Ioc_self.trans hMem)
  obtain ⟨u,a,b,AU⟩ := positive_arch_exists_finite hφ hf (hfh.trans hht) ht
  have U := fixedTopArc_of_positive hf (hfh.trans hht) ht hφ AU
  obtain ⟨e,he⟩ := U.inverseEndpoints (hfh.trans hht)
  have hp : h ∈ Ioo floor t := ⟨hfh,hht⟩
  obtain ⟨w,A,hWu⟩ := fixedTopArc_base_isArch U hf hfh hht ht hφ e (he h hp)
  have HC := finiteArch_spec (positive_arch_exists_finite hφ hh hht ht)
  have hEnds := positive_arch_unique_finite hφ hh hht ht A HC
  have hL : finiteLower φ h t=e.A h := hEnds.1.symm
  have hR : finiteUpper φ h t=e.B h := hEnds.2.1.symm
  have hr : ρ=e.radius h := by
    unfold ρ finiteRadius FixedTopEndpoints.radius
    rw [hL,hR]
  have hMC : canonicalMidpoint φ cap (h,ρ)=e.midpoint h := by
    change finiteMidpoint φ h (canonicalTop φ cap (h,ρ))=_
    have hTop : canonicalTop φ cap (h,ρ)=t :=
      canonicalTop_at (k:=k) (η:=η) (ξ:=ξ) hs hs1 hj hz side rev hzside hh hht ht
    rw [hTop]
    unfold finiteMidpoint FixedTopEndpoints.midpoint
    rw [hL,hR]
  obtain ⟨d,hH₀,hHρ,hD,hS,hq⟩ := e.actual_chart U he hΩ
    (fun x hx => hMem ⟨hf.trans hx.1,hx.2.trans ht.le⟩) hφc hp
  have hrp : e.radius h ∈ Ioc 0 (e.radius h) := ⟨e.radius_pos hp,le_rfl⟩
  have hdρ := hD _ hrp
  have hv : d.v (e.radius h)=FixedTopEndpoints.untanh (e.moment u h) := by
    rw [hdρ.2.2.2,hHρ]
  have hratio : e.radius h*d.ratio (e.radius h)=e.midpoint h := by
    rw [hdρ.2.2.1,hHρ,FixedTopEndpoints.ratio]
    field_simp [(e.radius_pos hp).ne']
  obtain ⟨W,hPeak,hW⟩ := analytic_family_of_positive_arch hs hs1 hj hz side rev hzside
    hf (hfh.trans hht) ht AU
  let L (T : ℝ) := finiteLower φ h T
  let R (T : ℝ) := finiteUpper φ h T
  have hWuv (y : ℝ) (hy : y ∈ Icc (e.A h) (e.B h)) : W (t,y)=u y :=
    (hW y (Icc_subset_Icc (he h hp).1.le (he h hp).2.2.2.1.le hy)).1
  obtain ⟨hLa,hRa,_,_,hHit⟩ := finite_endpoints_eq_germs hφ hh hht ht A
    (fun y hy => (hW y hy).2.1) (fun y hy => (hW y hy).2.2)
    (fun y hy => (hWuv y hy).trans (hWu hy).symm) hPeak
    (he h hp).1 (he h hp).2.2.2.1
    (by
      have hφt : ContDiffAt ℝ ω φ t := by
        obtain ⟨z,hz',hs',hv⟩ := finite_profile_at (k:=k) (η:=η) (ξ:=ξ)
          hs hs1 hj hz side rev hzside ⟨hh.trans hht,ht.le⟩
        rw [← hv]
        exact StandardAnalyticFlow.normalized_profile_contDiffAt hs hs1 hj hz' side rev hs'
      exact hφt.continuousAt)
    (fun y hy => by rw [(hW y hy).1]; exact ⟨hf.trans_le (AU.range_mem y hy).1,(AU.range_mem y hy).2.trans_lt ht⟩)
  have hC : ContinuousAt (fun x : ℝ => (x,h)) t := continuousAt_id.prodMk continuousAt_const
  have hCL : DifferentiableAt ℝ L t := (hLa.differentiableAt (by simp)).comp
    (f:=fun x : ℝ => (x,h)) t (by fun_prop)
  have hCR : DifferentiableAt ℝ R t := (hRa.differentiableAt (by simp)).comp
    (f:=fun x : ℝ => (x,h)) t (by fun_prop)
  have hLT : ∀ᶠ T in 𝓝 t, W (T,L T)=h := (hC.eventually hHit).mono fun _ H => H.1
  have hRT : ∀ᶠ T in 𝓝 t, W (T,R T)=h := (hC.eventually hHit).mono fun _ H => H.2
  obtain ⟨hpos,hV⟩ := e.untanh_moment_eq_midpoint_derivative U hp (he h hp) hΩ
    (fun x hx => hMem ⟨hf.trans hx.1,hx.2.trans ht.le⟩) hφc
    (fun y hy => (hW y (Icc_subset_Icc (he h hp).1.le (he h hp).2.2.2.1.le hy)).2.1)
    hWuv
    (fun y hy => (hW y (Icc_subset_Icc (he h hp).1.le (he h hp).2.2.2.1.le hy)).2.2)
    hPeak hL hR hCL hCR hLT hRT
  obtain ⟨_,S,hSmem,hCM,_,hCv⟩ := (canonical_fit_local (k:=k) (η:=η) (ξ:=ξ)
    hs hs1 hj hz side rev hzside hh hht ht).2
  have hdv : second (canonicalMidpoint φ cap) (h,ρ)=FixedTopEndpoints.untanh (e.moment u h) := by
    have hEq := (Perko.QuadraticModel.local_width_derivative_germ S hSmem hCM).self_of_nhds
    change second (canonicalMidpoint φ cap) (h,ρ) = S.v (h,ρ) at hEq
    rw [hEq,hCv]
    rw [hV]
    have hLD := first_hasDerivAt (hLa.differentiableAt (by simp))
    have hRD := first_hasDerivAt (hRa.differentiableAt (by simp))
    have hm := (((hRD.add hLD).div_const 2).sub_const (φ h)).deriv
    have hr' := ((hRD.sub hLD).div_const 2).deriv
    change deriv (fun x => (R x+L x)/2-φ h) t = _ at hm
    change deriv (fun x => (R x-L x)/2) t = _ at hr'
    rw [hm,hr']
    simp only [div_eq_mul_inv]
    rfl
  have hsρ : d.slope (e.radius h)=deriv φ h := by rw [hS]; change deriv φ (d.height (e.radius h))=deriv φ h; rw [hHρ]
  have hMρ : e.radius h*d.ratio (e.radius h)=canonicalMidpoint φ cap (h,ρ) := hratio.trans hMC.symm
  have hVρ : d.v (e.radius h)=second (canonicalMidpoint φ cap) (h,ρ) := hv.trans hdv.symm
  rw [hr]
  exact ⟨d,hH₀,hHρ,hq,hsρ,by rwa [hr] at hMρ,by rwa [hr] at hVρ⟩


/-- Analyticity of the physical profile extends continuously to its attained
axis point, even though its derivative generally does not. -/
theorem normalized_profile_contAtAxis
    {s j k η ξ zCap b : ℝ} (hs : 0 < s) (hs1 : s < 1) (hj : 0 < j)
    (hz : s < zCap) (side rev : Bool) (hzside : if side then 1 < zCap else zCap < 1)
    (hb : b ∈ Ioo 0 (potentialV s j zCap)) :
    ContinuousOn (profile (fun z => if rev then primitiveF k η ξ z else -primitiveF k η ξ z)
      (potentialV s j) (Ioi s) side) (Icc 0 b) := by
  let V := potentialV s j
  let F := fun z => if rev then primitiveF k η ξ z else -primitiveF k η ξ z
  let φ := profile F V (Ioi s) side
  let S := normalized_setup (k:=k) (η:=η) (ξ:=ξ) hs hs1 hj rev
  obtain ⟨z,hz',hzs,hv⟩ := finite_profile_at (k:=k) (η:=η) (ξ:=ξ) hs hs1 hj hz side rev hzside
    ⟨hb.1,hb.2.le⟩
  have hVc : ContinuousOn V (Ioi s) :=
    fun x hx => (S.potential x hx).continuousAt.continuousWithinAt
  have hV₀ : V 1 = 0 := S.v1
  have hbV : V z = b := hv
  change ContinuousOn φ (Icc 0 b)
  cases side
  · have hzn : z < 1 := hzs
    let τ (x : ℝ) := -x
    have hm : StrictMonoOn (V ∘ τ) (Icc (-1) (-z)) := by
      intro x hx y hy hxy
      have hy' : -y ∈ Icc z 1 := ⟨by linarith [hy.2],by linarith [hy.1]⟩
      have hx' : -x ∈ Icc z 1 := ⟨by linarith [hx.2],by linarith [hx.1]⟩
      exact S.branch_anti ⟨hz'.trans_le hy'.1,hy'.2⟩ ⟨hz'.trans_le hx'.1,hx'.2⟩ (neg_lt_neg hxy)
    have hc : ContinuousOn (V ∘ τ) (Icc (-1) (-z)) := by
      apply hVc.comp continuous_neg.continuousOn
      intro x hx
      change s < -x
      linarith [hx.2]
    obtain ⟨w,hwc,hw,_,_⟩ := intervalInverse (neg_lt_neg hzn) hc hm
      (show V (τ (-1))=0 by simpa [τ] using hV₀) (show V (τ (-z))=b by simpa [τ] using hbV)
    have hmaps : MapsTo (-w) (Icc 0 b) (Ioi s) := by
      intro u hu
      have h := (hw u hu).1.2
      change s < -w u
      linarith
    apply (S.smoothF.continuousOn.comp hwc.neg hmaps).congr
    intro u hu
    have H : -w u ∈ Branch (Ioi s) false :=
      ⟨hmaps hu,by change -w u ≤ 1; have H := (hw u hu).1.1; linarith⟩
    have hh := S.branchInverse_value H
    change branchInverse V (Ioi s) false (V (-w u)) = -w u at hh
    have hV' : V (-w u)=u := (hw u hu).2
    rw [hV'] at hh
    change F (branchInverse V (Ioi s) false u) = F (-w u)
    rw [hh]
  · have hzp : 1 < z := hzs
    have hm : StrictMonoOn V (Icc 1 z) := S.branch_mono.mono (fun _ hx => ⟨hs1.trans_le hx.1,hx.1⟩)
    have hc : ContinuousOn V (Icc 1 z) := hVc.mono (fun _ hx => hs1.trans_le hx.1)
    obtain ⟨w,hwc,hw,_,_⟩ := intervalInverse hzp hc hm hV₀ hbV
    have hwDom : MapsTo w (Icc 0 b) (Ioi s) := fun u hu => hs1.trans_le (hw u hu).1.1
    apply (S.smoothF.continuousOn.comp hwc hwDom).congr
    intro u hu
    have H : w u ∈ Branch (Ioi s) true := ⟨hwDom hu,(hw u hu).1.1⟩
    have hh := S.branchInverse_value H
    change branchInverse V (Ioi s) true (V (w u)) = w u at hh
    rw [(hw u hu).2] at hh
    change F (branchInverse V (Ioi s) true u) = F (w u)
    rw [hh]

/-- Genuine positive finite-height fit atlas for either physical branch
and either orientation of the normalized standard system. Every member is
built by unique arches and analytic ODE dependence. -/
noncomputable def canonicalPositiveAtlas
    {s j k η ξ zCap : ℝ}
    (hs : 0 < s) (hs1 : s < 1) (hj : 0 < j) (hz : s < zCap)
    (side rev : Bool) (hzside : if side then 1 < zCap else zCap < 1) :
    Perko.ArcComparison.PositiveFitAtlas (potentialV s j zCap) := by
  let φ := profile (fun z => if rev then primitiveF k η ξ z else -primitiveF k η ξ z)
    (potentialV s j) (Ioi s) side
  let cap := potentialV s j zCap
  let U := positiveWidthDomain φ cap
  let M := canonicalMidpoint φ cap
  have hloc (h t : ℝ) (hh : 0 < h) (hht : h < t) (ht : t < cap) :=
    canonical_fit_local (k:=k) (η:=η) (ξ:=ξ) hs hs1 hj hz side rev hzside hh hht ht
  have hU : IsOpen U := by
    apply isOpen_iff_mem_nhds.mpr
    rintro ⟨h,w⟩ ⟨hh,t,ht,hr⟩
    change finiteRadius φ h t = w at hr
    subst w
    exact (hloc h t hh ht.1 ht.2).1
  let C := Perko.QuadraticModel.analyticFitChart_of_midpoint_germs hU M (deriv φ) (by
    rintro ⟨h,w⟩ ⟨hh,t,ht,hr⟩
    change finiteRadius φ h t = w at hr
    subst w
    obtain ⟨S,D,hS,hM,hφ,_⟩ := (hloc h t hh ht.1 ht.2).2
    exact ⟨S,D,hS,hM,Filter.Eventually.of_forall (fun x => congrFun hφ.symm x)⟩)
  have hφa (x : ℝ) (hx : x ∈ Ioo 0 cap) : ContDiffAt ℝ ω φ x := by
    obtain ⟨z,hz',hs',hV⟩ := finite_profile_at (k:=k) (η:=η) (ξ:=ξ)
      hs hs1 hj hz side rev hzside ⟨hx.1,hx.2.le⟩
    rw [← hV]
    exact StandardAnalyticFlow.normalized_profile_contDiffAt hs hs1 hj hz' side rev hs'
  refine {
    U := U
    chart := C
    profile := φ
    q := deriv (deriv φ)
    dq := deriv (deriv (deriv φ))
    r := finiteRadius φ
    rt := fun h t => deriv (finiteRadius φ h) t
    regular := fun h t hh hht ht => ⟨hh,t,⟨hht,ht⟩,rfl⟩
    widthBaseDer := ?_
    widthTopDer := ?_
    qDer := ?_
    slopeDer := ?_
    profileDer := fun x hx => (hφa x hx).differentiableAt (by simp) |>.hasDerivAt
    profileContAtAxis := fun b hb => normalized_profile_contAtAxis hs hs1 hj hz side rev hzside hb
    fixedTop := ?_
  }
  · intro h t hh hht ht
    obtain ⟨hLa,hRa,_,_,hdL,hdR⟩ := canonical_endpoints_analytic
      (k:=k) (η:=η) (ξ:=ξ) hs hs1 hj hz side rev hzside hh hht ht
    have dl := second_hasDerivAt (hLa.differentiableAt (by simp))
    have dr := second_hasDerivAt (hRa.differentiableAt (by simp))
    rw [hdL] at dl
    rw [hdR] at dr
    have hd := (dr.sub dl).div_const 2
    have hTop : canonicalTop φ cap (h,finiteRadius φ h t)=t :=
      canonicalTop_at (k:=k) (η:=η) (ξ:=ξ) hs hs1 hj hz side rev hzside hh hht ht
    have hCenter : C.M (h,finiteRadius φ h t)=finiteMidpoint φ h t := by
      change finiteMidpoint φ h (canonicalTop φ cap (h,finiteRadius φ h t))=_
      rw [hTop]
    have hφc : ContDiffOn ℝ 1 φ (Ioo 0 cap) := fun _ hx => ((hφa _ hx).of_le (by norm_num)).contDiffWithinAt
    have A := finiteArch_spec (positive_arch_exists_finite hφc hh hht ht)
    have hn₁ : 0 < φ h-finiteLower φ h t := sub_pos.mpr A.lower_transverse
    have hn₂ : 0 < finiteUpper φ h t-φ h := sub_pos.mpr A.upper_transverse
    change HasDerivAt (fun u => finiteRadius φ u t)
      (-(finiteRadius φ h t/((finiteRadius φ h t)^2-C.M (h,finiteRadius φ h t)^2))) h
    rw [hCenter]
    convert hd using 1
    · rfl
    · change - (finiteRadius φ h t/((finiteRadius φ h t)^2-(finiteMidpoint φ h t)^2)) =
        (1/(φ h-finiteUpper φ h t)-1/(φ h-finiteLower φ h t))/2
      have hEq : (finiteRadius φ h t)^2-(finiteMidpoint φ h t)^2 =
          (φ h-finiteLower φ h t)*(finiteUpper φ h t-φ h) := by
        unfold finiteRadius finiteMidpoint
        ring
      rw [hEq]
      have hn₃ : φ h-finiteUpper φ h t ≠ 0 := (sub_neg.mpr A.upper_transverse).ne
      field_simp [hn₁.ne',hn₂.ne',hn₃]; unfold finiteRadius; ring
  · intro h t hh hht ht
    obtain ⟨hLa,hRa,hL,hR,_,_⟩ := canonical_endpoints_analytic
      (k:=k) (η:=η) (ξ:=ξ) hs hs1 hj hz side rev hzside hh hht ht
    have dl := first_hasDerivAt (hLa.differentiableAt (by simp))
    have dr := first_hasDerivAt (hRa.differentiableAt (by simp))
    have hd := (dr.sub dl).div_const 2
    have hh : 0 < (first (fun p : ℝ × ℝ => finiteUpper φ p.2 p.1) (t,h) -
        first (fun p : ℝ × ℝ => finiteLower φ p.2 p.1) (t,h))/2 :=
      div_pos (sub_pos.mpr (hL.trans hR)) (by norm_num)
    exact ⟨hd.deriv ▸ hd,hd.deriv ▸ hh⟩
  · intro x hx
    have H := hφa x hx
    have h2 : ContDiffAt ℝ 3 φ x := H.of_le (by norm_num)
    obtain ⟨O,hOo,hOm,hOc⟩ := h2.contDiffOn' le_rfl (by norm_num)
    have hOc' : ContDiffOn ℝ (2+1) φ O := by
      rw [show (2+1:ℕ∞ω)=3 by rfl]
      exact hOc.mono (fun y hy => ⟨Or.inr (mem_univ y),hy⟩)
    have hh := (contDiffOn_succ_iff_deriv_of_isOpen hOo).mp hOc'
    have hd := (contDiffOn_succ_iff_deriv_of_isOpen hOo).mp
      (show ContDiffOn ℝ (1+1) (deriv φ) O from hh.2.2)
    exact ((hd.2.2.differentiableOn one_ne_zero _ hOm).differentiableAt (hOo.mem_nhds hOm)).hasDerivAt
  · intro x hx
    have H := hφa x hx
    have h2 : ContDiffAt ℝ 2 φ x := H.of_le (by norm_num)
    obtain ⟨O,hOo,hOm,hOc⟩ := h2.contDiffOn' le_rfl (by norm_num)
    have hOc' : ContDiffOn ℝ (1+1) φ O := by
      rw [show (1+1:ℕ∞ω)=2 by rfl]
      exact hOc.mono (fun y hy => ⟨Or.inr (mem_univ y),hy⟩)
    have hh := (contDiffOn_succ_iff_deriv_of_isOpen hOo).mp hOc'
    exact ((hh.2.2.differentiableOn one_ne_zero _ hOm).differentiableAt (hOo.mem_nhds hOm)).hasDerivAt
  · intro h t hh hht ht
    exact canonical_fixedTop (k:=k) (η:=η) (ξ:=ξ) hs hs1 hj hz side rev hzside hh hht ht

end Perko.Standard
