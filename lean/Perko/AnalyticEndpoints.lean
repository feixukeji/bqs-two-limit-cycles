import Perko.ScalarFlowGerms
import Perko.AnalyticFitTransport

namespace Perko.Standard
open Set Filter
open scoped Topology ContDiff
open OAI.QuinticLienard

/-- Analytic scalar flow produces genuine two-parameter endpoint germs.
Parameters are (top level, base level). -/
theorem two_variable_endpoints
    {φ u : ℝ → ℝ} {t a b h : ℝ} (_U : IsAxisArch φ u t a b)
    (e : FixedTopEndpoints φ t) (hh : h ∈ Ioo 0 t)
    (hends : a < e.A h ∧ e.A h < φ t ∧ φ t < e.B h ∧ e.B h < b ∧
      u (e.A h) = h ∧ u (e.B h) = h)
    {W : ℝ × ℝ → ℝ}
    (Wa : ∀ y ∈ Icc (e.A h) (e.B h), ContDiffAt ℝ ω W (t,y))
    (Wu : ∀ y ∈ Icc (e.A h) (e.B h), W (t,y) = u y)
    (We : ∀ y ∈ Icc (e.A h) (e.B h), ∀ᶠ q in 𝓝 (t,y),
      HasDerivAt (fun y' => W (q.1,y')) (φ (W q)-q.2) q.2) :
    ∃ L R : ℝ × ℝ → ℝ,
      ContDiffAt ℝ ω L (t,h) ∧ ContDiffAt ℝ ω R (t,h) ∧
      L (t,h) = e.A h ∧ R (t,h) = e.B h ∧
      (∀ᶠ p in 𝓝 (t,h), W (p.1,L p) = p.2 ∧ W (p.1,R p) = p.2) ∧
      HasDerivAt (fun x => L (t,x)) (1/(φ h-e.A h)) h ∧
      HasDerivAt (fun x => R (t,x)) (1/(φ h-e.B h)) h := by
  obtain ⟨_,hap,hbp,_,hA,hB⟩ := hends
  have hAB := hap.trans hbp
  have hAc : e.A h ∈ Icc (e.A h) (e.B h) := ⟨le_rfl,hAB.le⟩
  have hBc : e.B h ∈ Icc (e.A h) (e.B h) := ⟨hAB.le,le_rfl⟩
  have hAL : W (t,e.A h) = h := (Wu _ hAc).trans hA
  have hBR : W (t,e.B h) = h := (Wu _ hBc).trans hB
  have hdL : HasDerivAt (fun x => W (t,x)) (φ h-e.A h) (e.A h) := by
    have H := (We _ hAc).self_of_nhds
    rwa [hAL] at H
  have hdR : HasDerivAt (fun x => W (t,x)) (φ h-e.B h) (e.B h) := by
    have H := (We _ hBc).self_of_nhds
    rwa [hBR] at H
  have hnL := (sub_pos.mpr (e.lower _ hh)).ne'
  have hnR := (sub_neg.mpr (e.upper _ hh)).ne
  obtain ⟨L,hl,hl0,hlhit⟩ := ArcEndpoints.level_hit (Wa _ hAc) hdL hAL hnL
  obtain ⟨R,hr,hr0,hrhit⟩ := ArcEndpoints.level_hit (Wa _ hBc) hdR hBR hnR
  have hcl : ContinuousAt (fun x : ℝ => (t,x)) h := continuousAt_const.prodMk continuousAt_id
  refine ⟨L,R,hl,hr,hl0,hr0,hlhit.and hrhit,?_,?_⟩
  · have hL : ContinuousAt (fun x => L (t,x)) h := hl.continuousAt.comp hcl
    rw [one_div]
    apply HasDerivAt.of_local_left_inverse hL
    · rwa [hl0]
    · exact hnL
    · exact hcl.eventually hlhit
  · have hR : ContinuousAt (fun x => R (t,x)) h := hr.continuousAt.comp hcl
    rw [one_div]
    apply HasDerivAt.of_local_left_inverse hR
    · rwa [hr0]
    · exact hnR
    · exact hcl.eventually hrhit

/-- Actual local midpoint chart, still in (top,base) coordinates. -/
theorem midpoint_top_base_chart
    {φ u : ℝ → ℝ} {t a b h : ℝ} (U : IsAxisArch φ u t a b)
    (e : FixedTopEndpoints φ t) (hh : h ∈ Ioo 0 t)
    (hends : a < e.A h ∧ e.A h < φ t ∧ φ t < e.B h ∧ e.B h < b ∧
      u (e.A h) = h ∧ u (e.B h) = h)
    {Ω : Set ℝ} (hΩ : IsOpen Ω) (hΩmem : Ioc 0 t ⊆ Ω)
    (hφ : ContDiffOn ℝ 2 φ Ω) (hφa : ContDiffAt ℝ ω φ h)
    {W : ℝ × ℝ → ℝ}
    (Wa : ∀ y ∈ Icc (e.A h) (e.B h), ContDiffAt ℝ ω W (t,y))
    (Wu : ∀ y ∈ Icc (e.A h) (e.B h), W (t,y) = u y)
    (We : ∀ y ∈ Icc (e.A h) (e.B h), ∀ᶠ q in 𝓝 (t,y),
      HasDerivAt (fun y' => W (q.1,y')) (φ (W q)-q.2) q.2)
    (Wp : ∀ᶠ x in 𝓝 t, W (x,φ x) = x) :
    ∃ L R : ℝ × ℝ → ℝ,
      ContDiffAt ℝ ω L (t,h) ∧ ContDiffAt ℝ ω R (t,h) ∧
      L (t,h) = e.A h ∧ R (t,h) = e.B h ∧
      (∀ᶠ p in 𝓝 (t,h), W (p.1,L p) = p.2 ∧ W (p.1,R p) = p.2) ∧
      let rad : ℝ × ℝ → ℝ := fun p => (R p-L p)/2
      let mid : ℝ × ℝ → ℝ := fun p => (R p+L p)/2-φ p.2
      ContDiffAt ℝ ω rad (t,h) ∧ ContDiffAt ℝ ω mid (t,h) ∧
      0 < deriv (fun T => rad (T,h)) t ∧
      deriv (fun T => mid (T,h)) t / deriv (fun T => rad (T,h)) t =
        FixedTopEndpoints.untanh (e.moment u h) := by
  obtain ⟨L,R,hLa,hRa,hL,hR,hHit,_,_⟩ := two_variable_endpoints U e hh hends Wa Wu We
  let l (x : ℝ) := L (x,h)
  let r (x : ℝ) := R (x,h)
  have hc : ContDiffAt ℝ ω (fun x : ℝ => (x,h)) t := contDiffAt_id.prodMk contDiffAt_const
  have hld : DifferentiableAt ℝ l t := (hLa.comp t hc).differentiableAt (by simp)
  have hrd : DifferentiableAt ℝ r t := (hRa.comp t hc).differentiableAt (by simp)
  have he := hc.continuousAt.eventually hHit
  obtain ⟨hp,hq⟩ := e.untanh_moment_eq_midpoint_derivative U.toFixedTopArc hh hends hΩ hΩmem hφ
    Wa Wu We Wp hL hR hld hrd (he.mono fun _ h => h.1) (he.mono fun _ h => h.2)
  exact ⟨L,R,hLa,hRa,hL,hR,hHit,
    (hRa.sub hLa).div_const 2,
    ((hRa.add hLa).div_const 2).sub (hφa.comp (t,h) contDiffAt_snd),hp,hq.symm⟩


/-- The local inverse from (base,width) to top exists whenever the genuine
width derivative in the top direction is positive. -/
theorem center_width_coordinates {φ u : ℝ → ℝ} {t a b h : ℝ}
    (U : IsAxisArch φ u t a b) (e : FixedTopEndpoints φ t) (hh : h ∈ Ioo 0 t)
    (hends : a < e.A h ∧ e.A h < φ t ∧ φ t < e.B h ∧ e.B h < b ∧
      u (e.A h) = h ∧ u (e.B h) = h)
    {Ω : Set ℝ} (hΩ : IsOpen Ω) (hΩmem : Ioc 0 t ⊆ Ω)
    (hφ : ContDiffOn ℝ 2 φ Ω) (hφa : ContDiffAt ℝ ω φ h)
    {W : ℝ × ℝ → ℝ}
    (Wa : ∀ y ∈ Icc (e.A h) (e.B h), ContDiffAt ℝ ω W (t,y))
    (Wu : ∀ y ∈ Icc (e.A h) (e.B h), W (t,y) = u y)
    (We : ∀ y ∈ Icc (e.A h) (e.B h), ∀ᶠ q in 𝓝 (t,y),
      HasDerivAt (fun y' => W (q.1,y')) (φ (W q)-q.2) q.2)
    (Wp : ∀ᶠ x in 𝓝 t, W (x,φ x) = x) :
    ∃ (L R T M : ℝ × ℝ → ℝ),
      let r := e.radius h
      ContDiffAt ℝ ω T (h,r) ∧ ContDiffAt ℝ ω M (h,r) ∧
      T (h,r) = t ∧ M (h,r) = e.midpoint h ∧
      ContDiffAt ℝ ω L (t,h) ∧ ContDiffAt ℝ ω R (t,h) ∧
      L (t,h) = e.A h ∧ R (t,h) = e.B h ∧
      (∀ᶠ q in 𝓝 (t,h), W (q.1,L q) = q.2 ∧ W (q.1,R q) = q.2) ∧
      0 < deriv (fun t' => (R (t',h)-L (t',h))/2) t ∧
      (∀ᶠ q in 𝓝 (h,r),
        (R (T q,q.1)-L (T q,q.1))/2 = q.2 ∧
        W (T q,L (T q,q.1)) = q.1 ∧ W (T q,R (T q,q.1)) = q.1 ∧
        M q = (R (T q,q.1)+L (T q,q.1))/2-φ q.1) ∧
      HasDerivAt (fun x => M (h,x)) (FixedTopEndpoints.untanh (e.moment u h)) r := by
  obtain ⟨L,R,hLa,hRa,hL,hR,hHit,hRa',hMa',hpr,hvr⟩ :=
    midpoint_top_base_chart U e hh hends hΩ hΩmem hφ hφa Wa Wu We Wp
  let r := e.radius h
  let rad (p : ℝ × ℝ) := (R p-L p)/2
  let mid (p : ℝ × ℝ) := (R p+L p)/2-φ p.2
  let F (p : ℝ × ℝ) := rad (p.2,p.1)
  have hFr : ContDiffAt ℝ ω F (h,t) := hRa'.comp (f:=fun p : ℝ × ℝ => (p.2,p.1))
    (g:=rad) (h,t) (contDiffAt_snd.prodMk contDiffAt_fst)
  have hF0 : F (h,t) = r := by unfold F rad r FixedTopEndpoints.radius; rw [hL,hR]
  have hFder : HasDerivAt (fun T => F (h,T)) (deriv (fun T => rad (T,h)) t) t := by
    have h := hFr.comp (f:=fun x : ℝ => (h,x)) (g:=F) t
      (contDiffAt_const.prodMk contDiffAt_id)
    exact (h.differentiableAt (by simp)).hasDerivAt
  obtain ⟨T,hTa,hT0,hTω⟩ := ArcEndpoints.level_hit hFr hFder hF0 hpr.ne'
  let K (q : ℝ × ℝ) := (T q,q.1)
  let M := mid ∘ K
  have hKa : ContDiffAt ℝ ω K (h,r) := hTa.prodMk contDiffAt_fst
  have hK0 : K (h,r) = (t,h) := by change (T (h,r),h)=(t,h); rw [hT0]
  have hMa : ContDiffAt ℝ ω M (h,r) :=
    (show ContDiffAt ℝ ω mid (K (h,r)) by rw [hK0]; exact hMa').comp _ hKa
  have hM0 : M (h,r) = e.midpoint h := by
    change mid (K (h,r)) = _
    rw [hK0]
    unfold mid FixedTopEndpoints.midpoint
    rw [hL,hR]
  have hEt : ∀ᶠ q in 𝓝 (h,r), W ((K q).1,L (K q)) = (K q).2 ∧
      W ((K q).1,R (K q)) = (K q).2 :=
    hKa.continuousAt.eventually (hK0.symm ▸ hHit)
  refine ⟨L,R,T,M,hTa,hMa,hT0,hM0,hLa,hRa,hL,hR,hHit,hpr,?_,?_⟩
  · filter_upwards [hTω,hEt] with q hqt hqe
    exact ⟨hqt,hqe.1,hqe.2,rfl⟩
  · have hc : ContinuousAt (fun x : ℝ => (h,x)) r := continuousAt_const.prodMk continuousAt_id
    have ht : HasDerivAt (fun x => T (h,x)) (deriv (fun T => rad (T,h)) t)⁻¹ r := by
      have hcont : ContinuousAt (fun x => T (h,x)) r := hTa.continuousAt.comp hc
      have hder : HasDerivAt (fun T => F (h,T)) (deriv (fun T => rad (T,h)) t) (T (h,r)) := by
        rwa [hT0]
      exact HasDerivAt.of_local_left_inverse hcont hder hpr.ne' (hc.eventually hTω)
    have hmd : DifferentiableAt ℝ (fun x => mid (x,h)) t :=
      (hMa'.comp (f:=fun x : ℝ => (x,h)) (g:=mid) t
        (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by simp)
    have hmd' : HasDerivAt (fun x => mid (x,h)) (deriv (fun x => mid (x,h)) t) (T (h,r)) := by
      rw [hT0]; exact hmd.hasDerivAt
    have hd := hmd'.comp r ht
    have hvr' : deriv (fun x => mid (x,h)) t * (deriv (fun T => rad (T,h)) t)⁻¹ =
        FixedTopEndpoints.untanh (e.moment u h) := by
      exact (div_eq_mul_inv _ _).symm.trans hvr
    rw [hvr'] at hd
    exact hd


open OAI.QuinticLienard.PartialCalculus

/-- The two exact fixed-top transport laws follow from the midpoint law
by differentiating with respect to width. This stays on the local domain. -/
private theorem transport_v_of_midpoint {M : ℝ × ℝ → ℝ} {k : ℝ → ℝ} {p : ℝ × ℝ}
    (hM : ContDiffAt ℝ ω M p) (hgap : p.2^2-M p^2 ≠ 0)
    (htr : ∀ᶠ q in 𝓝 p,
      (q.2^2-M q^2)*first M q-q.2*second M q = M q-(q.2^2-M q^2)*k q.1) :
    first (second M) p - p.2/(p.2^2-M p^2)*second (second M) p =
      -2*M p*p.2*(1-(second M p)^2)/(p.2^2-M p^2)^2 := by
  let v := second M p
  let Q := p.2^2-M p^2
  let Qr := 2*p.2-2*M p*v
  have hD := second_hasDerivAt (hM.differentiableAt (by simp))
  have h1 := second_hasDerivAt ((first_contDiffAt hM).differentiableAt (by simp))
  rw [← mixed_comm hM] at h1
  have hv := second_hasDerivAt ((second_contDiffAt hM).differentiableAt (by simp))
  have hQ : HasDerivAt (fun w => w^2-M (p.1,w)^2) Qr p.2 := by
    have hh := ((hasDerivAt_id p.2).pow 2).sub (hD.pow 2)
    convert hh using 1
    · rfl
    · unfold Qr v; simp [id_eq]
  have hl := (hQ.mul h1).sub ((hasDerivAt_id p.2).mul hv)
  have hr := hD.sub (hQ.mul_const (k p.1))
  have he : (fun x => (x^2-M (p.1,x)^2)*first M (p.1,x)-x*second M (p.1,x)) =ᶠ[𝓝 p.2]
      (fun x => M (p.1,x)-(x^2-M (p.1,x)^2)*k p.1) := by
    have hC : ContinuousAt (fun x : ℝ => (p.1,x)) p.2 := continuousAt_const.prodMk continuousAt_id
    exact hC.eventually htr
  have hd := hl.unique (hr.congr_of_eventuallyEq he)
  change Qr*first M p+Q*first (second M) p -
    (1*v+p.2*second (second M) p) = v-Qr*k p.1 at hd
  have ht := htr.self_of_nhds
  change Q*first M p-p.2*v = M p-Q*k p.1 at ht
  change first (second M) p - p.2/Q*second (second M) p =
    -2*M p*p.2*(1-v^2)/Q^2
  have HQ : Q ≠ 0 := hgap
  field_simp [HQ]
  linear_combination Q*hd - Qr*ht

/-- A genuine local endpoint pair gives the (base,width) fit chart used in
Lemma 5.16, with both transport laws derived rather than assumed. -/
theorem fit_chart_of_width_germ
    {W L R T M : ℝ × ℝ → ℝ} {f : ℝ → ℝ} {h r t : ℝ}
    (hr : 0 < r) (hM : ContDiffAt ℝ ω M (h,r))
    (hT : ContDiffAt ℝ ω T (h,r)) (hT0 : T (h,r)=t)
    (hLa : ContDiffAt ℝ ω L (t,h)) (hRa : ContDiffAt ℝ ω R (t,h))
    (hfa : ContDiffAt ℝ ω f h)
    (hWa : ContDiffAt ℝ ω W (t,L (t,h)))
    (hWb : ContDiffAt ℝ ω W (t,R (t,h)))
    (hODEa : ∀ᶠ q in 𝓝 (t,L (t,h)), HasDerivAt (fun y => W (q.1,y)) (f (W q)-q.2) q.2)
    (hODEb : ∀ᶠ q in 𝓝 (t,R (t,h)), HasDerivAt (fun y => W (q.1,y)) (f (W q)-q.2) q.2)
    (hHit : ∀ᶠ p in 𝓝 (t,h), W (p.1,L p)=p.2 ∧ W (p.1,R p)=p.2)
    (hData : ∀ᶠ q in 𝓝 (h,r),
      (R (T q,q.1)-L (T q,q.1))/2=q.2 ∧
      M q=(R (T q,q.1)+L (T q,q.1))/2-f q.1)
    (hbound : |M (h,r)| < r) (hvbound : |second M (h,r)| < 1)
    (hTopDer : first (fun x => (R x-L x)/2) (t,h) ≠ 0) :
    ∃ U : Set (ℝ × ℝ), ∃ C : Perko.QuadraticModel.AnalyticFitChart U,
      (h,r) ∈ U ∧ C.M=M ∧ C.v=second M ∧ C.slope=deriv f := by
  let p := (h,r)
  let K (q : ℝ × ℝ) := (T q,q.1)
  have hKa : ContDiffAt ℝ ω K p := hT.prodMk contDiffAt_fst
  have hK : K p = (t,h) := by change (T (h,r),h)=(t,h); rw [hT0]
  let rad (x : ℝ × ℝ) := (R x-L x)/2
  let mid (x : ℝ × ℝ) := (R x+L x)/2-f x.2
  have hHCr : ∀ᶠ q in 𝓝 p, ContDiffAt ℝ ω (fun x => rad x) (K q) ∧
      ContDiffAt ℝ ω (fun x => mid x) (K q) ∧
      ContDiffAt ℝ ω L (K q) ∧ ContDiffAt ℝ ω R (K q) := by
    have hm := ((hRa.add hLa).div_const 2).sub (hfa.comp (t,h) contDiffAt_snd)
    have hw := (hRa.sub hLa).div_const 2
    have hh := (hw.eventually (by simp)).and ((hm.eventually (by simp)).and
      ((hLa.eventually (by simp)).and (hRa.eventually (by simp))))
    exact hKa.continuousAt.eventually (hK.symm ▸ hh)
  have hh1 : ∀ᶠ q in 𝓝 (t,h), ContDiffAt ℝ ω W (q.1,L q) ∧ ContDiffAt ℝ ω W (q.1,R q) := by
    have ha := (contDiffAt_fst.prodMk hLa).continuousAt.eventually (hWa.eventually (by simp))
    have hb := (contDiffAt_fst.prodMk hRa).continuousAt.eventually (hWb.eventually (by simp))
    exact ha.and hb
  have hOa : ∀ᶠ q in 𝓝 (t,h), HasDerivAt (fun y => W (q.1,y)) (f (W (q.1,L q))-L q) (L q) :=
    (contDiffAt_fst.prodMk hLa).continuousAt.eventually hODEa
  have hOb : ∀ᶠ q in 𝓝 (t,h), HasDerivAt (fun y => W (q.1,y)) (f (W (q.1,R q))-R q) (R q) :=
    (contDiffAt_fst.prodMk hRa).continuousAt.eventually hODEb
  have hEnds : ∀ᶠ q in 𝓝 p,
      W ((K q).1,L (K q))=(K q).2 ∧ W ((K q).1,R (K q))=(K q).2 ∧
      (∀ᶠ x in 𝓝 (K q), W (x.1,L x)=x.2 ∧ W (x.1,R x)=x.2) ∧
      HasDerivAt (fun y => W ((K q).1,y)) (f (W ((K q).1,L (K q)))-L (K q)) (L (K q)) ∧
      HasDerivAt (fun y => W ((K q).1,y)) (f (W ((K q).1,R (K q)))-R (K q)) (R (K q)) := by
    exact hKa.continuousAt.eventually (hK.symm ▸
      (hHit.and (hHit.eventually_nhds.and (hOa.and hOb))).mono
        (fun _ u => And.intro u.1.1 (And.intro u.1.2 u.2)))
  have heM : ∀ᶠ q in 𝓝 p, (fun q => mid (K q)) =ᶠ[𝓝 q] M :=
    (hData.mono (fun _ h => h.2.symm)).eventually_nhds
  have heR : ∀ᶠ q in 𝓝 p, (fun q => rad (K q)) =ᶠ[𝓝 q] Prod.snd :=
    (hData.mono (fun _ h => h.1)).eventually_nhds
  have hineq : ∀ᶠ q in 𝓝 p, 0 < q.2 ∧ |M q| < q.2 ∧ |second M q| < 1 := by
    have hw := continuousAt_const.eventually_lt (continuousAt_snd (p:=p)) hr
    have hm := hM.continuousAt.abs.eventually_lt continuousAt_snd hbound
    have hv := (second_contDiffAt hM).continuousAt.abs.eventually_lt continuousAt_const hvbound
    exact hw.and (hm.and hv)
  have hMT : ∀ᶠ q in 𝓝 p,
      (q.2^2-M q^2)*first M q-q.2*second M q = M q-(q.2^2-M q^2)*deriv f q.1 := by
    have hfR : ∀ᶠ q in 𝓝 p, ContDiffAt ℝ ω f q.1 :=
      (continuousAt_fst (p:=p)).eventually (hfa.eventually (by simp))
    have htopEv : ∀ᶠ q in 𝓝 p, first rad (K q) ≠ 0 := by
      have H : ∀ᶠ x in 𝓝 (t,h), first rad x ≠ 0 :=
        (first_contDiffAt ((hRa.sub hLa).div_const 2)).continuousAt.eventually_ne hTopDer
      exact hKa.continuousAt.eventually (hK.symm ▸ H)
    filter_upwards [hHCr,hEnds,heM,heR,hineq,hData,hfR,
      hM.eventually (by simp),hT.eventually (by simp),htopEv]
      with q hCR hE hEM hER hI hdt hF hMa hTa htop
    let x := K q
    have hα : 0 < f q.1-L x := by
      have H := (abs_lt.mp hI.2.1).2
      change M q < q.2 at H
      change (R x-L x)/2=q.2 ∧ M q=(R x+L x)/2-f q.1 at hdt
      have H' := (abs_lt.mp hI.2.1).1
      linarith [hdt.1,hdt.2]
    have hβ : f q.1-R x < 0 := by
      have H := (abs_lt.mp hI.2.1).1
      change (R x-L x)/2=q.2 ∧ M q=(R x+L x)/2-f q.1 at hdt
      linarith [hdt.1,hdt.2]
    have hLa' : HasDerivAt (fun z => L (x.1,z)) (1/(f q.1-L x)) q.1 := by
      have HC : ContinuousAt (fun z : ℝ => (x.1,z)) q.1 := continuousAt_const.prodMk continuousAt_id
      have hd := hE.2.2.2.1
      rw [hE.1] at hd
      rw [one_div]
      have hCont : ContinuousAt (fun z => L (x.1,z)) q.1 :=
        hCR.2.2.1.continuousAt.comp (f:=fun z : ℝ => (x.1,z)) HC
      exact HasDerivAt.of_local_left_inverse hCont
        hd hα.ne' ((HC.eventually hE.2.2.1).mono fun _ h => h.1)
    have hRa' : HasDerivAt (fun z => R (x.1,z)) (1/(f q.1-R x)) q.1 := by
      have HC : ContinuousAt (fun z : ℝ => (x.1,z)) q.1 := continuousAt_const.prodMk continuousAt_id
      have hd := hE.2.2.2.2
      rw [hE.2.1] at hd
      rw [one_div]
      have hCont : ContinuousAt (fun z => R (x.1,z)) q.1 :=
        hCR.2.2.2.continuousAt.comp (f:=fun z : ℝ => (x.1,z)) HC
      exact HasDerivAt.of_local_left_inverse hCont
        hd hβ.ne ((HC.eventually hE.2.2.1).mono fun _ h => h.2)
    have hdR : HasDerivAt (fun h => rad (x.1,h))
        ((1/(f q.1-R x)-1/(f q.1-L x))/2) q.1 :=
      (hRa'.sub hLa').div_const 2
    have hdM : HasDerivAt (fun h => mid (x.1,h))
        ((1/(f q.1-R x)+1/(f q.1-L x))/2-deriv f q.1) q.1 :=
      ((hRa'.add hLa').div_const 2).sub (hF.differentiableAt (by simp)).hasDerivAt
    have hKd : DifferentiableAt ℝ K q :=
      (hTa.prodMk contDiffAt_fst).differentiableAt (by simp)
    have hRad := (hCR.1.differentiableAt (by simp)).hasFDerivAt
    have hi := (hRad.comp q hKd.hasFDerivAt).congr_of_eventuallyEq hER.symm
    have hMid := (hCR.2.1.differentiableAt (by simp)).hasFDerivAt
    have hj := (hMid.comp q hKd.hasFDerivAt).congr_of_eventuallyEq hEM.symm
    have Hsnd : DifferentiableAt ℝ (@Prod.snd ℝ ℝ) q := by fun_prop
    have hR1 := congrArg (fun (A : ℝ × ℝ →L[ℝ] ℝ) => A (1,0)) (hi.unique Hsnd.hasFDerivAt)
    have hR2 := congrArg (fun (A : ℝ × ℝ →L[ℝ] ℝ) => A (0,1)) (hi.unique Hsnd.hasFDerivAt)
    have hM1 := congrArg (fun (A : ℝ × ℝ →L[ℝ] ℝ) => A (1,0)) (hj.unique (hMa.differentiableAt (by simp)).hasFDerivAt)
    have hM2 := congrArg (fun (A : ℝ × ℝ →L[ℝ] ℝ) => A (0,1)) (hj.unique (hMa.differentiableAt (by simp)).hasFDerivAt)
    have hKd₀ : fderiv ℝ K q = (fderiv ℝ T q).prod (ContinuousLinearMap.fst ℝ ℝ ℝ) :=
      ((hTa.differentiableAt (by simp)).hasFDerivAt.prodMk
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt)).fderiv
    have hK1 : (fderiv ℝ K q) (1,0) = (first T q,1) := by
      rw [hKd₀]
      rfl
    have hK2 : (fderiv ℝ K q) (0,1) = (second T q,0) := by
      rw [hKd₀]
      rfl
    have hsd : fderiv ℝ (@Prod.snd ℝ ℝ) q = ContinuousLinearMap.snd ℝ ℝ ℝ :=
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt).fderiv
    have n1 : first rad x * first T q + second rad x = 0 := by
      change fderiv ℝ rad x (fderiv ℝ K q (1,0)) = fderiv ℝ (@Prod.snd ℝ ℝ) q (1,0) at hR1
      rw [hK1,hsd,fderiv_pair] at hR1
      simpa [mul_comm] using hR1
    have n2 : first rad x * second T q = 1 := by
      change fderiv ℝ rad x (fderiv ℝ K q (0,1)) = fderiv ℝ (@Prod.snd ℝ ℝ) q (0,1) at hR2
      rw [hK2,hsd,fderiv_pair] at hR2
      simpa [mul_comm] using hR2
    have m1 : first mid x * first T q + second mid x = first M q := by
      change fderiv ℝ mid x (fderiv ℝ K q (1,0)) = first M q at hM1
      rw [hK1,fderiv_pair] at hM1
      simpa [mul_comm] using hM1
    have m2 : first mid x * second T q = second M q := by
      change fderiv ℝ mid x (fderiv ℝ K q (0,1)) = second M q at hM2
      rw [hK2,fderiv_pair] at hM2
      simpa [mul_comm] using hM2
    have hch : first M q + second rad x*second M q = second mid x := by
      have hT1 : first T q + second rad x*second T q = 0 := by
        have H : first rad x*(first T q + second rad x*second T q)=0 := by
          linear_combination n1 + second rad x*n2
        exact (mul_eq_zero.mp H).resolve_left htop
      linear_combination -m1-second rad x*m2+first mid x*hT1
    have hsecR := (second_hasDerivAt (hCR.1.differentiableAt (by simp))).unique hdR
    have hsecM := (second_hasDerivAt (hCR.2.1.differentiableAt (by simp))).unique hdM
    change second rad x = _ at hsecR
    change second mid x = _ at hsecM
    rw [hsecR,hsecM] at hch
    have hgap : q.2^2-M q^2 = (f q.1-L x)*(R x-f q.1) := by
      rw [← hdt.1,hdt.2]
      ring
    rw [hgap]
    have hb := neg_pos.mpr hβ
    field_simp [hα.ne',hβ.ne,hb.ne'] at hch ⊢
    nlinarith only [hch,hdt.1,hdt.2,
      congrArg (fun u : ℝ => u * second M q) hdt.1,
      congrArg (fun u : ℝ => u * ((f q.1-L x)*(R x-f q.1))) hdt.2]
  have hall : ∀ᶠ q in 𝓝 p,
      ContDiffAt ℝ ω M q ∧ (0 < q.2 ∧ |M q| < q.2 ∧ |second M q| < 1) ∧
      DifferentiableAt ℝ (deriv f) q.1 ∧
      ((q.2^2-M q^2)*first M q-q.2*second M q = M q-(q.2^2-M q^2)*deriv f q.1) ∧
      (∀ᶠ x in 𝓝 q, (x.2^2-M x^2)*first M x-x.2*second M x =
        M x-(x.2^2-M x^2)*deriv f x.1) := by
    have hfR : ∀ᶠ q in 𝓝 p, DifferentiableAt ℝ (deriv f) q.1 := by
      apply (continuousAt_fst (p:=p)).eventually
      exact (hfa.eventually (by simp)).mono (fun x hx => by
        have h₂ : ContDiffAt ℝ 2 f x := hx.of_le (by norm_num)
        obtain ⟨S,hSo,hSm,hSc⟩ := h₂.contDiffOn' le_rfl (by norm_num)
        have dd := (contDiffOn_succ_iff_deriv_of_isOpen hSo).mp
          (show ContDiffOn ℝ (1+1) f S by
            rw [show (1+1 : ℕ∞ω) = 2 by rfl]
            exact hSc.mono (fun y hy => ⟨Or.inr (mem_univ y),hy⟩))
        exact (dd.2.2.differentiableOn one_ne_zero x hSm).differentiableAt (hSo.mem_nhds hSm))
    exact (hM.eventually (by simp)).and (hineq.and (hfR.and (hMT.and hMT.eventually_nhds)))
  obtain ⟨U,hU,hUo,hpU⟩ := mem_nhds_iff.mp hall
  let C : Perko.QuadraticModel.AnalyticFitChart U := {
    M := M
    v := second M
    slope := deriv f
    open_domain := hUo
    domain := fun q hq => (hU hq).2.1
    Mreg := fun q hq => (hU hq).1
    vreg := fun q hq => second_contDiffAt (hU hq).1
    slopeReg := fun q hq => (hU hq).2.2.1
    widthEq := fun _ _ => rfl
    midpointTransport := by
      intro q hq
      obtain ⟨hp,hM,_⟩ := (hU hq).2.1
      have hQ : q.2^2-M q^2 ≠ 0 := (sub_pos.mpr
        ((sq_lt_sq.mpr (by simpa [abs_of_pos hp] using hM)))).ne'
      have he := (hU hq).2.2.2.1
      unfold Perko.QuadraticModel.advect
      field_simp [hQ]
      linarith only [he]
    vTransport := by
      intro q hq
      obtain ⟨hp,hM,_⟩ := (hU hq).2.1
      have hQ : q.2^2-M q^2 ≠ 0 := (sub_pos.mpr
        ((sq_lt_sq.mpr (by simpa [abs_of_pos hp] using hM)))).ne'
      exact transport_v_of_midpoint (hU hq).1 hQ (hU hq).2.2.2.2
  }
  exact ⟨U,C,hpU,rfl,rfl,rfl⟩


/-- Actual standalone fit chart at a positive base of a real axis arch,
using the single scalar analytic family on the compact off-axis part. -/
theorem fit_chart_of_scalar_family
    {φ u : ℝ → ℝ} {t a b h : ℝ} (U : IsAxisArch φ u t a b)
    (e : FixedTopEndpoints φ t) (hh : h ∈ Ioo 0 t)
    (hends : a < e.A h ∧ e.A h < φ t ∧ φ t < e.B h ∧ e.B h < b ∧
      u (e.A h) = h ∧ u (e.B h) = h)
    {Ω : Set ℝ} (hΩ : IsOpen Ω) (hΩmem : Ioc 0 t ⊆ Ω)
    (hφ : ContDiffOn ℝ 2 φ Ω) (hφa : ContDiffAt ℝ ω φ h)
    {W : ℝ × ℝ → ℝ}
    (Wa : ∀ y ∈ Icc (e.A h) (e.B h), ContDiffAt ℝ ω W (t,y))
    (Wu : ∀ y ∈ Icc (e.A h) (e.B h), W (t,y) = u y)
    (We : ∀ y ∈ Icc (e.A h) (e.B h), ∀ᶠ q in 𝓝 (t,y),
      HasDerivAt (fun y' => W (q.1,y')) (φ (W q)-q.2) q.2)
    (Wp : ∀ᶠ x in 𝓝 t, W (x,φ x) = x) :
    ∃ S : Set (ℝ × ℝ), ∃ C : Perko.QuadraticModel.AnalyticFitChart S,
      let r := e.radius h
      (h,r) ∈ S ∧ C.M (h,r)=e.midpoint h ∧
      C.v (h,r)=FixedTopEndpoints.untanh (e.moment u h) ∧ C.slope=deriv φ := by
  obtain ⟨L,R,T,M,hTa,hMa,hT0,hM0,hLa,hRa,hL,hR,hHit,hpr,hData,hMd⟩ :=
    center_width_coordinates U e hh hends hΩ hΩmem hφ hφa Wa Wu We Wp
  let r := e.radius h
  have hr := e.radius_pos hh
  have hsub := hends.2.1.trans hends.2.2.1
  have hA : e.A h ∈ Icc (e.A h) (e.B h) := ⟨le_rfl,hsub.le⟩
  have hB : e.B h ∈ Icc (e.A h) (e.B h) := ⟨hsub.le,le_rfl⟩
  have hM' : |M (h,r)| < r := by
    rw [hM0,abs_lt]
    unfold FixedTopEndpoints.midpoint
    have hLr := e.lower h hh
    have hRr := e.upper h hh
    dsimp [r,FixedTopEndpoints.radius]
    constructor <;> linarith
  have hvD : second M (h,r)=FixedTopEndpoints.untanh (e.moment u h) :=
    (second_hasDerivAt (hMa.differentiableAt (by simp))).unique hMd
  have hvb : |second M (h,r)| < 1 := by rw [hvD]; exact FixedTopEndpoints.untanh_abs _
  have hTopDer : first (fun x => (R x-L x)/2) (t,h) ≠ 0 := by
    have H := first_hasDerivAt (((hRa.sub hLa).div_const 2).differentiableAt (by simp))
    rw [H.deriv] at hpr
    exact hpr.ne'
  obtain ⟨S,C,hS,hCM,hCv,hCs⟩ := fit_chart_of_width_germ hr hMa hTa hT0
    hLa hRa hφa
    (by rw [hL]; exact Wa _ hA) (by rw [hR]; exact Wa _ hB)
    (by rw [hL]; exact We _ hA) (by rw [hR]; exact We _ hB)
    hHit (hData.mono fun _ q => ⟨q.1,q.2.2.2⟩) hM' hvb hTopDer
  exact ⟨S,C,hS,by rw [hCM,hM0],by rw [hCv,hvD],hCs⟩

end Perko.Standard
