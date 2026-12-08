import Perko.FinitePositiveArcs

namespace Perko.Standard
open Set Filter
open scoped Topology ContDiff
open OAI.QuinticLienard Perko.Residues Perko.StandardAnalyticFlow

set_option maxHeartbeats 1200000 in
/-- Local analytic scalar flow at any strictly attained positive energy.
Constructed by two transverse inverse operations on the actual physical
flow, so does not require analytic extension past the finite branch. -/
theorem local_scalar_flow {s j k η ξ z u y : ℝ}
    (hs : 0 < s) (hs1 : s < 1) (hj : 0 < j)
    (hz : s < z) (side rev : Bool) (hside : if side then 1 < z else z < 1)
    (hu : potentialV s j z = u) :
    let F := fun z => if rev then primitiveF k η ξ z else -primitiveF k η ξ z
    let φ := profile F (potentialV s j) (Ioi s) side
    let G := fun q : Perko.Plane => (φ q.1-q.2, (1:ℝ))
    ∃ f : Perko.Plane × ℝ → Perko.Plane, ContDiffAt ℝ ω f ((u,y),0) ∧
      ∀ᶠ p in 𝓝 ((u,y),(0:ℝ)),
        f (p.1,0)=p.1 ∧ HasDerivAt (fun t => f (p.1,t)) (G (f p)) p.2 := by
  intro F φ G
  let V := potentialV s j
  let F₀ := primitiveF k η ξ
  let σ : ℝ := if rev then -1 else 1
  let ordinate (p : Perko.Plane) := σ*(p.2-F₀ p.1)
  let p₀ : Perko.Plane := (u,y)
  let q₀ : Perko.Plane := (z,σ*y+F₀ z)
  let S := normalized_setup (k:=k) (η:=η) (ξ:=ξ) hs hs1 hj rev
  have hz' := hs.trans hz
  have hg : g s j z ≠ 0 := by
    cases side
    · exact (S.gLeft _ hz hside).ne
    · exact (S.gRight _ hz hside).ne'
  obtain ⟨ζ,hζ,hζz,hζV⟩ := local_potential_inverse hz' hg
  rw [hu] at hζ hζz hζV
  obtain ⟨flow,hflow,ho⟩ := local_physical_flow (s:=s) (j:=j) (k:=k) (η:=η) (ξ:=ξ)
    (show 0 < q₀.1 from hz').ne'
  let toPhys (p : Perko.Plane) := (ζ p.1,σ*p.2+F₀ (ζ p.1))
  have haζ : ContDiffAt ℝ ω (fun q : Perko.Plane => ζ q.1) p₀ :=
    hζ.comp (f:=(@Prod.fst ℝ ℝ)) (g:=ζ) p₀ contDiffAt_fst
  have hTo : ContDiffAt ℝ ω toPhys p₀ := by
    have hF : ContDiffAt ℝ ω F₀ (ζ p₀.1) := by
      change ContDiffAt ℝ ω F₀ (ζ u)
      rw [hζz]
      exact primitive_contDiffAt hz'.ne'
    exact haζ.prodMk ((contDiffAt_const.mul contDiffAt_snd).add (hF.comp (f:=fun q : Perko.Plane => ζ q.1) (g:=F₀) p₀ haζ))
  have hto : toPhys p₀ = q₀ := by change (ζ u,σ*y+F₀ (ζ u))=q₀; rw [hζz]
  let w : Perko.Plane × ℝ → Perko.Plane := fun q => flow (toPhys q.1,q.2)
  have hwc : ContDiffAt ℝ ω w (p₀,0) := by
    have H : ContDiffAt ℝ ω flow (toPhys p₀,(0:ℝ)) := by rw [hto]; exact hflow
    exact H.comp (p₀,0) ((hTo.comp (f:=(@Prod.fst Perko.Plane ℝ)) (g:=toPhys) (p₀,0) contDiffAt_fst).prodMk contDiffAt_snd)
  have hw0 : w (p₀,0) = q₀ := by unfold w; rw [hto]; exact ho.self_of_nhds.1
  have hwODE : ∀ᶠ p in 𝓝 (p₀,(0:ℝ)),
      w (p.1,0)=toPhys p.1 ∧
        HasDerivAt (fun t => w (p.1,t)) (standardField s j k η ξ (w p)) p.2 := by
    have htc : ContinuousAt (fun q : Perko.Plane × ℝ => (toPhys q.1,q.2)) (p₀,0) := by
      have hh : ContinuousAt (fun q : Perko.Plane × ℝ => toPhys q.1) (p₀,0) :=
        hTo.continuousAt.comp (f:=(@Prod.fst Perko.Plane ℝ)) (continuousAt_fst (p:=(p₀,(0:ℝ))))
      exact hh.prodMk continuousAt_snd
    have heq : (fun q : Perko.Plane × ℝ => (toPhys q.1,q.2)) (p₀,0) = (q₀,0) := by simp [hto]
    filter_upwards [htc.eventually (heq.symm ▸ ho)] with p hp
    exact ⟨hp.1,by simpa only [physical_eq_standard] using hp.2⟩
  let Y := ordinate ∘ w
  let X (p : Perko.Plane × ℝ) := V (w p).1
  have hOrd : ContDiffAt ℝ ω ordinate q₀ :=
    contDiffAt_const.mul (contDiffAt_snd.sub
      ((primitive_contDiffAt (k:=k) (η:=η) (ξ:=ξ) hz'.ne').comp
        (f:=(@Prod.fst ℝ ℝ)) q₀ contDiffAt_fst))
  have hYa : ContDiffAt ℝ ω Y (p₀,0) := (hw0.symm ▸ hOrd).comp _ hwc
  have hXa : ContDiffAt ℝ ω X (p₀,0) := by
    have hV : ContDiffAt ℝ ω V (w (p₀,0)).1 := by rw [hw0]; exact potential_contDiffAt hz'.ne'
    exact hV.comp (f:=fun q : Perko.Plane × ℝ => (w q).1) (p₀,0) hwc.fst
  have hY0 : Y (p₀,0) = y := by
    unfold Y; rw [Function.comp_apply,hw0]
    cases rev <;> simp [ordinate,σ,q₀]
  have hZw : ∀ᶠ p in 𝓝 (p₀,(0:ℝ)),
      (w p).1 ∈ Ioi s ∧ (if side then 1 < (w p).1 else (w p).1 < 1) := by
    have wc := hwc.fst.continuousAt
    have hd1 : ∀ᶠ p in 𝓝 (p₀,(0:ℝ)), s < (w p).1 :=
      continuousAt_const.eventually_lt wc (by rw [hw0]; exact hz)
    cases side
    · have hd2 := wc.eventually_lt (continuousAt_const (y:=(1:ℝ))) (by rw [hw0]; exact hside)
      exact hd1.and hd2
    · have hd2 := (continuousAt_const (y:=(1:ℝ))).eventually_lt wc (by rw [hw0]; exact hside)
      exact hd1.and hd2
  have he (q : Perko.Plane) (h : q.1 ∈ Ioi s)
      (hside' : if side then 1 < q.1 else q.1 < 1) :
      φ (V q.1) = F q.1 := by
    have hb : q.1 ∈ Branch (Ioi s) side := by
      refine ⟨h,?_⟩
      cases side <;> exact hside'.le
    unfold φ profile
    rw [Function.comp_apply,S.branchInverse_value hb]
  have hdYX : ∀ᶠ p in 𝓝 (p₀,(0:ℝ)),
      HasDerivAt (fun t => Y (p.1,t)) (-σ*g s j (w p).1) p.2 ∧
      HasDerivAt (fun t => X (p.1,t))
        ((-σ*g s j (w p).1)*(φ (X p)-Y p)) p.2 := by
    filter_upwards [hwODE,hZw] with p hp hZ
    have hpz : 0 < (w p).1 := hs.trans hZ.1
    have hzd : HasDerivAt (fun t => (w (p.1,t)).1) (w p).2 p.2 := by
      simpa [standardField] using hp.2.hasFDerivAt.fst.hasDerivAt
    have hvd : HasDerivAt (fun t => (w (p.1,t)).2)
        (-g s j (w p).1+damping k η ξ (w p).1*(w p).2) p.2 := by
      simpa [standardField] using hp.2.hasFDerivAt.snd.hasDerivAt
    have hFD := (primitiveF_deriv (k:=k) (η:=η) (ξ:=ξ) hpz).comp p.2 hzd
    have hVD := (potentialV_deriv (s:=s) (j:=j) hpz).comp p.2 hzd
    refine ⟨?_,?_⟩
    · convert ((hvd.sub hFD).const_mul σ) using 1 <;> first | rfl | ring
    · have H : φ (X p) = F (w p).1 := he (w p) hZ.1 hZ.2
      rw [H]
      convert hVD using 1
      · rfl
      · cases rev <;> dsimp [σ,F,Y,ordinate] <;> ring
  have hyder0 : HasDerivAt (fun t => Y (p₀,t)) (-σ*g s j z) 0 := by
    have hh := hdYX.self_of_nhds.1
    rwa [hw0] at hh
  have hσ : σ ≠ 0 := by cases rev <;> simp [σ]
  let J (q : (Perko.Plane × ℝ) × ℝ) := Y (q.1.1,q.2)-q.1.2
  have hJ : ContDiffAt ℝ ω J ((p₀,y),0) :=
    (hYa.comp ((p₀,y),0) (contDiffAt_fst.fst.prodMk contDiffAt_snd)).sub contDiffAt_fst.snd
  obtain ⟨τ,hτ,hτ0,hτhit₀,hτuniq₀⟩ :=
    OAI.QuinticLienard.PartialCalculus.transverse_hit hJ (hyder0.sub_const y)
      (mul_ne_zero (neg_ne_zero.mpr hσ) hg)
  have hJ0 : J ((p₀,y),0) = 0 := by unfold J; rw [hY0,sub_self]
  have hτhit : ∀ᶠ q in 𝓝 (p₀,y), Y (q.1,τ q) = q.2 := by
    filter_upwards [hτhit₀] with q h
    rw [hJ0] at h
    exact sub_eq_zero.mp h
  have hτuniq : ∀ᶠ q in 𝓝 ((p₀,y),(0:ℝ)),
      Y (q.1.1,q.2)=q.1.2 ↔ τ q.1=q.2 := by
    filter_upwards [hτuniq₀] with q h
    rw [hJ0] at h
    exact sub_eq_zero.symm.trans h
  let Q (p : Perko.Plane × ℝ) := (p.1,p.1.2+p.2)
  have hQ : ContDiffAt ℝ ω Q (p₀,0) :=
    contDiffAt_fst.prodMk (contDiffAt_fst.snd.add contDiffAt_snd)
  have hQ0 : Q (p₀,0)=(p₀,y) := by simp [Q,p₀]
  let H (p : Perko.Plane × ℝ) := (p.1,τ (Q p))
  have hH : ContDiffAt ℝ ω H (p₀,0) :=
    contDiffAt_fst.prodMk ((show ContDiffAt ℝ ω τ (Q (p₀,0)) by rwa [hQ0]).comp _ hQ)
  have hH0 : H (p₀,0)=(p₀,0) := by unfold H; rw [hQ0,hτ0]
  let f (p : Perko.Plane × ℝ) := (X (H p),(Q p).2)
  have hf : ContDiffAt ℝ ω f (p₀,0) :=
    ((show ContDiffAt ℝ ω X (H (p₀,0)) by rwa [hH0]).comp _ hH).prodMk hQ.snd
  refine ⟨f,hf,?_⟩
  have hτE : ∀ᶠ p in 𝓝 (p₀,(0:ℝ)), Y (H p) = (Q p).2 :=
    hQ.continuousAt.eventually (hQ0.symm ▸ hτhit)
  have hτnear : ∀ᶠ p in 𝓝 (p₀,(0:ℝ)), ContDiffAt ℝ ω τ (Q p) :=
    hQ.continuousAt.eventually (hQ0.symm ▸ hτ.eventually (by simp))
  have hTime : ∀ᶠ p in 𝓝 (p₀,(0:ℝ)),
      HasDerivAt (fun t => Y (p.1,t)) (-σ*g s j (w (H p)).1) (τ (Q p)) ∧
      HasDerivAt (fun t => X (p.1,t))
        ((-σ*g s j (w (H p)).1)*(φ (X (H p))-Y (H p))) (τ (Q p)) :=
    hH.continuousAt.eventually (hH0.symm ▸ hdYX)
  have hhit_init : ∀ᶠ p in 𝓝 (p₀,(0:ℝ)), τ (p.1,p.1.2) = 0 := by
    -- The implicit section clock is locally unique. The exact time-zero
    -- hit belongs to the same analytic graph.
    have hh₀ : ∀ᶠ x in 𝓝 p₀, Y (x,0) = x.2 := by
      have hc : ContinuousAt (fun x : Perko.Plane => (x,(0:ℝ))) p₀ := continuousAt_id.prodMk continuousAt_const
      filter_upwards [hc.eventually hwODE] with x hx
      unfold Y
      change ordinate (w (x,0)) = x.2
      rw [hx.1]
      cases rev <;> simp [ordinate,σ,toPhys]
    have hC : ContinuousAt (fun x : Perko.Plane => ((x,x.2),(0:ℝ))) p₀ :=
      (continuousAt_id.prodMk continuousAt_snd).prodMk continuousAt_const
    have hC0 : (fun x : Perko.Plane => ((x,x.2),(0:ℝ))) p₀ = ((p₀,y),0) := rfl
    have hInv : ∀ᶠ x in 𝓝 p₀, τ (x,x.2) = 0 := by
      filter_upwards [hC.eventually (hC0.symm ▸ hτuniq),hh₀] with x h hx
      exact h.mp hx
    exact (continuousAt_fst (p:=(p₀,(0:ℝ)))).eventually hInv
  have hτHitLocal : ∀ᶠ p in 𝓝 (p₀,(0:ℝ)),
      (fun x => Y (x.1,τ x)) =ᶠ[𝓝 (Q p)] Prod.snd :=
    hQ.continuousAt.eventually (hQ0.symm ▸ hτhit.eventually_nhds)
  have hZinit : ∀ᶠ p in 𝓝 (p₀,(0:ℝ)), w (p.1,0)=toPhys p.1 :=
    hwODE.mono fun _ H => H.1
  filter_upwards [hτE,hτHitLocal,hτnear,hTime,hhit_init,
    ((continuousAt_fst (p:=p₀)).comp (f:=(@Prod.fst Perko.Plane ℝ))
      (continuousAt_fst (p:=(p₀,(0:ℝ))))).eventually hζV,hZinit] with p he hit ha hd hτI hζI hwI
  refine ⟨?_,?_⟩
  · change (V (w (p.1,τ (Q (p.1,0)))).1,(Q (p.1,0)).2) = p.1
    have HH : Q (p.1,0) = (p.1,p.1.2) := by simp [Q]
    rw [HH,hτI,hwI]
    exact Prod.ext hζI rfl
  · let f₀ (t : ℝ) := Q (p.1,t)
    have hqD : HasDerivAt f₀ (0,1) p.2 := by
      convert (hasDerivAt_const p.2 p.1).prodMk ((hasDerivAt_id p.2).const_add p.1.2) using 1
      rfl
    have hdτ : DifferentiableAt ℝ (τ ∘ f₀) p.2 :=
      (ha.differentiableAt (by simp)).comp (f:=f₀) (g:=τ) p.2 hqD.differentiableAt
    have hpD : HasDerivAt (fun t => p.1.2+t) 1 p.2 := (hasDerivAt_id p.2).const_add p.1.2
    have heq : (fun t => Y (p.1,τ (f₀ t))) =ᶠ[𝓝 p.2] (fun t => p.1.2+t) :=
      hqD.continuousAt.eventually hit
    have hD := hd.1.comp p.2 hdτ.hasDerivAt
    have he' := hD.unique (hpD.congr_of_eventuallyEq heq)
    have hdX := hd.2.comp p.2 hdτ.hasDerivAt
    have hF := hdX.prodMk hpD
    convert hF using 1
    · rfl
    · change (φ (X (H p))-(Q p).2,(1:ℝ)) =
        ((-σ*g s j (w (H p)).1)*(φ (X (H p))-Y (H p))*deriv (τ ∘ f₀) p.2,(1:ℝ))
      rw [he,mul_right_comm,he',one_mul]


open OAI.QuinticLienard.ScalarArcs

/-- Smooth positive chart for the genuine finite standard branch up to
any strictly attained cap. Both the cap and all intermediate points
lie inside the physical domain. -/
theorem finite_profile_at {s j k η ξ zCap u : ℝ}
    (hs : 0 < s) (hs1 : s < 1) (hj : 0 < j) (hz : s < zCap)
    (side rev : Bool) (hzside : if side then 1 < zCap else zCap < 1)
    (hu : u ∈ Ioc 0 (potentialV s j zCap)) :
    ∃ z : ℝ, s < z ∧ (if side then 1 < z else z < 1) ∧ potentialV s j z = u := by
  let S := normalized_setup (k:=k) (η:=η) (ξ:=ξ) hs hs1 hj rev
  let V := potentialV s j
  have hV₁ : V 1 = 0 := S.v1
  have hC : ContinuousOn V (Ioi s) := fun z hz => (S.potential z hz).continuousAt.continuousWithinAt
  cases side
  · have hp : zCap < 1 := hzside
    obtain ⟨z,hZ,hVz⟩ := intermediate_value_Icc' hp.le (hC.mono (fun z hz' => hz.trans_le hz'.1))
      (show u ∈ Icc (V 1) (V zCap) by rw [hV₁]; exact ⟨hu.1.le,hu.2⟩)
    have H : z < 1 := lt_of_le_of_ne hZ.2 (fun he => by
      rw [he,hV₁] at hVz
      exact hu.1.ne hVz)
    exact ⟨z,hz.trans_le hZ.1,H,hVz⟩
  · have hp : 1 < zCap := hzside
    obtain ⟨z,hZ,hVz⟩ := intermediate_value_Icc hp.le (hC.mono (fun z hz' => hs1.trans_le hz'.1))
      (show u ∈ Icc (V 1) (V zCap) by rw [hV₁]; exact ⟨hu.1.le,hu.2⟩)
    have H : 1 < z := lt_of_le_of_ne hZ.1 (fun he => by
      rw [← he,hV₁] at hVz
      exact hu.1.ne hVz)
    exact ⟨z,hs1.trans_le hZ.1,H,hVz⟩

/-- Canonical finite-profile positive arcs inherit an actual analytic
two-variable scalar family along their full transverse portion. -/
theorem analytic_family_of_positive_arch
    {s j k η ξ zCap h t a b : ℝ} {u : ℝ → ℝ}
    (hs : 0 < s) (hs1 : s < 1) (hj : 0 < j) (hz : s < zCap)
    (side rev : Bool) (hzside : if side then 1 < zCap else zCap < 1)
    (hh : 0 < h) (hht : h < t) (ht : t < potentialV s j zCap)
    (A : IsArch (profile (fun z => if rev then primitiveF k η ξ z else -primitiveF k η ξ z)
      (potentialV s j) (Ioi s) side) u h t a b) :
    let φ := profile (fun z => if rev then primitiveF k η ξ z else -primitiveF k η ξ z)
      (potentialV s j) (Ioi s) side
    ∃ W : ℝ × ℝ → ℝ,
      (∀ᶠ T in 𝓝 t, W (T,φ T)=T) ∧
      ∀ y ∈ Icc a b, W (t,y)=u y ∧ ContDiffAt ℝ ω W (t,y) ∧
        ∀ᶠ q in 𝓝 (t,y), HasDerivAt (fun y' => W (q.1,y')) (φ (W q)-q.2) q.2 := by
  intro φ
  let G (x : Perko.Plane) := (φ x.1-x.2,(1:ℝ))
  let I := Ioo 0 (potentialV s j zCap)
  let U : Set Perko.Plane := Prod.fst ⁻¹' I
  let γ (y : ℝ) : Perko.Plane := (u y,y)
  have hI : IsOpen I := isOpen_Ioo
  have hU : IsOpen U := hI.preimage continuous_fst
  have hφa (x : ℝ) (hx : x ∈ I) : ContDiffAt ℝ ω φ x := by
    obtain ⟨z,hz',hside,hVz⟩ := finite_profile_at (k:=k) (η:=η) (ξ:=ξ)
      hs hs1 hj hz side rev hzside ⟨hx.1,hx.2.le⟩
    rw [← hVz]
    exact normalized_profile_contDiffAt hs hs1 hj hz' side rev hside
  have hφc : ContDiffOn ℝ 1 φ I := fun x hx => ((hφa x hx).of_le (by simp)).contDiffWithinAt
  have hG : ContDiffOn ℝ 1 G U := by
    apply ContDiffOn.prodMk _ contDiffOn_const
    exact (hφc.comp contDiff_fst.contDiffOn (fun _ hx => hx)).sub contDiff_snd.contDiffOn
  have hloc (p : Perko.Plane) (hp : p ∈ U) :
      ∃ g : Perko.Plane × ℝ → Perko.Plane, ContDiffAt ℝ ω g (p,0) ∧
      ∀ᶠ q in 𝓝 (p,(0:ℝ)), g (q.1,0)=q.1 ∧
        HasDerivAt (fun y => g (q.1,y)) (G (g q)) q.2 := by
    have hp' : p.1 ∈ I := hp
    obtain ⟨z,hz',hside,hVz⟩ := finite_profile_at (k:=k) (η:=η) (ξ:=ξ)
      hs hs1 hj hz side rev hzside ⟨hp'.1,hp'.2.le⟩
    exact local_scalar_flow hs hs1 hj hz' side rev hside hVz
  have hγc : Continuous γ := A.continuous.prodMk continuous_id
  have hγU (y : ℝ) (hy : y ∈ Icc a b) : γ y ∈ U :=
    ⟨hh.trans_le (A.range_mem y hy).1,(A.range_mem y hy).2.trans_lt ht⟩
  have hγD (y : ℝ) (hy : y ∈ Icc a b) : HasDerivAt γ (G (γ y)) y :=
    (A.equation y hy).prodMk (hasDerivAt_id y)
  obtain ⟨flow,hcont,hinit,hmatch,hana,hode⟩ :=
    OAI.QuinticLienard.GlobalODE.analytic_family_along_compact_solution G hU hG hloc
      A.lower_lt_peak A.peak_lt_upper hγc hγU hγD
  let b₀ := γ (φ t)
  let ITime := Icc (a-φ t) (b-φ t)
  let Good : Set (Perko.Plane × ℝ) :=
    {p | HasDerivAt (fun T => (flow (p.1,T)).2) (1:ℝ) p.2}
  let Tube := interior Good
  have hTube : ({b₀}:Set Perko.Plane) ×ˢ ITime ⊆ Tube := by
    rintro ⟨x,z⟩ ⟨hx,hz⟩
    have hx' : x = b₀ := hx
    subst x
    rw [mem_interior_iff_mem_nhds]
    let y := z+φ t
    have hy : y ∈ Icc a b := ⟨by dsimp [y]; linarith [hz.1],by dsimp [y]; linarith [hz.2]⟩
    have he : y-φ t=z := by dsimp [y]; ring
    have h := hode y hy
    rw [he] at h
    filter_upwards [h] with q hd
    simpa [Good,G] using hd.hasFDerivAt.snd.hasDerivAt
  obtain ⟨N,J,hNo,hJo,hN,hJ,hNJ⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_Icc isOpen_interior hTube
  have hN₀ : b₀ ∈ N := hN rfl
  have haJ : a-φ t ∈ J := hJ ⟨le_rfl,sub_le_sub_right (A.lower_lt_peak.trans A.peak_lt_upper).le _⟩
  have hbJ : b-φ t ∈ J := hJ ⟨sub_le_sub_right (A.lower_lt_peak.trans A.peak_lt_upper).le _,le_rfl⟩
  obtain ⟨l,hl,hl'⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp
    (Filter.mem_of_superset (mem_nhdsWithin_of_mem_nhds (hJo.mem_nhds haJ)) (Subset.refl J) :
      J ∈ 𝓝[<] (a-φ t))
  obtain ⟨r,hr,hr'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (mem_nhdsWithin_of_mem_nhds (hJo.mem_nhds hbJ) : J ∈ 𝓝[>] (b-φ t))
  let L := (l+(a-φ t))/2
  let R := (r+(b-φ t))/2
  have hl₂ : l < L := by dsimp [L]; linarith [show l < a-φ t from hl]
  have hL : L < a-φ t := by dsimp [L]; linarith [show l < a-φ t from hl]
  have hr₂ : R < r := by dsimp [R]; linarith [show b-φ t < r from hr]
  have hR : b-φ t < R := by dsimp [R]; linarith [show b-φ t < r from hr]
  have h0LR : (0:ℝ) ∈ Icc L R := ⟨by linarith [A.lower_lt_peak],by linarith [A.peak_lt_upper]⟩
  have hJLR : Icc L R ⊆ J := by
    intro x hx
    rcases lt_or_ge x (a-φ t) with hlx|hlx
    · exact hl' ⟨hl₂.trans_le hx.1,hlx⟩
    rcases lt_or_ge (b-φ t) x with hrx|hrx
    · exact hr' ⟨hrx,hx.2.trans_lt hr₂⟩
    · exact hJ ⟨hlx,hrx⟩
  have hOrd (x : Perko.Plane) (hx : x ∈ N) (T : ℝ) (hT : T ∈ Icc L R) :
      (flow (x,T)).2=x.2+T := by
    have hf : Continuous (fun T : ℝ => (flow (x,T)).2) :=
      hcont.snd.comp (continuous_const.prodMk continuous_id)
    have hg : Continuous (fun T : ℝ => x.2+T) := continuous_const.add continuous_id
    exact OAI.QuinticLienard.PartialCalculus.eq_of_hasDerivAt_eq_on_Icc
      hf.continuousOn hg.continuousOn (fun y hy =>
        (interior_subset (hNJ ⟨hx,hJLR hy⟩) : (x,y) ∈ Good))
      (fun y _ => (hasDerivAt_id y).const_add x.2) h0LR (by simp [hinit]) hT
  let Q (q : ℝ × ℝ) := ((q.1,φ q.1),q.2-φ q.1)
  let W (q : ℝ × ℝ) := (flow (Q q)).1
  have hQ (y : ℝ) : ContDiffAt ℝ ω Q (t,y) := by
    have hφt := hφa t ⟨hh.trans hht,ht⟩
    have hd := hφt.comp (f:=(@Prod.fst ℝ ℝ)) (g:=φ) (t,y) contDiffAt_fst
    exact (contDiffAt_fst.prodMk hd).prodMk (contDiffAt_snd.sub hd)
  have hQ0 (y : ℝ) : Q (t,y) = (γ (φ t),y-φ t) := by
    change ((t,φ t),y-φ t) = ((u (φ t),φ t),y-φ t)
    rw [A.peak]
  refine ⟨W,Filter.Eventually.of_forall (fun x => ?_),?_⟩
  · unfold W Q
    rw [sub_self,hinit]
  · intro y hy
    refine ⟨?_,?_,?_⟩
    · change (flow (Q (t,y))).1 = u y
      rw [hQ0,hmatch y hy]
    · have h := hana y hy
      exact ((hQ0 y).symm ▸ h).fst.comp (f:=Q) (t,y) (hQ y)
    · have hTime : ∀ᶠ q in 𝓝 (t,y),
          HasDerivAt (fun T => flow ((q.1,φ q.1),T))
            (G (flow (Q q))) (q.2-φ q.1) :=
        (hQ y).continuousAt.eventually ((hQ0 y).symm ▸ hode y hy)
      have hMean : ∀ᶠ q in 𝓝 (t,y), (flow (Q q)).2=q.2 := by
        have hQ₁ : (Q (t,y)).1 ∈ N := by rw [hQ0]; exact hN₀
        have hQ₂ : (Q (t,y)).2 ∈ Ioo L R := by
          rw [hQ0]
          exact ⟨hL.trans_le (sub_le_sub_right hy.1 _),(sub_le_sub_right hy.2 _).trans_lt hR⟩
        filter_upwards [(hQ y).fst.continuousAt (hNo.mem_nhds hQ₁),
          (hQ y).snd.continuousAt (Icc_mem_nhds hQ₂.1 hQ₂.2)] with q hq₁ hq₂
        have h := hOrd (Q q).1 hq₁ (Q q).2 hq₂
        change (flow (Q q)).2 = φ q.1+(q.2-φ q.1) at h
        rw [h]
        ring
      filter_upwards [hTime,hMean] with q ht hm
      have hd : HasDerivAt (fun T => (flow ((q.1,φ q.1),T)).1)
          ((G (flow (Q q))).1) (q.2-φ q.1) :=
        by simpa using ht.hasFDerivAt.fst.hasDerivAt
      have hh := hd.comp q.2 ((hasDerivAt_id q.2).sub_const (φ q.1))
      convert hh using 1
      · rfl
      · change φ (W q)-q.2 = (φ ((flow (Q q)).1)-(flow (Q q)).2)*1
        rw [hm,mul_one]

end Perko.Standard
