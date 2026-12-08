import Perko.SmallBOne
import Perko.PhysicalVariation
import Perko.SectionMap

namespace Perko.Standard
open Set Filter MeasureTheory Perko.Residues
open Perko.StandardAnalyticFlow OAI.QuinticLienard.PartialCalculus
open scoped Topology ContDiff
noncomputable section

set_option maxHeartbeats 800000 in
theorem standard_divergence_positive
    {s j k η ξ : ℝ} (hs : 0 < s) (hj : 0 < j) (hk : 0 < k)
    (hη : s < η) (hη1 : η < 1) (hξ : 1 ≤ ξ)
    {γ : ℝ → Plane} (hsol : Solves (standardField s j k η ξ) γ)
    (hstrip : ∀ t, s < (γ t).1) (hperiod : ∃ T > 0, Function.Periodic γ T)
    (hne : ∃ t, γ t ≠ γ 0) :
    ∃ t₀ T : ℝ, 0 < T ∧ Function.Periodic γ T ∧ (γ t₀).1=1 ∧ (γ t₀).2>0 ∧
      (∀ t ∈ Ioo t₀ (t₀+T), (γ t).1 = 1 → (γ t).2 ≤ 0) ∧
      (∫ t in t₀..t₀+T, damping k η ξ (γ t).1) > 0 := by
  let F := primitiveF k η ξ
  let M := StandardUnique.reverseShear F
  let φ (t : ℝ) := M (γ (-t))
  have hφ : Solves (field F (g s j)) φ := by
    intro t
    let z (t : ℝ) := (γ (-t)).1
    let v (t : ℝ) := (γ (-t)).2
    have hzd0 : HasDerivAt (fun u => (γ u).1) (v t) (-t) := by
      simpa [standardField,v] using (hsol (-t)).hasFDerivAt.fst.hasDerivAt
    have hvd0 : HasDerivAt (fun u => (γ u).2)
        (-g s j (z t)+damping k η ξ (z t)*v t) (-t) := by
      simpa [standardField,z,v] using (hsol (-t)).hasFDerivAt.snd.hasDerivAt
    have ht := (hasDerivAt_id t).neg
    have hzD : HasDerivAt z (-v t) t := by
      convert hzd0.comp t ht using 1
      · rfl
      · ring
    have hFd : HasDerivAt F (damping k η ξ (z t)) (z t) :=
      primitiveF_deriv (hs.trans (hstrip (-t)))
    have hvD := hvd0.comp t ht
    convert hzD.prodMk (hvD.neg.add (hFd.comp t hzD)) using 1
    · rfl
    · simp [field,φ,M,StandardUnique.reverseShear,z,v]
  obtain ⟨T,hT,hp⟩ := hperiod
  have hφp : Function.Periodic φ T := by
    intro t
    have he : γ (-(t+T)) = γ (-t) := by rw [neg_add,hp.neg]
    exact congrArg M he
  obtain ⟨u,hu⟩ := hne
  have hφn : φ (-u) ≠ φ 0 := by
    intro h
    exact hu ((StandardUnique.reverseShear_involutive F).injective
      (by simpa [φ] using h))
  have J : PeriodicSol (F := F) (g := g s j) (Ioi s) φ :=
    ⟨hφ,⟨T,hT,hφp⟩,⟨-u,0,hφn⟩,fun t => hstrip (-t)⟩

  let S := normalized_setup (k:=k) (η:=η) (ξ:=ξ) hs (hη.trans hη1) hj true
  obtain ⟨p,q,hjoin,hU,hL,hper⟩ := S.onePair J
  obtain ⟨PR,_,_⟩ := S.graphAndArm J.1 J.2.2.2 p
  obtain ⟨PL,_,_⟩ := S.graphAndArm J.1 J.2.2.2 q
  have hR :=
    show AxisOrder s j k η ξ from by
      by_cases hB : residueB s j k η ξ < residueC s j k η ξ*(theta s j)^2
      · exact actual_smallB_axis_order hs hj hk hη hη1 hξ hB
      · intro hS hmem p q hp hq hl hu
        exact actual_largeB_matching_axis hs hj hk hη hη1 hξ (le_of_not_gt hB) hS hmem p q hp hq hl hu
  have horder := untanh_strictMono.lt_iff_lt.mp (hR J.1 J.2.2.2 p q PR PL hL.symm hU.symm)
  let f := damping k η ξ
  have hf : ContinuousOn f (Ioi s) := by
    intro z hz
    change s < z at hz
    have hzp := hs.trans hz
    unfold f damping
    fun_prop (disch := positivity)
  have hF (z : ℝ) (hz : z ∈ Ioi s) : HasDerivAt F (f z) z := primitiveF_deriv (hs.trans hz)
  have hPR := S.graph_axis_integral J.1 J.2.2.2 PR hf hF
  have hQL := S.graph_axis_integral J.1 J.2.2.2 PL hf hF
  let CR := fun y => deriv (profile F (potentialV s j) (Ioi s) true) (potentialV s j (PR.x y))
  let CL := fun y => deriv (profile F (potentialV s j) (Ioi s) false) (potentialV s j (PL.x y))
  change (∫ y in p.lower..p.upper, CR y) = 1*(∫ t in p.first..p.last, f (φ t).1) at hPR
  change (∫ y in q.lower..q.upper, CL y) = -1*(∫ t in q.first..q.last, f (φ t).1) at hQL
  rw [←hL,←hU] at hQL
  change (((∫ y in p.lower..p.upper, CL y)+Real.log (-p.lower)-Real.log p.upper)/2) <
    (((∫ y in p.lower..p.upper, CR y)+Real.log (-p.lower)-Real.log p.upper)/2) at horder
  rw [hPR,hQL,hjoin] at horder
  have hcφ : Continuous φ := (show Differentiable ℝ φ from fun t => (J.1 t).differentiableAt).continuous
  have hc : Continuous (fun t => f (φ t).1) :=
    hf.comp_continuous hcφ.fst (fun t => J.2.2.2 t)
  have hsum := intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (μ := volume) p.first q.first) (hc.intervalIntegrable (μ := volume) q.first q.last)
  have hpPos : p.first < q.first := hjoin ▸ p.before
  have hP : 0 < q.last-p.first := sub_pos.2 (hpPos.trans q.before)
  let P := q.last-p.first
  have hγP : Function.Periodic γ P := by
    intro b
    apply (StandardUnique.reverseShear_involutive F).injective
    have he := hper.neg (-b)
    change M (γ (-(-b + -P))) = M (γ (-(-b))) at he
    simpa [neg_add,add_comm] using he
  have hPos : 0 < ∫ t in -q.last..-p.first, f (γ t).1 := by
    have hp : 0 < ∫ t in p.first..q.last, f (φ t).1 := by linarith
    change 0 < ∫ t in p.first..q.last, f (γ (-t)).1 at hp
    rw [intervalIntegral.integral_comp_neg (fun t => f (γ t).1)] at hp
    exact hp
  let t₀ := -q.first
  have hy : (γ t₀).1 = 1 := q.onFirst
  have hv : 0 < (γ t₀).2 := by
    have hh := q.signFirst
    change - (γ t₀).2 + F (γ t₀).1 < 0 at hh
    rw [hy,show F 1=0 by simp [F,primitiveF],add_zero] at hh
    exact neg_neg_iff_pos.1 hh
  have hfirst (t : ℝ) (ht : t ∈ Ioo t₀ (t₀+P)) (ha : (γ t).1 = 1) :
      (γ t).2 ≤ 0 := by
    have ht' : -t+P ∈ Ioo q.first (q.first+P) := by
      constructor <;> dsimp [t₀] at ht ⊢ <;> linarith [ht.1,ht.2]
    have he : γ (-(-t+P)) = γ t := by
      rw [show -(-t+P)=t+ -P by ring,hγP.neg]
    have haxis : (φ (-t+P)).1 = 1 := by change (γ (-(-t+P))).1 = 1; rwa [he]
    have heq : q.first+P = p.last+P := by rw [hjoin]
    have hcases : -t+P = q.last ∨ -t+P < q.last ∨ q.last < -t+P := by
      rcases lt_trichotomy (-t+P) q.last with h|h|h
      · exact Or.inr (Or.inl h)
      · exact Or.inl h
      · exact Or.inr (Or.inr h)
    rcases hcases with h|h|h
    · have hh := q.signLast
      change 0 < (φ q.last).2 at hh
      rw [←h] at hh
      change 0 < -(γ (-(-t+P))).2 + F (γ (-(-t+P))).1 at hh
      rw [he,ha,show F 1=0 by simp [F,primitiveF],add_zero] at hh
      linarith
    · have hh := q.side _ ⟨ht'.1,h⟩
      change (φ (-t+P)).1 < 1 at hh
      exact False.elim (hh.ne haxis)
    · have hm : -t+P-P ∈ Ioo p.first p.last := by
        constructor
        · dsimp [P] at h ⊢
          linarith
        · rw [hjoin]
          linarith [ht'.2]
      have hv := p.side _ hm
      have he := hper (-t+P-P)
      rw [sub_add_cancel] at he
      change 1 < (φ (-t+P-P)).1 at hv
      rw [←he,haxis] at hv
      exact False.elim ((lt_irrefl _) hv)
  have he : (∫ t in t₀..t₀+P, f (γ t).1) = ∫ t in -q.last..-p.first, f (γ t).1 := by
    have hpre : Function.Periodic (fun t => f (γ t).1) P :=
      fun t => congrArg (fun q : Plane => f q.1) (hγP t)
    have hh := hpre.intervalIntegral_add_eq t₀ (-q.last)
    rw [show -q.last+P = -p.first by dsimp [P]; ring] at hh
    exact hh
  exact ⟨t₀,P,hP,hγP,hy,hv,hfirst,he.symm ▸ hPos⟩



/-- A genuine local first return on the positive physical section. The
germ carries its actual time flow on a neighborhood of the whole periodic
segment and no earlier positive section hit. -/
structure PositiveFirstReturn (s j k η ξ v T : ℝ) where
  flow : Plane × ℝ → Plane
  time : ℝ → ℝ
  ret : ℝ → ℝ
  atZero : ∀ x, flow (x,0)=x
  atTime : time v=T
  retAt : ret v=v
  timeReg : ContDiffAt ℝ ω time v
  retDef : ∀ᶠ w in nhds v, ret w=(flow ((1,w),time w)).2
  atSection : ∀ᶠ w in nhds v, (flow ((1,w),time w)).1=1 ∧ 0<(flow ((1,w),time w)).2
  positiveTime : ∀ᶠ w in nhds v, 0<time w
  actualFlow : ∀ᶠ w in nhds v, ∀ t ∈ Icc 0 (time w),
    HasDerivAt (fun t => flow ((1,w),t)) (standardField s j k η ξ (flow ((1,w),t))) t
  firstHit : ∀ᶠ w in nhds v, ∀ t ∈ Ioo 0 (time w),
    (flow ((1,w),t)).1=1 → (flow ((1,w),t)).2≤0

theorem positive_first_return_multiplier
    {s j k η ξ : ℝ} {γ : ℝ → Plane}
    (hsol : Solves (standardField s j k η ξ) γ)
    (hpos : ∀ t, 0 < (γ t).1)
    {t₀ T : ℝ} (hT : 0 < T) (hP : Function.Periodic γ T)
    (hz : (γ t₀).1=1) (hv : 0 < (γ t₀).2)
    (hfirst : ∀ t ∈ Ioo t₀ (t₀+T), (γ t).1=1 → (γ t).2≤0) :
    ∃ R : PositiveFirstReturn s j k η ξ (γ t₀).2 T,
      HasDerivAt R.ret (Real.exp (∫ t in t₀..t₀+T, damping k η ξ (γ t).1)) (γ t₀).2 := by
  let v := (γ t₀).2
  let f := damping k η ξ
  let G := g s j
  let X := standardField s j k η ξ
  have hγ : Continuous γ := (show Differentiable ℝ γ from fun t => (hsol t).differentiableAt).continuous
  obtain ⟨flow,hfc,hzero,hfit,hreg,hode⟩ := compact_physical_family
    (show t₀-1 < t₀ by linarith) (show t₀ < t₀+T+1 by linarith)
    hγ (fun x _ => hpos x) (fun x _ => hsol x)
  have h0 : (1,v) = γ t₀ := Prod.ext hz.symm rfl
  have hflow (t : ℝ) (ht : t ∈ Icc (-1) (T+1)) : flow ((1,v),t) = γ (t₀+t) := by
    have H := hfit (t₀+t) ⟨by linarith [ht.1],by linarith [ht.2]⟩
    simpa only [h0,show t₀+t-t₀=t by ring] using H
  have hreg' (t : ℝ) (ht : t ∈ Icc (-1) (T+1)) : ContDiffAt ℝ ω flow ((1,v),t) := by
    simpa only [h0,show t₀+t-t₀=t by ring] using hreg (t₀+t) ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have hode' (t : ℝ) (ht : t ∈ Icc (-1) (T+1)) : ∀ᶠ a in nhds ((1,v),t),
      HasDerivAt (fun y => flow (a.1,y)) (X (flow a)) a.2 := by
    simpa only [h0,show t₀+t-t₀=t by ring] using hode (t₀+t) ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have hTmem : T ∈ Icc (-1:ℝ) (T+1) := ⟨by linarith,by linarith⟩
  have hEnd : flow ((1,v),T)=(1,v) := by rw [hflow T hTmem,hP t₀,h0]
  obtain ⟨τ,hτ,hτT,hret,hsec⟩ := axis_hit_in_family (hreg' T hTmem)
    (show (flow ((1,v),T)).1=1 by rw [hEnd])
    (hode' T hTmem).self_of_nhds (show (flow ((1,v),T)).2 ≠ 0 by rw [hEnd]; exact hv.ne')
  let τs := fun w => τ (1,w)
  let Φ (p : ℝ×ℝ) := flow ((1,p.1),p.2)
  let R := fun w => (Φ (w,τs w)).2
  have hτs : ContDiffAt ℝ ω τs v := hτ.comp (f := fun w => ((1:ℝ),w)) v
    (contDiffAt_const.prodMk contDiffAt_id)
  have hτv : τs v=T := hτT
  have hRv : R v=v := by dsimp [R,Φ]; rw [hτv,hEnd]
  have hSec : ∀ᶠ w in nhds v, (Φ (w,τs w)).1=1 := by
    exact ((continuousAt_const (y := (1:ℝ))).prodMk continuousAt_id).eventually hsec
  have Rreg : ContDiffAt ℝ ω R v :=
    hret.comp (f := fun w => ((1:ℝ),w)) v (contDiffAt_const.prodMk contDiffAt_id)
  have hΦ (t : ℝ) (ht : t ∈ Icc (-1) (T+1)) : ContDiffAt ℝ ω Φ (v,t) :=
    (hreg' t ht).comp (f := fun p : ℝ×ℝ => (((1:ℝ),p.1),p.2)) (v,t)
      ((contDiffAt_const.prodMk contDiffAt_fst).prodMk contDiffAt_snd)
  have hΦeq (t : ℝ) (ht : t ∈ Icc (-1) (T+1)) : ∀ᶠ p in nhds (v,t),
      HasDerivAt (fun u => Φ (p.1,u)) (X (Φ p)) p.2 := by
    have hC : ContinuousAt (fun p : ℝ×ℝ => (((1:ℝ),p.1),p.2)) (v,t) := by fun_prop
    exact hC.eventually (hode' t ht)
  have htPos (t : ℝ) (ht : t ∈ Icc 0 T) : 0 < (Φ (v,t)).1 := by
    dsimp [Φ]
    rw [hflow _ ⟨by linarith [ht.1],by linarith [ht.2]⟩]
    exact hpos _
  let W (t : ℝ) := det (first Φ (v,t)) (X (Φ (v,t)))
  let b (t : ℝ) := f (Φ (v,t)).1
  have hW (t : ℝ) (ht : t ∈ Icc 0 T) : HasDerivAt W (b t*W t) t := by
    have hm : t ∈ Icc (-1:ℝ) (T+1) := ⟨by linarith [ht.1],by linarith [ht.2]⟩
    have hp := htPos t ht
    have hg : DifferentiableAt ℝ G (Φ (v,t)).1 := by unfold G g; fun_prop (disch := positivity)
    have hb : DifferentiableAt ℝ f (Φ (v,t)).1 := by unfold f damping; fun_prop (disch := positivity)
    exact physical_parameter_det_derivative (hΦ t hm) (hΦeq t hm) hg.hasDerivAt hb.hasDerivAt
  have hb : ContinuousOn b (Icc 0 T) := by
    have hxc : ContinuousOn (fun t => (γ (t₀+t)).1) (Icc 0 T) :=
      (hγ.fst.comp (continuous_const.add continuous_id)).continuousOn
    have hf : ContinuousOn f (Ioi 0) := by
      intro z hz
      change 0 < z at hz
      unfold f damping
      fun_prop (disch := positivity)
    exact (hf.comp hxc (fun t _ => hpos _)).congr (fun t ht => by
      unfold b Φ; rw [hflow t ⟨by linarith [ht.1],by linarith [ht.2]⟩]; rfl)
  have htrace := scalar_trace_solution hT.le
    (fun t ht => (hW t ht).continuousAt.continuousWithinAt) hb
    (fun t ht => hW t (Ioo_subset_Icc_self ht))
  have hstart : W 0 = -v := by
    have he : (fun w => Φ (w,0)) = fun w => ((1:ℝ),w) := by
      funext w
      exact hzero _
    have hf := first_hasDerivAt ((hΦ 0 ⟨by linarith,by linarith⟩).differentiableAt (by simp))
    rw [he] at hf
    have hd := hf.unique ((hasDerivAt_const v (1:ℝ)).prodMk (hasDerivAt_id v))
    have hv' : Φ (v,0)=(1,v) := hzero _
    unfold W det
    rw [hd,hv']
    simp [X,standardField]
  have hend : W T = -v*deriv R v := by
    have hd := transverse_hit_det_identity ((hΦ T hTmem).differentiableAt (by simp))
      hτv (hτs.differentiableAt (by simp)).hasDerivAt (hΦeq T hTmem).self_of_nhds
      (by rw [show Φ (v,T)=(1,v) from hEnd]; exact hSec)
      (Rreg.differentiableAt (by simp)).hasDerivAt
    unfold W
    change det (first Φ (v,T)) (physicalLaw G f (Φ (v,T))) = (-v)*deriv R v
    rw [hd,show Φ (v,T)=(1,v) from hEnd]
  have hder : deriv R v = Real.exp (∫ t in t₀..t₀+T, f (γ t).1) := by
    rw [hend,hstart] at htrace
    have hx : (∫ t in 0..T, b t) = ∫ t in t₀..t₀+T, f (γ t).1 := by
      calc
        _ = ∫ t in 0..T, f (γ (t+t₀)).1 := by
          apply intervalIntegral.integral_congr
          intro t ht
          rw [uIcc_of_le hT.le] at ht
          change f (flow ((1,v),t)).1 = f (γ (t+t₀)).1
          rw [hflow t ⟨by linarith [ht.1],by linarith [ht.2]⟩,add_comm t t₀]
        _ = _ := by rw [intervalIntegral.integral_comp_add_right (f := fun t => f (γ t).1)]
                    simp [add_comm]
    rw [hx,mul_comm (Real.exp _) (-v)] at htrace
    exact mul_left_cancel₀ (neg_ne_zero.2 hv.ne') htrace
  -- The local first-hit and ODE statements are proved below from the
  -- compact time neighborhood supplied by the actual flow family.
  have hGood : ∀ᶠ w in nhds v, (∀ t ∈ Icc 0 (τs w),
      HasDerivAt (fun t => Φ (w,t)) (X (Φ (w,t))) t) ∧
      ∀ t ∈ Ioo 0 (τs w), (Φ (w,t)).1=1 → (Φ (w,t)).2≤0 := by
    have gv : 0 < v := hv
    have Od : ∀ᶠ w in nhds v, ∀ t ∈ Icc (-1:ℝ) (T+1),
        HasDerivAt (fun t => Φ (w,t)) (X (Φ (w,t))) t :=
      isCompact_Icc.eventually_forall_of_forall_eventually (fun t ht => hΦeq t ht)
    have hΦc : Continuous Φ :=
      hfc.comp (show Continuous (fun p : ℝ×ℝ => (((1:ℝ),p.1),p.2)) by fun_prop)
    have hs0 : (Φ (v,0)).2 = v := by
      have h := congrArg Prod.snd (hzero (1,v)); exact h
    have hsT : (Φ (v,T)).2 = v := by
      have h := congrArg Prod.snd hEnd; exact h
    have N0 := hΦc.snd.continuousAt (x := (v,(0:ℝ)))
      (Ioi_mem_nhds (show 0 < (Φ (v,0)).2 by rwa [hs0]))
    have NT := hΦc.snd.continuousAt (x := (v,T))
      (Ioi_mem_nhds (show 0 < (Φ (v,T)).2 by rwa [hsT]))
    rw [nhds_prod_eq] at N0 NT
    obtain ⟨U₀,hU₀,V₀,hV₀,hS₀⟩ := mem_prod_iff.1 N0
    obtain ⟨UT,hUT,VT,hVT,hST⟩ := mem_prod_iff.1 NT
    obtain ⟨a₀,b₀,hab₀,hUV₀⟩ := mem_nhds_iff_exists_Ioo_subset.1 hV₀
    obtain ⟨aT,bT,habT,hUVT⟩ := mem_nhds_iff_exists_Ioo_subset.1 hVT
    let ε := min (T/4) (min (b₀/2) ((T-aT)/2))
    have hε : 0 < ε := lt_min (by positivity) (lt_min (half_pos hab₀.2) (half_pos (sub_pos.2 habT.1)))
    have hεT : ε ≤ T/4 := min_le_left .. 
    have hε0 : ε < b₀ := by
      have hu := (min_le_right (T/4) _).trans (min_le_left (b₀/2) ((T-aT)/2))
      linarith [hab₀.2]
    have hεa : aT < T-ε := by
      have hu := (min_le_right (T/4) _).trans (min_le_right (b₀/2) ((T-aT)/2))
      linarith [habT.1]
    have hneg_axis (t : ℝ) (ht : t ∈ Ioo 0 T) (hZ : (γ (t₀+t)).1=1) :
        (γ (t₀+t)).2 < 0 := by
      have hv := hfirst (t₀+t) ⟨by linarith [ht.1],by linarith [ht.2]⟩ hZ
      apply lt_of_le_of_ne hv
      intro hzero
      let U : Set Plane := {p | 0 < p.1}
      have hs : IsOpen U := isOpen_lt continuous_const continuous_fst
      have hdiff : ContDiffOn ℝ 1 X U := SectionMap.physical_smooth s j k η ξ
      have hpJ : TuriMath.BendixsonDulac.A.IsNonconstPeriodicSolIn
          (fun p => p.2) (fun p => -G p.1+f p.1*p.2) U γ := by
        refine ⟨hsol,⟨T,hT,hP⟩,?_,fun t => hpos t⟩
        -- A nonzero time derivative at the initial section rules out constancy.
        by_contra! hconst
        have he : (fun t => (γ t).1) = fun _ => (γ t₀).1 := by
          funext t; exact congrArg Prod.fst (hconst t t₀)
        have hd : HasDerivAt (fun t => (γ t).1) v t₀ := (hsol t₀).fst
        rw [he] at hd
        exact gv.ne' (hd.unique (hasDerivAt_const _ _))
      have hg : ContDiffOn ℝ 1 (fun p : Plane => -G p.1+f p.1*p.2) U := hdiff.snd
      have he := TuriMath.BendixsonDulac.const_of_zero hs contDiff_snd.contDiffOn hg hpJ
        (s := t₀+t) ⟨hzero,by simp [hzero,hZ,G,g]⟩
      have hh : (γ t₀).2 = 0 := by rw [he t₀,hzero]
      exact gv.ne' hh
    have hMid : ∀ᶠ w in nhds v, ∀ t ∈ Icc ε (T-ε),
        (Φ (w,t)).1 ≠ 1 ∨ (Φ (w,t)).2 < 0 := by
      apply isCompact_Icc.eventually_forall_of_forall_eventually
      intro t ht
      have hti : t ∈ Ioo 0 T := ⟨hε.trans_le ht.1,ht.2.trans_lt (sub_lt_self _ hε)⟩
      by_cases H : (γ (t₀+t)).1 = 1
      · have he : (Φ (v,t)).2<0 := by
          rw [show Φ (v,t) = γ (t₀+t) from hflow t ⟨by linarith [hti.1],by linarith [hti.2]⟩]
          exact hneg_axis t hti H
        exact (hΦc.snd.continuousAt.eventually (Iio_mem_nhds he)).mono (fun _ h => Or.inr h)
      · have he : (Φ (v,t)).1≠1 := by
          rw [show Φ (v,t) = γ (t₀+t) from hflow t ⟨by linarith [hti.1],by linarith [hti.2]⟩]
          exact H
        exact (hΦc.fst.continuousAt.eventually (isOpen_ne.mem_nhds he)).mono (fun _ h => Or.inl h)
    have htlim : ∀ᶠ w in nhds v, τs w < min bT (T+1) :=
      hτs.continuousAt.eventually (Iio_mem_nhds (by rw [hτv]; exact lt_min habT.2 (by linarith)))
    filter_upwards [Od,hMid,hU₀,hUT,htlim,hSec] with w hwO hwM hw₀ hwT hwlim hwSec
    have hwI (t : ℝ) (ht : t ∈ Icc 0 (τs w)) : t ∈ Icc (-1:ℝ) (T+1) :=
      ⟨by linarith [ht.1],ht.2.trans (hwlim.le.trans (min_le_right ..))⟩
    refine ⟨fun t ht => hwO t (hwI t ht),?_⟩
    intro t ht hhit
    by_cases h₀ : t < ε
    · have hpos' (x : ℝ) (hx : x ∈ Icc 0 t) : 0 < (Φ (w,x)).2 :=
        hS₀ ⟨hw₀,hUV₀ ⟨hab₀.1.trans_le hx.1,hx.2.trans_lt (h₀.trans hε0)⟩⟩
      have hZ : StrictMonoOn (fun t => (Φ (w,t)).1) (Icc 0 t) := by
        apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (hΦc.fst.comp (continuous_const.prodMk continuous_id)).continuousOn
        intro x hx
        rw [interior_Icc] at hx
        have hd : HasDerivAt (fun t => (Φ (w,t)).1) (Φ (w,x)).2 x :=
          (hwO x (hwI x ⟨hx.1.le,hx.2.le.trans ht.2.le⟩)).fst
        change 0 < deriv (fun t => (Φ (w,t)).1) x
        rw [hd.deriv]
        exact hpos' x (Ioo_subset_Icc_self hx)
      have hh := hZ ⟨le_rfl,ht.1.le⟩ ⟨ht.1.le,le_rfl⟩ ht.1
      have H : Φ (w,0)=(1,w) := hzero _
      dsimp only at hh
      rw [H,hhit] at hh
      exact False.elim ((lt_irrefl _) hh)
    · by_cases he : t ≤ T-ε
      · exact (hwM t ⟨le_of_not_gt h₀,he⟩).resolve_left (fun H => H hhit) |>.le
      · have hpos' (x : ℝ) (hx : x ∈ Icc t (τs w)) : 0 < (Φ (w,x)).2 :=
          hST ⟨hwT,hUVT ⟨hεa.trans ((lt_of_not_ge he).trans_le hx.1),
            hx.2.trans_lt (hwlim.trans_le (min_le_left ..))⟩⟩
        have hZ : StrictMonoOn (fun t => (Φ (w,t)).1) (Icc t (τs w)) := by
          apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (hΦc.fst.comp (continuous_const.prodMk continuous_id)).continuousOn
          intro x hx
          rw [interior_Icc] at hx
          have hd : HasDerivAt (fun t => (Φ (w,t)).1) (Φ (w,x)).2 x :=
            (hwO x (hwI x ⟨ht.1.le.trans hx.1.le,hx.2.le⟩)).fst
          change 0 < deriv (fun t => (Φ (w,t)).1) x
          rw [hd.deriv]
          exact hpos' x (Ioo_subset_Icc_self hx)
        have hh := hZ ⟨le_rfl,ht.2.le⟩ ⟨ht.2.le,le_rfl⟩ ht.2
        dsimp only at hh
        rw [hhit,hwSec] at hh
        exact False.elim ((lt_irrefl _) hh)
  let out : PositiveFirstReturn s j k η ξ v T :=
    ⟨flow,τs,R,hzero,hτv,hRv,hτs,Filter.Eventually.of_forall (fun _ => rfl),
      by filter_upwards [hSec,Rreg.continuousAt.eventually (Ioi_mem_nhds (show 0 < R v by rw [hRv]; exact hv))] with w hw hp
         exact ⟨hw,hp⟩,
      hτs.continuousAt.eventually (Ioi_mem_nhds (hτv.symm ▸ hT)),
      hGood.mono fun _ h => h.1,hGood.mono fun _ h => h.2⟩
  exact ⟨out,hder ▸ (Rreg.differentiableAt (by simp)).hasDerivAt⟩


end
end Perko.Standard
