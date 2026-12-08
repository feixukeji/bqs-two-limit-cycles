import Perko.CanonicalWitnessAssembly
import Perko.GlueTimedArms
import Perko.StandardMultiplierCore
import Perko.MatchingCount

namespace Perko.StandardAnalyticFlow
open Perko.Standard Perko.Residues OAI.QuinticLienard.PartialCalculus
open Set Filter MeasureTheory
open scoped Topology ContDiff
noncomputable section

theorem determinant_exp_from_peak
    {s j k η ξ p0 l u τ : ℝ} {f : Plane × ℝ → Plane}
    (h0 : (0:ℝ) ∈ Icc l u) (hτ : τ ∈ Icc l u)
    (hInit : ∀ x, f (x,0)=x)
    (hReg : ∀ v ∈ Icc l u, ContDiffAt ℝ ω f ((p0,0),v))
    (hPhys : ∀ v ∈ Icc l u, ∀ᶠ q in 𝓝 (((p0,0):Plane),v),
      HasDerivAt (fun y => f (q.1,y)) (standardField s j k η ξ (f q)) q.2)
    (hPos : ∀ v ∈ Icc l u, 0 < (f ((p0,0),v)).1) :
    let Φ (q : ℝ × ℝ) := f ((q.1,0),q.2)
    det (first Φ (p0,τ)) (standardField s j k η ξ (Φ (p0,τ))) =
      Real.exp (∫ t in 0..τ, damping k η ξ (Φ (p0,t)).1)*(-g s j p0) := by
  intro Φ
  let W (v : ℝ) := det (first Φ (p0,v)) (standardField s j k η ξ (Φ (p0,v)))
  let T (v : ℝ) := damping k η ξ (Φ (p0,v)).1
  have hLift (v : ℝ) :
      ContDiffAt ℝ ω (fun q : ℝ × ℝ => ((q.1,(0:ℝ)),q.2)) (p0,v) :=
    (contDiffAt_fst.prodMk contDiffAt_const).prodMk contDiffAt_snd
  have hPhi (v : ℝ) (hv : v ∈ Icc l u) : ContDiffAt ℝ ω Φ (p0,v) :=
    (hReg v hv).comp (f := fun q : ℝ × ℝ => ((q.1,(0:ℝ)),q.2)) (g := f) (p0,v) (hLift v)
  have hO (v : ℝ) (hv : v ∈ Icc l u) : ∀ᶠ q in 𝓝 (p0,v),
      HasDerivAt (fun y => Φ (q.1,y)) (physicalLaw (g s j) (damping k η ξ) (Φ q)) q.2 := by
    filter_upwards [(hLift v).continuousAt.eventually (hPhys v hv)] with y hy
    exact hy
  have hLaw (v : ℝ) (hv : v ∈ Icc l u) :
      DifferentiableAt ℝ (g s j) (Φ (p0,v)).1 ∧
      DifferentiableAt ℝ (damping k η ξ) (Φ (p0,v)).1 := by
    have hn : (Φ (p0,v)).1 ≠ 0 := (hPos v hv).ne'
    constructor
    · unfold g
      fun_prop (disch := positivity)
    · unfold damping
      fun_prop (disch := positivity)
  have hD (v : ℝ) (hv : v ∈ Icc l u) : HasDerivAt W (T v*W v) v := by
    have h := hLaw v hv
    exact physical_parameter_det_derivative (hPhi v hv) (hO v hv) h.1.hasDerivAt h.2.hasDerivAt
  have hWc : ContinuousOn W (Icc l u) := fun v hv =>
    (hD v hv).continuousAt.continuousWithinAt
  have hTc : ContinuousOn T (Icc l u) := by
    intro v hv
    have hc0 : ContinuousAt (fun v : ℝ => Φ (p0,v)) v :=
      (hPhi v hv).continuousAt.comp (f := fun v : ℝ => (p0,v)) (g := Φ)
        (continuousAt_const.prodMk continuousAt_id)
    have hc : ContinuousAt (fun v : ℝ => (Φ (p0,v)).1) v := hc0.fst
    exact ((hLaw v hv).2.continuousAt.comp
      (f := fun v : ℝ => (Φ (p0,v)).1) (g := damping k η ξ) hc).continuousWithinAt
  have hJ0 : first Φ (p0,0) = (1,0) := by
    have hEq : (fun p : ℝ => Φ (p,0)) = fun p => (p,(0:ℝ)) := by
      funext p
      exact hInit (p,0)
    have hJ := first_hasDerivAt ((hPhi 0 h0).differentiableAt (by simp))
    rw [hEq] at hJ
    exact hJ.unique ((hasDerivAt_id p0).prodMk (hasDerivAt_const p0 (0:ℝ)))
  have hW0 : W 0 = -g s j p0 := by
    have hPhi0 : Φ (p0,0)=(p0,0) := hInit (p0,0)
    simp [W,hJ0,hPhi0,det,standardField]
  rcases le_total 0 τ with h | h
  · have hsub : Icc (0:ℝ) τ ⊆ Icc l u := fun _ hx => ⟨h0.1.trans hx.1,hx.2.trans hτ.2⟩
    have hw := scalar_trace_solution h (hWc.mono hsub) (hTc.mono hsub)
      (fun x hx => hD x (hsub (Ioo_subset_Icc_self hx)))
    exact hw.trans (by rw [hW0])
  · have hsub : Icc τ (0:ℝ) ⊆ Icc l u := fun _ hx => ⟨hτ.1.trans hx.1,hx.2.trans h0.2⟩
    have hw := scalar_trace_solution h (hWc.mono hsub) (hTc.mono hsub)
      (fun x hx => hD x (hsub (Ioo_subset_Icc_self hx)))
    let c := Real.exp (∫ v in τ..0, T v)
    have hc : 0<c := Real.exp_pos _
    have hh : W τ = c⁻¹*(-g s j p0) := by
      change W 0=c*W τ at hw
      rw [hW0] at hw
      rw [hw,←mul_assoc,inv_mul_cancel₀ hc.ne',one_mul]
    rw [intervalIntegral.integral_symm τ 0,Real.exp_neg]
    exact hh

/-- The ratio of the peak derivatives of the upper and lower
ordinate hits records the signed half-pass integral. -/
theorem PhysicalAxisGerms.ordinate_ratio
    {s j k η ξ a b p0 : ℝ} {z : ℝ → ℝ}
    {T : TimedAxisArc s j k η ξ a b p0 z} (G : PhysicalAxisGerms T)
    (hs : 0 < s) (_ha : a < 0) (_hb : 0 < b)
    (hends : z a=1 ∧ z b=1) (hAB : a < b) :
    let f (t : ℝ) := damping k η ξ (T.γ t).1
    b*G.upper.ordinateDeriv =
      Real.exp (∫ t in T.clock a..T.clock b, f t)* (a*G.lower.ordinateDeriv) := by
  intro f
  let P (q : ℝ × ℝ) := G.flow ((q.1,0),q.2)
  have h0 : (0:ℝ) ∈ Icc T.lo T.hi := ⟨T.lo_neg.le,T.hi_pos.le⟩
  have hτa := T.clock_mem a ⟨le_rfl,hAB.le⟩
  have hτb := T.clock_mem b ⟨hAB.le,le_rfl⟩
  have hPos (v : ℝ) (hv : v ∈ Icc T.lo T.hi) : 0 < (G.flow ((p0,0),v)).1 := by
    rw [G.actual v hv]
    exact hs.trans (T.positions v hv)
  have haV : P (p0,T.clock a)=(1,a) := by
    unfold P
    rw [G.actual _ hτa,T.realizes _ ⟨le_rfl,hAB.le⟩,hends.1]
    simp [primitiveF]
  have hbV : P (p0,T.clock b)=(1,b) := by
    unfold P
    rw [G.actual _ hτb,T.realizes _ ⟨hAB.le,le_rfl⟩,hends.2]
    simp [primitiveF]
  have EA := determinant_exp_from_peak h0 hτa G.initial G.analytic_at G.ode hPos
  have EB := determinant_exp_from_peak h0 hτb G.initial G.analytic_at G.ode hPos
  have endpoint (x : ℝ) (hx : x ∈ Icc a b) (H : PhysicalEndpointGerm G.flow k η ξ 1 p0 (T.clock x))
      (hz : P (p0,T.clock x)=(1,x)) :
      det (first P (p0,T.clock x)) (physicalLaw (g s j) (damping k η ξ) (P (p0,T.clock x))) =
        -x*H.ordinateDeriv := by
    let τ := fun p => H.time (1,p)
    have hΦ : DifferentiableAt ℝ P (p0,T.clock x) := by
      exact ((G.analytic_at _ (T.clock_mem x hx)).comp (f:=fun q : ℝ×ℝ => ((q.1,(0:ℝ)),q.2))
        (g:=G.flow) _ ((contDiffAt_fst.prodMk contDiffAt_const).prodMk contDiffAt_snd)).differentiableAt (by simp)
    have hc : ContinuousAt (fun p : ℝ => ((1:ℝ),p)) p0 := continuousAt_const.prodMk continuousAt_id
    have he : (fun p => (P (p,τ p)).1) =ᶠ[𝓝 p0] (fun _ => (P (p0,T.clock x)).1) := by
      rw [hz]
      exact hc.eventually H.hits
    have hOr : HasDerivAt (fun p => (P (p,τ p)).2) H.ordinateDeriv p0 := by
      apply H.ordinatePeakDer.congr_of_eventuallyEq
      filter_upwards [hc.eventually H.ordinateEq] with p hp
      simpa [P,τ,primitiveF] using hp.symm
    have hτ := (H.timeReg.comp (f:=fun p => ((1:ℝ),p)) p0
      (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)
    have hd := transverse_hit_det_identity hΦ H.timeAt hτ.hasDerivAt
      (G.ode _ (T.clock_mem x hx)).self_of_nhds he hOr
    exact hd.trans (by rw [hz])
  change det (first P (p0,T.clock a)) (physicalLaw (g s j) (damping k η ξ) (P (p0,T.clock a))) = _ at EA
  change det (first P (p0,T.clock b)) (physicalLaw (g s j) (damping k η ξ) (P (p0,T.clock b))) = _ at EB
  rw [endpoint a ⟨le_rfl,hAB.le⟩ G.lower haV] at EA
  rw [endpoint b ⟨hAB.le,le_rfl⟩ G.upper hbV] at EB
  have hc : ContinuousOn f (Icc T.lo T.hi) := by
    have hB : ContinuousOn (damping k η ξ) (Ioi 0) := by
      intro z hz
      change 0 < z at hz
      unfold damping
      fun_prop (disch := positivity)
    exact hB.comp T.continuous.fst.continuousOn (fun t ht => hPos t ht |> fun h => by rwa [G.actual t ht] at h)
  have hABint (t : ℝ) (ht : t ∈ Icc T.lo T.hi) : IntervalIntegrable f volume 0 t :=
    (hc.mono (by rw [uIcc]; exact Icc_subset_Icc (le_min h0.1 ht.1) (max_le h0.2 ht.2))).intervalIntegrable
  have hsum := intervalIntegral.integral_interval_sub_left (hABint _ hτb) (hABint _ hτa)
  have hchange (x : ℝ) (hx : x ∈ Icc T.lo T.hi) :
      (∫ t in 0..x,damping k η ξ (P (p0,t)).1) = ∫ t in 0..x,f t := by
    apply intervalIntegral.integral_congr
    intro t ht
    have ht' : t ∈ Icc T.lo T.hi := by
      rw [uIcc] at ht
      exact ⟨(le_min h0.1 hx.1).trans ht.1,ht.2.trans (max_le h0.2 hx.2)⟩
    change damping k η ξ (G.flow ((p0,0),t)).1 = damping k η ξ (T.γ t).1
    rw [G.actual _ ht']
  rw [hchange _ hτa] at EA
  rw [hchange _ hτb] at EB
  rw [←hsum,Real.exp_sub]
  have hne := (Real.exp_pos (∫ t in 0..T.clock a,f t)).ne'
  field_simp
  nlinarith only [congrArg (fun x => x*Real.exp (∫ t in 0..T.clock b,f t)) EA,
    congrArg (fun x => x*Real.exp (∫ t in 0..T.clock a,f t)) EB]


theorem PhysicalAxisGerms.width_derivative_formula
    {s j k η ξ a b p0 : ℝ} {z : ℝ → ℝ}
    {T : TimedAxisArc s j k η ξ a b p0 z} (G : PhysicalAxisGerms T)
    (hs : 0 < s) (ha : a < 0) (hb : 0 < b)
    (hends : z a=1 ∧ z b=1) (side : Bool)
    (hg : if side then 0<g s j p0 else g s j p0<0) :
    let l := G.lower.ordinateDeriv
    let b' := G.upper.ordinateDeriv
    (if side then l<0 ∧ 0<b' else 0<l ∧ b'<0) ∧
    second G.width.midpoint (1,(b-a)/2) = (b'+l)/(b'-l) := by
  intro l b'
  let F := primitiveF k η ξ
  let L := G.lower.ordinate
  let B := G.upper.ordinate
  let M := G.width.midpoint
  let r := hitRadius L B
  have hab := ha.trans hb
  have h0 : (0:ℝ) ∈ Icc T.lo T.hi := ⟨T.lo_neg.le,T.hi_pos.le⟩
  have hs' (v : ℝ) (hv : v ∈ Icc T.lo T.hi) : 0 < (G.flow ((p0,0),v)).1 := by
    rw [G.actual v hv]
    exact hs.trans (T.positions v hv)
  let Φ (q : ℝ × ℝ) := G.flow ((q.1,0),q.2)
  have endpoint (x : ℝ) (hx : x ∈ Icc a b) (hx1 : z x=1)
      (E : PhysicalEndpointGerm G.flow k η ξ 1 p0 (T.clock x)) :
      x*E.ordinateDeriv = g s j p0*Real.exp (∫ t in 0..T.clock x,damping k η ξ (Φ (p0,t)).1) := by
    have hτ := T.clock_mem x hx
    have hv : Φ (p0,T.clock x)=(1,x) := by
      unfold Φ
      rw [G.actual _ hτ,T.realizes _ hx,hx1]
      simp [primitiveF]
    let τ := fun p => E.time (1,p)
    have hΦ : DifferentiableAt ℝ Φ (p0,T.clock x) :=
      ((G.analytic_at _ hτ).comp (f:=fun q : ℝ×ℝ => ((q.1,(0:ℝ)),q.2))
        (g:=G.flow) _ ((contDiffAt_fst.prodMk contDiffAt_const).prodMk contDiffAt_snd)).differentiableAt (by simp)
    have hc : ContinuousAt (fun p : ℝ => ((1:ℝ),p)) p0 := continuousAt_const.prodMk continuousAt_id
    have hH : (fun p => (Φ (p,τ p)).1) =ᶠ[𝓝 p0] (fun _ => (Φ (p0,T.clock x)).1) := by
      rw [hv]
      exact hc.eventually E.hits
    have hOr : HasDerivAt (fun p => (Φ (p,τ p)).2) E.ordinateDeriv p0 := by
      apply E.ordinatePeakDer.congr_of_eventuallyEq
      filter_upwards [hc.eventually E.ordinateEq] with p hp
      simpa [Φ,τ,primitiveF] using hp.symm
    have hτd := (E.timeReg.comp (f:=fun p => ((1:ℝ),p)) p0
      (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)
    have hd := transverse_hit_det_identity hΦ E.timeAt hτd.hasDerivAt
      (G.ode _ hτ).self_of_nhds hH hOr
    have he := determinant_exp_from_peak h0 hτ G.initial G.analytic_at G.ode hs'
    change det (first Φ (p0,T.clock x)) (physicalLaw (g s j) (damping k η ξ) (Φ (p0,T.clock x))) = _ at he
    rw [hd,hv] at he
    linarith only [he]
  have haD := endpoint a ⟨le_rfl,hab.le⟩ hends.1 G.lower
  have hbD := endpoint b ⟨hab.le,le_rfl⟩ hends.2 G.upper
  have signs : if side then l<0 ∧ 0<b' else 0<l ∧ b'<0 := by
    cases side
    · constructor
      · exact pos_of_mul_neg_right (haD.symm ▸ mul_neg_of_neg_of_pos hg (Real.exp_pos _)) ha.le
      · exact neg_of_mul_neg_right (hbD.symm ▸ mul_neg_of_neg_of_pos hg (Real.exp_pos _)) hb.le
    · constructor
      · exact neg_of_mul_pos_right (haD.symm ▸ mul_pos hg (Real.exp_pos _)) ha.le
      · exact pos_of_mul_pos_right (hbD.symm ▸ mul_pos hg (Real.exp_pos _)) hb.le
  refine ⟨signs,?_⟩
  let r0 := (b-a)/2
  have hr0 : r (1,p0)=r0 := by unfold r r0 hitRadius L B; rw [G.lowerEq,G.upperEq]
  have hR : HasDerivAt (fun p => r (1,p)) ((b'-l)/2) p0 :=
    (G.upper.ordinatePeakDer.sub G.lower.ordinatePeakDer).div_const 2
  have hMn : HasDerivAt (fun p => hitMidpoint F L B (1,p)) ((b'+l)/2) p0 :=
    ((G.upper.ordinatePeakDer.add G.lower.ordinatePeakDer).div_const 2).add_const (F 1)
  have hD : HasDerivAt (fun u => M (1,u)) (second M (1,r0)) r0 := by
    rw [←hr0]
    exact second_hasDerivAt (G.width.midpointReg.differentiableAt (by simp))
  have hc : ContinuousAt (fun p : ℝ => ((1:ℝ),p)) p0 := continuousAt_const.prodMk continuousAt_id
  have hE : (fun p => M (1,r (1,p))) =ᶠ[𝓝 p0] (fun p => hitMidpoint F L B (1,p)) :=
    hc.eventually G.width.midpoint_back
  have hF : HasDerivAt (fun u => M (1,u)) (second M (1,r0)) (r (1,p0)) := hr0.symm ▸ hD
  have HE := ((hF.comp p0 hR).congr_of_eventuallyEq hE.symm).unique hMn
  have hn : b'-l ≠ 0 := by
    cases side
    · exact (sub_neg.2 (signs.2.trans signs.1)).ne
    · exact (sub_pos.2 (signs.1.trans signs.2)).ne'
  apply (eq_div_iff hn).2
  change second M (1,r0)*((b'-l)/2) = (b'+l)/2 at HE
  linarith

theorem canonical_width_derivative_from_germ
    {s j k η ξ zCap p0 t a b : ℝ}
    (hs : 0 < s) (hs1 : s<1) (hj : 0<j) (hz : s<zCap)
    (side : Bool) (hSide : if side then 1<zCap else zCap<1)
    (hp : s<p0) (hps : if side then 1<p0 else p0<1) (hV : potentialV s j p0=t)
    (ht : t ∈ Ioo 0 (potentialV s j zCap)) {u : ℝ → ℝ}
    (U : IsAxisArch (profile (fun x => -primitiveF k η ξ x) (potentialV s j) (Ioi s) side) u t a b)
    (T : TimedAxisArc s j k η ξ a b p0 (branchInverse (potentialV s j) (Ioi s) side ∘ u))
    (G : PhysicalAxisGerms T) :
    let φ := profile (fun x => -primitiveF k η ξ x) (potentialV s j) (Ioi s) side
    let M := actualMidpoint φ (potentialV s j zCap)
    HasDerivAt M (second G.width.midpoint (1,(b-a)/2)) ((b-a)/2) := by
  intro φ M
  let V := potentialV s j
  let F := primitiveF k η ξ
  let Z := branchInverse V (Ioi s) side
  let cap := V zCap
  let S := normalized_setup (k:=k) (η:=η) (ξ:=ξ) hs hs1 hj false
  have hi := (S.inverse_continuousOn_closed hz side hSide).1
  have hzlim : Tendsto Z (𝓝[>] (0:ℝ)) (𝓝 1) := by
    have h := (hi 0 ⟨le_rfl,(ht.1.trans ht.2).le⟩).mono_of_mem_nhdsWithin (Icc_mem_nhdsGT (ht.1.trans ht.2))
    change Tendsto Z _ (𝓝 (Z 0)) at h
    have h0 : Z 0=1 := S.branchInverse_of_one side
    rwa [h0] at h
  have hMatch := physical_hits_eventually_canonical hs hs1 hj hz side hSide ht.2
    hp hps hV U T G.lower G.upper G.initial G.actual G.analytic_at G.ode
  have hM : ∀ᶠ h in 𝓝[>] (0:ℝ),
      (fun p => G.lower.ordinate (Z h,p)) =ᶠ[𝓝 p0] (fun p => finiteLower φ h (V p)) ∧
      (fun p => G.upper.ordinate (Z h,p)) =ᶠ[𝓝 p0] (fun p => finiteUpper φ h (V p)) := by
    filter_upwards [hMatch,Ioo_mem_nhdsGT (ht.1.trans ht.2)] with h hm hh
    obtain ⟨z,hzs,hside,he⟩ := finite_profile_at (k:=k) (η:=η) (ξ:=ξ) hs hs1 hj hz side false hSide
      ⟨hh.1,hh.2.le⟩
    have hzD : z ∈ Branch (Ioi s) side := ⟨hzs,by cases side <;> exact hside.le⟩
    have hx : V (Z h)=h := by
      have hh := S.branchInverse_value hzD
      change Z (V z)=z at hh
      rw [show V z=h from he] at hh
      rwa [hh]
    have hC : ContinuousAt (fun p : ℝ => (Z h,p)) p0 := continuousAt_const.prodMk continuousAt_id
    have A := hC.eventually hm
    have hp (p : ℝ) (hb : G.lower.ordinate (Z h,p)=finiteLower φ (V (Z h)) (V p) ∧
        G.upper.ordinate (Z h,p)=finiteUpper φ (V (Z h)) (V p)) :
        G.lower.ordinate (Z h,p)=finiteLower φ h (V p) ∧ G.upper.ordinate (Z h,p)=finiteUpper φ h (V p) := by
      rwa [hx] at hb
    exact ⟨A.mono (fun p hh => (hp p hh).1),A.mono (fun p hh => (hp p hh).2)⟩
  have htV : V p0 ∈ Ioo 0 cap := by rw [show V p0=t from hV]; exact ht
  have hAxis := canonical_axis_ends_of_positive_germs hs hs1 hj hz side hSide
    (hs.trans hp) htV G.lower.ordinateReg G.upper.ordinateReg hzlim hM
  let L := G.lower.ordinate
  let R := G.upper.ordinate
  let r := (b-a)/2
  have hRad : hitRadius L R (1,p0)=r := by unfold hitRadius L R r; rw [G.lowerEq,G.upperEq]
  have hReg : ContDiffAt ℝ ω G.width.midpoint (1,r) := by
    rw [←hRad]
    exact G.width.midpointReg
  have hm : G.width.peak (1,r)=p0 := by rw [←hRad]; exact G.width.peakAt
  have hC : ContinuousAt (fun w => G.width.peak (1,w)) r := by
    have hR : ContDiffAt ℝ ω G.width.peak (1,r) := by rw [←hRad]; exact G.width.peakReg
    exact hR.continuousAt.comp (f:=fun w : ℝ => ((1:ℝ),w)) (continuousAt_const.prodMk continuousAt_id)
  have hc : ContinuousAt (fun w : ℝ => ((1:ℝ),w)) r := continuousAt_const.prodMk continuousAt_id
  have hAxis' : ∀ᶠ w in nhds r,
      V (G.width.peak (1,w)) ∈ Ioo 0 cap ∧
      L (1,G.width.peak (1,w))=axisLower φ (V (G.width.peak (1,w))) ∧
      R (1,G.width.peak (1,w))=axisUpper φ (V (G.width.peak (1,w))) := by
    have hEq : (fun w => G.width.peak (1,w)) r=p0 := hm
    let pmap (w : ℝ) := G.width.peak (1,w)
    have hC' : Tendsto pmap (nhds r) (nhds p0) := by
      have hh : pmap r=p0 := hm
      exact (show Tendsto pmap (nhds r) (nhds (pmap r)) from hC).mono_right (le_of_eq (congrArg nhds hh))
    exact hC'.eventually hAxis
  have hfor := G.width.forward
  rw [hRad] at hfor
  have hback := G.width.midpoint_back
  have heq : M =ᶠ[nhds r] fun w => G.width.midpoint (1,w) := by
    have hMap : ContinuousAt (fun w => ((1:ℝ),G.width.peak (1,w))) r := continuousAt_const.prodMk hC
    have hback' : ∀ᶠ w in nhds r,
        G.width.midpoint (1,hitRadius L R (1,G.width.peak (1,w))) =
          hitMidpoint F L R (1,G.width.peak (1,w)) := by
      have hh : (fun w => ((1:ℝ),G.width.peak (1,w))) r=(1,p0) := by
        change (1,G.width.peak (1,r))=(1,p0); rw [hm]
      exact hMap.eventually (hh.symm ▸ hback)
    have h0 : (fun w => ((1:ℝ),G.width.peak (1,w))) r = (1,p0) := by
      change (1,G.width.peak (1,r))=(1,p0)
      rw [hm]
    have lc : ContinuousAt L ((fun w => ((1:ℝ),G.width.peak (1,w))) r) := h0.symm ▸ G.lower.ordinateReg.continuousAt
    have rc : ContinuousAt R ((fun w => ((1:ℝ),G.width.peak (1,w))) r) := h0.symm ▸ G.upper.ordinateReg.continuousAt
    have hn₁ : ∀ᶠ w in nhds r, L (1,G.width.peak (1,w)) < 0 := by
      have hh : ContinuousAt (fun w => L (1,G.width.peak (1,w))) r :=
        lc.comp (f := fun w => ((1:ℝ),G.width.peak (1,w))) hMap
      have h0' : L (1,G.width.peak (1,r))<0 := by
        rw [hm,show L (1,p0)=a from G.lowerEq]; exact U.lowerTransverse
      exact hh.eventually (Iio_mem_nhds h0')
    have hn₂ : ∀ᶠ w in nhds r, 0 < R (1,G.width.peak (1,w)) := by
      have hh : ContinuousAt (fun w => R (1,G.width.peak (1,w))) r :=
        rc.comp (f := fun w => ((1:ℝ),G.width.peak (1,w))) hMap
      have h0' : 0<R (1,G.width.peak (1,r)) := by
        rw [hm,show R (1,p0)=b from G.upperEq]; exact U.upperTransverse
      exact hh.eventually (Ioi_mem_nhds h0')
    filter_upwards [hAxis',hc.eventually hfor,hback',hn₁,hn₂] with w hw hF hB hl hu
    let p := G.width.peak (1,w)
    have hrw : hitRadius L R (1,p)=w := hF
    have hw' : G.width.midpoint (1,hitRadius L R (1,p))=hitMidpoint F L R (1,p) := hB
    rw [hrw] at hw'
    have ht' : V p ∈ transverseTops φ cap := by
      exact ⟨hw.1,hw.2.1 ▸ hl,hw.2.2 ▸ hu⟩
    have eq : axisHalfWidth φ (V p)=w := by unfold axisHalfWidth hitRadius at *; rwa [←hw.2.1,←hw.2.2]
    have hm : selectedTop φ cap w=V p := by
      rw [←eq]
      exact ((normalized_axis_domain (k:=k) (η:=η) (ξ:=ξ) hs hs1 hj hz side false hSide).2.2.2.2.1).injOn.leftInvOn_invFunOn ht'
    change actualMidpoint φ cap w=_
    rw [actualMidpoint,hm,axisMid,←hw.2.1,←hw.2.2,hw']
    unfold hitMidpoint
    simp [F,primitiveF,p]
  exact (second_hasDerivAt (hReg.differentiableAt (by simp))).congr_of_eventuallyEq heq


theorem timed_arc_phase
    {s j k η ξ a b p0 : ℝ} {u : ℝ → ℝ} {side : Bool}
    (hs : 0 < s) (hs1 : s<1) (hj : 0<j) (hp : s<p0)
    (hps : if side then 1<p0 else p0<1) {t : ℝ} (hV : potentialV s j p0=t)
    (U : IsAxisArch (profile (fun x => -primitiveF k η ξ x) (potentialV s j) (Ioi s) side) u t a b)
    (T : TimedAxisArc s j k η ξ a b p0 (branchInverse (potentialV s j) (Ioi s) side ∘ u)) :
    T.clock a = (if side then T.hi else T.lo) ∧ T.clock b = (if side then T.lo else T.hi) ∧
    T.γ (T.clock a)=(1,a) ∧ T.γ (T.clock b)=(1,b) ∧
    (∀ v ∈ Ioo T.lo T.hi, if side then 1<(T.γ v).1 else (T.γ v).1<1) := by
  let V := potentialV s j
  let Z := branchInverse V (Ioi s) side
  let S := normalized_setup (k:=k) (η:=η) (ξ:=ξ) hs hs1 hj false
  have hab := U.lowerTransverse.trans U.upperTransverse
  have ha : a ∈ Icc a b := ⟨le_rfl,hab.le⟩
  have hb : b ∈ Icc a b := ⟨hab.le,le_rfl⟩
  have h0 : Z 0=1 := S.branchInverse_of_one side
  have haZ : Z (u a)=1 := by rw [U.lower,h0]
  have hbZ : Z (u b)=1 := by rw [U.upper,h0]
  have haF : T.γ (T.clock a)=(1,a) := by
    have h := T.realizes a ha
    change _ = (Z (u a),a+primitiveF k η ξ (Z (u a))) at h
    rwa [haZ,show primitiveF k η ξ 1=0 by simp [primitiveF],add_zero] at h
  have hbF : T.γ (T.clock b)=(1,b) := by
    have h := T.realizes b hb
    change _ = (Z (u b),b+primitiveF k η ξ (Z (u b))) at h
    rwa [hbZ,show primitiveF k η ξ 1=0 by simp [primitiveF],add_zero] at h
  have hEnds : T.clock a = (if side then T.hi else T.lo) ∧
      T.clock b = (if side then T.lo else T.hi) := by
    cases side
    · have hh := T.clock_order.1 (S.gLeft _ hp hps) ha hb hab
      simp [T.clock_lo,T.clock_hi,min_eq_left hh.le,max_eq_right hh.le]
    · have hh := T.clock_order.2 (S.gRight _ hp hps) ha hb hab
      simp [T.clock_lo,T.clock_hi,min_eq_right hh.le,max_eq_left hh.le]
  refine ⟨hEnds.1,hEnds.2,haF,hbF,?_⟩
  intro v hv
  obtain ⟨y,hy,he⟩ := T.covers v (Ioo_subset_Icc_self hv)
  have hyi : y ∈ Ioo a b := by
    refine ⟨lt_of_le_of_ne hy.1 ?_,lt_of_le_of_ne hy.2 ?_⟩
    · intro hn
      rw [←hn,hEnds.1] at he
      cases side
      · exact hv.1.ne' he.symm
      · exact hv.2.ne he.symm
    · intro hn
      rw [hn,hEnds.2] at he
      cases side
      · exact hv.2.ne he.symm
      · exact hv.1.ne' he.symm
  have hup : 0 < u y := by
    rcases le_total y (profile (fun x => -primitiveF k η ξ x) V (Ioi s) side t) with h|h
    · have hh := U.inc ⟨le_rfl,U.peak_mem.1.le⟩ ⟨hyi.1.le,h⟩ hyi.1
      rwa [U.lower] at hh
    · have hh := U.dec ⟨h,hyi.2.le⟩ ⟨U.peak_mem.2.le,le_rfl⟩ hyi.2
      rwa [U.upper] at hh
  have hU : u y ∈ Ioc 0 (V p0) := ⟨hup,(U.range_mem y hy).2.trans_eq hV.symm⟩
  obtain ⟨z,hzs,hzside,heq⟩ := finite_profile_at (k:=k) (η:=η) (ξ:=ξ)
    hs hs1 hj hp side false hps hU
  have hzB : z ∈ Branch (Ioi s) side := ⟨hzs,by cases side <;> exact hzside.le⟩
  have hzEq : Z (u y)=z := by
    rw [←show V z=u y from heq]
    exact S.branchInverse_value hzB
  rw [←he,T.realizes y hy]
  change if side then 1 < Z (u y) else Z (u y)<1
  rwa [hzEq]

theorem width_derivative_order_of_period
    {a b lR uR lL uL I_R I_L : ℝ}
    (ha : a<0) (hb : 0<b) (hlR : lR<0) (huR : 0<uR)
    (hlL : 0<lL) (huL : uL<0)
    (hR : b*uR = Real.exp (-I_R)*(a*lR))
    (hL : b*uL = Real.exp I_L*(a*lL))
    (hpos : 0<I_R+I_L) :
    (uR+lR)/(uR-lR) < (uL+lL)/(uL-lL) := by
  have hex : Real.exp (-I_R) < Real.exp I_L := Real.exp_lt_exp.2 (by linarith)
  have hProd : uR*lL < uL*lR := by
    apply lt_of_mul_lt_mul_left _ hb.le
    have h₁ := congrArg (fun x => x*lL) hR
    have h₂ := congrArg (fun x => x*lR) hL
    nlinarith only [h₁,h₂,mul_lt_mul_of_pos_right hex (mul_pos (mul_pos_of_neg_of_neg ha hlR) hlL)]
  rw [show (uL+lL)/(uL-lL)=(-uL-lL)/(-uL+lL) by
    field_simp [sub_ne_zero.2 (huL.trans hlL).ne,show -uL+lL ≠ 0 by linarith]; ring]
  apply (div_lt_div_iff₀ (sub_pos.2 (hlR.trans huR)) (by linarith)).2
  nlinarith only [hProd]


set_option maxHeartbeats 1600000 in
theorem matching_midpoint_derivs
    {s j k η ξ zr zl : ℝ} (hs : 0 < s) (hj : 0 < j) (hk : 0 < k)
    (hη : s < η) (hη1 : η < 1) (hξ : 1 ≤ ξ)
    (hzr : s<zr) (hzl : s<zl) (hRs : 1<zr) (hLs : zl<1)
    {w : ℝ} :
    let V := potentialV s j
    let F := fun z => -primitiveF k η ξ z
    let phR := profile F V (Ioi s) true
    let phL := profile F V (Ioi s) false
    let MR := actualMidpoint phR (V zr)
    let ML := actualMidpoint phL (V zl)
    w ∈ widthDomain phR (V zr) ∩ widthDomain phL (V zl) →
    MR w = ML w →
    ∃ vr vl, vr<vl ∧ HasDerivAt MR vr w ∧ HasDerivAt ML vl w := by
  intro V F phR phL MR ML hw he
  have hs1 := hη.trans hη1
  let S := normalized_setup (k:=k) (η:=η) (ξ:=ξ) hs hs1 hj false
  obtain ⟨tr,htr,hrw⟩ := hw.1
  obtain ⟨tl,htl,hlw⟩ := hw.2
  let a := axisLower phR tr
  let b := axisUpper phR tr
  have ha : a<0 := htr.2.1
  have hb : 0<b := htr.2.2
  have hab := ha.trans hb
  have hr : (b-a)/2=w := hrw
  have hrSel : selectedTop phR (V zr) w=tr := by
    rw [←hrw]
    exact ((normalized_axis_domain (k:=k) (η:=η) (ξ:=ξ) hs hs1 hj hzr true false hRs).2.2.2.2.1).injOn.leftInvOn_invFunOn htr
  have hlSel : selectedTop phL (V zl) w=tl := by
    rw [←hlw]
    exact ((normalized_axis_domain (k:=k) (η:=η) (ξ:=ξ) hs hs1 hj hzl false false hLs).2.2.2.2.1).injOn.leftInvOn_invFunOn htl
  have eqm : (a+b)/2=(axisLower phL tl+axisUpper phL tl)/2 := by
    unfold MR ML actualMidpoint at he
    rw [hrSel,hlSel] at he
    unfold axisMid at he
    dsimp [a,b]
    linarith
  have ea : axisLower phL tl=a := by dsimp [axisHalfWidth] at hlw; linarith [eqm,hr,hlw]
  have eb : axisUpper phL tl=b := by dsimp [axisHalfWidth] at hlw; linarith [eqm,hr,hlw]
  have make_arch (zCap : ℝ) (hz : s<zCap) (side : Bool)
      (hSide : if side then 1<zCap else zCap<1) {t : ℝ}
      (ht : t ∈ transverseTops (profile F V (Ioi s) side) (V zCap)) :
      let ph := profile F V (Ioi s) side
      ∃ u : ℝ → ℝ, IsAxisArch ph u t (axisLower ph t) (axisUpper ph t) := by
    intro ph
    obtain ⟨Ω,hΩ,hCover,hC⟩ := normalized_profile_open_of_top (k:=k) (η:=η) (ξ:=ξ)
      hs hs1 hj hz side false hSide
    have hφ : ContDiffOn ℝ 1 ph (Ioo 0 (V zCap)) :=
      (hC.of_le (by norm_num)).mono (fun x hx => hCover ⟨hx.1,hx.2.le⟩)
    have hφc : ContinuousOn ph (Icc 0 t) :=
      normalized_profile_contAtAxis (k:=k) (η:=η) (ξ:=ξ) hs hs1 hj hz side false hSide ht.1
    exact axis_arch_from_transverse hφ ht.1 hφc (S.profile_zero side) ht.2.1 ht.2.2
  obtain ⟨ur,UR⟩ := make_arch zr hzr true hRs htr
  obtain ⟨ul,UL⟩ := make_arch zl hzl false hLs htl
  have UR' : IsAxisArch phR ur tr a b := UR
  have UL' : IsAxisArch phL ul tl a b := by rwa [ea,eb] at UL
  obtain ⟨pr,hpr,hpsr,hVr,⟨R⟩⟩ := lift_standard_axis_arch hs hs1 hj hzr true hRs htr.1.2 UR'
  obtain ⟨pl,hpl,hpsl,hVl,⟨L⟩⟩ := lift_standard_axis_arch hs hs1 hj hzl false hLs htl.1.2 UL'
  have hrph := timed_arc_phase hs hs1 hj hpr hpsr hVr UR' R
  have hlph := timed_arc_phase hs hs1 hj hpl hpsl hVl UL' L
  have join : R.γ R.hi=L.γ L.lo := by
    have h1 := hrph.2.2.1
    have h2 := hlph.2.2.1
    rw [hrph.1] at h1; rw [hlph.1] at h2
    exact h1.trans h2.symm
  have close : L.γ L.hi=R.γ R.lo := by
    have h1 := hlph.2.2.2.1
    have h2 := hrph.2.2.2.1
    rw [hlph.2.1] at h1; rw [hrph.2.1] at h2
    exact h1.trans h2.symm
  obtain ⟨γ,hγ,hper,hP,hR,hL,hstrip⟩ := glue_timed_arms R L hs join close
  let d := R.hi-R.lo
  let T := d+(L.hi-L.lo)
  have hd : 0<d := sub_pos.2 (R.lo_neg.trans R.hi_pos)
  have hdT : d<T := lt_add_of_pos_right _ (sub_pos.2 (L.lo_neg.trans L.hi_pos))
  have first_zero : γ 0=(1,b) := by
    have hB := hrph.2.2.2.1
    rw [hrph.2.1] at hB
    have he := hR 0 ⟨le_rfl,hd.le⟩
    rw [add_zero] at he
    exact he.trans hB
  have atJoin : γ d=(1,a) := by
    have hB := hrph.2.2.1
    rw [hrph.1] at hB
    have he := hR d ⟨hd.le,le_rfl⟩
    rw [show R.lo+d=R.hi by dsimp [d]; ring] at he
    exact he.trans hB
  have noHit (t : ℝ) (ht : t ∈ Ioo 0 T) (hz : (γ t).1=1) : (γ t).2 ≤ 0 := by
    rcases lt_trichotomy t d with h|h|h
    · have hd' : R.lo+t ∈ Ioo R.lo R.hi := by dsimp [d] at h; constructor <;> linarith [ht.1,h]
      have he := hrph.2.2.2.2 _ hd'
      have h := hR t ⟨ht.1.le,h.le⟩
      rw [←h,hz] at he
      exact False.elim ((lt_irrefl (1:ℝ)) he)
    · rw [h,atJoin]; exact ha.le
    · have hd' : L.lo+(t-d) ∈ Ioo L.lo L.hi := by
        dsimp [T] at ht; constructor <;> linarith [ht.2,h]
      have he := hlph.2.2.2.2 _ hd'
      have h := hL t ⟨h.le,ht.2.le⟩
      rw [←h,hz] at he
      exact False.elim ((lt_irrefl (1:ℝ)) he)
  have hne : ∃ t, γ t ≠ γ 0 := ⟨d, by rw [atJoin,first_zero]; intro h; have e := congrArg Prod.snd h; linarith⟩
  obtain ⟨u,P,hp,hpp,hzu,hvu,hn,hpos⟩ :=
    standard_divergence_positive hs hj hk hη hη1 hξ hγ hstrip ⟨T,hP,hper⟩ hne
  have eq_period_shift (x : ℝ) : ∃ m : ℤ, x-(m:ℝ)*T ∈ Ico 0 T := by
    refine ⟨⌊x/T⌋,?_⟩
    constructor
    · have h := (le_div_iff₀ hP).1 (Int.floor_le (x/T))
      linarith
    · have h := (div_lt_iff₀ hP).1 (Int.lt_floor_add_one (x/T))
      nlinarith
  have onFirst (t : ℝ) (hz : (γ t).1=1) (hv : 0<(γ t).2) :
      ∃ m : ℤ, t=(m:ℝ)*T := by
    obtain ⟨m,hm⟩ := eq_period_shift t
    have eq := (hper.zsmul m) (t-(m:ℝ)*T)
    rw [zsmul_eq_mul,sub_add_cancel] at eq
    by_cases h0 : t-(m:ℝ)*T=0
    · exact ⟨m,by linarith⟩
    · have ht : t-(m:ℝ)*T ∈ Ioo 0 T := ⟨lt_of_le_of_ne hm.1 (Ne.symm h0),hm.2⟩
      have he := noHit _ ht (by rw [←eq]; exact hz)
      exact False.elim ((not_le_of_gt hv) (by rwa [←eq] at he))
  obtain ⟨m,hm⟩ := onFirst u hzu hvu
  have hp' : (γ (u+P)).1=1 := by rw [hpp]; exact hzu
  have hv' : 0 < (γ (u+P)).2 := by rw [hpp]; exact hvu
  obtain ⟨n,hn'⟩ := onFirst (u+P) hp' hv'
  have hP' : P=T := by
    have hmul : P=((n-m:ℤ):ℝ)*T := by push_cast; linarith
    have hposN : 0<n-m := by
      have hm0 : 0<((n-m:ℤ):ℝ)*T := by rw [←hmul]; exact hp
      have hpv : (0:ℝ)<((n-m:ℤ):ℝ) := pos_of_mul_pos_left hm0 hP.le
      exact_mod_cast hpv
    have HT : T ≤ P := by
      have h1 : (1:ℝ)≤((n-m:ℤ):ℝ) := by exact_mod_cast (show (1:ℤ)≤n-m by omega)
      nlinarith [mul_le_mul_of_nonneg_right h1 hP.le]
    -- No positive section return occurs before the selected period P.
    have H : ¬ T<P := by
      intro hh
      have hvT := hper u
      exact (not_le_of_gt (hvT.symm ▸ hvu)) (hn (u+T) ⟨by linarith,by linarith⟩
        (by rw [hvT]; exact hzu))
    exact le_antisymm (le_of_not_gt H) HT
  have Ipos : 0 < ∫ t in 0..T,damping k η ξ (γ t).1 := by
    rw [hP'] at hpos
    have h := (show Function.Periodic (fun t => damping k η ξ (γ t).1) T from fun t =>
      congrArg (fun z : Plane => damping k η ξ z.1) (hper t)).intervalIntegral_add_eq 0 u
    rw [zero_add] at h
    rwa [h]
  let f (p : Plane) := damping k η ξ p.1
  let I_R := ∫ t in R.lo..R.hi,f (R.γ t)
  let I_L := ∫ t in L.lo..L.hi,f (L.γ t)
  have split : (∫ t in 0..T,f (γ t)) = I_R+I_L := by
    have smooth : ContinuousOn f (InStrip (Ioi s)) := by
      intro x hx
      have h1 : 0<x.1 := hs.trans hx
      unfold f damping
      fun_prop (disch := positivity)
    have hcont := (smooth.comp_continuous (show Continuous γ from
      (show Differentiable ℝ γ from fun t => (hγ t).differentiableAt).continuous) (fun t => hstrip t))
    have sum := intervalIntegral.integral_add_adjacent_intervals (hcont.intervalIntegrable (μ := volume) 0 d)
      (hcont.intervalIntegrable (μ := volume) d T)
    simp only [Function.comp_apply] at sum
    rw [←sum]
    congr 1
    · calc
        _ = ∫ t in 0..d,f (R.γ (t+R.lo)) := by
          apply intervalIntegral.integral_congr
          intro t ht
          dsimp only
          rw [hR t (by rwa [uIcc_of_le hd.le] at ht),add_comm t R.lo]
        _ = I_R := by
          rw [intervalIntegral.integral_comp_add_right (f := fun t => f (R.γ t))]
          simp [I_R,d]
    · calc
        _ = ∫ t in d..T,f (L.γ (t+(L.lo-d))) := by
          apply intervalIntegral.integral_congr
          intro t ht
          dsimp only
          rw [hL t (by rwa [uIcc_of_le hdT.le] at ht),show L.lo+(t-d)=t+(L.lo-d) by ring]
        _ = I_L := by
          rw [intervalIntegral.integral_comp_add_right (f := fun t => f (L.γ t))]
          rw [show d+(L.lo-d)=L.lo by ring,show T+(L.lo-d)=L.hi by dsimp [T]; ring]
  have hI : 0<I_R+I_L := split ▸ Ipos
  have zEndsR : (branchInverse V (Ioi s) true ∘ ur) a=1 ∧
      (branchInverse V (Ioi s) true ∘ ur) b=1 := by
    simp only [Function.comp_apply,UR'.lower,UR'.upper]
    exact ⟨S.branchInverse_of_one true,S.branchInverse_of_one true⟩
  have zEndsL : (branchInverse V (Ioi s) false ∘ ul) a=1 ∧
      (branchInverse V (Ioi s) false ∘ ul) b=1 := by
    simp only [Function.comp_apply,UL'.lower,UL'.upper]
    exact ⟨S.branchInverse_of_one false,S.branchInverse_of_one false⟩
  obtain ⟨GR⟩ := axis_germs_of_timed_arc R hs ha hb zEndsR (S.gRight _ hpr hpsr).ne'
  obtain ⟨Gleft⟩ := axis_germs_of_timed_arc L hs ha hb zEndsL (S.gLeft _ hpl hpsl).ne
  have RR := GR.ordinate_ratio hs ha hb zEndsR hab
  have LL := Gleft.ordinate_ratio hs ha hb zEndsL hab
  change b*GR.upper.ordinateDeriv=Real.exp (∫ t in R.clock a..R.clock b,f (R.γ t))*(a*GR.lower.ordinateDeriv) at RR
  change b*Gleft.upper.ordinateDeriv=Real.exp (∫ t in L.clock a..L.clock b,f (L.γ t))*(a*Gleft.lower.ordinateDeriv) at LL
  have eR : (∫ t in R.clock a..R.clock b, f (R.γ t)) = -I_R := by
    rw [hrph.1,hrph.2.1]
    simpa [I_R] using
      (intervalIntegral.integral_symm (f := fun t => f (R.γ t)) R.lo R.hi)
  have eL : (∫ t in L.clock a..L.clock b, f (L.γ t)) = I_L := by
    rw [hlph.1,hlph.2.1]
    rfl
  rw [eR] at RR
  rw [eL] at LL
  have Rdf := GR.width_derivative_formula hs ha hb zEndsR true (S.gRight _ hpr hpsr)
  have Ldf := Gleft.width_derivative_formula hs ha hb zEndsL false (S.gLeft _ hpl hpsl)
  have hOrd := width_derivative_order_of_period ha hb Rdf.1.1 Rdf.1.2 Ldf.1.1 Ldf.1.2 RR LL hI
  have MRD := canonical_width_derivative_from_germ hs hs1 hj hzr true hRs hpr hpsr hVr htr.1 UR' R GR
  have MLD := canonical_width_derivative_from_germ hs hs1 hj hzl false hLs hpl hpsl hVl htl.1 UL' L Gleft
  rw [Rdf.2] at MRD
  rw [Ldf.2] at MLD
  rw [hr] at MRD MLD
  exact ⟨_,_,hOrd,MRD,MLD⟩

end
end Perko.StandardAnalyticFlow

namespace Perko.Standard

open Perko.StandardAnalyticFlow Perko.Residues
open Set Filter
open scoped Topology
noncomputable section

private theorem three_arm_cap {F g V : ℝ → ℝ} {s : ℝ} (S : Setup F g V (Ioi s))
    (hs1 : s < 1) {A₁ B₁ A₂ B₂ A₃ B₃ : ℝ} {side : Bool}
    (a : AxisArm F V (Ioi s) A₁ B₁ side) (b : AxisArm F V (Ioi s) A₂ B₂ side)
    (c : AxisArm F V (Ioi s) A₃ B₃ side) {t₁ t₂ t₃ : ℝ}
    (ha : IsAxisArch (profile F V (Ioi s) side) (V ∘ a.z) t₁ A₁ B₁)
    (hb : IsAxisArch (profile F V (Ioi s) side) (V ∘ b.z) t₂ A₂ B₂)
    (hc : IsAxisArch (profile F V (Ioi s) side) (V ∘ c.z) t₃ A₃ B₃) :
    ∃ z : ℝ, s < z ∧ (if side then 1 < z else z < 1) ∧ t₁ < V z ∧ t₂ < V z ∧ t₃ < V z := by
  let φ := profile F V (Ioi s) side
  let x₁ := a.z (φ t₁)
  let x₂ := b.z (φ t₂)
  let x₃ := c.z (φ t₃)
  have h₁ : s < x₁ := a.lives (Ioo_subset_Icc_self ha.peak_mem)
  have h₂ : s < x₂ := b.lives (Ioo_subset_Icc_self hb.peak_mem)
  have h₃ : s < x₃ := c.lives (Ioo_subset_Icc_self hc.peak_mem)
  have a₁ : V x₁=t₁ := ha.peak
  have a₂ : V x₂=t₂ := hb.peak
  have a₃ : V x₃=t₃ := hc.peak
  have f₁ := a.side _ ha.peak_mem; have f₂ := b.side _ hb.peak_mem; have f₃ := c.side _ hc.peak_mem
  cases side
  · change x₁ < 1 at f₁; change x₂ < 1 at f₂; change x₃ < 1 at f₃
    let m := min x₁ (min x₂ x₃)
    obtain ⟨z,hz,hzm⟩ := exists_between (lt_min h₁ (lt_min h₂ h₃))
    have z₁ := hzm.trans_le (min_le_left _ _)
    have z₂ := hzm.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have z₃ := hzm.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    have zside := z₁.trans f₁
    have zdom : z ∈ Branch (Ioi s) false := ⟨hz,zside.le⟩
    refine ⟨z,hz,zside,?_,?_,?_⟩
    · rw [←a₁]; exact S.branch_anti zdom ⟨h₁,f₁.le⟩ z₁
    · rw [←a₂]; exact S.branch_anti zdom ⟨h₂,f₂.le⟩ z₂
    · rw [←a₃]; exact S.branch_anti zdom ⟨h₃,f₃.le⟩ z₃
  · change 1 < x₁ at f₁; change 1 < x₂ at f₂; change 1 < x₃ at f₃
    let m := max x₁ (max x₂ x₃)
    let z := m+1
    have hm : m < z := by dsimp [z]; linarith
    have z₁ : x₁ < z := (le_max_left ..).trans_lt hm
    have z₂ : x₂ < z := ((le_max_left ..).trans (le_max_right ..)).trans_lt hm
    have z₃ : x₃ < z := ((le_max_right ..).trans (le_max_right ..)).trans_lt hm
    have zside := f₁.trans z₁
    have zdom : z ∈ Branch (Ioi s) true := ⟨hs1.trans zside,zside.le⟩
    refine ⟨z,hs1.trans zside,zside,?_,?_,?_⟩
    · rw [←a₁]; exact S.branch_mono ⟨h₁,f₁.le⟩ zdom z₁
    · rw [←a₂]; exact S.branch_mono ⟨h₂,f₂.le⟩ zdom z₂
    · rw [←a₃]; exact S.branch_mono ⟨h₃,f₃.le⟩ zdom z₃

private theorem axis_represent {s j k η ξ zcap a b t : ℝ} {side : Bool} {u : ℝ → ℝ}
    (hs : 0 < s) (hs1 : s < 1) (hj : 0 < j) (hz : s < zcap)
    (hside : if side then 1 < zcap else zcap < 1) (ht : t < potentialV s j zcap)
    (U : IsAxisArch (profile (fun z => -primitiveF k η ξ z) (potentialV s j) (Ioi s) side) u t a b) :
    let V := potentialV s j
    let φ := profile (fun z => -primitiveF k η ξ z) V (Ioi s) side
    let cap := V zcap
    (b-a)/2 ∈ widthDomain φ cap ∧ actualMidpoint φ cap ((b-a)/2) = (a+b)/2 := by
  intro V φ cap
  let G := normalized_setup (k:=k) (η:=η) (ξ:=ξ) hs hs1 hj false
  obtain ⟨Ω,ho,hΩ,hφ⟩ := normalized_profile_open_of_top (k:=k) (η:=η) (ξ:=ξ) hs hs1 hj hz side false hside
  have hh : ContDiffOn ℝ 1 φ (Ioo 0 cap) := (hφ.of_le (by norm_num)).mono (fun _ h => hΩ ⟨h.1,h.2.le⟩)
  obtain ⟨ci,mi⟩ := G.inverse_continuousOn_closed hz side hside
  have hφc : ContinuousOn φ (Icc 0 cap) := G.smoothF.continuousOn.comp ci (fun u hu => (mi hu).1)
  obtain ⟨aa,bb⟩ := U.axis_endpoints_eq ht hh (hφc.mono (Icc_subset_Icc_right ht.le)) (G.profile_zero side)
  have trans : t ∈ transverseTops φ cap := ⟨⟨U.top_pos,ht⟩,aa ▸ U.lowerTransverse,bb ▸ U.upperTransverse⟩
  have wid : axisHalfWidth φ t = (b-a)/2 := by unfold axisHalfWidth; rw [aa,bb]
  have sm := (normalized_axis_domain (k:=k) (η:=η) (ξ:=ξ) hs hs1 hj hz side false hside).2.2.2.2.1
  have hh₂ : selectedTop φ cap ((b-a)/2) = t := by rw [←wid]; exact sm.injOn.leftInvOn_invFunOn trans
  exact ⟨⟨t,trans,wid⟩,by unfold actualMidpoint axisMid; rw [hh₂,aa,bb]; ring⟩


theorem atMostOne_standard_of_actual_section
    {s j k η ξ : ℝ} (hs : 0 < s) (hj : 0 < j) (hk : 0 < k)
    (hη : s < η) (hη1 : η < 1) (hξ : 1 ≤ ξ) :
    AtMostOne (fun C => IsPeriodicOrbit (standardField s j k η ξ) C ∧ ∀ p ∈ C, s < p.1) := by
  let F := fun z => -primitiveF k η ξ z
  let V := potentialV s j
  let I := Ioi s
  let P := normalizedTransformation k η ξ false
  have hs1 := hη.trans hη1
  let S := normalized_setup (k:=k) (η:=η) (ξ:=ξ) hs hs1 hj false
  intro X Y hX hY
  have hX' := normalized_periodic_image hs false hX.2 hX.1
  have hY' := normalized_periodic_image hs false hY.2 hY.1
  obtain ⟨γ,p,_,m,J,hγ,hBp,hAp,⟨Pγ⟩⟩ := S.cycleMatch hX'.1 hX'.2
  obtain ⟨δ,q,_,n,J',hδ',hBq,hAq,⟨Pδ⟩⟩ := S.cycleMatch hY'.1 hY'.2
  have dom (side : Bool) :
      ∃ z, s < z ∧ (if side then 1 < z else z < 1) ∧
      let φ := profile F V I side
      let H := widthDomain φ (V z)
      let M := actualMidpoint φ (V z)
      (m.width ∈ H ∧ M m.width = m.midpoint) ∧
      (n.width ∈ H ∧ M n.width = n.midpoint) := by
    let am : AxisArm F V I m.A m.B side := by cases side; exact m.L; exact m.R
    let an : AxisArm F V I n.A n.B side := by cases side; exact n.L; exact n.R
    obtain ⟨u,hu⟩ := S.arm_isAxisArch am m.Aneg m.Bpos
    obtain ⟨v,hv⟩ := S.arm_isAxisArch an n.Aneg n.Bpos
    obtain ⟨z,hz,hside,hu',hv',_⟩ := three_arm_cap S hs1 am an an hu hv hv
    refine ⟨z,hz,hside,?_,?_⟩
    · simpa only [CycleMatch.width,CycleMatch.midpoint,add_comm] using (axis_represent hs hs1 hj hz hside hu' hu)
    · simpa only [CycleMatch.width,CycleMatch.midpoint,add_comm] using (axis_represent hs hs1 hj hz hside hv' hv)
  obtain ⟨zR,hzR,hR,rm,rn⟩ := dom true
  obtain ⟨zL,hzL,hL,lm,ln⟩ := dom false
  let R := profile F V I true
  let L := profile F V I false
  let MR := actualMidpoint R (V zR)
  let ML := actualMidpoint L (V zL)
  let D := widthDomain R (V zR) ∩ widthDomain L (V zL)
  have DR := (normalized_axis_domain (k:=k) (η:=η) (ξ:=ξ) hs hs1 hj hzR true false hR).2.2.2.2.2
  have DL := (normalized_axis_domain (k:=k) (η:=η) (ξ:=ξ) hs hs1 hj hzL false false hL).2.2.2.2.2
  let supply := canonicalWitnessSupply (k:=k) (η:=η) (ξ:=ξ) hs hs1 hj
  have hmR : ContinuousOn MR D := by
    intro w hw
    obtain ⟨W⟩ := supply zR hzR true hR w hw.1
    exact W.axis.midpoint_derivative.continuousAt.continuousWithinAt
  have hmL : ContinuousOn ML D := by
    intro w hw
    obtain ⟨W⟩ := supply zL hzL false hL w hw.2
    exact W.axis.midpoint_derivative.continuousAt.continuousWithinAt
  let Δ := MR - ML
  have cross (w : ℝ) (hw : w ∈ D) (h : Δ w=0) :
      ∃ d < 0, HasDerivAt Δ d w := by
    have he : MR w=ML w := sub_eq_zero.1 h
    obtain ⟨a,b,hab,ha,hb⟩ := matching_midpoint_derivs hs hj hk hη hη1 hξ hzR hzL hR hL hw he
    exact ⟨_,sub_neg.2 hab,ha.sub hb⟩
  have hr : m.width=n.width := by
    have mD : m.width ∈ D := ⟨rm.1,lm.1⟩
    have nD : n.width ∈ D := ⟨rn.1,ln.1⟩
    have m0 : Δ m.width=0 := sub_eq_zero.2 (rm.2.trans lm.2.symm)
    have n0 : Δ n.width=0 := sub_eq_zero.2 (rn.2.trans ln.2.symm)
    by_contra hn
    rcases lt_or_gt_of_ne hn with hh|hh
    · exact HalfOrbits.strictDowncross_no_two (DR.2.inter DL.2) (hmR.sub hmL) cross mD nD hh m0 n0
    · exact HalfOrbits.strictDowncross_no_two (DR.2.inter DL.2) (hmR.sub hmL) cross nD mD hh n0 m0
  apply Set.image_injective.mpr (normalizedTransformation_injective k η ξ false)
  rw [←hγ,←hδ']
  exact S.width_injective J J' Pγ Pδ (by simpa [hBp,hAp,hBq,hAq,CycleMatch.width] using hr)

end
end Perko.Standard
