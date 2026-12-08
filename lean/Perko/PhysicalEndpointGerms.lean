import Perko.PhysicalVariation
import Perko.AxisWidthLimits
import Perko.MatchingAxisWitness

/-! Actual nearby physical hits of a fixed compact half-orbit. Variation
in the axis chart occurs before inverting the potential at height zero. -/

namespace Perko.StandardAnalyticFlow

open Perko.Standard Perko.Residues
open OAI.QuinticLienard.PartialCalculus
open Filter Set
open scoped Topology ContDiff

/-- Analytic endpoint functions of the physical base position and the
physical peak position; the initial velocity at the peak is zero. -/
structure PhysicalEndpointGerm
    (f : Plane × ℝ → Plane) (k η ξ zbase p0 τ0 : ℝ) where
  time : ℝ × ℝ → ℝ
  ordinate : ℝ × ℝ → ℝ
  timeReg : ContDiffAt ℝ ω time (zbase,p0)
  ordinateReg : ContDiffAt ℝ ω ordinate (zbase,p0)
  timeAt : time (zbase,p0)=τ0
  ordinateAt : ordinate (zbase,p0)=(f ((p0,0),τ0)).2-primitiveF k η ξ zbase
  ordinateDeriv : ℝ
  ordinatePeakDer : HasDerivAt (fun p => ordinate (zbase,p)) ordinateDeriv p0
  hits : ∀ᶠ q in 𝓝 (zbase,p0), (f ((q.2,0),time q)).1=q.1
  ordinateEq : ∀ᶠ q in 𝓝 (zbase,p0),
    ordinate q=(f ((q.2,0),time q)).2-primitiveF k η ξ q.1

/-- A true compact physical-flow germ has positive trace multiplier
from the peak to any selected time; the sign can never switch. -/
theorem determinant_sign_from_peak
    {s j k η ξ p0 l u τ : ℝ} {f : Plane × ℝ → Plane}
    (h0 : (0:ℝ) ∈ Icc l u) (hτ : τ ∈ Icc l u)
    (hInit : ∀ x, f (x,0)=x)
    (hReg : ∀ v ∈ Icc l u, ContDiffAt ℝ ω f ((p0,0),v))
    (hPhys : ∀ v ∈ Icc l u, ∀ᶠ q in 𝓝 (((p0,0):Plane),v),
      HasDerivAt (fun y => f (q.1,y)) (standardField s j k η ξ (f q)) q.2)
    (hPos : ∀ v ∈ Icc l u, 0 < (f ((p0,0),v)).1) :
    let Φ (q : ℝ × ℝ) := f ((q.1,0),q.2)
    ∃ c : ℝ, 0<c ∧
      det (first Φ (p0,τ)) (standardField s j k η ξ (Φ (p0,τ))) =
        c*(-g s j p0) := by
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
    exact ⟨_,Real.exp_pos _,hw.trans (by rw [hW0])⟩
  · have hsub : Icc τ (0:ℝ) ⊆ Icc l u := fun _ hx => ⟨hτ.1.trans hx.1,hx.2.trans h0.2⟩
    have hw := scalar_trace_solution h (hWc.mono hsub) (hTc.mono hsub)
      (fun x hx => hD x (hsub (Ioo_subset_Icc_self hx)))
    let c := Real.exp (∫ v in τ..0, T v)
    have hc : 0<c := Real.exp_pos _
    have hh : W τ = c⁻¹*(-g s j p0) := by
      change W 0=c*W τ at hw
      rw [hW0] at hw
      rw [hw,←mul_assoc,inv_mul_cancel₀ hc.ne',one_mul]
    exact ⟨c⁻¹,inv_pos.mpr hc,hh⟩

/-- Construct a genuine moving physical-position endpoint germ and its
exact sign relation with the peak derivative of the potential. -/
theorem physical_endpoint_germ_from_compact
    {s j k η ξ p0 l u τ : ℝ} {f : Plane × ℝ → Plane}
    (h0 : (0:ℝ) ∈ Icc l u) (hτ : τ ∈ Icc l u)
    (hInit : ∀ x, f (x,0)=x)
    (hReg : ∀ v ∈ Icc l u, ContDiffAt ℝ ω f ((p0,0),v))
    (hPhys : ∀ v ∈ Icc l u, ∀ᶠ q in 𝓝 (((p0,0):Plane),v),
      HasDerivAt (fun y => f (q.1,y)) (standardField s j k η ξ (f q)) q.2)
    (hPos : ∀ v ∈ Icc l u, 0 < (f ((p0,0),v)).1)
    (hv : (f ((p0,0),τ)).2 ≠ 0) :
    let z := (f ((p0,0),τ)).1
    ∃ A : PhysicalEndpointGerm f k η ξ z p0 τ, ∃ c : ℝ, 0<c ∧
      A.ordinateDeriv=c*g s j p0/(f ((p0,0),τ)).2 := by
  intro z
  let zinit : Plane := (p0,0)
  have hA := hReg τ hτ
  have hD := (hPhys τ hτ).self_of_nhds
  obtain ⟨Y,hY,hY0,hOrd,hHit⟩ := moving_position_hit_in_family
    (s := s) (j := j) (k := k) (η := η) (ξ := ξ) hA hD hv (hPos τ hτ).ne'
  let lift (q : ℝ × ℝ) : Plane × ℝ := ((q.2,0),q.1)
  let T (q : ℝ × ℝ) := Y (lift q)
  let y (q : ℝ × ℝ) := (f ((q.2,0),T q)).2-primitiveF k η ξ q.1
  have hLift : ContDiffAt ℝ ω lift (z,p0) :=
    ((contDiffAt_snd.prodMk contDiffAt_const).prodMk contDiffAt_fst)
  have het : lift (z,p0)=(zinit,z) := rfl
  have hT : ContDiffAt ℝ ω T (z,p0) :=
    hY.comp (f := lift) (g := Y) (z,p0) hLift
  have hT0 : T (z,p0)=τ := by change Y (zinit,z)=τ; exact hY0
  have hHits : ∀ᶠ q in 𝓝 (z,p0), (f ((q.2,0),T q)).1=q.1 := by
    have hCont := hLift.continuousAt
    filter_upwards [hCont.eventually hHit] with q hq
    exact hq
  have hYeq : y =ᶠ[𝓝 (z,p0)] (fun q => (f ((q.2,0),T q)).2-
      primitiveF k η ξ (f ((q.2,0),T q)).1) := by
    filter_upwards [hHits] with q hq
    simp [y,hq]
  have hy : ContDiffAt ℝ ω y (z,p0) :=
    (hOrd.comp (f := lift) (g := fun q => (f (q.1,Y q)).2-
      primitiveF k η ξ (f (q.1,Y q)).1) (z,p0) hLift).congr_of_eventuallyEq hYeq
  let de := second y (z,p0)
  have hdy : HasDerivAt (fun p => y (z,p)) de p0 :=
    second_hasDerivAt (hy.differentiableAt (by simp))
  let result : PhysicalEndpointGerm f k η ξ z p0 τ :=
    { time := T, ordinate := y, timeReg := hT, ordinateReg := hy, timeAt := hT0
      ordinateAt := by simp [y,hT0]
      ordinateDeriv := de, ordinatePeakDer := hdy, hits := hHits
      ordinateEq := Filter.Eventually.of_forall (fun _ => rfl) }
  refine ⟨result,?_⟩
  obtain ⟨c,hc,hDet⟩ := determinant_sign_from_peak (s := s) (j := j) (k := k)
    (η := η) (ξ := ξ) h0 hτ hInit hReg hPhys hPos
  let Φ (q : ℝ × ℝ) := f ((q.1,0),q.2)
  have hPhi : DifferentiableAt ℝ Φ (p0,τ) :=
    (hA.comp (f := fun q : ℝ × ℝ => ((q.1,(0:ℝ)),q.2)) (g := f) (p0,τ)
      ((contDiffAt_fst.prodMk contDiffAt_const).prodMk contDiffAt_snd)).differentiableAt (by simp)
  let tEnd (p : ℝ) := T (z,p)
  have htDer : HasDerivAt tEnd (second T (z,p0)) p0 :=
    second_hasDerivAt (hT.differentiableAt (by simp))
  have hEnd : (fun p => (Φ (p,tEnd p)).1) =ᶠ[𝓝 p0] (fun _ => (Φ (p0,τ)).1) := by
    have hc : ContinuousAt (fun p : ℝ => (z,p)) p0 := continuousAt_const.prodMk continuousAt_id
    filter_upwards [hc.eventually hHits] with p hp
    exact hp
  have hF : HasDerivAt (fun v => Φ (p0,v)) (physicalLaw (g s j) (damping k η ξ) (Φ (p0,τ))) τ := hD
  have hdOrd : HasDerivAt (fun p => (Φ (p,tEnd p)).2) de p0 := by
    have hd := hdy.add_const (primitiveF k η ξ z)
    have hh : (fun p => y (z,p)+primitiveF k η ξ z) = (fun p => (Φ (p,tEnd p)).2) := by
      funext p
      simp [y,Φ,tEnd]
    rwa [hh] at hd
  have he := transverse_hit_det_identity hPhi hT0 htDer hF hEnd hdOrd
  change det (first Φ (p0,τ)) (physicalLaw (g s j) (damping k η ξ) (Φ (p0,τ)))=c*(-g s j p0) at hDet
  rw [hDet] at he
  refine ⟨c,hc,(eq_div_iff hv).2 ?_⟩
  change c*(-g s j p0)=-(Φ (p0,τ)).2*de at he
  change de*(Φ (p0,τ)).2=c*g s j p0
  linarith only [he]


/-- This physical hit germ is the unique hit close to the marked
transverse time, uniformly for nearby base and peak positions. -/
theorem PhysicalEndpointGerm.local_unique
    {s j k η ξ z p τ : ℝ} {f : Plane × ℝ → Plane}
    (L : PhysicalEndpointGerm f k η ξ z p τ)
    (hReg : ContDiffAt ℝ ω f ((p,0),τ))
    (hD : HasDerivAt (fun v => f ((p,0),v)) (standardField s j k η ξ (f ((p,0),τ))) τ)
    (hV : (f ((p,0),τ)).2≠0) :
    ∀ᶠ q in 𝓝 ((z,p),τ), ((f ((q.1.2,0),q.2)).1=q.1.1 ↔ L.time q.1=q.2) := by
  let P (q : (ℝ × ℝ) × ℝ) := (((q.1.2,(0:ℝ)):Plane),q.2)
  let B (q : (ℝ × ℝ) × ℝ) := (f (P q)).1-q.1.1
  have hPa : ContDiffAt ℝ ω P ((z,p),τ) :=
    (contDiffAt_fst.snd.prodMk contDiffAt_const).prodMk contDiffAt_snd
  have hB : ContDiffAt ℝ ω B ((z,p),τ) :=
    ((hReg.comp (f:=P) (g:=f) ((z,p),τ) hPa).fst).sub contDiffAt_fst.fst
  have hd : HasDerivAt (fun v => B ((z,p),v)) ((f ((p,0),τ)).2) τ := by
    have h : HasDerivAt (fun v => (f ((p,0),v)).1) ((f ((p,0),τ)).2) τ := hD.fst
    exact h.sub_const z
  obtain ⟨Y,hY,hY0,_,he⟩ := transverse_hit hB hd hV
  have hB0 : B ((z,p),τ)=0 := by
    have h := L.hits.self_of_nhds
    rw [L.timeAt] at h
    exact sub_eq_zero.mpr h
  have hG : L.time =ᶠ[𝓝 (z,p)] Y := by
    have ha : ContinuousAt (fun q : ℝ × ℝ => (q,L.time q)) (z,p) :=
      continuousAt_id.prodMk L.timeReg.continuousAt
    have hEq : (fun q : ℝ × ℝ => (q,L.time q)) (z,p)=((z,p),τ) := by simp [L.timeAt]
    have hE : ∀ᶠ v in 𝓝 ((fun q : ℝ × ℝ => (q,L.time q)) (z,p)),
        B v=0 ↔ Y v.1=v.2 := by
      rw [hEq]
      simpa only [hB0] using he
    filter_upwards [ha.eventually hE,L.hits] with q hq hHit
    have hh := hq.mp (by simp [B,P,hHit])
    exact hh.symm
  have hN : ∀ᶠ q in 𝓝 ((z,p),τ), L.time q.1=Y q.1 := by
    have hc : ContinuousAt (Prod.fst : (ℝ × ℝ) × ℝ → ℝ × ℝ) ((z,p),τ) :=
      continuousAt_fst
    exact hc.eventually hG
  filter_upwards [he,hN] with q hq hG
  simpa only [B,P,hB0,sub_eq_zero,hG] using hq

/-- Recenter the very same actual endpoint functions at a nearby pair. -/
theorem PhysicalEndpointGerm.eventually_recenter
    {k η ξ z p τ : ℝ} {f : Plane × ℝ → Plane}
    (L : PhysicalEndpointGerm f k η ξ z p τ) :
    ∀ᶠ q in 𝓝 (z,p), ∃ L' : PhysicalEndpointGerm f k η ξ q.1 q.2 (L.time q),
      L'.time=L.time ∧ L'.ordinate=L.ordinate := by
  filter_upwards [L.timeReg.eventually (by simp),L.ordinateReg.eventually (by simp),
    L.ordinateEq,L.hits.eventually_nhds,L.ordinateEq.eventually_nhds] with q hT hO he hI hE
  exact ⟨{ time := L.time
           ordinate := L.ordinate
           timeReg := hT
           ordinateReg := hO
           timeAt := rfl
           ordinateAt := he
           ordinateDeriv := second L.ordinate q
           ordinatePeakDer := second_hasDerivAt (hO.differentiableAt (by simp))
           hits := hI
           ordinateEq := hE },rfl,rfl⟩

end Perko.StandardAnalyticFlow
