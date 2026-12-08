import Perko.PhysicalEndpointGerms

/-! The local width chart using physical base position. No derivative
of the inverse potential at height zero is needed. -/

namespace Perko.StandardAnalyticFlow

open Perko.Standard Perko.Residues
open OAI.QuinticLienard.PartialCalculus
open Filter Set
open scoped Topology ContDiff

noncomputable def hitRadius (A B : ℝ × ℝ → ℝ) (p : ℝ × ℝ) := (B p-A p)/2
noncomputable def hitMidpoint (F : ℝ → ℝ) (A B : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :=
  (B p+A p)/2+F p.1

structure PhysicalWidthGerm (F : ℝ → ℝ) (A B : ℝ × ℝ → ℝ) (z p : ℝ) where
  peak : ℝ × ℝ → ℝ
  midpoint : ℝ × ℝ → ℝ
  peakReg : ContDiffAt ℝ ω peak (z,hitRadius A B (z,p))
  midpointReg : ContDiffAt ℝ ω midpoint (z,hitRadius A B (z,p))
  peakAt : peak (z,hitRadius A B (z,p))=p
  midpointAt : midpoint (z,hitRadius A B (z,p))=hitMidpoint F A B (z,p)
  forward : ∀ᶠ q in 𝓝 (z,hitRadius A B (z,p)), hitRadius A B (q.1,peak q)=q.2
  backward : ∀ᶠ q in 𝓝 (z,p), peak (q.1,hitRadius A B q)=q.2
  midpoint_back : ∀ᶠ q in 𝓝 (z,p), midpoint (q.1,hitRadius A B q)=hitMidpoint F A B q
  vDom : |second midpoint (z,hitRadius A B (z,p))|<1

/-- Inverting the radius of two true analytic endpoint germs. Their
physical peak derivatives have opposite signs at a transverse axis
arc, so the inverse exists even when the axis potential is singular. -/
theorem physical_width_of_endpoint_germs
    {F : ℝ → ℝ} {A B : ℝ × ℝ → ℝ} {z p dA dB : ℝ}
    (hF : ContDiffAt ℝ ω F z)
    (ha : ContDiffAt ℝ ω A (z,p)) (hb : ContDiffAt ℝ ω B (z,p))
    (hA : HasDerivAt (fun u => A (z,u)) dA p)
    (hB : HasDerivAt (fun u => B (z,u)) dB p)
    (hOpp : dA*dB<0) :
    Nonempty (PhysicalWidthGerm F A B z p) := by
  let R := hitRadius A B
  let M := hitMidpoint F A B
  let r0 := R (z,p)
  let dR := (dB-dA)/2
  let dM := (dB+dA)/2
  have hR : ContDiffAt ℝ ω R (z,p) := (hb.sub ha).div_const 2
  have hM : ContDiffAt ℝ ω M (z,p) :=
    ((hb.add ha).div_const 2).add (hF.comp (f := Prod.fst) (g := F) (z,p) contDiffAt_fst)
  have hRd : HasDerivAt (fun u => R (z,u)) dR p := (hB.sub hA).div_const 2
  have hMd : HasDerivAt (fun u => M (z,u)) dM p := ((hB.add hA).div_const 2).add_const (F z)
  have hdiff : dM^2<dR^2 := by
    dsimp [dM,dR]
    nlinarith only [hOpp]
  have hn : dR ≠ 0 := by
    intro hz
    rw [hz,zero_pow (by decide)] at hdiff
    exact (not_lt_of_ge (sq_nonneg dM)) hdiff
  let w (q : (ℝ × ℝ) × ℝ) := R (q.1.1,q.2)-q.1.2
  have hW : ContDiffAt ℝ ω w ((z,r0),p) :=
    (hR.comp (f := fun q : (ℝ × ℝ) × ℝ => (q.1.1,q.2)) (g := R)
      ((z,r0),p) (contDiffAt_fst.fst.prodMk contDiffAt_snd)).sub contDiffAt_fst.snd
  obtain ⟨Y,hY,hY0,hYEq,hIff⟩ := transverse_hit hW (hRd.sub_const r0) hn
  have hW0 : w ((z,r0),p)=0 := sub_self r0
  have hInv : ∀ᶠ q in 𝓝 (z,r0), R (q.1,Y q)=q.2 := by
    filter_upwards [hYEq] with q hq
    change R (q.1,Y q)-q.2=w ((z,r0),p) at hq
    exact sub_eq_zero.mp (hq.trans hW0)
  have hBack : ∀ᶠ q in 𝓝 (z,p), Y (q.1,R q)=q.2 := by
    let map (q : ℝ × ℝ) := ((q.1,R q),q.2)
    have hc : ContinuousAt map (z,p) := (continuousAt_fst.prodMk hR.continuousAt).prodMk continuousAt_snd
    filter_upwards [hc.eventually hIff] with q hq
    apply hq.mp
    simp [w,map,hW0]
  let m (q : ℝ × ℝ) := M (q.1,Y q)
  have hM' : ContDiffAt ℝ ω M (z,Y (z,r0)) := by rw [hY0]; exact hM
  have hm : ContDiffAt ℝ ω m (z,r0) :=
    hM'.comp (f := fun q : ℝ × ℝ => (q.1,Y q)) (g := M) (z,r0) (contDiffAt_fst.prodMk hY)
  have hm0 : m (z,r0)=M (z,p) := by simp [m,hY0]
  have hmBack : ∀ᶠ q in 𝓝 (z,p), m (q.1,R q)=M q := by
    filter_upwards [hBack] with q hq
    simp [m,hq]
  have hYd : HasDerivAt (fun u => Y (z,u)) dR⁻¹ r0 := by
    have hYc : ContinuousAt (fun u => Y (z,u)) r0 :=
      hY.continuousAt.comp (f := fun u : ℝ => (z,u)) (g := Y)
        (continuousAt_const.prodMk continuousAt_id)
    have hD : HasDerivAt (fun u => R (z,u)) dR (Y (z,r0)) := by rw [hY0]; exact hRd
    refine HasDerivAt.of_local_left_inverse hYc hD hn ?_
    have hc : ContinuousAt (fun u : ℝ => (z,u)) r0 := continuousAt_const.prodMk continuousAt_id
    exact hc.eventually hInv
  have hmd : HasDerivAt (fun u => m (z,u)) (dM/dR) r0 := by
    have hd : HasDerivAt (fun u => M (z,u)) dM (Y (z,r0)) := by rw [hY0]; exact hMd
    simpa only [div_eq_mul_inv,Function.comp_def] using hd.comp
      (h := fun u => Y (z,u)) (h₂ := fun u => M (z,u)) r0 hYd
  have he := (second_hasDerivAt (hm.differentiableAt (by simp))).unique hmd
  have hlt : |second m (z,r0)|<1 := by
    rw [he,abs_div,div_lt_one (abs_pos.mpr hn)]
    apply (sq_lt_sq₀ (abs_nonneg _) (abs_nonneg _)).mp
    simpa only [sq_abs] using hdiff
  exact ⟨{ peak := Y
           midpoint := m
           peakReg := hY
           midpointReg := hm
           peakAt := hY0
           midpointAt := hm0
           forward := hInv
           backward := hBack
           midpoint_back := hmBack
           vDom := hlt }⟩


/-- The same analytic physical width chart can be recentered at every
nearby genuine physical base/peak pair. -/
theorem PhysicalWidthGerm.eventually_recenter
    {F : ℝ → ℝ} {A B : ℝ × ℝ → ℝ} {z p : ℝ}
    (W : PhysicalWidthGerm F A B z p)
    (hA : ContDiffAt ℝ ω A (z,p)) (hB : ContDiffAt ℝ ω B (z,p)) :
    ∀ᶠ q in 𝓝 (z,p), ∃ W' : PhysicalWidthGerm F A B q.1 q.2,
      W'.midpoint=W.midpoint ∧ W'.peak=W.peak := by
  let R := hitRadius A B
  let f (q : ℝ × ℝ) := (q.1,R q)
  have hR : ContDiffAt ℝ ω R (z,p) := (hB.sub hA).div_const 2
  have hf : ContinuousAt f (z,p) := continuousAt_fst.prodMk hR.continuousAt
  have hA := hf.eventually (W.peakReg.eventually (by simp))
  have hB := hf.eventually (W.midpointReg.eventually (by simp))
  have hC := hf.eventually W.forward.eventually_nhds
  have hD := W.backward.eventually_nhds
  have hE := W.midpoint_back.eventually_nhds
  have hv : ∀ᶠ q in 𝓝 (z,p), |second W.midpoint (f q)|<1 := by
    have hc := (second_contDiffAt W.midpointReg).continuousAt
    have hv : ∀ᶠ x in 𝓝 (z,R (z,p)), |second W.midpoint x|<1 :=
      hc.abs.eventually_lt continuousAt_const W.vDom
    exact hf.eventually hv
  filter_upwards [hA,hB,hC,hD,hE,hv,W.backward,W.midpoint_back] with q hA hB hC hD hE hv hP hM
  exact ⟨{ peak := W.peak
           midpoint := W.midpoint
           peakReg := hA
           midpointReg := hB
           peakAt := hP
           midpointAt := hM
           forward := hC
           backward := hD
           midpoint_back := hE
           vDom := hv },rfl,rfl⟩

end Perko.StandardAnalyticFlow
