import Perko.AxisArchAtlas
import Perko.LiftStandardAxisArch
import Perko.PhysicalWidthGerm

namespace Perko.StandardAnalyticFlow
open Perko.Standard Perko.Residues
open Set Filter
open scoped Topology ContDiff
open OAI.QuinticLienard.ScalarArcs

/-- Uniform physical endpoint functions identify the entire local germ of
the width-indexed midpoint, once their positive-height restrictions are
known to be the two genuine canonical finite-half-arch endpoints. -/
theorem physical_width_matches_canonical
    {s j k η ξ zCap h t z p : ℝ} (hs : 0 < s) (hs1 : s < 1)
    (hj : 0 < j) (hzCap : s < zCap) (side rev : Bool)
    (hSideCap : if side then 1 < zCap else zCap < 1)
    (hh : 0 < h) (hht : h < t) (ht : t < potentialV s j zCap)
    (hz : s < z) (hSideZ : if side then 1 < z else z < 1) (hVz : potentialV s j z = h) (hVp : potentialV s j p = t)
    {L R : ℝ × ℝ → ℝ}
    (germ : PhysicalWidthGerm (fun x => if rev then -primitiveF k η ξ x else primitiveF k η ξ x)
      L R z p)
    (ends : ∀ᶠ q in 𝓝 (z,p),
      L q=finiteLower (profile (fun x => if rev then primitiveF k η ξ x else -primitiveF k η ξ x)
        (potentialV s j) (Ioi s) side) (potentialV s j q.1) (potentialV s j q.2) ∧
      R q=finiteUpper (profile (fun x => if rev then primitiveF k η ξ x else -primitiveF k η ξ x)
        (potentialV s j) (Ioi s) side) (potentialV s j q.1) (potentialV s j q.2))
    (hP : 0 < p) :
    let φ := profile (fun x => if rev then primitiveF k η ξ x else -primitiveF k η ξ x)
      (potentialV s j) (Ioi s) side
    hitRadius L R (z,p)=finiteRadius φ h t ∧
      (fun w => canonicalMidpoint φ (potentialV s j zCap) (h,w)) =ᶠ[𝓝 (finiteRadius φ h t)]
        (fun w => germ.midpoint (z,w)) := by
  intro φ
  let cap := potentialV s j zCap
  let r := hitRadius L R (z,p)
  have hC := ends.self_of_nhds
  change L (z,p)=finiteLower φ (potentialV s j z) (potentialV s j p) ∧
    R (z,p)=finiteUpper φ (potentialV s j z) (potentialV s j p) at hC
  rw [hVz,hVp] at hC
  have hr : r=finiteRadius φ h t := by unfold r hitRadius finiteRadius; rw [hC.1,hC.2]
  refine ⟨hr,?_⟩
  rw [← hr]
  have hp : ContinuousAt (fun w : ℝ => (z,w)) r := continuousAt_const.prodMk continuousAt_id
  have hpA : ContinuousAt (fun w : ℝ => germ.peak (z,w)) r := germ.peakReg.continuousAt.comp hp
  have hpB : ContinuousAt (fun w : ℝ => (z,germ.peak (z,w))) r := continuousAt_const.prodMk hpA
  have hpE : (fun w : ℝ => (z,germ.peak (z,w))) r = (z,p) := by change (z,germ.peak (z,r))=(z,p); rw [show germ.peak (z,r)=p from germ.peakAt]
  have hpr : ContinuousAt (fun w => potentialV s j (germ.peak (z,w))) r := by
    have ha : ContinuousAt (potentialV s j) (germ.peak (z,r)) := by rw [show germ.peak (z,r)=p from germ.peakAt]; exact (potentialV_deriv hP).continuousAt
    exact ha.comp (f:=fun w : ℝ => germ.peak (z,w)) hpA
  have ht' : ∀ᶠ w in 𝓝 r, potentialV s j (germ.peak (z,w)) ∈ Ioo h cap := by
    apply hpr
    have H : potentialV s j (germ.peak (z,r))=t := by rw [show germ.peak (z,r)=p from germ.peakAt,hVp]
    change Ioo h cap ∈ 𝓝 (potentialV s j (germ.peak (z,r)))
    rw [H]
    exact Ioo_mem_nhds hht ht
  have hM : ∀ᶠ w in 𝓝 r, germ.midpoint (z,w)=hitMidpoint
     (fun x => if rev then -primitiveF k η ξ x else primitiveF k η ξ x) L R (z,germ.peak (z,w)) := by
    filter_upwards [hpB.eventually (hpE.symm ▸ germ.midpoint_back),hp.eventually germ.forward] with w hw hR
    change hitRadius L R (z,germ.peak (z,w))=w at hR
    change germ.midpoint (z,hitRadius L R (z,germ.peak (z,w)))=_ at hw
    rwa [hR] at hw
  filter_upwards [hpB.eventually (hpE.symm ▸ ends),hp.eventually germ.forward,ht',hM]
    with w hE hR hT hM
  let T := potentialV s j (germ.peak (z,w))
  have hcL : L (z,germ.peak (z,w))=finiteLower φ h T := by simpa only [T,hVz] using hE.1
  have hcR : R (z,germ.peak (z,w))=finiteUpper φ h T := by simpa only [T,hVz] using hE.2
  have hrad : finiteRadius φ h T=w := by
    unfold finiteRadius
    rw [← hcL,← hcR]
    exact hR
  have htC : canonicalTop φ cap (h,w)=T := by
    have hx : ∃ q ∈ Ioo h cap, finiteRadius φ h q=w := ⟨T,hT,hrad⟩
    classical
    unfold canonicalTop
    rw [dite_eq_left hx]
    exact (finiteRadius_top_strictMono (k:=k) (η:=η) (ξ:=ξ) hs hs1 hj hzCap
      side rev hSideCap hh).injOn (Classical.choose_spec hx).1 hT
      ((Classical.choose_spec hx).2.trans hrad.symm)
  rw [hM,canonicalMidpoint,hitMidpoint]
  change finiteMidpoint φ h (canonicalTop φ cap (h,w)) =
    (R (z,germ.peak (z,w))+L (z,germ.peak (z,w)))/2+
      (if rev then -primitiveF k η ξ z else primitiveF k η ξ z)
  rw [htC,finiteMidpoint,hcL,hcR]
  let F := fun x => if rev then primitiveF k η ξ x else -primitiveF k η ξ x
  have hφz : φ h=F z := by
    have hh : z ∈ Branch (Ioi s) side := ⟨hz,by cases side <;> exact hSideZ.le⟩
    rw [← hVz]
    change F (branchInverse (potentialV s j) (Ioi s) side (potentialV s j z))=F z
    rw [(normalized_setup (k:=k) (η:=η) (ξ:=ξ) hs hs1 hj rev).branchInverse_value hh]
  rw [hφz]
  cases rev <;> simp [F,sub_eq_add_neg]


set_option maxHeartbeats 4000000 in
/-- Physical endpoint hits over an off-axis compact segment are the
canonical endpoints in potential coordinates. The scalar germs use
the same physical flow, and may reverse its time if the ordinate decreases. -/
theorem physical_endpoints_are_canonical
    {s j k η ξ zCap zBase p0 lo a b hi t h : ℝ}
    {f : Perko.Plane × ℝ → Perko.Plane} {u : ℝ → ℝ}
    (hs : 0 < s) (hs1 : s < 1) (hj : 0 < j) (hzCap : s < zCap)
    (side rev : Bool) (hCapSide : if side then 1 < zCap else zCap < 1)
    (hh : 0 < h) (hht : h < t) (ht : t < potentialV s j zCap)
    (hVp : potentialV s j p0=t) (hzp : s < p0)
    (hsp : if side then 1 < p0 else p0 < 1)
    (hVz : potentialV s j zBase=h)
    (hzb : s < zBase) (hsz : if side then 1 < zBase else zBase < 1)
    (hl : lo < a) (hab : a < b) (hb : b < hi) (hl₀ : lo < 0) (hh₀ : 0 < hi)
    (ε : ℝ) (hε : ε = (if side then -1 else 1) * (if rev then -1 else 1))
    (finit : ∀ x, f (x,0)=x)
    (fReg : ∀ v ∈ Icc lo hi, ContDiffAt ℝ ω f (((p0,0):Perko.Plane),ε*v))
    (fODE : ∀ v ∈ Icc lo hi, ∀ᶠ q in 𝓝 (((p0,0):Perko.Plane),ε*v),
      HasDerivAt (fun w => f (q.1,w)) (standardField s j k η ξ (f q)) q.2)
    (fCap : ∀ v ∈ Icc lo hi, potentialV s j (f ((p0,0),ε*v)).1 < potentialV s j zCap)
    (fSide : ∀ v ∈ Icc lo hi, s < (f ((p0,0),ε*v)).1 ∧
      (if side then 1 < (f ((p0,0),ε*v)).1 else (f ((p0,0),ε*v)).1 < 1))
    -- Physical hit times are referred to the signed ordinate-increasing clock.
    (L : PhysicalEndpointGerm f k η ξ zBase p0 (ε*a))
    (R : PhysicalEndpointGerm f k η ξ zBase p0 (ε*b))
    (hA : (f ((p0,0),ε*a)).1=zBase) (hB : (f ((p0,0),ε*b)).1=zBase)
    (hSlice : let Y := fun v => if rev then -(f ((p0,0),ε*v)).2+
        primitiveF k η ξ (f ((p0,0),ε*v)).1
        else (f ((p0,0),ε*v)).2-primitiveF k η ξ (f ((p0,0),ε*v)).1
      ∀ v ∈ Icc a b, u (Y v)=potentialV s j (f ((p0,0),ε*v)).1)
    (U : let F := fun x => if rev then primitiveF k η ξ x else -primitiveF k η ξ x
         let φ := profile F (potentialV s j) (Ioi s) side
         let σ : ℝ := if rev then -1 else 1
         IsArch φ u h t (σ*L.ordinate (zBase,p0)) (σ*R.ordinate (zBase,p0))) :
    let F := fun x => if rev then primitiveF k η ξ x else -primitiveF k η ξ x
    let φ := profile F (potentialV s j) (Ioi s) side
    let σ : ℝ := if rev then -1 else 1
    ∀ᶠ q in 𝓝 (zBase,p0),
      σ*L.ordinate q=finiteLower φ (potentialV s j q.1) (potentialV s j q.2) ∧
      σ*R.ordinate q=finiteUpper φ (potentialV s j q.1) (potentialV s j q.2) := by
  intro F φ σ
  let V := potentialV s j
  let cap := V zCap
  let S := normalized_setup (k:=k) (η:=η) (ξ:=ξ) hs hs1 hj rev
  let Ord (x : Perko.Plane) := σ*(x.2-primitiveF k η ξ x.1)
  have hSigmaSq : σ*σ=1 := by cases rev <;> simp [σ]
  have hEpsSq : ε*ε=1 := by rw [hε]; cases side <;> cases rev <;> norm_num
  have hg : g s j p0 ≠ 0 := by
    cases side
    · exact (S.gLeft p0 hzp hsp).ne
    · exact (S.gRight p0 hzp hsp).ne'
  obtain ⟨ζ,hζ,hζ0,hζV⟩ := local_potential_inverse (hs.trans hzp) hg
  rw [hVp] at hζ hζ0 hζV
  obtain ⟨ζb,hζb,hζb0,hζbV⟩ := local_potential_inverse (hs.trans hzb)
    (by cases side; exact (S.gLeft zBase hzb hsz).ne; exact (S.gRight zBase hzb hsz).ne')
  rw [hVz] at hζb hζb0 hζbV
  let P (q : ℝ × ℝ) := (((ζ q.1,(0:ℝ)):Perko.Plane),ε*q.2)
  let X (q : ℝ × ℝ) := V (f (P q)).1
  let Y := Ord ∘ f ∘ P
  have hp₀ (v : ℝ) : P (t,v)=((p0,0),ε*v) := by simp [P,hζ0]
  have hPa (v : ℝ) : ContDiffAt ℝ ω P (t,v) :=
    ((hζ.comp (f:=(@Prod.fst ℝ ℝ)) (g:=ζ) (t,v) contDiffAt_fst).prodMk contDiffAt_const).prodMk
      (contDiffAt_const.mul contDiffAt_snd)
  have hfa (v : ℝ) (hv : v ∈ Icc lo hi) : ContDiffAt ℝ ω (f ∘ P) (t,v) :=
    (show ContDiffAt ℝ ω f (P (t,v)) by rw [hp₀]; exact fReg _ hv).comp _ (hPa v)
  have hSideEv (v : ℝ) (hv : v ∈ Icc lo hi) :
      ∀ᶠ q in 𝓝 (t,v), s < (f (P q)).1 ∧
        (if side then 1 < (f (P q)).1 else (f (P q)).1 < 1) := by
    have hc := (hfa v hv).fst.continuousAt
    have h1 : ∀ᶠ q in 𝓝 (t,v), s < (f (P q)).1 :=
      continuousAt_const.eventually_lt hc (by rw [hp₀]; exact (fSide _ hv).1)
    cases side
    · have h2 : ∀ᶠ q in 𝓝 (t,v), (f (P q)).1 < 1 :=
        hc.eventually_lt continuousAt_const (by change (f (P (t,v))).1 < 1; rw [hp₀]; exact (fSide _ hv).2)
      exact h1.and h2
    · have h2 : ∀ᶠ q in 𝓝 (t,v), 1 < (f (P q)).1 :=
        continuousAt_const.eventually_lt hc (by change 1 < (f (P (t,v))).1; rw [hp₀]; exact (fSide _ hv).2)
      exact h1.and h2
  have hYa (v : ℝ) (hv : v ∈ Icc lo hi) : ContDiffAt ℝ ω Y (t,v) := by
    have hf := hfa v hv
    have hz : 0 < (f (P (t,v))).1 := hs.trans (hSideEv v hv).self_of_nhds.1
    exact contDiffAt_const.mul (hf.snd.sub
      ((primitive_contDiffAt (k:=k) (η:=η) (ξ:=ξ) hz.ne').comp
        (f:=fun q : ℝ × ℝ => (f (P q)).1) (t,v) hf.fst))
  have hXa (v : ℝ) (hv : v ∈ Icc lo hi) : ContDiffAt ℝ ω X (t,v) := by
    have hz : 0 < (f (P (t,v))).1 := hs.trans (hSideEv v hv).self_of_nhds.1
    exact (potential_contDiffAt (s:=s) (j:=j) hz.ne').comp
      (f:=fun q : ℝ × ℝ => (f (P q)).1) (t,v) (hfa v hv).fst
  have hD (v : ℝ) (hv : v ∈ Icc lo hi) :
      ∀ᶠ q in 𝓝 (t,v), 0 < deriv (fun w => Y (q.1,w)) q.2 ∧
        HasDerivAt (fun w => X (q.1,w))
          (deriv (fun w => Y (q.1,w)) q.2*(φ (X q)-Y q)) q.2 := by
    have hEv := (hPa v).continuousAt.eventually ((hp₀ v).symm ▸ fODE v hv)
    filter_upwards [hEv,hSideEv v hv] with q ho hqs
    have hz := hs.trans hqs.1
    have hzd : HasDerivAt (fun y => (f (P (q.1,y))).1) ((f (P q)).2*ε) q.2 := by
      have H : HasDerivAt (fun w => (f (((ζ q.1,0):Perko.Plane),w)).1)
          (f (P q)).2 (ε*q.2) := by simpa [P,standardField] using ho.hasFDerivAt.fst.hasDerivAt
      exact H.comp q.2 (by simpa using (hasDerivAt_id q.2).const_mul ε)
    have hvd : HasDerivAt (fun y => (f (P (q.1,y))).2)
        ((-g s j (f (P q)).1+damping k η ξ (f (P q)).1*(f (P q)).2)*ε) q.2 := by
      have H : HasDerivAt (fun w => (f (((ζ q.1,0):Perko.Plane),w)).2)
          (-g s j (f (P q)).1+damping k η ξ (f (P q)).1*(f (P q)).2) (ε*q.2) := by
        simpa [P,standardField] using ho.hasFDerivAt.snd.hasDerivAt
      exact H.comp q.2 (by simpa using (hasDerivAt_id q.2).const_mul ε)
    have hFD := (primitiveF_deriv (k:=k) (η:=η) (ξ:=ξ) hz).comp q.2 hzd
    have hVD := (potentialV_deriv (s:=s) (j:=j) hz).comp q.2 hzd
    have hYD : HasDerivAt (fun w => Y (q.1,w)) (-σ*ε*g s j (f (P q)).1) q.2 := by
      convert (hvd.sub hFD).const_mul σ using 1 <;> first | rfl | ring
    have hsgn : 0 < -σ*ε*g s j (f (P q)).1 := by
      rw [hε]
      cases side
      · have H := S.gLeft _ hqs.1 hqs.2
        cases rev <;> simpa [σ] using neg_pos.mpr H
      · have H := S.gRight _ hqs.1 hqs.2
        cases rev <;> simpa [σ] using H
    rw [hYD.deriv]
    refine ⟨hsgn,?_⟩
    have he : φ (X q)=F (f (P q)).1 := by
      have hBr : (f (P q)).1 ∈ Branch (Ioi s) side := ⟨hqs.1,by cases side <;> exact hqs.2.le⟩
      change F (branchInverse V (Ioi s) side (V (f (P q)).1))=_
      rw [S.branchInverse_value hBr]
    rw [he]
    convert hVD using 1
    · rfl
    · cases rev <;> dsimp [Y,Ord,σ,F] <;> ring
  obtain ⟨W,hInv,hMono,hW⟩ := scalar_family_of_clock hl hab hb hYa hXa
    (fun v hv => (hD v hv).mono fun _ h => h.1)
    (fun v hv => (hD v hv).mono fun _ h => h.2)
  let loY := Y (t,lo)
  let hiY := Y (t,hi)
  let A₀ := σ*L.ordinate (zBase,p0)
  let B₀ := σ*R.ordinate (zBase,p0)
  let Φ (q : ℝ × ℝ) := (ζb q.2,ζ q.1)
  let A (q : ℝ × ℝ) := σ*L.ordinate (Φ q)
  let B (q : ℝ × ℝ) := σ*R.ordinate (Φ q)
  have hΦ : ContDiffAt ℝ ω Φ (t,h) :=
    (hζb.comp (f:=(@Prod.snd ℝ ℝ)) (g:=ζb) (t,h) contDiffAt_snd).prodMk
      (hζ.comp (f:=(@Prod.fst ℝ ℝ)) (g:=ζ) (t,h) contDiffAt_fst)
  have hΦ₀ : Φ (t,h)=(zBase,p0) := by simp [Φ,hζb0,hζ0]
  have hAa : ContDiffAt ℝ ω A (t,h) := contDiffAt_const.mul
    ((show ContDiffAt ℝ ω L.ordinate (Φ (t,h)) by rw [hΦ₀]; exact L.ordinateReg).comp _ hΦ)
  have hBa : ContDiffAt ℝ ω B (t,h) := contDiffAt_const.mul
    ((show ContDiffAt ℝ ω R.ordinate (Φ (t,h)) by rw [hΦ₀]; exact R.ordinateReg).comp _ hΦ)
  have hA0 : A (t,h)=A₀ := by simp [A,A₀,hΦ₀]
  have hB0 : B (t,h)=B₀ := by simp [B,B₀,hΦ₀]
  have hYA : Y (t,a)=A₀ := by
    change Ord (f (P (t,a)))=_
    rw [hp₀]
    unfold Ord A₀
    rw [L.ordinateAt,hA]
  have hYB : Y (t,b)=B₀ := by
    change Ord (f (P (t,b)))=_
    rw [hp₀]
    unfold Ord B₀
    rw [R.ordinateAt,hB]
  have hM₀ := hMono.self_of_nhds
  have hlo : loY < A₀ := by
    rw [← hYA]
    exact hM₀ ⟨le_rfl,(hl.trans (hab.trans hb)).le⟩
      ⟨hl.le,(hab.trans hb).le⟩ hl
  have hhi : B₀ < hiY := by
    rw [← hYB]
    exact hM₀ ⟨(hl.trans hab).le,hb.le⟩
      ⟨(hl.trans (hab.trans hb)).le,le_rfl⟩ hb
  have heClock (v : ℝ) (hv : v ∈ Icc a b) (w : ℝ) (hw : w ∈ Icc lo hi) :
      Y (t,v)=Y (t,w) → v=w :=
    hM₀.injOn ⟨hl.le.trans hv.1,hv.2.trans hb.le⟩ hw
  -- A compactly smaller enlargement of [a,b] yields analytic scalar
  -- germs on an open ordinate neighborhood of the two reference hits.
  let a' := (lo+a)/2
  let b' := (hi+b)/2
  have haa : a' < a := by dsimp [a']; linarith
  have hbb : b < b' := by dsimp [b']; linarith
  have hla : lo < a' := by dsimp [a']; linarith
  have hhi : b' < hi := by dsimp [b']; linarith
  let C := Y (t,a')
  let D := Y (t,b')
  have hYc : ContinuousOn (fun w => Y (t,w)) (Icc a' b') := by
    intro w hw
    exact ((hYa _ ⟨hla.le.trans hw.1,hw.2.trans hhi.le⟩).continuousAt.comp
      (f:=fun x : ℝ => (t,x)) (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt
  have hYmono : StrictMonoOn (fun w => Y (t,w)) (Icc a' b') :=
    hM₀.mono (Icc_subset_Icc hla.le hhi.le)
  have hCa : C < A₀ := by
    rw [← hYA]
    exact hM₀ ⟨hla.le,(haa.trans (hab.trans hb)).le⟩
      ⟨hl.le,(hab.trans hb).le⟩ haa
  have hDb : B₀ < D := by
    rw [← hYB]
    exact hM₀ ⟨(hl.trans hab).le,hb.le⟩
      ⟨(hl.trans (hab.trans hbb)).le,hhi.le⟩ hbb
  obtain ⟨W',hInv',hMono',hW'⟩ := scalar_family_of_clock hla
    (haa.trans (hab.trans hbb)) hhi hYa hXa
    (fun v hv => (hD v hv).mono fun _ h => h.1)
    (fun v hv => (hD v hv).mono fun _ h => h.2)
  have hfor (y : ℝ) (hy : y ∈ Icc C D) :
      ∃ v ∈ Icc a' b', Y (t,v)=y := by
    obtain ⟨v,hv,h⟩ := intermediate_value_Icc (haa.trans (hab.trans hbb)).le hYc hy
    exact ⟨v,hv,h⟩
  have hWreg (y : ℝ) (hy : y ∈ Icc C D) : ContDiffAt ℝ ω W' (t,y) := by
    obtain ⟨v,hv,h⟩ := hfor y hy
    rw [← h]
    exact (hW' v hv).2.1
  have hWode (y : ℝ) (hy : y ∈ Icc C D) :
      ∀ᶠ q in 𝓝 (t,y), HasDerivAt (fun x => W' (q.1,x)) (φ (W' q)-q.2) q.2 := by
    obtain ⟨v,hv,h⟩ := hfor y hy
    rw [← h]
    exact (hW' v hv).2.2
  have hWslice (y : ℝ) (hy : y ∈ Icc A₀ B₀) : W' (t,y)=u y := by
    have hh : ContinuousOn (fun w => Y (t,w)) (Icc a b) :=
      hYc.mono (Icc_subset_Icc haa.le hbb.le)
    have hyn : y ∈ Icc (Y (t,a)) (Y (t,b)) := by rw [hYA,hYB]; exact hy
    obtain ⟨v,hv,h⟩ := intermediate_value_Icc hab.le hh hyn
    have hw := (hW' v (Icc_subset_Icc haa.le hbb.le hv)).1
    change Y (t,v)=y at h
    rw [h] at hw
    have hu := hSlice v hv
    change u (if rev then -(f ((p0,0),ε*v)).2 + primitiveF k η ξ (f ((p0,0),ε*v)).1
      else (f ((p0,0),ε*v)).2-primitiveF k η ξ (f ((p0,0),ε*v)).1) = _ at hu
    have hE : Y (t,v) = (if rev then -(f ((p0,0),ε*v)).2 + primitiveF k η ξ (f ((p0,0),ε*v)).1
      else (f ((p0,0),ε*v)).2-primitiveF k η ξ (f ((p0,0),ε*v)).1) := by
      change Ord (f (P (t,v)))=_
      rw [hp₀]
      cases rev
      · simp [Ord,σ]
      · simp [Ord,σ]; ring
    rw [← hE,h] at hu
    exact hw.trans (by change V (f (P (t,v))).1= u y; rw [hp₀]; exact hu.symm)
  have hPeak : ∀ᶠ T in 𝓝 t, W' (T,φ T)=T := by
    have hζS : ∀ᶠ T in 𝓝 t, ζ T ∈ Branch (Ioi s) side := by
      have hZ : ∀ᶠ T in 𝓝 t, s < ζ T := continuousAt_const.eventually_lt hζ.continuousAt
        (by rw [hζ0]; exact hzp)
      cases side
      · have hs := hζ.continuousAt.eventually_lt (continuousAt_const (y:=(1:ℝ)))
          (by rw [hζ0]; exact hsp)
        exact (hZ.and hs).mono fun _ h => ⟨h.1,h.2.le⟩
      · have hs := (continuousAt_const (y:=(1:ℝ))).eventually_lt hζ.continuousAt
          (by rw [hζ0]; exact hsp)
        exact (hZ.and hs).mono fun _ h => ⟨h.1,h.2.le⟩
    filter_upwards [hInv',hζV,hζS] with T hI hv hS
    have ho := hI 0 ⟨hl₀.le,hh₀.le⟩
    have he : f (P (T,0))=(ζ T,0) := by unfold P; simp [finit]
    have hY : Y (T,0)=φ T := by
      change Ord (f (P (T,0)))=_
      rw [he]
      have H := S.branchInverse_value hS
      rw [hv] at H
      unfold φ profile
      rw [Function.comp_apply,H]
      cases rev <;> simp [Ord,F,σ]
    have hX : X (T,0)=T := by unfold X; rw [he]; exact hv
    rwa [hY,hX] at ho
  -- Enlarge independently in energy and in ordinate; the compact
  -- reference range remains in the actually attained finite profile.
  have hφC (x : ℝ) (hx : x ∈ Ioo 0 cap) : ContDiffAt ℝ ω φ x := by
    obtain ⟨z,hz',hzs,hvz⟩ := finite_profile_at (k:=k) (η:=η) (ξ:=ξ)
      hs hs1 hj hzCap side rev hCapSide ⟨hx.1,hx.2.le⟩
    rw [← hvz]
    exact normalized_profile_contDiffAt hs hs1 hj hz' side rev hzs
  have hφ : ContDiffOn ℝ 1 φ (Ioo 0 cap) := fun x hx =>
    ((hφC x hx).of_le (by norm_num)).contDiffWithinAt
  have hRange (x : ℝ) (hx : x ∈ Icc C D) : W' (t,x) ∈ Ioo 0 cap := by
    obtain ⟨v,hv,hxv⟩ := hfor x hx
    rw [← hxv,(hW' v hv).1]
    have hh : v ∈ Icc lo hi := Icc_subset_Icc hla.le hhi.le hv
    change V (f (P (t,v))).1 ∈ Ioo 0 cap
    rw [hp₀]
    have H := fSide v hh
    refine ⟨S.potential_pos H.1 ?_,fCap v hh⟩
    cases side
    · exact H.2.ne
    · exact H.2.ne'
  have hInv₂ : ∀ᶠ q in 𝓝 (t,h),
      V (ζ q.1)=q.1 ∧ V (ζb q.2)=q.2 :=
    ((continuousAt_fst (p:=(t,h))).eventually hζV).and
      ((continuousAt_snd (p:=(t,h))).eventually hζbV)
  have hTL : ContDiffAt ℝ ω (fun q => ε*L.time (Φ q)) (t,h) :=
    contDiffAt_const.mul ((show ContDiffAt ℝ ω L.time (Φ (t,h)) by rw [hΦ₀]; exact L.timeReg).comp _ hΦ)
  have hTR : ContDiffAt ℝ ω (fun q => ε*R.time (Φ q)) (t,h) :=
    contDiffAt_const.mul ((show ContDiffAt ℝ ω R.time (Φ (t,h)) by rw [hΦ₀]; exact R.timeReg).comp _ hΦ)
  have hLt₀ : ε*L.time (Φ (t,h))=a := by rw [hΦ₀,L.timeAt,← mul_assoc,hEpsSq,one_mul]
  have hRt₀ : ε*R.time (Φ (t,h))=b := by rw [hΦ₀,R.timeAt,← mul_assoc,hEpsSq,one_mul]
  have hTLmem : ∀ᶠ q in 𝓝 (t,h), ε*L.time (Φ q)∈ Icc lo hi := by
    apply hTL.continuousAt
    change Icc lo hi ∈ 𝓝 (ε*L.time (Φ (t,h)))
    rw [hLt₀]
    exact Icc_mem_nhds hl (hab.trans hb)
  have hTRmem : ∀ᶠ q in 𝓝 (t,h), ε*R.time (Φ q)∈ Icc lo hi := by
    apply hTR.continuousAt
    change Icc lo hi ∈ 𝓝 (ε*R.time (Φ (t,h)))
    rw [hRt₀]
    exact Icc_mem_nhds (hl.trans hab) hb
  have hLAh : ∀ᶠ q in 𝓝 (t,h), W' (q.1,A q)=q.2 := by
    filter_upwards [hInv₂,hTLmem,(continuousAt_fst (p:=(t,h))).eventually hInv',
      hΦ.continuousAt.eventually (hΦ₀.symm ▸ L.hits),
      hΦ.continuousAt.eventually (hΦ₀.symm ▸ L.ordinateEq)]
      with q hInv hM hEq hPos hOrd
    have hP : P (q.1,ε*L.time (Φ q))=((ζ q.1,0),L.time (Φ q)) := by
      unfold P
      simp only [← mul_assoc,hEpsSq,one_mul]
    have hY : Y (q.1,ε*L.time (Φ q))=A q := by
      change Ord (f (P (q.1,ε*L.time (Φ q))))=_
      rw [hP]
      have hv : (f ((ζ q.1,0),L.time (Φ q))).1 = ζb q.2 := hPos
      unfold A Ord
      rw [hv]
      exact congrArg (fun y : ℝ => σ*y) hOrd.symm
    have hX : X (q.1,ε*L.time (Φ q))=q.2 := by
      change V (f (P (q.1,ε*L.time (Φ q)))).1=_
      rw [hP]
      exact (congrArg V hPos).trans hInv.2
    have ho := hEq _ hM
    rwa [hY,hX] at ho
  have hRBh : ∀ᶠ q in 𝓝 (t,h), W' (q.1,B q)=q.2 := by
    filter_upwards [hInv₂,hTRmem,(continuousAt_fst (p:=(t,h))).eventually hInv',
      hΦ.continuousAt.eventually (hΦ₀.symm ▸ R.hits),
      hΦ.continuousAt.eventually (hΦ₀.symm ▸ R.ordinateEq)]
      with q hInv hM hEq hPos hOrd
    have hP : P (q.1,ε*R.time (Φ q))=((ζ q.1,0),R.time (Φ q)) := by
      unfold P
      simp only [← mul_assoc,hEpsSq,one_mul]
    have hY : Y (q.1,ε*R.time (Φ q))=B q := by
      change Ord (f (P (q.1,ε*R.time (Φ q))))=_
      rw [hP]
      have hv : (f ((ζ q.1,0),R.time (Φ q))).1 = ζb q.2 := hPos
      unfold B Ord
      rw [hv]
      exact congrArg (fun y : ℝ => σ*y) hOrd.symm
    have hX : X (q.1,ε*R.time (Φ q))=q.2 := by
      change V (f (P (q.1,ε*R.time (Φ q)))).1=_
      rw [hP]
      exact (congrArg V hPos).trans hInv.2
    have ho := hEq _ hM
    rwa [hY,hX] at ho
  have hCanon := finite_endpoints_agree hφ hh hht ht U hWreg hWode hWslice hPeak hCa hDb
    (hφC t ⟨hh.trans hht,ht⟩).continuousAt hRange hAa hBa hA0 hB0 hLAh hRBh
  let Q (q : ℝ × ℝ) := (V q.2,V q.1)
  have hQc : ContinuousAt Q (zBase,p0) := by
    have hp : ContinuousAt V p0 := (potentialV_deriv (s:=s) (j:=j) (hs.trans hzp)).continuousAt
    have hb : ContinuousAt V zBase := (potentialV_deriv (s:=s) (j:=j) (hs.trans hzb)).continuousAt
    exact (hp.comp (f:=(@Prod.snd ℝ ℝ)) (continuousAt_snd (p:=(zBase,p0)))).prodMk
      (hb.comp (f:=(@Prod.fst ℝ ℝ)) (continuousAt_fst (p:=(zBase,p0))))
  have hQ : Q (zBase,p0)=(t,h) := by simp [Q,V,hVp,hVz]
  -- Local potential inverses are unique on the true branches, so they
  -- are also left inverses on nearby physical peak/base positions.
  have leftζ {x u : ℝ} {η : ℝ → ℝ}
      (hx : s<x) (hside' : if side then 1<x else x<1) (hV : V x=u)
      (hη : ContDiffAt ℝ ω η u) (hη0 : η u=x)
      (hηV : ∀ᶠ q in 𝓝 u, V (η q)=q) :
      ∀ᶠ q in 𝓝 x, η (V q)=q := by
    have hc := (potentialV_deriv (s:=s) (j:=j) (hs.trans hx)).continuousAt
    have hqη : ContinuousAt (fun q => η (V q)) x := ((show ContinuousAt η (V x) by rw [hV]; exact hη.continuousAt).comp
      (f:=V) hc)
    have hz : (fun q => η (V q)) x=x := by change η (V x)=x; rwa [hV]
    have hQBr : ∀ᶠ q in 𝓝 x, q ∈ Branch (Ioi s) side := by
      cases side
      · filter_upwards [lt_mem_nhds hx,gt_mem_nhds (show x<1 from hside')] with p hp hp'
        exact ⟨hp,hp'.le⟩
      · filter_upwards [lt_mem_nhds hx,lt_mem_nhds (show 1<x from hside')] with p hp hp'
        exact ⟨hp,hp'.le⟩
    have hEtaBr : ∀ᶠ q in 𝓝 x, η (V q) ∈ Branch (Ioi s) side := hqη.eventually (hz.symm ▸ hQBr)
    filter_upwards [hc.eventually (hV.symm ▸ hηV),hQBr,hEtaBr] with q hv hqb heb
    exact S.branch_injective side heb hqb hv
  have hLζ := leftζ hzb hsz hVz hζb hζb0 hζbV
  have hRζ := leftζ hzp hsp hVp hζ hζ0 hζV
  filter_upwards [hQc.eventually (hQ.symm ▸ hCanon),
    (continuousAt_fst (p:=(zBase,p0))).eventually hLζ,
    (continuousAt_snd (p:=(zBase,p0))).eventually hRζ] with q hC hL hR
  have H : Φ (Q q)=q := Prod.ext hL hR
  exact ⟨by simpa only [A,H,Q] using hC.1,by simpa only [B,H,Q] using hC.2⟩



/-- In the original time, the same physical hit functions which cross
the axis agree near every sufficiently small positive base with the
canonical finite-profile endpoints. -/
theorem physical_hits_eventually_canonical
    {s j k η ξ zCap p0 t A B : ℝ} {f : Perko.Plane × ℝ → Perko.Plane} {u : ℝ → ℝ}
    (hs : 0 < s) (hs1 : s < 1) (hj : 0 < j) (hzCap : s < zCap)
    (side : Bool) (hCapSide : if side then 1 < zCap else zCap < 1)
    (htCap : t < potentialV s j zCap)
    (hp0 : s < p0) (hSideP : if side then 1 < p0 else p0 < 1)
    (hVp : potentialV s j p0=t)
    (U : IsAxisArch (profile (fun x => -primitiveF k η ξ x) (potentialV s j) (Ioi s) side) u t A B)
    (γ : TimedAxisArc s j k η ξ A B p0
      (fun y => branchInverse (potentialV s j) (Ioi s) side (u y)))
    (L : PhysicalEndpointGerm f k η ξ 1 p0 (γ.clock A))
    (R : PhysicalEndpointGerm f k η ξ 1 p0 (γ.clock B))
    (hInit : ∀ p, f (p,0)=p)
    (hMatch : ∀ v ∈ Icc γ.lo γ.hi, f ((p0,0),v)=γ.γ v)
    (hReg : ∀ v ∈ Icc γ.lo γ.hi, ContDiffAt ℝ ω f (((p0,0):Perko.Plane),v))
    (hODE : ∀ v ∈ Icc γ.lo γ.hi, ∀ᶠ q in 𝓝 (((p0,0):Perko.Plane),v),
      HasDerivAt (fun w => f (q.1,w)) (standardField s j k η ξ (f q)) q.2) :
    let V := potentialV s j
    let φ := profile (fun x => -primitiveF k η ξ x) V (Ioi s) side
    let Z := branchInverse V (Ioi s) side
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ᶠ q in 𝓝 (Z h,p0),
      L.ordinate q=finiteLower φ (V q.1) (V q.2) ∧
      R.ordinate q=finiteUpper φ (V q.1) (V q.2) := by
  intro V φ Z
  let F := primitiveF k η ξ
  let z (y : ℝ) := Z (u y)
  let cap := V zCap
  let S := normalized_setup (k:=k) (η:=η) (ξ:=ξ) hs hs1 hj false
  have hV0 : V 1=0 := S.v1
  have hab := U.peak_mem.1.trans U.peak_mem.2
  have hA : A ∈ Icc A B := ⟨le_rfl,hab.le⟩
  have hB : B ∈ Icc A B := ⟨hab.le,le_rfl⟩
  have hpm : φ t ∈ Icc A B := ⟨U.peak_mem.1.le,U.peak_mem.2.le⟩
  have hZval (y : ℝ) (hy : y ∈ Ioo A B) : z y ∈ Ioi s ∧
      (if side then 1 < z y else z y < 1) ∧ V (z y)=u y := by
    have hUy : u y ∈ Ioc 0 t := by
      refine ⟨?_,(U.range_mem y (Ioo_subset_Icc_self hy)).2⟩
      rcases le_total y (φ t) with h|h
      · have H := U.inc ⟨le_rfl,U.peak_mem.1.le⟩ ⟨hy.1.le,h⟩ hy.1
        rwa [U.lower] at H
      · have H := U.dec ⟨h,hy.2.le⟩ ⟨U.peak_mem.2.le,le_rfl⟩ hy.2
        rwa [U.upper] at H
    obtain ⟨p,hp,hps,hVp'⟩ := finite_profile_at (k:=k) (η:=η) (ξ:=ξ)
      hs hs1 hj hzCap side false hCapSide ⟨hUy.1,hUy.2.trans htCap.le⟩
    have hEq : z y=p := by
      have H := S.branchInverse_value (show p ∈ Branch (Ioi s) side from
        ⟨hp,by cases side <;> exact hps.le⟩)
      change Z (V p)=p at H
      change V p=u y at hVp'
      rw [hVp'] at H
      exact H
    rw [hEq]
    exact ⟨hp,hps,hVp'⟩
  have hzA : z A=1 := by change Z (u A)=1; rw [U.lower]; exact S.branchInverse_of_one side
  have hzB : z B=1 := by change Z (u B)=1; rw [U.upper]; exact S.branchInverse_of_one side
  obtain ⟨Ω,hΩ,hMem,hφC⟩ := normalized_profile_open_of_top (k:=k) (η:=η) (ξ:=ξ)
    hs hs1 hj hzCap side false hCapSide
  have hφ : ContDiffOn ℝ 1 φ (Ioo 0 cap) :=
    (hφC.of_le (by norm_num)).mono (Ioo_subset_Ioc_self.trans hMem)
  obtain ⟨l,r,hl,hr,hTr⟩ := U.positiveTruncations htCap hφ
  have hτ₀ : γ.clock (φ t)=0 := by
    have hφt : φ t = -F p0 := by
      have H := S.branchInverse_value (show p0 ∈ Branch (Ioi s) side from
        ⟨hp0,by cases side <;> exact hSideP.le⟩)
      change Z (V p0)=p0 at H
      have hVp0 : V p0=t := hVp
      rw [hVp0] at H
      change -F (Z t) = -F p0
      rw [H]
    rw [hφt]
    exact γ.clock_peak
  let ε : ℝ := if side then -1 else 1
  let τ (y : ℝ) := ε*γ.clock y
  have hε : ε*ε=1 := by cases side <;> simp [ε]
  have hτmono : StrictMonoOn τ (Icc A B) := by
    cases side
    · have hneg := S.gLeft p0 hp0 hSideP
      simpa [ε,τ] using γ.clock_order.1 hneg
    · have hpos := S.gRight p0 hp0 hSideP
      intro x hx y hy hxy
      have hh := γ.clock_order.2 hpos hx hy hxy
      simpa [ε,τ] using neg_lt_neg hh
  have hτ₀' : τ (φ t)=0 := by simp [τ,hτ₀]
  have hfA : f ((p0,0),γ.clock A)=(1,A+F 1) := by
    rw [hMatch _ (γ.clock_mem _ hA),γ.realizes _ hA]
    change (z A,A+F (z A))=(1,A+F 1)
    rw [hzA]
  have hfB : f ((p0,0),γ.clock B)=(1,B+F 1) := by
    rw [hMatch _ (γ.clock_mem _ hB),γ.realizes _ hB]
    change (z B,B+F (z B))=(1,B+F 1)
    rw [hzB]
  have hF1 : F 1=0 := by simp [F,primitiveF]
  have hfa := (hODE _ (γ.clock_mem _ hA)).self_of_nhds
  have hfb := (hODE _ (γ.clock_mem _ hB)).self_of_nhds
  have hUniqL := L.local_unique (hReg _ (γ.clock_mem _ hA)) hfa
    (show (f ((p0,0),γ.clock A)).2 ≠ 0 by rw [hfA,hF1,add_zero]; exact U.lowerTransverse.ne)
  have hUniqR := R.local_unique (hReg _ (γ.clock_mem _ hB)) hfb
    (show (f ((p0,0),γ.clock B)).2 ≠ 0 by rw [hfB,hF1,add_zero]; exact U.upperTransverse.ne')
  -- Although the timed-lift interface only stores a monotone clock,
  -- its image covers the full closed time interval, so the clock is
  -- continuous from each endpoint.
  have hτ_surj : SurjOn τ (Icc A B) (Icc (τ A) (τ B)) := by
    intro v hv
    have hMem : ε*v ∈ Icc γ.lo γ.hi := by
      rw [γ.clock_lo,γ.clock_hi]
      have h₁ := hv.1
      have h₂ := hv.2
      cases side
      · change ε*γ.clock A≤v at h₁
        change v≤ ε*γ.clock B at h₂
        simp [ε] at h₁ h₂
        simp only [ε,Bool.false_eq_true,ite_false,one_mul]
        exact ⟨(min_le_left _ _).trans h₁,h₂.trans (le_max_right _ _)⟩
      · change -1*γ.clock A≤v at h₁
        change v≤ -1*γ.clock B at h₂
        simp only [ε,ite_true,neg_one_mul]
        exact ⟨(min_le_right _ _).trans (by linarith), (show -v ≤ γ.clock A by linarith).trans (le_max_left _ _)⟩
    obtain ⟨y,hy,he⟩ := γ.covers _ hMem
    refine ⟨y,hy,?_⟩
    change ε*γ.clock y=v
    rw [he,← mul_assoc,hε,one_mul]
  let τord : Icc A B → Icc (τ A) (τ B) := fun y =>
    ⟨τ y,⟨hτmono.monotoneOn hA y.2 y.2.1,hτmono.monotoneOn y.2 hB y.2.2⟩⟩
  have hOrdSL : StrictMono τord := fun x y h => hτmono x.2 y.2 h
  have hOrdSurj : Function.Surjective τord := by
    intro y
    obtain ⟨x,hx,he⟩ := hτ_surj y.2
    exact ⟨⟨x,hx⟩,Subtype.ext he⟩
  let τIso := OrderIso.ofSurjective (OrderEmbedding.ofStrictMono τord hOrdSL) hOrdSurj
  have hτc : ContinuousOn τ (Icc A B) :=
    continuousOn_iff_continuous_domRestrict.mpr (continuous_subtype_val.comp τIso.continuous)
  have hγc : ContinuousOn γ.clock (Icc A B) := by
    have H : (fun y => ε*τ y)=γ.clock := by funext y; dsimp [τ]; rw [←mul_assoc,hε,one_mul]
    rw [← H]
    exact continuousOn_const.mul hτc
  have hlim (g : ℝ → ℝ) {x : ℝ}
      (hx : x ∈ Icc A B) (hg : Tendsto g (𝓝[>] (0:ℝ)) (𝓝 x))
      (hgr : ∀ᶠ h in 𝓝[>] (0:ℝ), g h ∈ Icc A B) :
      Tendsto (γ.clock ∘ g) (𝓝[>] (0:ℝ)) (𝓝 (γ.clock x)) :=
    (show Tendsto γ.clock (𝓝[Icc A B] x) (𝓝 (γ.clock x)) from hγc x hx).comp
      (tendsto_nhdsWithin_iff.mpr ⟨hg,hgr⟩)
  have hN : ∀ᶠ h in 𝓝[>] (0:ℝ), h ∈ Ioo 0 t := Ioo_mem_nhdsGT U.top_pos
  have hlmem : ∀ᶠ h in 𝓝[>] (0:ℝ), l h ∈ Icc A B := by
    filter_upwards [hN] with h hh
    obtain ⟨ha,hb,hu,hv,w,HA,he⟩ := hTr h hh
    exact ⟨ha.le,(HA.lower_lt_peak.trans (HA.peak_lt_upper.trans hb)).le⟩
  have hrmem : ∀ᶠ h in 𝓝[>] (0:ℝ), r h ∈ Icc A B := by
    filter_upwards [hN] with h hh
    obtain ⟨ha,hb,hu,hv,w,HA,he⟩ := hTr h hh
    exact ⟨(ha.trans (HA.lower_lt_peak.trans HA.peak_lt_upper)).le,hb.le⟩
  have hZlim : Tendsto Z (𝓝[>] (0:ℝ)) (𝓝 1) := by
    have h := (S.inverse_continuousOn_closed hp0 side hSideP).1
    change ContinuousOn Z (Icc 0 (V p0)) at h
    have hVt : V p0=t := hVp
    rw [hVt] at h
    have H := (h 0 ⟨le_rfl,U.top_pos.le⟩).mono_of_mem_nhdsWithin (Icc_mem_nhdsGT U.top_pos)
    change Tendsto Z _ (𝓝 (Z 0)) at H
    simpa only [show Z 0=1 from S.branchInverse_of_one side] using H
  have hpair : Tendsto (fun h => (Z h,p0)) (𝓝[>] (0:ℝ)) (𝓝 (1,p0)) :=
    hZlim.prodMk_nhds tendsto_const_nhds
  have hLnear := hpair.eventually L.eventually_recenter
  have hRnear := hpair.eventually R.eventually_recenter
  have hLUniq := (hpair.prodMk_nhds (hlim l hA hl hlmem)).eventually hUniqL
  have hRUniq := (hpair.prodMk_nhds (hlim r hB hr hrmem)).eventually hUniqR
  filter_upwards [hN,hLnear,hRnear,hLUniq,hRUniq] with h hh hLc hRc hLu hRu
  obtain ⟨ha,hb,hu,hv,w,HA,he⟩ := hTr h hh
  have hlr := HA.lower_lt_peak.trans HA.peak_lt_upper
  have hlI : l h ∈ Ioo A B := ⟨ha,hlr.trans hb⟩
  have hrI : r h ∈ Ioo A B := ⟨ha.trans hlr,hb⟩
  have hZh : z (l h)=Z h := by dsimp [z]; rw [hu]
  have hZh' : z (r h)=Z h := by dsimp [z]; rw [hv]
  have hLhit : (f ((p0,0),γ.clock (l h))).1 = Z h := by
    rw [hMatch _ (γ.clock_mem _ (Ioo_subset_Icc_self hlI)),
      γ.realizes _ (Ioo_subset_Icc_self hlI)]
    exact hZh
  have hRhit : (f ((p0,0),γ.clock (r h))).1 = Z h := by
    rw [hMatch _ (γ.clock_mem _ (Ioo_subset_Icc_self hrI)),
      γ.realizes _ (Ioo_subset_Icc_self hrI)]
    exact hZh'
  have hLt : L.time (Z h,p0)=γ.clock (l h) := hLu.mp hLhit
  have hRt : R.time (Z h,p0)=γ.clock (r h) := hRu.mp hRhit
  obtain ⟨Lc,_,hLo⟩ := hLc
  obtain ⟨Rc,_,hRo⟩ := hRc
  let la := τ (l h)
  let rb := τ (r h)
  let lo := (τ A+la)/2
  let hi := (τ B+rb)/2
  have hLa := hτmono hA (Ioo_subset_Icc_self hlI) ha
  have hRa := hτmono (Ioo_subset_Icc_self hrI) hB hb
  have hLr := hτmono (Ioo_subset_Icc_self hlI) (Ioo_subset_Icc_self hrI) hlr
  have hLzero : la < 0 := by
    have h₀ := hτmono (Ioo_subset_Icc_self hlI) hpm HA.lower_lt_peak
    rwa [hτ₀'] at h₀
  have hRzero : 0 < rb := by
    have h₀ := hτmono hpm (Ioo_subset_Icc_self hrI) HA.peak_lt_upper
    rwa [hτ₀'] at h₀
  have hlo : lo < la := by dsimp [lo,la]; linarith
  have hhi : rb < hi := by dsimp [hi,rb]; linarith
  have hLtime : τ A < lo := by dsimp [lo,la]; linarith
  have hRtime : hi < τ B := by dsimp [hi,rb]; linarith
  have hCover (v : ℝ) (hv : v ∈ Icc lo hi) :
      ∃ y ∈ Ioo A B, τ y=v ∧ ε*v=γ.clock y := by
    have hV : v ∈ Icc (τ A) (τ B) := ⟨hLtime.le.trans hv.1,hv.2.trans hRtime.le⟩
    obtain ⟨y,hy,hyv⟩ := hτ_surj hV
    have hY₁ : A < y := lt_of_le_of_ne hy.1 (fun H => by
      rw [← H] at hyv; exact (hLtime.trans_le hv.1).ne' hyv.symm)
    have hY₂ : y < B := lt_of_le_of_ne hy.2 (fun H => by
      rw [H] at hyv; exact (hv.2.trans_lt hRtime).ne hyv.symm)
    refine ⟨y,⟨hY₁,hY₂⟩,hyv,?_⟩
    rw [← hyv]
    change ε*(ε*γ.clock y)=γ.clock y
    rw [← mul_assoc,hε,one_mul]
  have hPhys (v : ℝ) (hv : v ∈ Icc lo hi) : ε*v ∈ Icc γ.lo γ.hi := by
    obtain ⟨y,hy,_,he⟩ := hCover v hv
    rw [he]
    exact γ.clock_mem _ (Ioo_subset_Icc_self hy)
  have hSide (v : ℝ) (hv : v ∈ Icc lo hi) :
      s < (f ((p0,0),ε*v)).1 ∧
      (if side then 1 < (f ((p0,0),ε*v)).1 else (f ((p0,0),ε*v)).1 < 1) := by
    obtain ⟨y,hy,_,he⟩ := hCover v hv
    rw [he,hMatch _ (γ.clock_mem _ (Ioo_subset_Icc_self hy)),
      γ.realizes _ (Ioo_subset_Icc_self hy)]
    exact ⟨(hZval y hy).1,(hZval y hy).2.1⟩
  have hCap (v : ℝ) (hv : v ∈ Icc lo hi) :
      V (f ((p0,0),ε*v)).1 < cap := by
    obtain ⟨y,hy,_,he⟩ := hCover v hv
    rw [he,hMatch _ (γ.clock_mem _ (Ioo_subset_Icc_self hy)),
      γ.realizes _ (Ioo_subset_Icc_self hy)]
    change V (z y)<cap
    rw [(hZval y hy).2.2]
    exact (U.range_mem y (Ioo_subset_Icc_self hy)).2.trans_lt htCap
  have hεla : ε*la=γ.clock (l h) := by dsimp [la,τ]; rw [← mul_assoc,hε,one_mul]
  have hεrb : ε*rb=γ.clock (r h) := by dsimp [rb,τ]; rw [← mul_assoc,hε,one_mul]
  have hLt' : L.time (Z h,p0)=ε*la := hLt.trans hεla.symm
  have hRt' : R.time (Z h,p0)=ε*rb := hRt.trans hεrb.symm
  let Ld : PhysicalEndpointGerm f k η ξ (Z h) p0 (ε*la) := {
    time := Lc.time
    ordinate := Lc.ordinate
    timeReg := Lc.timeReg
    ordinateReg := Lc.ordinateReg
    timeAt := Lc.timeAt.trans hLt'
    ordinateAt := by rw [← hLt']; exact Lc.ordinateAt
    ordinateDeriv := Lc.ordinateDeriv
    ordinatePeakDer := Lc.ordinatePeakDer
    hits := Lc.hits
    ordinateEq := Lc.ordinateEq
  }
  let Rd : PhysicalEndpointGerm f k η ξ (Z h) p0 (ε*rb) := {
    time := Rc.time
    ordinate := Rc.ordinate
    timeReg := Rc.timeReg
    ordinateReg := Rc.ordinateReg
    timeAt := Rc.timeAt.trans hRt'
    ordinateAt := by rw [← hRt']; exact Rc.ordinateAt
    ordinateDeriv := Rc.ordinateDeriv
    ordinatePeakDer := Rc.ordinatePeakDer
    hits := Rc.hits
    ordinateEq := Rc.ordinateEq
  }
  have hLd : Ld.ordinate=L.ordinate := hLo
  have hRd : Rd.ordinate=R.ordinate := hRo
  have hlVal : L.ordinate (Z h,p0)=l h := by
    have heq := Lc.ordinateAt
    rw [hLo,hLt,hMatch _ (γ.clock_mem _ (Ioo_subset_Icc_self hlI)),
      γ.realizes _ (Ioo_subset_Icc_self hlI)] at heq
    change L.ordinate (Z h,p0)=l h+F (z (l h))-F (Z h) at heq
    rwa [hZh,add_sub_cancel_right] at heq
  have hrVal : R.ordinate (Z h,p0)=r h := by
    have heq := Rc.ordinateAt
    rw [hRo,hRt,hMatch _ (γ.clock_mem _ (Ioo_subset_Icc_self hrI)),
      γ.realizes _ (Ioo_subset_Icc_self hrI)] at heq
    change R.ordinate (Z h,p0)=r h+F (z (r h))-F (Z h) at heq
    rwa [hZh',add_sub_cancel_right] at heq
  have hU : IsArch φ w h t (Ld.ordinate (Z h,p0)) (Rd.ordinate (Z h,p0)) := by
    rwa [hLd,hRd,hlVal,hrVal]
  have hSlice : ∀ v ∈ Icc la rb,
      w ((f ((p0,0),ε*v)).2-F (f ((p0,0),ε*v)).1)=V (f ((p0,0),ε*v)).1 := by
    intro v hv
    have hv' : v ∈ Icc lo hi := Icc_subset_Icc hlo.le hhi.le hv
    obtain ⟨y,hy,hτ,heC⟩ := hCover v hv'
    have hI : y ∈ Icc (l h) (r h) := by
      constructor
      · by_contra! H
        have hh := hτmono (Ioo_subset_Icc_self hy) (Ioo_subset_Icc_self hlI) H
        exact hh.not_ge (hτ ▸ hv.1)
      · by_contra! H
        have hh := hτmono (Ioo_subset_Icc_self hrI) (Ioo_subset_Icc_self hy) H
        exact hh.not_ge (hτ ▸ hv.2)
    rw [heC,hMatch _ (γ.clock_mem _ (Ioo_subset_Icc_self hy)),
      γ.realizes _ (Ioo_subset_Icc_self hy)]
    change w (y+F (z y)-F (z y))=V (z y)
    rw [add_sub_cancel_right]
    exact (he hI).trans (hZval y hy).2.2.symm
  have hzH : s < Z h := hZh ▸ (hZval _ hlI).1
  have hzHs : if side then 1 < Z h else Z h < 1 := hZh ▸ (hZval _ hlI).2.1
  have hVzH : V (Z h)=h := by rw [← hZh,(hZval _ hlI).2.2,hu]
  have H := physical_endpoints_are_canonical hs hs1 hj hzCap side false hCapSide
    hh.1 hh.2 htCap hVp hp0 hSideP hVzH hzH hzHs hlo hLr hhi (hlo.trans hLzero)
    (hRzero.trans hhi) ε (by simp [ε]) hInit
    (fun v hv => hReg _ (hPhys _ hv))
    (fun v hv => hODE _ (hPhys _ hv)) hCap hSide Ld Rd
    (by rwa [hεla]) (by rwa [hεrb]) hSlice (by simpa using hU)
  simpa [hLd,hRd] using H

end Perko.StandardAnalyticFlow
