import Perko.OrbitArms
import Theorems.BendixsonDulac.Lemmas.Orbit

namespace Perko.Geometry
open Set Filter
open scoped Topology

theorem derivative_pos_zero_sign {v : ℝ → ℝ} {s k : ℝ}
    (hv : v s = 0) (hd : HasDerivAt v k s) (hk : 0 < k) :
    (∀ᶠ t in 𝓝[>] s, 0 < v t) ∧ (∀ᶠ t in 𝓝[<] s, v t < 0) := by
  have hs : ∀ᶠ t in 𝓝[≠] s, 0 < slope v s t :=
    hd.tendsto_slope (Ioi_mem_nhds hk)
  constructor
  · filter_upwards [hs.filter_mono (nhdsWithin_mono _ (show Ioi s ⊆ {s}ᶜ from
      fun _ hx => ne_of_gt hx)), self_mem_nhdsWithin] with t hst ht
    rw [slope_def_field,hv,sub_zero] at hst
    rcases div_pos_iff.mp hst with H|H
    · exact H.1
    · have h : s < t := ht
      exact False.elim (H.2.not_ge (sub_nonneg.mpr h.le))
  · filter_upwards [hs.filter_mono (nhdsLT_le_nhdsNE s),
      self_mem_nhdsWithin] with t hst ht
    rw [slope_def_field,hv,sub_zero] at hst
    rcases div_pos_iff.mp hst with H|H
    · have h : t < s := ht
      exact False.elim (H.2.not_ge (sub_nonpos.mpr h.le))
    · exact H.1

/-- A derivative pointing upwards at a zero and another later zero
give a first return to zero, with positive speed between the two. -/
theorem followingRoot {v : ℝ → ℝ} {s r : ℝ}
    (hvc : Differentiable ℝ v) (hsr : s < r)
    (hvs : v s = 0) (hvr : v r = 0) (hsd : 0 < deriv v s) :
    ∃ t, s < t ∧ v t = 0 ∧ (∀ u ∈ Ioo s t, 0 < v u) ∧ deriv v t ≤ 0 := by
  have hnear := (derivative_pos_zero_sign hvs (hvc s).hasDerivAt hsd).1
  obtain ⟨c, hsc, hc⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hnear
  let b := (s+min c r)/2
  have hsb : s < b := by dsimp [b]; linarith [lt_min hsc hsr]
  have hsc' : s < c := hsc
  have hbc : b < c := by dsimp [b]; linarith [min_le_left c r]
  have hbr : b < r := by dsimp [b]; linarith [min_le_right c r]
  have hb : 0 < v b := hc ⟨hsb,hbc⟩
  let Z := Icc b r ∩ v ⁻¹' ({0}:Set ℝ)
  have hZc : IsCompact Z := isCompact_Icc.inter_right
    (isClosed_singleton.preimage hvc.continuous)
  have hZne : Z.Nonempty := ⟨r,⟨⟨hbr.le,le_rfl⟩,hvr⟩⟩
  obtain ⟨t, ht, hmin⟩ := hZc.exists_isMinOn hZne continuousOn_id
  have hbt : b < t := lt_of_le_of_ne ht.1.1 (by
    intro hEq
    have ht0 : v t = 0 := ht.2
    rw [← hEq] at ht0
    exact hb.ne' ht0)
  have hst := hsb.trans hbt
  have ht0 : v t = 0 := ht.2
  have hsign (u : ℝ) (hu : u ∈ Ioo s t) : 0 < v u := by
    by_cases hub : u ≤ b
    · exact hc ⟨hu.1,hub.trans_lt hbc⟩
    · by_contra! H
      obtain ⟨p, hp, hp0⟩ := intermediate_value_Icc' (le_of_not_ge hub)
        hvc.continuous.continuousOn (show 0 ∈ Icc (v u) (v b) from ⟨H,hb.le⟩)
      have hpZ : p ∈ Z := ⟨⟨hp.1,hp.2.trans (hu.2.le.trans ht.1.2)⟩,hp0⟩
      exact (not_lt_of_ge (hmin hpZ)) (hp.2.trans_lt hu.2)
  refine ⟨t,hst,ht0,hsign,?_⟩
  by_contra! H
  have hnegative := (derivative_pos_zero_sign ht0 (hvc t).hasDerivAt H).2
  have hI := Ioo_mem_nhdsLT (a:=s) (b:=t) hst
  have hf : ∀ᶠ u in 𝓝[<] t, False := by
    filter_upwards [hnegative,hI] with u hu hIu
    exact hu.not_gt (hsign u hIu)
  exact hf.exists.elim (fun _ h => h)

open TuriMath.BendixsonDulac

set_option maxHeartbeats 800000 in
/-- Proposition 4.4 for the upper normal form. Instead of Jordan separation,
the proof orders successive turning *energies*. The energy strictly drops
each time the sign of the velocity changes, contradicting the minimum
among left turning points on the compact periodic orbit. -/
theorem noPeriodicUpperNonposTrace {d a h c : ℝ} {C : Set Perko.Plane}
    (hd : 0 < d) (ha : 0 < a) (hc : c ≤ 2) (hB : c*h ≤ 1+d*a)
    (hC : ∀ p ∈ C, 0 < p.1) :
    ¬Perko.IsPeriodicOrbit (upperField d a h c) C := by
  rintro ⟨γ,T,hT,hper,sol,⟨n,hn⟩,rfl⟩
  let z (u : ℝ) := (γ u).1
  let v (u : ℝ) := (γ u).2
  let G := heightEnergy d a h
  let R : Set Perko.Plane := {p | 0 < p.1}
  let F := upperField d a h c
  have hz (u : ℝ) : 0 < z u := hC (γ u) (mem_range_self u)
  have hzd (u : ℝ) : HasDerivAt z (z u * v u) u := by
    simpa [z,v,upperField] using (sol u).hasFDerivAt.fst.hasDerivAt
  have hvd (u : ℝ) : HasDerivAt v (F (γ u)).2 u := by
    simpa [v,F] using (sol u).hasFDerivAt.snd.hasDerivAt
  have hVd : Differentiable ℝ v := fun u => (hvd u).differentiableAt
  have hZc : Continuous z := (show Differentiable ℝ z from fun u => (hzd u).differentiableAt).continuous
  have hR : IsOpen R := isOpen_lt continuous_const continuous_fst
  have hFc : ContDiffOn ℝ 1 F R := by
    apply ContDiffOn.prodMk
    · exact (contDiff_fst.mul contDiff_snd).contDiffOn
    · have h₁ : ContDiffOn ℝ 1 (fun p : Perko.Plane => p.1) R := contDiff_fst.contDiffOn
      have h₂ : ContDiffOn ℝ 1 (fun p : Perko.Plane => p.2) R := contDiff_snd.contDiffOn
      have hne : ∀ p ∈ R, p.1 ≠ 0 := fun p hp => (show 0 < p.1 from hp).ne'
      have hg : ContDiffOn ℝ 1 (fun p : Perko.Plane => restoring (d*a) (d+a) h p.1) R := by
        unfold restoring
        exact (h₁.sub contDiffOn_const).mul
          ((h₁.add contDiffOn_const).add (contDiffOn_const.div h₁ hne))
      have hK : ContDiffOn ℝ 1 (fun p : Perko.Plane => gain c (d*a) h p.1) R := by
        unfold gain
        exact ((contDiffOn_const.mul h₁).sub contDiffOn_const).sub
          (contDiffOn_const.div h₁ hne)
      exact hg.neg.add (hK.mul h₂)
  have hsol : A.IsNonconstPeriodicSolIn (fun p => (F p).1) (fun p => (F p).2) R γ :=
    ⟨sol, ⟨T,hT,hper⟩, ⟨n,0,hn⟩, hz⟩
  have hCcompact := compact_range_of hsol
  have hneq (u : ℝ) (hv : v u = 0) : z u ≠ h := by
    intro H
    have hzero : (F (γ u)).1 = 0 ∧ (F (γ u)).2 = 0 := by
      change z u*v u = 0 ∧
        -restoring (d*a) (d+a) h (z u) + gain c (d*a) h (z u)*v u = 0
      simp [H,hv,restoring]
    have hconst := const_of_zero hR hFc.fst hFc.snd hsol hzero
    exact hn ((hconst n).trans (hconst 0).symm)
  have hTurnDer (u : ℝ) (hv : v u = 0) :
      deriv v u = -(z u - h)*(z u+(d+a)+d*a/z u) := by
    rw [(hvd u).deriv]
    change -restoring (d*a) (d+a) h (z u) + gain c (d*a) h (z u)*v u = _
    simp [hv,restoring]
    ring
  have hfactor (u : ℝ) : 0 < z u+(d+a)+d*a/z u := by
    have hzu := hz u
    positivity
  have hpos (u : ℝ) (hv : v u = 0) (hu : z u < h) : 0 < deriv v u := by
    rw [hTurnDer u hv]
    exact mul_pos (neg_pos.mpr (sub_neg.mpr hu)) (hfactor u)
  have hneg (u : ℝ) (hv : v u = 0) (hu : h < z u) : deriv v u < 0 := by
    rw [hTurnDer u hv]
    exact mul_neg_of_neg_of_pos (neg_neg_of_pos (sub_pos.mpr hu)) (hfactor u)
  have nextRight {s : ℝ} (hs0 : v s = 0) (hL : z s < h) :
      ∃ t, s < t ∧ v t = 0 ∧ h < z t ∧ ∀ u ∈ Ioo s t, 0 < v u := by
    have hvsT : v (s+T) = 0 := by unfold v; rw [hper s]; exact hs0
    obtain ⟨t,hst,ht0,hvel,htD⟩ := followingRoot hVd
      (lt_add_of_pos_right s hT) hs0 hvsT (hpos s hs0 hL)
    refine ⟨t,hst,ht0,?_,hvel⟩
    apply lt_of_le_of_ne _ (hneq t ht0).symm
    exact le_of_not_gt (fun H => (hpos t ht0 H).not_ge htD)
  have nextLeft {s : ℝ} (hs0 : v s = 0) (hR : h < z s) :
      ∃ t, s < t ∧ v t = 0 ∧ z t < h ∧ ∀ u ∈ Ioo s t, v u < 0 := by
    have hdneg (u : ℝ) : deriv (-v) u = -deriv v u :=
      ((hVd u).hasDerivAt.neg).deriv
    have hvsT : -v (s+T) = 0 := by unfold v; rw [hper s, show (γ s).2=0 from hs0, neg_zero]
    obtain ⟨t,hst,ht0,hvel,htD⟩ := followingRoot hVd.neg
      (lt_add_of_pos_right s hT) (by simp [hs0]) hvsT
      (by rw [hdneg]; exact neg_pos.mpr (hneg s hs0 hR))
    have ht0' : v t = 0 := neg_eq_zero.mp ht0
    refine ⟨t,hst,ht0',?_,fun u hu => neg_pos.mp (hvel u hu)⟩
    apply lt_of_le_of_ne _ (hneq t ht0')
    rw [hdneg] at htD
    exact le_of_not_gt (fun H => (hneg t ht0' H).not_ge (neg_nonpos.mp htD))
  have hleft : ∃ s, v s = 0 ∧ z s < h := by
    obtain ⟨t,_,ht⟩ := exists_hasDerivAt_eq_zero hT hZc.continuousOn
      (show z 0 = z T by
        unfold z
        simpa using (congrArg Prod.fst (hper 0)).symm)
      (fun u _ => hzd u)
    have ht0 := (mul_eq_zero.mp ht).resolve_left (hz t).ne'
    rcases lt_or_gt_of_ne (hneq t ht0) with H|H
    · exact ⟨t,ht0,H⟩
    · obtain ⟨s,_,hs,hsz,_⟩ := nextLeft ht0 H
      exact ⟨s,hs,hsz⟩
  let L : Set Perko.Plane := range γ ∩
    (Prod.snd ⁻¹' ({0}:Set ℝ) ∩ Prod.fst ⁻¹' Iic h)
  have hLc : IsCompact L := hCcompact.inter_right
    ((isClosed_singleton.preimage continuous_snd).inter (isClosed_Iic.preimage continuous_fst))
  have hLne : L.Nonempty := by
    obtain ⟨s,hs,hzs⟩ := hleft
    exact ⟨γ s,⟨mem_range_self s,hs,hzs.le⟩⟩
  obtain ⟨p,hp,hpMax⟩ := hLc.exists_isMaxOn hLne continuous_fst.continuousOn
  obtain ⟨s,hs⟩ := hp.1
  subst p
  have hs0 : v s = 0 := hp.2.1
  have hsL : z s < h := lt_of_le_of_ne hp.2.2 (hneq s hs0)
  obtain ⟨t,hst,ht0,htR,hposArc⟩ := nextRight hs0 hsL
  obtain ⟨u,htu,hu0,huL,hnegArc⟩ := nextLeft ht0 htR
  have hgt : G (z t) < G (z s) :=
    positiveClock_turnOrder hd ha hc hB sol hz hst hsL htR hs0 ht0 hposArc
  have hgu : G (z u) < G (z t) :=
    negativeClock_turnOrder hd ha hc hB sol hz htu htR huL ht0 hu0 hnegArc
  have hmem : γ u ∈ L := ⟨mem_range_self u,hu0,huL.le⟩
  have hbest : z u ≤ z s := hpMax hmem
  have hcontra := (potential_antitone (h:=h) (mul_pos hd ha) (add_pos hd ha)).antitoneOn
    (show z u ∈ Ioc 0 h from ⟨hz u,huL.le⟩) (show z s ∈ Ioc 0 h from ⟨hz s,hsL.le⟩)
    hbest
  unfold G heightEnergy at hgt hgu
  linarith


/-- Equation (4.1) in the paper's literal coordinates (u,v), z = exp u. -/
noncomputable def upperLogField (d a h c : ℝ) : Perko.Field := fun p =>
  (p.2, -restoring (d*a) (d+a) h (Real.exp p.1) +
    gain c (d*a) h (Real.exp p.1)*p.2)

/-- Proposition 4.4 in exactly the logarithmic coordinates of the paper. -/
theorem noPeriodicUpperLogNonposTrace {d a h c : ℝ} {C : Set Perko.Plane}
    (hd : 0 < d) (ha : 0 < a) (hc : c ≤ 2) (hB : c*h ≤ 1+d*a) :
    ¬Perko.IsPeriodicOrbit (upperLogField d a h c) C := by
  rintro ⟨γ,T,hT,hper,sol,⟨s,hs⟩,_⟩
  let ψ (t : ℝ) : Perko.Plane := (Real.exp (γ t).1, (γ t).2)
  have hψT : Function.Periodic ψ T := fun t => by unfold ψ; rw [hper t]
  have hψd : Perko.Solves (upperField d a h c) ψ := by
    intro t
    have hU : HasDerivAt (fun u => (γ u).1) (γ t).2 t := by
      simpa [upperLogField] using (sol t).hasFDerivAt.fst.hasDerivAt
    have hV : HasDerivAt (fun u => (γ u).2) ((upperLogField d a h c (γ t)).2) t := by
      simpa using (sol t).hasFDerivAt.snd.hasDerivAt
    simpa [ψ,upperField,upperLogField] using hU.exp.prodMk hV
  have hψs : ψ s ≠ ψ 0 := by
    intro h
    apply hs
    have h₁ : Real.exp (γ s).1 = Real.exp (γ 0).1 := congrArg Prod.fst h
    have h₂ : (γ s).2 = (γ 0).2 := by
      have h' : (ψ s).2 = (ψ 0).2 := congrArg Prod.snd h
      exact h'
    exact Prod.ext (Real.exp_injective h₁) h₂
  exact noPeriodicUpperNonposTrace hd ha hc hB
    (fun p hp => by
      obtain ⟨t,rfl⟩ := hp
      exact Real.exp_pos _)
    ⟨ψ,T,hT,hψT,hψd,⟨s,hψs⟩,rfl⟩

end Perko.Geometry
