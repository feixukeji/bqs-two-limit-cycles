import Perko.ClockArms
import Perko.Dynamics

namespace Perko.Geometry
open Set

/-- Upper normal form in the positive z coordinate (not log z). -/
noncomputable def upperField (d a h c : ℝ) : Perko.Field := fun p =>
  (p.1*p.2, -restoring (d*a) (d+a) h p.1 + gain c (d*a) h p.1*p.2)

noncomputable def heightEnergy (d a h z : ℝ) : ℝ :=
  potential (d*a) (d+a) h z - potential (d*a) (d+a) h h

/-- Construct a clock arm using only restrictions of one genuine ODE solution;
    the sign and flank are supplied for the indicated time subinterval. -/
private noncomputable def makeClockArm
    {d a h c m T : ℝ} {side pos : Bool} {γ : ℝ → Perko.Plane}
    (sol : Perko.Solves (upperField d a h c) γ)
    (hz : ∀ t, 0 < (γ t).1) (hT : 0 < T) (hSection : (γ m).1 = h)
    (hTurn : (γ (m + (dir side*dir pos)*T)).2 = 0)
    (hFlank : ∀ t ∈ Ioo 0 T, if side then h < (γ (m + (dir side*dir pos)*t)).1
      else (γ (m + (dir side*dir pos)*t)).1 < h)
    (hSign : ∀ t ∈ Ico 0 T, if pos then 0 < (γ (m + (dir side*dir pos)*t)).2
      else (γ (m + (dir side*dir pos)*t)).2 < 0) :
    ClockArm d a h c side pos := by
  let κ := dir side*dir pos
  let f (t : ℝ) := m + κ*t
  have hC : Continuous (γ ∘ f) := (show Continuous γ from
    (show Differentiable ℝ γ from fun t => (sol t).differentiableAt).continuous).comp
    (by unfold f; fun_prop)
  refine ⟨T,hT,(fun t => (γ (f t)).1),(fun t => (γ (f t)).2),
    hC.fst.continuousOn,hC.snd.continuousOn,(fun t _ => hz _),?_,hTurn,hFlank,hSign,?_,?_⟩
  · simpa [f] using hSection
  · intro t _
    have hf : HasDerivAt f κ t := by
      unfold f
      simpa using (((hasDerivAt_id t).const_mul κ).const_add m)
    have hh : HasDerivAt (fun u => (γ u).1) ((upperField d a h c (γ (f t))).1) (f t) := by
      simpa using (sol (f t)).hasFDerivAt.fst.hasDerivAt
    have H := hh.comp t hf
    convert H using 1
    · rfl
    · dsimp [upperField]; ring
  · intro t _
    have hf : HasDerivAt f κ t := by
      unfold f
      simpa using (((hasDerivAt_id t).const_mul κ).const_add m)
    have hh : HasDerivAt (fun u => (γ u).2) ((upperField d a h c (γ (f t))).2) (f t) := by
      simpa using (sol (f t)).hasFDerivAt.snd.hasDerivAt
    have H := hh.comp t hf
    convert H using 1
    · rfl
    · dsimp [upperField]; ring

/-- Consecutive left→right turns along a positive-velocity arc.
    No assumption about any other intersection of the orbit is needed. -/
theorem positiveClock_turnOrder
    {d a h c s t : ℝ} {γ : ℝ → Perko.Plane}
    (hd : 0 < d) (ha : 0 < a) (hc : c ≤ 2) (hB : c*h ≤ 1+d*a)
    (sol : Perko.Solves (upperField d a h c) γ)
    (hz : ∀ u, 0 < (γ u).1)
    (hst : s < t) (hL : (γ s).1 < h) (hR : h < (γ t).1)
    (hvs : (γ s).2 = 0) (hvt : (γ t).2 = 0)
    (hvel : ∀ u ∈ Ioo s t, 0 < (γ u).2) :
    heightEnergy d a h (γ t).1 < heightEnergy d a h (γ s).1 := by
  have hg : Continuous γ := (show Differentiable ℝ γ from fun u => (sol u).differentiableAt).continuous
  have hf : StrictMonoOn (fun u => (γ u).1) (Icc s t) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc s t) hg.fst.continuousOn
    intro u hu
    rw [interior_Icc] at hu
    have H : HasDerivAt (fun u => (γ u).1) ((γ u).1*(γ u).2) u := by
      simpa [upperField] using (sol u).hasFDerivAt.fst.hasDerivAt
    rw [H.deriv]
    exact mul_pos (hz u) (hvel u hu)
  obtain ⟨m, hmem, hsec⟩ := intermediate_value_Icc hst.le hg.fst.continuousOn
    (show h ∈ Icc (γ s).1 (γ t).1 from ⟨hL.le,hR.le⟩)
  have hsm : s < m := lt_of_le_of_ne hmem.1 (fun H => by rw [← H] at hsec; exact hL.ne hsec)
  have hmt : m < t := lt_of_le_of_ne hmem.2 (fun H => by rw [H] at hsec; exact hR.ne hsec.symm)
  let l : ClockArm d a h c false true :=
    makeClockArm (side:=false) (pos:=true) sol hz (sub_pos.mpr hsm) hsec
      (by simpa [dir] using hvs)
      (by
        intro u hu
        simp [dir]
        have hh1 : 0 < u := hu.1
        have hh2 : u < m-s := hu.2
        have h1 : s ≤ m-u := by linarith
        have h2 : m-u < m := by linarith
        simpa [hsec,sub_eq_add_neg] using hf (show m-u ∈ Icc s t from ⟨h1,h2.le.trans hmt.le⟩) hmem h2)
      (by
        intro u hu
        simp [dir]
        have hh1 : 0 ≤ u := hu.1
        have hh2 : u < m-s := hu.2
        exact hvel (m-u) ⟨by linarith, by linarith⟩)
  let r : ClockArm d a h c true true :=
    makeClockArm (side:=true) (pos:=true) sol hz (sub_pos.mpr hmt) hsec
      (by simpa [dir] using hvt)
      (by
        intro u hu
        simp [dir]
        have hh1 : 0 < u := hu.1
        have hh2 : u < t-m := hu.2
        have h1 : m < m+u := by linarith
        have h2 : m+u ≤ t := by linarith
        simpa [hsec,sub_eq_add_neg] using hf hmem (show m+u ∈ Icc s t from ⟨hsm.le.trans h1.le,h2⟩) h1)
      (by
        intro u hu
        simp [dir]
        have hh1 : 0 ≤ u := hu.1
        have hh2 : u < t-m := hu.2
        exact hvel (m+u) ⟨by linarith, by linarith⟩)
  obtain ⟨hLe, le, hle⟩ := l.toEnergy hd ha
  obtain ⟨hRe, re, hre⟩ := r.toEnergy hd ha
  have hs : l.v 0 = r.v 0 := by simp [l,r,makeClockArm]
  have H := positiveArms_turnOrder hd ha hc hB hLe hRe le re (hle.trans (hs.trans hre.symm))
  simpa [ClockArm.endpoint,heightEnergy,l,r,makeClockArm,dir] using H

/-- Consecutive right→left turns along a negative-velocity arc. -/
theorem negativeClock_turnOrder
    {d a h c s t : ℝ} {γ : ℝ → Perko.Plane}
    (hd : 0 < d) (ha : 0 < a) (hc : c ≤ 2) (hB : c*h ≤ 1+d*a)
    (sol : Perko.Solves (upperField d a h c) γ)
    (hz : ∀ u, 0 < (γ u).1)
    (hst : s < t) (hR : h < (γ s).1) (hL : (γ t).1 < h)
    (hvs : (γ s).2 = 0) (hvt : (γ t).2 = 0)
    (hvel : ∀ u ∈ Ioo s t, (γ u).2 < 0) :
    heightEnergy d a h (γ t).1 < heightEnergy d a h (γ s).1 := by
  have hg : Continuous γ := (show Differentiable ℝ γ from fun u => (sol u).differentiableAt).continuous
  have hf : StrictAntiOn (fun u => (γ u).1) (Icc s t) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc s t) hg.fst.continuousOn
    intro u hu
    rw [interior_Icc] at hu
    have H : HasDerivAt (fun u => (γ u).1) ((γ u).1*(γ u).2) u := by
      simpa [upperField] using (sol u).hasFDerivAt.fst.hasDerivAt
    rw [H.deriv]
    exact mul_neg_of_pos_of_neg (hz u) (hvel u hu)
  obtain ⟨m, hmem, hsec⟩ := intermediate_value_Icc' hst.le hg.fst.continuousOn
    (show h ∈ Icc (γ t).1 (γ s).1 from ⟨hL.le,hR.le⟩)
  have hsm : s < m := lt_of_le_of_ne hmem.1 (fun H => by rw [← H] at hsec; exact hR.ne hsec.symm)
  have hmt : m < t := lt_of_le_of_ne hmem.2 (fun H => by rw [H] at hsec; exact hL.ne hsec)
  let l : ClockArm d a h c false false :=
    makeClockArm (side:=false) (pos:=false) sol hz (sub_pos.mpr hmt) hsec
      (by simpa [dir] using hvt)
      (by
        intro u hu
        simp [dir]
        have hh1 : 0 < u := hu.1
        have hh2 : u < t-m := hu.2
        have h1 : m < m+u := by linarith
        have h2 : m+u ≤ t := by linarith
        simpa [hsec,sub_eq_add_neg] using hf hmem (show m+u ∈ Icc s t from ⟨hsm.le.trans h1.le,h2⟩) h1)
      (by
        intro u hu
        simp [dir]
        have hh1 : 0 ≤ u := hu.1
        have hh2 : u < t-m := hu.2
        exact hvel (m+u) ⟨by linarith, by linarith⟩)
  let r : ClockArm d a h c true false :=
    makeClockArm (side:=true) (pos:=false) sol hz (sub_pos.mpr hsm) hsec
      (by simpa [dir] using hvs)
      (by
        intro u hu
        simp [dir]
        have hh1 : 0 < u := hu.1
        have hh2 : u < m-s := hu.2
        have h1 : s ≤ m-u := by linarith
        have h2 : m-u < m := by linarith
        simpa [hsec,sub_eq_add_neg] using hf (show m-u ∈ Icc s t from ⟨h1,h2.le.trans hmt.le⟩) hmem h2)
      (by
        intro u hu
        simp [dir]
        have hh1 : 0 ≤ u := hu.1
        have hh2 : u < m-s := hu.2
        exact hvel (m-u) ⟨by linarith, by linarith⟩)
  obtain ⟨hLe, le, hle⟩ := l.toEnergy hd ha
  obtain ⟨hRe, re, hre⟩ := r.toEnergy hd ha
  have hs : l.v 0 = r.v 0 := by simp [l,r,makeClockArm]
  have H := negativeArms_turnOrder hd ha hc hB hLe hRe le re (hle.trans (hs.trans hre.symm))
  simpa [ClockArm.endpoint,heightEnergy,l,r,makeClockArm,dir] using H

end Perko.Geometry
