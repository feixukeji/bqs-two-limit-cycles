import Perko.Dynamics

namespace Perko.CoppelRE
open Set

/-- In the time orientation of §3.3, the weighted damping is negative
between the two cuts. -/
theorem middle_sign {f g : ℝ → ℝ} {a b lam : ℝ}
    (ha : a < 0) (hb : 0 < b) (hf : f 0 < 0) (hg : g 0 = 0)
    (hL : ∀ x ∈ Ico a 0, g x < 0) (hR : ∀ x ∈ Ioc 0 b, 0 < g x)
    (hmL : StrictMonoOn (fun x => f x/g x) (Ico a 0))
    (hmR : StrictMonoOn (fun x => f x/g x) (Ioc 0 b))
    (heL : f a/g a = lam) (heR : f b/g b = lam) :
    ∀ x ∈ Ioo a b, f x-lam*g x < 0 := by
  intro x hx
  rcases lt_trichotomy x 0 with H|rfl|H
  · have hm := hmL ⟨le_rfl,ha⟩ ⟨hx.1.le,H⟩ hx.1
    have hg := hL x ⟨hx.1.le,H⟩
    change f a/g a < f x/g x at hm
    rw [heL] at hm
    have := (lt_div_iff_of_neg hg).mp hm
    linarith
  · simpa [hg] using hf
  · have hm := hmR ⟨H,hx.2.le⟩ ⟨hb,le_rfl⟩ hx.2
    have hg := hR x ⟨H,hx.2.le⟩
    change f x/g x < f b/g b at hm
    rw [heR] at hm
    have := (div_lt_iff₀ hg).mp hm
    linarith

/-- Strictly ordered signed endpoint ratios yield both cuts once
the near-equilibrium values straddle a common lam. -/
theorem exists_two_cuts {m : ℝ → ℝ} {a L R b : ℝ}
    (ha : a < L) (hb : R < b) (hL : L < 0) (hR : 0 < R)
    (hcL : ContinuousOn m (Icc a L)) (hcR : ContinuousOn m (Icc R b))
    (hm : m a < m b) (hml : m b < m L) (hmr : m R < m a) :
    ∃ lam, m a < lam ∧ lam < m b ∧
      ∃ l ∈ Ioo a 0, ∃ r ∈ Ioo 0 b, m l=lam ∧ m r=lam := by
  obtain ⟨lam,hA,hB⟩ := exists_between hm
  obtain ⟨l,hl,hl'⟩ := intermediate_value_Icc ha.le hcL
    (show lam ∈ Icc (m a) (m L) from ⟨hA.le,hB.le.trans hml.le⟩)
  obtain ⟨r,hr,hr'⟩ := intermediate_value_Icc hb.le hcR
    (show lam ∈ Icc (m R) (m b) from ⟨hmr.le.trans hA.le,hB.le⟩)
  have hla : a < l := lt_of_le_of_ne hl.1 (fun H => by rw [← H] at hl'; exact hA.ne hl')
  have hrb : r < b := lt_of_le_of_ne hr.2 (fun H => by rw [H] at hr'; exact hB.ne hr'.symm)
  exact ⟨lam,hA,hB,l,⟨hla,hl.2.trans_lt hL⟩,r,⟨hR.trans_le hr.1,hrb⟩,hl',hr'⟩

/-- Differential coefficient of the middle 1-form (f−lamg) dx/U in the
vertical direction, including the sign needed for Green comparison. -/
theorem middle_coefficient {ψ : ℝ → ℝ} {c F P y : ℝ}
    (hψ : HasDerivAt ψ P y) (hU : ψ y-F ≠ 0) :
    HasDerivAt (fun v => c/(ψ v-F)) (-c*P/(ψ y-F)^2) y := by
  have H := (hasDerivAt_const y c).div (hψ.sub_const F) hU
  convert H using 1
  simp

/-- Two-cut side 1-form has coefficient −(m−lam); compare derivatives
without requiring strict negativity at every point of a strict monotone branch. -/
theorem outer_coefficient {m : ℝ → ℝ} {lam d x : ℝ}
    (hm : HasDerivAt m d x) :
    HasDerivAt (fun z => -(m z-lam)) (-d) x :=
  (hm.sub_const lam).neg


/-- The weighted section coordinate removes the endpoint normal-velocity
factor. This is the exact cancellation needed by the open two-cut
comparison; the unweighted derivative formula does not suffice. -/
theorem weighted_multiplier {U ξ ret : ℝ → ℝ} {s d lam I : ℝ}
    (hret : HasDerivAt ret d s)
    (hξ : HasDerivAt ξ (Real.exp (-lam*ret s)*U (ret s)) (ret s))
    (hm : U (ret s)*d = U s*Real.exp (-I)) :
    HasDerivAt (ξ ∘ ret)
      (Real.exp (-lam*s)*U s*Real.exp (-(I+lam*(ret s-s)))) s := by
  have hd := hξ.comp s hret
  convert hd using 1
  have he : -lam*s + -(I+lam*(ret s-s)) = -lam*ret s + -I := by ring
  calc
    _ = U s * (Real.exp (-lam*s)*Real.exp (-(I+lam*(ret s-s)))) := by ring
    _ = U s * (Real.exp (-lam*ret s)*Real.exp (-I)) := by rw [←Real.exp_add,he,Real.exp_add]
    _ = Real.exp (-lam*ret s) * (U s * Real.exp (-I)) := by ring
    _ = _ := by rw [←hm]; ring

/-- In an increasing section coordinate, if the weighted integral is
strictly increasing near a neutral fixed point, that point cannot have
positive displacement on its left. This is precisely the endpoint
argument; it assumes neither hyperbolicity nor the topological existence
of an innermost cycle. -/
theorem neutral_displacement_left {R I : ℝ → ℝ} {a b : ℝ}
    (hab : a < b) (hRc : ContinuousOn R (Icc a b)) (hRb : R b=b)
    (hI : StrictMonoOn I (Icc a b)) (hI0 : I b=0)
    (hR : ∀ x ∈ Ioo a b, HasDerivAt R (Real.exp (-I x)) x) :
    ∀ x ∈ Ico a b, R x < x := by
  let D := fun x => R x-x
  have hDc : ContinuousOn D (Icc a b) := hRc.sub continuousOn_id
  have hm : StrictMonoOn D (Icc a b) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc a b) hDc
    intro x hx
    rw [interior_Icc] at hx
    have hh := (hR x hx).sub (hasDerivAt_id x)
    have hd : HasDerivAt D (Real.exp (-I x)-1) x := hh
    rw [hd.deriv]
    have hIneg := hI (show x ∈ Icc a b from ⟨hx.1.le,hx.2.le⟩)
      (show b ∈ Icc a b from ⟨hab.le,le_rfl⟩) hx.2
    rw [hI0] at hIneg
    exact sub_pos.mpr (Real.one_lt_exp_iff.mpr (neg_pos.mpr hIneg))
  intro x hx
  have ht := hm (show x ∈ Icc a b from ⟨hx.1,hx.2.le⟩)
    (show b ∈ Icc a b from ⟨hab.le,le_rfl⟩) hx.2
  change R x-x < R b-b at ht
  rw [hRb,sub_self] at ht
  exact sub_neg.mp ht

end Perko.CoppelRE
