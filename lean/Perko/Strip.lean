import Perko.Coordinates
import Perko.NoUpperCycle
namespace Perko
open Set Filter
open scoped Topology
/-- The left turning point of a periodic orbit for (7.1) must have z>s.
This derives the strip from the ODE, not a supposition about the nest. -/
theorem normal_strip {s j : ℝ} {β : ℝ → ℝ} (hs1 : s < 1) (hj : 0 < j)
    (hb : ContDiffOn ℝ 1 β (Ioi 0)) {C : Set Plane}
    (hC : IsPeriodicOrbit (lienard (normalRest s j) β) C)
    (hpos : ∀ p ∈ C, 0 < p.1) : ∀ p ∈ C, s < p.1 := by
  obtain ⟨γ,T,hT,hper,sol,⟨u,hu⟩,rfl⟩ := hC
  let x (t : ℝ) := (γ t).1
  let v (t : ℝ) := (γ t).2
  have dx (t) : HasDerivAt x (v t) t := (sol t).fst
  have dv (t) : HasDerivAt v (-normalRest s j (x t) + β (x t)*v t) t := (sol t).snd
  have hcx : Continuous x := continuous_iff_continuousAt.mpr fun t => (dx t).continuousAt
  have xcompact := Function.Periodic.compact_of_continuous (f := x) (c := T)
    (fun t => congrArg Prod.fst (hper t)) hT.ne' hcx
  obtain ⟨_, ⟨t₀,rfl⟩, hmin⟩ := xcompact.exists_isMinOn (range_nonempty x) continuousOn_id
  have hmi : ∀ t, x t₀ ≤ x t := fun t => hmin (mem_range_self t)
  have hloc : IsLocalMin x t₀ := Filter.Eventually.of_forall hmi
  have hv₀ : v t₀ = 0 := (dx t₀).deriv.symm.trans hloc.deriv_eq_zero
  have hz := hpos _ (mem_range_self t₀)
  change 0 < x t₀ at hz
  have hlt : s < x t₀ := by
    by_contra! hh
    have hgf (x₀) (hx₀ : 0 < x₀) : ContDiffAt ℝ 1 (normalRest s j) x₀ := by
      unfold normalRest; fun_prop (disch := positivity)
    rcases hh.lt_or_eq with h | h
    · have h1 := (h.trans hs1).not_ge
      have hg : 0 < normalRest s j (x t₀) := div_pos
        (mul_pos (mul_pos_of_neg_of_neg (sub_neg.mpr (lt_of_not_ge h1)) (sub_neg.mpr h))
          (add_pos hz hj)) (sq_pos_of_pos hz)
      have hdd : HasDerivAt (-v) (normalRest s j (x t₀)) t₀ := by
        simpa [hv₀] using (dv t₀).neg
      have hneg := (Geometry.derivative_pos_zero_sign (by simp [hv₀] : (-v) t₀ = 0) hdd hg).1
      obtain ⟨b,hb',hvb⟩ := (mem_nhdsGT_iff_exists_Ioo_subset.mp hneg)
      change t₀ < b at hb'
      have hmid : t₀ < (t₀+b)/2 := by linarith
      obtain ⟨c,hc,hsec⟩ := exists_hasDerivAt_eq_slope x (fun t => v t) hmid hcx.continuousOn (fun t _ => dx t)
      have hcneg : v c < 0 := by simpa using hvb (show c ∈ Ioo t₀ b from ⟨hc.1,by linarith [hc.2]⟩)
      have hnon : 0 ≤ (x ((t₀+b)/2)-x t₀)/(((t₀+b)/2)-t₀) :=
        div_nonneg (sub_nonneg.mpr (hmi _)) (sub_nonneg.mpr hmid.le)
      linarith
    · let U : Set Plane := Ioi (0 : ℝ) ×ˢ univ
      have hU : IsOpen U := isOpen_Ioi.prod isOpen_univ
      have bg : ContDiffOn ℝ 1 (fun p : Plane => β p.1) U :=
        hb.comp contDiff_fst.contDiffOn fun _ hp => hp.1
      have gg : ContDiffOn ℝ 1 (fun p : Plane => normalRest s j p.1) U :=
        (show ContDiffOn ℝ 1 (normalRest s j) (Ioi 0) from fun z hz => (hgf z hz).contDiffWithinAt).comp
          contDiff_fst.contDiffOn fun _ hp => hp.1
      have hthe : TuriMath.BendixsonDulac.A.IsNonconstPeriodicSolIn (fun p : Plane => p.2)
          (fun p => -normalRest s j p.1+β p.1*p.2) U γ :=
        ⟨sol, ⟨T,hT,hper⟩, ⟨u,0,hu⟩,fun t => ⟨hpos _ (mem_range_self t),trivial⟩⟩
      have hzero := TuriMath.BendixsonDulac.const_of_zero hU contDiff_snd.contDiffOn
        (gg.neg.add (bg.mul contDiff_snd.contDiffOn)) hthe (s:=t₀)
        (show v t₀ = 0 ∧ -normalRest s j (x t₀)+β (x t₀)*v t₀ = 0 from ⟨hv₀,by simp [hv₀,h,normalRest]⟩)
      exact hu ((hzero u).trans (hzero 0).symm)
  rintro _ ⟨t,rfl⟩
  exact hlt.trans_le (hmi t)
end Perko
