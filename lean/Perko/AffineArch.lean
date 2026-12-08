import Perko.InterceptComparison
import Perko.InterceptWeight
import Perko.ScalarMatches
import OAI.Analysis.LienardCycles.ArchSymmetries

namespace Perko.Standard
open Set Filter OAI.QuinticLienard
open ScalarArcs PolynomialModel QuadraticCoordinates
open scoped Topology ContDiff
noncomputable section

/-- The actual quadratic model supplies a true affine ODE arc, with the
specified endpoints. This is a statement about trajectories, not just H. -/
theorem affine_arch_at_width (d r : ℝ) (hr : 0 < r) :
    ∃ w : ℝ → ℝ, Continuous w ∧ w (H ((d,0),r)-r)=0 ∧ w (H ((d,0),r)+r)=0 ∧
    ∀ y ∈ Icc (H ((d,0),r)-r) (H ((d,0),r)+r), HasDerivAt w (d*w y-y) y := by
  let p : ℝ × ℝ := (d,0)
  obtain ⟨W,hc,_,_,ha⟩ := FixedWidthFamilies.witness PolynomialModel.profile profile_contDiff
    model_local_flow (γ:=fun _ : ℝ => p) (θ:=0) (h:=0) contDiffAt_const hr
  have arch := ha.self_of_nhds
  let w := fun y => W (0,y)
  have HA : IsArch (fun u : ℝ => d*u) w 0 (WidthCoordinates.peakAtWidth PolynomialModel.profile ((p,0),r))
      (H ((d,0),r)-r) (H ((d,0),r)+r) := by
    simpa [H,p,PolynomialModel.profile,w] using arch
  exact ⟨w,hc 0,HA.lower,HA.upper,HA.equation⟩

/-- §6.2 affine comparison. Only values of the actual profile on the arch
are used, so no differentiability of the energy profile at 0 is needed. -/
theorem midpoint_lt_affine_of_profile_lt {φ : ℝ → ℝ} {A B d : ℝ}
    (arc : ScalarArc φ A B) (hA : A < B)
    (hlt : ∀ y ∈ Ioo A B, φ (arc.u y) < d*arc.u y) :
    (A+B)/2 < H ((d,0),(B-A)/2) := by
  let r := (B-A)/2
  let m := (A+B)/2 - H ((d,0),r)
  obtain ⟨w,hc,hwa,hwb,hw⟩ := affine_arch_at_width d r (by dsimp [r]; linarith)
  have left : A-m=H ((d,0),r)-r := by dsimp [m,r]; ring
  have right : B-m=H ((d,0),r)+r := by dsimp [m,r]; ring
  let Z := fun y => w (y-m)-arc.u y
  have hZc : ContinuousOn Z (Icc A B) :=
    (hc.comp (continuous_id.sub continuous_const)).continuousOn.sub arc.continuous
  have hZa : Z A = 0 := by simp [Z,left,hwa,arc.lower]
  have hZb : Z B = 0 := by simp [Z,right,hwb,arc.upper]
  by_contra! hn
  have hm : 0 ≤ m := sub_nonneg.mpr hn
  apply ArcComparison.no_two_endpoints_of_strict_source (a:=fun _ => d)
    (f:=fun y => d*arc.u y-φ (arc.u y)+m) hA hZc hZa hZb continuousOn_const
  · intro y hy
    have Hm : y-m ∈ Icc (H ((d,0),r)-r) (H ((d,0),r)+r) := by
      rw [←left,←right]; exact ⟨sub_le_sub_right hy.1.le _,sub_le_sub_right hy.2.le _⟩
    have hdw : HasDerivAt (fun v => w (v-m)) (d*w (y-m)-(y-m)) y :=
      (hw (y-m) Hm).comp_sub_const y m
    have H := hdw.sub (arc.equation y hy)
    convert H using 1
    dsimp [Z]; ring
  · intro y hy; linarith [hlt y hy]

theorem affine_reflection (d r : ℝ) (hr : 0 < r) : H ((-d,0),r) = -H ((d,0),r) := by
  apply (ArchSymmetries.fixed_width_reflect PolynomialModel.profile profile_contDiff model_local_flow
    (p:=(d,0)) (q:=(-d,0)) (h:=0) hr _).2
  intro x; simp [PolynomialModel.profile]

/-- Strict comparison to H_d on a genuine right axis arm for B<Cθ².
The bound on the derivative is taken only where z>1. -/
theorem right_midpoint_lt_affine {s j k η ξ A B : ℝ} (hs : 0 < s) (hj : 0 < j)
    (hk : 0 < k) (hη : s < η) (hη1 : η < 1) (hξ : 1 ≤ ξ)
    (hsmall : Residues.residueB s j k η ξ < Residues.residueC s j k η ξ*(Residues.theta s j)^2)
    (arm : AxisArm (primitiveF k η ξ) (potentialV s j) (Ioi s) A B true) (hAB : A < B) :
    let d := Intercept.intercept s j (Residues.residueB s j k η ξ) (Residues.residueC s j k η ξ)
    (A+B)/2 < H ((d,0),(B-A)/2) := by
  intro d
  let V := potentialV s j; let F := primitiveF k η ξ
  have hs1 := hη.trans hη1
  have G := normalized_setup (k:=k) (η:=η) (ξ:=ξ) hs hs1 hj true
  have h1 : 0 < 1-s := sub_pos.mpr hs1
  have hsj := add_pos hs hj
  have hηp := hs.trans hη
  have hξp : 0 < ξ := lt_of_lt_of_le zero_lt_one hξ
  have hAs : Residues.residueA s j k η ξ ≤ 0 := by
    unfold Residues.residueA
    exact div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hk.le (sub_pos.mpr hη1).le) (sub_nonpos.mpr hξ)) (by positivity)
  have hBs : 0 < Residues.residueB s j k η ξ := by unfold Residues.residueB; have := sub_pos.mpr hη; have := sub_pos.mpr (hs1.trans_le hξ); positivity
  have hCs : 0 < Residues.residueC s j k η ξ := by unfold Residues.residueC; positivity
  apply midpoint_lt_affine_of_profile_lt (G.scalarArc arm) hAB
  intro y hy
  have hz : 1 < arm.z y := arm.side y hy
  have hξn := (add_pos zero_lt_one hj).ne'
  let D := fun w => d*V w-F w
  have hD (w : ℝ) (hw : 1 < w) : HasDerivAt D
      (d*Residues.g s j w-Residues.damping k η ξ w) w := by
    exact ((potentialV_deriv (s:=s) (j:=j) (zero_lt_one.trans hw)).const_mul d).sub (primitiveF_deriv (zero_lt_one.trans hw))
  have hstrict : StrictMonoOn D (Ici 1) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici 1)
    · intro w hw
      have hp : 0 < w := zero_lt_one.trans_le hw
      exact (((potentialV_deriv (s:=s) (j:=j) hp).const_mul d).sub (primitiveF_deriv hp)).continuousAt.continuousWithinAt
    · intro w hw
      rw [interior_Ici] at hw
      have hw' : 1 < w := hw
      have hw₀ := zero_lt_one.trans hw'
      have hws := hs1.trans hw'
      have hgj : 0 < Residues.g s j w := by unfold Residues.g; have := sub_pos.mpr hw'; have := sub_pos.mpr hws; positivity
      have H := (Intercept.slope_sides hs hs1 hj hAs hBs hCs hsmall hws).1 hw'
      rw [← Residues.residues_eq hs1.ne hξn hsj.ne' hw₀.ne' (sub_ne_zero.mpr hw'.ne') (sub_ne_zero.mpr hws.ne')
        (add_pos hw₀ hj).ne'] at H
      rw [(hD w hw').deriv]
      linarith [(div_lt_iff₀ hgj).mp H]
  have hvalue := hstrict (show (1:ℝ) ∈ Ici 1 from by simp) hz.le hz
  have he := G.branchInverse_value (right:=true) (z:=arm.z y) (show _ from ⟨arm.lives (Ioo_subset_Icc_self hy),hz.le⟩)
  change profile F V (Ioi s) true (V (arm.z y)) < d*V (arm.z y)
  change F (branchInverse V (Ioi s) true (V (arm.z y))) < _
  rw [he]
  have hzero : D 1 = 0 := by simp [D,F,V,primitiveF,potentialV]
  linarith only [hvalue,hzero,show D (arm.z y) = d*V (arm.z y)-F (arm.z y) from rfl]

end
end Perko.Standard
