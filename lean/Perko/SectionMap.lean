import Perko.StandardAnalyticFlow
import OAI.Analysis.LienardCycles.GlobalODE
import OAI.Analysis.LienardCycles.ArcEndpoints

/-! Work in physical coordinates near z=1. Potential has zero derivative
on the axis, but the actual flow crosses the section transversely with
velocity v ≠ 0. Regularity here is in initial data and physical height. -/
namespace Perko.SectionMap
open Set Filter Standard StandardAnalyticFlow OAI.QuinticLienard
open scoped Topology ContDiff
noncomputable section

theorem physical_smooth (s j k η ξ : ℝ) :
    ContDiffOn ℝ 1 (standardField s j k η ξ) {p : Plane | 0 < p.1} := by
  apply ContDiffOn.prodMk contDiff_snd.contDiffOn
  intro x hx
  change 0 < x.1 at hx
  unfold Residues.g Residues.damping
  fun_prop (disch := positivity)

/-- Nearby initial values and nearby physical levels have a common
analytic endpoint-ordinate map. We retain the actual flow it belongs to:
the time, z, and velocity cannot be picked independently. -/
theorem analytic_two_ends {s j k η ξ : ℝ} {γ : ℝ → Plane}
    (sol : Solves (standardField s j k η ξ) γ) (hpos : ∀ t, 0 < (γ t).1)
    {a t b : ℝ} (ha : a < t) (hb : t < b)
    (hva : (γ a).2 ≠ 0) (hvb : (γ b).2 ≠ 0) :
    ∃ (flow : Plane × ℝ → Plane) (τl τr : Plane × ℝ → ℝ),
      (∀ z, flow (z,0) = z) ∧ (∀ w ∈ Icc a b, flow (γ t,w-t) = γ w) ∧
      (∀ w ∈ Icc a b, ContDiffAt ℝ ω flow (γ t,w-t)) ∧
      (∀ w ∈ Icc a b, ∀ᶠ p in 𝓝 (γ t,w-t),
        HasDerivAt (fun T => flow (p.1,T)) (standardField s j k η ξ (flow p)) p.2) ∧
      ContDiffAt ℝ ω τl (γ t,(γ a).1) ∧ ContDiffAt ℝ ω τr (γ t,(γ b).1) ∧
      ContDiffAt ℝ ω (fun q : Plane × ℝ => (flow (q.1,τl q)).2) (γ t,(γ a).1) ∧
      ContDiffAt ℝ ω (fun q : Plane × ℝ => (flow (q.1,τr q)).2) (γ t,(γ b).1) ∧
      τl (γ t,(γ a).1) = a-t ∧ τr (γ t,(γ b).1) = b-t ∧
      (∀ᶠ q in 𝓝 (γ t,(γ a).1), (flow (q.1,τl q)).1 = q.2) ∧
      (∀ᶠ q in 𝓝 (γ t,(γ b).1), (flow (q.1,τr q)).1 = q.2) := by
  let U : Set Plane := {p | 0 < p.1}
  have hU : IsOpen U := isOpen_lt continuous_const continuous_fst
  have hV := physical_smooth s j k η ξ
  have hc : Continuous γ := (show Differentiable ℝ γ from fun w => (sol w).differentiableAt).continuous
  obtain ⟨f,_,hzero,hmatch,hana,hode⟩ :=
    GlobalODE.analytic_family_along_compact_solution (standardField s j k η ξ)
      hU hV (fun p hp => local_physical_flow (show p.1 ≠ 0 from (show 0 < p.1 from hp).ne'))
      ha hb hc (fun w _ => hpos w) (fun w _ => sol w)
  have endpoint (w : ℝ) (hw : w ∈ Icc a b) (hv : (γ w).2 ≠ 0) :
      ∃ τ : Plane × ℝ → ℝ, ContDiffAt ℝ ω τ (γ t,(γ w).1) ∧
        ContDiffAt ℝ ω (fun q : Plane × ℝ => (f (q.1,τ q)).2) (γ t,(γ w).1) ∧
        τ (γ t,(γ w).1) = w-t ∧
        ∀ᶠ q in 𝓝 (γ t,(γ w).1), (f (q.1,τ q)).1 = q.2 := by
    let Z (p : Plane × ℝ) := (f p).1
    have hDz : HasDerivAt (fun y => Z (γ t,y)) (γ w).2 (w-t) := by
      have hd := (hode w hw).self_of_nhds
      rw [← hmatch w hw]
      exact hd.fst
    have hf := hana w hw
    have he : Z (γ t,w-t) = (γ w).1 := congrArg Prod.fst (hmatch w hw)
    obtain ⟨τ,hτ,hv₀,hlevel⟩ := ArcEndpoints.level_hit hf.fst hDz he hv
    have hpair : ContDiffAt ℝ ω (fun q : Plane × ℝ => (q.1,τ q)) (γ t,(γ w).1) :=
      contDiffAt_fst.prodMk hτ
    have hF : ContDiffAt ℝ ω f ((γ t,(γ w).1).1,τ (γ t,(γ w).1)) := by simpa [hv₀] using hf
    exact ⟨τ,hτ,(hF.comp (f := fun q : Plane × ℝ => (q.1,τ q)) (γ t,(γ w).1) hpair).snd,hv₀,hlevel⟩
  have hab := ha.trans hb
  obtain ⟨l,hl,hlv,hl₀,hlg⟩ := endpoint a ⟨le_rfl,hab.le⟩ hva
  obtain ⟨r,hr,hrv,hr₀,hrg⟩ := endpoint b ⟨hab.le,le_rfl⟩ hvb
  exact ⟨f,l,r,hzero,hmatch,hana,hode,hl,hr,hlv,hrv,hl₀,hr₀,hlg,hrg⟩

/-- Positive width derivative: using the upper physical-axis ordinate B as
the coordinate, the other hit A(B) has negative derivative. Both the
midpoint and its width derivative are then analytic in (section,height-width)
at the actual axis point. This parametrization never differentiates
a singular energy inverse at zero. -/
theorem analytic_width_coordinates {A B : ℝ × ℝ → ℝ} {x z : ℝ}
    (hA : ContDiffAt ℝ ω A (z,x)) (hB : ContDiffAt ℝ ω B (z,x))
    {α β : ℝ} (ha : HasDerivAt (fun y => A (z,y)) α x)
    (hb : HasDerivAt (fun y => B (z,y)) β x) (hab : α < β) :
    let r (p : ℝ × ℝ) := (B p-A p)/2
    let m (p : ℝ × ℝ) := (B p+A p)/2
    ∃ xOf M : ℝ × ℝ → ℝ, xOf (z,r (z,x)) = x ∧ M (z,r (z,x)) = m (z,x) ∧
      ContDiffAt ℝ ω xOf (z,r (z,x)) ∧ ContDiffAt ℝ ω M (z,r (z,x)) ∧
      (∀ᶠ q in 𝓝 (z,r (z,x)), r (q.1,xOf q) = q.2 ∧ M q = m (q.1,xOf q)) ∧
      HasDerivAt (fun y => M (z,y)) ((β+α)/(β-α)) (r (z,x)) := by
  intro r m
  have hr : ContDiffAt ℝ ω r (z,x) := (hB.sub hA).div_const 2
  have hm : ContDiffAt ℝ ω m (z,x) := (hB.add hA).div_const 2
  have hdr := (hb.sub ha).div_const 2
  have hdm := (hb.add ha).div_const 2
  have hp : 0 < (β-α)/2 := by linarith
  let r₀ := r (z,x)
  obtain ⟨X,hX,hX0,hXeq⟩ := ArcEndpoints.level_hit hr hdr (h:=r₀) rfl hp.ne'
  let M (q : ℝ × ℝ) := m (q.1,X q)
  have hEx : ContDiffAt ℝ ω (fun q : ℝ × ℝ => (q.1,X q)) (z,r₀) := contDiffAt_fst.prodMk hX
  have hMe : ContDiffAt ℝ ω M (z,r₀) := by
    have h : ContDiffAt ℝ ω m ((fun q : ℝ × ℝ => (q.1,X q)) (z,r₀)) := by simpa [hX0] using hm
    exact h.comp (g:=m) (f:=fun q : ℝ × ℝ => (q.1,X q)) (z,r₀) hEx
  have hpair : ContinuousAt (fun y : ℝ => (z,y)) r₀ := continuousAt_const.prodMk continuousAt_id
  have inv : ∀ᶠ y in 𝓝 r₀, r (z,X (z,y)) = y := hpair.eventually hXeq
  have hXD := (hX.comp (f:=fun y : ℝ => (z,y)) r₀ (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt
    (by simp)
  have hlocal : HasDerivAt (fun y => r (z,y)) ((β-α)/2) (X (z,r₀)) := by simpa [hX0] using hdr
  have hdX := hlocal.of_local_left_inverse hXD.continuousAt hp.ne' inv
  have h1 : HasDerivAt (fun y => m (z,y)) ((β+α)/2) (X (z,r₀)) := by simpa [hX0] using hdm
  refine ⟨X,M,hX0,by change m (z,X (z,r₀)) = m (z,x); rw [hX0],hX,hMe, hXeq.mono (fun p hp => ⟨hp,rfl⟩),?_⟩
  convert h1.comp r₀ hdX using 1
  · rfl
  · field_simp

/-- A derivative in (-1,1) is the direct consequence of two strictly
oppositely oriented axis hits. -/
theorem abs_width_deriv_lt_one {α β : ℝ} (ha : α < 0) (hb : 0 < β) :
    |(β+α)/(β-α)| < 1 := by
  rw [abs_lt]
  have hp : 0 < β-α := by linarith
  constructor
  · apply (lt_div_iff₀ hp).2; linarith
  · apply (div_lt_iff₀ hp).2; linarith

end
end Perko.SectionMap
