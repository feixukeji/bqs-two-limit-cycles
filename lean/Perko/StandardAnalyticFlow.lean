import Perko.PotentialProfiles
import Perko.Dynamics
import OAI.Analysis.LienardCycles.PolynomialModel

/-! Analytic local flow of the genuine rational standard field, including
its nonsingular axis z=1.  No scalar energy coordinate is inverted here,
so the local flow does not lose regularity at the axis. -/

namespace Perko.StandardAnalyticFlow

open Residues Filter Set
open scoped Topology ContDiff
open OAI.QuinticLienard.SmoothFlow

noncomputable def planeEquiv : Plane ≃L[ℝ] (Fin 2 → ℝ) :=
  (show Plane ≃ₗ[ℝ] (Fin 2 → ℝ) from
    { toFun := fun z => ![z.1,z.2]
      invFun := fun v => (v 0,v 1)
      left_inv := by intro z; rfl
      right_inv := by intro v; ext i; fin_cases i <;> rfl
      map_add' := by intros; ext i; fin_cases i <;> rfl
      map_smul' := by intros; ext i; fin_cases i <;> rfl }).toContinuousLinearEquiv

private lemma equiv_zero (z : Plane) : planeEquiv z 0 = z.1 := rfl
private lemma equiv_one (z : Plane) : planeEquiv z 1 = z.2 := rfl

private abbrev Expr := RationalExpr (Fin 2)
private def sub (a b : Expr) : Expr := .add a (.mul (.const (-1)) b)
private def Z : Expr := .coord 0
private def V : Expr := .coord 1
private def iz2 : Expr := .inv (.mul Z Z)

private def exprG (s j : ℝ) : Expr :=
  .mul (.mul (.mul (sub Z (.const 1)) (sub Z (.const s))) (.add Z (.const j))) iz2

private def exprB (k η ξ : ℝ) : Expr :=
  .mul (.mul (.mul (.const k) (sub Z (.const η))) (sub Z (.const ξ))) iz2

private def exprField (s j k η ξ : ℝ) : Fin 2 → Expr :=
  ![V, sub (.mul (exprB k η ξ) V) (exprG s j)]

noncomputable def physical (s j k η ξ : ℝ) : Field :=
  fun x => (x.2,-g s j x.1+damping k η ξ x.1*x.2)

private theorem evaluate {s j k η ξ : ℝ} (x : Plane) :
    (fun i => (exprField s j k η ξ i).eval (planeEquiv x)) =
      planeEquiv (physical s j k η ξ x) := by
  funext i
  fin_cases i
  · simp [exprField, V, RationalExpr.eval, equiv_zero, equiv_one, physical]
  · simp [exprField,V,Z,exprG,exprB,iz2,sub,RationalExpr.eval,equiv_zero,equiv_one,physical,
      g,damping,div_eq_mul_inv,pow_two]
    ring

private theorem regular {s j k η ξ : ℝ} {x : Plane} (hx : x.1 ≠ 0) :
    ∀ i, (exprField s j k η ξ i).RegularAt (planeEquiv x) := by
  intro i
  fin_cases i <;> simp [exprField,V,Z,exprG,exprB,iz2,sub,
    RationalExpr.RegularAt,RationalExpr.eval,equiv_zero,hx]

/-- The original normalized vector field has analytic dependence on its
initial point and on time, near any finite point of the physical strip. -/
theorem local_physical_flow {s j k η ξ : ℝ} {x : Plane} (hx : x.1 ≠ 0) :
    ∃ f : Plane × ℝ → Plane,
      ContDiffAt ℝ ω f (x,0) ∧
      ∀ᶠ p in 𝓝 (x,(0:ℝ)), f (p.1,0) = p.1 ∧
        HasDerivAt (fun t => f (p.1,t)) (physical s j k η ξ (f p)) p.2 := by
  let expr := exprField s j k η ξ
  exact OAI.QuinticLienard.PolynomialModel.local_flow_equiv planeEquiv
    (physical s j k η ξ) (fun x i => (expr i).eval x) evaluate
    (RationalExpr.local_flow expr (planeEquiv x) (regular hx))


open Perko.Standard

theorem physical_eq_standard (s j k η ξ : ℝ) :
    physical s j k η ξ = standardField s j k η ξ := rfl

theorem primitive_contDiffAt {k η ξ z : ℝ} (hz : z ≠ 0) :
    ContDiffAt ℝ ω (primitiveF k η ξ) z := by
  unfold primitiveF
  have hlog : ContDiffAt ℝ ω Real.log z := (contDiffAt_id (n := ω)).log hz
  have hinv : ContDiffAt ℝ ω (fun u : ℝ => u⁻¹) z := (contDiffAt_id (n := ω)).inv hz
  fun_prop (disch := assumption)

theorem potential_contDiffAt {s j z : ℝ} (hz : z ≠ 0) :
    ContDiffAt ℝ ω (potentialV s j) z := by
  unfold potentialV
  have hlog : ContDiffAt ℝ ω Real.log z := (contDiffAt_id (n := ω)).log hz
  have hinv : ContDiffAt ℝ ω (fun u : ℝ => u⁻¹) z := (contDiffAt_id (n := ω)).inv hz
  fun_prop (disch := assumption)

/-- Local analytic passage with the Liénard ordinate as clock, before
inverting the potential. It is available exactly away from g(z)=0. -/
theorem local_ordinate_clock {s j k η ξ : ℝ} {x : Plane} (hx : 0 < x.1)
    (hg : g s j x.1 ≠ 0) :
    let ordinate : Plane → ℝ := fun p => p.2-primitiveF k η ξ p.1
    ∃ f : Plane × ℝ → Plane, ∃ τ : Plane × ℝ → ℝ,
      ContDiffAt ℝ ω f (x,0) ∧ ContDiffAt ℝ ω τ (x,ordinate x) ∧
      f (x,0)=x ∧ τ (x,ordinate x)=0 ∧
      (∀ᶠ p in 𝓝 (x,(0:ℝ)), f (p.1,0)=p.1 ∧
        HasDerivAt (fun t => f (p.1,t)) (standardField s j k η ξ (f p)) p.2) ∧
      ∀ᶠ p in 𝓝 (x,ordinate x), ordinate (f (p.1,τ p))=p.2 := by
  intro ordinate
  obtain ⟨f,hf,hFlow⟩ := local_physical_flow (s:=s) (j:=j) (k:=k) (η:=η) (ξ:=ξ) hx.ne'
  have hF0 := hFlow.self_of_nhds
  have h0 : f (x,0)=x := hF0.1
  let T (p : Plane × ℝ) := ordinate (f p)
  have ha : ContDiffAt ℝ ω (primitiveF k η ξ) (f (x,0)).1 := by
    rw [h0]
    exact primitive_contDiffAt hx.ne'
  have hfF : ContDiffAt ℝ ω (fun p => primitiveF k η ξ (f p).1) (x,0) :=
    ha.comp (f := fun p : Plane × ℝ => (f p).1) (g := primitiveF k η ξ) (x,0) hf.fst
  have hTa : ContDiffAt ℝ ω T (x,0) := hf.snd.sub hfF
  have hDer : HasDerivAt (fun t => T (x,t)) (-g s j x.1) 0 := by
    have hb : HasDerivAt (primitiveF k η ξ) (damping k η ξ (f (x,0)).1) (f (x,0)).1 := by
      rw [h0]
      exact primitiveF_deriv hx
    have hfz : HasDerivAt (fun t : ℝ => (f (x,t)).1) (f (x,0)).2 0 :=
      hF0.2.fst
    have hfv : HasDerivAt (fun t : ℝ => (f (x,t)).2)
        (-g s j (f (x,0)).1+damping k η ξ (f (x,0)).1*(f (x,0)).2) 0 :=
      hF0.2.snd
    have h := hfv.sub (hb.comp (0:ℝ) hfz)
    rw [h0, add_sub_cancel_right] at h
    exact h
  have hY : T (x,0)=ordinate x := by simp [T,h0]
  obtain ⟨τ,hτ,hτ0,hτeq⟩ := OAI.QuinticLienard.ArcEndpoints.level_hit hTa hDer hY (neg_ne_zero.mpr hg)
  exact ⟨f,τ,hf,hτ,h0,hτ0,hFlow,hτeq⟩


/-- Potential inversion is local to a regular point of a branch. -/
theorem local_potential_inverse {s j z : ℝ} (hz : 0 < z) (hg : g s j z ≠ 0) :
    let u := potentialV s j z
    ∃ ζ : ℝ → ℝ, ContDiffAt ℝ ω ζ u ∧ ζ u=z ∧
      ∀ᶠ v in 𝓝 u, potentialV s j (ζ v)=v := by
  intro u
  let w (p : ℝ × ℝ) := potentialV s j p.2
  have hW : ContDiffAt ℝ ω w (0,z) :=
    (potential_contDiffAt (s:=s) (j:=j) hz.ne').comp
      (f := Prod.snd) (g := potentialV s j) ((0:ℝ),z) contDiffAt_snd
  have hD : HasDerivAt (fun t => w (0,t)) (g s j z) z := potentialV_deriv hz
  obtain ⟨Y,hD,hz0,hInv⟩ := OAI.QuinticLienard.ArcEndpoints.level_hit hW hD (show w (0,z)=u from rfl) hg
  let ζ (v : ℝ) := Y (0,v)
  have hζ : ContDiffAt ℝ ω ζ u :=
    hD.comp (f := fun v : ℝ => ((0:ℝ),v)) (g := Y) u
      (contDiffAt_const.prodMk contDiffAt_id)
  refine ⟨ζ,hζ,hz0,?_⟩
  have hC : ContinuousAt (fun v : ℝ => ((0:ℝ),v)) u :=
    continuousAt_const.prodMk continuousAt_id
  filter_upwards [hC.eventually hInv] with v hv
  exact hv

/-- The particular standard profile is analytic at a strictly interior,
nonzero potential attained on its designated branch. This is a local
statement and does not assert analytic extension across the saddle. -/
theorem normalized_profile_contDiffAt {s j k η ξ z : ℝ}
    (hs : 0 < s) (hs1 : s < 1) (hj : 0 < j) (hZ : s < z)
    (right rev : Bool) (hside : if right then 1 < z else z < 1) :
    let F := fun z => if rev then primitiveF k η ξ z else -primitiveF k η ξ z
    ContDiffAt ℝ ω (profile F (potentialV s j) (Ioi s) right) (potentialV s j z) := by
  intro F
  let S := normalized_setup (k:=k) (η:=η) (ξ:=ξ) hs hs1 hj rev
  have hz := hs.trans hZ
  have hg : g s j z ≠ 0 := by
    cases right
    · exact (S.gLeft z hZ hside).ne
    · exact (S.gRight z hZ hside).ne'
  obtain ⟨ζ,hζ,hζ0,hInv⟩ := local_potential_inverse hz hg
  have hBranch : ∀ᶠ u in 𝓝 (potentialV s j z), ζ u ∈ Branch (Ioi s) right := by
    have hleft : ∀ᶠ u in 𝓝 (potentialV s j z), s < ζ u :=
      continuousAt_const.eventually_lt hζ.continuousAt (by rw [hζ0]; exact hZ)
    cases right
    · have hright : ∀ᶠ u in 𝓝 (potentialV s j z), ζ u < 1 :=
        hζ.continuousAt.eventually_lt continuousAt_const (by rw [hζ0]; exact hside)
      filter_upwards [hleft,hright] with u hu hl
      exact ⟨hu,hl.le⟩
    · have hright : ∀ᶠ u in 𝓝 (potentialV s j z), 1 < ζ u :=
        continuousAt_const.eventually_lt hζ.continuousAt (by rw [hζ0]; exact hside)
      filter_upwards [hleft,hright] with u hu hl
      exact ⟨hu,hl.le⟩
  have hEq : F ∘ ζ =ᶠ[𝓝 (potentialV s j z)] profile F (potentialV s j) (Ioi s) right := by
    filter_upwards [hBranch,hInv] with u hu hv
    have hi := S.branchInverse_value hu
    rw [hv] at hi
    simp only [profile,Function.comp_apply,hi]
  have hFD : ContDiffAt ℝ ω F z := by
    cases rev
    · exact (primitive_contDiffAt (k:=k) (η:=η) (ξ:=ξ) hz.ne').neg
    · exact primitive_contDiffAt hz.ne'
  have hc : ContDiffAt ℝ ω F (ζ (potentialV s j z)) := by rw [hζ0]; exact hFD
  exact (hc.comp (g := F) (f := ζ) (potentialV s j z) hζ).congr_of_eventuallyEq hEq.symm


/-- Analytic dependence near a fixed compact piece of a true normalized
trajectory. Only a neighborhood of the compact piece is propagated. -/
theorem compact_physical_family {s j k η ξ a b c : ℝ} {γ : ℝ → Plane}
    (hac : a < c) (hcb : c < b) (hc : Continuous γ)
    (hpositive : ∀ t ∈ Icc a b, 0 < (γ t).1)
    (hd : ∀ t ∈ Icc a b, HasDerivAt γ (standardField s j k η ξ (γ t)) t) :
    ∃ f : Plane × ℝ → Plane, Continuous f ∧ (∀ x, f (x,0)=x) ∧
      (∀ t ∈ Icc a b, f (γ c,t-c)=γ t) ∧
      (∀ t ∈ Icc a b, ContDiffAt ℝ ω f (γ c,t-c)) ∧
      ∀ t ∈ Icc a b, ∀ᶠ p in 𝓝 (γ c,t-c),
        HasDerivAt (fun u => f (p.1,u)) (standardField s j k η ξ (f p)) p.2 := by
  let U : Set Plane := (fun x : Plane => x.1) ⁻¹' Ioi (0:ℝ)
  have hO : IsOpen U := continuous_fst.isOpen_preimage (Ioi (0:ℝ)) isOpen_Ioi
  have hD : ContDiffOn ℝ 1 (standardField s j k η ξ) U := by
    have hfst : ContDiffOn ℝ 1 (fun x : Plane => x.1) U := contDiff_fst.contDiffOn
    have hsnd : ContDiffOn ℝ 1 (fun x : Plane => x.2) U := contDiff_snd.contDiffOn
    have hZ : ∀ x ∈ U, x.1^2 ≠ 0 := fun x hx => pow_ne_zero 2 (show 0 < x.1 from hx).ne'
    have hG : ContDiffOn ℝ 1 (fun x : Plane => g s j x.1) U := by
      unfold g
      exact (((hfst.sub contDiffOn_const).mul (hfst.sub contDiffOn_const)).mul
        (hfst.add contDiffOn_const)).div (hfst.pow 2) hZ
    have hB : ContDiffOn ℝ 1 (fun x : Plane => damping k η ξ x.1) U := by
      unfold damping
      exact ((contDiffOn_const.mul (hfst.sub contDiffOn_const)).mul
        (hfst.sub contDiffOn_const)).div (hfst.pow 2) hZ
    exact hsnd.prodMk (hG.neg.add (hB.mul hsnd))
  apply OAI.QuinticLienard.GlobalODE.analytic_family_along_compact_solution
    (standardField s j k η ξ) hO hD _ hac hcb hc hpositive hd
  intro x hx
  have h := local_physical_flow (s:=s) (j:=j) (k:=k) (η:=η) (ξ:=ξ) (show 0 < x.1 from hx).ne'
  simpa only [physical_eq_standard] using h

/-- Axis hit time and its ordinate vary analytically in the physical
initial state when the limiting hit is transversal. -/
theorem axis_hit_in_family {f : Plane × ℝ → Plane} {x : Plane} {τ : ℝ}
    (hA : ContDiffAt ℝ ω f (x,τ)) (hAt : (f (x,τ)).1=1)
    (hD : HasDerivAt (fun u => f (x,u)) (standardField s j k η ξ (f (x,τ))) τ)
    (hV : (f (x,τ)).2 ≠ 0) :
    ∃ hit : Plane → ℝ, ContDiffAt ℝ ω hit x ∧ hit x=τ ∧
      ContDiffAt ℝ ω (fun y => (f (y,hit y)).2) x ∧
      ∀ᶠ y in 𝓝 x, (f (y,hit y)).1=1 := by
  have hDer : HasDerivAt (fun t => (f (x,t)).1) ((f (x,τ)).2) τ := hD.fst
  obtain ⟨Y,hY,hY0,heq⟩ := OAI.QuinticLienard.ArcEndpoints.level_hit hA.fst hDer hAt hV
  let hit (y : Plane) := Y (y,1)
  have hhit : ContDiffAt ℝ ω hit x :=
    hY.comp (f := fun y : Plane => (y,(1:ℝ))) (g := Y) x
      (contDiffAt_id.prodMk contDiffAt_const)
  have hz : ContDiffAt ℝ ω (fun y => (f (y,hit y)).2) x := by
    have hC : ContDiffAt ℝ ω f (x,hit x) := by
      change ContDiffAt ℝ ω f (x,Y (x,1))
      rw [hY0]
      exact hA
    exact hC.snd.comp (f := fun y : Plane => (y,hit y)) (g := fun p => (f p).2)
      x (contDiffAt_id.prodMk hhit)
  refine ⟨hit,hhit,hY0,hz,?_⟩
  have hC : ContinuousAt (fun y : Plane => (y,(1:ℝ))) x :=
    continuousAt_id.prodMk continuousAt_const
  filter_upwards [hC.eventually heq] with y hy
  exact hy


/-- Hit a moving physical base position rather than inverting potential at
the axis. The hit ordinate is analytic in the initial state and in this
physical base position; in particular its derivatives in initial state
have continuous axis limits. -/
theorem moving_position_hit_in_family {f : Plane × ℝ → Plane} {x : Plane} {τ : ℝ}
    {s j k η ξ : ℝ}
    (hA : ContDiffAt ℝ ω f (x,τ))
    (hD : HasDerivAt (fun u => f (x,u)) (standardField s j k η ξ (f (x,τ))) τ)
    (hV : (f (x,τ)).2 ≠ 0) (hz : (f (x,τ)).1 ≠ 0) :
    let xBase := (f (x,τ)).1
    let ordinate := fun z : Plane => z.2-primitiveF k η ξ z.1
    ∃ hit : Plane × ℝ → ℝ, ContDiffAt ℝ ω hit (x,xBase) ∧ hit (x,xBase)=τ ∧
      ContDiffAt ℝ ω (fun p => ordinate (f (p.1,hit p))) (x,xBase) ∧
      ∀ᶠ p in 𝓝 (x,xBase), (f (p.1,hit p)).1=p.2 := by
  intro xBase ordinate
  have hDer : HasDerivAt (fun t => (f (x,t)).1) ((f (x,τ)).2) τ := hD.fst
  obtain ⟨Y,hY,hY0,heq⟩ := OAI.QuinticLienard.ArcEndpoints.level_hit hA.fst hDer
    (show (f (x,τ)).1=xBase from rfl) hV
  use Y,hY,hY0
  have hf : ContDiffAt ℝ ω (fun p : Plane × ℝ => f (p.1,Y p)) (x,xBase) := by
    have hF : ContDiffAt ℝ ω f (x,Y (x,xBase)) := by rw [hY0]; exact hA
    exact hF.comp (f := fun p : Plane × ℝ => (p.1,Y p)) (g := f)
      (x,xBase) (contDiffAt_fst.prodMk hY)
  have hprim : ContDiffAt ℝ ω (primitiveF k η ξ) (f (x,Y (x,xBase))).1 := by
    rw [hY0]
    exact primitive_contDiffAt hz
  refine ⟨?_,heq⟩
  exact hf.snd.sub (hprim.comp (f := fun p : Plane × ℝ => (f (p.1,Y p)).1)
    (g := primitiveF k η ξ) (x,xBase) hf.fst)

end Perko.StandardAnalyticFlow
