import Perko.Dynamics

open Filter Set
open scoped Topology
namespace Perko

/-- A monotone function with a positive period is constant, even on the
whole real line rather than only during one traversal. -/
theorem mono_periodic_eq {f : ℝ → ℝ} {T : ℝ} (hm : Monotone f)
    (hp : Function.Periodic f T) (hT : 0 < T) (a b : ℝ) : f a = f b := by
  suffices h : ∀ x y : ℝ, f x ≤ f y from le_antisymm (h a b) (h b a)
  intro x y
  obtain ⟨n, hn⟩ := exists_nat_gt ((x-y)/T)
  have h := (div_lt_iff₀ hT).mp hn
  calc
    f x ≤ f (y + (n : ℝ)*T) := hm (by linarith)
    _ = f y := hp.nat_mul n y

def lienard (g β : ℝ → ℝ) : Field := fun z => (z.2, -g z.1 + β z.1 * z.2)

/-- Along an actual orbit, the mechanical energy G(x)+v²/2 has derivative
β(x)v². Only the primitive at points of the trajectory is needed. -/
theorem trajectory_energy {g β G : ℝ → ℝ} {γ : ℝ → Plane}
    (h : Solves (lienard g β) γ) (hG : ∀ t, HasDerivAt G (g (γ t).1) (γ t).1) (t : ℝ) :
    HasDerivAt (fun u => G (γ u).1 + (γ u).2 ^ 2 / 2) (β (γ t).1 * (γ t).2^2) t := by
  have hx : HasDerivAt (fun u => (γ u).1) (γ t).2 t := (h t).fst
  have hv : HasDerivAt (fun u => (γ u).2) (-g (γ t).1 + β (γ t).1 * (γ t).2) t := (h t).snd
  convert ((hG t).comp t hx).add ((hv.pow 2).div_const 2) using 1
  · rfl
  · dsimp; ring

/-- If the damping has one sign and at most one zero along the orbit,
the energy argument excludes even a nonisolated periodic orbit. The
zero is allowed, including a double root (Table 1, case 1). -/
theorem no_cycle_of_signed_gain {g β G : ℝ → ℝ} {strip : Set ℝ} {σ root : ℝ}
    (hσ : σ ≠ 0) (hG : ∀ x ∈ strip, HasDerivAt G (g x) x)
    (hsign : ∀ x ∈ strip, 0 ≤ σ * β x) (hzero : ∀ x ∈ strip, β x = 0 → x = root)
    {C : Set Plane} (hstrip : ∀ z ∈ C, z.1 ∈ strip) : ¬IsPeriodicOrbit (lienard g β) C := by
  rintro ⟨γ, T, hT, hper, sol, ⟨t₀, hnon⟩, rfl⟩
  have hi (t) := hstrip (γ t) ⟨t, rfl⟩
  let E (t : ℝ) := σ * (G (γ t).1 + (γ t).2 ^ 2 / 2)
  have hE (t) : HasDerivAt E (σ * (β (γ t).1 * (γ t).2 ^ 2)) t :=
    (trajectory_energy sol (fun u => hG _ (hi u)) t).const_mul σ
  have hm : Monotone E := monotone_of_hasDerivAt_nonneg hE (fun t => by
    simpa [mul_assoc] using mul_nonneg (hsign _ (hi t)) (sq_nonneg (γ t).2))
  have hp : Function.Periodic E T := fun x => by simp [E, hper x]
  have heq := mono_periodic_eq hm hp hT
  have hforce (t) : β (γ t).1 * (γ t).2^2 = 0 := by
    have hc : E = fun _ => E 0 := funext (fun u => heq u 0)
    have hz := (hE t).deriv
    rw [hc, deriv_const] at hz
    exact (mul_eq_zero.mp hz.symm).resolve_left hσ
  have hv0 (t) : (γ t).2 = 0 := by
    by_contra hv
    have hd : HasDerivAt (fun u => (γ u).1) (γ t).2 t := (sol t).fst
    have vd : HasDerivAt (fun u => (γ u).2) (lienard g β (γ t)).2 t := (sol t).snd
    have vc := vd.continuousAt
    have hn : ∀ᶠ u in 𝓝 t, (γ u).2 ≠ 0 := vc.eventually_ne hv
    have hx : (fun u => (γ u).1) =ᶠ[𝓝 t] (fun _ => root) := by
      filter_upwards [hn] with u hu
      exact hzero _ (hi u) ((mul_eq_zero.mp (hforce u)).resolve_right (pow_ne_zero _ hu))
    have hconst := (hasDerivAt_const t root).congr_of_eventuallyEq hx
    exact hv (hd.unique hconst)
  have hx0 (t) : HasDerivAt (fun u => (γ u).1) 0 t := by
    have hd : HasDerivAt (fun u => (γ u).1) (γ t).2 t := (sol t).fst
    simpa [hv0 t] using hd
  have hmx : Monotone (fun u => (γ u).1) :=
    monotone_of_hasDerivAt_nonneg hx0 (fun _ => le_rfl)
  apply hnon
  exact Prod.ext (mono_periodic_eq hmx (fun u => congrArg Prod.fst (hper u)) hT t₀ 0)
    ((hv0 t₀).trans (hv0 0).symm)

/-- Equation (6.1) and Table 1's (7.1) restoring term, in the original time. -/
noncomputable def normalRest (s j z : ℝ) := (z-1)*(z-s)*(z+j)/z^2

noncomputable def normalPotential (s j z : ℝ) :=
  z^2/2 + (j-s-1)*z + (s-j-s*j)*Real.log z - (s*j)/z

theorem normalPotential_deriv (s j z : ℝ) (hz : z ≠ 0) :
    HasDerivAt (normalPotential s j) (normalRest s j z) z := by
  unfold normalPotential normalRest
  convert ((((hasDerivAt_id z).pow 2).div_const 2 |>.add ((hasDerivAt_id z).const_mul (j-s-1))
    |>.add ((Real.hasDerivAt_log hz).const_mul (s-j-s*j))).sub
    ((hasDerivAt_const z (s*j)).div (hasDerivAt_id z) hz)) using 1
  · rfl
  · dsimp; field_simp; ring

/-- §7.2 case 1: includes the equality m² = 4kw. An actual nonconstant
trajectory cannot attain and keep zero energy dissipation at a double root. -/
theorem case1_no_periodic {s j k m w : ℝ} (hs : 0 < s) (hk : 0 < k)
    (hδ : m^2-4*k*w ≤ 0) {C : Set Plane} (hstrip : ∀ z ∈ C, s < z.1) :
    ¬IsPeriodicOrbit (lienard (normalRest s j) (fun z => (k*z^2-m*z+w)/z^2)) C := by
  apply no_cycle_of_signed_gain (strip := Ioi s) (σ := 1) (root := m/(2*k))
    (G := normalPotential s j) one_ne_zero _ _ _ hstrip
  · intro x hx
    exact normalPotential_deriv _ _ _ (ne_of_gt (hs.trans hx))
  · intro x hx
    have hsq := sq_nonneg (2*k*x-m)
    have h : 0 ≤ 4*k*(k*x^2-m*x+w) := by nlinarith
    simpa using div_nonneg (nonneg_of_mul_nonneg_right h (by positivity)) (sq_nonneg x)
  · intro x hx hz
    have hn : k*x^2-m*x+w = 0 := (div_eq_zero_iff.mp hz).resolve_right
      (pow_ne_zero _ (ne_of_gt (hs.trans hx)))
    have h : (2*k*x-m)^2 = 0 := by nlinarith [sq_nonneg (2*k*x-m), congrArg (fun a : ℝ => 4*k*a) hn]
    have hr : 2*k*x-m = 0 := by simpa using h
    apply (eq_div_iff (by positivity)).2
    linarith

/-- §7.2 case 2, including ξ=s. -/
theorem case2_no_periodic {s j k η ξ : ℝ} (hs : 0 < s) (hk : 0 < k)
    (hηξ : η < ξ) (hξs : ξ ≤ s) {C : Set Plane} (hstrip : ∀ z ∈ C, s < z.1) :
    ¬IsPeriodicOrbit (lienard (normalRest s j) (fun z => k*(z-η)*(z-ξ)/z^2)) C := by
  have pos (x : ℝ) (hx : s < x) : 0 < k*(x-η)*(x-ξ)/x^2 := by
    have h₁ := sub_pos.mpr ((hηξ.trans_le hξs).trans hx)
    have h₂ := sub_pos.mpr (hξs.trans_lt hx)
    have h₃ := hs.trans hx
    positivity
  apply no_cycle_of_signed_gain (strip := Ioi s) (σ := 1) (root := 0)
    (G := normalPotential s j) one_ne_zero _ _ _ hstrip
  · intro x hx
    exact normalPotential_deriv _ _ _ (ne_of_gt (hs.trans hx))
  · intro x hx
    simpa using (pos x hx).le
  · intro x hx he
    exact ((pos x hx).ne' he).elim

end Perko
