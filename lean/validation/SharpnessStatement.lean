import Perko.Paper

/-! (a) Print the definitions used in the main statement with explicit instances.
(b) Restate the sharpness witness with explicit rational coefficients and
    Mathlib-only predicates, and close it from the project's lemmas. -/

set_option pp.explicit true in
#print Perko.ForwardBounded
set_option pp.explicit true in
#print Perko.ForwardFrom
set_option pp.explicit true in
#print Perko.IsLimitCycle
set_option pp.explicit true in
#print Perko.IsPeriodicOrbit
set_option pp.explicit true in
#print Perko.Solves
#print Perko.Quad
#print Perko.System
#check (Perko.theorem1_1 : Perko.PerkoConjecture)
#print axioms Perko.theorem1_1

/-- The norm on the plane is Mathlib's sup norm on a product. -/
example (a b : ℝ) : ‖((a, b) : Perko.Plane)‖ = max |a| |b| := by
  simp [Prod.norm_def, Real.norm_eq_abs]

namespace AuditSharp
noncomputable section

def bnum : ℝ := -143/120 + 1/2^120
def enum : ℝ := 1 - 1/2^120
def cnum : ℝ := 15/16 + 1/2^120

/-- x' = -x + b y + y², y' = x + e y - x y + c y². -/
def X : ℝ × ℝ → ℝ × ℝ := fun z =>
  (-z.1 + bnum*z.2 + z.2^2, z.1 + enum*z.2 - z.1*z.2 + cnum*z.2^2)

def PeriodicOrbit (X : ℝ × ℝ → ℝ × ℝ) (C : Set (ℝ × ℝ)) : Prop :=
  ∃ (γ : ℝ → ℝ × ℝ) (T : ℝ), 0 < T ∧ (∀ t, γ (t + T) = γ t) ∧
    (∀ t, HasDerivAt γ (X (γ t)) t) ∧ (∃ t, γ t ≠ γ 0) ∧ Set.range γ = C

def LimitCycle (X : ℝ × ℝ → ℝ × ℝ) (C : Set (ℝ × ℝ)) : Prop :=
  PeriodicOrbit X C ∧ ∃ U : Set (ℝ × ℝ), IsOpen U ∧ C ⊆ U ∧
    ∀ D, PeriodicOrbit X D → D ⊆ U → D = C

def Bounded (X : ℝ × ℝ → ℝ × ℝ) : Prop :=
  ∀ z : ℝ × ℝ,
    (∃ γ : ℝ → ℝ × ℝ, γ 0 = z ∧ ∀ t : ℝ, 0 ≤ t → HasDerivWithinAt γ (X (γ t)) (Set.Ici 0) t) ∧
    ∀ γ : ℝ → ℝ × ℝ, (γ 0 = z ∧ ∀ t : ℝ, 0 ≤ t → HasDerivWithinAt γ (X (γ t)) (Set.Ici 0) t) →
      ∃ R : ℝ, ∀ t : ℝ, 0 ≤ t → ‖γ t‖ ≤ R

theorem X_eq : X = Perko.SharpnessWitness.X := by
  funext z
  simp only [X, Perko.SharpnessWitness.X, Perko.NormalForms.formIII, bnum, enum, cnum,
    Perko.SharpnessWitness.b, Perko.SharpnessWitness.e, Perko.SharpnessWitness.c,
    Perko.SharpnessWitness.eps]
  apply Prod.ext <;> simp only <;> ring

theorem sharp_explicit :
    Bounded X ∧ ∃ C D : Set (ℝ × ℝ), C ≠ D ∧ LimitCycle X C ∧ LimitCycle X D ∧
      ∀ E, LimitCycle X E → E = C ∨ E = D := by
  have hb : Perko.ForwardBounded Perko.SharpnessWitness.X :=
    Perko.NormalForms.formIII_forwardBounded_of_strict (q := 1) (by norm_num)
      (by norm_num [Perko.SharpnessWitness.c, Perko.SharpnessWitness.eps])
  obtain ⟨C, D, hC, hD, hne⟩ := Perko.SharpnessWitness.two_isolated
  have hs : Perko.SharpnessWitness.system.field = Perko.SharpnessWitness.X :=
    Perko.SharpnessWitness.system_field
  have up := Perko.theorem1_1 Perko.SharpnessWitness.system
    Perko.SharpnessWitness.system_quadratic (hs ▸ hb)
  rw [hs] at up
  rw [X_eq]
  refine ⟨hb, C, D, hne, hC, hD, fun E hE => ?_⟩
  rcases up C D E hC hD hE with h | h | h
  · exact absurd h hne
  · exact Or.inl h.symm
  · exact Or.inr h.symm

end
end AuditSharp

#print axioms AuditSharp.sharp_explicit
