import Mathlib

/-! Statements in the coordinates and geometric counting convention of p. 1.
Forward solutions are defined *within* the closed half-line: a backward
extension is not part of the boundedness assumption. -/
namespace Perko

abbrev Plane := ℝ × ℝ
abbrev Field := Plane → Plane

/-- Coefficients of 1,x,y,x²,xy,y² in this order. -/
structure Quad where
  c : ℝ
  x : ℝ
  y : ℝ
  xx : ℝ
  xy : ℝ
  yy : ℝ

def Quad.eval (p : Quad) (z : Plane) : ℝ :=
  p.c + p.x*z.1 + p.y*z.2 + p.xx*z.1^2 + p.xy*z.1*z.2 + p.yy*z.2^2

def Quad.hasDegreeTwo (p : Quad) : Prop := p.xx ≠ 0 ∨ p.xy ≠ 0 ∨ p.yy ≠ 0

structure System where
  P : Quad
  Q : Quad

def System.field (s : System) : Field := fun z => (s.P.eval z, s.Q.eval z)
def System.quadratic (s : System) : Prop := s.P.hasDegreeTwo ∨ s.Q.hasDegreeTwo

def Solves (X : Field) (γ : ℝ → Plane) : Prop := ∀ t, HasDerivAt γ (X (γ t)) t

def ForwardFrom (X : Field) (z : Plane) (γ : ℝ → Plane) : Prop :=
  γ 0 = z ∧ ∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt γ (X (γ t)) (Set.Ici 0) t

def ForwardBounded (X : Field) : Prop :=
  ∀ z, (∃ γ, ForwardFrom X z γ) ∧
    ∀ γ, ForwardFrom X z γ → ∃ R : ℝ, ∀ t : ℝ, 0 ≤ t → ‖γ t‖ ≤ R

/-- A periodic orbit is the *range*, not the clock or initial condition. -/
def IsPeriodicOrbit (X : Field) (C : Set Plane) : Prop :=
  ∃ (γ : ℝ → Plane) (T : ℝ), 0 < T ∧ Function.Periodic γ T ∧ Solves X γ ∧
    (∃ t, γ t ≠ γ 0) ∧ Set.range γ = C

def IsLimitCycle (X : Field) (C : Set Plane) : Prop :=
  IsPeriodicOrbit X C ∧ ∃ U : Set Plane, IsOpen U ∧ C ⊆ U ∧
    ∀ D, IsPeriodicOrbit X D → D ⊆ U → D = C

/-- Three candidates cannot all be different; valid for finite and infinite sets. -/
def AtMostTwo {α : Type*} (p : α → Prop) : Prop :=
  ∀ a b c, p a → p b → p c → a = b ∨ a = c ∨ b = c

def AtMostOne {α : Type*} (p : α → Prop) : Prop :=
  ∀ a b, p a → p b → a = b

/-- Proposition, not a proof constant. Theorem 1.1, with no normal-form,
three-equilibria, nondegeneracy, or common global bound assumption. -/
def PerkoConjecture : Prop :=
  ∀ s : System, s.quadratic → ForwardBounded s.field → AtMostTwo (IsLimitCycle s.field)

theorem AtMostTwo.mono {α : Type*} {p q : α → Prop} (hp : AtMostTwo p)
    (h : ∀ a, q a → p a) : AtMostTwo q :=
  fun a b c ha hb hc => hp a b c (h a ha) (h b hb) (h c hc)

theorem AtMostOne.atMostTwo {α : Type*} {p : α → Prop} (hp : AtMostOne p) : AtMostTwo p :=
  fun a b _ ha hb _ => Or.inl (hp a b ha hb)

def Equilibrium (X : Field) (z : Plane) : Prop := X z = 0

/-- Exact one-or-two condition; in particular it does not include zero or
infinitely many equilibria. -/
def OneOrTwoEquilibria (X : Field) : Prop := (∃ z, Equilibrium X z) ∧ AtMostTwo (Equilibrium X)

end Perko
