import Perko.DPAlgebraAdapter
import Perko.DPTypeAB
import Perko.DPTypeC
import Perko.DPAngularEscape

namespace Perko.NormalForms
open Homogeneous
noncomputable section

def AffineTime.trans {X Y Z : Field} (h : AffineTime X Y) (k : AffineTime Y Z) :
    AffineTime X Z where
  A := h.A.trans k.A
  b := k.A h.b+k.b
  r := k.r*h.r
  hr := mul_pos k.hr h.hr
  fieldEq z := by
    change (k.r*h.r) • k.A (h.A (X z)) = Z (k.A (h.A z)+(k.A h.b+k.b))
    rw [mul_smul, ← map_smul, h.fieldEq, k.fieldEq, map_add, add_assoc]

def affine_of_basisConjugates {X Y : Field} {T : Plane ≃L[ℝ] Plane}
    (h : BasisConjugates X Y T) : AffineTime X Y where
  A := T.symm
  b := 0
  r := 1
  hr := zero_lt_one
  fieldEq z := by
    rw [one_smul,add_zero]
    have he := congrArg T.symm (h (T.symm z))
    simpa only [T.apply_symm_apply,T.symm_apply_apply] using he

private theorem withLinear_eq_formA (a b d e : ℝ) :
    withLinear a b d e typeA = formA a b d e := by
  funext z
  apply Prod.ext <;> simp [withLinear,linearPart,typeA,formA]

private theorem withLinear_eq_formB (a b d e : ℝ) :
    withLinear a b d e typeB = formB a b d e := by
  funext z
  apply Prod.ext <;> simp [withLinear,linearPart,typeB,formB]

private theorem withLinear_eq_formC (a b d e : ℝ) :
    withLinear a b d e typeC = formC a b d e := by
  funext z
  apply Prod.ext <;> simp [withLinear,linearPart,typeC,formC] <;> ring

private theorem withLinear_eq_formIII (a b d e c : ℝ) :
    withLinear a b d e (typeD c) = formIII a b d e c := by
  funext z
  apply Prod.ext <;> simp [withLinear,linearPart,typeD,formIII] <;> ring

/-- The single remaining dynamical input after choosing an idempotent
axis: a normalized ray excludes forward boundedness. -/
def NormalizedRayEscape : Prop :=
  ∀ a b d e B C E F : ℝ, ¬ForwardBounded (withLinear a b d e (poly 1 B C 0 E F))

theorem not_hasRay_of_centered_forwardBounded (hEscape : NormalizedRayEscape)
    {a b c d e f p q r s : ℝ} (hB : ForwardBounded (withLinear p q r s (poly a b c d e f))) :
    ¬HasRay (poly a b c d e f) := by
  rintro ⟨v,hv,hQ⟩
  obtain ⟨T,B,C,E,F,_,hT⟩ := basis_on_ray hv hQ
  obtain ⟨P,Q,R,S,J⟩ := hT.withLinear p q r s
  exact hEscape P Q R S B C E F ((affine_of_basisConjugates J).forwardBounded_one rfl hB)

/-- Assemble the centered affine change, exact homogeneous classification,
and the guard inequalities for each bounded candidate. -/
theorem dicksonPerko_of_normalizedRayEscape (hEscape : NormalizedRayEscape)
    (s : System) (hq : s.quadratic) (hb : ForwardBounded s.field) :
    (∃ z, Equilibrium s.field z) ∧
    ((∃ p d e, p < 0 ∧ e ≤ 0 ∧ Nonempty (AffineTime s.field (formI p d e))) ∨
    (∃ p b e, p ≤ 0 ∧ e ≤ 0 ∧ p+e < 0 ∧ Nonempty (AffineTime s.field (formII p b e))) ∨
    (∃ p b d e c, |c| < 2 ∧
      (p < 0 ∨ (p = 0 ∧ d = 0) ∨ (p = 0 ∧ d ≠ 0 ∧ b = -d ∧ e+c*d ≤ 0)) ∧
      Nonempty (AffineTime s.field (formIII p b d e c)))) := by
  refine ⟨system_forwardBounded_has_equilibrium s hb,?_⟩
  obtain ⟨a,b,d,e,⟨h₀⟩,hB⟩ := exists_centered_withLinear s hb
  have hN := homogeneousPart_ne_zero s hq
  have hn : ¬HasRay (homogeneousPart s) :=
    not_hasRay_of_centered_forwardBounded hEscape hB
  obtain ⟨T,h⟩ := classify_poly hN hn
  have lift {Q : Field} (h : BasisConjugates (homogeneousPart s) Q T) :
      ∃ p b d e, Nonempty (AffineTime s.field (withLinear p b d e Q)) ∧
        ForwardBounded (withLinear p b d e Q) := by
    obtain ⟨p,b',d',e',hJ⟩ := h.withLinear a b d e
    let J := affine_of_basisConjugates hJ
    exact ⟨p,b',d',e',⟨h₀.trans J⟩,J.forwardBounded_one rfl hB⟩
  rcases h with hA|hB'|hC|⟨c,hc,hD⟩
  · obtain ⟨p,b,d,e,h,hB⟩ := lift hA
    rw [withLinear_eq_formA] at h hB
    obtain ⟨rfl,hp,he⟩ := typeA_necessary_guards_of_forwardBounded hB
    have hEq : formA p 0 d e = formI p d e := by funext z; simp [formA,formI]
    rw [hEq] at h
    exact Or.inl ⟨p,d,e,hp,he,h⟩
  · obtain ⟨p,b,d,e,h,hB⟩ := lift hB'
    rw [withLinear_eq_formB] at h hB
    obtain ⟨rfl,hp,he,hpe⟩ := typeB_necessary_guards_of_forwardBounded hB
    have hEq : formB p b 0 e = formII p b e := by funext z; simp [formB,formII]
    rw [hEq] at h
    exact Or.inr (Or.inl ⟨p,b,e,hp,he,hpe,h⟩)
  · obtain ⟨p,b,d,e,_,hB⟩ := lift hC
    rw [withLinear_eq_formC] at hB
    exact (typeC_not_forwardBounded p b d e hB).elim
  · obtain ⟨p,b,d,e,h,hB⟩ := lift hD
    rw [withLinear_eq_formIII] at h hB
    exact Or.inr (Or.inr ⟨p,b,d,e,c,hc,formIII_linear_guard_of_forwardBounded hB,h⟩)

end
end Perko.NormalForms
