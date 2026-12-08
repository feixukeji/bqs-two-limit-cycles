import Perko.CGLREFocus
import Perko.CGLRENode
import Perko.CGLREGeneralChart

namespace Perko.CGLRE
open Perko.NormalForms
noncomputable section

private theorem formIII_nonpos_delta_count {p b d e c : ℝ}
    (hp : p < 0) (hc : |c| < 2)
    (hΔ : (b-d+p*c)^2-4*(p*e-d*b) ≤ 0) :
    AtMostOne (IsLimitCycle (formIII p b d e c)) := by
  by_cases hF : (e-p)^2+4*b*d < 0
  · exact formIII_focus_limit_count hp hc hF hΔ
  by_cases hd : d = 0
  · intro C _ hC _
    have H : 0 ≤ c*d ∧ (b-d-(-p)*c)^2-4*(-(-p)*e-d*b) ≤ 0 := by
      refine ⟨by simp [hd],?_⟩
      convert hΔ using 1 <;> ring
    exact (pneg_direct_reduction (neg_pos.mpr hp) H
      (by simpa only [neg_neg] using hC.1)).elim
  · intro C _ hC _
    exact (formIII_real_eig_no_periodic hp hd hc (le_of_not_gt hF) hΔ C hC.1).elim

/-- A negative-p Form III with at most two finite equilibria satisfies the
limit-cycle bound. If the two auxiliary roots are distinct, one of them
duplicates the distinguished zero. Translate the other equilibrium to the
origin to expose the repeated root as a zero-discriminant case. -/
theorem formIII_small_count {p b d e c : ℝ}
    (hp : p < 0) (hc : |c| < 2)
    (hsmall : AtMostTwo (Equilibrium (formIII p b d e c))) :
    AtMostOne (IsLimitCycle (formIII p b d e c)) := by
  let L := b-d+p*c
  let D := p*e-d*b
  let Δ := L^2-4*D
  by_cases hΔ : Δ ≤ 0
  · exact formIII_nonpos_delta_count hp hc hΔ
  have hΔpos : 0 < Δ := lt_of_not_ge hΔ
  have iff_eq (z : Plane) : Equilibrium (formIII p b d e c) z ↔
      z.1 = z.2*(b+z.2)/(-p) ∧ z.2*(z.2^2+L*z.2+D)=0 := by
    have h := formIII_equilibrium_iff (-p) b d e c (neg_ne_zero.mpr hp.ne) z
    simpa only [neg_neg,neg_mul,sub_neg_eq_add,L,D] using h
  let E := fun y : ℝ => (y*(b+y)/(-p),y)
  have Eeq {y : ℝ} (hy : y*(y^2+L*y+D)=0) :
      Equilibrium (formIII p b d e c) (E y) := (iff_eq _).mpr ⟨rfl,hy⟩
  have hD : D = 0 := by
    by_contra hDn
    let s := Real.sqrt Δ
    have hs : 0 < s := Real.sqrt_pos.mpr hΔpos
    have hsq : s^2=L^2-4*D := Real.sq_sqrt hΔpos.le
    let a := (-L-s)/2
    let v := (-L+s)/2
    have ha : a^2+L*a+D=0 := by dsimp [a]; nlinarith only [hsq]
    have hv : v^2+L*v+D=0 := by dsimp [v]; nlinarith only [hsq]
    have hane : a ≠ 0 := by intro ha0; exact hDn (by simpa [ha0] using ha)
    have hvne : v ≠ 0 := by intro hv0; exact hDn (by simpa [hv0] using hv)
    have hav : a < v := by dsimp [a,v]; linarith
    rcases hsmall (E 0) (E a) (E v) (Eeq (zero_mul _)) (Eeq (by rw [ha,mul_zero]))
        (Eeq (by rw [hv,mul_zero])) with he|he|he
    · exact hane (congrArg Prod.snd he).symm
    · exact hvne (congrArg Prod.snd he).symm
    · exact hav.ne (congrArg Prod.snd he)
  let y₀ := -L
  let z₀ := E y₀
  have hEq : Equilibrium (formIII p b d e c) z₀ := by
    apply Eeq
    dsimp [y₀]
    rw [hD]
    ring
  let B := b+2*z₀.2
  let d' := d-z₀.2
  let e' := e-z₀.1+2*c*z₀.2
  let J : AffineTime (formIII p b d e c) (formIII p B d' e' c) :=
    formIII_translate p b d e c z₀ hEq
  have hL' : B-d'+p*c = -2*L := by unfold B d' z₀ E y₀ L; ring
  have hP : p*z₀.1 = -(b*z₀.2+z₀.2^2) := by
    have h := congrArg Prod.fst hEq
    change p*z₀.1+b*z₀.2+z₀.2^2=0 at h
    linarith
  have hD' : p*e'-d'*B = L^2 := by
    calc
      p*e'-d'*B = D+2*L*y₀+3*y₀^2 := by
        change p*(e-z₀.1+2*c*z₀.2)-(d-z₀.2)*(b+2*z₀.2) =
          (p*e-d*b)+2*(b-d+p*c)*z₀.2+3*z₀.2^2
        linear_combination -hP
      _ = L^2 := by unfold y₀; rw [hD]; ring
  have hΔ' : (B-d'+p*c)^2-4*(p*e'-d'*B) ≤ 0 := by rw [hL',hD']; nlinarith
  exact J.count_le_one (formIII_nonpos_delta_count hp hc hΔ')

end
end Perko.CGLRE
