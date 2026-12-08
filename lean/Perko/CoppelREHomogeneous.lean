import Mathlib

namespace Perko.Homogeneous

/-- If the two homogeneous quadratic components share a real linear
factor, this is their matrix in a basis whose first coordinate axis is
that factor's kernel. -/
def commonFactor (A B C D : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.2*(A*p.1+B*p.2),p.2*(C*p.1+D*p.2))

/-- An idempotent real ray of the homogeneous part. -/
def HasRay (Q : (ℝ × ℝ) → ℝ × ℝ) : Prop :=
  ∃ p : ℝ × ℝ, p ≠ 0 ∧ Q p=p

/-- Away from the kernel axis, a real root of the slope polynomial
with nonzero radial coefficient supplies an actual idempotent ray. -/
theorem ray_of_slope {A B C D w : ℝ}
    (hw : C*w^2+(D-A)*w-B=0) (hr : C*w+D ≠ 0) :
    HasRay (commonFactor A B C D) := by
  let y := 1/(C*w+D)
  have hy : y≠0 := one_div_ne_zero hr
  refine ⟨(w*y,y),fun he => hy (congrArg Prod.snd he),?_⟩
  have hL : A*w+B=w*(C*w+D) := by nlinarith only [hw]
  have hY : y*(C*w+D)=1 := by unfold y; exact div_mul_cancel₀ _ hr
  unfold commonFactor
  apply Prod.ext
  · change y*(A*(w*y)+B*y)=w*y
    calc
      _ = (w*y)*(y*(C*w+D)) := by linear_combination y^2*hL
      _ = _ := by rw [hY,mul_one]
  · change y*(C*(w*y)+D*y)=y
    linear_combination y*hY

/-- With C nonzero and no rays, either the discriminant is negative
or the linear map factor is singular. This isolates the exceptional
(non-idempotent) slope roots rather than silently dividing by them. -/
theorem discr_neg_or_singular {A B C D : ℝ} (hC : C≠0)
    (hn : ¬HasRay (commonFactor A B C D)) :
    (D-A)^2+4*C*B<0 ∨ A*D-B*C=0 := by
  by_contra! H
  have hd : 0 ≤ (D-A)^2+4*C*B := H.1
  let δ := Real.sqrt ((D-A)^2+4*C*B)
  let w := (A-D+δ)/(2*C)
  have hh : δ^2=(D-A)^2+4*C*B := Real.sq_sqrt hd
  have h2 : (2:ℝ)*C≠0 := mul_ne_zero (by norm_num) hC
  have hw : C*w^2+(D-A)*w-B=0 := by
    unfold w
    field_simp [h2,hC]
    nlinarith only [hh]
  have hN : C*w+D≠0 := by
    intro h
    have hk : A*(C*w+D)-C*(A*w+B)=A*D-B*C := by ring
    have he : A*w+B=w*(C*w+D) := by nlinarith only [hw]
    rw [h,he,h] at hk
    simp at hk
    exact H.2 hk.symm
  exact hn (ray_of_slope hw hN)

/-- If C=0 but D≠0, absence of real rays forces A=D and B≠0.
This is the exceptional repeated-eigenvalue (Jordan) branch. -/
theorem triangular_no_ray {A B D : ℝ} (hD : D ≠ 0)
    (hn : ¬HasRay (commonFactor A B 0 D)) : A=D ∧ B≠0 := by
  have h : A=D := by
    by_contra H
    let w := B/(D-A)
    have hN : D-A≠0 := sub_ne_zero.mpr (Ne.symm H)
    apply hn
    apply ray_of_slope (w:=w)
    · simp only [zero_mul,zero_add]
      unfold w
      field_simp [hN]; ring
    · simpa using hD
  refine ⟨h,?_⟩
  intro hB
  apply hn
  apply ray_of_slope (w:=0)
  · simp [hB]
  · simpa using hD


/-- A continuous even quadratic-homogeneous map has a collinear direction:
the cubic determinant takes opposite values at antipodal endpoints.
Under the absence of an idempotent ray, the direction must in fact be
a nonzero zero of the homogeneous field. -/
theorem zero_direction_of_no_ray {Q : (ℝ × ℝ) → ℝ × ℝ} (hc : Continuous Q)
    (hhom : ∀ (a : ℝ) (p : ℝ × ℝ), Q (a • p) = a^2 • Q p)
    (hn : ¬ HasRay Q) :
    ∃ p : ℝ × ℝ, p ≠ 0 ∧ Q p = 0 := by
  let e (t : ℝ) := (Real.cos t, Real.sin t)
  let det (t : ℝ) := (e t).1*(Q (e t)).2-(e t).2*(Q (e t)).1
  have hec : Continuous e := Real.continuous_cos.prodMk Real.continuous_sin
  have hed : Continuous det :=
    (hec.fst.mul (hc.comp hec).snd).sub (hec.snd.mul (hc.comp hec).fst)
  have hdet : det Real.pi = -det 0 := by
    have he : e Real.pi = (-1:ℝ) • e 0 := by
      apply Prod.ext <;> simp [e]
    have hQ : Q (e Real.pi) = Q (e 0) := by rw [he,hhom]; norm_num
    unfold det
    rw [hQ]
    simp [e]
  have hzero : ∃ t ∈ Set.Icc 0 Real.pi, det t=0 := by
    by_cases H : 0 ≤ det 0
    · exact intermediate_value_Icc' Real.pi_pos.le hed.continuousOn
        (show 0 ∈ Set.Icc (det Real.pi) (det 0) from ⟨by rw [hdet]; linarith,H⟩)
    · exact intermediate_value_Icc Real.pi_pos.le hed.continuousOn
        (show 0 ∈ Set.Icc (det 0) (det Real.pi) from ⟨(lt_of_not_ge H).le,by rw [hdet]; linarith⟩)
  obtain ⟨t,_,ht⟩ := hzero
  let p := e t
  have hp : p ≠ 0 := by
    intro h
    have H := Real.sin_sq_add_cos_sq t
    have h1 : Real.cos t=0 := congrArg Prod.fst h
    have h2 : Real.sin t=0 := congrArg Prod.snd h
    rw [h1,h2] at H
    norm_num at H
  have hc' : ∃ a : ℝ, Q p=a • p := by
    by_cases H : p.1=0
    · have h2 : p.2 ≠ 0 := fun h => hp (Prod.ext H h)
      have ht' : p.1*(Q p).2-p.2*(Q p).1=0 := ht
      rw [H,zero_mul,zero_sub,neg_eq_zero] at ht'
      refine ⟨(Q p).2/p.2,Prod.ext ?_ ?_⟩
      · change (Q p).1 = (Q p).2/p.2*p.1
        rw [H,mul_zero]
        exact (mul_eq_zero.mp ht').resolve_left h2
      · change (Q p).2 = (Q p).2/p.2*p.2
        rw [div_mul_cancel₀ _ h2]
    · refine ⟨(Q p).1/p.1,Prod.ext ?_ ?_⟩
      · change (Q p).1 = (Q p).1/p.1*p.1
        rw [div_mul_cancel₀ _ H]
      · change (Q p).2 = (Q p).1/p.1*p.2
        field_simp [H]
        change p.1*(Q p).2-p.2*(Q p).1=0 at ht
        nlinarith only [ht]
  obtain ⟨a,ha⟩ := hc'
  have hA : a=0 := by
    by_contra H
    apply hn
    refine ⟨a⁻¹ • p,smul_ne_zero (inv_ne_zero H) hp,?_⟩
    rw [hhom,ha,smul_smul]
    congr 1
    field_simp [H]
  exact ⟨p,hp,by rw [ha,hA,zero_smul]⟩

end Perko.Homogeneous
