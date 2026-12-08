import Perko.CoppelREHomogeneous
import Perko.Dynamics

/-! The four no-idempotent homogeneous forms of Dickson–Perko (1970),
p. 252. The linear equivalences act from the new coordinates to the old
coordinates; taking their inverses gives the actual pushforward. -/
namespace Perko.Homogeneous
noncomputable section

def typeA : Field := fun z => (0,z.1*z.2)
def typeB : Field := fun z => (z.2^2,0)
def typeC : Field := fun z => (z.1*z.2+z.2^2,z.2^2)
def typeD (c : ℝ) : Field := fun z => (z.2^2,-z.1*z.2+c*z.2^2)

def linearPart (a b d e : ℝ) : Field := fun z => (a*z.1+b*z.2,d*z.1+e*z.2)

def withLinear (a b d e : ℝ) (Q : Field) : Field := fun z => linearPart a b d e z + Q z

def poly (a b c d e f : ℝ) : Field :=
  fun z => (a*z.1^2+b*z.1*z.2+c*z.2^2,d*z.1^2+e*z.1*z.2+f*z.2^2)

def homogeneousPart (s : System) : Field :=
  poly s.P.xx s.P.xy s.P.yy s.Q.xx s.Q.xy s.Q.yy

def planarMatrix (a b d e : ℝ) : Plane →ₗ[ℝ] Plane where
  toFun := linearPart a b d e
  map_add' p q := by apply Prod.ext <;> simp [linearPart] <;> ring
  map_smul' r p := by apply Prod.ext <;> simp [linearPart] <;> ring

@[simp] theorem planarMatrix_apply (a b d e : ℝ) (z : Plane) :
    planarMatrix a b d e z = (a*z.1+b*z.2,d*z.1+e*z.2) := rfl

def basis (a b d e : ℝ) (hd : a*e-b*d ≠ 0) : Plane ≃L[ℝ] Plane :=
  LinearEquiv.toContinuousLinearEquiv
    { planarMatrix a b d e with
      invFun := fun z => ((e*z.1-b*z.2)/(a*e-b*d),(-d*z.1+a*z.2)/(a*e-b*d))
      left_inv := by
        intro z
        apply Prod.ext
        · change (e*(a*z.1+b*z.2)-b*(d*z.1+e*z.2))/(a*e-b*d)=z.1
          exact (div_eq_iff hd).mpr (by ring)
        · change (-d*(a*z.1+b*z.2)+a*(d*z.1+e*z.2))/(a*e-b*d)=z.2
          exact (div_eq_iff hd).mpr (by ring)
      right_inv := by
        intro z
        apply Prod.ext
        · change a*((e*z.1-b*z.2)/(a*e-b*d))+b*((-d*z.1+a*z.2)/(a*e-b*d))=z.1
          rw [← mul_div_assoc, ← mul_div_assoc, ← add_div]
          exact (div_eq_iff hd).mpr (by ring)
        · change d*((e*z.1-b*z.2)/(a*e-b*d))+e*((-d*z.1+a*z.2)/(a*e-b*d))=z.2
          rw [← mul_div_assoc, ← mul_div_assoc, ← add_div]
          exact (div_eq_iff hd).mpr (by ring) }

@[simp] theorem basis_apply (a b d e : ℝ) (hd : a*e-b*d≠0) (z : Plane) :
    basis a b d e hd z = (a*z.1+b*z.2,d*z.1+e*z.2) := rfl


theorem noRay_typeA : ¬HasRay typeA := by
  rintro ⟨z,hz,he⟩
  have hx : z.1=0 := (congrArg Prod.fst he).symm
  have hy : z.1*z.2=z.2 := congrArg Prod.snd he
  rw [hx,zero_mul] at hy
  exact hz (Prod.ext hx hy.symm)

theorem noRay_typeB : ¬HasRay typeB := by
  rintro ⟨z,hz,he⟩
  have hx : z.2^2=z.1 := congrArg Prod.fst he
  have hy : z.2=0 := (congrArg Prod.snd he).symm
  rw [hy,zero_pow (by norm_num : (2:ℕ)≠0)] at hx
  exact hz (Prod.ext hx.symm hy)

theorem noRay_typeC : ¬HasRay typeC := by
  rintro ⟨z,hz,he⟩
  have hx : z.1*z.2+z.2^2=z.1 := congrArg Prod.fst he
  have hy : z.2^2=z.2 := congrArg Prod.snd he
  have hf : z.2*(z.2-1)=0 := by nlinarith only [hy]
  rcases mul_eq_zero.mp hf with h|h
  · have hx' : z.1 = 0 := by simpa [h] using hx.symm
    exact hz (Prod.ext hx' h)
  · rw [sub_eq_zero.mp h] at hx
    linarith

theorem noRay_typeD {c : ℝ} (hc : |c|<2) : ¬HasRay (typeD c) := by
  rintro ⟨z,hz,he⟩
  have hx : z.2^2=z.1 := congrArg Prod.fst he
  have hy : -z.1*z.2+c*z.2^2=z.2 := congrArg Prod.snd he
  have hn : z.2 ≠ 0 := by
    intro h
    exact hz (Prod.ext (by simpa [h] using hx.symm) h)
  have hf : z.2*(-z.1+c*z.2-1)=0 := by nlinarith only [hy]
  have hg := (mul_eq_zero.mp hf).resolve_left hn
  have hh : c^2<4 := by
    have H := mul_pos (sub_pos.mpr hc) (show 0 < 2+|c| by positivity)
    nlinarith only [H,sq_abs c]
  nlinarith only [hx,hg,hh,sq_nonneg (2*z.2-c)]

/-- An actual coordinate change, valid pointwise on the entire plane. -/
def BasisConjugates (Q N : Field) (T : Plane ≃L[ℝ] Plane) : Prop :=
  ∀ z, Q (T z) = T (N z)

theorem BasisConjugates.comp {Q N P : Field} {T U : Plane ≃L[ℝ] Plane}
    (hT : BasisConjugates Q N T) (hU : BasisConjugates N P U) :
    BasisConjugates Q P (U.trans T) := fun z => by
  change Q (T (U z)) = T (U (P z))
  rw [hT,hU]

theorem BasisConjugates.noRay {Q N : Field} {T : Plane ≃L[ℝ] Plane}
    (h : BasisConjugates Q N T) (hn : ¬HasRay Q) : ¬HasRay N := by
  rintro ⟨p,hp,he⟩
  exact hn ⟨T p,fun hz => hp (T.injective (hz.trans T.map_zero.symm)),(h p).trans (congrArg T he)⟩

theorem BasisConjugates.nonzero {Q N : Field} {T : Plane ≃L[ℝ] Plane}
    (h : BasisConjugates Q N T) (hn : Q ≠ 0) : N ≠ 0 := by
  intro hz
  apply hn
  funext z
  obtain ⟨u,rfl⟩ := T.surjective z
  rw [h,hz]
  exact T.map_zero

/-- Align one nonzero homogeneous zero with the first axis. The two
quadratic components then have the required common linear factor. -/
theorem commonFactor_of_poly {a b c d e f : ℝ} (hn : ¬HasRay (poly a b c d e f)) :
    ∃ (T : Plane ≃L[ℝ] Plane) (A B C D : ℝ),
      BasisConjugates (poly a b c d e f) (commonFactor A B C D) T := by
  let Q := poly a b c d e f
  have hc : Continuous Q := by
    change Continuous (fun z : Plane => (a*z.1^2+b*z.1*z.2+c*z.2^2,d*z.1^2+e*z.1*z.2+f*z.2^2))
    fun_prop
  have hhom (r : ℝ) (z : Plane) : Q (r • z) = r^2 • Q z := by
    apply Prod.ext <;> simp [Q,poly] <;> ring
  obtain ⟨p,hp,hpQ⟩ := zero_direction_of_no_ray hc hhom hn
  let q : Plane := (-p.2,p.1)
  have hdet : p.1*p.1-(-p.2)*p.2 ≠ 0 := by
    intro he
    apply hp
    have h1 : p.1^2 = 0 := by nlinarith [sq_nonneg p.2]
    have h2 : p.2^2 = 0 := by nlinarith [sq_nonneg p.1]
    exact Prod.ext ((mul_eq_zero.mp (by simpa [pow_two] using h1)).elim id id)
      ((mul_eq_zero.mp (by simpa [pow_two] using h2)).elim id id)
  let T := basis p.1 (-p.2) p.2 p.1 hdet
  let U := T.symm (Q (p+q)-Q q)
  let V := T.symm (Q q)
  refine ⟨T,U.1,V.1,U.2,V.2,?_⟩
  intro z
  have hcopy : commonFactor U.1 V.1 U.2 V.2 z =
      (z.1*z.2) • U + z.2^2 • V := by
    apply Prod.ext <;> simp [commonFactor] <;> ring
  rw [hcopy,map_add,map_smul,map_smul]
  dsimp only [U,V]
  rw [T.apply_symm_apply,T.apply_symm_apply]
  have h1 : (Q p).1 = 0 := congrArg Prod.fst hpQ
  have h2 : (Q p).2 = 0 := congrArg Prod.snd hpQ
  apply Prod.ext
  · simp only [T,basis_apply,Prod.fst_add]
    dsimp [Q,poly,q] at h1 ⊢
    linear_combination (z.1^2-z.1*z.2)*h1
  · simp only [T,basis_apply,Prod.snd_add]
    dsimp [Q,poly,q] at h2 ⊢
    linear_combination (z.1^2-z.1*z.2)*h2


private theorem transverse_basis {A B C D w : ℝ} (hC : C ≠ 0) (hw : w ≠ 0) :
    ∃ T : Plane ≃L[ℝ] Plane, BasisConjugates (commonFactor A B C D)
      (commonFactor 0 (w^2*(A*D-B*C)) (-1) (w*(A+D))) T := by
  have hdet : (-1/C)*w-(w*A/C)*0 ≠ 0 := by
    simpa using mul_ne_zero (div_ne_zero (show (-1:ℝ)≠0 by norm_num) hC) hw
  refine ⟨basis (-1/C) (w*A/C) 0 w hdet,fun z => ?_⟩
  simp only [basis_apply,commonFactor]
  apply Prod.ext <;> dsimp <;> field_simp [hC] <;> ring

private theorem singular_trace {A B C D : ℝ} (hC : C≠0) (hs : A*D-B*C=0)
    (hn : ¬HasRay (commonFactor A B C D)) : A+D=0 := by
  by_contra h
  apply hn
  refine ray_of_slope (w:= A/C) ?_ ?_
  · field_simp [hC]
    nlinarith only [hs]
  · rwa [mul_div_cancel₀ _ hC]

/-- Every nonzero ray-free homogeneous quadratic field with a common factor
is linearly conjugate to one of the four candidates. In particular, the
rank-one case with nonzero transverse coefficient is included in type A. -/
theorem classify_commonFactor {A B C D : ℝ}
    (hn : ¬HasRay (commonFactor A B C D)) (hN : commonFactor A B C D ≠ 0) :
    ∃ T : Plane ≃L[ℝ] Plane,
      BasisConjugates (commonFactor A B C D) typeA T ∨
      BasisConjugates (commonFactor A B C D) typeB T ∨
      BasisConjugates (commonFactor A B C D) typeC T ∨
      ∃ c, |c|<2 ∧ BasisConjugates (commonFactor A B C D) (typeD c) T := by
  by_cases hC : C=0
  · subst C
    by_cases hD : D=0
    · subst D
      by_cases hA : A=0
      · subst A
        have hB : B≠0 := by rintro rfl; apply hN; funext z; simp [commonFactor]
        let T := basis B 0 0 1 (by simpa using hB)
        refine ⟨T,Or.inr (Or.inl (fun z => ?_))⟩
        apply Prod.ext <;> simp [T,commonFactor,typeB] <;> ring
      · have hdet : (-B/A^2)*0-1*(1/A)≠0 := by simp [hA]
        let T := basis (-B/A^2) 1 (1/A) 0 hdet
        refine ⟨T,Or.inl (fun z => ?_)⟩
        apply Prod.ext <;> simp [T,commonFactor,typeA] <;> field_simp [hA] <;> ring
    · obtain ⟨hAD,hB⟩ := triangular_no_ray hD hn
      subst A
      have hdet : (B*(1/D)^2)*(1/D)-0*0≠0 := by simp [hB,hD]
      let T := basis (B*(1/D)^2) 0 0 (1/D) hdet
      refine ⟨T,Or.inr (Or.inr (Or.inl (fun z => ?_)))⟩
      apply Prod.ext <;> simp [T,commonFactor,typeC] <;> field_simp [hD] <;> ring
  · rcases discr_neg_or_singular hC hn with hΔ|hs
    · let det := A*D-B*C
      have hd : 0<det := by dsimp [det]; nlinarith only [hΔ,sq_nonneg (A+D)]
      let w := (Real.sqrt det)⁻¹
      have hw : 0<w := inv_pos.mpr (Real.sqrt_pos.mpr hd)
      have hwd : w^2*det=1 := by
        have hs := Real.sq_sqrt hd.le
        dsimp [w]
        rw [inv_pow,hs,inv_mul_cancel₀ hd.ne']
      have htrace : (A+D)^2<4*det := by dsimp [det]; nlinarith only [hΔ]
      have ht := mul_lt_mul_of_pos_left htrace (sq_pos_of_pos hw)
      have hc : |w*(A+D)|<2 := by
        have hsq : (w*(A+D))^2<4 := by nlinarith only [ht,hwd]
        nlinarith [sq_abs (w*(A+D)),abs_nonneg (w*(A+D))]
      obtain ⟨T,hT⟩ := transverse_basis (A:=A) (B:=B) (D:=D) hC hw.ne'
      refine ⟨T,Or.inr (Or.inr (Or.inr ⟨w*(A+D),hc,fun z => ?_⟩))⟩
      have h := hT z
      change w^2*(A*D-B*C)=1 at hwd
      rw [hwd] at h
      convert h using 2
      apply Prod.ext <;> simp [commonFactor,typeD] <;> ring
    · have ht := singular_trace hC hs hn
      obtain ⟨T,hT⟩ := transverse_basis (A:=A) (B:=B) (D:=D) hC (show (1:ℝ)≠0 by norm_num)
      have ht' : BasisConjugates (commonFactor A B C D) (commonFactor 0 0 (-1) 0) T := by
        intro z
        simpa only [hs,ht,mul_zero] using hT z
      let R := basis (-1) 0 0 1 (by norm_num)
      have hR : BasisConjugates (commonFactor 0 0 (-1) 0) typeA R := fun z => by
        apply Prod.ext <;> simp [R,commonFactor,typeA,mul_comm]
      exact ⟨R.trans T,Or.inl (ht'.comp hR)⟩

/-- Nonzero homogeneous quadratic maps without idempotent rays have an
invertible real conjugacy to the four explicit DP representatives. -/
theorem classify_poly {a b c d e f : ℝ} (hN : poly a b c d e f≠0)
    (hn : ¬HasRay (poly a b c d e f)) :
    ∃ T : Plane ≃L[ℝ] Plane,
      BasisConjugates (poly a b c d e f) typeA T ∨
      BasisConjugates (poly a b c d e f) typeB T ∨
      BasisConjugates (poly a b c d e f) typeC T ∨
      ∃ k, |k|<2 ∧ BasisConjugates (poly a b c d e f) (typeD k) T := by
  obtain ⟨T,A,B,C,D,hT⟩ := commonFactor_of_poly hn
  obtain ⟨U,hU⟩ := classify_commonFactor (hT.noRay hn) (hT.nonzero hN)
  refine ⟨U.trans T,?_⟩
  rcases hU with h|h|h|⟨k,hk,h⟩
  · exact Or.inl (hT.comp h)
  · exact Or.inr (Or.inl (hT.comp h))
  · exact Or.inr (Or.inr (Or.inl (hT.comp h)))
  · exact Or.inr (Or.inr (Or.inr ⟨k,hk,hT.comp h⟩))


/-- An idempotent vector becomes exactly the first coordinate unit vector,
without rescaling time. The homogeneous coefficients on that axis are
therefore exactly 1 and 0. -/
theorem basis_on_ray {a b c d e f : ℝ} {p : Plane} (hp : p ≠ 0)
    (hQ : poly a b c d e f p = p) :
    ∃ (T : Plane ≃L[ℝ] Plane) (B C E F : ℝ),
      T (1,0) = p ∧ BasisConjugates (poly a b c d e f) (poly 1 B C 0 E F) T := by
  let Q := poly a b c d e f
  let q : Plane := (-p.2,p.1)
  have hdet : p.1*p.1-(-p.2)*p.2 ≠ 0 := by
    intro he
    apply hp
    have h1 : p.1^2 = 0 := by nlinarith [sq_nonneg p.2]
    have h2 : p.2^2 = 0 := by nlinarith [sq_nonneg p.1]
    exact Prod.ext ((mul_eq_zero.mp (by simpa [pow_two] using h1)).elim id id)
      ((mul_eq_zero.mp (by simpa [pow_two] using h2)).elim id id)
  let T := basis p.1 (-p.2) p.2 p.1 hdet
  have ht : T (1,0) = p := by
    exact Prod.ext (by simp [T]) (by simp [T])
  let U := T.symm (Q (p+q)-p-Q q)
  let V := T.symm (Q q)
  refine ⟨T,U.1,V.1,U.2,V.2,ht,?_⟩
  intro z
  have hcopy : poly 1 U.1 V.1 0 U.2 V.2 z =
      z.1^2 • ((1,0):Plane) + (z.1*z.2) • U + z.2^2 • V := by
    apply Prod.ext <;> simp [poly] <;> ring
  rw [hcopy,map_add,map_add,map_smul,map_smul,map_smul,ht]
  dsimp only [U,V]
  rw [T.apply_symm_apply,T.apply_symm_apply]
  have h1 : (Q p).1 = p.1 := congrArg Prod.fst hQ
  have h2 : (Q p).2 = p.2 := congrArg Prod.snd hQ
  apply Prod.ext
  · simp only [T,basis_apply,Prod.fst_add]
    dsimp [Q,poly,q] at h1 ⊢
    linear_combination (z.1^2-z.1*z.2)*h1
  · simp only [T,basis_apply,Prod.snd_add]
    dsimp [Q,poly,q] at h2 ⊢
    linear_combination (z.1^2-z.1*z.2)*h2

/-- Lift the basis change to the entire centered quadratic field. In the
new coordinates the four linear coefficients are exactly the two columns
of the conjugated linear map. -/
theorem BasisConjugates.withLinear {Q N : Field} {T : Plane ≃L[ℝ] Plane}
    (h : BasisConjugates Q N T) (a b d e : ℝ) :
    ∃ a' b' d' e' : ℝ, BasisConjugates
      (Homogeneous.withLinear a b d e Q) (Homogeneous.withLinear a' b' d' e' N) T := by
  let L : Plane →ₗ[ℝ] Plane := T.symm.toLinearEquiv.toLinearMap.comp
    ((planarMatrix a b d e).comp T.toLinearEquiv.toLinearMap)
  let p := L (1,0)
  let q := L (0,1)
  have H (z : Plane) : L z = linearPart p.1 q.1 p.2 q.2 z := by
    have hz : z = z.1 • ((1,0):Plane) + z.2 • ((0,1):Plane) := by
      apply Prod.ext <;> simp
    have hl := congrArg L hz
    rw [map_add,map_smul,map_smul] at hl
    refine hl.trans ?_
    apply Prod.ext <;> simp [linearPart,p,q,mul_comm]
  refine ⟨p.1,q.1,p.2,q.2,fun z => ?_⟩
  unfold Homogeneous.withLinear
  rw [h,map_add,← H]
  have hl (z : Plane) : T (L z) = linearPart a b d e (T z) :=
    T.apply_symm_apply (linearPart a b d e (T z))
  rw [hl]

end
end Perko.Homogeneous
