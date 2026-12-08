import Perko.Dynamics
import Perko.TimeChange

namespace Perko.NormalForms

/-- The coordinate change is z ↦ A z + b and the new trajectory is
t ↦ A(γ(r t)) + b. In particular r > 0 preserves the forward direction. -/
structure AffineTime (X Y : Field) where
  A : Plane ≃L[ℝ] Plane
  b : Plane
  r : ℝ
  hr : 0 < r
  fieldEq : ∀ z, r • A (X z) = Y (A z + b)

def AffineTime.coordinates {X Y : Field} (h : AffineTime X Y) : Plane ≃ₜ Plane :=
  h.A.toHomeomorph.trans (Homeomorph.addRight h.b)

@[simp] theorem AffineTime.coordinates_apply {X Y : Field} (h : AffineTime X Y) (z : Plane) :
    h.coordinates z = h.A z + h.b := rfl

noncomputable def AffineTime.symm {X Y : Field} (h : AffineTime X Y) : AffineTime Y X where
  A := h.A.symm
  b := -(h.A.symm h.b)
  r := h.r⁻¹
  hr := inv_pos.2 h.hr
  fieldEq z := by
    have he := congrArg h.A.symm (h.fieldEq (h.A.symm (z - h.b)))
    rw [h.A.apply_symm_apply, sub_add_cancel, map_smul, h.A.symm_apply_apply] at he
    rw [← he, smul_smul, inv_mul_cancel₀ h.hr.ne', one_smul, map_sub, sub_eq_add_neg]

@[simp] theorem AffineTime.symm_coordinates {X Y : Field} (h : AffineTime X Y) (z : Plane) :
    h.symm.coordinates z = h.coordinates.symm z := by
  apply h.coordinates.injective
  simp [AffineTime.symm, ← map_neg, ← map_add, add_assoc]

theorem AffineTime.solves {X Y : Field} (h : AffineTime X Y)
    {γ : ℝ → Plane} (hγ : Solves X γ) :
    Solves Y (fun t => h.coordinates (γ (h.r * t))) := by
  intro t
  have hd : HasDerivAt (fun x : ℝ => h.r*x) h.r t := by
    simpa using (hasDerivAt_id t).const_mul h.r
  have hc := (hγ (h.r*t)).scomp t hd
  have hl := h.A.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hc
  convert hl.add_const h.b using 1
  · rfl
  · rw [map_smul]
    exact (h.fieldEq (γ (h.r*t))).symm

theorem AffineTime.periodic_image {X Y : Field} (h : AffineTime X Y)
    {C : Set Plane} (hC : IsPeriodicOrbit X C) :
    IsPeriodicOrbit Y (h.coordinates '' C) := by
  obtain ⟨γ, T, hT, hper, hγ, ⟨s, hs⟩, rfl⟩ := hC
  refine ⟨fun t => h.coordinates (γ (h.r*t)), T/h.r, div_pos hT h.hr, ?_, h.solves hγ, ?_, ?_⟩
  · intro t
    have hs' : h.r*(t+T/h.r) = h.r*t+T := by
      rw [mul_add, mul_div_cancel₀ _ h.hr.ne']
    dsimp only
    rw [hs', hper]
  · refine ⟨s/h.r, fun he => hs ?_⟩
    dsimp only at he
    rw [mul_div_cancel₀ _ h.hr.ne', mul_zero] at he
    exact h.coordinates.injective he
  · ext z
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨γ (h.r*t), ⟨h.r*t, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨s, rfl⟩, rfl⟩
      exact ⟨s/h.r, by dsimp only; rw [mul_div_cancel₀ _ h.hr.ne']⟩

theorem AffineTime.symm_coordinates_eq {X Y : Field} (h : AffineTime X Y) :
    (h.symm.coordinates : Plane → Plane) = h.coordinates.symm := by
  funext z
  exact h.symm_coordinates z

theorem AffineTime.periodic_image_iff {X Y : Field} (h : AffineTime X Y)
    {C : Set Plane} : IsPeriodicOrbit Y (h.coordinates '' C) ↔ IsPeriodicOrbit X C := by
  constructor
  · intro hc
    have hr := h.symm.periodic_image hc
    rw [h.symm_coordinates_eq, ← Set.image_comp] at hr
    have hid : (h.coordinates.symm : Plane → Plane) ∘ h.coordinates = id := by
      funext z
      exact h.coordinates.symm_apply_apply z
    simpa only [hid, Set.image_id] using hr
  · exact h.periodic_image

theorem AffineTime.limitCycle_image {X Y : Field} (h : AffineTime X Y)
    {C : Set Plane} (hC : IsLimitCycle X C) :
    IsLimitCycle Y (h.coordinates '' C) := by
  obtain ⟨hC, U, hU, hCU, hIso⟩ := hC
  refine ⟨h.periodic_image hC, h.coordinates '' U, h.coordinates.isOpenMap U hU,
    Set.image_mono hCU, ?_⟩
  intro D hD hDU
  have hD' : IsPeriodicOrbit X (h.coordinates.symm '' D) := by
    rw [← h.symm_coordinates_eq]
    exact h.symm.periodic_image hD
  have he : h.coordinates.symm '' D ⊆ U := by
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨x, hx, hxy⟩ := hDU hy
    rw [← hxy, h.coordinates.symm_apply_apply]
    exact hx
  have heq := hIso (h.coordinates.symm '' D) hD' he
  rw [← heq, ← Set.image_comp]
  simp

theorem AffineTime.limitCycle_image_iff {X Y : Field} (h : AffineTime X Y)
    {C : Set Plane} : IsLimitCycle Y (h.coordinates '' C) ↔ IsLimitCycle X C := by
  constructor
  · intro hc
    have hr := h.symm.limitCycle_image hc
    rw [h.symm_coordinates_eq, ← Set.image_comp] at hr
    have hid : (h.coordinates.symm : Plane → Plane) ∘ h.coordinates = id := by
      funext z
      exact h.coordinates.symm_apply_apply z
    simpa only [hid, Set.image_id] using hr
  · exact h.limitCycle_image

theorem AffineTime.count_le_one {X Y : Field} (h : AffineTime X Y)
    (hY : AtMostOne (IsLimitCycle Y)) : AtMostOne (IsLimitCycle X) := by
  intro a b ha hb
  exact Set.image_injective.mpr h.coordinates.injective
    (hY _ _ (h.limitCycle_image ha) (h.limitCycle_image hb))

theorem AffineTime.count_le_two {X Y : Field} (h : AffineTime X Y)
    (hY : AtMostTwo (IsLimitCycle Y)) : AtMostTwo (IsLimitCycle X) := by
  intro a b c ha hb hc
  rcases hY _ _ _ (h.limitCycle_image ha) (h.limitCycle_image hb) (h.limitCycle_image hc)
    with he | he | he
  · exact Or.inl (Set.image_injective.mpr h.coordinates.injective he)
  · exact Or.inr (Or.inl (Set.image_injective.mpr h.coordinates.injective he))
  · exact Or.inr (Or.inr (Set.image_injective.mpr h.coordinates.injective he))

def formI (p d e : ℝ) : Field :=
  fun z => (p*z.1, d*z.1+e*z.2+z.1*z.2)

def formII (p b e : ℝ) : Field :=
  fun z => (p*z.1+b*z.2+z.2^2, e*z.2)

def formIII (p b d e c : ℝ) : Field :=
  fun z => (p*z.1+b*z.2+z.2^2, (d-z.2)*z.1+e*z.2+c*z.2^2)

theorem periodic_scalar_affine_constant {f : ℝ → ℝ} {T a b : ℝ}
    (hT : 0 < T) (hper : Function.Periodic f T)
    (hf : ∀ t, HasDerivAt f (a*f t+b) t) : ∀ t, f t = f 0 := by
  by_cases ha : a = 0
  · subst a
    let g : ℝ → ℝ := fun t => f t-b*t
    have hg (t : ℝ) : HasDerivAt g 0 t := by
      simpa [g, Pi.sub_def] using (hf t).sub ((hasDerivAt_id t).const_mul b)
    have hc := is_const_of_deriv_eq_zero (fun t => (hg t).differentiableAt)
      (fun t => (hg t).deriv)
    have hp := hper 0
    have he := hc T 0
    dsimp [g] at he
    rw [zero_add] at hp
    have hbt : b*T = 0 := by linarith
    have hb : b = 0 := (mul_eq_zero.mp hbt).resolve_right hT.ne'
    intro t
    simpa [g, hb] using hc t 0
  · let g : ℝ → ℝ := fun t => Real.exp (-a*t)*(f t+b/a)
    have hg (t : ℝ) : HasDerivAt g 0 t := by
      have he := ((hasDerivAt_id t).const_mul (-a)).exp
      have hd := he.mul ((hf t).add_const (b/a))
      have hid : Real.exp (-a * t) * (-a * 1) * (f t + b / a) +
          Real.exp (-a * t) * (a*f t+b) = 0 := by
        field_simp
        ring
      simpa only [g, Pi.mul_def, id_eq, hid] using hd
    have hc := is_const_of_deriv_eq_zero (fun t => (hg t).differentiableAt)
      (fun t => (hg t).deriv)
    have hper' : f T = f 0 := by simpa using hper 0
    have he := hc T 0
    dsimp [g] at he
    rw [hper', mul_zero, Real.exp_zero, one_mul] at he
    have hne : Real.exp (-a*T) ≠ 1 := by
      intro he
      rw [← Real.exp_zero] at he
      exact mul_ne_zero (neg_ne_zero.2 ha) hT.ne' (Real.exp_injective he)
    have hzero : f 0+b/a = 0 := by
      have hprod : (Real.exp (-a*T)-1)*(f 0+b/a) = 0 := by linarith
      exact (mul_eq_zero.mp hprod).resolve_left (sub_ne_zero.2 hne)
    intro t
    have hh := hc t 0
    dsimp [g] at hh
    rw [hzero, mul_zero] at hh
    have hzero' := (mul_eq_zero.mp hh).resolve_left (Real.exp_ne_zero _)
    linarith

theorem formI_no_periodic (p d e : ℝ) (C : Set Plane) :
    ¬IsPeriodicOrbit (formI p d e) C := by
  rintro ⟨γ, T, hT, hper, hγ, ⟨s, hs⟩, _⟩
  have hx : ∀ t, (γ t).1 = (γ 0).1 := by
    apply periodic_scalar_affine_constant hT (fun t => congrArg Prod.fst (hper t))
      (a := p) (b := 0)
    intro t
    simpa [formI] using (hγ t).hasFDerivAt.fst.hasDerivAt
  have hy : ∀ t, (γ t).2 = (γ 0).2 := by
    apply periodic_scalar_affine_constant hT (fun t => congrArg Prod.snd (hper t))
      (a := e+(γ 0).1) (b := d*(γ 0).1)
    intro t
    have h : HasDerivAt (fun t => (γ t).2) ((formI p d e (γ t)).2) t := by
      simpa using (hγ t).hasFDerivAt.snd.hasDerivAt
    convert h using 1
    dsimp [formI]
    rw [hx t]
    ring
  exact hs (Prod.ext (hx s) (hy s))

theorem formII_no_periodic (p b e : ℝ) (C : Set Plane) :
    ¬IsPeriodicOrbit (formII p b e) C := by
  rintro ⟨γ, T, hT, hper, hγ, ⟨s, hs⟩, _⟩
  have hy : ∀ t, (γ t).2 = (γ 0).2 := by
    apply periodic_scalar_affine_constant hT (fun t => congrArg Prod.snd (hper t))
      (a := e) (b := 0)
    intro t
    simpa [formII] using (hγ t).hasFDerivAt.snd.hasDerivAt
  have hx : ∀ t, (γ t).1 = (γ 0).1 := by
    apply periodic_scalar_affine_constant hT (fun t => congrArg Prod.fst (hper t))
      (a := p) (b := b*(γ 0).2+(γ 0).2^2)
    intro t
    have h : HasDerivAt (fun t => (γ t).1) ((formII p b e (γ t)).1) t := by
      simpa using (hγ t).hasFDerivAt.fst.hasDerivAt
    convert h using 1
    dsimp [formII]
    rw [hy t]
    ring
  exact hs (Prod.ext (hx s) (hy s))

theorem formIII_p0_d0_factor (b e c : ℝ) (z : Plane) :
    formIII 0 b 0 e c z = z.2 • (b+z.2, -z.1+e+c*z.2) := by
  apply Prod.ext <;> simp [formIII] <;> ring

theorem formIII_p0_shift_factor (d e c : ℝ) (h : e+c*d = 0) (z : Plane) :
    formIII 0 (-d) d e c z = (z.2-d) • (z.2, -z.1+c*z.2) := by
  have he : e = -c*d := by linarith
  apply Prod.ext <;> simp [formIII, he] <;> ring

theorem formIII_p0_unique (d e c : ℝ) (hd : d ≠ 0) (he : e+c*d ≠ 0)
    (z : Plane) : Equilibrium (formIII 0 (-d) d e c) z ↔ z = 0 := by
  constructor
  · intro h
    have hp := congrArg Prod.fst h
    have hq := congrArg Prod.snd h
    change (formIII 0 (-d) d e c z).1 = 0 at hp
    change (formIII 0 (-d) d e c z).2 = 0 at hq
    have hf : z.2*(z.2-d) = 0 := by dsimp [formIII] at hp; linarith
    rcases mul_eq_zero.mp hf with hy | hy
    · dsimp [formIII] at hq
      rw [hy] at hq
      have hx : z.1 = 0 := (mul_eq_zero.mp (by simpa using hq)).resolve_left hd
      exact Prod.ext hx hy
    · have hy' := sub_eq_zero.mp hy
      dsimp [formIII] at hq
      rw [hy'] at hq
      have hh : d*(e+c*d) = 0 := by linarith
      exact False.elim (he ((mul_eq_zero.mp hh).resolve_left hd))
  · rintro rfl
    simp [Equilibrium, formIII]

theorem formIII_p0_d0_no_cycle (b e c : ℝ) (C : Set Plane) :
    ¬ IsLimitCycle (formIII 0 b 0 e c) C := by
  apply TimeChange.affine_factor_no_cycle (e-c*b,-b)
    (F := fun z => (b+z.2, -z.1+e+c*z.2)) (ρ := Prod.snd) continuous_snd
  · unfold formIII
    fun_prop
  · exact formIII_p0_d0_factor b e c
  · intro a z
    apply Prod.ext
    · change b+(a*(z.2-(-b))+(-b)) = a*(b+z.2)
      ring
    · change -(a*(z.1-(e-c*b))+(e-c*b))+e+c*(a*(z.2-(-b))+(-b)) =
        a*(-z.1+e+c*z.2)
      ring

theorem formIII_p0_shift_no_cycle (d e c : ℝ) (h : e+c*d = 0) (C : Set Plane) :
    ¬ IsLimitCycle (formIII 0 (-d) d e c) C := by
  apply TimeChange.affine_factor_no_cycle (0 : Plane)
    (F := fun z => (z.2,-z.1+c*z.2)) (ρ := fun z => z.2-d) (continuous_snd.sub continuous_const)
  · unfold formIII
    fun_prop
  · exact formIII_p0_shift_factor d e c h
  · intro a z
    apply Prod.ext
    · simp
    · change -(a*(z.1-0)+0)+c*(a*(z.2-0)+0) = a*(-z.1+c*z.2)
      ring

theorem AffineTime.equilibrium_iff {X Y : Field} (h : AffineTime X Y) (z : Plane) :
    Equilibrium Y (h.coordinates z) ↔ Equilibrium X z := by
  show Y (h.A z+h.b) = 0 ↔ X z = 0
  rw [← h.fieldEq]
  constructor
  · intro he
    apply h.A.injective
    rw [map_zero]
    rcases smul_eq_zero.mp he with hzero | hzero
    · exact (h.hr.ne' hzero).elim
    · exact hzero
  · intro he
    rw [he, map_zero, smul_zero]

theorem AffineTime.atMostTwo_eq {X Y : Field} (h : AffineTime X Y)
    (hY : AtMostTwo (Equilibrium Y)) : AtMostTwo (Equilibrium X) := by
  intro a b c ha hb hc
  rcases hY _ _ _ ((h.equilibrium_iff a).2 ha) ((h.equilibrium_iff b).2 hb)
      ((h.equilibrium_iff c).2 hc) with he | he | he
  · exact Or.inl (h.coordinates.injective he)
  · exact Or.inr (Or.inl (h.coordinates.injective he))
  · exact Or.inr (Or.inr (h.coordinates.injective he))

theorem formIII_equilibrium_iff (q b d e c : ℝ) (hq : q ≠ 0) (z : Plane) :
    Equilibrium (formIII (-q) b d e c) z ↔
      z.1 = z.2*(b+z.2)/q ∧
      z.2*(z.2^2+(b-d-q*c)*z.2+(-q*e-d*b)) = 0 := by
  have hp : (formIII (-q) b d e c z).1 = 0 ↔ z.1 = z.2*(b+z.2)/q := by
    rw [eq_div_iff hq]
    dsimp [formIII]
    constructor <;> intro hp <;> linarith
  have hsub (hx : z.1 = z.2*(b+z.2)/q) :
      -q*(formIII (-q) b d e c z).2 =
      z.2*(z.2^2+(b-d-q*c)*z.2+(-q*e-d*b)) := by
    dsimp [formIII]
    rw [hx]
    field_simp
    ring
  constructor
  · intro he
    have hx : z.1 = z.2*(b+z.2)/q := hp.1 (congrArg Prod.fst he)
    exact ⟨hx, by rw [← hsub hx, (show (formIII (-q) b d e c z).2 = 0 from congrArg Prod.snd he), mul_zero]⟩
  · rintro ⟨hx, hy⟩
    apply Prod.ext (hp.2 hx)
    rw [← hsub hx] at hy
    exact (mul_eq_zero.mp hy).resolve_left (neg_ne_zero.2 hq)

/-- Translate the chosen equilibrium to the origin. The multiplier is one;
the homogeneous second-degree terms are unchanged. -/
noncomputable def formIII_translate (p b d e c : ℝ) (z₀ : Plane)
    (h : Equilibrium (formIII p b d e c) z₀) :
    AffineTime (formIII p b d e c)
      (formIII p (b+2*z₀.2) (d-z₀.2) (e-z₀.1+2*c*z₀.2) c) where
  A := ContinuousLinearEquiv.refl ℝ Plane
  b := -z₀
  r := 1
  hr := zero_lt_one
  fieldEq z := by
    have hp := congrArg Prod.fst h
    have hq := congrArg Prod.snd h
    change (formIII p b d e c z₀).1 = 0 at hp
    change (formIII p b d e c z₀).2 = 0 at hq
    dsimp [formIII] at hp hq
    apply Prod.ext
    · simp [formIII]
      linear_combination hp
    · simp [formIII]
      linear_combination hq

/-- The exact three-equilibrium target in the paper after translation. -/
def ThreeHeightBound : Prop :=
  ∀ q b d e c S B : ℝ, 0 < q → |c| < 2 → 0 < S → S < B →
    b-d-q*c = -(S+B) → -q*e-d*b = S*B →
    AtMostTwo (IsLimitCycle (formIII (-q) b d e c))

private theorem quadratic_coeffs_of_two_roots (u v L D : ℝ) (huv : u < v)
    (hu : u^2+L*u+D = 0) (hv : v^2+L*v+D = 0) :
    L = -(u+v) ∧ D = u*v := by
  have hprod : (u-v)*(u+v+L) = 0 := by nlinarith only [hu,hv]
  have hsum : u+v+L = 0 := (mul_eq_zero.1 hprod).resolve_left (sub_ne_zero.2 huv.ne)
  have hl : L = -(u+v) := by linarith
  exact ⟨hl, by rw [hl] at hu; nlinarith only [hu]⟩

private theorem heights_injective (q b d e c : ℝ) (hq : q ≠ 0) {x y : Plane}
    (hx : Equilibrium (formIII (-q) b d e c) x)
    (hy : Equilibrium (formIII (-q) b d e c) y)
    (he : x.2 = y.2) : x = y := by
  apply Prod.ext _ he
  rw [(formIII_equilibrium_iff q b d e c hq x).1 hx |>.1,
    (formIII_equilibrium_iff q b d e c hq y).1 hy |>.1, he]

theorem formIII_three_height (h : ThreeHeightBound) (q b d e c : ℝ)
    (hq : 0 < q) (hc : |c| < 2)
    (ht : ¬ AtMostTwo (Equilibrium (formIII (-q) b d e c))) :
    AtMostTwo (IsLimitCycle (formIII (-q) b d e c)) := by
  have heq : ∃ x y z : Plane, Equilibrium (formIII (-q) b d e c) x ∧
      Equilibrium (formIII (-q) b d e c) y ∧ Equilibrium (formIII (-q) b d e c) z ∧
      x.2 < y.2 ∧ y.2 < z.2 := by
    unfold AtMostTwo at ht
    push Not at ht
    obtain ⟨a, v, w, ha, hv, hw, hav, haw, hvw⟩ := ht
    have hv₁ : a.2 ≠ v.2 := fun he => hav (heights_injective q b d e c hq.ne' ha hv he)
    have hw₁ : a.2 ≠ w.2 := fun he => haw (heights_injective q b d e c hq.ne' ha hw he)
    have h₁ : v.2 ≠ w.2 := fun he => hvw (heights_injective q b d e c hq.ne' hv hw he)
    rcases lt_or_gt_of_ne hv₁ with h1 | h1 <;>
      rcases lt_or_gt_of_ne hw₁ with h2 | h2 <;>
      rcases lt_or_gt_of_ne h₁ with h3 | h3
    all_goals first |
      exact ⟨a,v,w,ha,hv,hw,by linarith,by linarith⟩ |
      exact ⟨a,w,v,ha,hw,hv,by linarith,by linarith⟩ |
      exact ⟨v,a,w,hv,ha,hw,by linarith,by linarith⟩ |
      exact ⟨v,w,a,hv,hw,ha,by linarith,by linarith⟩ |
      exact ⟨w,a,v,hw,ha,hv,by linarith,by linarith⟩ |
      exact ⟨w,v,a,hw,hv,ha,by linarith,by linarith⟩
  obtain ⟨x,y,z,hx,hy,hz,hxy,hyz⟩ := heq
  let B₀ := b+2*x.2
  let D₀ := d-x.2
  let E₀ := e-x.1+2*c*x.2
  let shift : AffineTime (formIII (-q) b d e c) (formIII (-q) B₀ D₀ E₀ c) :=
    formIII_translate (-q) b d e c x hx
  have hy' := (formIII_equilibrium_iff q B₀ D₀ E₀ c hq.ne' (shift.coordinates y)).1
    ((shift.equilibrium_iff y).2 hy) |>.2
  have hz' := (formIII_equilibrium_iff q B₀ D₀ E₀ c hq.ne' (shift.coordinates z)).1
    ((shift.equilibrium_iff z).2 hz) |>.2
  let S := y.2-x.2
  let B := z.2-x.2
  have hS : 0 < S := sub_pos.2 hxy
  have hSB : S < B := sub_lt_sub_right hyz _
  have hmS : (shift.coordinates y).2 = S := by rfl
  have hmB : (shift.coordinates z).2 = B := by rfl
  rw [hmS] at hy'
  rw [hmB] at hz'
  have hp := quadratic_coeffs_of_two_roots S B _ _ hSB
    ((mul_eq_zero.1 hy').resolve_left hS.ne')
    ((mul_eq_zero.1 hz').resolve_left (hS.trans hSB).ne')
  exact shift.count_le_two (h q B₀ D₀ E₀ c S B hq hc hS hSB hp.1 hp.2)

end Perko.NormalForms
