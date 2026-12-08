import Perko.SharpnessPolynomial

namespace Perko.SharpnessWitness
open Set
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 1500000

def signedX (far : Bool) : Field := fun z => sign far • X z
def cap (far : Bool) (z : Plane) := E0 far (Y far z) (V far z)
def wellW (far : Bool) (z : Plane) := W far (Y far z) (V far z)
/-- The radial cap localizes the coefficient estimates; it is strictly
inactive everywhere on the resulting well. -/
def constraints (far : Bool) (i : Fin 3) (z : Plane) : ℝ :=
  if i=0 then inner^2-wellW far z else
  if i=1 then wellW far z-outer^2 else cap far z-(2*outer)^2
def Well (far : Bool) : Set Plane := {z | ∀ i, constraints far i z ≤ 0}

theorem mem_well_iff (far : Bool) (z : Plane) : z∈Well far ↔
    inner^2≤wellW far z ∧ wellW far z≤outer^2 ∧ cap far z≤(2*outer)^2 := by
  simp [Well,Fin.forall_fin_succ,constraints]

theorem contDiff_signedX (far : Bool) : ContDiff ℝ 1 (signedX far) := by
  unfold signedX X NormalForms.formIII
  fun_prop
theorem differentiable_wellW (far : Bool) : Differentiable ℝ (wellW far) := by
  unfold wellW W E E0 V Y coeffEval
  fun_prop
theorem differentiable_cap (far : Bool) : Differentiable ℝ (cap far) := by
  unfold cap E0 V Y
  fun_prop

private theorem cap_nonneg (far : Bool) (z : Plane) : 0 ≤ cap far z := by
  unfold cap E0
  have hh := (rational_bounds far).2.2.2.2.2.2.2.2.2.2
  positivity

private theorem radius_le (far : Bool) (z : Plane)
    (hz : cap far z≤(2*outer)^2) : Real.sqrt (cap far z) ≤ 2*outer := by
  calc
    _ ≤ Real.sqrt ((2*outer)^2) := Real.sqrt_le_sqrt hz
    _ = _ := Real.sqrt_sq (mul_nonneg (by norm_num : (0:ℝ)≤2) outer_pos.le)

theorem well_small (far : Bool) {z : Plane} (hz : z∈Well far) :
    |Y far z|≤6*outer ∧ |V far z|≤2*outer := by
  obtain ⟨_,_,hf⟩ := (mem_well_iff far z).mp hz
  have H := coordinates_bound far (Real.sqrt_nonneg (cap far z))
    (Real.sq_sqrt (cap_nonneg far z)).symm
  have hs := radius_le far z hf
  constructor <;> linarith [H.1,H.2]

theorem well_side_strong (far : Bool) {z : Plane} (hz : z∈Well far) :
    if far then 2<z.2 else z.2<1/32 := by
  have H := abs_le.mp (well_small far hz).1
  cases far <;> norm_num [Y,center,outer] at H ⊢ <;> linarith

theorem isCompact_well (far : Bool) : IsCompact (Well far) := by
  have hc : IsClosed (Well far) := by
    rw [show Well far = ⋂ i, {z | constraints far i z ≤ 0} by ext z; simp [Well]]
    apply isClosed_iInter
    intro i
    apply isClosed_le ?_ continuous_const
    unfold constraints
    split
    · exact continuous_const.sub (differentiable_wellW far).continuous
    · split
      · exact (differentiable_wellW far).continuous.sub continuous_const
      · exact (differentiable_cap far).continuous.sub continuous_const
  apply (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset hc
  show Well far ⊆ Icc (-20:ℝ) 20 ×ˢ Icc (-4:ℝ) 4
  intro z hz
  obtain ⟨hy,hv⟩ := well_small far hz
  obtain ⟨hy',hy''⟩ := abs_le.mp hy
  obtain ⟨hv',hv''⟩ := abs_le.mp hv
  cases far <;> norm_num [Y,V,n,m,center,tau,b,eps,outer] at hy' hy'' hv' hv'' <;>
    exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩

private theorem well_radius_pos (far : Bool) {z : Plane} (hz : z∈Well far) :
    0 < Real.sqrt (cap far z) := by
  obtain ⟨h₁,_,h₃⟩ := (mem_well_iff far z).mp hz
  have hr := Real.sqrt_nonneg (cap far z)
  have h := (forward_estimates far hr (radius_le far z h₃)
    (Real.sq_sqrt (cap_nonneg far z)).symm).2.2.2.1
  by_contra! he
  have hzero := hr.antisymm' he
  rw [hzero] at h
  have hp := sq_pos_of_pos inner_pos
  dsimp [wellW] at h₁
  linarith

theorem well_no_zero (far : Bool) {z : Plane} (hz : z∈Well far) : signedX far z ≠ 0 := by
  intro hzero
  have hX : X z=0 := by
    cases far <;> simpa [signedX,sign] using hzero
  obtain ⟨hy,hv⟩ := chart_direction far z
  rw [hX] at hy hv
  have hag := angular_negative far (well_radius_pos far hz)
    (radius_le far z ((mem_well_iff far z).mp hz).2.2) (Real.sq_sqrt (cap_nonneg far z)).symm
  change Y far z * dv far (Y far z) (V far z) -
    V far z * dy far (Y far z) (V far z) < 0 at hag
  rw [← hy,← hv] at hag
  simp at hag

private theorem deriv_along (F : Plane → ℝ) (hf : Differentiable ℝ F)
    (z D : Plane) : HasDerivAt (fun t : ℝ => F (z+t • D)) (fderiv ℝ F z D) 0 := by
  have h : HasDerivAt (fun t : ℝ => z+t • D) D 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).smul_const D).const_add z
  have hf' : HasFDerivAt F (fderiv ℝ F z) (z+(0:ℝ) • D) := by simpa using (hf z).hasFDerivAt
  simpa [Function.comp_def] using (hf'.comp_hasDerivAt 0
    (show HasDerivAt (fun t : ℝ => z+t • D) D 0 from h))

theorem dot_at_well (far : Bool) (z : Plane) :
    fderiv ℝ (wellW far) z (signedX far z) =
    Wdot far (Y far z) (V far z)
      (sign far * dy far (Y far z) (V far z))
      (sign far * dv far (Y far z) (V far z)) := by
  let D := signedX far z
  let L := fun t : ℝ => z+t • D
  have h : HasDerivAt L D 0 := by
    simpa [L] using ((hasDerivAt_id (0:ℝ)).smul_const D).const_add z
  have HY : HasDerivAt (fun t => Y far (L t)) D.2 0 := by
    simpa [Y] using h.hasFDerivAt.snd.hasDerivAt.sub_const (center far)
  have HX : HasDerivAt (fun t => (L t).1) D.1 0 := by
    simpa using h.hasFDerivAt.fst.hasDerivAt
  have HV : HasDerivAt (fun t => V far (L t)) (n far*D.1+m far*D.2) 0 :=
    ((HX.sub_const _).const_mul _).add (HY.const_mul _)
  have E := HasDerivAt_W HY HV far
  have E' := deriv_along _ (differentiable_wellW far) z D
  have EQ := E'.unique E
  change fderiv ℝ (wellW far) z D = _ 
  rw [EQ]
  have hD : D.2 = sign far*dy far (Y far z) (V far z) := (congrArg (sign far * ·) (chart_direction far z).1)
  have hD' : n far*D.1+m far*D.2 = sign far*dv far (Y far z) (V far z) := by
    rw [← (chart_direction far z).2]
    change n far*(sign far*(X z).1)+m far*(sign far*(X z).2) = _
    ring
  rw [hD',hD]
  simp [L]

theorem dot_at_well' (far : Bool) (z : Plane) :
    fderiv ℝ (wellW far) z (signedX far z) =
      sign far * Wdot far (Y far z) (V far z)
        (dy far (Y far z) (V far z)) (dv far (Y far z) (V far z)) := by
  rw [dot_at_well]
  cases far <;> unfold Wdot <;> expand_coeff <;> ring

private theorem cap_strict (far : Bool) {z : Plane} (hz : z∈Well far) :
    cap far z < (2*outer)^2 := by
  obtain ⟨_,hW,hcap⟩ := (mem_well_iff far z).mp hz
  have hp := (forward_estimates far (Real.sqrt_nonneg (cap far z)) (radius_le far z hcap)
    (Real.sq_sqrt (cap_nonneg far z)).symm).2.2.1
  rw [Real.sq_sqrt (cap_nonneg far z)] at hp
  change 3/4*cap far z ≤ wellW far z at hp
  nlinarith [sq_pos_of_pos outer_pos]

theorem well_inward (far : Bool) (z : Plane) (hz : z∈Well far)
    (i : Fin 3) (hi : constraints far i z=0) :
    fderiv ℝ (constraints far i) z (signedX far z) < 0 := by
  have hr := well_radius_pos far hz
  have hb := radius_le far z ((mem_well_iff far z).mp hz).2.2
  have he := (Real.sq_sqrt (cap_nonneg far z)).symm
  by_cases h0 : i=0
  · subst i
    have h_eq : wellW far z=inner^2 := by
      have h' : inner^2 - wellW far z = 0 := by simpa [constraints] using hi
      linarith
    have H := inner_positive far hr hb he h_eq
    change fderiv ℝ (fun z => inner^2 - wellW far z) z (signedX far z) < 0
    simp [fderiv_const_sub,dot_at_well']
    linarith
  by_cases h1 : i=1
  · subst i
    have h_eq : wellW far z=outer^2 := by
      have h' : wellW far z - outer^2 = 0 := by simpa [constraints] using hi
      linarith
    have H := outer_negative far hr hb he h_eq
    change fderiv ℝ (fun z => wellW far z - outer^2) z (signedX far z) < 0
    simpa [fderiv_sub_const,dot_at_well'] using H
  · have H : cap far z-(2*outer)^2=0 := by simpa [constraints,h0,h1] using hi
    linarith [cap_strict far hz]

def seed (far : Bool) : Plane :=
  (center far*(b+center far)+(outer/2)/n far,center far)

private theorem seed_y (far : Bool) : Y far (seed far)=0 := by simp [Y,seed]
private theorem seed_v (far : Bool) : V far (seed far)=outer/2 := by
  have hn : n far ≠ 0 := by cases far <;> norm_num [n,center]
  unfold V
  rw [seed_y]
  simp [seed]
  rw [mul_div_cancel₀ _ hn]

theorem seed_strict (far : Bool) (i : Fin 3) : constraints far i (seed far) < 0 := by
  have hy := seed_y far
  have hv := seed_v far
  have he : cap far (seed far)=(outer/2)^2 := by simp [cap,E0,hy,hv]
  have H := forward_estimates far (y:=Y far (seed far)) (v:=V far (seed far))
    (by linarith [outer_pos] : 0≤outer/2)
    (by linarith [outer_pos] : outer/2≤2*outer) he
  have hL : (3/4)*(outer/2)^2 ≤ wellW far (seed far) := H.2.2.1
  have hU : wellW far (seed far) ≤ (5/4)*(outer/2)^2 := H.2.2.2.1
  unfold constraints
  split
  · norm_num [inner,outer] at hL ⊢
    linarith
  · split
    · nlinarith [sq_pos_of_pos outer_pos]
    · rw [he]
      nlinarith [sq_pos_of_pos outer_pos]

theorem periodic_in_well (far : Bool) :
    ∃ C, IsPeriodicOrbit X C ∧ C ⊆ Well far := by
  have hf (i : Fin 3) : Differentiable ℝ (constraints far i) := by
    unfold constraints
    split
    · exact (differentiable_const _).sub (differentiable_wellW far)
    · split
      · exact (differentiable_wellW far).sub (differentiable_const _)
      · exact (differentiable_cap far).sub (differentiable_const _)
  obtain ⟨C,hC,hsub⟩ := periodic_of_inward (contDiff_signedX far) (constraints far) hf
    (isCompact_well far) (well_inward far) (fun z hz => well_no_zero far hz)
    (seed far) (seed_strict far)
  refine ⟨C,?_,hsub⟩
  cases far
  · have eqX : signedX false = fun z => -X z := by
      funext z
      change (-1:ℝ) • X z = -X z
      simp
    rw [eqX] at hC
    simpa using TimeChange.reverse_periodic hC
  · have eqX : signedX true = X := by
      funext z
      change (1:ℝ) • X z = X z
      simp
    rwa [← eqX]

theorem two_separated_periodic_strong : ∃ C D : Set Plane, IsPeriodicOrbit X C ∧
    IsPeriodicOrbit X D ∧ (∀ z ∈ C, z.2<1/32) ∧ (∀ z ∈ D, 2<z.2) ∧ C ≠ D := by
  obtain ⟨C,hC,hc⟩ := periodic_in_well false
  obtain ⟨D,hD,hd⟩ := periodic_in_well true
  have clo : ∀ z ∈ C, z.2<1/32 := fun z hz => well_side_strong false (hc hz)
  have dhi : ∀ z ∈ D, 2<z.2 := fun z hz => well_side_strong true (hd hz)
  refine ⟨C,D,hC,hD,clo,dhi,?_⟩
  intro H
  obtain ⟨γ,_,_,_,_,_,rfl⟩ := hC
  have h₁ := clo (γ 0) (mem_range_self _)
  have h₂ := dhi (γ 0) (H ▸ mem_range_self _)
  linarith

/-- In particular the two periodic orbits are on opposite sides of the
one-way line `y=1`. -/
theorem two_separated_periodic : ∃ C D : Set Plane, IsPeriodicOrbit X C ∧
    IsPeriodicOrbit X D ∧ (∀ z ∈ C, z.2<1/2) ∧ (∀ z ∈ D, 2<z.2) ∧ C ≠ D := by
  obtain ⟨C,D,hC,hD,hlo,hhi,hne⟩ := two_separated_periodic_strong
  exact ⟨C,D,hC,hD,fun z hz => (hlo z hz).trans (by norm_num),hhi,hne⟩

end
end Perko.SharpnessWitness
