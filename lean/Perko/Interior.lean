import Perko.Strip
import Perko.DulacCases
namespace Perko.Chart
open Set NormalForms
noncomputable section

/-- The two rows on p.33 are expressed as actual distances. -/
def Row (d S B σ ℓ h r : ℝ) : Prop :=
    (σ = 1 ∧ d = r ∧ S = r+ℓ ∧ B = r+h) ∨
    (σ = -1 ∧ d = h ∧ S = h-ℓ ∧ B = h+r)

theorem row_exists {d S B : ℝ} (hS : 0 < S) (hSB : S < B)
    (hd : 0 < d) (hdB : d < B) (hds : d ≠ S) :
    ∃ σ ℓ h r, Row d S B σ ℓ h r ∧ 0 < ℓ ∧ ℓ < h ∧ 0 < r := by
  rcases lt_or_gt_of_ne hds with a|a
  · exact ⟨1,S-d,B-d,d,Or.inl ⟨rfl,rfl,by ring,by ring⟩,by linarith,by linarith,hd⟩
  · exact ⟨-1,d-S,d,B-d,Or.inr ⟨rfl,rfl,by ring,by ring⟩,by linarith,by linarith,by linarith⟩

theorem row_force {d S B σ ℓ h r : ℝ} (row : Row d S B σ ℓ h r) (hh : 0 < h) :
    G d S B σ h = normalRest (ℓ/h) (r/h) := by
  rcases row with ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ <;>
    funext z <;> by_cases hz : z = 0 <;> simp_all [G,normalRest] <;> field_simp <;> ring

theorem row_gain (d e c q σ h z : ℝ) (hh : 0 < h) (hz : 0 < z) :
    K d e c q σ h z = ((σ*c)*z^2-(q/h)*z+(-σ*d*(e+c*d)/h^2))/z^2 := by
  unfold K; field_simp; ring

theorem orbit_congr_on {X Y : Field} {C : Set Plane} (he : ∀ z ∈ C, X z = Y z)
    (h : IsPeriodicOrbit X C) : IsPeriodicOrbit Y C := by
  obtain ⟨γ,T,hT,hper,sol,hn,rfl⟩ := h
  exact ⟨γ,T,hT,hper,fun u => he _ (mem_range_self u) ▸ sol u, hn,rfl⟩

/-- Equation (7.1) and the saddle-side restriction, for genuine trajectories
of the original quadratic system. No Jordan/index assumption is needed. -/
theorem saddle_image {q b d e c S B σ ℓ h r : ℝ} (row : Row d S B σ ℓ h r)
    (hℓ : 0 < ℓ) (hℓh : ℓ < h) (hr : 0 < r)
    (hL : b-d-q*c = -(S+B)) (hD : -q*e-d*b = S*B)
    {C : Set Plane} (side : ∀ z ∈ C, 0 < σ*(z.2-d)) (hC : IsPeriodicOrbit (formIII (-q) b d e c) C) :
    let b₁ := fun z : ℝ => ((σ*c)*z^2-(q/h)*z+(-σ*d*(e+c*d)/h^2))/z^2
    IsPeriodicOrbit (lienard (normalRest (ℓ/h) (r/h)) b₁) (map e c d σ h '' C) ∧
      ∀ z ∈ map e c d σ h '' C, ℓ/h < z.1 := by
  intro b₁
  have hh := hℓ.trans hℓh
  have hp : ∀ z ∈ map e c d σ h '' C, 0 < z.1 := by
    rintro _ ⟨p,hp,rfl⟩
    exact div_pos (side _ hp) hh
  have hs : σ = 1 ∨ σ = -1 := row.elim (fun h => .inl h.1) (fun h => .inr h.1)
  have H := periodic_image hs hh hL hD side hC
  rw [row_force row hh] at H
  have hper : IsPeriodicOrbit (lienard (normalRest (ℓ/h) (r/h)) b₁) (map e c d σ h '' C) := by
    apply orbit_congr_on _ H
    intro z hz
    simp [lienard,b₁,row_gain d e c q σ h z.1 hh (hp _ hz)]
  refine ⟨hper,normal_strip ((div_lt_one hh).2 hℓh) (div_pos hr hh) ?_ hper hp⟩
  intro z hz
  change 0 < z at hz
  dsimp [b₁]
  fun_prop (disch := positivity)

/-- On the opposite side, nonnegative k makes the gain strictly negative at
every positive height. This excludes all (including nonisolated) periodic
orbits of the original quadratic field in that half-plane. -/
theorem opposite_empty {q b d e c S B σ h : ℝ} (hsign : σ = 1 ∨ σ = -1)
    (hh : 0 < h) (hq : 0 < q) (hk : 0 ≤ σ*c) (hw : 0 < -σ*d*(e+c*d))
    (hL : b-d-q*c = -(S+B)) (hD : -q*e-d*b = S*B)
    {C : Set Plane} (side : ∀ z ∈ C, 0 < (-σ)*(z.2-d)) : ¬IsPeriodicOrbit (formIII (-q) b d e c) C := by
  intro hC
  have hs' : -σ = 1 ∨ -σ = -1 := by rcases hsign with rfl|rfl <;> norm_num
  have HP := periodic_image hs' hh hL hD side hC
  have hn : -σ ≠ 0 := by rcases hsign with rfl|rfl <;> norm_num
  have hgc : ContinuousOn (G d S B (-σ) h) (Ioi 0) := by
    intro z hz
    change 0 < z at hz
    unfold G
    fun_prop (disch := first | positivity | exact hn | exact mul_ne_zero (mul_ne_zero hn (pow_ne_zero _ hh.ne')) (pow_ne_zero _ hz.ne'))
  obtain ⟨V,_,hV⟩ := open_interval_primitive isOpen_Ioi (convex_Ioi _) nonempty_Ioi hgc
  have neg (z : ℝ) (hz : 0 < z) : K d e c q (-σ) h z < 0 := by
    have := div_pos hq (mul_pos hh hz)
    have := div_pos hw (mul_pos (sq_pos_of_pos hh) (sq_pos_of_pos hz))
    dsimp [K]; linarith
  apply no_cycle_of_signed_gain (strip := Ioi 0) (σ := -1) (root := 0) (by norm_num) hV _ _ _ HP
  · exact fun z hz => by simpa using (neg z hz).le
  · intro z hz he; exact ((neg z hz).ne he).elim
  · rintro _ ⟨p,hp,rfl⟩; exact div_pos (side _ hp) hh


theorem row_w {q b d e c S B σ ℓ h r : ℝ} (row : Row d S B σ ℓ h r)
    (hq : 0 < q) (hℓ : 0 < ℓ) (hh : 0 < h) (hr : 0 < r)
    (hL : b-d-q*c = -(S+B)) (hD : -q*e-d*b = S*B) : 0 < -σ*d*(e+c*d) := by
  have he : q*(e+c*d) = (d-S)*(B-d) := by linear_combination -hD-d*hL
  have hcalc : q*(-σ*d*(e+c*d)) = r*ℓ*h := by
    rcases row with ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩
    · linear_combination -d*he
    · linear_combination d*he
  exact pos_of_mul_pos_right (hcalc ▸ mul_pos (mul_pos hr hℓ) hh) hq.le

/-- For k≥0 the chart sends *every* nonconstant periodic orbit of the
original quadratic field into the saddle-side strip of (7.1). -/
theorem interior_image {q b d e c S B σ ℓ h r : ℝ} (row : Row d S B σ ℓ h r)
    (hq : 0 < q) (hℓ : 0 < ℓ) (hℓh : ℓ < h) (hr : 0 < r) (hk : 0 ≤ σ*c)
    (hL : b-d-q*c = -(S+B)) (hD : -q*e-d*b = S*B)
    {C : Set Plane} (hC : IsPeriodicOrbit (formIII (-q) b d e c) C) :
    let b₁ := fun z : ℝ => ((σ*c)*z^2-(q/h)*z+(-σ*d*(e+c*d)/h^2))/z^2
    IsPeriodicOrbit (lienard (normalRest (ℓ/h) (r/h)) b₁) (map e c d σ h '' C) ∧
      ∀ z ∈ map e c d σ h '' C, ℓ/h < z.1 := by
  have hσ := row.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)
  have hh := hℓ.trans hℓh
  have hneg := @opposite_empty q b d e c S B σ h hσ hh hq hk (row_w row hq hℓ hh hr hL hD) hL hD C
  have side : (∀ z ∈ C, 0 < σ*(z.2-d)) ∨ (∀ z ∈ C, 0 < (-σ)*(z.2-d)) := by
    rcases formIII_one_side hC with H|H <;> rcases hσ with hp|hp <;> rw [hp]
    · right; intro p hp; linarith [H p hp]
    · left; intro p hp; linarith [H p hp]
    · left; intro p hp; linarith [H p hp]
    · right; intro p hp; linarith [H p hp]
  exact saddle_image row hℓ hℓh hr hL hD (side.resolve_right (fun t => hneg t hC)) hC

/-- Fully excluded original systems in Table 1 cases 1, 2 and 4. The
definitions m=q/h and w=−σdE/h² are part of the statement, not freely
chosen coefficients in another family of systems. -/
theorem original_cases124_no_periodic {q b d e c S B σ ℓ h r : ℝ} (row : Row d S B σ ℓ h r)
    (hq : 0 < q) (hℓ : 0 < ℓ) (hℓh : ℓ < h) (hr : 0 < r) (hk : 0 < σ*c)
    (hL : b-d-q*c = -(S+B)) (hD : -q*e-d*b = S*B)
    (hcase :
      (q/h)^2-4*(σ*c)*(-σ*d*(e+c*d)/h^2) ≤ 0 ∨
      ∃ η ξ : ℝ, η < ξ ∧ (∀ z : ℝ, (σ*c)*z^2-(q/h)*z+(-σ*d*(e+c*d)/h^2) = (σ*c)*(z-η)*(z-ξ)) ∧
        (ξ ≤ ℓ/h ∨ 1 ≤ η)) (C : Set Plane) : ¬IsPeriodicOrbit (formIII (-q) b d e c) C := by
  intro hC
  obtain ⟨H,range⟩ := interior_image row hq hℓ hℓh hr hk.le hL hD hC
  have hh := hℓ.trans hℓh
  rcases hcase with hc|⟨η,ξ,hη,hfac,hb⟩
  · exact case1_no_periodic (div_pos hℓ hh) hk hc range H
  · rcases hb with h2|h4
    · apply case2_no_periodic (div_pos hℓ hh) hk hη h2 range
      simpa only [hfac] using H
    · exact case4_no_periodic hk (div_pos hℓ hh) ((div_lt_one hh).mpr hℓh)
        (div_pos hr hh) h4 hη hfac range H

end
end Perko.Chart
