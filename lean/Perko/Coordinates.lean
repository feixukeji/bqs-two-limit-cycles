import Perko.Barrier
import Perko.DulacCases

namespace Perko.Chart
open Set Perko.NormalForms
noncomputable section

/-- A=σ(y−d)>0, z=A/h, v=Q/[h(y−d)]. Written with the −x term
exposed, so injectivity does not rely on a global flow. -/
def speed (e c d : ℝ) (p : Plane) : ℝ :=
  -p.1+e+c*(d+p.2)+d*(e+c*d)/(p.2-d)
def map (e c d σ h : ℝ) (p : Plane) : Plane :=
  (σ*(p.2-d)/h, speed e c d p/h)

theorem inj {e c d σ h : ℝ} (hσ : σ ≠ 0) (hh : h ≠ 0) :
    Function.Injective (map e c d σ h) := by
  rintro ⟨x,y⟩ ⟨X,Y⟩ he
  have h₁ := congrArg Prod.fst he
  have h₂ := congrArg Prod.snd he
  dsimp [map,speed] at h₁ h₂
  have hy : y = Y := by
    have := mul_left_cancel₀ hσ ((div_left_inj₀ hh).mp h₁)
    linarith
  subst Y
  exact Prod.ext (by linarith [(div_left_inj₀ hh).mp h₂]) rfl

def G (d S B σ h z : ℝ) : ℝ :=
  let y := d+σ*h*z
  y*(y-S)*(y-B)/(σ*h^3*z^2)
def K (d e c q σ h z : ℝ) : ℝ :=
  σ*c - q/(h*z) - σ*d*(e+c*d)/(h^2*z^2)

/-- Identity from (2.2), with both coefficient constraints visible. -/
theorem cubic_balance {q b d e c S B x y : ℝ}
    (hL : b-d-q*c = -(S+B)) (hD : -q*e-d*b = S*B) :
    -(y-d)*(formIII (-q) b d e c (x,y)).1 + q*(formIII (-q) b d e c (x,y)).2
      = -y*(y-S)*(y-B) := by
  dsimp [formIII]
  linear_combination -y^2*hL - y*hD

theorem speed_identity {q b d e c : ℝ} (p : Plane) (hy : p.2 ≠ d) :
    (p.2-d)*speed e c d p = (formIII (-q) b d e c p).2 := by
  dsimp [formIII,speed]
  field_simp [sub_ne_zero.mpr hy]
  ring

/-- Chain rule in the original time. The factor A is removed with a
positive, globally periodic clock along each periodic orbit below. -/
theorem deriv_chart {q b d e c S B σ h : ℝ} (hsign : σ = 1 ∨ σ = -1) (hh : h ≠ 0)
    (hL : b-d-q*c = -(S+B)) (hD : -q*e-d*b = S*B)
    {γ : ℝ → Plane} (sol : Solves (formIII (-q) b d e c) γ) (t : ℝ) (hy : (γ t).2 ≠ d) :
    HasDerivAt (map e c d σ h ∘ γ)
      ((σ*((γ t).2-d)) • lienard (G d S B σ h) (K d e c q σ h) (map e c d σ h (γ t))) t := by
  let X := formIII (-q) b d e c (γ t)
  let x := (γ t).1
  let y := (γ t).2
  let W := speed e c d (γ t)
  have hW : (y-d)*W = X.2 := speed_identity _ hy
  have hx : HasDerivAt (fun a => (γ a).1) X.1 t := (sol t).fst
  have hd : HasDerivAt (fun a => (γ a).2) X.2 t := (sol t).snd
  have dW := (((hx.neg.add_const e).add ((hd.const_add d).const_mul c)).add
    ((hasDerivAt_const t (d*(e+c*d))).div (hd.sub_const d) (sub_ne_zero.mpr hy)))
  have Dv := dW.div_const h
  have Dz := ((hd.sub_const d).const_mul σ).div_const h
  have hbal : -(y-d)*X.1 + q*X.2 = -y*(y-S)*(y-B) :=
    cubic_balance hL hD
  have hne : y-d ≠ 0 := sub_ne_zero.mpr hy
  convert Dz.prodMk Dv using 1
  · rfl
  · apply Prod.ext
    · change σ*(y-d)*(W/h) = σ*X.2/h
      rw [← hW]; ring
    · change σ*(y-d)*(-G d S B σ h (σ*(y-d)/h) +
        K d e c q σ h (σ*(y-d)/h)*(W/h)) =
        (-X.1+c*X.2 + (0*(y-d)-d*(e+c*d)*X.2)/(y-d)^2)/h
      have hfirst : X.1 = q*W + y*(y-S)*(y-B)/(y-d) := by
        field_simp [hne]
        rw [← hW] at hbal
        linear_combination -hbal
      rw [hfirst, ← hW]
      rcases hsign with rfl | rfl <;> unfold G K <;>
        field_simp [hh,hne] <;> ring

/-- The normalized field contains a geometric periodic orbit whenever the
original one lies on this side. Holds for either sign of y−d. -/
theorem periodic_image {q b d e c S B σ h : ℝ} (hsign : σ = 1 ∨ σ = -1) (hh : 0 < h)
    (hL : b-d-q*c = -(S+B)) (hD : -q*e-d*b = S*B)
    {C : Set Plane} (side : ∀ z ∈ C, 0 < σ*(z.2-d)) (hC : IsPeriodicOrbit (formIII (-q) b d e c) C) :
    IsPeriodicOrbit (lienard (G d S B σ h) (K d e c q σ h)) (map e c d σ h '' C) := by
  let F := lienard (G d S B σ h) (K d e c q σ h)
  let Y : Field := fun p => (h*p.1) • F p
  have hσ : σ ≠ 0 := by rcases hsign with rfl | rfl <;> norm_num
  have hp (p) (hm : p ∈ map e c d σ h '' C) : 0 < h*p.1 := by
    obtain ⟨a,ha,rfl⟩ := hm
    dsimp [map]
    convert side a ha using 1 <;> field_simp
  have hslow : IsPeriodicOrbit Y (map e c d σ h '' C) := by
    obtain ⟨γ,T,hT,ht,sol,⟨s,hs⟩,rfl⟩ := hC
    refine ⟨map e c d σ h ∘ γ,T,hT,(fun a => congrArg (map e c d σ h) (ht a)),?_,
      ⟨s, fun he => hs (inj hσ hh.ne' he)⟩,Set.range_comp _ _⟩
    intro t
    have ht0 := side _ (mem_range_self t)
    have hy : (γ t).2 ≠ d := by rintro he; simp [he] at ht0
    have hratio : h*(map e c d σ h (γ t)).1 = σ*((γ t).2-d) := by
      dsimp [map]; field_simp
    simpa only [Y,Function.comp_apply,hratio] using deriv_chart hsign hh.ne' hL hD sol t hy
  apply TimeChange.positive_periodic_image (ρ := fun p => (h*p.1)⁻¹) _ _ _ hslow
  · exact (continuous_const.mul continuous_fst).continuousOn.inv₀ (fun p hp' => (hp p hp').ne')
  · exact fun p hm => inv_pos.mpr (hp p hm)
  · intro p hm
    change F p = (h*p.1)⁻¹ • (h*p.1) • F p
    rw [inv_smul_smul₀ (hp p hm).ne']

end
end Perko.Chart
