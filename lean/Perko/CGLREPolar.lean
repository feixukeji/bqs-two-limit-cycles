import Mathlib
import Perko.Dynamics

namespace Perko.CGLRE
open Set
noncomputable section

set_option maxHeartbeats 2000000 in
/-- Construct a global lifting of the angle of a regular curve avoiding zero,
by integrating its signed angular derivative. -/
theorem polar_lift {X Y U V : ℝ → ℝ}
    (hX : ∀ t, HasDerivAt X (U t) t) (hY : ∀ t, HasDerivAt Y (V t) t)
    (hU : Continuous U) (hV : Continuous V) (hn : ∀ t, X t ≠ 0 ∨ Y t ≠ 0) :
    ∃ (r θ : ℝ → ℝ), (∀ t, 0 < r t) ∧
      (∀ t, HasDerivAt r ((X t*U t+Y t*V t)/r t) t) ∧
      (∀ t, HasDerivAt θ ((X t*V t-Y t*U t)/(r t)^2) t) ∧
      (∀ t, X t=r t*Real.cos (θ t) ∧ Y t=r t*Real.sin (θ t)) := by
  let F := fun t => (X t)^2+(Y t)^2
  let r := fun t => Real.sqrt (F t)
  have hF (t : ℝ) : 0 < F t := by
    rcases hn t with h|h
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h) (sq_nonneg _)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero h)
  have hr t : 0 < r t := Real.sqrt_pos.2 (hF t)
  have hrr t : (r t)^2=F t := Real.sq_sqrt (hF t).le
  have hrd t : HasDerivAt r ((X t*U t+Y t*V t)/r t) t := by
    have hd := (((hX t).pow 2).add ((hY t).pow 2)).sqrt (hF t).ne'
    change HasDerivAt r _ t at hd
    convert hd using 1
    change _ = _ / (2 * r t)
    norm_num
    field_simp
    <;> ring
  let ω := fun t => (X t*V t-Y t*U t)/(r t)^2
  have hxc : Continuous X := continuous_iff_continuousAt.mpr (fun t => (hX t).continuousAt)
  have hyc : Continuous Y := continuous_iff_continuousAt.mpr (fun t => (hY t).continuousAt)
  have hrc : Continuous r := continuous_iff_continuousAt.mpr (fun t => (hrd t).continuousAt)
  have hω : Continuous ω := ((hxc.mul hV).sub (hyc.mul hU)).div
    (hrc.pow 2) (fun t => pow_ne_zero _ (hr t).ne')
  let z : ℂ := ⟨X 0,Y 0⟩
  have hzn : z ≠ 0 := by
    intro h
    rcases hn 0 with hx|hy
    · exact hx (congrArg Complex.re h)
    · exact hy (congrArg Complex.im h)
  have hnorm : ‖z‖ = r 0 := by
    rw [Complex.norm_def]
    simp [Complex.normSq_apply,z,r,F,pow_two]
  let θ := fun t => z.arg + ∫ s in 0..t, ω s
  have hθ t : HasDerivAt θ (ω t) t :=
    (hω.integral_hasStrictDerivAt 0 t).hasDerivAt.const_add _
  have hθ0 : θ 0 = z.arg := by simp [θ]
  let a := fun t => X t/r t
  let b := fun t => Y t/r t
  have had t : HasDerivAt a (-ω t*b t) t := by
    convert (hX t).div (hrd t) (hr t).ne' using 1
    unfold ω b
    field_simp [(hr t).ne']
    rw [hrr t]
    unfold F
    ring
  have hbd t : HasDerivAt b (ω t*a t) t := by
    convert (hY t).div (hrd t) (hr t).ne' using 1
    unfold ω a
    field_simp [(hr t).ne']
    rw [hrr t]
    unfold F
    ring
  let E := fun t => (a t-Real.cos (θ t))^2+(b t-Real.sin (θ t))^2
  have hEd t : HasDerivAt E 0 t := by
    have h := (((had t).sub (hθ t).cos).pow 2).add (((hbd t).sub (hθ t).sin).pow 2)
    convert h using 1
    simp only [Pi.sub_apply]
    ring
  have hEc := is_const_of_deriv_eq_zero (fun t => (hEd t).differentiableAt) (fun t => (hEd t).deriv)
  have ha0 : a 0=Real.cos (θ 0) := by rw [hθ0,Complex.cos_arg hzn,hnorm]
  have hb0 : b 0=Real.sin (θ 0) := by rw [hθ0,Complex.sin_arg,hnorm]
  have hE0 : E 0 = 0 := by simp [E,ha0,hb0]
  refine ⟨r,θ,hr,hrd,hθ,?_⟩
  intro t
  have hEt := (hEc t 0).trans hE0
  change (a t-Real.cos (θ t))^2+(b t-Real.sin (θ t))^2=0 at hEt
  have hAt : a t=Real.cos (θ t) := by nlinarith [sq_nonneg (b t-Real.sin (θ t))]
  have hBt : b t=Real.sin (θ t) := by nlinarith [sq_nonneg (a t-Real.cos (θ t))]
  exact ⟨(div_eq_iff (hr t).ne').mp hAt |>.trans (mul_comm ..),
    (div_eq_iff (hr t).ne').mp hBt |>.trans (mul_comm ..)⟩

/-- An everywhere regular decreasing clock with periodic velocity has a
global differentiable inverse. -/
theorem clock_inverse {θ w : ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hθ : ∀ t, HasDerivAt θ (w t) t) (hw : ∀ t, w t < 0)
    (hwp : Function.Periodic w T) :
    ∃ (τ : ℝ → ℝ) (G : ℝ), G<0 ∧
      Function.LeftInverse τ θ ∧ Function.RightInverse τ θ ∧
      (∀ a, HasDerivAt τ (w (τ a))⁻¹ a) ∧
      (∀ t, θ (t+T)=θ t+G) ∧ (∀ a, τ (a+G)=τ a+T) := by
  have hθc : Continuous θ := continuous_iff_continuousAt.mpr (fun t => (hθ t).continuousAt)
  have hs : StrictAnti θ := by
    apply strictAnti_of_deriv_neg
    intro t
    rw [(hθ t).deriv]
    exact hw t
  let G := θ T-θ 0
  have hG : G < 0 := sub_neg.mpr (hs hT)
  have hGd t : HasDerivAt (fun t => θ (t+T)-θ t) 0 t := by
    have h₁ : HasDerivAt (fun t => θ (t+T)) (w (t+T)*1) t :=
      HasDerivAt.comp_of_eq (h := fun x : ℝ => x+T) t (hθ (t+T))
        ((hasDerivAt_id t).add_const T) rfl
    have h := h₁.sub (hθ t)
    change HasDerivAt (fun t => θ (t+T)-θ t) _ t at h
    simpa only [mul_one,hwp t,sub_self] using h
  have hh₀ := is_const_of_deriv_eq_zero (fun t => (hGd t).differentiableAt)
    (fun t => (hGd t).deriv)
  have hGθ (t : ℝ) : θ (t+T)=θ t+G := by
    have h := hh₀ t 0
    simp only [zero_add] at h
    dsimp [G]
    linarith
  have hN (n : ℕ) : θ ((n:ℝ)*T)=θ 0+(n:ℝ)*G := by
    induction n with
    | zero => simp
    | succ n ih => push_cast; rw [add_mul,one_mul,hGθ,ih]; ring
  have hM (n : ℕ) : θ (-(n:ℝ)*T)=θ 0-(n:ℝ)*G := by
    induction n with
    | zero => simp
    | succ n ih =>
      have h := hGθ (-(↑(n+1):ℝ)*T)
      norm_num only [Nat.cast_add,Nat.cast_one] at h ⊢
      rw [show -(↑n+1:ℝ)*T+T=-(n:ℝ)*T by ring,ih] at h
      linarith
  have hsurj (a : ℝ) : ∃ t, θ t=a := by
    obtain ⟨n,hn⟩ := exists_nat_gt (|a-θ 0|/(-G))
    have hx := (div_lt_iff₀ (neg_pos.mpr hG)).mp hn
    have hmem : a ∈ Icc (θ ((n:ℝ)*T)) (θ (-(n:ℝ)*T)) := by
      rw [hN,hM]
      exact ⟨by linarith [neg_abs_le (a-θ 0)],by linarith [le_abs_self (a-θ 0)]⟩
    obtain ⟨t,_,ht⟩ := intermediate_value_Icc'
      (show -(n:ℝ)*T≤(n:ℝ)*T by nlinarith [Nat.cast_nonneg (α:=ℝ) n])
      hθc.continuousOn hmem
    exact ⟨t,ht⟩
  let τ := Function.invFun θ
  have hR : Function.RightInverse τ θ := Function.rightInverse_invFun hsurj
  have hL : Function.LeftInverse τ θ := Function.leftInverse_invFun hs.injective
  have hτanti : StrictAnti τ := by
    intro a b hab
    by_contra! hh
    have hh' := hs.antitone hh
    rw [hR a,hR b] at hh'
    exact hab.not_ge hh'
  have hτc : Continuous τ := by
    have hh : Monotone (fun a => -τ a) := fun a b hab => neg_le_neg (hτanti.antitone hab)
    have hh' : Function.Surjective (fun a => -τ a) := fun b => ⟨θ (-b), by change -τ (θ (-b))=b; rw [hL]; simp⟩
    simpa using (hh.continuous_of_surjective hh').neg
  refine ⟨τ,G,hG,hL,hR,?_,hGθ,?_⟩
  · intro a
    have dd := HasDerivAt.of_local_left_inverse (hτc.continuousAt (x:=a))
      (hθ (τ a)) (hw (τ a)).ne (Filter.Eventually.of_forall hR)
    exact dd
  · intro a
    apply hs.injective
    rw [hR,hGθ,hR]

set_option maxHeartbeats 2000000 in
/-- The actual Cartesian curve has a global radial graph. Its signed time
orientation is negative, and the graph has a positive integer-turn period. -/
theorem polar_graph {X Y U V : ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hX : ∀ t, HasDerivAt X (U t) t) (hY : ∀ t, HasDerivAt Y (V t) t)
    (hU : Continuous U) (hV : Continuous V)
    (hXp : Function.Periodic X T) (hYp : Function.Periodic Y T)
    (hUp : Function.Periodic U T) (hVp : Function.Periodic V T)
    (hang : ∀ t, X t*V t-Y t*U t < 0) :
    ∃ (R τ : ℝ → ℝ) (n : ℕ), 0 < n ∧ Function.Surjective τ ∧
      Function.Periodic R ((n:ℝ)*(2*Real.pi)) ∧ (∀ a, 0 < R a) ∧
      (∀ a, X (τ a)=R a*Real.cos a ∧ Y (τ a)=R a*Real.sin a) ∧
      (∀ a, HasDerivAt R
        (((X (τ a)*U (τ a)+Y (τ a)*V (τ a))/R a) *
          ((X (τ a)*V (τ a)-Y (τ a)*U (τ a))/(R a)^2)⁻¹) a) := by
  have hn t : X t≠0 ∨ Y t≠0 := by
    by_contra! hh
    simpa [hh.1,hh.2] using hang t
  obtain ⟨r,θ,hr,hrd,hθ,hxy⟩ := polar_lift hX hY hU hV hn
  let w := fun t => (X t*V t-Y t*U t)/(r t)^2
  have hrper : Function.Periodic r T := by
    intro t
    have hs q : (r q)^2=(X q)^2+(Y q)^2 := by
      rw [(hxy q).1,(hxy q).2]
      linear_combination -(r q)^2 * Real.sin_sq_add_cos_sq (θ q)
    have he : (r (t+T))^2=(r t)^2 := by rw [hs, hXp t,hYp t,hs]
    have hm : (r (t+T)-r t)*(r (t+T)+r t)=0 := by linear_combination he
    exact sub_eq_zero.mp ((mul_eq_zero.mp hm).resolve_right (add_pos (hr (t+T)) (hr t)).ne')
  have hwper : Function.Periodic w T := by
    intro t
    simp only [w,hXp t,hYp t,hUp t,hVp t,hrper t]
  have hw t : w t < 0 := div_neg_of_neg_of_pos (hang t) (sq_pos_of_ne_zero (hr t).ne')
  obtain ⟨τ,G,hG,hL,hR,hτ,hθG,hτG⟩ := clock_inverse hT hθ hw hwper
  have cs t : Real.cos (θ (t+T))=Real.cos (θ t) := by
    have he := (hxy (t+T)).1
    rw [hXp t,hrper t,(hxy t).1] at he
    exact (mul_left_cancel₀ (hr t).ne' he).symm
  have sn t : Real.sin (θ (t+T))=Real.sin (θ t) := by
    have he := (hxy (t+T)).2
    rw [hYp t,hrper t,(hxy t).2] at he
    exact (mul_left_cancel₀ (hr t).ne' he).symm
  have hcos : Real.cos (-G)=1 := by
    rw [Real.cos_neg, ← show θ (0+T)-θ 0=G by rw [hθG]; ring, Real.cos_sub,cs,sn]
    nlinarith [Real.sin_sq_add_cos_sq (θ 0)]
  obtain ⟨m,hm⟩ := (Real.cos_eq_one_iff _).mp hcos
  have hmpos : 0 < m := by
    by_contra! hm'
    have hh := mul_nonpos_of_nonpos_of_nonneg (show (m:ℝ)≤0 by exact_mod_cast hm')
      (show 0≤2*Real.pi by positivity)
    linarith
  let n := m.toNat
  have hncast : (n:ℝ) = (m:ℝ) := by exact_mod_cast Int.toNat_of_nonneg hmpos.le
  have hnpos : 0 < n := by exact_mod_cast (show (0:ℝ)<n by rw [hncast]; exact_mod_cast hmpos)
  let R := fun a => r (τ a)
  have hRG : Function.Periodic R G := fun a => by
    change r (τ (a+G))=r (τ a)
    rw [hτG,hrper]
  have hper : Function.Periodic R ((n:ℝ)*(2*Real.pi)) := by
    rw [hncast,hm]
    exact hRG.neg
  refine ⟨R,τ,n,hnpos,hL.surjective,hper,fun a => hr (τ a),?_,?_⟩
  · intro a
    have he := hxy (τ a)
    rw [hR a] at he
    exact he
  · intro a
    exact HasDerivAt.comp_of_eq (h := τ) a (hrd (τ a)) (hτ a) rfl

end
end Perko.CGLRE
