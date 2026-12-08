import Perko.CGLREAngular
import Perko.CGLREPolar
import Perko.CGLREAbel
import Perko.TimeChange

namespace Perko.CGLRE
open Set Perko.NormalForms Perko.TimeChange
noncomputable section

private def U (p b d e : ℝ) (t : ℝ) :=
  let x := Real.cos t; let y := Real.sin t
  x*(p*x+b*y)+y*(d*x+e*y)
private def V (p b d e : ℝ) (t : ℝ) :=
  let x := Real.cos t; let y := Real.sin t
  x*(d*x+e*y)-y*(p*x+b*y)
private def F (c : ℝ) (t : ℝ) :=
  let x := Real.cos t; let y := Real.sin t
  x*y^2+y*((-x+c*y)*y)
private def G (c : ℝ) (t : ℝ) :=
  let x := Real.cos t; let y := Real.sin t
  x*((-x+c*y)*y)-y*y^2

private theorem shift_deriv {X Xd : ℝ → ℝ} {s k : ℝ}
    (hX : ∀ t, HasDerivAt X (Xd t) t) (h : ∀ t, X (t+s)=k*X t) :
    ∀ t, Xd (t+s)=k*Xd t := by
  intro t
  have hd : HasDerivAt (fun t => X (t+s)) (Xd (t+s)*1) t :=
    HasDerivAt.comp_of_eq (h := fun x : ℝ => x+s) t (hX (t+s))
      ((hasDerivAt_id t).add_const s) rfl
  have he := (hX t).const_mul k
  have hh : (fun t => X (t+s)) = fun t => k*X t := funext h
  rw [hh,mul_one] at hd
  exact hd.unique he

private theorem formIII_reg {p b d e c : ℝ} : ContDiff ℝ 1 (formIII p b d e c) := by
  unfold formIII
  fun_prop

private theorem formIII_as_radial {p b d e c : ℝ} {C : Set Plane}
    (hp : p < 0) (hd : d < 0) (hc : c^2 < 4)
    (hF : (e-p)^2+4*b*d < 0)
    (hΔ : (b-d+p*c)^2-4*(p*e-d*b) ≤ 0)
    (hC : IsPeriodicOrbit (formIII p b d e c) C) :
    ∃ (R : ℝ → ℝ) (n : ℕ), 0 < n ∧ Function.Periodic R ((n:ℝ)*(2*Real.pi)) ∧
      (∀ t, 0 < R t) ∧
      (∀ t, V p b d e t + G c t*R t < 0) ∧
      (∀ t, HasDerivAt R
        ((U p b d e t*R t+F c t*(R t)^2)/(V p b d e t+G c t*R t)) t) ∧
      range (fun t => (R t*Real.cos t,R t*Real.sin t))=C := by
  have havoid := periodic_avoids_zero formIII_reg hC
  obtain ⟨γ,T,hT,hper,hsol,_,hCr⟩ := hC
  let X := fun t => (γ t).1
  let Y := fun t => (γ t).2
  let P := fun t => (formIII p b d e c (γ t)).1
  let Q := fun t => (formIII p b d e c (γ t)).2
  have hnd (t : ℝ) : formIII p b d e c (γ t) ≠ 0 :=
    havoid (γ t) (hCr ▸ mem_range_self t)
  have hang : ∀ t, X t*Q t-Y t*P t < 0 :=
    formIII_focus_angular_neg hp hd hc hF hΔ hT hper hsol hnd
  have hX (t : ℝ) : HasDerivAt X (P t) t := by
    simpa [X,P] using (hsol t).hasFDerivAt.fst.hasDerivAt
  have hY (t : ℝ) : HasDerivAt Y (Q t) t := by
    simpa [Y,Q] using (hsol t).hasFDerivAt.snd.hasDerivAt
  have hgc : Continuous γ := (show Differentiable ℝ γ from fun t =>
    (hsol t).differentiableAt).continuous
  have hPc : Continuous P := ((formIII_reg.continuous).comp hgc).fst
  have hQc : Continuous Q := ((formIII_reg.continuous).comp hgc).snd
  obtain ⟨R,τ,n,hn,hτ,hRp,hRpos,hxy,hRd⟩ := polar_graph hT hX hY hPc hQc
    (fun t => congrArg Prod.fst (hper t)) (fun t => congrArg Prod.snd (hper t))
    (fun t => by simp [P,hper t]) (fun t => by simp [Q,hper t]) hang
  have hrad t : X (τ t)*P (τ t)+Y (τ t)*Q (τ t) =
      (R t)*(U p b d e t*R t+F c t*(R t)^2) := by
    have hP : P (τ t)=p*X (τ t)+b*Y (τ t)+(Y (τ t))^2 := rfl
    have hQ : Q (τ t)=(d-Y (τ t))*X (τ t)+e*Y (τ t)+c*(Y (τ t))^2 := rfl
    rw [hP,hQ,(hxy t).1,(hxy t).2]
    unfold U F
    ring
  have hang' t : X (τ t)*Q (τ t)-Y (τ t)*P (τ t) =
      (R t)^2*(V p b d e t+G c t*R t) := by
    have hP : P (τ t)=p*X (τ t)+b*Y (τ t)+(Y (τ t))^2 := rfl
    have hQ : Q (τ t)=(d-Y (τ t))*X (τ t)+e*Y (τ t)+c*(Y (τ t))^2 := rfl
    rw [hP,hQ,(hxy t).1,(hxy t).2]
    unfold V G
    ring
  have hden (t : ℝ) : V p b d e t+G c t*R t < 0 := by
    have hh := hang (τ t)
    rw [hang'] at hh
    exact neg_of_mul_neg_right hh (sq_nonneg _)
  refine ⟨R,n,hn,hRp,hRpos,hden,?_,?_⟩
  · intro t
    have hh := hRd t
    rw [hrad,hang',mul_div_cancel_left₀ _ (hRpos t).ne',
      mul_div_cancel_left₀ _ (pow_ne_zero _ (hRpos t).ne')] at hh
    simpa only [div_eq_mul_inv] using hh
  · have hγ t : γ (τ t)=(R t*Real.cos t,R t*Real.sin t) :=
      Prod.ext (hxy t).1 (hxy t).2
    rw [← hCr, ← hτ.range_comp γ]
    congr
    funext t
    exact (hγ t).symm

private theorem formIII_same_orbit {p b d e c : ℝ} {C D : Set Plane}
    (hC : IsPeriodicOrbit (formIII p b d e c) C)
    (hD : IsPeriodicOrbit (formIII p b d e c) D)
    {z : Plane} (hzC : z ∈ C) (hzD : z ∈ D) : C=D := by
  have hcompact := (periodic_compact hC).1.union (periodic_compact hD).1
  obtain ⟨γ,T,hT,hγp,hγ,hγn,hγr⟩ := hC
  obtain ⟨δ,S,hS,hδp,hδ,hδn,hδr⟩ := hD
  obtain ⟨t,ht⟩ := hγr.symm ▸ hzC
  obtain ⟨s,hs⟩ := hδr.symm ▸ hzD
  let X := formIII p b d e c
  have hlip : ∃ K, LipschitzOnWith K X (C ∪ D) := by
    apply LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hcompact
    intro x hx
    obtain ⟨K,N,hN,hK⟩ := (formIII_reg (p:=p) (b:=b) (d:=d) (e:=e) (c:=c)).contDiffAt
      (x := x) |>.exists_lipschitzOnWith
    exact ⟨K,(C∪D)∩N,Filter.inter_mem self_mem_nhdsWithin
      (mem_nhdsWithin_of_mem_nhds hN),hK.mono inter_subset_right⟩
  obtain ⟨K,hK⟩ := hlip
  have he : (fun u => γ (u+t)) = (fun u => δ (u+s)) := by
    apply ODE_solution_unique_univ (v:=fun _ : ℝ => X) (s:=fun _ => C∪D) (t₀:=0)
    · exact fun _ => hK
    · exact fun u => ⟨(hγ (u+t)).comp_add_const u t, Or.inl (hγr ▸ mem_range_self (u+t))⟩
    · exact fun u => ⟨(hδ (u+s)).comp_add_const u s, Or.inr (hδr ▸ mem_range_self (u+s))⟩
    · simpa using ht.trans hs.symm
  rw [← hγr,← hδr]
  have shift (a : ℝ) : Function.Surjective (fun u : ℝ => u+a) :=
    fun y => ⟨y-a, by ring⟩
  rw [← (shift t).range_comp γ,← (shift s).range_comp δ]
  exact congrArg range he

set_option maxHeartbeats 2500000 in
/-- The genuine strict-focus and nonpositive-discriminant branch of Form III has
at most one periodic orbit. No index, winding-number, or minimal-period
assumption is used. -/
theorem formIII_focus_count {p b d e c : ℝ}
    (hp : p < 0) (hd : d < 0) (hc : c^2 < 4)
    (hfocus : (e-p)^2+4*b*d < 0)
    (hΔ : (b-d+p*c)^2-4*(p*e-d*b) ≤ 0) :
    AtMostOne (IsPeriodicOrbit (formIII p b d e c)) := by
  intro C D hC hD
  obtain ⟨R,n,hn,hRp,hRpos,hRD,hR,hrange⟩ := formIII_as_radial hp hd hc hfocus hΔ hC
  obtain ⟨S,m,hm,hSp,hSpos,hSD,hS,hsrange⟩ := formIII_as_radial hp hd hc hfocus hΔ hD
  let T := (n:ℝ)*(m:ℝ)*(2*Real.pi)
  let u := U p b d e
  let v := V p b d e
  let f := F c
  let g := G c
  have hT : 0 < T := by
    exact mul_pos (mul_pos (by exact_mod_cast hn) (by exact_mod_cast hm))
      (mul_pos (by norm_num) Real.pi_pos)
  have hTpi : Real.pi/2 < T := by
    have hn' : (1:ℝ)≤ n := by exact_mod_cast hn
    have hm' : (1:ℝ)≤ m := by exact_mod_cast hm
    have hh := mul_le_mul hn' hm' (by norm_num) (by positivity : (0:ℝ)≤ n)
    dsimp [T]
    nlinarith [mul_le_mul_of_nonneg_right hh (show 0≤2*Real.pi by positivity), Real.pi_pos]
  have hRp' : Function.Periodic R T := by
    convert hRp.nat_mul m using 1 <;> simp only [T] <;> ring
  have hSp' : Function.Periodic S T := by
    convert hSp.nat_mul n using 1 <;> simp only [T] <;> ring
  have hpv₀ : Function.Periodic v (2*Real.pi) := fun t => by
    simp [v,V,Real.cos_add_two_pi,Real.sin_add_two_pi]
  have hpg₀ : Function.Periodic g (2*Real.pi) := fun t => by
    simp [g,G,Real.cos_add_two_pi,Real.sin_add_two_pi]
  have hpv : Function.Periodic v T := by
    convert (hpv₀.nat_mul m).nat_mul n using 1 <;> simp only [T] <;> ring
  have hpg : Function.Periodic g T := by
    convert (hpg₀.nat_mul m).nat_mul n using 1 <;> simp only [T] <;> ring
  have hup t : u (t+Real.pi)=u t := by
    simp only [u,U,Real.cos_add_pi,Real.sin_add_pi]
    ring
  have hvp t : v (t+Real.pi)=v t := by
    simp only [v,V,Real.cos_add_pi,Real.sin_add_pi]
    ring
  have hfp t : f (t+Real.pi) = -f t := by
    simp only [f,F,Real.cos_add_pi,Real.sin_add_pi]
    ring
  have hgp t : g (t+Real.pi) = -g t := by
    simp only [g,G,Real.cos_add_pi,Real.sin_add_pi]
    ring
  have hcv : ContDiff ℝ 1 v := by unfold v V; fun_prop
  have hcg : ContDiff ℝ 1 g := by unfold g G; fun_prop
  have hcu : Continuous u := by unfold u U; fun_prop
  have hcf : Continuous f := by unfold f F; fun_prop
  have hvd t : HasDerivAt v (deriv v t) t :=
    (hcv.differentiable (by norm_num) t).hasDerivAt
  have hgd t : HasDerivAt g (deriv g t) t :=
    (hcg.differentiable (by norm_num) t).hasDerivAt
  have hvds t : deriv v (t+Real.pi)=deriv v t := by
    simpa using shift_deriv hvd (s:=Real.pi) (k:=1) (fun t => by simpa using hvp t) t
  have hgds t : deriv g (t+Real.pi) = -deriv g t := by
    simpa using shift_deriv hgd (s:=Real.pi) (k := -1) (fun t => by simpa using hgp t) t
  have hxy (t : ℝ) : Real.cos t ≠ 0 ∨ Real.sin t ≠ 0 := by
    by_contra! hh
    have he := Real.sin_sq_add_cos_sq t
    simp [hh.1,hh.2] at he
  have hvneg (t : ℝ) : v t < 0 := by
    have hh := quadratic_pos (a:=-d) (b:=p-e) (c:=b)
      (neg_pos.mpr hd) (by nlinarith) (hxy t)
    change _ at hh
    unfold v V
    nlinarith only [hh]
  let K := fun t => (-p)*(Real.cos t)^2+(p*c-b-d)*Real.cos t*Real.sin t+(b*c-e)*(Real.sin t)^2
  let L := fun t => (Real.cos t)^2+(-c)*Real.cos t*Real.sin t+(Real.sin t)^2
  have hK (t : ℝ) : 0 ≤ K t := quadratic_nonneg (neg_pos.mpr hp) (by
    calc
      (p*c-b-d)^2-4*(-p)*(b*c-e) = (b-d+p*c)^2-4*(p*e-d*b) := by ring
      _ ≤ 0 := hΔ)
  have hL (t : ℝ) : 0 < L t := by
    simpa only [L,one_mul] using quadratic_pos (a:=1) (b:=-c) (c:=1)
      (by norm_num) (by nlinarith) (hxy t)
  have hdet t : u t*g t-v t*f t=Real.sin t*K t := by
    calc
      u t*g t-v t*f t = (Real.sin t*K t)*((Real.cos t)^2+(Real.sin t)^2) := by
        unfold u g v f U G V F K
        ring
      _ = _ := by rw [add_comm,Real.sin_sq_add_cos_sq,mul_one]
  have hgform t : g t = -Real.sin t*L t := by unfold g G L; ring
  have hnA t : 0 ≤ (u t*g t-v t*f t)*g t/v t := by
    rw [hdet,hgform]
    apply (div_nonneg_iff).2; right; refine ⟨?_,(hvneg t).le⟩
    have he : (Real.sin t*K t)*(-Real.sin t*L t) =
      -((Real.sin t)^2*K t*L t) := by ring
    rw [he,neg_nonpos]
    exact mul_nonneg (mul_nonneg (sq_nonneg _) (hK t)) (hL t).le
  have hposA : ∃ t ∈ Ioo 0 T, 0 < (u t*g t-v t*f t)*g t/v t := by
    have hKc : Continuous K := by unfold K; fun_prop
    have h0 : 0 < K 0 := by simpa [K] using neg_pos.mpr hp
    obtain ⟨ε,hε,hεK⟩ := Metric.eventually_nhds_iff.mp (hKc.continuousAt.eventually_const_lt h0)
    let a := min (ε/2) (Real.pi/2)
    have ha : 0 < a := lt_min (by linarith) (by positivity)
    have haε : a < ε := (min_le_left ..).trans_lt (by linarith)
    have hapi : a ≤ Real.pi/2 := min_le_right ..
    have hKa : 0 < K a := hεK (by rwa [Real.dist_eq,sub_zero,abs_of_pos ha])
    have hsin := Real.sin_pos_of_pos_of_lt_pi ha (by linarith [Real.pi_pos])
    refine ⟨a,⟨ha,hapi.trans_lt hTpi⟩,?_⟩
    rw [hdet,hgform]
    exact div_pos_of_neg_of_neg
      (mul_neg_of_pos_of_neg (mul_pos hsin hKa)
        (mul_neg_of_neg_of_pos (neg_neg_of_pos hsin) (hL a))) (hvneg a)
  have hEq := cherkas_radial_initial_unique (σ:=Real.pi) hT u f v g (deriv v) (deriv g)
    hvd hgd (fun t => (hvneg t).ne) hpv hpg hup hfp hvp hgp hvds hgds
    hcu hcf hcv.continuous_deriv_one hcg.continuous_deriv_one
    (fun t _ => hnA t) hposA
    R S hRp' hSp' (hRpos 0) (hSpos 0) hRD hSD hR hS
  apply formIII_same_orbit hC hD (z:=(R 0,0))
  · rw [← hrange]
    exact ⟨0,by simp⟩
  · rw [← hsrange]
    exact ⟨0,by simp [hEq]⟩

/-- Coordinate-independent limit-cycle count for the strict focus branch. -/
theorem formIII_focus_limit_count {p b d e c : ℝ}
    (hp : p < 0) (hc : |c| < 2)
    (hfocus : (e-p)^2+4*b*d < 0)
    (hΔ : (b-d+p*c)^2-4*(p*e-d*b) ≤ 0) :
    AtMostOne (IsLimitCycle (formIII p b d e c)) := by
  have hc' : c^2 < 4 := by
    obtain ⟨h₁,h₂⟩ := abs_lt.mp hc
    nlinarith [mul_pos (show 0 < 2+c by linarith) (show 0 < 2-c by linarith)]
  have hd : d ≠ 0 := by
    intro hz
    rw [hz,mul_zero,add_zero] at hfocus
    exact hfocus.not_ge (sq_nonneg _)
  rcases lt_or_gt_of_ne hd with hn|hh
  · intro a b ha hb
    exact formIII_focus_count hp hn hc' hfocus hΔ a b ha.1 hb.1
  · let J : AffineTime (formIII p b d e c) (formIII p (-b) (-d) e (-c)) :=
      {A := (ContinuousLinearEquiv.refl ℝ ℝ).prodCongr (ContinuousLinearEquiv.neg ℝ)
       b := 0
       r := 1
       hr := zero_lt_one
       fieldEq := fun z => by apply Prod.ext <;> (simp [formIII]; try ring)}
    apply J.count_le_one
    have hfocus' : (e-p)^2+4*(-b)*(-d) < 0 := by convert hfocus using 1 <;> ring
    have hΔ' : ((-b)-(-d)+p*(-c))^2-4*(p*e-(-d)*(-b)) ≤ 0 := by
      convert hΔ using 1 <;> ring
    have hc'' : (-c)^2 < 4 := by simpa using hc'
    intro a b ha hb
    exact formIII_focus_count hp (neg_neg_of_pos hh) hc'' hfocus' hΔ' a b ha.1 hb.1

end
end Perko.CGLRE
