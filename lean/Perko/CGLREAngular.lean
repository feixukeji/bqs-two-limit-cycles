import Mathlib
import Perko.NormalForms

namespace Perko.CGLRE
open Set Filter
open scoped Topology

theorem periodic_no_zero_of_pos_derivative {H D : ℝ → ℝ} {T : ℝ}
    (hT : 0 < T) (hP : Function.Periodic H T) (hD : Continuous D)
    (hH : ∀ t, HasDerivAt H (D t) t)
    (hcross : ∀ t, H t = 0 → 0 < D t) :
    ∀ t, H t ≠ 0 := by
  have hc : Continuous H := continuous_iff_continuousAt.mpr (fun x => (hH x).continuousAt)
  have local_inc (x : ℝ) (hx : H x = 0) :
      ∃ e : ℝ, 0 < e ∧ StrictMonoOn H (Ioo (x-e) (x+e)) := by
    have hh := hD.continuousAt.eventually_const_lt (hcross x hx)
    obtain ⟨e,he,hh⟩ := Metric.eventually_nhds_iff.mp hh
    refine ⟨e,he,strictMonoOn_of_deriv_pos (convex_Ioo ..) hc.continuousOn ?_⟩
    intro t ht
    rw [(hH t).deriv]
    apply hh
    rw [Real.dist_eq,abs_lt]
    rw [interior_Ioo] at ht
    constructor <;> linarith [ht.1,ht.2]
  intro a ha
  obtain ⟨e,he,hm⟩ := local_inc a ha
  let δ := min (e/2) (T/3)
  have hδ : 0 < δ := lt_min (by linarith) (by linarith)
  have heδ : δ < e := (min_le_left ..).trans_lt (by linarith)
  have hTδ : δ ≤ T/3 := min_le_right .. 
  have hp : 0 < H (a+δ) := by
    rw [← ha]
    exact hm (by constructor <;> linarith) (by constructor <;> linarith) (by linarith)
  have hn₀ : H (a-δ) < 0 := by
    rw [← ha]
    exact hm (by constructor <;> linarith) (by constructor <;> linarith) (by linarith)
  have hn : H (a+T-δ) < 0 := by
    rw [show a+T-δ=(a-δ)+T by ring,hP]
    exact hn₀
  let K := Icc (a+δ) (a+T-δ) ∩ H ⁻¹' {0}
  have hK : IsCompact K := isCompact_Icc.inter_right (isClosed_singleton.preimage hc)
  have hab : a+δ ≤ a+T-δ := by linarith
  have hne : K.Nonempty := intermediate_value_Icc' hab hc.continuousOn ⟨hn.le,hp.le⟩
  obtain ⟨z,hz,hzmax⟩ := hK.exists_isMaxOn hne continuous_id.continuousOn
  have hz0 : H z = 0 := hz.2
  have hzb : z < a+T-δ := lt_of_le_of_ne hz.1.2 (by intro h; rw [h] at hz0; exact hn.ne hz0)
  obtain ⟨f,hf,hfm⟩ := local_inc z hz0
  let w := z+min (f/2) ((a+T-δ-z)/2)
  have hzw : z < w := by dsimp [w]; have := lt_min (show 0<f/2 by linarith) (show 0<(a+T-δ-z)/2 by linarith); linarith
  have hwf : w < z+f := by dsimp [w]; linarith [min_le_left (f/2) ((a+T-δ-z)/2)]
  have hwb : w ≤ a+T-δ := by dsimp [w]; linarith [min_le_right (f/2) ((a+T-δ-z)/2)]
  have hwpos : 0 < H w := by
    rw [← hz0]
    exact hfm (by constructor <;> linarith) (by constructor <;> linarith) hzw
  obtain ⟨v,hv,hv0⟩ := intermediate_value_Icc' hwb hc.continuousOn ⟨hn.le,hwpos.le⟩
  have hvK : v ∈ K := ⟨⟨by linarith [hz.1.1,hv.1],hv.2⟩,hv0⟩
  exact (hzw.trans_le hv.1).not_ge (hzmax hvK)

open Perko.NormalForms

def formIIIAngular (p b d e c : ℝ) (z : Plane) : ℝ :=
  z.1*(formIII p b d e c z).2-z.2*(formIII p b d e c z).1

/-- The derivative of angular momentum is the divergence times angular
momentum plus the determinant of the homogeneous linear and quadratic fields. -/
theorem formIII_angular_derivative {p b d e c : ℝ} {γ : ℝ → Plane}
    (h : Solves (formIII p b d e c) γ) (t : ℝ) :
    HasDerivAt (fun s => formIIIAngular p b d e c (γ s))
      ((p+e-(γ t).1+2*c*(γ t).2)*formIIIAngular p b d e c (γ t)
        +(γ t).2*(-p*(γ t).1^2+(p*c-b-d)*(γ t).1*(γ t).2+(b*c-e)*(γ t).2^2)) t := by
  let x := fun t => (γ t).1
  let y := fun t => (γ t).2
  have hx : HasDerivAt x (p*x t+b*y t+y t^2) t := by simpa [x,y,formIII] using (h t).hasFDerivAt.fst.hasDerivAt
  have hy : HasDerivAt y ((d-y t)*x t+e*y t+c*y t^2) t := by simpa [x,y,formIII] using (h t).hasFDerivAt.snd.hasDerivAt
  have hP := ((hx.const_mul p).add (hy.const_mul b)).add (hy.pow 2)
  have hQ := ((hy.const_sub d).mul hx).add (hy.const_mul e) |>.add ((hy.pow 2).const_mul c)
  have hh := (hx.mul hQ).sub (hy.mul hP)
  convert hh using 1
  · rfl
  · simp only [formIIIAngular,formIII, Pi.sub_apply, Pi.add_apply, Pi.mul_apply,Pi.pow_apply,x,y]
    ring

theorem quadratic_pos {a b c x y : ℝ} (ha : 0 < a)
    (hD : b^2-4*a*c < 0) (hxy : x ≠ 0 ∨ y ≠ 0) :
    0 < a*x^2+b*x*y+c*y^2 := by
  rcases eq_or_ne y 0 with rfl | hy
  · have hx := hxy.resolve_right (not_not_intro rfl)
    simp only [mul_zero,zero_pow (by decide : 2 ≠ 0),add_zero]
    positivity
  · have h₁ := mul_pos (show 0 < 4*a*c-b^2 by linarith) (sq_pos_of_ne_zero hy)
    by_contra! hn
    have hm := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 4*a by positivity) hn
    nlinarith [sq_nonneg (2*a*x+b*y)]

theorem quadratic_nonneg {a b c x y : ℝ} (ha : 0 < a)
    (hD : b^2-4*a*c ≤ 0) : 0 ≤ a*x^2+b*x*y+c*y^2 := by
  have hm := mul_nonneg (show 0 ≤ 4*a*c-b^2 by linarith) (sq_nonneg y)
  have he : 4*a*(a*x^2+b*x*y+c*y^2) =
      (2*a*x+b*y)^2+(4*a*c-b^2)*y^2 := by ring
  exact nonneg_of_mul_nonneg_right (he.symm ▸ add_nonneg (sq_nonneg _) hm)
    (by positivity : 0 < 4*a)


theorem continuous_nonzero_sign {f : ℝ → ℝ} (hf : Continuous f)
    (hn : ∀ t, f t ≠ 0) : (∀ t, 0 < f t) ∨ (∀ t, f t < 0) := by
  have positive (g : ℝ → ℝ) (hc : Continuous g) (hn : ∀ t, g t ≠ 0)
      (h0 : 0 < g 0) : ∀ t, 0 < g t := by
    intro t
    by_contra! ht
    rcases le_total 0 t with ht'|ht'
    · obtain ⟨v,_,hv⟩ := intermediate_value_Icc' ht' hc.continuousOn ⟨ht,h0.le⟩
      exact hn v hv
    · obtain ⟨v,_,hv⟩ := intermediate_value_Icc ht' hc.continuousOn ⟨ht,h0.le⟩
      exact hn v hv
  rcases lt_or_gt_of_ne (hn 0) with h|h
  · right
    intro t
    exact neg_pos.mp (positive (-f) hf.neg (fun t => neg_ne_zero.mpr (hn t))
      (neg_pos.mpr h) t)
  · exact Or.inl (positive f hf hn h)

def formIIILinearAngular (p b d e : ℝ) (z : Plane) : ℝ :=
  z.1*(d*z.1+e*z.2)-z.2*(p*z.1+b*z.2)

theorem formIII_angular_nonzero_of_linear_angular_nonzero {p b d e c T : ℝ} {γ : ℝ → Plane}
    (hp : p < 0) (hc : c^2 < 4)
    (hΔ : (b-d+p*c)^2-4*(p*e-d*b) ≤ 0)
    (hT : 0 < T) (hP : Function.Periodic γ T)
    (hγ : Solves (formIII p b d e c) γ)
    (havoid : ∀ t, formIII p b d e c (γ t) ≠ 0)
    (hA : ∀ t, formIIILinearAngular p b d e (γ t) ≠ 0) :
    ∀ t, formIIIAngular p b d e c (γ t) ≠ 0 := by
  let A := fun t => formIIILinearAngular p b d e (γ t)
  let H := fun t => formIIIAngular p b d e c (γ t)
  let D := fun t => (p+e-(γ t).1+2*c*(γ t).2)*formIIIAngular p b d e c (γ t)
        +(γ t).2*(-p*(γ t).1^2+(p*c-b-d)*(γ t).1*(γ t).2+(b*c-e)*(γ t).2^2)
  have hcg : Continuous γ := (show Differentiable ℝ γ from fun t =>
    (hγ t).differentiableAt).continuous
  have hAc : Continuous A := by unfold A formIIILinearAngular; fun_prop
  have hD : Continuous D := by unfold D formIIIAngular formIII; fun_prop
  have hH t : HasDerivAt H (D t) t := formIII_angular_derivative hγ t
  have hHP : Function.Periodic H T := fun t => by simp [H,hP t]
  have hcross (t : ℝ) (ht : H t = 0) : ∃ k > 0, D t=A t*k := by
    let x := (γ t).1
    let y := (γ t).2
    have ht' : formIIIAngular p b d e c (γ t)=0 := ht
    have hxy : x ≠ 0 ∨ y ≠ 0 := by
      by_contra! hh
      have hz : γ t = 0 := Prod.ext hh.1 hh.2
      exact havoid t (by simp [hz,formIII])
    have hquad : 0 < x^2+(-c)*x*y+y^2 := by
      simpa only [one_mul] using quadratic_pos (a:=1) (b:=-c) (c:=1)
        (by norm_num) (by nlinarith) hxy
    have hy : A t = y*(x^2+(-c)*x*y+y^2) := by
      have heq : H t = A t-y*(x^2+(-c)*x*y+y^2) := by
        simp only [H,A,formIIIAngular,formIIILinearAngular,formIII,x,y]
        ring
      linarith
    let K := (-p)*x^2+(p*c-b-d)*x*y+(b*c-e)*y^2
    have hKn : 0 ≤ K := quadratic_nonneg (neg_pos.mpr hp) (by
      calc
        (p*c-b-d)^2-4*(-p)*(b*c-e) = (b-d+p*c)^2-4*(p*e-d*b) := by ring
        _ ≤ 0 := hΔ)
    have hdet : 0 < K := by
      apply lt_of_le_of_ne hKn
      intro hK
      let LX := p*x+b*y
      let LY := d*x+e*y
      let PX := (formIII p b d e c (γ t)).1
      let PY := (formIII p b d e c (γ t)).2
      have hL : x*LY-y*LX ≠ 0 := hA t
      have hH' : x*PY-y*PX=0 := ht'
      have hD' : LX*PY-LY*PX=0 := by
        have he : LX*PY-LY*PX=y*K := by
          unfold LX LY PX PY K
          simp only [formIII,x,y]
          ring
        rw [he,← hK,mul_zero]
      have hPx : PX*(x*LY-y*LX)=0 := by linear_combination LX*hH'-x*hD'
      have hPy : PY*(x*LY-y*LX)=0 := by linear_combination LY*hH'-y*hD'
      exact havoid t (Prod.ext ((mul_eq_zero.mp hPx).resolve_right hL)
        ((mul_eq_zero.mp hPy).resolve_right hL))
    refine ⟨K/(x^2+(-c)*x*y+y^2),div_pos hdet hquad,?_⟩
    change (p+e-x+2*c*y)*formIIIAngular p b d e c (γ t)+y*K =
      A t*(K/(x^2+(-c)*x*y+y^2))
    rw [ht',mul_zero,zero_add,hy]
    rw [mul_assoc, ← mul_div_assoc, mul_div_cancel_left₀ _ hquad.ne']
  rcases continuous_nonzero_sign hAc hA with hpos|hneg
  · exact periodic_no_zero_of_pos_derivative hT hHP hD hH (fun t ht => by
      obtain ⟨k,hk,he⟩ := hcross t ht
      exact he ▸ mul_pos (hpos t) hk)
  · intro t ht
    have hnp : Function.Periodic (-H) T := fun s => congrArg Neg.neg (hHP s)
    exact periodic_no_zero_of_pos_derivative hT hnp hD.neg (fun s => (hH s).neg)
      (fun s hz => by
        obtain ⟨k,hk,he⟩ := hcross s (neg_eq_zero.mp hz)
        exact neg_pos.mpr (he ▸ mul_neg_of_neg_of_pos (hneg s) hk))
      t (neg_eq_zero.mpr ht)

/-- For a strict clockwise focus, angular velocity never vanishes on a cycle. -/
theorem formIII_focus_angular_nonzero {p b d e c T : ℝ} {γ : ℝ → Plane}
    (hp : p < 0) (hd : d < 0) (hc : c^2 < 4)
    (hF : (e-p)^2+4*b*d < 0)
    (hΔ : (b-d+p*c)^2-4*(p*e-d*b) ≤ 0)
    (hT : 0 < T) (hP : Function.Periodic γ T)
    (hγ : Solves (formIII p b d e c) γ)
    (havoid : ∀ t, formIII p b d e c (γ t) ≠ 0) :
    ∀ t, formIIIAngular p b d e c (γ t) ≠ 0 := by
  apply formIII_angular_nonzero_of_linear_angular_nonzero hp hc hΔ hT hP hγ havoid
  intro t
  let x := (γ t).1
  let y := (γ t).2
  have hxy : x ≠ 0 ∨ y ≠ 0 := by
    by_contra! hh
    have hz : γ t = 0 := Prod.ext hh.1 hh.2
    exact havoid t (by simp [hz,formIII])
  have hlin : 0 < (-d)*x^2+(p-e)*x*y+b*y^2 :=
    quadratic_pos (neg_pos.mpr hd) (by nlinarith) hxy
  have hEq : formIIILinearAngular p b d e (γ t) =
      -((-d)*x^2+(p-e)*x*y+b*y^2) := by unfold formIIILinearAngular x y; ring
  rw [hEq]
  exact neg_ne_zero.mpr hlin.ne'

theorem formIII_focus_angular_neg {p b d e c T : ℝ} {γ : ℝ → Plane}
    (hp : p < 0) (hd : d < 0) (hc : c^2 < 4)
    (hF : (e-p)^2+4*b*d < 0)
    (hΔ : (b-d+p*c)^2-4*(p*e-d*b) ≤ 0)
    (hT : 0 < T) (hP : Function.Periodic γ T)
    (hγ : Solves (formIII p b d e c) γ)
    (havoid : ∀ t, formIII p b d e c (γ t) ≠ 0) :
    ∀ t, formIIIAngular p b d e c (γ t) < 0 := by
  have hn (t : ℝ) : γ t ≠ 0 := fun h => havoid t (by simp [h,formIII])
  let H := fun t => formIIIAngular p b d e c (γ t)
  have hH := formIII_focus_angular_nonzero hp hd hc hF hΔ hT hP hγ havoid
  have hcont : Continuous H := continuous_iff_continuousAt.mpr
    (fun t => (formIII_angular_derivative hγ t).continuousAt)
  intro a
  by_contra! ha
  have ha' : 0 < H a := lt_of_le_of_ne ha (hH a).symm
  have hpos (t : ℝ) : 0 < H t := by
    by_contra! ht
    rcases le_total a t with h | h
    · obtain ⟨z,_,hz⟩ := intermediate_value_Icc' h hcont.continuousOn ⟨ht,ha'.le⟩
      exact hH z hz
    · obtain ⟨z,_,hz⟩ := intermediate_value_Icc h hcont.continuousOn ⟨ht,ha'.le⟩
      exact hH z hz
  have hy (t : ℝ) : (γ t).2 < 0 := by
    let x := (γ t).1
    let y := (γ t).2
    have hxy : x ≠ 0 ∨ y ≠ 0 := by
      by_contra! hh
      exact hn t (Prod.ext hh.1 hh.2)
    have hlin : 0 < (-d)*x^2+(p-e)*x*y+b*y^2 :=
      quadratic_pos (neg_pos.mpr hd) (by nlinarith) hxy
    have hquad : 0 < x^2+(-c)*x*y+y^2 := by
      simpa only [one_mul] using quadratic_pos (a:=1) (b:=-c) (c:=1)
        (by norm_num) (by nlinarith) hxy
    have heq : H t = -((-d)*x^2+(p-e)*x*y+b*y^2)-y*(x^2+(-c)*x*y+y^2) := by
      simp only [H,formIIIAngular,formIII,x,y]
      ring
    change y < 0
    by_contra! hy
    linarith [hpos t,mul_nonneg hy hquad.le]
  let W := fun t => (γ t).1/(γ t).2
  have hW (t : ℝ) : HasDerivAt W (-H t/(γ t).2^2) t := by
    have hX : HasDerivAt (fun t => (γ t).1) (formIII p b d e c (γ t)).1 t := by
      simpa using (hγ t).hasFDerivAt.fst.hasDerivAt
    have hY : HasDerivAt (fun t => (γ t).2) (formIII p b d e c (γ t)).2 t := by
      simpa using (hγ t).hasFDerivAt.snd.hasDerivAt
    convert hX.div hY (hy t).ne using 1
    unfold H formIIIAngular
    ring
  have hanti : StrictAntiOn W (Icc 0 T) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc ..)
      (fun t _ => (hW t).continuousAt.continuousWithinAt)
    intro t _
    rw [(hW t).deriv]
    exact div_neg_of_neg_of_pos (neg_neg_of_pos (hpos t)) (sq_pos_of_ne_zero (hy t).ne)
  have hf := hanti (show (0:ℝ) ∈ Icc 0 T from ⟨le_rfl,hT.le⟩)
    (show T ∈ Icc 0 T from ⟨hT.le,le_rfl⟩) hT
  have he : γ T = γ 0 := by simpa using hP 0
  exact (ne_of_lt hf) (by simp [W,he])

end Perko.CGLRE
