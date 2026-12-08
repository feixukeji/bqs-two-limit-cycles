import Perko.DPRepellingStrip

namespace Perko.NormalForms

open Set
noncomputable section

/-- The closed discriminant boundary is included. At the repeated angular
root, a moving parabolic boundary avoids any linearized hyperbolicity
assumption. -/
theorem formIII_c_lt_two_of_forwardBounded {p b d e c : ℝ}
    (hB : ForwardBounded (formIII p b d e c)) : c < 2 := by
  by_contra! hc
  let L := |d|+|e|
  let C := |p|+|b|+L
  let S := 2*C+3
  let M := S^2
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hSL : L ≤ C := by dsimp [C]; linarith [abs_nonneg p,abs_nonneg b]
  have hSB : |b|≤C := by dsimp [C]; linarith [abs_nonneg p]
  have hS : 3 ≤ S := by dsimp [S]; linarith
  have hCM : C+1 ≤ M := by dsimp [M,S]; nlinarith
  have hM : 1 < M := by dsimp [M]; nlinarith
  let Y₀ := M+4
  let z : Plane := (Y₀/2,Y₀)
  have hY₀ : 4 < Y₀ := by dsimp [Y₀]; linarith
  obtain ⟨⟨γ,h0,hs⟩,hBound⟩ := hB z
  let x (t : ℝ) := (γ t).1
  let y (t : ℝ) := (γ t).2
  let P (x y : ℝ) := p*x+b*y+y^2
  let Q (x y : ℝ) := (d-y)*x+e*y+c*y^2
  let dx (t : ℝ) := P (x t) (y t)
  let dy (t : ℝ) := Q (x t) (y t)
  have hγ : ContinuousOn γ (Ici 0) := fun t ht => (hs t ht).continuousWithinAt
  have hsol (t : ℝ) (ht : 0 < t) : HasDerivAt γ (formIII p b d e c (γ t)) t :=
    (hs t ht.le).hasDerivAt (Ici_mem_nhds ht)
  have hxd (t : ℝ) (ht : 0 < t) : HasDerivAt x (dx t) t := (hsol t ht).fst
  have hyd (t : ℝ) (ht : 0 < t) : HasDerivAt y (dy t) t := (hsol t ht).snd
  have lin {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
      -L*y ≤ d*x+e*y ∧ p*x+b*y ≤ (|p|+|b|)*y := by
    have hy : 0 ≤ y := hx.trans hxy
    have neg_abs (u v : ℝ) (hv : 0 ≤ v) : -(|u| *v) ≤ u*v := by
      rw [← neg_mul]
      exact mul_le_mul_of_nonneg_right (neg_abs_le _) hv
    have pos_abs (u v : ℝ) (hv : 0 ≤ v) : u*v ≤ |u| *v :=
      mul_le_mul_of_nonneg_right (le_abs_self _) hv
    have h1 := (neg_le_neg (mul_le_mul_of_nonneg_left hxy (abs_nonneg d))).trans (neg_abs d x hx)
    have h2 := neg_abs e y hy
    have h3 := (pos_abs p x hx).trans (mul_le_mul_of_nonneg_left hxy (abs_nonneg p))
    have h4 := pos_abs b y hy
    dsimp [L]
    constructor <;> linarith only [h1,h2,h3,h4]
  have qlarge {x y : ℝ} (hy : M ≤ y) (hx : 0 ≤ x) (hxy : x ≤ y) :
      1 ≤ Q x y := by
    have h0y : 0 < y := (by linarith : 0 < M).trans_le hy
    have hl := (lin hx hxy).1
    have hXY := mul_le_mul_of_nonneg_left hxy h0y.le
    have hcY := mul_le_mul_of_nonneg_right hc (sq_nonneg y)
    have hv : 1 ≤ y-L := by linarith
    have he : 1 ≤ y*(y-L) := by
      exact (one_le_mul_of_one_le_of_one_le (by linarith) hv)
    dsimp [Q]
    linarith only [he,hl,hXY,hcY]
  have upper {x y : ℝ} (hy : M ≤ y) (hx : 0 ≤ x) (hxy : x ≤ y)
      (he : (y-x)^2=y) : Q x y-2*(y-x)*(Q x y-P x y) < 0 := by
    let s := y-x
    have hs0 : 0 ≤ s := sub_nonneg.mpr hxy
    have hs : S ≤ s := by
      have hr : S^2 ≤ s^2 := hy.trans_eq he.symm
      by_contra! hh
      nlinarith only [hr,mul_pos (sub_pos.mpr hh) (show 0 < S+s by linarith)]
    have hsp : 0 < s := by linarith
    have hsY : s^2=y := he
    have hy0 : 0 < y := by linarith
    have h2s : 0 < 2*s-1 := by linarith
    have hL' := lin hx hxy
    have hPc : P x y ≤ y^2+(|p|+|b|)*y := by dsimp [P]; linarith [hL'.2]
    have hQc : y^2+y*s-L*y ≤ Q x y := by
      dsimp [Q,s]
      linarith only [hL'.1,mul_le_mul_of_nonneg_right hc (sq_nonneg y)]
    have hh1 := mul_le_mul_of_nonneg_left hPc (show 0 ≤ 2*s by positivity)
    have hh2 := mul_le_mul_of_nonneg_left hQc h2s.le
    have hgap := mul_pos (show 0 < s-1-2*C by dsimp [S] at hs; linarith) hy0
    have heq :
        2*s*(y^2+(|p|+|b|)*y)-(2*s-1)*(y^2+y*s-L*y)
          = -(s-1-2*C)*(s*y)-L*y := by
      dsimp [C]
      linear_combination (-y)*hsY
    have hLnon : 0 ≤ L*y := mul_nonneg hL hy0.le
    have hgap' := mul_pos hgap hsp
    change Q x y-2*s*(Q x y-P x y) < 0
    linarith only [hh1,hh2,heq,hLnon,hgap']
  let f : Fin 4 → ℝ → ℝ := ![fun t => M-y t,fun t => -x t,fun t => x t-y t,
    fun t => y t-(y t-x t)^2]
  let D : Fin 4 → ℝ → ℝ := ![fun t => -dy t,fun t => -dx t,fun t => dx t-dy t,
    fun t => dy t-2*(y t-x t)*(dy t-dx t)]
  have hix : x 0 = Y₀/2 := congrArg Prod.fst h0
  have hiy : y 0 = Y₀ := congrArg Prod.snd h0
  have hstay := dp_forward_barriers (f:=f) (D:=D)
    (fun i => by
      fin_cases i
      · exact continuousOn_const.sub hγ.snd
      · exact hγ.fst.neg
      · exact hγ.fst.sub hγ.snd
      · exact hγ.snd.sub ((hγ.snd.sub hγ.fst).pow 2))
    (fun i t ht => by
      fin_cases i
      · exact (hyd t ht).const_sub M
      · exact (hxd t ht).neg
      · exact (hxd t ht).sub (hyd t ht)
      · have hh := (hyd t ht).sub (((hyd t ht).sub (hxd t ht)).pow 2)
        convert hh using 1
        · rfl
        · change dy t-2*(y t-x t)*(dy t-dx t) =
            dy t-(↑(2:ℕ))*(y t-x t)^(2-1:ℕ)*(dy t-dx t)
          norm_num)
    (fun i => by
      fin_cases i
      · change M-y 0 < 0
        rw [hiy]
        dsimp [Y₀]
        linarith
      · change -x 0 < 0
        rw [hix]
        linarith
      · change x 0-y 0 < 0
        rw [hix,hiy]
        linarith
      · change y 0-(y 0-x 0)^2 < 0
        rw [hix,hiy]
        nlinarith only [mul_pos (show 0 < Y₀ by linarith) (sub_pos.mpr hY₀)])
    (fun t _ all i hi => by
      have hy : M ≤ y t := sub_nonpos.mp (all 0)
      have hx : 0 ≤ x t := neg_nonpos.mp (all 1)
      have hxy : x t ≤ y t := sub_nonpos.mp (all 2)
      have hyS : 0 < y t := by linarith
      fin_cases i
      · exact neg_neg_of_pos (zero_lt_one.trans_le (qlarge hy hx hxy))
      · change -x t=0 at hi
        have hxx : x t=0 := neg_eq_zero.mp hi
        change -P (x t) (y t) < 0
        rw [hxx]
        dsimp [P]
        have hh : 0 < b+y t := by linarith [neg_abs_le b]
        nlinarith only [mul_pos hh hyS]
      · change x t-y t=0 at hi
        have he := all 3
        change y t-(y t-x t)^2 ≤0 at he
        rw [sub_eq_zero.mpr (sub_eq_zero.mp hi).symm,zero_pow (by decide : 2≠0),sub_zero] at he
        exact (hyS.not_ge he).elim
      · change y t-(y t-x t)^2=0 at hi
        exact upper hy hx hxy (sub_eq_zero.mp hi).symm)
  let δ (t : ℝ) : Plane := (y t,x t)
  have hδ : ContinuousOn δ (Ici 0) := hγ.snd.prodMk hγ.fst
  obtain ⟨B,hB⟩ := hBound γ ⟨h0,hs⟩
  apply dp_no_bounded_linear_growth hδ (fun t ht => hyd t ht) zero_lt_one _ ⟨B,?_⟩
  · intro t ht
    exact qlarge (sub_nonpos.mp (hstay t ht.le 0).le)
      (neg_nonpos.mp (hstay t ht.le 1).le) (sub_nonpos.mp (hstay t ht.le 2).le)
  · intro t ht
    simpa [δ,x,y,Prod.norm_def,max_comm] using hB t ht

private theorem formIII_reflect_forwardBounded {p b d e c : ℝ}
    (hB : ForwardBounded (formIII p b d e c)) :
    ForwardBounded (formIII p (-b) (-d) e (-c)) := by
  let J (z : Plane) : Plane := (z.1,-z.2)
  have hJ (z : Plane) : J (J z)=z := by simp [J]
  have hNorm (z : Plane) : ‖J z‖=‖z‖ := by simp [J,Prod.norm_def]
  have inter {p b d e c : ℝ} {z : Plane} {γ : ℝ → Plane}
      (H : ForwardFrom (formIII p b d e c) z γ) :
      ForwardFrom (formIII p (-b) (-d) e (-c)) (J z) (J ∘ γ) := by
    refine ⟨congrArg J H.1,?_⟩
    intro t ht
    have hd := H.2 t ht
    have hx : HasDerivWithinAt (fun t => (γ t).1) (formIII p b d e c (γ t)).1 (Ici 0) t := hd.fst
    have hy : HasDerivWithinAt (fun t => (γ t).2) (formIII p b d e c (γ t)).2 (Ici 0) t := hd.snd
    convert hx.prodMk hy.neg using 1
    · rfl
    · apply Prod.ext <;> dsimp [J,formIII] <;> ring
  intro z
  obtain ⟨⟨γ,hγ⟩,hAll⟩ := hB (J z)
  constructor
  · exact ⟨J ∘ γ,hJ z ▸ inter hγ⟩
  · intro δ hδ
    have hh : ForwardFrom (formIII p b d e c) (J z) (J ∘ δ) := by
      simpa only [neg_neg] using inter hδ
    obtain ⟨R,hR⟩ := hAll _ hh
    exact ⟨R,fun t ht => by simpa only [Function.comp_apply,hNorm] using hR t ht⟩

/-- Bounded Form III implies the strict discriminant guard, including the
double-root endpoints c = ±2. -/
theorem formIII_abs_c_lt_two_of_forwardBounded {p b d e c : ℝ}
    (hB : ForwardBounded (formIII p b d e c)) : |c|<2 := by
  have hh := formIII_c_lt_two_of_forwardBounded hB
  have hm := formIII_c_lt_two_of_forwardBounded (formIII_reflect_forwardBounded hB)
  rw [abs_lt]
  exact ⟨by linarith,hh⟩

/-- Complete necessity direction of Dickson–Perko Lemma 4, once the
field is already in Form III. This is independent of an affine reduction
to Form III or of any general theorem about rays at infinity. -/
theorem formIII_necessary_guards_of_forwardBounded {p b d e c : ℝ}
    (hB : ForwardBounded (formIII p b d e c)) :
    |c| < 2 ∧
      (p < 0 ∨ (p = 0 ∧ d = 0) ∨ (p = 0 ∧ d ≠ 0 ∧ b = -d ∧ e+c*d ≤ 0)) :=
  ⟨formIII_abs_c_lt_two_of_forwardBounded hB,formIII_linear_guard_of_forwardBounded hB⟩

end
end Perko.NormalForms
