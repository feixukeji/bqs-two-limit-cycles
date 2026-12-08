import Perko.DPFormIIINecessary

namespace Perko.NormalForms

open Set
noncomputable section

/-- A finite collection of strictly inward inequalities, together with
one coordinate whose speed is bounded below by a positive constant,
excludes forward boundedness. -/
theorem dp_progress_excludes_forwardBounded {ι : Type*} [Finite ι] {X : Field}
    (f D : ι → Plane → ℝ) (vertical : Bool) {k : ℝ} (hk : 0<k)
    (hc : ∀ i, Continuous (f i))
    (hd : ∀ i {γ : ℝ → Plane} {t : ℝ}, HasDerivAt γ (X (γ t)) t →
      HasDerivAt (fun s => f i (γ s)) (D i (γ t)) t)
    {z : Plane} (hz : ∀ i, f i z<0)
    (hin : ∀ w, (∀ i, f i w≤0) → ∀ i, f i w=0 → D i w<0)
    (hprog : ∀ w, (∀ i, f i w≤0) → k≤ if vertical then (X w).2 else (X w).1) :
    ¬ForwardBounded X := by
  intro hB
  obtain ⟨⟨γ,h0,hsol⟩,hbound⟩ := hB z
  have hC : ContinuousOn γ (Ici 0) := fun t ht => (hsol t ht).continuousWithinAt
  have hS (t : ℝ) (ht : 0<t) : HasDerivAt γ (X (γ t)) t :=
    (hsol t ht.le).hasDerivAt (Ici_mem_nhds ht)
  have hstay := dp_forward_barriers (f:=fun i t => f i (γ t)) (D:=fun i t => D i (γ t))
    (fun i => (hc i).comp_continuousOn hC) (fun i t ht => hd i (hS t ht))
    (fun i => by rw [h0]; exact hz i) (fun t _ => hin (γ t))
  have hG (t : ℝ) (ht : 0<t) : k≤ if vertical then (X (γ t)).2 else (X (γ t)).1 :=
    hprog (γ t) (fun i => (hstay t ht.le i).le)
  obtain ⟨R,hR⟩ := hbound γ ⟨h0,hsol⟩
  cases vertical
  · apply dp_no_bounded_linear_growth hC (fun t ht => (hS t ht).fst) hk _ ⟨R,hR⟩
    simpa using hG
  · let δ (t : ℝ) : Plane := ((γ t).2,(γ t).1)
    have hδ : ContinuousOn δ (Ici 0) := hC.snd.prodMk hC.fst
    apply dp_no_bounded_linear_growth hδ (fun t ht => (hS t ht).snd) hk _ ⟨R,?_⟩
    · simpa using hG
    · intro t ht
      simpa only [δ,Prod.norm_def,max_comm] using hR t ht

/-- Reflection preserves forward boundedness when it conjugates two
fields. This uses the solution quantifier directly. -/
theorem dp_forwardBounded_reflectY {X Y : Field}
    (h : ∀ z, ((X z).1,-(X z).2) = Y (z.1,-z.2))
    (hB : ForwardBounded X) : ForwardBounded Y := by
  let J (z : Plane) : Plane := (z.1,-z.2)
  have hJ (z : Plane) : J (J z)=z := by simp [J]
  have hNorm (z : Plane) : ‖J z‖=‖z‖ := by simp [J,Prod.norm_def]
  have h₂ (z : Plane) : J (Y z)=X (J z) := by
    have he : J (X (J z))=Y (J (J z)) := h (J z)
    rw [hJ] at he
    rw [←he,hJ]
  have map {U V : Field} (hmap : ∀ z, J (U z)=V (J z)) {z : Plane} {γ : ℝ → Plane}
      (H : ForwardFrom U z γ) : ForwardFrom V (J z) (J ∘ γ) := by
    refine ⟨congrArg J H.1,?_⟩
    intro t ht
    have hd := H.2 t ht
    have hx : HasDerivWithinAt (fun t => (γ t).1) (U (γ t)).1 (Ici 0) t := hd.fst
    have hy : HasDerivWithinAt (fun t => (γ t).2) (U (γ t)).2 (Ici 0) t := hd.snd
    change HasDerivWithinAt (J ∘ γ) (V (J (γ t))) (Ici 0) t
    rw [← hmap]
    exact hx.prodMk hy.neg
  intro z
  obtain ⟨⟨γ,hγ⟩,hAll⟩ := hB (J z)
  constructor
  · exact ⟨J ∘ γ,hJ z ▸ map h hγ⟩
  · intro δ hδ
    obtain ⟨R,hR⟩ := hAll _ (map h₂ hδ)
    exact ⟨R,fun t ht => by simpa only [Function.comp_apply,hNorm] using hR t ht⟩

/-- A diagonally bounded strip, with both walls inward, gives forward
escape of the progressing coordinate. -/
theorem dp_wedge_excludes_forwardBounded {X : Field} (vertical : Bool) {m k : ℝ}
    (hprog : ∀ z, m ≤ (if vertical then z.2 else z.1) →
      k*(if vertical then z.2 else z.1) ≤ (if vertical then z.1 else z.2) →
      1 ≤ (if vertical then (X z).2 else (X z).1))
    (hin : ∀ z, m ≤ (if vertical then z.2 else z.1) →
      k*(if vertical then z.2 else z.1) = (if vertical then z.1 else z.2) →
      k*(if vertical then (X z).2 else (X z).1) < (if vertical then (X z).1 else (X z).2)) :
    ¬ ForwardBounded X := by
  let r (z : Plane) := if vertical then z.2 else z.1
  let u (z : Plane) := if vertical then z.1 else z.2
  let f : Fin 2 → Plane → ℝ := ![fun z => m-r z,fun z => k*r z-u z]
  let D : Fin 2 → Plane → ℝ := ![fun z => -r (X z),fun z => k*r (X z)-u (X z)]
  let z : Plane := if vertical then (k*(m+1)+1,m+1) else (m+1,k*(m+1)+1)
  have hr : r z=m+1 := by cases vertical <;> simp [r,z]
  have hu : u z=k*(m+1)+1 := by cases vertical <;> simp [u,z]
  have hc1 : Continuous r := by cases vertical <;> simp [r] <;> fun_prop
  have hc2 : Continuous u := by cases vertical <;> simp [u] <;> fun_prop
  apply dp_progress_excludes_forwardBounded f D vertical zero_lt_one
    (fun i => by
      fin_cases i
      · exact continuous_const.sub hc1
      · exact (hc1.const_mul k).sub hc2)
    (fun i γ t H => by
      have hd1 : HasDerivAt (fun s => r (γ s)) (r (X (γ t))) t := by
        cases vertical
        · exact H.fst
        · exact H.snd
      have hd2 : HasDerivAt (fun s => u (γ s)) (u (X (γ t))) t := by
        cases vertical
        · exact H.snd
        · exact H.fst
      fin_cases i
      · exact hd1.const_sub m
      · exact (hd1.const_mul k).sub hd2)
    (z:=z) ?_ ?_ ?_
  · intro i
    fin_cases i
    · change m-r z < 0
      rw [hr]
      linarith
    · change k*r z-u z < 0
      rw [hr,hu]
      linarith
  · intro w hw i hi
    have h1 : m≤r w := sub_nonpos.mp (hw 0)
    have h2 : k*r w≤u w := sub_nonpos.mp (hw 1)
    fin_cases i
    · exact neg_neg_of_pos (zero_lt_one.trans_le (hprog w h1 h2))
    · exact sub_neg.mpr (hin w h1 (sub_eq_zero.mp hi))
  · intro w hw
    exact hprog w (sub_nonpos.mp (hw 0)) (sub_nonpos.mp (hw 1))

/-- A scalar equation on the genuine forward domain has the ordinary
exponential solution; no extension to negative time is assumed. -/
theorem dp_scalar_forward_exp {f : ℝ → ℝ} {a : ℝ}
    (hc : ContinuousOn f (Ici 0)) (hd : ∀ t>0, HasDerivAt f (a*f t) t) :
    ∀ t≥0, f t=f 0*Real.exp (a*t) := by
  let g (t : ℝ) := f t*Real.exp (-a*t)
  have hGc : ContinuousOn g (Ici 0) :=
    hc.mul (by fun_prop)
  have hGd (t : ℝ) (ht : 0<t) : HasDerivAt g 0 t := by
    have hE : HasDerivAt (fun t : ℝ => Real.exp (-a*t)) (Real.exp (-a*t)*(-a)) t := by
      simpa using (((hasDerivAt_id t).const_mul (-a)).exp)
    convert (hd t ht).mul hE using 1
    ring
  have hG (t : ℝ) (ht : 0≤t) : g t=g 0 := by
    have hD : DifferentiableOn ℝ g (interior (Ici 0)) := by
      intro t ht
      rw [interior_Ici] at ht
      exact (hGd t ht).differentiableAt.differentiableWithinAt
    have hzero : ∀ t∈interior (Ici 0), deriv g t=0 := by
      intro t ht
      rw [interior_Ici] at ht
      exact (hGd t ht).deriv
    have hm := monotoneOn_of_deriv_nonneg (convex_Ici _) hGc hD
      (fun t ht => (hzero t ht).symm.le)
    have ha := antitoneOn_of_deriv_nonpos (convex_Ici _) hGc hD
      (fun t ht => (hzero t ht).le)
    exact (ha (by simp) ht ht).antisymm (hm (by simp) ht ht)
  intro t ht
  have he := hG t ht
  dsimp [g] at he
  rw [mul_zero,Real.exp_zero,mul_one,neg_mul,Real.exp_neg] at he
  have hh := (eq_div_iff (inv_ne_zero (Real.exp_pos (a*t)).ne')).2 he
  simpa only [div_inv_eq_mul] using hh

end
end Perko.NormalForms
