import Perko.EdgeCases

namespace Perko.CGLRE
open Set Chart NormalForms
noncomputable section

def Ggeneral (q b d e c σ h z : ℝ) : ℝ :=
  let y := d+σ*h*z
  y*(y^2+(b-d-q*c)*y+(-q*e-d*b))/(σ*h^3*z^2)

theorem deriv_chart_general {q b d e c σ h : ℝ} (hsign : σ = 1 ∨ σ = -1) (hh : h ≠ 0)
    {γ : ℝ → Plane} (sol : Solves (formIII (-q) b d e c) γ) (t : ℝ) (hy : (γ t).2 ≠ d) :
    HasDerivAt (map e c d σ h ∘ γ)
      ((σ*((γ t).2-d)) • lienard (Ggeneral q b d e c σ h) (K d e c q σ h) (map e c d σ h (γ t))) t := by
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
  have hbal : -(y-d)*X.1 + q*X.2 = -y*(y^2+(b-d-q*c)*y+(-q*e-d*b)) := by
    dsimp [X,y,formIII]
    ring
  have hne : y-d ≠ 0 := sub_ne_zero.mpr hy
  convert Dz.prodMk Dv using 1
  · rfl
  · apply Prod.ext
    · change σ*(y-d)*(W/h) = σ*X.2/h
      rw [← hW]; ring
    · change σ*(y-d)*(-Ggeneral q b d e c σ h (σ*(y-d)/h) +
        K d e c q σ h (σ*(y-d)/h)*(W/h)) =
        (-X.1+c*X.2 + (0*(y-d)-d*(e+c*d)*X.2)/(y-d)^2)/h
      have hfirst : X.1 = q*W + y*(y^2+(b-d-q*c)*y+(-q*e-d*b))/(y-d) := by
        field_simp [hne]
        rw [← hW] at hbal
        linear_combination -hbal
      rw [hfirst, ← hW]
      rcases hsign with rfl | rfl <;> unfold Ggeneral K <;>
        field_simp [hh,hne] <;> ring

/-- The normalized field contains a geometric periodic orbit whenever the
original one lies on this side. Holds for either sign of y−d. -/
theorem periodic_image_general {q b d e c σ h : ℝ} (hsign : σ = 1 ∨ σ = -1) (hh : 0 < h)
    {C : Set Plane} (side : ∀ z ∈ C, 0 < σ*(z.2-d)) (hC : IsPeriodicOrbit (formIII (-q) b d e c) C) :
    IsPeriodicOrbit (lienard (Ggeneral q b d e c σ h) (K d e c q σ h)) (map e c d σ h '' C) := by
  let F := lienard (Ggeneral q b d e c σ h) (K d e c q σ h)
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
    simpa only [Y,Function.comp_apply,hratio] using deriv_chart_general hsign hh.ne' sol t hy
  apply TimeChange.positive_periodic_image (ρ := fun p => (h*p.1)⁻¹) _ _ _ hslow
  · exact (continuous_const.mul continuous_fst).continuousOn.inv₀ (fun p hp' => (hp p hp').ne')
  · exact fun p hm => inv_pos.mpr (hp p hm)
  · intro p hm
    change F p = (h*p.1)⁻¹ • (h*p.1) • F p
    rw [inv_smul_smul₀ (hp p hm).ne']



theorem discriminant_neg_no_real_aux_root (q b d e c y : ℝ)
    (hdisc : (b-d-q*c)^2-4*(-q*e-d*b) < 0) :
    0 < y^2+(b-d-q*c)*y+(-q*e-d*b) := by
  nlinarith [sq_nonneg (2*y+(b-d-q*c))]

private theorem rest_nonneg_no_orbit {g β : ℝ → ℝ} {C : Set Plane}
    (hg : ContDiffOn ℝ 1 g (Ioi 0)) (hβ : ContDiffOn ℝ 1 β (Ioi 0))
    (hG : ∀ z > 0, 0 ≤ g z)
    (hpos : ∀ z ∈ C, 0 < z.1) (hC : IsPeriodicOrbit (lienard g β) C) : False := by
  obtain ⟨γ,T,hT,hper,sol,⟨s,hs⟩,rfl⟩ := hC
  let x (t : ℝ) := (γ t).1
  let v (t : ℝ) := (γ t).2
  have dx (t : ℝ) : HasDerivAt x (v t) t := (sol t).fst
  have dv (t : ℝ) : HasDerivAt v (-g (x t)+β (x t)*v t) t := (sol t).snd
  have hcx : Continuous x := continuous_iff_continuousAt.2 fun t => (dx t).continuousAt
  have hc := Function.Periodic.compact_of_continuous (f := x) (c := T)
    (fun t => congrArg Prod.fst (hper t)) hT.ne' hcx
  obtain ⟨_,⟨t₀,rfl⟩,hm⟩ := hc.exists_isMinOn (range_nonempty x) continuousOn_id
  have hmi : ∀ t, x t₀ ≤ x t := fun t => hm (mem_range_self t)
  have hloc : IsLocalMin x t₀ := Filter.Eventually.of_forall hmi
  have hv₀ : v t₀ = 0 := (dx t₀).deriv.symm.trans hloc.deriv_eq_zero
  have hz : 0 < x t₀ := hpos _ (mem_range_self t₀)
  rcases (hG _ hz).eq_or_lt with hzero | hplus
  · have H : g (x t₀)=0 := hzero.symm
    let U : Set Plane := Ioi (0:ℝ) ×ˢ univ
    have hU : IsOpen U := isOpen_Ioi.prod isOpen_univ
    have hQ : ContDiffOn ℝ 1 (fun p : Plane => -g p.1+β p.1*p.2) U :=
      (hg.comp (contDiff_fst.contDiffOn : ContDiffOn ℝ 1 (Prod.fst : Plane → ℝ) U) (fun _ hp => hp.1)).neg.add
        ((hβ.comp (contDiff_fst.contDiffOn : ContDiffOn ℝ 1 (Prod.fst : Plane → ℝ) U) (fun _ hp => hp.1)).mul contDiff_snd.contDiffOn)
    have ht : TuriMath.BendixsonDulac.A.IsNonconstPeriodicSolIn
        (fun p : Plane => p.2) (fun p => -g p.1+β p.1*p.2) U γ :=
      ⟨sol,⟨T,hT,hper⟩,⟨s,0,hs⟩,fun t => ⟨hpos _ (mem_range_self t),trivial⟩⟩
    have hz := TuriMath.BendixsonDulac.const_of_zero hU contDiff_snd.contDiffOn hQ ht (s := t₀)
      (show v t₀=0 ∧ -g (x t₀)+β (x t₀)*v t₀=0 from ⟨hv₀,by simp [hv₀,H]⟩)
    exact hs ((hz s).trans (hz 0).symm)
  · have hdd : HasDerivAt (-v) (g (x t₀)) t₀ := by simpa [hv₀] using (dv t₀).neg
    have hn := (Geometry.derivative_pos_zero_sign (by simp [hv₀] : (-v) t₀ = 0) hdd hplus).1
    obtain ⟨b,hb,hvb⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hn
    change t₀ < b at hb
    have hd : t₀ < (t₀+b)/2 := by linarith
    obtain ⟨c,hc,hsec⟩ := exists_hasDerivAt_eq_slope x (fun t => v t) hd hcx.continuousOn (fun t _ => dx t)
    have hvneg : v c < 0 := by
      simpa using hvb (show c ∈ Ioo t₀ b from ⟨hc.1,by linarith [hc.2]⟩)
    have hnon : 0 ≤ (x ((t₀+b)/2)-x t₀)/(((t₀+b)/2)-t₀) :=
      div_nonneg (sub_nonneg.2 (hmi _)) (sub_nonneg.2 hd.le)
    linarith

theorem pneg_dzero_no_periodic_of_nonneg_rest {q b e c : ℝ}
    (hrest : ∀ y : ℝ, 0 ≤ y^2+(b-q*c)*y-q*e) {C : Set Plane} :
    ¬ IsPeriodicOrbit (formIII (-q) b 0 e c) C := by
  intro hC
  have hσ (σ : ℝ) (hs : σ=1 ∨ σ = -1)
      (side : ∀ z ∈ C, 0 < σ*(z.2-0)) : False := by
    have hi := periodic_image_general hs (h := 1) zero_lt_one side hC
    have Gnonneg (z : ℝ) (hz : 0<z) : 0 ≤ Ggeneral q b 0 e c σ 1 z := by
      have hh : Ggeneral q b 0 e c σ 1 z =
          ((σ*z)^2+(b-q*c)*(σ*z)-q*e)/z := by
        rcases hs with rfl | rfl <;> unfold Ggeneral <;> field_simp <;> ring
      rw [hh]
      exact div_nonneg (hrest _) hz.le
    have hdom : ∀ p ∈ map e c 0 σ 1 '' C, 0 < p.1 := by
      rintro _ ⟨p,hp,rfl⟩
      exact div_pos (side p hp) zero_lt_one
    let g := Ggeneral q b 0 e c σ 1
    let β := K 0 e c q σ 1
    have hGc : ContDiffOn ℝ 1 g (Ioi 0) := by
      intro z hz
      change 0 < z at hz
      rcases hs with rfl|rfl
      · unfold g Ggeneral
        dsimp only
        fun_prop (disch := positivity)
      · unfold g Ggeneral
        dsimp only
        fun_prop (disch := first | positivity | norm_num)
    have hKc : ContDiffOn ℝ 1 β (Ioi 0) := by
      intro z hz
      change 0 < z at hz
      unfold β K
      fun_prop (disch := positivity)
    exact rest_nonneg_no_orbit hGc hKc Gnonneg hdom hi
  rcases formIII_one_side hC with h|h
  · exact hσ (-1) (Or.inr rfl) (fun z hz => by linarith [h z hz])
  · exact hσ 1 (Or.inl rfl) (fun z hz => by linarith [h z hz])


theorem pneg_dpos_cnonneg_no_periodic {q b d e c : ℝ}
    (hq : 0 < q) (hd : 0 < d) (hc : 0 ≤ c)
    (hdisc : (b-d-q*c)^2-4*(-q*e-d*b) ≤ 0) {C : Set Plane} :
    ¬ IsPeriodicOrbit (formIII (-q) b d e c) C := by
  intro hC
  rcases formIII_one_side hC with h | h
  · have hp (z : Plane) (hz : z ∈ C) : 0 < (-1:ℝ)*(z.2-d) := by linarith [h z hz]
    have ha := periodic_image_general (σ := -1) (h := 1) (Or.inr rfl) zero_lt_one hp hC
    let G := Ggeneral q b d e c (-1) 1
    let K' := K d e c q (-1) 1
    have hE : e+c*d ≤ 0 := by
      have h : q*(e+c*d) ≤ 0 := by nlinarith [sq_nonneg (2*d+(b-d-q*c))]
      exact nonpos_of_mul_nonpos_right h hq
    have hh (z : ℝ) (hz : 0<z) : K' z < 0 := by
      have h1 := div_pos hq hz
      have h2 := div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hd.le hE) (sq_nonneg z)
      dsimp [K',K]
      simp only [one_mul,one_pow,neg_mul,neg_div,sub_neg_eq_add]
      linarith
    have hg : ContDiffOn ℝ 1 G (Ioi 0) := by
      intro z hz
      change 0 < z at hz
      change ContDiffWithinAt ℝ 1 (Ggeneral q b d e c (-1) 1) (Ioi 0) z
      unfold Ggeneral
      dsimp only
      fun_prop (disch := first | positivity | norm_num)
    have hK : ContDiffOn ℝ 1 K' (Ioi 0) := by
      intro z hz
      change 0<z at hz
      change ContDiffWithinAt ℝ 1 (K d e c q (-1) 1) (Ioi 0) z
      unfold K
      fun_prop (disch := positivity)
    have hs : ∀ p ∈ map e c d (-1) 1 '' C, p.1 ∈ Ioi (0:ℝ) := by
      rintro _ ⟨p,hp',rfl⟩
      exact div_pos (hp p hp') zero_lt_one
    exact (lemma3_1 (g := G) (β := K') (J := fun _ => 0) isOpen_Ioi (convex_Ioi 0)
      nonempty_Ioi hg hK contDiffOn_const (fun z => K' z.1) (by simp)
      (Or.inr fun z hz => (hh z.1 hz).le)
      (fun V _ hV hVI => by obtain ⟨p,hp⟩ := hV; exact ⟨p,hp,(hh p.1 (hVI p hp)).ne⟩)
      hs ha)
  · have hp (z : Plane) (hz : z ∈ C) : 0 < (1:ℝ)*(z.2-d) := by linarith [h z hz]
    have ha := periodic_image_general (σ := 1) (h := 1) (Or.inl rfl) zero_lt_one hp hC
    let G := Ggeneral q b d e c 1 1
    let K' := K d e c q 1 1
    have hg : ContDiffOn ℝ 1 G (Ioi 0) := by
      intro z hz
      change 0<z at hz
      unfold G Ggeneral
      dsimp only
      fun_prop (disch := positivity)
    have hk : ContDiffOn ℝ 1 K' (Ioi 0) := by
      intro z hz
      change 0<z at hz
      unfold K' K
      fun_prop (disch := positivity)
    apply rest_nonneg_no_orbit hg hk _ _ ha
    · intro z hz
      have hZ : 0 < d+1*1*z := by linarith
      have haux : 0 ≤ (d+1*1*z)^2+(b-d-q*c)*(d+1*1*z)+(-q*e-d*b) := by
        nlinarith [sq_nonneg (2*(d+1*1*z)+(b-d-q*c))]
      exact div_nonneg (mul_nonneg hZ.le haux) (by positivity)
    · rintro _ ⟨p,hp',rfl⟩
      exact div_pos (hp p hp') zero_lt_one

theorem pneg_constrained_no_periodic {q b d e c : ℝ}
    (hq : 0 < q) (hc : 0 ≤ c*d)
    (hdisc : (b-d-q*c)^2-4*(-q*e-d*b) ≤ 0) {C : Set Plane} :
    ¬ IsPeriodicOrbit (formIII (-q) b d e c) C := by
  rcases lt_trichotomy d 0 with hn|rfl|hp
  · intro hC
    let R : AffineTime (formIII (-q) b d e c) (formIII (-q) (-b) (-d) e (-c)) :=
      { A := (ContinuousLinearEquiv.refl ℝ ℝ).prodCongr (ContinuousLinearEquiv.neg ℝ)
        b := 0
        r := 1
        hr := zero_lt_one
        fieldEq := fun z => by apply Prod.ext <;> (simp [formIII]; try ring) }
    apply pneg_dpos_cnonneg_no_periodic (q := q) (b := -b) (d := -d) (e := e) (c := -c)
      hq (neg_pos.2 hn) _ _ (R.periodic_image hC)
    · exact nonneg_of_mul_nonneg_left (by simpa only [neg_mul_neg] using hc) (neg_pos.2 hn)
    · nlinarith only [hdisc]
  · apply pneg_dzero_no_periodic_of_nonneg_rest
    intro y
    nlinarith [sq_nonneg (2*y+(b-q*c))]
  · exact pneg_dpos_cnonneg_no_periodic hq hp (nonneg_of_mul_nonneg_left hc hp) hdisc

theorem pneg_direct_reduction {q b d e c : ℝ}
    (hq : 0 < q)
    (h : 0 ≤ c*d ∧ (b-d-q*c)^2-4*(-q*e-d*b) ≤ 0) {C : Set Plane} :
    ¬ IsPeriodicOrbit (formIII (-q) b d e c) C := by
  exact pneg_constrained_no_periodic hq h.1 h.2

end
end Perko.CGLRE
