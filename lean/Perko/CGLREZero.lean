import Perko.ChartCycles

namespace Perko.CGLRE
open Set NormalForms Chart
noncomputable section

theorem p0_chart_no_orbit_above {d e c : ℝ} (hd : 0 < d)
    {C : Set Plane} (hside : ∀ p ∈ C, d < p.2) :
    ¬ IsPeriodicOrbit (formIII 0 (-d) d e c) C := by
  rintro ⟨γ,T,hT,hper,sol,_,rfl⟩
  let f := fun t => (γ t).1
  have hmono : StrictMono f := by
    apply strictMono_of_deriv_pos
    intro t
    have h : HasDerivAt f ((γ t).2*((γ t).2-d)) t := by
      have h' : HasDerivAt f ((formIII 0 (-d) d e c (γ t)).1) t := (sol t).fst
      convert h' using 1
      simp [formIII]
      ring
    rw [h.deriv]
    have hp := hside (γ t) (mem_range_self t)
    exact mul_pos (hd.trans hp) (sub_pos.2 hp)
  exact (hmono hT).ne' (by simpa [f] using congrArg Prod.fst (hper 0))

theorem p0_chart_count {d e c : ℝ} (hd : 0 < d) (he : e+c*d < 0) :
    AtMostOne (IsLimitCycle (formIII 0 (-d) d e c)) := by
  let f := fun z : ℝ => c-d*(e+c*d)/z^2
  let g := fun z : ℝ => z-d
  let Z := {z : Plane | 0 < z.1}
  have hZ : IsOpen Z := (isOpen_Ioi (a := (0:ℝ))).preimage continuous_fst
  have hL : -d-d-0*c = -(d+d) := by ring
  have hD : -0*e-d*(-d) = d*d := by ring
  have img (C : Set Plane) (hC : IsLimitCycle (formIII 0 (-d) d e c) C) :
      OneRoot.IsLimitCycleIn (OneRoot.damping g f) Z (map e c d (-1) 1 '' C) := by
    have hside : ∀ z ∈ C, z.2 < d :=
      (formIII_one_side hC.1).resolve_right (fun h => p0_chart_no_orbit_above hd h hC.1)
    have hσ (z) (hz : z ∈ C) : 0 < (-1:ℝ)*(z.2-d) := by linarith [hside z hz]
    have C' : IsLimitCycle (lienard (G d d d (-1) 1) (K d e c 0 (-1) 1))
        (map e c d (-1) 1 '' C) :=
      limitCycle_image (Or.inr rfl) zero_lt_one hL hD hσ hC
    have hp : map e c d (-1) 1 '' C ⊆ Z := by
      rintro _ ⟨z,hz,rfl⟩
      exact div_pos (hσ z hz) zero_lt_one
    refine ⟨(OneRoot.cycle_congr_on hZ ?_ hp).1 C',hp⟩
    intro z hz
    have hz' : 0 < z.1 := hz
    have hh : G d d d (-1) 1 z.1 = g z.1 := by
      unfold G g
      field_simp
      ring
    have hh' : K d e c 0 (-1) 1 z.1 = -f z.1 := by
      unfold K f
      ring
    simp [lienard, OneRoot.damping, hh, hh', sub_eq_add_neg, neg_mul]
  have Aneg : d*(e+c*d) < 0 := mul_neg_of_pos_of_neg hd he
  by_cases hc : 0 ≤ c
  · intro C D hC _
    have H := img C hC
    have hgc : ContDiffOn ℝ 1 g (Ioi 0) := contDiff_id.contDiffOn.sub contDiffOn_const
    have hfc : ContDiffOn ℝ 1 f (Ioi 0) :=
      contDiffOn_const.sub (contDiffOn_const.div (contDiff_id.contDiffOn.pow _)
        (fun z hz => pow_ne_zero _ (show 0 < z from hz).ne'))
    have hpos (z : ℝ) (hz : z ∈ Ioi 0) : 0 < f z := by
      unfold f
      exact sub_pos.2 ((div_neg_of_neg_of_pos Aneg (sq_pos_of_pos hz)).trans_le hc)
    exact (OneRoot.positive_damping_no_periodic isOpen_Ioi (convex_Ioi _) nonempty_Ioi hgc hfc hpos
      H.2 H.1.1).elim
  · let k := -c
    have hk : 0 < k := neg_pos.2 (lt_of_not_ge hc)
    let r := Real.sqrt (-(d*(e+c*d))/k)
    have hr₂ : r^2 = -(d*(e+c*d))/k := Real.sq_sqrt (div_nonneg (neg_nonneg.2 Aneg.le) hk.le)
    have hr : 0 < r := Real.sqrt_pos.2 (div_pos (neg_pos.2 Aneg) hk)
    let W := fun z : ℝ => z^2/(k*(z+r))
    let A := fun z : ℝ => k*(z+r)/z^2
    have hAc : ContDiffOn ℝ 1 A (Ioi 0) :=
      (contDiffOn_const.mul (contDiff_id.contDiffOn.add contDiffOn_const)).div
        (contDiff_id.contDiffOn.pow _) (fun z hz => pow_ne_zero _ (show 0 < z from hz).ne')
    have hWc : ContDiffOn ℝ 1 W (Ioi 0) :=
      (contDiff_id.contDiffOn.pow _).div (contDiffOn_const.mul (contDiff_id.contDiffOn.add contDiffOn_const))
        (fun z hz => (mul_pos hk (add_pos (show 0 < z from hz) hr)).ne')
    have hAp (z : ℝ) (hz : 0<z) : 0 < A z :=
      div_pos (mul_pos hk (add_pos hz hr)) (sq_pos_of_pos hz)
    have hWp (z : ℝ) (hz : 0<z) : 0 < W z :=
      div_pos (sq_pos_of_pos hz) (mul_pos hk (add_pos hz hr))
    have hWd (z : ℝ) (hz : 0<z) : 0 < deriv W z := by
      have hd : HasDerivAt W (k*z*(z+2*r)/(k*(z+r))^2) z := by
        have hh := ((hasDerivAt_id z).pow 2).div (((hasDerivAt_id z).add_const r).const_mul k)
          (mul_pos hk (add_pos hz hr)).ne'
        convert hh using 1
        · rfl
        · simp only [id_eq,mul_one,Nat.reduceSub,Nat.cast_ofNat,pow_one,Pi.pow_apply]
          congr 1
          ring
      rw [hd.deriv]
      positivity
    have ht := OneRoot.one_root (z := id) 0 0 r d d (-1) hd (Or.inr rfl) contDiff_id.contDiffOn
      (by intro x hx; simp) (fun y hy => ⟨y,hy,rfl⟩) rfl (fun x hx => hx)
      hAc hAp hWc hWp hWd
    have hU : AtMostOne (OneRoot.IsLimitCycleIn (OneRoot.damping g f) Z) := by
      apply OneRoot.normalize_one_root_count _ _ ht
      · intro z hz
        have hz0 : z ≠ 0 := (show 0 < z from hz).ne'
        have hk0 : k*(z+r) ≠ 0 := (mul_pos hk (add_pos hz hr)).ne'
        dsimp [g,A,W]
        field_simp
      · intro z hz
        have hz0 : z ≠ 0 := (show 0 < z from hz).ne'
        have hrA : k*r^2 = -(d*(e+c*d)) := by rw [hr₂]; field_simp
        dsimp [f,A]
        field_simp
        dsimp [k] at hrA ⊢
        nlinarith only [hrA]
    intro C D hC hD
    exact Set.image_injective.mpr (Chart.inj (by norm_num) one_ne_zero) (hU _ _ (img C hC) (img D hD))

theorem p0_count {d e c : ℝ} (hd : d ≠ 0) (he : e+c*d < 0) :
    AtMostOne (IsLimitCycle (formIII 0 (-d) d e c)) := by
  rcases lt_or_gt_of_ne hd with hn | hp
  · let R : AffineTime (formIII 0 (-d) d e c) (formIII 0 d (-d) e (-c)) :=
      {A := (ContinuousLinearEquiv.refl ℝ ℝ).prodCongr (ContinuousLinearEquiv.neg ℝ)
       b := 0
       r := 1
       hr := zero_lt_one
       fieldEq := fun z => by apply Prod.ext <;> (simp [formIII]; try ring)}
    have h' : e+(-c)*(-d) < 0 := by simpa using he
    apply R.count_le_one
    simpa only [neg_neg] using (p0_chart_count (d := -d) (e := e) (c := -c) (neg_pos.2 hn) h')
  · exact (p0_chart_count hp he)

end
end Perko.CGLRE
