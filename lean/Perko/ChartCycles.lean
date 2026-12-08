import Perko.Interior
import Perko.OneRoot

namespace Perko.Chart

open Set NormalForms
noncomputable section

def invMap (e c d σ h : ℝ) (p : Plane) : Plane :=
  let y := d+σ*h*p.1
  (e+c*(d+y)+d*(e+c*d)/(y-d)-h*p.2,y)

theorem invMap_left {e c d σ h : ℝ} (hs : σ = 1 ∨ σ = -1) (hh : h ≠ 0) (p : Plane) :
    invMap e c d σ h (map e c d σ h p) = p := by
  have hy : d+σ*h*(map e c d σ h p).1 = p.2 := by
    rcases hs with rfl | rfl <;> dsimp [map] <;> field_simp <;> ring
  apply Prod.ext
  · dsimp only [invMap]
    rw [hy]
    have hv : h*(map e c d σ h p).2 = speed e c d p := by
      dsimp [map]
      field_simp
    rw [hv]
    unfold speed
    ring
  · exact hy

theorem invMap_right {e c d σ h : ℝ} (hs : σ = 1 ∨ σ = -1) (hh : h ≠ 0) (p : Plane) :
    map e c d σ h (invMap e c d σ h p) = p := by
  apply Prod.ext
  · rcases hs with rfl | rfl <;> dsimp [map,invMap] <;> field_simp <;> ring
  · dsimp [map,invMap,speed]
    apply (div_eq_iff hh).2
    ring

theorem inverse_continuousOn (e c d σ h : ℝ) (hs : σ = 1 ∨ σ = -1) (hh : 0 < h) :
    ContinuousOn (invMap e c d σ h) {p | 0 < p.1} := by
  have hy (p : Plane) (hp : p ∈ {p : Plane | 0 < p.1}) :
      d+σ*h*p.1-d ≠ 0 := by
    change 0 < p.1 at hp
    rcases hs with rfl | rfl <;>
      have h := mul_pos hh hp <;> nlinarith
  have hY : Continuous (fun p : Plane => d+σ*h*p.1) := by fun_prop
  have hA : ContinuousOn (fun p : Plane => d*(e+c*d)/(d+σ*h*p.1-d)) {p | 0 < p.1} :=
    continuousOn_const.div₀ (hY.sub continuous_const).continuousOn hy
  unfold invMap
  exact (((continuous_const.add (continuous_const.mul (continuous_const.add hY))).continuousOn.add hA).sub
    (continuous_const.mul continuous_snd).continuousOn).prodMk hY.continuousOn

theorem maps_positive {e c d σ h : ℝ} (hs : σ = 1 ∨ σ = -1) (hh : 0 < h)
    {p : Plane} (hp : 0 < p.1) : 0 < σ*((invMap e c d σ h p).2-d) := by
  change 0 < σ*(d+σ*h*p.1-d)
  rcases hs with rfl | rfl <;>
    have h := mul_pos hh hp <;> nlinarith

/-- Inverse chain rule in the original clock. -/
theorem deriv_inv_chart {q b d e c S B σ h : ℝ} (hs : σ = 1 ∨ σ = -1) (hh : 0 < h)
    (hL : b-d-q*c = -(S+B)) (hD : -q*e-d*b = S*B)
    {γ : ℝ → Plane}
    (sol : Solves (fun p => (h*p.1) • lienard (G d S B σ h) (K d e c q σ h) p) γ)
    (t : ℝ) (hp : 0 < (γ t).1) :
    HasDerivAt (invMap e c d σ h ∘ γ)
      (formIII (-q) b d e c (invMap e c d σ h (γ t))) t := by
  let z := (γ t).1
  let v := (γ t).2
  let y := d+σ*h*z
  let A := d*(e+c*d)
  let P := invMap e c d σ h (γ t)
  let F := formIII (-q) b d e c P
  have hz : z ≠ 0 := hp.ne'
  have hy : y-d ≠ 0 := by
    dsimp [y,z]
    rcases hs with rfl | rfl <;>
      have h' := mul_pos hh hp <;> nlinarith
  have hyder : HasDerivAt (fun t => d+σ*h*(γ t).1) (σ*h*(h*z*v)) t := by
    have hzder : HasDerivAt (fun t => (γ t).1) (h*z*v) t := (sol t).fst
    exact (hzder.const_mul (σ*h)).const_add d
  have hvder : HasDerivAt (fun t => (γ t).2)
      (h*z*(-G d S B σ h z + K d e c q σ h z*v)) t := (sol t).snd
  have hW : speed e c d P = h*v := by
    dsimp [P,invMap,speed,z,v]
    ring
  have hF2 : F.2 = (y-d)*(h*v) := by
    have h := speed_identity (q := q) (b := b) (e := e) (c := c) P (sub_ne_zero.mp hy)
    change (y-d)*speed e c d P = F.2 at h
    rw [hW] at h
    exact h.symm
  have hbal : -(y-d)*F.1+q*F.2 = -y*(y-S)*(y-B) :=
    cubic_balance hL hD
  have hF1 : F.1 = q*(h*v)+y*(y-S)*(y-B)/(y-d) := by
    field_simp
    rw [hF2] at hbal
    linear_combination -hbal
  have dx := (((hyder.const_add d).const_mul c).const_add e).add
    ((hasDerivAt_const t A).div (hyder.sub_const d) hy)
  have DX := dx.sub (hvder.const_mul h)
  convert DX.prodMk hyder using 1
  · rfl
  · apply Prod.ext
    · change F.1 = c*(σ*h*(h*z*v)) +
        (0*(y-d)-A*(σ*h*(h*z*v)))/(y-d)^2 -
        h*(h*z*(-G d S B σ h z+K d e c q σ h z*v))
      rw [hF1]
      unfold G K
      dsimp [y,A]
      rcases hs with rfl | rfl <;> field_simp [hh.ne',hz] <;> ring
    · change F.2 = σ*h*(h*z*v)
      rw [hF2]
      dsimp [y]
      ring

theorem periodic_preimage {q b d e c S B σ h : ℝ} (hs : σ = 1 ∨ σ = -1) (hh : 0 < h)
    (hL : b-d-q*c = -(S+B)) (hD : -q*e-d*b = S*B)
    {C : Set Plane} (side : ∀ z ∈ C, 0 < z.1)
    (hC : IsPeriodicOrbit (lienard (G d S B σ h) (K d e c q σ h)) C) :
    IsPeriodicOrbit (formIII (-q) b d e c) (invMap e c d σ h '' C) := by
  let F := lienard (G d S B σ h) (K d e c q σ h)
  have hslow : IsPeriodicOrbit (fun p => (h*p.1) • F p) C :=
    TimeChange.positive_periodic_image (ρ := fun p => h*p.1)
      (continuous_const.mul continuous_fst).continuousOn
      (fun p hp => mul_pos hh (side p hp)) (fun _ _ => rfl) hC
  obtain ⟨γ,T,hT,hper,hsol,⟨s,hs'⟩,rfl⟩ := hslow
  refine ⟨invMap e c d σ h ∘ γ,T,hT,fun t => congrArg (invMap e c d σ h) (hper t),
    fun t => deriv_inv_chart hs hh hL hD hsol t (side _ ⟨t,rfl⟩),⟨s,?_⟩,Set.range_comp _ _⟩
  intro he
  apply hs'
  exact (Function.LeftInverse.injective (invMap_right hs hh.ne')) he

/-- The half-plane chart preserves isolation as well as geometric periodicity.
Its inverse is continuous throughout the open positive-coordinate strip, and
the periodic clock is available in both directions. -/
theorem limitCycle_image {q b d e c S B σ h : ℝ} (hs : σ = 1 ∨ σ = -1) (hh : 0 < h)
    (hL : b-d-q*c = -(S+B)) (hD : -q*e-d*b = S*B)
    {C : Set Plane} (side : ∀ z ∈ C, 0 < σ*(z.2-d))
    (hC : IsLimitCycle (formIII (-q) b d e c) C) :
    IsLimitCycle (lienard (G d S B σ h) (K d e c q σ h)) (map e c d σ h '' C) := by
  obtain ⟨hC,U,hU,hCU,hIso⟩ := hC
  let V : Set Plane := {p | 0 < p.1}
  let W := V ∩ (invMap e c d σ h) ⁻¹' U
  have hV : IsOpen V := (isOpen_Ioi (a := (0:ℝ))).preimage continuous_fst
  have hW : IsOpen W := (inverse_continuousOn e c d σ h hs hh).isOpen_inter_preimage hV hU
  refine ⟨periodic_image hs hh hL hD side hC,W,hW,?_,?_⟩
  · rintro _ ⟨z,hz,rfl⟩
    refine ⟨div_pos (side _ hz) hh,?_⟩
    simpa only [mem_preimage, invMap_left hs hh.ne'] using hCU hz
  · intro D hDper hDW
    have hDorig := periodic_preimage hs hh hL hD (fun z hz => (hDW hz).1) hDper
    have hsub : invMap e c d σ h '' D ⊆ U := by
      rintro _ ⟨z,hz,rfl⟩
      exact (hDW hz).2
    have he := hIso _ hDorig hsub
    rw [← he, ← Set.image_comp]
    have hid : map e c d σ h ∘ invMap e c d σ h = id := funext (invMap_right hs hh.ne')
    rw [hid, Set.image_id]

theorem interior_cycle_image {q b d e c S B σ ℓ h r : ℝ} (row : Row d S B σ ℓ h r)
    (hq : 0 < q) (hℓ : 0 < ℓ) (hℓh : ℓ < h) (hr : 0 < r) (hk : 0 ≤ σ*c)
    (hL : b-d-q*c = -(S+B)) (hD : -q*e-d*b = S*B)
    {C : Set Plane} (hC : IsLimitCycle (formIII (-q) b d e c) C) :
    OneRoot.IsLimitCycleIn
      (OneRoot.damping (OneRoot.normalizedG (ℓ/h) (r/h))
        (fun z => -(((σ*c)*z^2-(q/h)*z+(-σ*d*(e+c*d)/h^2))/z^2)))
      {z | ℓ/h < z.1} (map e c d σ h '' C) := by
  have hσ := row.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)
  have hh := hℓ.trans hℓh
  have hneg := @opposite_empty q b d e c S B σ h hσ hh hq hk (row_w row hq hℓ hh hr hL hD) hL hD C
  have hside : (∀ z ∈ C, 0 < σ*(z.2-d)) ∨ (∀ z ∈ C, 0 < (-σ)*(z.2-d)) := by
    rcases formIII_one_side hC.1 with H|H <;> rcases hσ with hp|hp <;> rw [hp]
    · right; intro p hp; linarith [H p hp]
    · left; intro p hp; linarith [H p hp]
    · left; intro p hp; linarith [H p hp]
    · right; intro p hp; linarith [H p hp]
  have hg := limitCycle_image hσ hh hL hD (hside.resolve_right (fun t => hneg t hC.1)) hC
  obtain ⟨_,hstrip⟩ := interior_image row hq hℓ hℓh hr hk hL hD hC.1
  have hopen : IsOpen {z : Plane | ℓ/h < z.1} := isOpen_Ioi.preimage continuous_fst
  refine ⟨(OneRoot.cycle_congr_on hopen ?_ hstrip).1 hg,hstrip⟩
  intro z hz
  have hpos : 0 < z.1 := (div_pos hℓ hh).trans (show ℓ/h < z.1 from hz)
  rw [row_force row hh]
  simp [lienard, OneRoot.damping, normalRest, OneRoot.normalizedG,
    sub_eq_add_neg, neg_mul, row_gain d e c q σ h z.1 hh hpos]

theorem case3_original {q b d e c S B σ ℓ h r η ξ : ℝ} (row : Row d S B σ ℓ h r)
    (hq : 0 < q) (hℓ : 0 < ℓ) (hℓh : ℓ < h) (hr : 0 < r) (hk : 0 < σ*c)
    (hL : b-d-q*c = -(S+B)) (hD : -q*e-d*b = S*B) (hη : η ≤ ℓ/h)
    (hfac : ∀ z : ℝ, (σ*c)*z^2-(q/h)*z+(-σ*d*(e+c*d)/h^2) = (σ*c)*(z-η)*(z-ξ)) :
    AtMostOne (IsLimitCycle (formIII (-q) b d e c)) := by
  intro A B' hA hB
  have hh := hℓ.trans hℓh
  have hs := row.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)
  have hs' : σ ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
  apply Set.image_injective.mpr (inj (e := e) (c := c) (d := d) hs' hh.ne')
  have ha := interior_cycle_image row hq hℓ hℓh hr hk.le hL hD hA
  have hb := interior_cycle_image row hq hℓ hℓh hr hk.le hL hD hB
  exact OneRoot.case3_normalized (ℓ/h) (r/h) (σ*c) η ξ (div_pos hℓ hh)
    ((div_lt_one hh).2 hℓh) (div_pos hr hh) hk hη _ _
    (by simpa only [hfac] using ha) (by simpa only [hfac] using hb)

theorem case7_original {q b d e c S B σ ℓ h r : ℝ} (row : Row d S B σ ℓ h r)
    (hq : 0 < q) (hℓ : 0 < ℓ) (hℓh : ℓ < h) (hr : 0 < r) (hk : σ*c = 0)
    (hL : b-d-q*c = -(S+B)) (hD : -q*e-d*b = S*B) :
    AtMostOne (IsLimitCycle (formIII (-q) b d e c)) := by
  intro A B' hA hB
  have hh := hℓ.trans hℓh
  have hs := row.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)
  have hs' : σ ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
  apply Set.image_injective.mpr (inj (e := e) (c := c) (d := d) hs' hh.ne')
  have ha := interior_cycle_image row hq hℓ hℓh hr (le_of_eq hk.symm) hL hD hA
  have hb := interior_cycle_image row hq hℓ hℓh hr (le_of_eq hk.symm) hL hD hB
  have hf : (fun z : ℝ => -(((σ*c)*z^2-(q/h)*z+(-σ*d*(e+c*d)/h^2))/z^2)) =
      (fun z : ℝ => ((q/h)*z-(-σ*d*(e+c*d)/h^2))/z^2) := by
    funext z
    rw [hk,← neg_div]
    congr 1
    ring
  exact OneRoot.case7_normalized (ℓ/h) (r/h) (q/h) (-σ*d*(e+c*d)/h^2) (div_pos hℓ hh)
    ((div_lt_one hh).2 hℓh) (div_pos hr hh) (div_pos hq hh) _ _
    (by simpa only [hf] using ha) (by simpa only [hf] using hb)

end
end Perko.Chart
