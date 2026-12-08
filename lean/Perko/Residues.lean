import Mathlib

/-! Rational energy slopes in §6 of Sun–Li–Xia. Here x is the fractional
linear coordinate; z is the original coordinate of (6.1). -/

namespace Perko.Residues

noncomputable section

def theta (s j : ℝ) := (1 - s) / (1 + j)
def zOf (s j x : ℝ) := (s + j*x) / (1-x)
def g (s j z : ℝ) := (z-1)*(z-s)*(z+j)/z^2
def damping (k η ξ z : ℝ) := k*(z-η)*(z-ξ)/z^2

def residueA (s j k η ξ : ℝ) := k*(1-η)*(1-ξ)/((1-s)*(1+j))
def residueB (s j k η ξ : ℝ) := k*(η-s)*(ξ-s)/((1-s)*(s+j))
def residueC (s j k η ξ : ℝ) := k*(j+η)*(j+ξ)/((1+j)*(s+j))

def Rz (s j A B C z : ℝ) := A/(z-1) - B/(z-s) + C/(z+j)

def Rx (s j θ A B C x : ℝ) :=
  A*(1-x)/((1+j)*(x-θ)) - B*(1-x)/((s+j)*x) + C*(1-x)/(s+j)

def slopeX (s j θ A B C x : ℝ) :=
  (B/x^2 - C - A*((s+j)/(1+j))^2/(x-θ)^2)/(s+j)

def energyX (s j θ x : ℝ) :=
  (1+j)*(s+j)^3*(x-θ)*x/((1-x)^3*(s+j*x)^2)

def omega (s j θ x : ℝ) :=
  (x+θ)*(1-x)^3*(s+j*x)^2/((1+j)*(s+j)^4*x^3)

def omegaRate (s j θ x : ℝ) :=
  3/(1-x) + 2*s/(x*(s+j*x)) + θ/(x*(x+θ))

def Tv (θ ρ C δ x : ℝ) := C+δ/(x^2-θ^2) + ρ*x^2/((x-θ)^3*(x+θ))

def TvRate (θ ρ δ x : ℝ) :=
  2*x*δ/(x^2-θ^2)^2 + 2*x*ρ*(x^2+x*θ+θ^2)/((x-θ)^4*(x+θ)^2)

def Qv (s j θ ρ C δ x : ℝ) := omega s j θ x * Tv θ ρ C δ x

theorem theta_pos {s j : ℝ} (hs : s < 1) (hj : 0 < j) : 0 < theta s j :=
  div_pos (by linarith) (by linarith)

theorem residue_pos {s j k η ξ : ℝ}
    (hs : 0 < s) (hj : 0 < j) (hk : 0 < k) (hη : s < η) (hξ : η < ξ)
    (h1 : ξ < 1) :
    0 < residueA s j k η ξ ∧ 0 < residueB s j k η ξ ∧ 0 < residueC s j k η ξ := by
  have h01 : 0 < 1-s := sub_pos.mpr (hη.trans (hξ.trans h1))
  have hη1 : 0 < 1-η := sub_pos.mpr (hξ.trans h1)
  have hξ1 : 0 < 1-ξ := sub_pos.mpr h1
  have hηs : 0 < η-s := sub_pos.mpr hη
  have hξs : 0 < ξ-s := sub_pos.mpr (hη.trans hξ)
  have hηp : 0 < η := hs.trans hη
  have hξp : 0 < ξ := hηp.trans hξ
  unfold residueA residueB residueC
  exact ⟨by positivity, by positivity, by positivity⟩

theorem residues_eq {s j k η ξ z : ℝ}
    (hs : s ≠ 1) (hj : 1+j ≠ 0) (hsj : s+j ≠ 0)
    (hz : z ≠ 0) (hz1 : z-1 ≠ 0) (hzs : z-s ≠ 0) (hzj : z+j ≠ 0) :
    damping k η ξ z / g s j z =
      Rz s j (residueA s j k η ξ) (residueB s j k η ξ) (residueC s j k η ξ) z := by
  have hs1 : 1-s ≠ 0 := sub_ne_zero.mpr (Ne.symm hs)
  unfold damping g Rz residueA residueB residueC
  field_simp [hs1, hj, hsj, hz, hz1, hzs, hzj]
  ring

theorem hasDerivAt_zOf {s j x : ℝ} (h1x : 1-x ≠ 0) :
    HasDerivAt (zOf s j) ((s+j)/(1-x)^2) x := by
  unfold zOf
  have h0 : HasDerivAt (fun u : ℝ => s+j*u) j x := by
    simpa using ((hasDerivAt_id x).const_mul j).const_add s
  have h1 : HasDerivAt (fun u : ℝ => 1-u) (-1) x := by
    simpa using (hasDerivAt_id x).const_sub 1
  convert h0.div h1 h1x using 1
  ring

theorem Rx_comp_zOf {s j A B C x : ℝ} (h1x : 1-x ≠ 0) (h0x : x ≠ 0)
    (hxθ : x-theta s j ≠ 0) (h1j : 1+j ≠ 0) (hsj : s+j ≠ 0) :
    Rz s j A B C (zOf s j x) = Rx s j (theta s j) A B C x := by
  have hz1 : zOf s j x - 1 = (1+j)*(x-theta s j)/(1-x) := by
    unfold zOf theta
    field_simp [h1x, h1j]
    ring
  have hzs : zOf s j x - s = (s+j)*x/(1-x) := by
    unfold zOf
    field_simp [h1x]
    ring
  have hzj : zOf s j x + j = (s+j)/(1-x) := by
    unfold zOf
    field_simp [h1x]
    ring
  unfold Rz Rx
  rw [hz1, hzs, hzj]
  field_simp [h1x, h0x, hxθ, h1j, hsj]

theorem energyX_eq {s j x : ℝ} (h1x : 1-x ≠ 0) (h1j : 1+j ≠ 0)
    (hsjx : s+j*x ≠ 0) :
    g s j (zOf s j x) * ((s+j)/(1-x)^2) = energyX s j (theta s j) x := by
  unfold g zOf energyX theta
  field_simp [h1x, h1j, hsjx]
  ring

theorem hasDerivAt_Rx {s j A B C x : ℝ}
    (h0x : x ≠ 0) (hxθ : x-theta s j ≠ 0) (h1j : 1+j ≠ 0) (hsj : s+j ≠ 0) :
    HasDerivAt (Rx s j (theta s j) A B C) (slopeX s j (theta s j) A B C x) x := by
  have h1 : HasDerivAt (fun u : ℝ => 1-u) (-1) x := by
    simpa using (hasDerivAt_id x).const_sub 1
  have hθ : HasDerivAt (fun u : ℝ => u-theta s j) 1 x := by
    simpa using (hasDerivAt_id x).sub_const (theta s j)
  have hA := (h1.const_mul A).div (hθ.const_mul (1+j)) (mul_ne_zero h1j hxθ)
  have hB := (h1.const_mul B).div ((hasDerivAt_id x).const_mul (s+j)) (mul_ne_zero hsj h0x)
  have hC := (h1.const_mul C).div_const (s+j)
  have ht : (1+j)*(1-theta s j) = s+j := by
    unfold theta
    field_simp [h1j]
    ring
  have ht' : (1+j)*(theta s j-1) = -(s+j) := by linarith
  have h := (hA.sub hB).add hC
  unfold Rx
  convert h using 1
  · rfl
  · simp only [id_eq]
    unfold slopeX
    field_simp [h0x, hxθ, h1j, hsj]
    unfold theta
    field_simp [h1j]
    ring

theorem Qv_factor {s j θ A B C x : ℝ}
    (hx : x ≠ 0) (h1x : 1-x ≠ 0) (hxθ : x-θ ≠ 0) (hxθ' : x+θ ≠ 0)
    (h1j : 1+j ≠ 0) (hsj : s+j ≠ 0) (_hsjx : s+j*x ≠ 0) :
    -slopeX s j θ A B C x / energyX s j θ x =
      Qv s j θ (A*((s+j)/(1+j))^2) C (C*θ^2-B) x := by
  have hsq : x^2-θ^2 = (x-θ)*(x+θ) := by ring
  unfold slopeX energyX Qv omega Tv
  rw [hsq]
  field_simp [hx, h1x, hxθ, hxθ', h1j, hsj, _hsjx]
  ring

theorem hasDerivAt_Tv {θ ρ C δ x : ℝ} (hm : x-θ ≠ 0) (hp : x+θ ≠ 0) :
    HasDerivAt (Tv θ ρ C δ) (-TvRate θ ρ δ x) x := by
  have hsq : x^2-θ^2 = (x-θ)*(x+θ) := by ring
  have hsq0 : x^2-θ^2 ≠ 0 := hsq ▸ mul_ne_zero hm hp
  have hx := hasDerivAt_id x
  have hL := (hasDerivAt_const x δ).div ((hx.pow 2).sub_const (θ^2)) hsq0
  have hR := ((hx.pow 2).const_mul ρ).div (((hx.sub_const θ).pow 3).mul (hx.add_const θ))
    (by change (x-θ)^3*(x+θ) ≠ 0
        exact mul_ne_zero (pow_ne_zero _ hm) hp)
  unfold Tv
  convert ((hL.const_add C).add hR) using 1
  · rfl
  · simp only [Pi.pow_apply, Pi.mul_apply, id_eq]
    unfold TvRate
    rw [hsq]
    field_simp [hm, hp]
    ring

theorem hasDerivAt_omega {s j θ x : ℝ} (hx : x ≠ 0) (h1x : 1-x ≠ 0)
    (hp : x+θ ≠ 0) (h1j : 1+j ≠ 0) (hsj : s+j ≠ 0) (hsjx : s+j*x ≠ 0) :
    HasDerivAt (omega s j θ) (-omega s j θ x * omegaRate s j θ x) x := by
  have hi := hasDerivAt_id x
  have h1 := hi.const_sub 1
  have hs := (hi.const_mul j).const_add s
  have hN := (((hi.add_const θ).mul (h1.pow 3)).mul (hs.pow 2))
  have hD := (hi.pow 3).const_mul ((1+j)*(s+j)^4)
  have hd0 : (1+j)*(s+j)^4*x^3 ≠ 0 :=
    mul_ne_zero (mul_ne_zero h1j (pow_ne_zero _ hsj)) (pow_ne_zero _ hx)
  unfold omega
  convert hN.div hD hd0 using 1
  · rfl
  · simp only [Pi.pow_apply, Pi.mul_apply, id_eq]
    unfold omegaRate
    have hrev : x*j+s ≠ 0 := by simpa only [add_comm, mul_comm] using hsjx
    have hrev' : j*x+s ≠ 0 := by simpa only [add_comm] using hsjx
    field_simp [hx, h1x, hp, h1j, hsj, hsjx, hrev, hrev']
    ring_nf
    field_simp [hrev]
    ring

theorem hasDerivAt_Qv {s j θ ρ C δ x : ℝ} (hx : 0 < x) (h1x : x < 1)
    (hθ : 0 < θ) (hs : 0 < s) (hj : 0 < j) (hxθ : x ≠ θ) :
    HasDerivAt (Qv s j θ ρ C δ)
      ((-omega s j θ x * omegaRate s j θ x) * Tv θ ρ C δ x +
        omega s j θ x * (-TvRate θ ρ δ x)) x := by
  have h1x' : 1-x ≠ 0 := by positivity
  have hp : x+θ ≠ 0 := by positivity
  have h1j : 1+j ≠ 0 := by positivity
  have hsj : s+j ≠ 0 := by positivity
  have hsjx : s+j*x ≠ 0 := by positivity
  exact (hasDerivAt_omega hx.ne' h1x' hp h1j hsj hsjx).mul
    (hasDerivAt_Tv (sub_ne_zero.mpr hxθ) hp)

theorem energyX_sign {s j θ x : ℝ} (hs : 0 < s) (hj : 0 < j)
    (hx : 0 < x) (h1x : x < 1) :
    (θ < x → 0 < energyX s j θ x) ∧ (x < θ → energyX s j θ x < 0) := by
  unfold energyX
  constructor
  · intro h
    positivity
  · intro h
    have hd : 0 < (1-x)^3*(s+j*x)^2 := by positivity
    have hp : 0 < (1+j)*(s+j)^3 := by positivity
    exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos
      (mul_neg_of_pos_of_neg hp (sub_neg.mpr h)) hx) hd

theorem Tv_positive {θ ρ C δ x : ℝ} (hθ : 0 < θ) (hr : θ < x)
    (hρ : 0 < ρ) (hC : 0 < C) (hd : 0 < δ) :
    0 < Tv θ ρ C δ x := by
  have hx : 0 < x := hθ.trans hr
  have hsq : 0 < x^2-θ^2 := by nlinarith [mul_pos (sub_pos.mpr hr) (add_pos hx hθ)]
  unfold Tv
  positivity

theorem Qv_positive {s j θ ρ C δ x : ℝ}
    (hs : 0 < s) (hj : 0 < j) (hθ : 0 < θ) (hr : θ < x) (h1x : x < 1)
    (hρ : 0 < ρ) (hC : 0 < C) (hd : 0 < δ) :
    0 < Qv s j θ ρ C δ x := by
  have hx : 0 < x := hθ.trans hr
  unfold Qv
  exact mul_pos (by unfold omega; positivity) (Tv_positive hθ hr hρ hC hd)

theorem deriv_Qv_negative {s j θ ρ C δ x : ℝ}
    (hs : 0 < s) (hj : 0 < j) (hθ : 0 < θ) (hx : 0 < x) (h1x : x < 1)
    (hxθ : x ≠ θ) (hρ : 0 < ρ) (hd : 0 < δ) (hQ : 0 ≤ Qv s j θ ρ C δ x) :
    deriv (Qv s j θ ρ C δ) x < 0 := by
  have hω : 0 < omega s j θ x := by unfold omega; positivity
  have hωR : 0 < omegaRate s j θ x := by unfold omegaRate; positivity
  have ht : 0 ≤ Tv θ ρ C δ x := nonneg_of_mul_nonneg_right hQ hω
  have hn : x-θ ≠ 0 := sub_ne_zero.mpr hxθ
  have hn2 : x^2-θ^2 ≠ 0 := by
    rw [show x^2-θ^2 = (x-θ)*(x+θ) by ring]
    exact mul_ne_zero hn (by positivity)
  have htr : 0 < TvRate θ ρ δ x := by
    unfold TvRate
    positivity
  rw [(hasDerivAt_Qv hx h1x hθ hs hj hxθ).deriv]
  exact add_neg_of_nonpos_of_neg (mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hω.le) hωR.le) ht)
    (mul_neg_of_pos_of_neg hω (neg_neg_of_pos htr))

theorem hasDerivAt_energy_composition {V : ℝ → ℝ} {s j x : ℝ}
    (hV : HasDerivAt V (g s j (zOf s j x)) (zOf s j x))
    (h1x : 1-x ≠ 0) (h1j : 1+j ≠ 0) (hsjx : s+j*x ≠ 0) :
    HasDerivAt (fun u => V (zOf s j u)) (energyX s j (theta s j) x) x := by
  rw [← energyX_eq h1x h1j hsjx]
  exact hV.comp x (hasDerivAt_zOf h1x)

/-- The continuous local inverse of the potential, expressed in fractional
linear coordinates. The two signs of its derivative are recorded separately. -/
theorem hasDerivAt_branch {V X : ℝ → ℝ} {s j h : ℝ}
    (hs : 0 < s) (hj : 0 < j) (hx : 0 < X h) (h1x : X h < 1)
    (hxθ : X h ≠ theta s j)
    (hV : HasDerivAt V (g s j (zOf s j (X h))) (zOf s j (X h)))
    (hX : ContinuousAt X h)
    (hInv : ∀ᶠ u in nhds h, V (zOf s j (X u)) = u) :
    HasDerivAt X (energyX s j (theta s j) (X h))⁻¹ h := by
  have hE := hasDerivAt_energy_composition hV
    (by positivity) (by positivity) (by positivity)
  have e := energyX_sign (θ := theta s j) hs hj hx h1x
  have hE0 : energyX s j (theta s j) (X h) ≠ 0 := by
    rcases lt_or_gt_of_ne hxθ with hl | hr
    · exact (e.2 hl).ne
    · exact (e.1 hr).ne'
  exact HasDerivAt.of_local_left_inverse hX hE hE0 hInv

theorem hasDerivAt_minus_Rx_along_branch {X : ℝ → ℝ} {s j A B C h : ℝ}
    (hs : 0 < s) (hj : 0 < j) (hx : 0 < X h) (h1x : X h < 1)
    (hθ : 0 < theta s j) (hxθ : X h ≠ theta s j)
    (hX : HasDerivAt X (energyX s j (theta s j) (X h))⁻¹ h) :
    HasDerivAt (fun u => -Rx s j (theta s j) A B C (X u))
      (Qv s j (theta s j) (A*((s+j)/(1+j))^2) C (C*(theta s j)^2-B) (X h)) h := by
  rw [← Qv_factor hx.ne' (by positivity) (sub_ne_zero.mpr hxθ)
    (by positivity) (by positivity) (by positivity) (by positivity)]
  rw [div_eq_mul_inv]
  exact (hasDerivAt_Rx hx.ne' (sub_ne_zero.mpr hxθ) (by positivity) (by positivity)).neg.comp h hX

/-- For a primitive of the actual damping, the slope of the negative
profile in potential coordinates is the negative rational residue function. -/
theorem hasDerivAt_actual_profile {V F X : ℝ → ℝ} {s j k η ξ h : ℝ}
    (hs : 0 < s) (hs1 : s < 1) (hj : 0 < j) (hx : 0 < X h) (h1x : X h < 1)
    (hxθ : X h ≠ theta s j)
    (hV : HasDerivAt V (g s j (zOf s j (X h))) (zOf s j (X h)))
    (hF : HasDerivAt F (damping k η ξ (zOf s j (X h))) (zOf s j (X h)))
    (hX : ContinuousAt X h)
    (hInv : ∀ᶠ u in nhds h, V (zOf s j (X u)) = u) :
    HasDerivAt (fun u => -F (zOf s j (X u)))
      (-Rx s j (theta s j) (residueA s j k η ξ) (residueB s j k η ξ)
        (residueC s j k η ξ) (X h)) h := by
  let x := X h
  let z := zOf s j x
  have h1x0 : 1-x ≠ 0 := by dsimp [x]; positivity
  have hsj : s+j ≠ 0 := by positivity
  have hz : z ≠ 0 := by dsimp [z, zOf, x]; positivity
  have hE : energyX s j (theta s j) x ≠ 0 := by
    have e := energyX_sign (θ := theta s j) hs hj hx h1x
    rcases lt_or_gt_of_ne hxθ with hl | hr
    · exact (e.2 hl).ne
    · exact (e.1 hr).ne'
  have heq := energyX_eq (s := s) (j := j) (x := x)
    h1x0 (by positivity) (by dsimp [x]; positivity)
  have hg : g s j z ≠ 0 := by
    intro hb
    rw [hb, zero_mul] at heq
    exact hE heq.symm
  have hz1 : z-1 ≠ 0 := by
    intro e
    exact hg (by simp [g, e])
  have hzs : z-s ≠ 0 := by
    intro e
    exact hg (by simp [g, e])
  have hzj : z+j ≠ 0 := by
    intro e
    exact hg (by simp [g, e])
  have hRx := Rx_comp_zOf (A := residueA s j k η ξ)
    (B := residueB s j k η ξ) (C := residueC s j k η ξ)
    h1x0 hx.ne' (sub_ne_zero.mpr hxθ) (by positivity) hsj
  have hres := residues_eq (k := k) (η := η) (ξ := ξ)
    hs1.ne (by positivity) hsj hz hz1 hzs hzj
  have hder := (hF.neg.comp x (hasDerivAt_zOf h1x0)).comp h
    (hasDerivAt_branch hs hj hx h1x hxθ hV hX hInv)
  rw [← hRx, ← hres]
  convert hder using 1
  · rfl
  · change - (damping k η ξ z / g s j z) =
      -damping k η ξ z * ((s+j)/(1-x)^2) * (energyX s j (theta s j) x)⁻¹
    rw [← heq, div_eq_mul_inv]
    field_simp [hg, hsj, h1x0]
    change -damping k η ξ z = -(damping k η ξ z * g s j z / g s j z)
    field_simp [hg]

/-- The signs required by Proposition 6.4, stated on an actual local
inverse of the potential. The derivative on the left is with respect to h. -/
theorem branch_curvature_signs {V X : ℝ → ℝ} {s j k η ξ h : ℝ}
    (hs : 0 < s) (hj : 0 < j) (hk : 0 < k) (hη : s < η)
    (hξ : η < ξ) (h1 : ξ < 1)
    (hδ : residueB s j k η ξ < residueC s j k η ξ * (theta s j)^2)
    (hx : 0 < X h) (h1x : X h < 1) (hxθ : X h ≠ theta s j)
    (hV : HasDerivAt V (g s j (zOf s j (X h))) (zOf s j (X h)))
    (hX : ContinuousAt X h)
    (hInv : ∀ᶠ u in nhds h, V (zOf s j (X u)) = u) :
    let Q := Qv s j (theta s j) ((residueA s j k η ξ)*((s+j)/(1+j))^2)
      (residueC s j k η ξ) ((residueC s j k η ξ)*(theta s j)^2-(residueB s j k η ξ))
    (theta s j < X h → 0 < Q (X h) ∧ deriv (Q ∘ X) h < 0) ∧
    (X h < theta s j → 0 ≤ Q (X h) → 0 < deriv (Q ∘ X) h) := by
  intro Q
  have hθ : 0 < theta s j := theta_pos (hη.trans (hξ.trans h1)) hj
  have ⟨hA, _, hC⟩ := residue_pos hs hj hk hη hξ h1
  have hρ : 0 < residueA s j k η ξ * ((s+j)/(1+j))^2 := by positivity
  have hδp : 0 < residueC s j k η ξ * (theta s j)^2 - residueB s j k η ξ := sub_pos.mpr hδ
  have hd := (hasDerivAt_Qv (ρ := residueA s j k η ξ * ((s+j)/(1+j))^2)
    (C := residueC s j k η ξ)
    (δ := residueC s j k η ξ * (theta s j)^2 - residueB s j k η ξ)
    hx h1x hθ hs hj hxθ)
  have hd' : HasDerivAt Q (deriv Q (X h)) (X h) := by
    rw [hd.deriv]
    exact hd
  have hcomp := hd'.comp h (hasDerivAt_branch hs hj hx h1x hxθ hV hX hInv)
  have hsign := energyX_sign (θ := theta s j) hs hj hx h1x
  have hcompEq : deriv (Q ∘ X) h = deriv Q (X h) * (energyX s j (theta s j) (X h))⁻¹ :=
    hcomp.deriv
  have hneg (hQ : 0 ≤ Q (X h)) : deriv Q (X h) < 0 :=
    deriv_Qv_negative hs hj hθ hx h1x hxθ hρ hδp hQ
  constructor
  · intro hr
    have hP : 0 < Q (X h) := Qv_positive hs hj hθ hr h1x hρ hC hδp
    exact ⟨hP, hcompEq ▸ mul_neg_of_neg_of_pos (hneg hP.le) (inv_pos.mpr (hsign.1 hr))⟩
  · intro hl hQ
    rw [hcompEq]
    exact mul_pos_of_neg_of_neg (hneg hQ) (inv_lt_zero.mpr (hsign.2 hl))

theorem theta_lt_one {s j : ℝ} (hs : 0 < s) (hj : 0 < j) : theta s j < 1 := by
  unfold theta
  rw [div_lt_iff₀ (show 0 < 1+j by positivity)]
  linarith

theorem omega_strictAntiOn {s j θ : ℝ} (hs : 0 < s) (hj : 0 < j) (hθ : 0 < θ) :
    StrictAntiOn (omega s j θ) (Set.Ioo 0 1) := by
  have hd (x : ℝ) (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
      HasDerivAt (omega s j θ) (-omega s j θ x * omegaRate s j θ x) x := by
    have hp := hx.1
    have hm := hx.2
    exact hasDerivAt_omega hp.ne' (by positivity) (by positivity) (by positivity)
      (by positivity) (by positivity)
  refine strictAntiOn_of_deriv_neg (convex_Ioo 0 1)
    (fun x hx => (hd x hx).continuousAt.continuousWithinAt) ?_
  intro x hx
  rw [interior_Ioo] at hx
  have hp := hx.1
  have hm := hx.2
  rw [(hd x hx).deriv]
  exact mul_neg_of_neg_of_pos
    (neg_neg_of_pos (show 0 < omega s j θ x by unfold omega; positivity))
    (show 0 < omegaRate s j θ x by unfold omegaRate; positivity)

/-- The fixed-curvature comparison in §6.2 for B at or above the threshold. -/
theorem W1_fixed_curvature_positive {s j A B C x : ℝ}
    (hs : 0 < s) (hs1 : s < 1) (hj : 0 < j) (hA : A ≤ 0) (hC : 0 < C)
    (hB : C*(theta s j)^2 ≤ B) (hx : 0 < x) (h1x : x < 1)
    (hxθ : x ≠ theta s j) :
    0 < slopeX s j (theta s j) A B C x +
      C*omega s j (theta s j) (theta s j) * energyX s j (theta s j) x := by
  let θ := theta s j
  have hθ : 0 < θ := theta_pos hs1 hj
  have hθ1 : θ < 1 := theta_lt_one hs hj
  have hE := energyX_sign (θ := θ) hs hj hx h1x
  have hE0 : energyX s j θ x ≠ 0 := by
    rcases lt_or_gt_of_ne hxθ with hl | hr
    · exact (hE.2 hl).ne
    · exact (hE.1 hr).ne'
  have hQ := Qv_factor (s := s) (j := j) (θ := θ) (A := 0) (B := C*θ^2) (C := C)
    hx.ne' (by positivity) (sub_ne_zero.mpr hxθ)
    (by positivity) (by positivity) (by positivity) (by positivity)
  simp [Qv, Tv] at hQ
  have hbase : slopeX s j θ 0 (C*θ^2) C x = -(omega s j θ x * C * energyX s j θ x) := by
    have h := (div_eq_iff hE0).mp hQ
    linarith
  have hcorr : slopeX s j θ A B C x - slopeX s j θ 0 (C*θ^2) C x =
      ((B-C*θ^2)/x^2 + (-A)*((s+j)/(1+j))^2/(x-θ)^2)/(s+j) := by
    unfold slopeX
    simp only [zero_mul, zero_div, sub_zero, sub_div, add_div]
    ring
  have hd : 0 ≤ slopeX s j θ A B C x - slopeX s j θ 0 (C*θ^2) C x := by
    rw [hcorr]
    have h1 : 0 ≤ B-C*θ^2 := sub_nonneg.mpr hB
    have h2 : 0 ≤ -A := neg_nonneg.mpr hA
    positivity
  have hanti := omega_strictAntiOn (s := s) (j := j) hs hj hθ
  have hprod : 0 < (omega s j θ θ - omega s j θ x) * energyX s j θ x := by
    rcases lt_or_gt_of_ne hxθ with hl | hr
    · exact mul_pos_of_neg_of_neg (sub_neg.mpr (hanti ⟨hx,h1x⟩ ⟨hθ,hθ1⟩ hl)) (hE.2 hl)
    · exact mul_pos (sub_pos.mpr (hanti ⟨hθ,hθ1⟩ ⟨hx,h1x⟩ hr)) (hE.1 hr)
  change 0 < slopeX s j θ A B C x + C*omega s j θ θ * energyX s j θ x
  nlinarith only [hd, hbase, mul_pos hC hprod]

/-- The reference residue derivative on either open branch of (6.1). -/
theorem reference_branch_deriv {X : ℝ → ℝ} {s j C h : ℝ}
    (hs : 0 < s) (hj : 0 < j) (hθ : 0 < theta s j)
    (hx : 0 < X h) (h1x : X h < 1) (hxθ : X h ≠ theta s j)
    (hX : HasDerivAt X (energyX s j (theta s j) (X h))⁻¹ h) :
    HasDerivAt (fun u => Rx s j (theta s j) 0 (C*(theta s j)^2) C (X u))
      (-C * omega s j (theta s j) (X h)) h := by
  have hd := hasDerivAt_minus_Rx_along_branch (A := 0) (B := C*(theta s j)^2) (C := C)
    hs hj hx h1x hθ hxθ hX
  have hd' := hd.neg
  convert hd' using 1
  · funext u
    simp only [Pi.neg_apply, neg_neg]
  · simp only [zero_mul, sub_self, zero_div, add_zero, Qv, Tv]
    ring

/-- The derivative of the reference right-minus-left residue difference is
strictly positive at each positive potential height with two branches. -/
theorem reference_gap_deriv {V Xl Xr : ℝ → ℝ} {s j C h : ℝ}
    (hs : 0 < s) (hj : 0 < j) (hC : 0 < C)
    (hl0 : 0 < Xl h) (hl : Xl h < theta s j)
    (hr : theta s j < Xr h) (hr1 : Xr h < 1)
    (hlV : HasDerivAt V (g s j (zOf s j (Xl h))) (zOf s j (Xl h)))
    (hrV : HasDerivAt V (g s j (zOf s j (Xr h))) (zOf s j (Xr h)))
    (hlX : ContinuousAt Xl h) (hrX : ContinuousAt Xr h)
    (hlInv : ∀ᶠ u in nhds h, V (zOf s j (Xl u)) = u)
    (hrInv : ∀ᶠ u in nhds h, V (zOf s j (Xr u)) = u) :
    let Ref := Rx s j (theta s j) 0 (C*(theta s j)^2) C
    let d := C*(omega s j (theta s j) (Xl h) - omega s j (theta s j) (Xr h))
    0 < d ∧ HasDerivAt (fun u => Ref (Xr u) - Ref (Xl u)) d h := by
  intro Ref d
  have hθ := hl0.trans hl
  have hl1 := hl.trans (hr.trans hr1)
  have hr0 := hθ.trans hr
  have hlX' := hasDerivAt_branch hs hj hl0 hl1 hl.ne hlV hlX hlInv
  have hrX' := hasDerivAt_branch hs hj hr0 hr1 hr.ne' hrV hrX hrInv
  have hlD := reference_branch_deriv (C := C) hs hj hθ hl0 hl1 hl.ne hlX'
  have hrD := reference_branch_deriv (C := C) hs hj hθ hr0 hr1 hr.ne' hrX'
  refine ⟨mul_pos hC (sub_pos.mpr ((omega_strictAntiOn hs hj hθ)
    ⟨hl0, hl1⟩ ⟨hr0, hr1⟩ (hl.trans hr))), ?_⟩
  convert hrD.sub hlD using 1
  dsimp [d]
  ring

/-- Positivity from a zero boundary value and interior derivative positivity.
The derivative can be unbounded at the initial endpoint. -/
theorem pos_of_zero_boundary_of_deriv_pos {f : ℝ → ℝ} {h : ℝ} (hh : 0 < h)
    (hc : ContinuousOn f (Set.Icc 0 h)) (h0 : f 0 = 0)
    (hd : ∀ u ∈ Set.Ioo 0 h, 0 < deriv f u) :
    0 < f h := by
  have hm : StrictMonoOn f (Set.Icc 0 h) :=
    strictMonoOn_of_deriv_pos (convex_Icc 0 h) hc (by simpa only [interior_Icc] using hd)
  rw [← h0]
  exact hm ⟨le_rfl, hh.le⟩ ⟨hh.le, le_rfl⟩ hh

/-- The correction to the reference residues used in §6.4. -/
theorem residue_difference_correction {s j θ A B C L U : ℝ}
    (hL : s < L) (hL1 : L < 1) (hU1 : 1 < U) (hLj : 0 < L+j) (hUj : 0 < U+j) :
    (Rz s j A B C U - Rz s j A B C L) -
        (Rz s j 0 (C*θ^2) C U - Rz s j 0 (C*θ^2) C L) =
      A*(U-L)/((U-1)*(1-L)) + (B-C*θ^2)*(U-L)/((L-s)*(U-s)) := by
  have hU := hL.trans (hL1.trans hU1)
  have hL1' : L-1 ≠ 0 := (sub_neg.mpr hL1).ne
  have h1L : 1-L ≠ 0 := (sub_pos.mpr hL1).ne'
  have hU1' : U-1 ≠ 0 := (sub_pos.mpr hU1).ne'
  have hUs : U-s ≠ 0 := (sub_pos.mpr hU).ne'
  have hLs : L-s ≠ 0 := (sub_pos.mpr hL).ne'
  unfold Rz
  field_simp [hL1', h1L, hU1', hUs, hLs, hLj.ne', hUj.ne']
  ring

/-- When B is at or above its threshold and A is positive, adding back
the residues strictly raises the right-minus-left difference. -/
theorem residue_difference_correction_pos {s j θ A B C L U : ℝ}
    (hs : 0 < s) (hj : 0 < j) (hL : s < L) (hL1 : L < 1) (hU1 : 1 < U)
    (hA : 0 < A) (hB : C*θ^2 ≤ B) :
    Rz s j 0 (C*θ^2) C U - Rz s j 0 (C*θ^2) C L <
      Rz s j A B C U - Rz s j A B C L := by
  have hpL := hs.trans hL
  have hpU := hpL.trans (hL1.trans hU1)
  have corr := residue_difference_correction (A := A) (B := B) (C := C) (θ := θ)
    hL hL1 hU1 (add_pos hpL hj) (add_pos hpU hj)
  have hgap : 0 < U-L := sub_pos.mpr (hL1.trans hU1)
  have hL1' : 0 < 1-L := sub_pos.mpr hL1
  have hU1' : 0 < U-1 := sub_pos.mpr hU1
  have hLs : 0 < L-s := sub_pos.mpr hL
  have hUs : 0 < U-s := sub_pos.mpr (hL.trans (hL1.trans hU1))
  have hδ : 0 ≤ B-C*θ^2 := sub_nonneg.mpr hB
  have hp := add_pos_of_pos_of_nonneg
    (show 0 < A*(U-L)/((U-1)*(1-L)) by positivity)
    (show 0 ≤ (B-C*θ^2)*(U-L)/((L-s)*(U-s)) by positivity)
  exact sub_pos.mp (corr ▸ hp)

/-- Exact rational values in Remark 6.5. -/
theorem nonconvex_example :
    let s := (1 : ℝ)/20
    let j := (1 : ℝ)/20
    let η := (3 : ℝ)/50
    let ξ := (99 : ℝ)/100
    let x := (3 : ℝ)/5
    let θ := theta s j
    let ρ := residueA s j 1 η ξ * ((s+j)/(1+j))^2
    let C := residueC s j 1 η ξ
    let δ := C*θ^2-residueB s j 1 η ξ
    θ = 19/21 ∧ δ = 3488081/4398975 ∧
      Qv s j θ ρ C δ x = -23489/1350 ∧
      deriv (Qv s j θ ρ C δ) x = 175619/2880 ∧
      deriv (Qv s j θ ρ C δ) x / energyX s j θ x < 0 := by
  intro s j η ξ x θ ρ C δ
  rw [(hasDerivAt_Qv (s := s) (j := j) (θ := θ) (x := x)
    (ρ := ρ) (C := C) (δ := δ)
    (by norm_num [x]) (by norm_num [x]) (by norm_num [θ, s, j, theta])
    (by norm_num [s]) (by norm_num [j]) (by norm_num [x, θ, s, j, theta])).deriv]
  norm_num [s, j, η, ξ, x, θ, ρ, C, δ, theta, residueA, residueB, residueC,
    Qv, omega, Tv, omegaRate, TvRate, energyX]

end
end Perko.Residues
