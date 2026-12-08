import Perko.LargeB
import Perko.ChartCycles

namespace Perko.StandardUnique
open Set Perko.Standard Perko.Residues
noncomputable section

/-- Count-only interface to the unverified-in-Lean arXiv:2610.30417v2
Theorem 1.1 (23 October 2026), strictly increasing half-branch version.
Uses a coordinate translated by 1 and a right-unbounded strip. Specifying
the potential via its derivative and its zero value gives the same integral.
This proposition is an explicit input, not a Lean axiom. -/
def FixedCurvatureCount : Prop :=
  ∀ (l : ℝ) (F g V : ℝ → ℝ), l < 1 →
  ContinuousOn F (Ioi l) → ContinuousOn g (Ioi l) →
  ContDiffOn ℝ 1 F (Ioo l 1) → ContDiffOn ℝ 1 F (Ioi 1) →
  F 1 = 0 → g 1 = 0 →
  (∀ z > l, z ≠ 1 → 0 < (z-1)*g z) →
  V 1 = 0 → (∀ z > l, HasDerivAt V (g z) z) →
  (∃ K : ℝ, StrictMonoOn (fun z => deriv F z/g z-K*V z) (Ioo l 1) ∧
    StrictMonoOn (fun z => deriv F z/g z-K*V z) (Ioi 1)) →
  AtMostOne (fun C => IsPeriodicOrbit (Standard.field F g) C ∧ ∀ p ∈ C, l < p.1)

private def X (s j z : ℝ) : ℝ := (z-s)/(z+j)

private theorem xData {s j z : ℝ} (hs : 0 < s) (hj : 0 < j) (hz : s < z) :
    0 < X s j z ∧ X s j z < 1 ∧ zOf s j (X s j z) = z ∧
      X s j z - theta s j = (s+j)*(z-1)/((z+j)*(1+j)) := by
  have hp := hs.trans hz
  have hden := add_pos hp hj
  have hθ : 0 < 1+j := by positivity
  have hsj : 0 < s+j := add_pos hs hj
  have h0 : 0 < X s j z := div_pos (sub_pos.mpr hz) hden
  have h1 : X s j z < 1 := (div_lt_iff₀ hden).mpr (by linarith)
  refine ⟨h0,h1,?_,?_⟩
  · have h : 1-X s j z = (s+j)/(z+j) := by
      unfold X; field_simp [hden.ne']; ring
    have hN : s+j*X s j z = z*(s+j)/(z+j) := by
      unfold X; field_simp [hden.ne']; ring
    unfold zOf
    rw [h,hN]
    field_simp [hden.ne',hsj.ne']
  · unfold X theta
    field_simp [hden.ne',hθ.ne']; ring

theorem fixed_curvature_deriv_pos {s j k η ξ z : ℝ}
    (hs : 0 < s) (hj : 0 < j) (hk : 0 < k)
    (hη : s < η) (hη1 : η < 1) (hξ : 1 ≤ ξ)
    (hB : residueC s j k η ξ * (theta s j)^2 ≤ residueB s j k η ξ)
    (hz : s < z) (hz1 : z ≠ 1) :
    let K := -residueC s j k η ξ *
      omega s j (theta s j) (theta s j)
    0 < deriv (fun u => damping k η ξ u / g s j u - K * potentialV s j u) z := by
  let A := residueA s j k η ξ
  let B := residueB s j k η ξ
  let C := residueC s j k η ξ
  let θ := theta s j
  let x := X s j z
  let K := -C * omega s j θ θ
  change 0 < deriv (fun u => damping k η ξ u / g s j u - K * potentialV s j u) z
  have hs1 : s < 1 := hη.trans hη1
  have hs' : 0 < s+j := add_pos hs hj
  have hz0 : 0 < z := hs.trans hz
  have hzj : 0 < z+j := add_pos hz0 hj
  have h1j : 0 < 1+j := by positivity
  obtain ⟨hx,hx1,hzx,heq⟩ := xData hs hj hz
  have hxne : X s j z-theta s j ≠ 0 := by
    rw [heq]
    exact div_ne_zero (mul_ne_zero hs'.ne' (sub_ne_zero.2 hz1)) (mul_ne_zero hzj.ne' h1j.ne')
  have hxt : x ≠ θ := sub_ne_zero.mp hxne
  have hdz : HasDerivAt (X s j) ((s+j)/(z+j)^2) z := by
    have h := ((hasDerivAt_id z).sub_const s).div ((hasDerivAt_id z).add_const j) hzj.ne'
    convert h using 1
    · rfl
    · simp only [id_eq,one_mul,mul_one]
      ring
  have hpos : 0 < (s+j)/(z+j)^2 := div_pos hs' (sq_pos_of_pos hzj)
  have hA : A ≤ 0 := by
    unfold A residueA
    exact div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (mul_pos hk (sub_pos.2 hη1)).le (sub_nonpos.2 hξ))
      (mul_pos (sub_pos.2 hs1) h1j).le
  have hη0 := hs.trans hη
  have hξ0 := zero_lt_one.trans_le hξ
  have hC : 0 < C := by unfold C residueC; positivity
  have hr := hasDerivAt_Rx (A := A) (B := B) (C := C) (s := s) (j := j)
    hx.ne' (sub_ne_zero.2 hxt) h1j.ne' hs'.ne'
  have hcomp := hr.comp z hdz
  have hratio : HasDerivAt (fun u => damping k η ξ u / g s j u)
      (slopeX s j θ A B C x*((s+j)/(z+j)^2)) z := by
    apply hcomp.congr_of_eventuallyEq
    filter_upwards [(isOpen_Ioi.eventually_mem hz),
      (isOpen_ne_fun (f := id) (g := fun _ => (1:ℝ)) continuous_id continuous_const).eventually_mem hz1]
      with u hu hun
    obtain ⟨hu0,hu1,huZ,huE⟩ := xData hs hj hu
    have hUP : 0 < u+j := add_pos (hs.trans hu) hj
    have huN : X s j u-θ ≠ 0 := by
      rw [huE]
      exact div_ne_zero (mul_ne_zero hs'.ne' (sub_ne_zero.2 hun)) (mul_ne_zero hUP.ne' h1j.ne')
    change damping k η ξ u / g s j u = Rx s j θ A B C (X s j u)
    rw [← Rx_comp_zOf (s := s) (j := j) (A := A) (B := B) (C := C)
      (sub_pos.2 hu1).ne' hu0.ne' huN h1j.ne' hs'.ne',huZ]
    exact residues_eq hs1.ne h1j.ne' hs'.ne' (hs.trans hu).ne'
      (sub_ne_zero.2 hun) (sub_pos.2 hu).ne' hUP.ne'
  have hv := potentialV_deriv (s := s) (j := j) hz0
  have he := energyX_eq (s := s) (j := j) (x := x)
    (sub_pos.2 hx1).ne' h1j.ne' (show s+j*x ≠ 0 by positivity)
  rw [hzx] at he
  have he' : energyX s j θ x*((s+j)/(z+j)^2) = g s j z := by
    have hx' : 1-x = (s+j)/(z+j) := by unfold x X; field_simp; ring
    rw [← he,hx']
    field_simp
  have HD := hratio.sub (hv.const_mul K)
  change 0 < deriv ((fun u => damping k η ξ u / g s j u) - fun u => K*potentialV s j u) z
  rw [HD.deriv,← he']
  have hp := W1_fixed_curvature_positive (x := x) hs hs1 hj hA hC hB hx hx1 hxt
  change 0 < (slopeX s j θ A B C x + C*omega s j θ θ*energyX s j θ x) at hp
  dsimp only [K]
  nlinarith only [mul_pos hp hpos]

def reverseShear (F : ℝ → ℝ) (p : Plane) : Plane :=
  (p.1,-p.2+F p.1)

theorem reverseShear_involutive (F : ℝ → ℝ) : Function.Involutive (reverseShear F) := by
  intro p
  apply Prod.ext
  · rfl
  · dsimp [reverseShear]; ring

theorem reverseShear_periodic {s j k η ξ : ℝ} {C : Set Plane}
    (hs : 0 < s) (hC : ∀ z ∈ C, s < z.1)
    (hΓ : IsPeriodicOrbit (standardField s j k η ξ) C) :
    IsPeriodicOrbit (Standard.field (primitiveF k η ξ) (g s j))
      (reverseShear (primitiveF k η ξ) '' C) := by
  let F := primitiveF k η ξ
  let m := reverseShear F
  obtain ⟨γ,T,hT,hper,sol,⟨n,hn⟩,rfl⟩ := hΓ
  let z (t : ℝ) := (γ (-t)).1
  let v (t : ℝ) := (γ (-t)).2
  let φ := m ∘ γ ∘ Neg.neg
  have hφper : Function.Periodic φ T := by
    intro t
    have h := hper.neg (-t)
    have hh : γ (-(t+T)) = γ (-t) := by rw [neg_add, h]
    exact congrArg m hh
  have hφD : Solves (Standard.field F (g s j)) φ := by
    intro t
    have hzd0 : HasDerivAt (fun u => (γ u).1) (v t) (-t) := by
      simpa [standardField,v] using (sol (-t)).hasFDerivAt.fst.hasDerivAt
    have hvd0 : HasDerivAt (fun u => (γ u).2)
        (-g s j (z t)+damping k η ξ (z t)*v t) (-t) := by
      simpa [standardField,z,v] using (sol (-t)).hasFDerivAt.snd.hasDerivAt
    have ht := (hasDerivAt_id t).neg
    have hzD : HasDerivAt z (-v t) t := by
      convert hzd0.comp t ht using 1
      · rfl
      · ring
    have hFd : HasDerivAt F (damping k η ξ (z t)) (z t) :=
      primitiveF_deriv (hs.trans (hC _ ⟨-t,rfl⟩))
    have hvD := hvd0.comp t ht
    have hh := hvD.neg.add (hFd.comp t hzD)
    convert hzD.prodMk hh using 1
    · rfl
    · simp [Standard.field,φ,m,reverseShear,z,v]
  have hφne : φ (-n) ≠ φ 0 := by
    intro hφ
    apply hn
    apply (reverseShear_involutive F).injective
    simpa [φ] using hφ
  have hR : range φ = m '' range γ := by
    rw [Set.range_comp,Set.range_comp]
    have hr : range (Neg.neg : ℝ → ℝ) = univ := by
      apply Set.range_eq_univ.mpr
      intro x
      exact ⟨-x,neg_neg x⟩
    rw [hr,Set.image_univ]
  exact ⟨φ,T,hT,hφper,hφD,⟨-n,hφne⟩,hR⟩

/-- The actual large-B part of Theorem 6.1, conditional only on the explicit
fixed-curvature count interface. The conclusion counts geometric orbits. -/
theorem atMostOne_standard_largeB (fixed : FixedCurvatureCount)
    {s j k η ξ : ℝ} (hs : 0 < s) (hj : 0 < j) (hk : 0 < k)
    (hη : s < η) (hη1 : η < 1) (hξ : 1 ≤ ξ)
    (hB : residueC s j k η ξ * (theta s j)^2 ≤ residueB s j k η ξ) :
    AtMostOne (fun C => IsPeriodicOrbit (standardField s j k η ξ) C ∧ ∀ p ∈ C, s < p.1) := by
  let F := primitiveF k η ξ
  let V := potentialV s j
  let b := damping k η ξ
  let G := g s j
  let I := Ioi s
  let K := -residueC s j k η ξ * omega s j (theta s j) (theta s j)
  have hs1 := hη.trans hη1
  have hI : IsOpen I := isOpen_Ioi
  have hId : ContDiffOn ℝ 1 (id : ℝ → ℝ) I := contDiff_id.contDiffOn
  have hDen : ∀ z ∈ I, id z ^ 2 ≠ 0 := fun z hz => pow_ne_zero _ (hs.trans hz).ne'
  have hgD : ContDiffOn ℝ 1 G I := by
    unfold G g
    exact (((hId.sub contDiffOn_const).mul (hId.sub contDiffOn_const)).mul
      (hId.add contDiffOn_const)).div (hId.pow 2) hDen
  have hbD : ContDiffOn ℝ 1 b I := by
    unfold b damping
    exact ((contDiffOn_const.mul (hId.sub contDiffOn_const)).mul
      (hId.sub contDiffOn_const)).div (hId.pow 2) hDen
  have hFD (z : ℝ) (hz : z ∈ I) : HasDerivAt F (b z) z :=
    primitiveF_deriv (hs.trans hz)
  have hF : ContDiffOn ℝ 1 F I := by
    apply (contDiffOn_one_iff_derivWithin hI.uniqueDiffOn).mpr
    exact ⟨fun z hz => (hFD z hz).differentiableAt.differentiableWithinAt,
      hbD.continuousOn.congr (fun z hz =>
        (hFD z hz).hasDerivWithinAt.derivWithin (hI.uniqueDiffOn z hz))⟩
  have signG (z : ℝ) (hz : s < z) (hne : z ≠ 1) : 0 < (z-1)*G z := by
    unfold G g
    rw [← mul_div_assoc]
    have h : 0 < (z-1)^2*(z-s)*(z+j) :=
      mul_pos (mul_pos (sq_pos_of_ne_zero (sub_ne_zero.2 hne)) (sub_pos.2 hz))
        (add_pos (hs.trans hz) hj)
    apply div_pos _ (sq_pos_of_pos (hs.trans hz))
    convert h using 1
    ring
  have hval (z : ℝ) (hz : z ∈ I) : deriv F z = b z := (hFD z hz).deriv
  have hder (z : ℝ) (hz : z ∈ I) (hne : z ≠ 1) :
      0 < deriv (fun u => deriv F u / G u - K*V u) z := by
    have he : (fun u => deriv F u / G u - K*V u) =ᶠ[nhds z] (fun u => b u / G u - K*V u) := by
      filter_upwards [hI.eventually_mem hz] with x hx
      simp only [hval x hx]
    rw [he.deriv_eq]
    exact fixed_curvature_deriv_pos hs hj hk hη hη1 hξ hB hz hne
  have hcont {D : Set ℝ} (hd : D ⊆ I) (hne : ∀ z ∈ D, z ≠ 1) :
      ContinuousOn (fun u => deriv F u / G u - K*V u) D := by
    have hz (z : ℝ) (hz : z ∈ D) : G z ≠ 0 :=
      right_ne_zero_of_mul (signG z (hd hz) (hne z hz)).ne'
    have hv : ContinuousOn V D := fun z hz =>
      (potentialV_deriv (s := s) (j := j) (hs.trans (hd hz))).continuousAt.continuousWithinAt
    have hc : ContinuousOn (fun u => b u/G u - K*V u) D :=
      ((hbD.continuousOn.mono hd).div₀ (hgD.continuousOn.mono hd) hz).sub
      (continuousOn_const.mul hv)
    exact hc.congr (fun z hz => by change _ = b z/G z - K*V z; rw [hval z (hd hz)])
  have hleft : StrictMonoOn (fun z => deriv F z/G z-K*V z) (Ioo s 1) :=
    strictMonoOn_of_deriv_pos (convex_Ioo _ _)
      (hcont (fun z hz => hz.1) (fun z hz => hz.2.ne))
      (fun z hz => have H : z ∈ Ioo s 1 := interior_subset hz; hder z H.1 H.2.ne)
  have hright : StrictMonoOn (fun z => deriv F z/G z-K*V z) (Ioi 1) :=
    strictMonoOn_of_deriv_pos (convex_Ioi _)
      (hcont (fun z hz => hs1.trans hz) (fun z hz => hz.ne'))
      (fun z hz => have H : z ∈ Ioi (1:ℝ) := interior_subset hz; hder z (hs1.trans H) H.ne')
  have bound := fixed s F G V hs1 hF.continuousOn hgD.continuousOn (hF.mono (fun z hz => hz.1))
    (hF.mono (fun z hz => hs1.trans hz)) (by simp [F,primitiveF]) (by simp [G,g]) signG
    (by simp [V,potentialV]) (fun z hz => potentialV_deriv (hs.trans hz)) ⟨K,hleft,hright⟩
  intro A B hA hB'
  apply Set.image_injective.mpr (reverseShear_involutive F).injective
  exact bound _ _ ⟨reverseShear_periodic hs hA.2 hA.1,
    by rintro _ ⟨p,hp,rfl⟩; exact hA.2 p hp⟩
    ⟨reverseShear_periodic hs hB'.2 hB'.1,by rintro _ ⟨p,hp,rfl⟩; exact hB'.2 p hp⟩

/-- The large-residue part of Case 6 for the original three-equilibrium
quadratic system. The root factorization is linked to the chart coefficients. -/
theorem original_case6_largeB (fixed : FixedCurvatureCount)
    {q b d e c S B σ ℓ h r η ξ : ℝ} (row : Chart.Row d S B σ ℓ h r)
    (hq : 0 < q) (hℓ : 0 < ℓ) (hℓh : ℓ < h) (hr : 0 < r) (hk : 0 < σ*c)
    (hL : b-d-q*c = -(S+B)) (hD : -q*e-d*b = S*B)
    (hη : ℓ/h < η) (hη1 : η < 1) (hξ : 1 ≤ ξ)
    (hfac : ∀ z : ℝ, (σ*c)*z^2-(q/h)*z+(-σ*d*(e+c*d)/h^2) = (σ*c)*(z-η)*(z-ξ))
    (hB : residueC (ℓ/h) (r/h) (σ*c) η ξ * (theta (ℓ/h) (r/h))^2 ≤
      residueB (ℓ/h) (r/h) (σ*c) η ξ) :
    AtMostOne (IsLimitCycle (NormalForms.formIII (-q) b d e c)) := by
  intro A D hA hD'
  have hh := hℓ.trans hℓh
  have hs := row.elim (fun t => Or.inl t.1) (fun t => Or.inr t.1)
  have hs' : σ ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
  apply Set.image_injective.mpr (Chart.inj (e := e) (c := c) (d := d) hs' hh.ne')
  have convert_one (C : Set Plane) (hC : IsLimitCycle (NormalForms.formIII (-q) b d e c) C) :
      IsPeriodicOrbit (standardField (ℓ/h) (r/h) (σ*c) η ξ) (Chart.map e c d σ h '' C) ∧
        ∀ p ∈ Chart.map e c d σ h '' C, ℓ/h < p.1 := by
    have hi := Chart.interior_cycle_image row hq hℓ hℓh hr hk.le hL hD hC
    refine ⟨Chart.orbit_congr_on ?_ hi.1.1, hi.2⟩
    intro p hp
    unfold OneRoot.damping OneRoot.normalizedG standardField g damping
    dsimp only
    rw [hfac]
    simp [sub_eq_add_neg,neg_mul]
  exact atMostOne_standard_largeB fixed (div_pos hℓ hh) (div_pos hr hh) hk hη hη1 hξ hB
    _ _ (convert_one A hA) (convert_one D hD')

end
end Perko.StandardUnique
