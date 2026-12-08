import Perko.StandardNoCycle
import Perko.Residues

namespace Perko.Standard
open Set Filter
open scoped Topology
open Perko.Residues

noncomputable def primitiveF (k η ξ z : ℝ) : ℝ :=
  k * (z - 1 - (η+ξ) * Real.log z + η*ξ*(1-1/z))

noncomputable def potentialV (s j z : ℝ) : ℝ :=
  (z^2-1)/2 + (j-1-s)*(z-1) + (s-j*(1+s))*Real.log z + s*j*(1-1/z)

theorem primitiveF_deriv {k η ξ z : ℝ} (hz : 0 < z) :
    HasDerivAt (primitiveF k η ξ) (damping k η ξ z) z := by
  unfold primitiveF damping
  have h := (((hasDerivAt_id z).sub_const 1).sub
      ((Real.hasDerivAt_log hz.ne').const_mul (η+ξ))).add
      ((((hasDerivAt_const z (1:ℝ)).div (hasDerivAt_id z) hz.ne').const_sub 1).const_mul (η*ξ))
  convert h.const_mul k using 1
  · rfl
  · simp only [id_eq]
    field_simp [hz.ne']; ring

theorem potentialV_deriv {s j z : ℝ} (hz : 0 < z) :
    HasDerivAt (potentialV s j) (g s j z) z := by
  unfold potentialV g
  have h := (((((hasDerivAt_id z).pow 2).sub_const 1).div_const 2).add
      (((hasDerivAt_id z).sub_const 1).const_mul (j-1-s))).add
      ((Real.hasDerivAt_log hz.ne').const_mul (s-j*(1+s)))
  have hh := h.add
      ((((hasDerivAt_const z (1:ℝ)).div (hasDerivAt_id z) hz.ne').const_sub 1).const_mul (s*j))
  convert hh using 1
  · rfl
  · simp only [id_eq]
    field_simp [hz.ne']; ring

private theorem g_neg {s j z : ℝ} (hs : 0 < s) (hj : 0 < j)
    (hz : s < z) (h : z < 1) : g s j z < 0 := by
  have hp := hs.trans hz
  unfold g
  exact div_neg_of_neg_of_pos
    (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (sub_neg.mpr h) (sub_pos.mpr hz))
      (add_pos hp hj)) (by positivity)

private theorem g_pos {s j z : ℝ} (hs : 0 < s) (hj : 0 < j)
    (hz : s < z) (h : 1 < z) : 0 < g s j z := by
  have hp := hs.trans hz
  have h1 := sub_pos.mpr h
  have h2 := sub_pos.mpr hz
  unfold g
  positivity

private noncomputable def frac (s j z : ℝ) : ℝ := (z-s)/(z+j)

private theorem frac_data {s j z : ℝ} (hs : 0 < s) (hj : 0 < j)
    (hz : s < z) :
    0 < frac s j z ∧ frac s j z < 1 ∧ zOf s j (frac s j z) = z ∧
      frac s j z - theta s j = (s+j)*(z-1)/((z+j)*(1+j)) := by
  have hp := hs.trans hz
  have hden := add_pos hp hj
  have hθ : 0 < 1+j := by positivity
  have hsj : 0 < s+j := add_pos hs hj
  have h0 : 0 < frac s j z := div_pos (sub_pos.mpr hz) hden
  have h1 : frac s j z < 1 := (div_lt_iff₀ hden).mpr (by linarith)
  refine ⟨h0,h1,?_,?_⟩
  · have h : 1-frac s j z = (s+j)/(z+j) := by
      unfold frac; field_simp [hden.ne']; ring
    have hN : s+j*frac s j z = z*(s+j)/(z+j) := by
      unfold frac; field_simp [hden.ne']; ring
    unfold zOf
    rw [h,hN]
    field_simp [hden.ne',hsj.ne']
  · unfold frac theta
    field_simp [hden.ne',hθ.ne']; ring

set_option maxHeartbeats 1000000 in
/-- The actual strict F-order in §6.2, integrated from the common minimum.
The inverse branches are constructed on closed intervals, and only their
interior derivatives are used. -/
theorem primitiveF_order_of_largeB {s j k η ξ L U : ℝ}
    (hs : 0 < s) (hj : 0 < j) (hk : 0 < k)
    (hη : s < η) (hξ : η < ξ) (hξ1 : ξ < 1)
    (hB : residueC s j k η ξ * (theta s j)^2 ≤ residueB s j k η ξ)
    (hLs : s < L) (hL1 : L < 1) (hU1 : 1 < U)
    (heq : potentialV s j L = potentialV s j U) :
    primitiveF k η ξ L < primitiveF k η ξ U := by
  let V := potentialV s j
  let F := primitiveF k η ξ
  let E := V U
  let A := residueA s j k η ξ
  let B := residueB s j k η ξ
  let C := residueC s j k η ξ
  let θ := theta s j
  have hs1 := hη.trans (hξ.trans hξ1)
  have hL0 := hs.trans hLs
  have hU0 := zero_lt_one.trans hU1
  have hV1 : V 1 = 0 := by simp [V,potentialV]
  have hFF1 : F 1 = 0 := by simp [F,primitiveF]
  have hvc (a b : ℝ) (ha : 0 < a) : ContinuousOn V (Icc a b) :=
    fun z hz => (potentialV_deriv (ha.trans_le hz.1)).continuousAt.continuousWithinAt
  have hmR : StrictMonoOn V (Icc 1 U) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc 1 U) (hvc 1 U zero_lt_one)
    intro z hz
    rw [interior_Icc] at hz
    rw [(potentialV_deriv (zero_lt_one.trans hz.1)).deriv]
    exact g_pos hs hj (hs1.trans hz.1) hz.1
  have hE : 0 < E := by
    simpa only [hV1] using hmR
      (show (1:ℝ) ∈ Icc 1 U from ⟨le_rfl,hU1.le⟩)
      (show U ∈ Icc 1 U from ⟨hU1.le,le_rfl⟩) hU1
  obtain ⟨zR,hzRc,hzRi,hzR0,hzRE⟩ :=
    intervalInverse hU1 (hvc 1 U zero_lt_one) hmR hV1 (show V U = E from rfl)
  let leftClock (t : ℝ) := 1-t
  have hcL : ContinuousOn (V ∘ leftClock) (Icc 0 (1-L)) := by
    refine (hvc L 1 hL0).comp (show ContinuousOn leftClock (Icc 0 (1-L)) from
      (show Continuous leftClock by unfold leftClock; fun_prop).continuousOn) ?_
    intro t ht
    have h₁ := ht.1
    have h₂ := ht.2
    exact ⟨by dsimp [leftClock]; linarith,by dsimp [leftClock]; linarith⟩
  have hmL : StrictMonoOn (V ∘ leftClock) (Icc 0 (1-L)) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc 0 (1-L)) hcL
    intro t ht
    rw [interior_Icc] at ht
    have ht₁ := ht.1
    have ht₂ := ht.2
    have hpos : s < leftClock t := by dsimp [leftClock]; linarith
    have hbelow : leftClock t < 1 := by dsimp [leftClock]; linarith
    have h := (potentialV_deriv (s:=s) (j:=j) (hs.trans hpos)).comp t
      (show HasDerivAt leftClock (-1) t from (hasDerivAt_id t).const_sub 1)
    rw [h.deriv,mul_neg_one]
    exact neg_pos.mpr (g_neg hs hj hpos hbelow)
  obtain ⟨wL,hwLc,hwLi,hwL0,hwLE⟩ := intervalInverse (sub_pos.mpr hL1)
    hcL hmL (by simpa [leftClock] using hV1) (by simpa [leftClock,E,V] using heq)
  let zL := leftClock ∘ wL
  have hzLc : ContinuousOn zL (Icc 0 E) :=
    (show Continuous leftClock by unfold leftClock; fun_prop).comp_continuousOn hwLc
  have hzL0 : zL 0 = 1 := by simp [zL,leftClock,hwL0]
  have hzLE : zL E = L := by
    have hw : wL E = 1-L := hwLE
    simp [zL,leftClock,hw]
  have hzLi (u : ℝ) (hu : u ∈ Icc 0 E) :
      zL u ∈ Icc L 1 ∧ V (zL u) = u := by
    obtain ⟨hw,hV⟩ := hwLi u hu
    have h₁ := hw.1
    have h₂ := hw.2
    exact ⟨⟨by dsimp [zL,leftClock]; linarith,by dsimp [zL,leftClock]; linarith⟩,hV⟩
  have hzL1 (u : ℝ) (hu : u ∈ Ioo 0 E) : zL u < 1 := by
    have h := hzLi u (Ioo_subset_Icc_self hu)
    apply lt_of_le_of_ne h.1.2
    intro H
    rw [H,hV1] at h
    exact hu.1.ne h.2
  have hzR1 (u : ℝ) (hu : u ∈ Ioo 0 E) : 1 < zR u := by
    have h := hzRi u (Ioo_subset_Icc_self hu)
    apply lt_of_le_of_ne h.1.1
    intro H
    rw [← H,hV1] at h
    exact hu.1.ne h.2
  have hzLs (u : ℝ) (hu : u ∈ Icc 0 E) : s < zL u :=
    hLs.trans_le (hzLi u hu).1.1
  have hzRs (u : ℝ) (hu : u ∈ Icc 0 E) : s < zR u :=
    hs1.trans_le (hzRi u hu).1.1
  let XL := frac s j ∘ zL
  let XR := frac s j ∘ zR
  have hfrac (u : ℝ) (hu : u ∈ Icc 0 E) :
      (0 < XL u ∧ XL u < 1 ∧ zOf s j (XL u) = zL u) ∧
      (0 < XR u ∧ XR u < 1 ∧ zOf s j (XR u) = zR u) := by
    have hL := frac_data hs hj (hzLs u hu)
    have hR := frac_data hs hj (hzRs u hu)
    exact ⟨⟨hL.1,hL.2.1,hL.2.2.1⟩,⟨hR.1,hR.2.1,hR.2.2.1⟩⟩
  have hfracOrder (u : ℝ) (hu : u ∈ Ioo 0 E) : XL u < θ ∧ θ < XR u := by
    have hL := (frac_data hs hj (hzLs u (Ioo_subset_Icc_self hu))).2.2.2
    have hR := (frac_data hs hj (hzRs u (Ioo_subset_Icc_self hu))).2.2.2
    have hL' := sub_neg.mpr (hzL1 u hu)
    have hR' := sub_pos.mpr (hzR1 u hu)
    have hDL := add_pos (hs.trans (hzLs u (Ioo_subset_Icc_self hu))) hj
    have hDR := add_pos (hs.trans (hzRs u (Ioo_subset_Icc_self hu))) hj
    exact ⟨sub_neg.mp (hL ▸
      div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (add_pos hs hj) hL') (by positivity)),
      sub_pos.mp (hR ▸ (show 0 < (s+j)*(zR u-1)/((zR u+j)*(1+j)) by positivity))⟩
  have hfracC : ContinuousOn (frac s j) (Ioi s) := by
    unfold frac
    exact (continuous_id.sub continuous_const).continuousOn.div
      (continuous_id.add continuous_const).continuousOn (fun u hu =>
        (add_pos (hs.trans (show s < u from hu)) hj).ne')
  have hXLc : ContinuousOn XL (Icc 0 E) := hfracC.comp hzLc hzLs
  have hXRc : ContinuousOn XR (Icc 0 E) := hfracC.comp hzRc hzRs
  obtain ⟨hA,_,hC⟩ := residue_pos hs hj hk hη hξ hξ1
  let Ref := Rx s j θ 0 (C*θ^2) C
  have hRefC : ContinuousOn Ref (Ioo (0:ℝ) 1) := by
    unfold Ref Rx
    simp only [zero_mul,zero_div,zero_sub]
    refine (ContinuousOn.neg (ContinuousOn.div ?_ ?_ ?_)).add
      ((show Continuous (fun x : ℝ => C*(1-x)) by fun_prop).continuousOn.div_const (s+j))
    · exact (show Continuous (fun x : ℝ => C*θ^2*(1-x)) by fun_prop).continuousOn
    · exact (continuous_const.mul continuous_id).continuousOn
    · intro x hx
      exact mul_ne_zero (add_pos hs hj).ne' (show 0 < x from hx.1).ne'
  let D0 (u : ℝ) := Ref (XR u) - Ref (XL u)
  have hD0c : ContinuousOn D0 (Icc 0 E) :=
    (hRefC.comp hXRc (fun u hu => ⟨(hfrac u hu).2.1,(hfrac u hu).2.2.1⟩)).sub
      (hRefC.comp hXLc (fun u hu => ⟨(hfrac u hu).1.1,(hfrac u hu).1.2.1⟩))
  have hD0zero : D0 0 = 0 := by simp [D0,XL,XR,hzR0,hzL0]
  have hD0d (u : ℝ) (hu : u ∈ Ioo 0 E) : 0 < deriv D0 u := by
    have hu' := Ioo_subset_Icc_self hu
    have hN := Icc_mem_nhds hu.1 hu.2
    obtain ⟨⟨hXL0,hXL1,hXLz⟩,⟨hXR0,hXR1,hXRz⟩⟩ := hfrac u hu'
    obtain ⟨hXLθ,hXRθ⟩ := hfracOrder u hu
    have hVL : HasDerivAt V (g s j (zOf s j (XL u))) (zOf s j (XL u)) := by
      rw [hXLz]
      exact potentialV_deriv (hs.trans (hzLs u hu'))
    have hVR : HasDerivAt V (g s j (zOf s j (XR u))) (zOf s j (XR u)) := by
      rw [hXRz]
      exact potentialV_deriv (hs.trans (hzRs u hu'))
    obtain ⟨hp,hder⟩ := reference_gap_deriv hs hj hC hXL0 hXLθ hXRθ hXR1 hVL hVR
      ((hXLc u hu').continuousAt hN) ((hXRc u hu').continuousAt hN)
      (Filter.mem_of_superset hN (fun x hx => by change V (zOf s j (XL x)) = x; rw [(hfrac x hx).1.2.2]; exact (hzLi x hx).2))
      (Filter.mem_of_superset hN (fun x hx => by change V (zOf s j (XR x)) = x; rw [(hfrac x hx).2.2.2]; exact (hzRi x hx).2))
    change 0 < deriv D0 u
    rw [show deriv D0 u = _ from hder.deriv]
    exact hp
  let D (u : ℝ) := F (zR u) - F (zL u)
  have hFc : ContinuousOn F (Ioi s) := fun z hz =>
    (primitiveF_deriv (hs.trans (show s < z from hz))).continuousAt.continuousWithinAt
  have hDc : ContinuousOn D (Icc 0 E) :=
    (hFc.comp hzRc hzRs).sub (hFc.comp hzLc hzLs)
  have hDzero : D 0 = 0 := by simp [D,hzL0,hzR0]
  have hDd (u : ℝ) (hu : u ∈ Ioo 0 E) : 0 < deriv D u := by
    have hu' := Ioo_subset_Icc_self hu
    have hN := Icc_mem_nhds hu.1 hu.2
    have hp0 := pos_of_zero_boundary_of_deriv_pos hu.1
      (hD0c.mono (Icc_subset_Icc_right hu.2.le)) hD0zero
      (fun t ht => hD0d t ⟨ht.1,ht.2.trans hu.2⟩)
    have hLneg := g_neg hs hj (hzLs u hu') (hzL1 u hu)
    have hRpos := g_pos hs hj (hzRs u hu') (hzR1 u hu)
    have hLD := HasDerivAt.of_local_left_inverse ((hzLc u hu').continuousAt hN)
      (potentialV_deriv (s:=s) (j:=j) (hs.trans (hzLs u hu'))) hLneg.ne
      (Filter.mem_of_superset hN (fun t ht => (hzLi t ht).2))
    have hRD := HasDerivAt.of_local_left_inverse ((hzRc u hu').continuousAt hN)
      (potentialV_deriv (s:=s) (j:=j) (hs.trans (hzRs u hu'))) hRpos.ne'
      (Filter.mem_of_superset hN (fun t ht => (hzRi t ht).2))
    have hF1 := ((primitiveF_deriv (k:=k) (η:=η) (ξ:=ξ) (hs.trans (hzRs u hu'))).comp u hRD)
    have hF2 := ((primitiveF_deriv (k:=k) (η:=η) (ξ:=ξ) (hs.trans (hzLs u hu'))).comp u hLD)
    have hFd := hF1.sub hF2
    change 0 < deriv D u
    rw [show deriv D u = _ from hFd.deriv]
    rw [← div_eq_mul_inv,← div_eq_mul_inv]
    have hzri := hzRs u hu'
    have hzli := hzLs u hu'
    have hr1 := sub_pos.mpr (hzR1 u hu)
    have hl1 := sub_neg.mpr (hzL1 u hu)
    have hRq := residues_eq (k:=k) (η:=η) (ξ:=ξ) hs1.ne (by positivity)
      (add_pos hs hj).ne' (hs.trans hzri).ne' hr1.ne' (sub_pos.mpr hzri).ne'
      (add_pos (hs.trans hzri) hj).ne'
    have hLq := residues_eq (k:=k) (η:=η) (ξ:=ξ) hs1.ne (by positivity)
      (add_pos hs hj).ne' (hs.trans hzli).ne' hl1.ne (sub_pos.mpr hzli).ne'
      (add_pos (hs.trans hzli) hj).ne'
    rw [hRq,hLq]
    obtain ⟨⟨hl0,hl1',hlz⟩,⟨hr0,hr1',hrz⟩⟩ := hfrac u hu'
    obtain ⟨hlθ,hrθ⟩ := hfracOrder u hu
    have hRefR : Rz s j 0 (C*θ^2) C (zR u) = Ref (XR u) := by
      rw [← hrz]
      exact Rx_comp_zOf (sub_pos.mpr hr1').ne' hr0.ne' (sub_pos.mpr hrθ).ne'
        (by positivity) (add_pos hs hj).ne'
    have hRefL : Rz s j 0 (C*θ^2) C (zL u) = Ref (XL u) := by
      rw [← hlz]
      exact Rx_comp_zOf (sub_pos.mpr hl1').ne' hl0.ne' (sub_neg.mpr hlθ).ne
        (by positivity) (add_pos hs hj).ne'
    have hc := residue_difference_correction_pos (θ:=θ) hs hj hzli
      (hzL1 u hu) (hzR1 u hu) hA hB
    rw [hRefR,hRefL] at hc
    exact hp0.trans hc
  have hpos := pos_of_zero_boundary_of_deriv_pos hE hDc hDzero hDd
  exact sub_pos.mp (by simpa only [D,hzRE,hzLE] using hpos)


/-- Original standard field (6.1), before reversal and changing velocity. -/
noncomputable def standardField (s j k η ξ : ℝ) : Perko.Field := fun p =>
  (p.2, -g s j p.1 + damping k η ξ p.1 * p.2)

set_option maxHeartbeats 1000000 in
/-- The no-orbit case (B≥Cθ²) of Theorem 6.2, in the original standard
equation and for its actual residues. -/
theorem noPeriodic_standard_largeB {s j k η ξ : ℝ} {C : Set Perko.Plane}
    (hs : 0 < s) (hj : 0 < j) (hk : 0 < k)
    (hη : s < η) (hξ : η < ξ) (hξ1 : ξ < 1)
    (hB : residueC s j k η ξ * (theta s j)^2 ≤ residueB s j k η ξ)
    (hC : ∀ z ∈ C, s < z.1) :
    ¬Perko.IsPeriodicOrbit (standardField s j k η ξ) C := by
  rintro ⟨γ,T,hT,hper,sol,⟨n,hn⟩,rfl⟩
  let F := primitiveF k η ξ
  let V := potentialV s j
  let b := damping k η ξ
  let G := g s j
  let I := Ioi s
  have hI : IsOpen I := isOpen_Ioi
  have hη1 := hξ.trans hξ1
  have hs1 := hη.trans hη1
  have h1 : (1:ℝ) ∈ I := hs1
  have hF1 : F 1 = 0 := by simp [F,primitiveF]
  have hG1 : G 1 = 0 := by simp [G,g]
  have hpositive (z : ℝ) (hz : z ∈ I) : 0 < z := hs.trans hz
  have hId : ContDiffOn ℝ 1 (id : ℝ → ℝ) I := contDiff_id.contDiffOn
  have hDen : ∀ z ∈ I, id z ^ 2 ≠ 0 := fun z hz => pow_ne_zero _ (hpositive z hz).ne'
  have hgD : ContDiffOn ℝ 1 G I := by
    unfold G g
    exact (((hId.sub contDiffOn_const).mul (hId.sub contDiffOn_const)).mul
      (hId.add contDiffOn_const)).div (hId.pow 2) hDen
  have hbD : ContDiffOn ℝ 1 b I := by
    unfold b damping
    exact ((contDiffOn_const.mul (hId.sub contDiffOn_const)).mul
      (hId.sub contDiffOn_const)).div (hId.pow 2) hDen
  have hFD (z : ℝ) (hz : z ∈ I) : HasDerivAt F (b z) z :=
    primitiveF_deriv (hpositive z hz)
  have hF : ContDiffOn ℝ 1 F I := by
    apply (contDiffOn_one_iff_derivWithin hI.uniqueDiffOn).mpr
    exact ⟨fun z hz => (hFD z hz).differentiableAt.differentiableWithinAt,
      hbD.continuousOn.congr (fun z hz =>
        (hFD z hz).hasDerivWithinAt.derivWithin (hI.uniqueDiffOn z hz))⟩
  have hb1 : 0 < b 1 := by
    have hη' := sub_pos.mpr hη1
    have hξ' := sub_pos.mpr hξ1
    unfold b damping
    positivity
  have hh := Geometry.derivative_pos_zero_sign hF1 (hFD 1 h1) hb1
  have hFR : ∃ δ > 0, ∀ z, 1 < z → |z-1| < δ → 0 < F z := by
    obtain ⟨u,hu,hh⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hh.1
    have hu' : 1 < u := hu
    refine ⟨u-1,sub_pos.mpr hu',fun z hz hd => hh ⟨hz,?_⟩⟩
    rw [abs_of_pos (sub_pos.mpr hz)] at hd
    linarith
  have hFL : ∃ δ > 0, ∀ z, z < 1 → |z-1| < δ → F z < 0 := by
    obtain ⟨u,hu,hh⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp hh.2
    have hu' : u < 1 := hu
    refine ⟨1-u,sub_pos.mpr hu',fun z hz hd => hh ⟨?_,hz⟩⟩
    rw [abs_of_neg (sub_neg.mpr hz)] at hd
    linarith
  let z (t : ℝ) := (γ (-t)).1
  let v (t : ℝ) := (γ (-t)).2
  let φ (t : ℝ) : Perko.Plane := (z t,-v t+F (z t))
  have hIz (t : ℝ) : z t ∈ I := hC _ (mem_range_self (-t))
  have hφper : Function.Periodic φ T := by
    intro t
    have h := hper.neg (-t)
    have hh : γ (-(t+T)) = γ (-t) := by rw [neg_add, h]
    unfold φ z v
    rw [hh]
  have hφD : Perko.Solves (field F G) φ := by
    intro t
    have hzd0 : HasDerivAt (fun u => (γ u).1) (v t) (-t) := by
      simpa [standardField,v] using (sol (-t)).hasFDerivAt.fst.hasDerivAt
    have hvd0 : HasDerivAt (fun u => (γ u).2) (-G (z t)+b (z t)*v t) (-t) := by
      simpa [standardField,G,b,z,v] using (sol (-t)).hasFDerivAt.snd.hasDerivAt
    have ht := (hasDerivAt_id t).neg
    have hzD : HasDerivAt z (-v t) t := by
      convert hzd0.comp t ht using 1
      · rfl
      · ring
    have hvD := hvd0.comp t ht
    have hh := hvD.neg.add ((hFD (z t) (hIz t)).comp t hzD)
    convert hzD.prodMk hh using 1
    · rfl
    · simp [field,φ]
  have hφne : φ (-n) ≠ φ 0 := by
    intro hh
    have hA : (γ n).1 = (γ 0).1 := by
      have hφ := congrArg Prod.fst hh
      simpa [φ,z] using hφ
    have hD : -(γ n).2 + F (γ n).1 = -(γ 0).2 + F (γ 0).1 := by
      have hφ := congrArg Prod.snd hh
      simpa [φ,v,z] using hφ
    exact hn (Prod.ext hA (by rw [hA] at hD; linarith))
  apply noPeriodic_of_profileOrder (F:=F) (g:=G) (V:=V) (I:=I) (C:=range φ)
    hI (convex_Ioi s) h1 hF hgD hF1 hG1
    (fun _ hz hz1 => g_neg hs hj hz hz1) (fun _ hz hz1 => g_pos hs hj hz hz1)
    (fun z hz => potentialV_deriv (hpositive z hz)) hFR hFL
  · intro l hl r hr hl1 hr1 heq
    exact primitiveF_order_of_largeB hs hj hk hη hξ hξ1 hB hl hl1 hr1 heq
  · rintro _ ⟨t,rfl⟩
    exact hIz t
  · exact ⟨φ,T,hT,hφper,hφD,⟨-n,hφne⟩,rfl⟩

end Perko.Standard
