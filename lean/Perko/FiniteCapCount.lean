import Perko.AxisContinuity
import Perko.AxisArchAtlas
import Perko.StandardAxisCount

namespace Perko.Standard
open Set Filter Residues
open scoped Topology
noncomputable section
/-- Finite caps may depend on the three candidate cycles. The left
potential does not need to extend analytically through the saddle. -/
def CanonicalWitnessSupply (s j k η ξ : ℝ) : Prop :=
  ∀ zCap : ℝ, s < zCap → ∀ side : Bool, (if side then 1 < zCap else zCap < 1) →
    let V := potentialV s j
    let φ := profile (fun x => -primitiveF k η ξ x) V (Ioi s) side
    let M := actualMidpoint φ (V zCap)
    ∀ r ∈ widthDomain φ (V zCap), Nonempty (NormalizedAxisWitness s j k η ξ side M (deriv M) r)

private theorem three_arm_cap {F g V : ℝ → ℝ} {s : ℝ} (S : Setup F g V (Ioi s))
    (hs1 : s < 1) {A₁ B₁ A₂ B₂ A₃ B₃ : ℝ} {side : Bool}
    (a : AxisArm F V (Ioi s) A₁ B₁ side) (b : AxisArm F V (Ioi s) A₂ B₂ side)
    (c : AxisArm F V (Ioi s) A₃ B₃ side) {t₁ t₂ t₃ : ℝ}
    (ha : IsAxisArch (profile F V (Ioi s) side) (V ∘ a.z) t₁ A₁ B₁)
    (hb : IsAxisArch (profile F V (Ioi s) side) (V ∘ b.z) t₂ A₂ B₂)
    (hc : IsAxisArch (profile F V (Ioi s) side) (V ∘ c.z) t₃ A₃ B₃) :
    ∃ z : ℝ, s < z ∧ (if side then 1 < z else z < 1) ∧ t₁ < V z ∧ t₂ < V z ∧ t₃ < V z := by
  let φ := profile F V (Ioi s) side
  let x₁ := a.z (φ t₁)
  let x₂ := b.z (φ t₂)
  let x₃ := c.z (φ t₃)
  have h₁ : s < x₁ := a.lives (Ioo_subset_Icc_self ha.peak_mem)
  have h₂ : s < x₂ := b.lives (Ioo_subset_Icc_self hb.peak_mem)
  have h₃ : s < x₃ := c.lives (Ioo_subset_Icc_self hc.peak_mem)
  have a₁ : V x₁=t₁ := ha.peak
  have a₂ : V x₂=t₂ := hb.peak
  have a₃ : V x₃=t₃ := hc.peak
  have f₁ := a.side _ ha.peak_mem; have f₂ := b.side _ hb.peak_mem; have f₃ := c.side _ hc.peak_mem
  cases side
  · change x₁ < 1 at f₁; change x₂ < 1 at f₂; change x₃ < 1 at f₃
    let m := min x₁ (min x₂ x₃)
    obtain ⟨z,hz,hzm⟩ := exists_between (lt_min h₁ (lt_min h₂ h₃))
    have z₁ := hzm.trans_le (min_le_left _ _)
    have z₂ := hzm.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have z₃ := hzm.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    have zside := z₁.trans f₁
    have zdom : z ∈ Branch (Ioi s) false := ⟨hz,zside.le⟩
    refine ⟨z,hz,zside,?_,?_,?_⟩
    · rw [←a₁]; exact S.branch_anti zdom ⟨h₁,f₁.le⟩ z₁
    · rw [←a₂]; exact S.branch_anti zdom ⟨h₂,f₂.le⟩ z₂
    · rw [←a₃]; exact S.branch_anti zdom ⟨h₃,f₃.le⟩ z₃
  · change 1 < x₁ at f₁; change 1 < x₂ at f₂; change 1 < x₃ at f₃
    let m := max x₁ (max x₂ x₃)
    let z := m+1
    have hm : m < z := by dsimp [z]; linarith
    have z₁ : x₁ < z := (le_max_left ..).trans_lt hm
    have z₂ : x₂ < z := ((le_max_left ..).trans (le_max_right ..)).trans_lt hm
    have z₃ : x₃ < z := ((le_max_right ..).trans (le_max_right ..)).trans_lt hm
    have zside := f₁.trans z₁
    have zdom : z ∈ Branch (Ioi s) true := ⟨hs1.trans zside,zside.le⟩
    refine ⟨z,hs1.trans zside,zside,?_,?_,?_⟩
    · rw [←a₁]; exact S.branch_mono ⟨h₁,f₁.le⟩ zdom z₁
    · rw [←a₂]; exact S.branch_mono ⟨h₂,f₂.le⟩ zdom z₂
    · rw [←a₃]; exact S.branch_mono ⟨h₃,f₃.le⟩ zdom z₃

private theorem axis_represent {s j k η ξ zcap a b t : ℝ} {side : Bool} {u : ℝ → ℝ}
    (hs : 0 < s) (hs1 : s < 1) (hj : 0 < j) (hz : s < zcap)
    (hside : if side then 1 < zcap else zcap < 1) (ht : t < potentialV s j zcap)
    (U : IsAxisArch (profile (fun z => -primitiveF k η ξ z) (potentialV s j) (Ioi s) side) u t a b) :
    let V := potentialV s j
    let φ := profile (fun z => -primitiveF k η ξ z) V (Ioi s) side
    let cap := V zcap
    (b-a)/2 ∈ widthDomain φ cap ∧ actualMidpoint φ cap ((b-a)/2) = (a+b)/2 := by
  intro V φ cap
  let G := normalized_setup (k:=k) (η:=η) (ξ:=ξ) hs hs1 hj false
  obtain ⟨Ω,ho,hΩ,hφ⟩ := normalized_profile_open_of_top (k:=k) (η:=η) (ξ:=ξ) hs hs1 hj hz side false hside
  have hh : ContDiffOn ℝ 1 φ (Ioo 0 cap) := (hφ.of_le (by norm_num)).mono (fun _ h => hΩ ⟨h.1,h.2.le⟩)
  obtain ⟨ci,mi⟩ := G.inverse_continuousOn_closed hz side hside
  have hφc : ContinuousOn φ (Icc 0 cap) := G.smoothF.continuousOn.comp ci (fun u hu => (mi hu).1)
  obtain ⟨aa,bb⟩ := U.axis_endpoints_eq ht hh (hφc.mono (Icc_subset_Icc_right ht.le)) (G.profile_zero side)
  have trans : t ∈ transverseTops φ cap := ⟨⟨U.top_pos,ht⟩,aa ▸ U.lowerTransverse,bb ▸ U.upperTransverse⟩
  have wid : axisHalfWidth φ t = (b-a)/2 := by unfold axisHalfWidth; rw [aa,bb]
  have sm := (normalized_axis_domain (k:=k) (η:=η) (ξ:=ξ) hs hs1 hj hz side false hside).2.2.2.2.1
  have hh₂ : selectedTop φ cap ((b-a)/2) = t := by rw [←wid]; exact sm.injOn.leftInvOn_invFunOn trans
  exact ⟨⟨t,trans,wid⟩,by unfold actualMidpoint axisMid; rw [hh₂,aa,bb]; ring⟩

theorem smallB_two_of_canonical_supply {s j k η ξ : ℝ}
    (hs : 0 < s) (hj : 0 < j) (hk : 0 < k) (hη : s < η) (hξ : η < ξ) (h1 : ξ < 1)
    (hδ : residueB s j k η ξ < residueC s j k η ξ*(theta s j)^2)
    (supply : CanonicalWitnessSupply s j k η ξ) :
    AtMostTwo (fun C => IsPeriodicOrbit (standardField s j k η ξ) C ∧ C ⊆ InStrip (Ioi s)) := by
  let F := fun z => -primitiveF k η ξ z
  let V := potentialV s j
  let I := Ioi s
  let P := normalizedTransformation k η ξ false
  have hs1 := hη.trans (hξ.trans h1)
  let S := normalized_setup (k:=k) (η:=η) (ξ:=ξ) hs hs1 hj false
  intro X Y Z hX hY hZ
  have hX' := normalized_periodic_image hs false hX.2 hX.1
  have hY' := normalized_periodic_image hs false hY.2 hY.1
  have hZ' := normalized_periodic_image hs false hZ.2 hZ.1
  obtain ⟨γ,p,_,m,J,hγ,hBp,hAp,⟨Pγ⟩⟩ := S.cycleMatch hX'.1 hX'.2
  obtain ⟨δ,q,_,n,J',hδ',hBq,hAq,⟨Pδ⟩⟩ := S.cycleMatch hY'.1 hY'.2
  obtain ⟨ε,e,_,k',J'',hε,hBe,hAe,⟨Pε⟩⟩ := S.cycleMatch hZ'.1 hZ'.2
  have dom (side : Bool) :
      ∃ z, s < z ∧ (if side then 1 < z else z < 1) ∧
      let φ := profile F V I side
      let H := widthDomain φ (V z)
      let M := actualMidpoint φ (V z)
      (m.width ∈ H ∧ M m.width = m.midpoint) ∧
      (n.width ∈ H ∧ M n.width = n.midpoint) ∧
      (k'.width ∈ H ∧ M k'.width = k'.midpoint) := by
    have aux (a b : ℝ) (ha : a < 0) (hb : 0 < b) (arc : AxisArm F V I a b side) :=
      S.arm_isAxisArch arc ha hb
    let am : AxisArm F V I m.A m.B side := by cases side; exact m.L; exact m.R
    let an : AxisArm F V I n.A n.B side := by cases side; exact n.L; exact n.R
    let ak : AxisArm F V I k'.A k'.B side := by cases side; exact k'.L; exact k'.R
    obtain ⟨u,hu⟩ := aux _ _ m.Aneg m.Bpos am
    obtain ⟨v,hv⟩ := aux _ _ n.Aneg n.Bpos an
    obtain ⟨w,hw⟩ := aux _ _ k'.Aneg k'.Bpos ak
    obtain ⟨z,hz,hside,hu',hv',hw'⟩ := three_arm_cap S hs1 am an ak hu hv hw
    refine ⟨z,hz,hside,?_,?_,?_⟩
    · simpa only [CycleMatch.width,CycleMatch.midpoint,add_comm] using (axis_represent hs hs1 hj hz hside hu' hu)
    · simpa only [CycleMatch.width,CycleMatch.midpoint,add_comm] using (axis_represent hs hs1 hj hz hside hv' hv)
    · simpa only [CycleMatch.width,CycleMatch.midpoint,add_comm] using (axis_represent hs hs1 hj hz hside hw' hw)
  obtain ⟨zR,hzR,hR,rm,rn,rk⟩ := dom true
  obtain ⟨zL,hzL,hL,lm,ln,lk⟩ := dom false
  let R := profile F V I true
  let L := profile F V I false
  let D := widthDomain R (V zR) ∩ widthDomain L (V zL)
  have DR := (normalized_axis_domain (k:=k) (η:=η) (ξ:=ξ) hs hs1 hj hzR true false hR).2.2.2.2.2
  have DL := (normalized_axis_domain (k:=k) (η:=η) (ξ:=ξ) hs hs1 hj hzL false false hL).2.2.2.2.2
  have cnt := normalized_smallB_count_from_axis_witnesses (I:=D) (DR.2.inter DL.2) (DR.1.inter DL.1)
    hs hj hk hη hξ h1 hδ
    (fun r hr => Classical.choice (supply zR hzR true hR r hr.1))
    (fun r hr => Classical.choice (supply zL hzL false hL r hr.2))
  have H := cnt m.width n.width k'.width ⟨⟨rm.1,lm.1⟩,rm.2.trans lm.2.symm⟩
    ⟨⟨rn.1,ln.1⟩,rn.2.trans ln.2.symm⟩ ⟨⟨rk.1,lk.1⟩,rk.2.trans lk.2.symm⟩
  have pinj := Set.image_injective.mpr (normalizedTransformation_injective k η ξ false)
  rcases H with H|H|H
  · left; apply pinj; rw [←hγ,←hδ']; exact S.width_injective J J' Pγ Pδ (by simpa [hBp,hAp,hBq,hAq,CycleMatch.width] using H)
  · right; left; apply pinj; rw [←hγ,←hε]; exact S.width_injective J J'' Pγ Pε (by simpa [hBp,hAp,hBe,hAe,CycleMatch.width] using H)
  · right; right; apply pinj; rw [←hδ',←hε]; exact S.width_injective J' J'' Pδ Pε (by simpa [hBq,hAq,hBe,hAe,CycleMatch.width] using H)
end
end Perko.Standard
