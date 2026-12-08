import Perko.MatchingGeometry
import Perko.LargeB

namespace Perko.Standard
open Set Filter
open scoped Topology

def Branch (I : Set ℝ) (right : Bool) : Set ℝ :=
  {z ∈ I | if right then 1 ≤ z else z ≤ 1}

noncomputable def branchInverse (V : ℝ → ℝ) (I : Set ℝ) (right : Bool) (u : ℝ) : ℝ := by
  classical
  exact if H : ∃ z ∈ Branch I right, V z = u then Classical.choose H else 1

noncomputable def profile (F V : ℝ → ℝ) (I : Set ℝ) (right : Bool) : ℝ → ℝ :=
  F ∘ branchInverse V I right

theorem Setup.branch_mono {F g V : ℝ → ℝ} {I : Set ℝ} (S : Setup F g V I) :
    StrictMonoOn V (Branch I true) := by
  intro x hx y hy hxy
  have hsub : Icc x y ⊆ I := S.convex.ordConnected.out hx.1 hy.1
  have h1x : 1 ≤ x := hx.2
  have hm : StrictMonoOn V (Icc x y) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
    · intro z hz
      exact (S.potential _ (hsub hz)).continuousAt.continuousWithinAt
    · intro z hz
      rw [interior_Icc] at hz
      rw [(S.potential _ (hsub (Ioo_subset_Icc_self hz))).deriv]
      exact S.gRight _ (hsub (Ioo_subset_Icc_self hz)) (h1x.trans_lt hz.1)
  exact hm ⟨le_rfl,hxy.le⟩ ⟨hxy.le,le_rfl⟩ hxy

theorem Setup.branch_anti {F g V : ℝ → ℝ} {I : Set ℝ} (S : Setup F g V I) :
    StrictAntiOn V (Branch I false) := by
  intro x hx y hy hxy
  have hsub : Icc x y ⊆ I := S.convex.ordConnected.out hx.1 hy.1
  have hy1 : y ≤ 1 := hy.2
  have hm : StrictAntiOn V (Icc x y) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
    · intro z hz
      exact (S.potential _ (hsub hz)).continuousAt.continuousWithinAt
    · intro z hz
      rw [interior_Icc] at hz
      rw [(S.potential _ (hsub (Ioo_subset_Icc_self hz))).deriv]
      exact S.gLeft _ (hsub (Ioo_subset_Icc_self hz)) (hz.2.trans_le hy1)
  exact hm ⟨le_rfl,hxy.le⟩ ⟨hxy.le,le_rfl⟩ hxy

theorem Setup.branch_injective {F g V : ℝ → ℝ} {I : Set ℝ} (S : Setup F g V I) (b : Bool) :
    InjOn V (Branch I b) := by
  cases b
  · exact S.branch_anti.injOn
  · exact S.branch_mono.injOn

theorem Setup.branchInverse_value {F g V : ℝ → ℝ} {I : Set ℝ} (S : Setup F g V I)
    {right : Bool} {z : ℝ} (hz : z ∈ Branch I right) :
    branchInverse V I right (V z) = z := by
  classical
  have h : ∃ z' ∈ Branch I right, V z' = V z := ⟨z,hz,rfl⟩
  unfold branchInverse
  rw [dite_eq_left h]
  exact S.branch_injective right (Classical.choose_spec h).1 hz (Classical.choose_spec h).2

theorem Setup.branchInverse_of_one {F g V : ℝ → ℝ} {I : Set ℝ} (S : Setup F g V I)
    (right : Bool) : branchInverse V I right 0 = 1 := by
  rw [← S.v1]
  apply S.branchInverse_value
  exact ⟨S.one_mem, by cases right <;> exact le_rfl⟩

theorem Setup.profile_zero {F g V : ℝ → ℝ} {I : Set ℝ} (S : Setup F g V I)
    (right : Bool) : profile F V I right 0 = 0 := by
  unfold profile
  rw [Function.comp_apply,S.branchInverse_of_one,S.f1]

theorem Setup.potential_pos {F g V : ℝ → ℝ} {I : Set ℝ} (S : Setup F g V I)
    {z : ℝ} (hz : z ∈ I) (hne : z ≠ 1) : 0 < V z := by
  rw [← S.v1]
  rcases lt_or_gt_of_ne hne with h|h
  · exact S.branch_anti (show z ∈ Branch I false from ⟨hz,h.le⟩)
      (show (1:ℝ) ∈ Branch I false from ⟨S.one_mem,le_rfl⟩) h
  · exact S.branch_mono (show (1:ℝ) ∈ Branch I true from ⟨S.one_mem,le_rfl⟩)
      (show z ∈ Branch I true from ⟨hz,h.le⟩) h

/-- On a true section passage the scalar equation is exactly (5.2), with
the canonical profile constructed from the actual potential. -/
theorem Setup.arm_profile_ode {F g V : ℝ → ℝ} {I : Set ℝ} (S : Setup F g V I)
    {a b : ℝ} {right : Bool} (arc : AxisArm F V I a b right)
    (y : ℝ) (hy : y ∈ Ioo a b) :
    HasDerivAt (V ∘ arc.z) (profile F V I right (V (arc.z y))-y) y := by
  have hz : arc.z y ∈ Branch I right := by
    refine ⟨arc.lives (Ioo_subset_Icc_self hy),?_⟩
    have h := arc.side y hy
    cases right
    · exact h.le
    · exact h.le
  unfold profile
  rw [Function.comp_apply,S.branchInverse_value hz]
  exact arc.ode y hy

theorem Setup.arm_energy_positive {F g V : ℝ → ℝ} {I : Set ℝ} (S : Setup F g V I)
    {a b : ℝ} {right : Bool} (arc : AxisArm F V I a b right)
    (y : ℝ) (hy : y ∈ Ioo a b) : 0 < V (arc.z y) := by
  have H := arc.side y hy
  apply S.potential_pos (arc.lives (Ioo_subset_Icc_self hy))
  cases right
  · exact H.ne
  · exact H.ne'

theorem Setup.arm_energy_endpoints {F g V : ℝ → ℝ} {I : Set ℝ} (S : Setup F g V I)
    {a b : ℝ} {right : Bool} (arc : AxisArm F V I a b right) :
    (V ∘ arc.z) a = 0 ∧ (V ∘ arc.z) b = 0 := by
  simp only [Function.comp_apply,arc.left,arc.rightEnd,S.v1,and_self]

/-- The explicit profiles from the normalized rational restoring force.
Choose false for the original time, and true for time reversal. -/
theorem normalized_setup {s j k η ξ : ℝ} (hs : 0 < s) (hs1 : s < 1) (hj : 0 < j)
    (rev : Bool) :
    Setup (fun z => if rev then primitiveF k η ξ z else -primitiveF k η ξ z)
      (Perko.Residues.g s j) (potentialV s j) (Ioi s) := by
  open Perko.Residues in
  let I := Ioi s
  let F := primitiveF k η ξ
  let G := g s j
  let b := damping k η ξ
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
  refine ⟨hI,convex_Ioi s,hs1,?_,hgD,?_,by simp [g],
    by simp [potentialV],?_,?_,?_⟩
  · cases rev
    · exact hF.neg
    · exact hF
  · cases rev <;> simp [primitiveF]
  · intro z hz hz1
    have hb0 : 0 < z := hs.trans hz
    unfold g
    exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos
      (mul_neg_of_neg_of_pos (sub_neg.mpr hz1) (sub_pos.mpr (show s < z from hz)))
      (add_pos hb0 hj)) (by positivity)
  · intro z hz hz1
    have h₀ : 0 < z := hs.trans hz
    have h₁ := sub_pos.mpr hz1
    have h₂ := sub_pos.mpr (show s < z from hz)
    unfold g
    positivity
  · intro z hz
    exact potentialV_deriv (hs.trans hz)


/-- At any strictly positive attained potential, the inverse is genuinely local
and smooth to first order; no extension across either strip boundary is used. -/
theorem Setup.branchInverse_deriv {F g V : ℝ → ℝ} {I : Set ℝ}
    (S : Setup F g V I) {right : Bool} {z : ℝ}
    (hz : z ∈ Branch I right) (hne : z ≠ 1) :
    HasDerivAt (branchInverse V I right) (g z)⁻¹ (V z) := by
  let H := Branch I right
  have hzI : z ∈ I := hz.1
  have hN : H ∈ 𝓝 z := by
    cases right
    · have hz1 : z < 1 := lt_of_le_of_ne hz.2 hne
      exact Filter.inter_mem (S.isOpen.mem_nhds hzI) (Iic_mem_nhds hz1)
    · have hz1 : 1 < z := lt_of_le_of_ne hz.2 hne.symm
      exact Filter.inter_mem (S.isOpen.mem_nhds hzI) (Ici_mem_nhds hz1)
  have hg : g z ≠ 0 := by
    rcases lt_or_gt_of_ne hne with h|h
    · exact (S.gLeft _ hzI h).ne
    · exact (S.gRight _ hzI h).ne'
  have hgD := S.potential z hzI
  rcases lt_or_gt_of_ne hg with h|h
  · obtain ⟨a,b,_,hNab,hab⟩ := exists_Icc_mem_subset_of_mem_nhds hN
    have hzab : z ∈ Ioo a b := by
      rw [← interior_Icc]
      exact mem_interior_iff_mem_nhds.mpr hNab
    have ha := hzab.1
    have hb := hzab.2
    let τ (x : ℝ) := -x
    have hτ : Continuous τ := continuous_neg
    have hm : StrictMonoOn (V ∘ τ) (Icc (-b) (-a)) := by
      intro x hx y hy hxy
      have hy' : -y ∈ Icc a b := ⟨by linarith [hy.2],by linarith [hy.1]⟩
      have hx' : -x ∈ Icc a b := ⟨by linarith [hx.2],by linarith [hx.1]⟩
      have hr : right = false := by
        cases right
        · rfl
        · have h1 : 1 < z := lt_of_le_of_ne hz.2 hne.symm
          exact False.elim ((S.gRight _ hzI h1).not_gt h)
      subst right
      exact S.branch_anti (hab hy') (hab hx') (neg_lt_neg hxy)
    have hcV : ContinuousOn V I := fun x hx => (S.potential x hx).continuousAt.continuousWithinAt
    have hc : ContinuousOn (V ∘ τ) (Icc (-b) (-a)) := by
      apply hcV.comp hτ.continuousOn
      intro t ht
      exact (hab (show -t ∈ Icc a b from ⟨by linarith [ht.2],by linarith [ht.1]⟩)).1
    have hlt : -b < -a := neg_lt_neg (ha.trans hb)
    obtain ⟨w,hwc,hw,_,_⟩ := intervalInverse hlt hc hm
      (show V (τ (-b)) = V b by simp [τ]) (show V (τ (-a)) = V a by simp [τ])
    have hneg : -z ∈ Ioo (-b) (-a) := ⟨neg_lt_neg hb,neg_lt_neg ha⟩
    have hE : V z ∈ Ioo (V b) (V a) := by
      have hlow := hm (show -b ∈ Icc (-b) (-a) from ⟨le_rfl,hlt.le⟩)
        (Ioo_subset_Icc_self hneg) hneg.1
      have hhi := hm (Ioo_subset_Icc_self hneg)
        (show -a ∈ Icc (-b) (-a) from ⟨hlt.le,le_rfl⟩) hneg.2
      exact ⟨by simpa [τ] using hlow,by simpa [τ] using hhi⟩
    have heN := Icc_mem_nhds hE.1 hE.2
    have hEq (u : ℝ) (hu : u ∈ Icc (V b) (V a)) : branchInverse V I right u = -w u := by
      obtain ⟨hww,hwu⟩ := hw u hu
      have hbranch : -w u ∈ Branch I right :=
        hab ⟨by linarith [hww.2],by linarith [hww.1]⟩
      calc
        branchInverse V I right u = branchInverse V I right (V (-w u)) := by
          congr 1
          exact hwu.symm
        _ = -w u := S.branchInverse_value hbranch
    have hC : ContinuousAt (branchInverse V I right) (V z) :=
      ((hwc.neg _ (Ioo_subset_Icc_self hE)).continuousAt heN).congr
        (Filter.mem_of_superset heN fun u hu => (hEq u hu).symm)
    exact HasDerivAt.of_local_left_inverse hC (by rw [S.branchInverse_value hz]; exact hgD) hg
      (Filter.mem_of_superset heN fun u hu => by
        change V (branchInverse V I right u) = u
        rw [hEq u hu]
        exact (hw u hu).2)
  · obtain ⟨a,b,_,hNab,hab⟩ := exists_Icc_mem_subset_of_mem_nhds hN
    have hzab : z ∈ Ioo a b := by
      rw [← interior_Icc]
      exact mem_interior_iff_mem_nhds.mpr hNab
    have ha := hzab.1
    have hb := hzab.2
    have hr : right = true := by
      cases right
      · have h1 : z < 1 := lt_of_le_of_ne hz.2 hne
        exact False.elim ((S.gLeft _ hzI h1).not_gt h)
      · rfl
    have hm : StrictMonoOn V (Icc a b) := by
      change Icc a b ⊆ Branch I right at hab
      rw [hr] at hab
      exact S.branch_mono.mono hab
    have hc : ContinuousOn V (Icc a b) :=
      fun x hx => (S.potential x (hab hx).1).continuousAt.continuousWithinAt
    obtain ⟨w,hwc,hw,_,_⟩ := intervalInverse (ha.trans hb) hc hm rfl rfl
    have hE : V z ∈ Ioo (V a) (V b) :=
      ⟨hm ⟨le_rfl,(ha.trans hb).le⟩ ⟨ha.le,hb.le⟩ ha,
        hm ⟨ha.le,hb.le⟩ ⟨(ha.trans hb).le,le_rfl⟩ hb⟩
    have heN := Icc_mem_nhds hE.1 hE.2
    have hEq (u : ℝ) (hu : u ∈ Icc (V a) (V b)) : branchInverse V I right u = w u := by
      obtain ⟨hww,hwu⟩ := hw u hu
      calc
        branchInverse V I right u = branchInverse V I right (V (w u)) := congrArg _ hwu.symm
        _ = w u := S.branchInverse_value (hab hww)
    have hC : ContinuousAt (branchInverse V I right) (V z) :=
      ((hwc _ (Ioo_subset_Icc_self hE)).continuousAt heN).congr
        (Filter.mem_of_superset heN fun u hu => (hEq u hu).symm)
    exact HasDerivAt.of_local_left_inverse hC (by rw [S.branchInverse_value hz]; exact hgD) hg
      (Filter.mem_of_superset heN fun u hu => by
        change V (branchInverse V I right u) = u
        rw [hEq u hu]
        exact (hw u hu).2)

theorem Setup.profile_deriv {F g V : ℝ → ℝ} {I : Set ℝ} (S : Setup F g V I)
    {right : Bool} {z f : ℝ} (hz : z ∈ Branch I right) (hne : z ≠ 1)
    (hFz : HasDerivAt F f z) :
    HasDerivAt (profile F V I right) (f / g z) (V z) := by
  rw [div_eq_mul_inv]
  have hFz' : HasDerivAt F f (branchInverse V I right (V z)) := by
    rwa [S.branchInverse_value hz]
  exact hFz'.comp _ (S.branchInverse_deriv hz hne)


/-- The spatial map used in (6.2), monotonically invertible at every ordinate. -/
noncomputable def normalizedTransformation (k η ξ : ℝ) (rev : Bool) (p : Perko.Plane) :
    Perko.Plane :=
  (p.1, if rev then -p.2 + primitiveF k η ξ p.1 else p.2 - primitiveF k η ξ p.1)

theorem normalizedTransformation_injective (k η ξ : ℝ) (rev : Bool) :
    Function.Injective (normalizedTransformation k η ξ rev) := by
  intro p q h
  have h1 : p.1 = q.1 := by
    have H : (normalizedTransformation k η ξ rev p).1 =
      (normalizedTransformation k η ξ rev q).1 := congrArg Prod.fst h
    exact H
  have h2 := congrArg Prod.snd h
  change (if rev then -p.2 + primitiveF k η ξ p.1 else p.2 - primitiveF k η ξ p.1) =
    (if rev then -q.2 + primitiveF k η ξ q.1 else q.2 - primitiveF k η ξ q.1) at h2
  rw [h1] at h2
  apply Prod.ext h1
  cases rev <;> simp only [Bool.false_eq_true, ↓reduceIte] at h2 <;> linarith

theorem normalized_periodic_image {s j k η ξ : ℝ} {C : Set Perko.Plane}
    (hs : 0 < s) (rev : Bool) (hC : C ⊆ InStrip (Ioi s))
    (P : Perko.IsPeriodicOrbit (standardField s j k η ξ) C) :
    let F := fun z => if rev then primitiveF k η ξ z else -primitiveF k η ξ z
    Perko.IsPeriodicOrbit (field F (Perko.Residues.g s j)) (normalizedTransformation k η ξ rev '' C) ∧
      normalizedTransformation k η ξ rev '' C ⊆ InStrip (Ioi s) := by
  obtain ⟨γ,T,hT,hper,sol,⟨n,hn⟩,rfl⟩ := P
  let F := primitiveF k η ξ
  let b := Perko.Residues.damping k η ξ
  let g := Perko.Residues.g s j
  let θ := normalizedTransformation k η ξ rev
  let τ (t : ℝ) := if rev then -t else t
  let φ := θ ∘ γ ∘ τ
  let U := fun z => if rev then F z else -F z
  have hτs : Function.Surjective τ := by
    intro t
    cases rev
    · exact ⟨t,rfl⟩
    · exact ⟨-t,neg_neg t⟩
  have hφrange : range φ = θ '' range γ := by
    show range (θ ∘ (γ ∘ τ)) = θ '' range γ
    rw [range_comp,range_comp,hτs.range_eq,image_univ]
  have hφT : Function.Periodic φ T := by
    intro t
    have hh : γ (τ (t+T)) = γ (τ t) := by
      cases rev
      · exact hper t
      · change γ (-(t+T)) = γ (-t)
        rw [neg_add]
        exact hper.neg (-t)
    exact congrArg θ hh
  have hφd : Perko.Solves (field U g) φ := by
    intro t
    let z (t : ℝ) := (γ (τ t)).1
    let v (t : ℝ) := (γ (τ t)).2
    have hzpos : 0 < z t := hs.trans (hC (mem_range_self (τ t)))
    have hzD₀ : HasDerivAt (fun u => (γ u).1) (v t) (τ t) := by
      simpa [standardField,v] using (sol (τ t)).hasFDerivAt.fst.hasDerivAt
    have hvD₀ : HasDerivAt (fun u => (γ u).2) (-g (z t)+b (z t)*v t) (τ t) := by
      simpa [standardField,g,b,z,v] using (sol (τ t)).hasFDerivAt.snd.hasDerivAt
    have hFz : HasDerivAt F (b (z t)) (z t) := primitiveF_deriv hzpos
    cases rev
    · have hzD : HasDerivAt z (v t) t := hzD₀
      have hvD : HasDerivAt v (-g (z t)+b (z t)*v t) t := hvD₀
      have h := hzD.prodMk (hvD.sub (hFz.comp t hzD))
      convert h using 1
      · rfl
      · change (v t-F (z t)- -F (z t), -g (z t)) =
          (v t, -g (z t)+b (z t)*v t-b (z t)*v t)
        simp
    · have ht : HasDerivAt τ (-1) t := (hasDerivAt_id t).neg
      have hzD : HasDerivAt z (-v t) t := by
        convert hzD₀.comp t ht using 1
        · rfl
        · ring
      have hvD : HasDerivAt v ((-g (z t)+b (z t)*v t) * -1) t := by
        convert hvD₀.comp t ht using 1
        rfl
      have h := hzD.prodMk (hvD.neg.add (hFz.comp t hzD))
      convert h using 1
      · rfl
      · change (-v t+F (z t)-F (z t), -g (z t)) =
          (-v t, -((-g (z t)+b (z t)*v t) * -1)+b (z t)* -v t)
        exact Prod.ext (by ring) (by ring)
  obtain ⟨u,hu⟩ := hτs n
  have hτ0 : τ 0 = 0 := by cases rev <;> simp [τ]
  have hφn : φ u ≠ φ 0 := by
    intro h
    apply hn
    have H := normalizedTransformation_injective k η ξ rev h
    change γ (τ u) = γ (τ 0) at H
    rwa [hu,hτ0] at H
  refine ⟨⟨φ,T,hT,hφT,hφd,⟨u,hφn⟩,hφrange⟩,?_⟩
  rintro q ⟨p,hp,rfl⟩
  have h1 : (θ p).1 = p.1 := rfl
  change (θ p).1 ∈ Ioi s
  rw [h1]
  exact hC hp

/-- The geometric bridge transports a width-count theorem to the actual
normalized standard equation (6.1), in either of the time orientations. -/
theorem normalized_atMostTwo_of_match {s j k η ξ : ℝ}
    (hs : 0 < s) (hs1 : s < 1) (hj : 0 < j) (rev : Bool)
    (widthOK : ℝ → Prop) (hcount : Perko.AtMostTwo widthOK)
    (hW : ∀ C (m : CycleMatch
      (fun z => if rev then primitiveF k η ξ z else -primitiveF k η ξ z)
      (potentialV s j) (Ioi s) C), widthOK m.width) :
    Perko.AtMostTwo (fun C =>
      Perko.IsPeriodicOrbit (standardField s j k η ξ) C ∧ C ⊆ InStrip (Ioi s)) := by
  intro A B C hA hB hC
  let P := normalizedTransformation k η ξ rev
  have hin := normalizedTransformation_injective k η ξ rev
  have hl := (normalized_setup (k:=k) (η:=η) (ξ:=ξ) hs hs1 hj rev).atMostTwo_of_match widthOK hcount hW
  rcases hl (P '' A) (P '' B) (P '' C)
    (normalized_periodic_image hs rev hA.2 hA.1)
    (normalized_periodic_image hs rev hB.2 hB.1)
    (normalized_periodic_image hs rev hC.2 hC.1) with H|H|H
  · exact Or.inl (hin.image_injective H)
  · exact Or.inr (Or.inl (hin.image_injective H))
  · exact Or.inr (Or.inr (hin.image_injective H))

end Perko.Standard
