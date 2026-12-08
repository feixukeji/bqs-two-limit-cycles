import Perko.PotentialProfiles

namespace Perko.Standard
open Set

/-- The zero-base scalar witness from a geometric half-orbit. At the two
terminal points continuity is enough; derivatives are specified on the open
ordinate interval, where the potential change is nonsingular. -/
structure ScalarArc (φ : ℝ → ℝ) (a b : ℝ) where
  u : ℝ → ℝ
  continuous : ContinuousOn u (Icc a b)
  lower : u a = 0
  upper : u b = 0
  positive : ∀ y ∈ Ioo a b, 0 < u y
  equation : ∀ y ∈ Ioo a b, HasDerivAt u (φ (u y)-y) y

structure ScalarMatch (plus minus : ℝ → ℝ) where
  A : ℝ
  B : ℝ
  Aneg : A < 0
  Bpos : 0 < B
  R : ScalarArc plus A B
  L : ScalarArc minus A B

noncomputable def ScalarMatch.width {plus minus : ℝ → ℝ} (m : ScalarMatch plus minus) : ℝ :=
  (m.B-m.A)/2

noncomputable def ScalarMatch.midpoint {plus minus : ℝ → ℝ} (m : ScalarMatch plus minus) : ℝ :=
  (m.B+m.A)/2

noncomputable def Setup.scalarArc {F g V : ℝ → ℝ} {I : Set ℝ} (S : Setup F g V I)
    {a b : ℝ} {side : Bool} (arc : AxisArm F V I a b side) :
    ScalarArc (profile F V I side) a b :=
  ⟨V ∘ arc.z,
    (show ContinuousOn V I from fun z hz => (S.potential z hz).continuousAt.continuousWithinAt)
      |>.comp arc.z_cont arc.lives,
    (S.arm_energy_endpoints arc).1, (S.arm_energy_endpoints arc).2,
    fun y hy => S.arm_energy_positive arc y hy, S.arm_profile_ode arc⟩

noncomputable def Setup.scalarMatch {F g V : ℝ → ℝ} {I : Set ℝ}
    (S : Setup F g V I) {C : Set Perko.Plane} (M : CycleMatch F V I C) :
    ScalarMatch (profile F V I true) (profile F V I false) :=
  ⟨M.A,M.B,M.Aneg,M.Bpos,S.scalarArc M.R,S.scalarArc M.L⟩

@[simp] theorem Setup.scalarMatch_width {F g V : ℝ → ℝ} {I : Set ℝ}
    (S : Setup F g V I) {C : Set Perko.Plane} (M : CycleMatch F V I C) :
    (S.scalarMatch M).width = M.width := rfl

/-- It is enough that the axis matching equation counts these scalar
witnesses, even if some extra scalar witnesses do not come from real orbits. -/
theorem Setup.atMostTwo_of_scalar {F g V : ℝ → ℝ} {I : Set ℝ} (S : Setup F g V I)
    (h : Perko.AtMostTwo (fun r =>
      ∃ m : ScalarMatch (profile F V I true) (profile F V I false), m.width = r)) :
    Perko.AtMostTwo (fun C => Perko.IsPeriodicOrbit (field F g) C ∧ C ⊆ InStrip I) :=
  S.atMostTwo_of_match _ h (fun _ M => ⟨S.scalarMatch M,S.scalarMatch_width M⟩)

/-- Same counting reduction for the original (6.1), using the actual
potential and actual forward or reverse damping primitive. -/
theorem normalized_atMostTwo_of_scalar {s j k η ξ : ℝ}
    (hs : 0 < s) (hs1 : s < 1) (hj : 0 < j) (rev : Bool) :
    let F := fun z => if rev then primitiveF k η ξ z else -primitiveF k η ξ z
    let V := potentialV s j
    let I := Ioi s
    Perko.AtMostTwo (fun r =>
      ∃ m : ScalarMatch (profile F V I true) (profile F V I false), m.width = r) →
    Perko.AtMostTwo (fun C =>
      Perko.IsPeriodicOrbit (standardField s j k η ξ) C ∧ C ⊆ InStrip I) := by
  intro F V I h
  have S := normalized_setup (k:=k) (η:=η) (ξ:=ξ) hs hs1 hj rev
  exact normalized_atMostTwo_of_match hs hs1 hj rev _ h
    (fun _ M => ⟨S.scalarMatch M,S.scalarMatch_width M⟩)


open Filter
open scoped Topology

/-- Every actual scalar arc has the expected transverse derivative at the lower
endpoint, although the inverse potential itself need not be differentiable there. -/
theorem Setup.arm_lower_deriv {F g V : ℝ → ℝ} {I : Set ℝ} (S : Setup F g V I)
    {a b : ℝ} {side : Bool} (arm : AxisArm F V I a b side) (hab : a < b) :
    HasDerivWithinAt (V ∘ arm.z) (-a) (Ici a) a := by
  let u := V ∘ arm.z
  have hVc : ContinuousOn V I := fun z hz =>
    (S.potential z hz).continuousAt.continuousWithinAt
  have hu : ContinuousOn u (Icc a b) := hVc.comp arm.z_cont arm.lives
  have hd : DifferentiableOn ℝ u (Ioo a b) := fun y hy =>
    (arm.ode y hy).differentiableAt.differentiableWithinAt
  have hN : Ioo a b ∈ 𝓝[>] a := Ioo_mem_nhdsGT hab
  have hG : ContinuousOn (F ∘ arm.z) (Icc a b) := S.smoothF.continuousOn.comp arm.z_cont arm.lives
  have hGc : ContinuousWithinAt (F ∘ arm.z) (Ioi a) a :=
    ((hG a ⟨le_rfl,hab.le⟩).mono Ioo_subset_Icc_self).mono_of_mem_nhdsWithin hN
  have ht : Tendsto (fun y => F (arm.z y)-y) (𝓝[>] a) (𝓝 (-a)) := by
    have hh := hGc.sub continuousWithinAt_id
    change Tendsto (fun y => F (arm.z y)-y) (𝓝[>] a) (𝓝 (F (arm.z a)-a)) at hh
    rwa [arm.left,S.f1,zero_sub] at hh
  have he : (fun y => F (arm.z y)-y) =ᶠ[𝓝[>] a] deriv u :=
    Filter.mem_of_superset hN fun y hy => (arm.ode y hy).deriv.symm
  exact hasDerivWithinAt_Ici_of_tendsto_deriv hd
    ((hu a ⟨le_rfl,hab.le⟩).mono Ioo_subset_Icc_self) hN (ht.congr' he)

theorem Setup.arm_upper_deriv {F g V : ℝ → ℝ} {I : Set ℝ} (S : Setup F g V I)
    {a b : ℝ} {side : Bool} (arm : AxisArm F V I a b side) (hab : a < b) :
    HasDerivWithinAt (V ∘ arm.z) (-b) (Iic b) b := by
  let u := V ∘ arm.z
  have hVc : ContinuousOn V I := fun z hz =>
    (S.potential z hz).continuousAt.continuousWithinAt
  have hu : ContinuousOn u (Icc a b) := hVc.comp arm.z_cont arm.lives
  have hd : DifferentiableOn ℝ u (Ioo a b) := fun y hy =>
    (arm.ode y hy).differentiableAt.differentiableWithinAt
  have hN : Ioo a b ∈ 𝓝[<] b := Ioo_mem_nhdsLT hab
  have hG : ContinuousOn (F ∘ arm.z) (Icc a b) := S.smoothF.continuousOn.comp arm.z_cont arm.lives
  have hGc : ContinuousWithinAt (F ∘ arm.z) (Iio b) b :=
    ((hG b ⟨hab.le,le_rfl⟩).mono Ioo_subset_Icc_self).mono_of_mem_nhdsWithin hN
  have ht : Tendsto (fun y => F (arm.z y)-y) (𝓝[<] b) (𝓝 (-b)) := by
    have hh := hGc.sub continuousWithinAt_id
    change Tendsto (fun y => F (arm.z y)-y) (𝓝[<] b) (𝓝 (F (arm.z b)-b)) at hh
    rwa [arm.rightEnd,S.f1,zero_sub] at hh
  have he : (fun y => F (arm.z y)-y) =ᶠ[𝓝[<] b] deriv u :=
    Filter.mem_of_superset hN fun y hy => (arm.ode y hy).deriv.symm
  exact hasDerivWithinAt_Iic_of_tendsto_deriv hd
    ((hu b ⟨hab.le,le_rfl⟩).mono Ioo_subset_Icc_self) hN (ht.congr' he)


/-- If every zero of the derivative crosses downward, it has at most one
zero. This local form uses only continuity within the interior interval. -/
private theorem derivative_zero_unique {d : ℝ → ℝ} {a b : ℝ}
    (hD : ContinuousOn d (Ioo a b))
    (hDown : ∀ x ∈ Ioo a b, d x = 0 → HasDerivAt d (-1) x)
    {x y : ℝ} (hx : x ∈ Ioo a b) (hy : y ∈ Ioo a b)
    (hxy : x < y) (hx0 : d x = 0) (hy0 : d y = 0) : False := by
  let f := -d
  have hxD : HasDerivAt f 1 x := by
    convert (hDown x hx hx0).neg using 1; rfl
  have hyD : HasDerivAt f 1 y := by
    convert (hDown y hy hy0).neg using 1; rfl
  have hxZ : f x = 0 := by simp [f,hx0]
  have hyZ : f y = 0 := by simp [f,hy0]
  have hR := (Geometry.derivative_pos_zero_sign hxZ hxD zero_lt_one).1
  have hL := (Geometry.derivative_pos_zero_sign hyZ hyD zero_lt_one).2
  obtain ⟨p,hp,hpI⟩ := (hR.and (Ioo_mem_nhdsGT hxy)).exists
  obtain ⟨q,hq,hqI⟩ := (hL.and (Ioo_mem_nhdsLT hpI.2)).exists
  have hsub : Icc p q ⊆ Ioo a b := fun t ht =>
    ⟨hx.1.trans (hpI.1.trans_le ht.1),ht.2.trans_lt (hqI.2.trans hy.2)⟩
  have hc : ContinuousOn f (Icc p q) := hD.neg.mono hsub
  obtain ⟨r,hr,hr0⟩ := intermediate_value_Icc' hqI.1.le hc
    (show (0:ℝ) ∈ Icc (f q) (f p) from ⟨hq.le,hp.le⟩)
  let Z := Icc p q ∩ f ⁻¹' ({0}:Set ℝ)
  have hZc : IsCompact Z := (isCompact_Icc : IsCompact (Icc p q)).of_isClosed_subset
    (hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) inter_subset_left
  obtain ⟨l,hl,hmin⟩ := hZc.exists_isLeast (show Z.Nonempty from ⟨r,hr,hr0⟩)
  have hl0 : f l = 0 := hl.2
  have hpL : p < l := lt_of_le_of_ne hl.1.1 (fun e => hp.ne' (e ▸ hl0))
  have hdl : HasDerivAt f 1 l := by
    have hz : d l = 0 := neg_eq_zero.mp hl0
    convert (hDown l (hsub hl.1) hz).neg using 1; rfl
  have hNeg := (Geometry.derivative_pos_zero_sign hl0 hdl zero_lt_one).2
  obtain ⟨m,hm,hmI⟩ := (hNeg.and (Ioo_mem_nhdsLT hpL)).exists
  have hmSub : Icc p m ⊆ Icc p q :=
    fun t ht => ⟨ht.1,ht.2.trans (hmI.2.le.trans hl.1.2)⟩
  obtain ⟨n,hn,hn0⟩ := intermediate_value_Icc' hmI.1.le (hc.mono hmSub)
    (show (0:ℝ) ∈ Icc (f m) (f p) from ⟨hm.le,hp.le⟩)
  exact (not_lt_of_ge (hmin ⟨hmSub hn,hn0⟩)) (hn.2.trans_lt hmI.2)

/-- Equivalent to the zero-base shape data of an arch, but uses only
one-sided derivatives at the two endpoints. Unlike polynomial profile
extensions, this theorem applies directly to the finite real strip. -/
theorem Setup.arm_peak {F g V : ℝ → ℝ} {I : Set ℝ} (S : Setup F g V I)
    {a b : ℝ} {side : Bool} (arm : AxisArm F V I a b side) (hab : a < b) :
    let φ := profile F V I side
    let u := V ∘ arm.z
    ∃ t > 0, φ t ∈ Ioo a b ∧ u (φ t) = t ∧
      StrictMonoOn u (Icc a (φ t)) ∧ StrictAntiOn u (Icc (φ t) b) ∧
      (∀ y ∈ Ioo a (φ t), 0 < deriv u y) ∧
      (∀ y ∈ Ioo (φ t) b, deriv u y < 0) ∧
      ∀ y ∈ Icc a b, 0 ≤ u y ∧ u y ≤ t := by
  let φ := profile F V I side
  let u := V ∘ arm.z
  let d := deriv u
  have hVc : ContinuousOn V I := fun z hz => (S.potential z hz).continuousAt.continuousWithinAt
  have hu : ContinuousOn u (Icc a b) := hVc.comp arm.z_cont arm.lives
  have hD (y : ℝ) (hy : y ∈ Ioo a b) : HasDerivAt u (φ (u y)-y) y :=
    S.arm_profile_ode arm y hy
  have hPos (y : ℝ) (hy : y ∈ Ioo a b) : 0 < u y := S.arm_energy_positive arm y hy
  have hEnds : u a = 0 ∧ u b = 0 := S.arm_energy_endpoints arm
  have hdeq (y : ℝ) (hy : y ∈ Ioo a b) : d y = F (arm.z y)-y := (arm.ode y hy).deriv
  have hDc : ContinuousOn d (Ioo a b) :=
    (((S.smoothF.continuousOn.comp arm.z_cont arm.lives).sub continuousOn_id).mono
      Ioo_subset_Icc_self).congr (fun y hy => hdeq y hy)
  have hDown (y : ℝ) (hy : y ∈ Ioo a b) (h0 : d y = 0) : HasDerivAt d (-1) y := by
    have hz : arm.z y ∈ Branch I side := by
      refine ⟨arm.lives (Ioo_subset_Icc_self hy),?_⟩
      have H := arm.side y hy
      cases side <;> exact H.le
    have hne : arm.z y ≠ 1 := by
      have H := arm.side y hy
      cases side
      · exact H.ne
      · exact H.ne'
    have hf := S.smoothF.differentiableOn one_ne_zero _ hz.1
    have hF := hf.differentiableAt (S.isOpen.mem_nhds hz.1)
    have hφ := S.profile_deriv hz hne hF.hasDerivAt
    have hu0 : HasDerivAt u 0 y := by
      have H := hD y hy
      have he : d y = φ (u y)-y := H.deriv
      rwa [← he,h0] at H
    have hh := ((hφ.comp y hu0).sub (hasDerivAt_id y))
    have E : HasDerivAt (fun w => φ (u w)-w) (-1) y := by
      convert hh using 1 <;> first | rfl | norm_num
    exact E.congr_of_eventuallyEq
      (Filter.mem_of_superset (Ioo_mem_nhds hy.1 hy.2) (fun w hw => by
        have hW : w ∈ Ioo a b := hw
        exact (hD w hW).deriv))
  obtain ⟨p,hp,hpmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab.le) hu
  have hmid : (a+b)/2 ∈ Ioo a b := ⟨by linarith,by linarith⟩
  have hp0 : 0 < u p := (hPos _ hmid).trans_le (hpmax (Ioo_subset_Icc_self hmid))
  have hp' : p ∈ Ioo a b := by
    refine ⟨lt_of_le_of_ne hp.1 ?_,lt_of_le_of_ne hp.2 ?_⟩
    · intro hh
      have H : u a = u p := congrArg u hh
      exact hp0.ne' (H.symm.trans hEnds.1)
    · intro hh
      exact hp0.ne' ((congrArg u hh).trans hEnds.2)
  have hmax := hpmax.isLocalMax (Icc_mem_nhds hp'.1 hp'.2)
  have hpD : φ (u p)-p = 0 := hmax.hasDerivAt_eq_zero (hD p hp')
  have hp0D : d p = 0 := (hD p hp').deriv.trans hpD
  have heq : φ (u p) = p := sub_eq_zero.mp hpD
  have hleft (y : ℝ) (hy : y ∈ Ioo a p) : 0 < d y := by
    have hy' : y ∈ Ioo a b := ⟨hy.1,hy.2.trans hp'.2⟩
    have hneq (z : ℝ) (hz : z ∈ Ioo a p) : d z ≠ 0 :=
      fun h0 => derivative_zero_unique hDc hDown ⟨hz.1,hz.2.trans hp'.2⟩ hp' hz.2 h0 hp0D
    by_contra! H
    have Hlt := lt_of_le_of_ne H (hneq y hy)
    have hDp := (hDown p hp' hp0D).neg
    have hn : HasDerivAt (-d) 1 p := by convert hDp using 1; rfl
    have hh := (Geometry.derivative_pos_zero_sign (show (-d) p = 0 by simp [hp0D]) hn zero_lt_one).2
    obtain ⟨z,hz,hzI⟩ := (hh.and (Ioo_mem_nhdsLT hy.2)).exists
    have hzc : 0 < d z := neg_neg_iff_pos.mp hz
    have hs : Icc y z ⊆ Ioo a b :=
      fun w hw => ⟨hy.1.trans_le hw.1,hw.2.trans_lt (hzI.2.trans hp'.2)⟩
    obtain ⟨w,hw,hw0⟩ := intermediate_value_Icc hzI.1.le (hDc.mono hs)
      (show 0 ∈ Icc (d y) (d z) from ⟨Hlt.le,hzc.le⟩)
    exact hneq w ⟨hy.1.trans_le hw.1,hw.2.trans_lt hzI.2⟩ hw0
  have hright (y : ℝ) (hy : y ∈ Ioo p b) : d y < 0 := by
    have hneq (z : ℝ) (hz : z ∈ Ioo p b) : d z ≠ 0 :=
      fun h0 => derivative_zero_unique hDc hDown hp' ⟨hp'.1.trans hz.1,hz.2⟩ hz.1 hp0D h0
    by_contra! H
    have Hlt := lt_of_le_of_ne H (hneq y hy).symm
    have hDp := (hDown p hp' hp0D).neg
    have hn : HasDerivAt (-d) 1 p := by convert hDp using 1; rfl
    have hh := (Geometry.derivative_pos_zero_sign (show (-d) p = 0 by simp [hp0D]) hn zero_lt_one).1
    obtain ⟨z,hz,hzI⟩ := (hh.and (Ioo_mem_nhdsGT hy.1)).exists
    have hzc : d z < 0 := neg_pos.mp hz
    have hs : Icc z y ⊆ Ioo a b :=
      fun w hw => ⟨hp'.1.trans (hzI.1.trans_le hw.1),hw.2.trans_lt hy.2⟩
    obtain ⟨w,hw,hw0⟩ := intermediate_value_Icc hzI.2.le (hDc.mono hs)
      (show 0 ∈ Icc (d z) (d y) from ⟨hzc.le,Hlt.le⟩)
    exact hneq w ⟨hzI.1.trans_le hw.1,hw.2.trans_lt hy.2⟩ hw0
  change ∃ t > 0, φ t ∈ Ioo a b ∧ u (φ t) = t ∧
    StrictMonoOn u (Icc a (φ t)) ∧ StrictAntiOn u (Icc (φ t) b) ∧
      (∀ y ∈ Ioo a (φ t), 0 < deriv u y) ∧
      (∀ y ∈ Ioo (φ t) b, deriv u y < 0) ∧
      ∀ y ∈ Icc a b, 0 ≤ u y ∧ u y ≤ t
  refine ⟨u p,hp0,?_,?_,?_,?_,?_,?_,?_⟩
  · rwa [heq]
  · rw [heq]
  · rw [heq]
    exact strictMonoOn_of_deriv_pos (convex_Icc _ _) (hu.mono (Icc_subset_Icc_right hp'.2.le))
      (by simpa only [interior_Icc] using hleft)
  · rw [heq]
    exact strictAntiOn_of_deriv_neg (convex_Icc _ _) (hu.mono (Icc_subset_Icc_left hp'.1.le))
      (by simpa only [interior_Icc] using hright)
  · rw [heq]; exact hleft
  · rw [heq]; exact hright
  · intro y hy
    refine ⟨?_,hpmax hy⟩
    rcases lt_or_eq_of_le hy.1 with h₁|h₁
    · rcases lt_or_eq_of_le hy.2 with h₂|h₂
      · exact (hPos y ⟨h₁,h₂⟩).le
      · rw [h₂,hEnds.2]
    · rw [← h₁,hEnds.1]


/-- A full arch at base zero with genuinely transverse endpoints.
This is the scalar arch witness needed by section 5, with derivatives
specified one-sided at its domain endpoints. -/
structure IsAxisArch (φ u : ℝ → ℝ) (t a b : ℝ) : Prop where
  continuous : ContinuousOn u (Icc a b)
  top_pos : 0 < t
  peak_mem : φ t ∈ Ioo a b
  peak : u (φ t) = t
  lower : u a = 0
  upper : u b = 0
  lowerTransverse : a < 0
  upperTransverse : 0 < b
  lowerDerivative : HasDerivWithinAt u (-a) (Ici a) a
  upperDerivative : HasDerivWithinAt u (-b) (Iic b) b
  equation : ∀ y ∈ Ioo a b, HasDerivAt u (φ (u y)-y) y
  range_mem : ∀ y ∈ Icc a b, 0 ≤ u y ∧ u y ≤ t
  inc : StrictMonoOn u (Icc a (φ t))
  dec : StrictAntiOn u (Icc (φ t) b)
  incDer : ∀ y ∈ Ioo a (φ t), 0 < deriv u y
  decDer : ∀ y ∈ Ioo (φ t) b, deriv u y < 0

theorem Setup.arm_isAxisArch {F g V : ℝ → ℝ} {I : Set ℝ} (S : Setup F g V I)
    {a b : ℝ} {side : Bool} (arm : AxisArm F V I a b side)
    (ha : a < 0) (hb : 0 < b) :
    ∃ t, IsAxisArch (profile F V I side) (V ∘ arm.z) t a b := by
  have hab := ha.trans hb
  obtain ⟨t,ht,hm,hp,hi,hd,hid,hdd,hr⟩ := S.arm_peak arm hab
  let arc := S.scalarArc arm
  exact ⟨t,⟨arc.continuous,ht,hm,hp,arc.lower,arc.upper,ha,hb,
    S.arm_lower_deriv arm hab,S.arm_upper_deriv arm hab,arc.equation,hr,hi,hd,hid,hdd⟩⟩

/-- The two bona fide axis arches associated to each geometric periodic
orbit, without claiming that every scalar half-width is attained. -/
theorem Setup.cycle_scalar_arches {F g V : ℝ → ℝ} {I : Set ℝ} (S : Setup F g V I)
    {C : Set Perko.Plane} (P : Perko.IsPeriodicOrbit (field F g) C) (hC : C ⊆ InStrip I) :
    ∃ m : ScalarMatch (profile F V I true) (profile F V I false),
      ∃ tR tL,
        IsAxisArch (profile F V I true) m.R.u tR m.A m.B ∧
        IsAxisArch (profile F V I false) m.L.u tL m.A m.B := by
  obtain ⟨γ,p,q,M,_,_⟩ := S.cycleMatch P hC
  obtain ⟨tR,hR⟩ := S.arm_isAxisArch M.R M.Aneg M.Bpos
  obtain ⟨tL,hL⟩ := S.arm_isAxisArch M.L M.Aneg M.Bpos
  exact ⟨S.scalarMatch M,tR,tL,hR,hL⟩

/-- Sharp interface for the zero-count computation: only half-widths with
transverse scalar arches on both sides need to be bounded. -/
theorem normalized_atMostTwo_of_arches {s j k η ξ : ℝ}
    (hs : 0 < s) (hs1 : s < 1) (hj : 0 < j) (rev : Bool) :
    let F := fun z => if rev then primitiveF k η ξ z else -primitiveF k η ξ z
    let V := potentialV s j
    let I := Ioi s
    let plus := profile F V I true
    let minus := profile F V I false
    Perko.AtMostTwo (fun r =>
      ∃ m : ScalarMatch plus minus, ∃ tR tL,
        IsAxisArch plus m.R.u tR m.A m.B ∧ IsAxisArch minus m.L.u tL m.A m.B ∧
        m.width = r) →
    Perko.AtMostTwo (fun C =>
      Perko.IsPeriodicOrbit (standardField s j k η ξ) C ∧ C ⊆ InStrip I) := by
  intro F V I plus minus h
  have S := normalized_setup (k:=k) (η:=η) (ξ:=ξ) hs hs1 hj rev
  apply normalized_atMostTwo_of_match hs hs1 hj rev _ h
  intro C M
  obtain ⟨tR,hR⟩ := S.arm_isAxisArch M.R M.Aneg M.Bpos
  obtain ⟨tL,hL⟩ := S.arm_isAxisArch M.L M.Aneg M.Bpos
  exact ⟨S.scalarMatch M,tR,tL,hR,hL,rfl⟩

end Perko.Standard
