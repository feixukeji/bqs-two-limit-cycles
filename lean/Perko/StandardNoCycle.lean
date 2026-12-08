import Perko.NoUpperCycle

namespace Perko.Standard
open Set Filter
open scoped Topology

noncomputable def field (F g : ℝ → ℝ) : Perko.Field :=
  fun p => (p.2 - F p.1, -g p.1)

structure AxisArm (F V : ℝ → ℝ) (I : Set ℝ) (lo hi : ℝ) (right : Bool) where
  z : ℝ → ℝ
  z_cont : ContinuousOn z (Icc lo hi)
  lives : MapsTo z (Icc lo hi) I
  left : z lo = 1
  rightEnd : z hi = 1
  side : ∀ y ∈ Ioo lo hi, if right then 1 < z y else z y < 1
  ode : ∀ y ∈ Ioo lo hi, HasDerivAt (V ∘ z) (F (z y)-y) y

/-- Compact interval inversion, continuous also at the endpoints. -/
theorem intervalInverse {t0 t1 a b : ℝ} {f : ℝ → ℝ}
    (ht : t0 < t1) (hf : ContinuousOn f (Icc t0 t1))
    (hm : StrictMonoOn f (Icc t0 t1)) (h0 : f t0 = a) (h1 : f t1 = b) :
    ∃ w : ℝ → ℝ, ContinuousOn w (Icc a b) ∧
      (∀ y ∈ Icc a b, w y ∈ Icc t0 t1 ∧ f (w y) = y) ∧
      w a = t0 ∧ w b = t1 := by
  have ht0 : t0 ∈ Icc t0 t1 := ⟨le_rfl,ht.le⟩
  have ht1 : t1 ∈ Icc t0 t1 := ⟨ht.le,le_rfl⟩
  have hab : a < b := by simpa only [h0,h1] using hm ht0 ht1 ht
  let e (t : Icc t0 t1) : Icc a b :=
    ⟨f t, ⟨h0 ▸ hm.monotoneOn ht0 t.2 t.2.1,h1 ▸ hm.monotoneOn t.2 ht1 t.2.2⟩⟩
  have hei : Function.Injective e := fun x y h =>
    Subtype.ext (hm.injOn x.2 y.2 (congrArg Subtype.val h))
  have hes : Function.Surjective e := by
    intro y
    obtain ⟨t,ht',hft⟩ := intermediate_value_Icc ht.le hf
      (show (y:ℝ) ∈ Icc (f t0) (f t1) by rw [h0,h1]; exact y.2)
    exact ⟨⟨t,ht'⟩,Subtype.ext hft⟩
  let eq := Equiv.ofBijective e ⟨hei,hes⟩
  have hc : Continuous eq := (continuousOn_iff_continuous_domRestrict.mp hf).subtype_mk _
  let : CompactSpace (Icc t0 t1) := isCompact_iff_compactSpace.mp isCompact_Icc
  let hom := hc.homeoOfEquivCompactToT2
  let w (y : ℝ) : ℝ := if hy : y ∈ Icc a b then (hom.symm ⟨y,hy⟩ : ℝ) else t0
  have hw (y : ℝ) (hy : y ∈ Icc a b) : w y ∈ Icc t0 t1 ∧ f (w y) = y := by
    simp only [w,dite_eq_left hy]
    exact ⟨(hom.symm ⟨y,hy⟩).2,congrArg Subtype.val (hom.apply_symm_apply ⟨y,hy⟩)⟩
  have hcont : ContinuousOn w (Icc a b) := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    have H := continuous_subtype_val.comp hom.symm.continuous
    convert H using 1
    ext y
    change w (y:ℝ) = (hom.symm y : ℝ)
    simp only [w,dite_eq_left y.2]
  exact ⟨w,hcont,hw,
    hm.injOn (hw a ⟨le_rfl,hab.le⟩).1 ht0 ((hw a ⟨le_rfl,hab.le⟩).2.trans h0.symm),
    hm.injOn (hw b ⟨hab.le,le_rfl⟩).1 ht1 ((hw b ⟨hab.le,le_rfl⟩).2.trans h1.symm)⟩

/-- An actual time arc, optionally reversed, gives a graph over the section ordinate. -/
private theorem makeAxisArm {F g V x y : ℝ → ℝ} {t0 t1 lo hi ε : ℝ} {right : Bool} {I : Set ℝ}
    (ht : t0 < t1)
    (hx : ContinuousOn x (Icc t0 t1)) (hy : ContinuousOn y (Icc t0 t1))
    (hxI : MapsTo x (Icc t0 t1) I)
    (hy0 : y t0 = lo) (hy1 : y t1 = hi)
    (hx0 : x t0 = 1) (hx1 : x t1 = 1)
    (hxside : ∀ t ∈ Ioo t0 t1, if right then 1 < x t else x t < 1)
    (hxD : ∀ t ∈ Ioo t0 t1, HasDerivAt x (ε*(y t-F (x t))) t)
    (hyD : ∀ t ∈ Ioo t0 t1, HasDerivAt y (-ε*g (x t)) t)
    (hVp : ∀ t ∈ Ioo t0 t1, HasDerivAt V (g (x t)) (x t))
    (hpos : ∀ t ∈ Ioo t0 t1, 0 < -ε*g (x t)) :
    Nonempty (AxisArm F V I lo hi right) := by
  have hm : StrictMonoOn y (Icc t0 t1) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc t0 t1) hy
    intro t ht'
    rw [interior_Icc] at ht'
    rw [(hyD t ht').deriv]
    exact hpos t ht'
  obtain ⟨w,hwc,hw,hw0,hw1⟩ := intervalInverse ht hy hm hy0 hy1
  have hwmin (u : ℝ) (hu : u ∈ Ioo lo hi) : w u ∈ Ioo t0 t1 := by
    have hu' : u ∈ Icc lo hi := ⟨hu.1.le,hu.2.le⟩
    obtain ⟨hT,hY⟩ := hw u hu'
    refine ⟨lt_of_le_of_ne hT.1 ?_,lt_of_le_of_ne hT.2 ?_⟩
    · intro h
      rw [← h,hy0] at hY
      exact hu.1.ne hY
    · intro h
      rw [h,hy1] at hY
      exact hu.2.ne hY.symm
  refine ⟨⟨x ∘ w, hx.comp hwc (fun u hu => (hw u hu).1),
    (fun u hu => hxI (hw u hu).1),
    by simpa only [Function.comp_apply,hw0] using hx0,
    by simpa only [Function.comp_apply,hw1] using hx1,
    fun u hu => hxside (w u) (hwmin u hu),?_⟩⟩
  intro u hu
  have hu' : u ∈ Icc lo hi := ⟨hu.1.le,hu.2.le⟩
  have huN := Icc_mem_nhds hu.1 hu.2
  have hwt := hwmin u hu
  have hD := HasDerivAt.of_local_left_inverse
    ((hwc u hu').continuousAt huN) (hyD _ hwt) (hpos _ hwt).ne'
    (Filter.mem_of_superset huN (fun yy hyy => (hw yy hyy).2))
  have h := ((hVp _ hwt).comp (w u) (hxD _ hwt)).comp u hD
  convert h using 1
  · rfl
  · change F (x (w u)) - u =
      (g (x (w u)) * (ε * (y (w u)-F (x (w u))))) * (-ε*g (x (w u)))⁻¹
    rw [(hw u hu').2]
    obtain ⟨hne, hgn⟩ := mul_ne_zero_iff.mp (hpos _ hwt).ne'
    field_simp [neg_ne_zero.mp hne,hgn]
    ring


/-- A positive value cannot be followed by a nonpositive value at an interior
point if every interior zero has positive derivative. -/
private theorem preservesPos {a b p q : ℝ} {D : ℝ → ℝ}
    (hc : ContinuousOn D (Icc a b))
    (hcross : ∀ y ∈ Ioo a b, D y = 0 → ∃ d > 0, HasDerivAt D d y)
    (hp : p ∈ Ioo a b) (hq : q ∈ Ioo a b) (hpq : p < q)
    (hpD : 0 < D p) : 0 < D q := by
  by_contra! H
  have hs : Icc p q ⊆ Icc a b :=
    fun y hy => ⟨hp.1.le.trans hy.1,hy.2.trans hq.2.le⟩
  have hcont := hc.mono hs
  obtain ⟨r,hr,hDr⟩ := intermediate_value_Icc' hpq.le hcont
    (show 0 ∈ Icc (D q) (D p) from ⟨H,hpD.le⟩)
  let Z := Icc p q ∩ D ⁻¹' ({0}:Set ℝ)
  have hzc : IsCompact Z := (isCompact_Icc : IsCompact (Icc p q)).of_isClosed_subset
    (hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) inter_subset_left
  obtain ⟨s,hs0,hsleast⟩ := hzc.exists_isLeast (show Z.Nonempty from ⟨r,hr,hDr⟩)
  have hs : s ∈ Ioo a b := ⟨hp.1.trans_le hs0.1.1,hs0.1.2.trans_lt hq.2⟩
  have hsD : D s = 0 := hs0.2
  have hps : p < s := lt_of_le_of_ne hs0.1.1 (fun hh => hpD.ne' (hh ▸ hsD))
  obtain ⟨d,hd,hdD⟩ := hcross s hs hsD
  have hn := (Geometry.derivative_pos_zero_sign hsD hdD hd).2
  have hmem := Ioo_mem_nhdsLT (a:=p) (b:=s) hps
  obtain ⟨y, hyD, hy⟩ := (hn.and hmem).exists
  have hi : Icc p y ⊆ Icc p q := fun _ hz => ⟨hz.1,hz.2.trans (hy.2.le.trans hs0.1.2)⟩
  obtain ⟨m,hm,hmD⟩ := intermediate_value_Icc' hy.1.le (hcont.mono hi)
    (show 0 ∈ Icc (D y) (D p) from ⟨hyD.le,hpD.le⟩)
  exact (not_lt_of_ge (hsleast ⟨hi hm,hmD⟩)) (hm.2.trans_lt hy.2)

/-- If both arcs meet the same lower ordinate, the right arm's upper
ordinate is strictly larger than the left arm's upper ordinate. -/
theorem axisArms_upper_order {F V : ℝ → ℝ} {a bR bL : ℝ} {I : Set ℝ}
    (hFR : ∃ δ > 0, ∀ z, 1 < z → |z-1| < δ → 0 < F z)
    (hFL : ∃ δ > 0, ∀ z, z < 1 → |z-1| < δ → F z < 0)
    (hV : ContinuousOn V I) (hMin : ∀ z ∈ I, z ≠ 1 → V 1 < V z)
    (hord : ∀ zL ∈ I, ∀ zR ∈ I, zL < 1 → 1 < zR → V zL = V zR → F zL < F zR)
    (hR : a < bR)
    (r : AxisArm F V I a bR true) (l : AxisArm F V I a bL false) :
    bL < bR := by
  by_contra! hRL
  let D (y : ℝ) := V (r.z y) - V (l.z y)
  have hrc := r.z_cont
  have hlc := l.z_cont.mono (Icc_subset_Icc_right hRL)
  have hDc : ContinuousOn D (Icc a bR) :=
    (hV.comp hrc r.lives).sub (hV.comp hlc (fun _ hy => l.lives (Icc_subset_Icc_right hRL hy)))
  have hDa : D a = 0 := by simp [D,r.left,l.left]
  have hD (y : ℝ) (hy : y ∈ Ioo a bR) :
      HasDerivAt D (F (r.z y)-F (l.z y)) y := by
    have ht := (r.ode y hy).sub (l.ode y ⟨hy.1,hy.2.trans_le hRL⟩)
    convert ht using 1 <;> first | rfl | ring
  have hcross (y : ℝ) (hy : y ∈ Ioo a bR) (h0 : D y = 0) :
      ∃ d > 0, HasDerivAt D d y :=
    ⟨_,sub_pos.mpr (hord _ (l.lives ⟨hy.1.le,hy.2.le.trans hRL⟩) _ (r.lives (Ioo_subset_Icc_self hy)) (l.side y ⟨hy.1,hy.2.trans_le hRL⟩) (r.side y hy)
      (sub_eq_zero.mp h0).symm),hD y hy⟩
  obtain ⟨dr,hdr,hfr⟩ := hFR
  obtain ⟨dl,hdl,hfl⟩ := hFL
  have hn (x : ℝ) (hx : x ∈ Icc a bR) (hrx : r.z x = 1) (hlx : l.z x = 1) :
      ∃ ε > 0, ∀ y ∈ Ioo a bR, |y-x| < ε → 0 < F (r.z y) - F (l.z y) := by
    obtain ⟨er,her,hrm⟩ := Metric.continuousWithinAt_iff.mp (hrc x hx) dr hdr
    obtain ⟨el,hel,hlm⟩ := Metric.continuousWithinAt_iff.mp (hlc x hx) dl hdl
    refine ⟨min er el,lt_min her hel,?_⟩
    intro y hy hδ
    have h₁ := hrm (Ioo_subset_Icc_self hy)
      (by simpa only [Real.dist_eq] using hδ.trans_le (min_le_left er el))
    have h₂ := hlm (Ioo_subset_Icc_self hy)
      (by simpa only [Real.dist_eq] using hδ.trans_le (min_le_right er el))
    have ha := hfr _ (r.side y hy) (by simpa [hrx,Real.dist_eq] using h₁)
    have hb := hfl _ (l.side y ⟨hy.1,hy.2.trans_le hRL⟩)
      (by simpa [hlx,Real.dist_eq] using h₂)
    linarith
  obtain ⟨e,he,heD⟩ := hn a ⟨le_rfl,hR.le⟩ r.left l.left
  let p := a+min e (bR-a)/2
  have hp : p ∈ Ioo a bR := by
    have hh := lt_min he (sub_pos.mpr hR)
    exact ⟨by dsimp [p]; linarith,by dsimp [p]; linarith [min_le_right e (bR-a)]⟩
  have hpD : 0 < D p := by
    have hanti : StrictMonoOn D (Icc a p) := by
      apply strictMonoOn_of_deriv_pos (convex_Icc a p)
        (hDc.mono (Icc_subset_Icc_right hp.2.le))
      intro y hy
      rw [interior_Icc] at hy
      have hmem : y ∈ Ioo a bR := ⟨hy.1,hy.2.trans hp.2⟩
      rw [(hD y hmem).deriv]
      have hd : |y-a| < e := by
        rw [abs_of_pos (sub_pos.mpr hy.1)]
        have hh := hy.2
        dsimp [p] at hh
        linarith [min_le_left e (bR-a)]
      exact heD y hmem hd
    have hf := hanti (show a ∈ Icc a p from ⟨le_rfl,hp.1.le⟩)
      (show p ∈ Icc a p from ⟨hp.1.le,le_rfl⟩) hp.1
    simpa [hDa] using hf
  have hDpos (q : ℝ) (hq : q ∈ Ioo p bR) : 0 < D q :=
    preservesPos hDc hcross hp ⟨hp.1.trans hq.1,hq.2⟩ hq.1 hpD
  rcases lt_or_eq_of_le hRL with hne|heq
  · have hLpos : V 1 < V (l.z bR) :=
      hMin _ (l.lives ⟨hR.le,hne.le⟩) (ne_of_lt (l.side bR ⟨hR,hne⟩))
    have hbD : D bR < 0 := by simpa [D,r.rightEnd] using sub_neg.mpr hLpos
    have hs := hDc bR ⟨hR.le,le_rfl⟩
    have hbN : Icc a bR ∈ 𝓝[<] bR := Icc_mem_nhdsLT hR
    have hbC : ContinuousWithinAt D (Iio bR) bR := hs.mono_of_mem_nhdsWithin hbN
    have hbF : ∀ᶠ y in 𝓝[<] bR, D y < 0 := hbC (gt_mem_nhds hbD)
    obtain ⟨y,hy,hy'⟩ := (hbF.and (Ioo_mem_nhdsLT hp.2)).exists
    exact hy.not_gt (hDpos y hy')
  · have hLb : l.z bR = 1 := by rw [heq]; exact l.rightEnd
    have hDb : D bR = 0 := by simp [D,r.rightEnd,hLb]
    obtain ⟨ε,hε,hεD⟩ := hn bR ⟨hR.le,le_rfl⟩ r.rightEnd hLb
    let q := bR-min ε (bR-p)/2
    have hq : q ∈ Ioo p bR := by
      have hh := lt_min hε (sub_pos.mpr hp.2)
      exact ⟨by dsimp [q]; linarith [min_le_right ε (bR-p)],by dsimp [q]; linarith⟩
    have hs : StrictMonoOn D (Icc q bR) := by
      apply strictMonoOn_of_deriv_pos (convex_Icc q bR)
        (hDc.mono (Icc_subset_Icc_left (hp.1.le.trans hq.1.le)))
      intro y hy
      rw [interior_Icc] at hy
      have hmem : y ∈ Ioo a bR := ⟨hp.1.trans (hq.1.trans hy.1),hy.2⟩
      rw [(hD y hmem).deriv]
      apply hεD y hmem
      rw [abs_of_neg (sub_neg.mpr hy.2)]
      have hh := hy.1
      dsimp [q] at hh
      linarith [min_le_left ε (bR-p)]
    have hf := hs (show q ∈ Icc q bR from ⟨le_rfl,hq.2.le⟩)
      (show bR ∈ Icc q bR from ⟨hq.2.le,le_rfl⟩) hq.2
    rw [hDb] at hf
    exact hf.not_gt (hDpos q hq)


open TuriMath.BendixsonDulac

set_option maxHeartbeats 1000000 in
/-- The no-cycle comparison at the end of §6.2, applied to genuine
periodic solutions. No a priori assumption of two arms or a fixed number
of section crossings: each return through the right then left half-plane
strictly lowers the upper section ordinate. -/
theorem noPeriodic_of_profileOrder {F g V : ℝ → ℝ} {I : Set ℝ} {C : Set Perko.Plane}
    (hI : IsOpen I) (hConv : Convex ℝ I) (h1 : (1:ℝ) ∈ I)
    (hFc : ContDiffOn ℝ 1 F I) (hgc : ContDiffOn ℝ 1 g I)
    (hF1 : F 1 = 0) (hg1 : g 1 = 0)
    (hgL : ∀ z ∈ I, z < 1 → g z < 0)
    (hgR : ∀ z ∈ I, 1 < z → 0 < g z)
    (hVd : ∀ z ∈ I, HasDerivAt V (g z) z)
    (hFR : ∃ δ > 0, ∀ z, 1 < z → |z-1| < δ → 0 < F z)
    (hFL : ∃ δ > 0, ∀ z, z < 1 → |z-1| < δ → F z < 0)
    (hord : ∀ zL ∈ I, ∀ zR ∈ I, zL < 1 → 1 < zR → V zL = V zR → F zL < F zR)
    (hC : ∀ p ∈ C, p.1 ∈ I) : ¬Perko.IsPeriodicOrbit (field F g) C := by
  rintro ⟨γ,T,hT,hper,sol,⟨n,hn⟩,rfl⟩
  let x (t : ℝ) := (γ t).1
  let y (t : ℝ) := (γ t).2
  let f (t : ℝ) := x t-1
  let U : Set Perko.Plane := Prod.fst ⁻¹' I
  have hU : IsOpen U := hI.preimage continuous_fst
  have hex (t : ℝ) : x t ∈ I := hC (γ t) (mem_range_self t)
  have hxD (t : ℝ) : HasDerivAt x (y t-F (x t)) t := by
    simpa [x,y,field] using (sol t).hasFDerivAt.fst.hasDerivAt
  have hyD (t : ℝ) : HasDerivAt y (-g (x t)) t := by
    simpa [x,y,field] using (sol t).hasFDerivAt.snd.hasDerivAt
  have hfd (t : ℝ) : HasDerivAt f (y t-F (x t)) t := (hxD t).sub_const 1
  have hdf : Differentiable ℝ f := fun t => (hfd t).differentiableAt
  have hxc : Continuous x := (show Differentiable ℝ x from fun t => (hxD t).differentiableAt).continuous
  have hyc : Continuous y := (show Differentiable ℝ y from fun t => (hyD t).differentiableAt).continuous
  have hxper (t : ℝ) : x (t+T) = x t := congrArg Prod.fst (hper t)
  have hfper (t : ℝ) : f (t+T) = f t := by unfold f; rw [hxper t]
  have hfield : ContDiffOn ℝ 1 (field F g) U := by
    have hxf : ContDiffOn ℝ 1 (@Prod.fst ℝ ℝ) U := contDiff_fst.contDiffOn
    have hyf : ContDiffOn ℝ 1 (@Prod.snd ℝ ℝ) U := contDiff_snd.contDiffOn
    exact (hyf.sub (hFc.comp hxf (fun _ h => h))).prodMk
      (hgc.comp hxf (fun _ h => h)).neg
  have hcoord : A.IsNonconstPeriodicSolIn (fun p => (field F g p).1)
      (fun p => (field F g p).2) U γ := ⟨sol,⟨T,hT,hper⟩,⟨n,0,hn⟩,hex⟩
  have haxis (t : ℝ) (ht : x t = 1) : y t ≠ 0 := by
    intro hzero
    have hf0 : (field F g (γ t)).1 = 0 ∧ (field F g (γ t)).2 = 0 := by
      change y t-F (x t) = 0 ∧ -g (x t) = 0
      rw [ht,hzero,hF1,hg1,sub_zero,neg_zero]
      exact ⟨rfl,rfl⟩
    have hconst := const_of_zero hU hfield.fst hfield.snd hcoord hf0
    exact hn ((hconst n).trans (hconst 0).symm)
  have hnextRight {a : ℝ} (ha : x a = 1) (hya : 0 < y a) :
      ∃ b, a < b ∧ x b = 1 ∧ y b < 0 ∧ ∀ t ∈ Ioo a b, 1 < x t := by
    have hfa : f a = 0 := sub_eq_zero.mpr ha
    obtain ⟨b,hab,hfb,hsgn,hDb⟩ := Geometry.followingRoot hdf
      (lt_add_of_pos_right a hT) hfa ((hfper a).trans hfa)
      (by rw [(hfd a).deriv,ha,hF1,sub_zero]; exact hya)
    have hxb : x b = 1 := sub_eq_zero.mp hfb
    rw [(hfd b).deriv,hxb,hF1,sub_zero] at hDb
    exact ⟨b,hab,hxb,lt_of_le_of_ne hDb (haxis b hxb),
      fun t ht => sub_pos.mp (hsgn t ht)⟩
  have hnextLeft {a : ℝ} (ha : x a = 1) (hya : y a < 0) :
      ∃ b, a < b ∧ x b = 1 ∧ 0 < y b ∧ ∀ t ∈ Ioo a b, x t < 1 := by
    have hfa : f a = 0 := sub_eq_zero.mpr ha
    have hd (t : ℝ) : deriv (-f) t = -(y t-F (x t)) := ((hfd t).neg).deriv
    have h₀ : (-f) a = 0 := by change -f a = 0; rw [hfa,neg_zero]
    have h₁ : (-f) (a+T) = 0 := by change -f (a+T) = 0; rw [hfper a,hfa,neg_zero]
    obtain ⟨b,hab,hfb,hsgn,hDb⟩ := Geometry.followingRoot hdf.neg
      (lt_add_of_pos_right a hT) h₀ h₁ (by rw [hd,ha,hF1,sub_zero]; exact neg_pos.mpr hya)
    have hxb : x b = 1 := sub_eq_zero.mp (neg_eq_zero.mp hfb)
    rw [hd,hxb,hF1,sub_zero] at hDb
    exact ⟨b,hab,hxb,lt_of_le_of_ne (neg_nonpos.mp hDb) (haxis b hxb).symm,
      fun t ht => sub_neg.mp (neg_pos.mp (hsgn t ht))⟩
  have hexUpper : ∃ t, x t = 1 ∧ 0 < y t := by
    obtain ⟨t,_,ht⟩ := exists_hasDerivAt_eq_zero hT hyc.continuousOn
      (show y 0 = y T by simpa [y] using (congrArg Prod.snd (hper 0)).symm)
      (fun u _ => hyD u)
    have hg0 := neg_eq_zero.mp ht
    have ht1 : x t = 1 := by
      rcases lt_trichotomy (x t) 1 with h|h|h
      · exact False.elim ((hgL _ (hex t) h).ne hg0)
      · exact h
      · exact False.elim ((hgR _ (hex t) h).ne' hg0)
    rcases lt_or_gt_of_ne (haxis t ht1) with H|H
    · obtain ⟨u,_,hu,hup,_⟩ := hnextLeft ht1 H
      exact ⟨u,hu,hup⟩
    · exact ⟨t,ht1,H⟩
  let Cro := range γ ∩ (Prod.fst ⁻¹' ({1}:Set ℝ) ∩ Prod.snd ⁻¹' Ici 0)
  have hCro : IsCompact Cro := (compact_range_of hcoord).inter_right
    ((isClosed_singleton.preimage continuous_fst).inter (isClosed_Ici.preimage continuous_snd))
  have hCroNe : Cro.Nonempty := by
    obtain ⟨t,ht,hyt⟩ := hexUpper
    exact ⟨γ t,⟨mem_range_self t,ht,hyt.le⟩⟩
  obtain ⟨p,hp,hpMin⟩ := hCro.exists_isMinOn hCroNe continuous_snd.continuousOn
  obtain ⟨a,ha⟩ := hp.1
  subst p
  have hax : x a = 1 := hp.2.1
  have hay : 0 < y a := lt_of_le_of_ne hp.2.2 (haxis a hax).symm
  obtain ⟨b,hab,hbx,hby,hRight⟩ := hnextRight hax hay
  obtain ⟨c,hbc,hcx,hcy,hLeft⟩ := hnextLeft hbx hby
  have hbya : y b < y a := hby.trans hay
  obtain ⟨armL⟩ := makeAxisArm (right:=false) (ε:=1) hbc
    hxc.continuousOn hyc.continuousOn (fun t _ => hex t)
    rfl rfl hbx hcx hLeft
    (fun t _ => by simpa using hxD t) (fun t _ => by simpa using hyD t)
    (fun t _ => hVd _ (hex t)) (fun t ht => by
      simp only [neg_mul,one_mul]
      exact neg_pos.mpr (hgL _ (hex t) (hLeft t ht)))
  let clock (t : ℝ) := a+b-t
  have hclock : Continuous clock := by unfold clock; fun_prop
  have hclockd (t : ℝ) : HasDerivAt clock (-1) t := by
    unfold clock
    convert (hasDerivAt_const t (a+b)).sub (hasDerivAt_id t) using 1 <;> first | rfl | norm_num
  have hclockI (t : ℝ) (ht : t ∈ Ioo a b) : clock t ∈ Ioo a b := by
    have ha' := ht.1
    have hb' := ht.2
    unfold clock
    exact ⟨by linarith,by linarith⟩
  have hclocka : clock a = b := by unfold clock; ring
  have hclockb : clock b = a := by unfold clock; ring
  obtain ⟨armR⟩ := makeAxisArm (F:=F) (g:=g) (V:=V)
    (x:=x ∘ clock) (y:=y ∘ clock) (lo:=y b) (hi:=y a) (right:=true) (ε:= -1) hab
    (hxc.comp hclock).continuousOn (hyc.comp hclock).continuousOn
    (fun t _ => hex (clock t))
    (by simp only [Function.comp_apply,hclocka]) (by simp only [Function.comp_apply,hclockb])
    (by simpa only [Function.comp_apply,hclocka] using hbx)
    (by simpa only [Function.comp_apply,hclockb] using hax)
    (fun t ht => hRight (clock t) (hclockI t ht))
    (fun t _ => by
      have hh := (hxD (clock t)).comp t (hclockd t)
      simpa [Function.comp_apply] using hh)
    (fun t _ => by
      have hh := (hyD (clock t)).comp t (hclockd t)
      simpa [Function.comp_apply] using hh)
    (fun t _ => hVd _ (hex (clock t))) (fun t ht => by
      simp only [neg_neg,one_mul,Function.comp_apply]
      exact hgR _ (hex _) (hRight _ (hclockI t ht)))
  have hVc : ContinuousOn V I := fun t ht => (hVd t ht).continuousAt.continuousWithinAt
  have hmin (z : ℝ) (hz : z ∈ I) (hz1 : z ≠ 1) : V 1 < V z := by
    rcases lt_or_gt_of_ne hz1 with h|h
    · have hh : Icc z 1 ⊆ I := hConv.ordConnected.out hz h1
      have hm : StrictAntiOn V (Icc z 1) := by
        apply strictAntiOn_of_deriv_neg (convex_Icc z 1) (hVc.mono hh)
        intro t ht
        rw [interior_Icc] at ht
        rw [(hVd _ (hh (Ioo_subset_Icc_self ht))).deriv]
        exact hgL _ (hh (Ioo_subset_Icc_self ht)) ht.2
      exact hm ⟨le_rfl,h.le⟩ ⟨h.le,le_rfl⟩ h
    · have hh : Icc 1 z ⊆ I := hConv.ordConnected.out h1 hz
      have hm : StrictMonoOn V (Icc 1 z) := by
        apply strictMonoOn_of_deriv_pos (convex_Icc 1 z) (hVc.mono hh)
        intro t ht
        rw [interior_Icc] at ht
        rw [(hVd _ (hh (Ioo_subset_Icc_self ht))).deriv]
        exact hgR _ (hh (Ioo_subset_Icc_self ht)) ht.1
      exact hm ⟨le_rfl,h.le⟩ ⟨h.le,le_rfl⟩ h
  have hlt : y c < y a := axisArms_upper_order hFR hFL hVc hmin hord hbya armR armL
  have hCmem : γ c ∈ Cro := ⟨mem_range_self c,hcx,hcy.le⟩
  exact (not_lt_of_ge (show y a ≤ y c from hpMin hCmem)) hlt

end Perko.Standard
