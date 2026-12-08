import Perko.StandardNoCycle

namespace Perko.Standard
open Set Filter
open scoped Topology
open TuriMath.BendixsonDulac

/-- A half passage of a genuine solution, before the energy reparametrization. -/
structure Passage (γ : ℝ → Perko.Plane) (right : Bool) where
  first : ℝ
  last : ℝ
  before : first < last
  onFirst : (γ first).1 = 1
  onLast : (γ last).1 = 1
  signFirst : if right then 0 < (γ first).2 else (γ first).2 < 0
  signLast : if right then (γ last).2 < 0 else 0 < (γ last).2
  side : ∀ t ∈ Ioo first last, if right then 1 < (γ t).1 else (γ t).1 < 1

def Passage.lower {γ : ℝ → Perko.Plane} {right : Bool} (p : Passage γ right) : ℝ :=
  if right then (γ p.last).2 else (γ p.first).2

def Passage.upper {γ : ℝ → Perko.Plane} {right : Bool} (p : Passage γ right) : ℝ :=
  if right then (γ p.first).2 else (γ p.last).2

theorem Passage.lower_neg {γ : ℝ → Perko.Plane} {right : Bool} (p : Passage γ right) :
    p.lower < 0 := by
  cases right
  · exact p.signFirst
  · exact p.signLast

theorem Passage.upper_pos {γ : ℝ → Perko.Plane} {right : Bool} (p : Passage γ right) :
    0 < p.upper := by
  cases right
  · exact p.signLast
  · exact p.signFirst

/-- If trajectories agree up to a time shift, same-side passages containing
the same aligned time have exactly the same endpoints. -/
theorem Passage.same_ends_of_intersect
    {γ δ : ℝ → Perko.Plane} {right : Bool} (p : Passage γ right) (q : Passage δ right)
    {s t : ℝ} (hs : s ∈ Icc p.first p.last) (ht : t ∈ Icc q.first q.last)
    (align : ∀ u, γ (s+u) = δ (t+u)) :
    p.lower = q.lower ∧ p.upper = q.upper := by
  have noInterior {γ : ℝ → Perko.Plane} (p : Passage γ right) {u : ℝ}
      (hu : u ∈ Ioo p.first p.last) : (γ u).1 ≠ 1 := by
    have H := p.side u hu
    cases right
    · exact H.ne
    · exact H.ne'
  have hFirst {γ δ : ℝ → Perko.Plane} (s : ℝ) (t : ℝ) (p : Passage γ right) (q : Passage δ right)
      (hs : s ∈ Icc p.first p.last) (ht : t ∈ Icc q.first q.last)
      (align : ∀ u, γ (s+u) = δ (t+u)) : p.first - s ≤ q.first - t := by
    by_contra! h
    let v := t + (p.first-s)
    have hz : γ p.first = δ v := by
      have H := align (p.first-s)
      have hEq : s + (p.first-s) = p.first := by ring
      rw [hEq] at H
      exact H
    have hv₁ : q.first < v := by dsimp [v]; linarith
    have hv₂ : v ≤ q.last := by
      have H₁ := hs.1
      have H₂ := ht.2
      dsimp [v]
      linarith
    rcases lt_or_eq_of_le hv₂ with hv | hv
    · exact noInterior q (show v ∈ Ioo q.first q.last from ⟨hv₁,hv⟩)
        ((congrArg Prod.fst hz).symm.trans p.onFirst)
    · rw [hv] at hz
      have hEq := congrArg Prod.snd hz
      have h1 := p.signFirst
      have h2 := q.signLast
      cases right <;> simp only [Bool.false_eq_true, ↓reduceIte] at h1 h2 <;> linarith
  have hLast {γ δ : ℝ → Perko.Plane} (s : ℝ) (t : ℝ) (p : Passage γ right) (q : Passage δ right)
      (hs : s ∈ Icc p.first p.last) (ht : t ∈ Icc q.first q.last)
      (align : ∀ u, γ (s+u) = δ (t+u)) : q.last - t ≤ p.last - s := by
    by_contra! h
    let v := t + (p.last-s)
    have hz : γ p.last = δ v := by
      have H := align (p.last-s)
      have hEq : s + (p.last-s) = p.last := by ring
      rw [hEq] at H
      exact H
    have hv₁ : q.first ≤ v := by
      have H₁ := hs.2
      have H₂ := ht.1
      dsimp [v]
      linarith
    have hv₂ : v < q.last := by dsimp [v]; linarith
    rcases lt_or_eq_of_le hv₁ with hv | hv
    · exact noInterior q (show v ∈ Ioo q.first q.last from ⟨hv,hv₂⟩)
        ((congrArg Prod.fst hz).symm.trans p.onLast)
    · rw [← hv] at hz
      have hEq := congrArg Prod.snd hz
      have h1 := p.signLast
      have h2 := q.signFirst
      cases right <;> simp only [Bool.false_eq_true, ↓reduceIte] at h1 h2 <;> linarith
  have hf : p.first - s = q.first - t :=
    le_antisymm (hFirst s t p q hs ht align)
      (hFirst t s q p ht hs (fun u => (align u).symm))
  have hl : p.last - s = q.last - t :=
    le_antisymm (hLast t s q p ht hs (fun u => (align u).symm))
      (hLast s t p q hs ht align)
  have hpoint {a b : ℝ} (h : a-s = b-t) : γ a = δ b := by
    have e₁ : s+(a-s)=a := by ring
    have e₂ : t+(a-s)=b := by linarith
    simpa only [e₁,e₂] using align (a-s)
  have hf' := congrArg Prod.snd (hpoint hf)
  have hl' := congrArg Prod.snd (hpoint hl)
  cases right <;> exact ⟨by first | exact hf' | exact hl',by first | exact hl' | exact hf'⟩

/-- A passage's graph over the ordinate, retaining its time witness. -/
structure PassageGraph {γ : ℝ → Perko.Plane} {right : Bool} (p : Passage γ right) where
  x : ℝ → ℝ
  cont : ContinuousOn x (Icc p.lower p.upper)
  lower_one : x p.lower = 1
  upper_one : x p.upper = 1
  witness : ∀ y ∈ Icc p.lower p.upper, ∃ t ∈ Icc p.first p.last, γ t = (x y,y)
  flank : ∀ y ∈ Ioo p.lower p.upper, if right then 1 < x y else x y < 1

/-- For two passages, the higher upper endpoint forces the lower lower endpoint.
The only flow input is alignment after any common point. -/
theorem PassageGraphs.endpoint_order {γ δ : ℝ → Perko.Plane} {right : Bool}
    {p : Passage γ right} {q : Passage δ right} (P : PassageGraph p) (Q : PassageGraph q)
    (hAlign : ∀ s t, γ s = δ t → ∀ u, γ (s+u) = δ (t+u))
    (hU : p.upper < q.upper) : q.lower < p.lower := by
  by_contra! hA
  have hd (y : ℝ) (hy : y ∈ Icc q.lower p.upper) : P.x y ≠ Q.x y := by
    intro H
    obtain ⟨s,hs,hsP⟩ := P.witness y ⟨hA.trans hy.1,hy.2⟩
    obtain ⟨t,ht,htQ⟩ := Q.witness y ⟨hy.1,hy.2.trans hU.le⟩
    have hEq : γ s = δ t := by rw [hsP,htQ,H]
    exact hU.ne (Passage.same_ends_of_intersect p q hs ht (hAlign s t hEq)).2
  have hspan : q.lower < p.upper := q.lower_neg.trans p.upper_pos
  have hpA : p.lower < q.lower := by
    refine lt_of_le_of_ne hA ?_
    intro H
    apply hd q.lower ⟨le_rfl,hspan.le⟩
    rw [← H,P.lower_one,H,Q.lower_one]
  have hP := P.flank q.lower ⟨hpA,hspan⟩
  have hQ := Q.flank p.upper ⟨hspan,hU⟩
  let D := P.x - Q.x
  have hDc : ContinuousOn D (Icc q.lower p.upper) :=
    (P.cont.mono (Icc_subset_Icc_left hA)).sub (Q.cont.mono (Icc_subset_Icc_right hU.le))
  have hA : D q.lower = P.x q.lower - 1 := by simp [D,Q.lower_one]
  have hB : D p.upper = 1 - Q.x p.upper := by simp [D,P.upper_one]
  cases right
  · change P.x q.lower < 1 at hP
    change Q.x p.upper < 1 at hQ
    obtain ⟨y,hy,hD⟩ := intermediate_value_Icc hspan.le hDc
      (show (0:ℝ) ∈ Icc (D q.lower) (D p.upper) from ⟨by linarith,by linarith⟩)
    exact hd y hy (sub_eq_zero.mp hD)
  · change 1 < P.x q.lower at hP
    change 1 < Q.x p.upper at hQ
    obtain ⟨y,hy,hD⟩ := intermediate_value_Icc' hspan.le hDc
      (show (0:ℝ) ∈ Icc (D p.upper) (D q.lower) from ⟨by linarith,by linarith⟩)
    exact hd y hy (sub_eq_zero.mp hD)


/-- Coordinate hypotheses used by the geometric part of Lemma 5.4. -/
structure Setup (F g V : ℝ → ℝ) (I : Set ℝ) : Prop where
  isOpen : IsOpen I
  convex : Convex ℝ I
  one_mem : (1:ℝ) ∈ I
  smoothF : ContDiffOn ℝ 1 F I
  smoothG : ContDiffOn ℝ 1 g I
  f1 : F 1 = 0
  g1 : g 1 = 0
  v1 : V 1 = 0
  gLeft : ∀ z ∈ I, z < 1 → g z < 0
  gRight : ∀ z ∈ I, 1 < z → 0 < g z
  potential : ∀ z ∈ I, HasDerivAt V (g z) z

abbrev InStrip (I : Set ℝ) : Set Perko.Plane := Prod.fst ⁻¹' I

theorem Setup.field_smooth {F g V : ℝ → ℝ} {I : Set ℝ} (S : Setup F g V I) :
    ContDiffOn ℝ 1 (field F g) (InStrip I) := by
  have hxf : ContDiffOn ℝ 1 (@Prod.fst ℝ ℝ) (InStrip I) := contDiff_fst.contDiffOn
  have hyf : ContDiffOn ℝ 1 (@Prod.snd ℝ ℝ) (InStrip I) := contDiff_snd.contDiffOn
  exact (hyf.sub (S.smoothF.comp hxf (fun _ h => h))).prodMk
    (S.smoothG.comp hxf (fun _ h => h)).neg

theorem Setup.align {F g V : ℝ → ℝ} {I : Set ℝ}
    (S : Setup F g V I) {γ δ : ℝ → Perko.Plane}
    (hγ : A.IsNonconstPeriodicSolIn (fun p => (field F g p).1) (fun p => (field F g p).2)
       (InStrip I) γ)
    (hδ : A.IsNonconstPeriodicSolIn (fun p => (field F g p).1) (fun p => (field F g p).2)
       (InStrip I) δ)
    {s t : ℝ} (h : γ s = δ t) :
    ∀ u, γ (s+u) = δ (t+u) := by
  let K := range γ ∪ range δ
  have hc : IsCompact K := (compact_range_of hγ).union (compact_range_of hδ)
  obtain ⟨hγd,_,_,hγI⟩ := hγ
  obtain ⟨hδd,_,_,hδI⟩ := hδ
  have hKI : K ⊆ InStrip I :=
    union_subset (range_subset_iff.mpr hγI) (range_subset_iff.mpr hδI)
  have HU : IsOpen (InStrip I) := S.isOpen.preimage continuous_fst
  have hE := ode_unique HU S.field_smooth hc hKI
    (y:=fun u => γ (u+s)) (z:=fun u => δ (u+t))
    (fun u => (hγd (u+s)).comp_add_const u s)
    (fun u => Or.inl (mem_range_self (u+s)))
    (fun u => (hδd (u+t)).comp_add_const u t)
    (fun u => Or.inr (mem_range_self (u+t))) (t₀ := 0) (by simpa using h)
  intro u
  simpa [add_comm] using congrFun hE u

/-- Build one graph, with its continuous compact energy parametrization as a
byproduct. This covers the endpoints where (g=0). -/
theorem Setup.graphAndArm {F g V : ℝ → ℝ} {I : Set ℝ} (S : Setup F g V I)
    {γ : ℝ → Perko.Plane} (sol : Perko.Solves (field F g) γ)
    (hs : ∀ t, γ t ∈ InStrip I) {right : Bool} (p : Passage γ right) :
    ∃ P : PassageGraph p, ∃ arm : AxisArm F V I p.lower p.upper right,
      P.x = arm.z := by
  let η : ℝ := if right then -1 else 1
  let τ (t : ℝ) := if right then p.first+p.last-t else t
  let x (t : ℝ) := (γ (τ t)).1
  let y (t : ℝ) := (γ (τ t)).2
  have hτc : Continuous τ := by
    cases right
    · change Continuous (fun (t:ℝ) => t); fun_prop
    · change Continuous (fun (t:ℝ) => p.first+p.last-t); fun_prop
  have hγc : Continuous γ := (show Differentiable ℝ γ from fun t => (sol t).differentiableAt).continuous
  have hxc : Continuous x := hγc.fst.comp hτc
  have hyc : Continuous y := hγc.snd.comp hτc
  have hτd (t : ℝ) : HasDerivAt τ η t := by
    cases right
    · exact hasDerivAt_id t
    · have H := (hasDerivAt_const t (p.first+p.last)).sub (hasDerivAt_id t)
      convert H using 1 <;> first | rfl | norm_num [η]
  have hτI (t : ℝ) (ht : t ∈ Icc p.first p.last) : τ t ∈ Icc p.first p.last := by
    cases right
    · exact ht
    · have h1 := ht.1
      have h2 := ht.2
      exact ⟨by change p.first ≤ p.first+p.last-t; linarith,
        by change p.first+p.last-t ≤ p.last; linarith⟩
  have hτO (t : ℝ) (ht : t ∈ Ioo p.first p.last) : τ t ∈ Ioo p.first p.last := by
    cases right
    · exact ht
    · have h1 := ht.1
      have h2 := ht.2
      exact ⟨by change p.first < p.first+p.last-t; linarith,
        by change p.first+p.last-t < p.last; linarith⟩
  have hsec₀ : x p.first = 1 := by
    cases right
    · exact p.onFirst
    · change (γ (p.first+p.last-p.first)).1 = 1
      have H : p.first+p.last-p.first=p.last := by ring
      rw [H,p.onLast]
  have hsec₁ : x p.last = 1 := by
    cases right
    · exact p.onLast
    · change (γ (p.first+p.last-p.last)).1 = 1
      have H : p.first+p.last-p.last=p.first := by ring
      rw [H,p.onFirst]
  have hy₀ : y p.first = p.lower := by
    cases right
    · rfl
    · change (γ (p.first+p.last-p.first)).2 = (γ p.last).2
      congr 2
      ring
  have hy₁ : y p.last = p.upper := by
    cases right
    · rfl
    · change (γ (p.first+p.last-p.last)).2 = (γ p.first).2
      congr 2
      ring
  have hxD (t : ℝ) : HasDerivAt x (η*(y t-F (x t))) t := by
    have hd : HasDerivAt (fun u => (γ u).1) ((γ (τ t)).2-F (γ (τ t)).1) (τ t) := by
      simpa [field] using (sol (τ t)).hasFDerivAt.fst.hasDerivAt
    convert hd.comp t (hτd t) using 1
    · rfl
    · dsimp [x,y]; ring
  have hyD (t : ℝ) : HasDerivAt y (-η*g (x t)) t := by
    have hd : HasDerivAt (fun u => (γ u).2) (-g (γ (τ t)).1) (τ t) := by
      simpa [field] using (sol (τ t)).hasFDerivAt.snd.hasDerivAt
    convert hd.comp t (hτd t) using 1
    · rfl
    · dsimp [x]; ring
  have hf (t : ℝ) (ht : t ∈ Ioo p.first p.last) : if right then 1 < x t else x t < 1 :=
    p.side (τ t) (hτO t ht)
  have hh (t : ℝ) (ht : t ∈ Ioo p.first p.last) : 0 < -η*g (x t) := by
    have hsI : x t ∈ I := hs (τ t)
    have hf' := hf t ht
    cases right
    · simpa [η, neg_mul] using neg_pos.mpr (S.gLeft _ hsI hf')
    · simpa [η] using S.gRight _ hsI hf'
  have hm : StrictMonoOn y (Icc p.first p.last) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) hyc.continuousOn
    intro t ht
    rw [interior_Icc] at ht
    rw [(hyD t).deriv]
    exact hh t ht
  obtain ⟨w,hwc,hw,hw0,hw1⟩ := intervalInverse p.before hyc.continuousOn hm hy₀ hy₁
  have htime (u : ℝ) (hu : u ∈ Ioo p.lower p.upper) : w u ∈ Ioo p.first p.last := by
    have hu' := Ioo_subset_Icc_self hu
    obtain ⟨hT,hY⟩ := hw u hu'
    refine ⟨lt_of_le_of_ne hT.1 ?_,lt_of_le_of_ne hT.2 ?_⟩
    · intro h
      rw [← h,hy₀] at hY
      exact hu.1.ne hY
    · intro h
      rw [h,hy₁] at hY
      exact hu.2.ne hY.symm
  let ψ := x ∘ w
  have hwit (u : ℝ) (hu : u ∈ Icc p.lower p.upper) :
      ∃ t ∈ Icc p.first p.last, γ t = (ψ u,u) :=
    ⟨τ (w u),hτI _ (hw u hu).1,Prod.ext rfl (hw u hu).2⟩
  have hψc : ContinuousOn ψ (Icc p.lower p.upper) := hxc.comp_continuousOn hwc
  have hψs : ∀ u ∈ Ioo p.lower p.upper, if right then 1 < ψ u else ψ u < 1 :=
    fun u hu => hf (w u) (htime u hu)
  have hψ₀ : ψ p.lower = 1 := by simpa only [ψ,Function.comp_apply,hw0] using hsec₀
  have hψ₁ : ψ p.upper = 1 := by simpa only [ψ,Function.comp_apply,hw1] using hsec₁
  refine ⟨⟨ψ,hψc,hψ₀,hψ₁,hwit,hψs⟩,
    ⟨ψ,hψc,fun u hu => hs (τ (w u)),hψ₀,hψ₁,hψs,?_⟩,rfl⟩
  intro u hu
  have hu' := Ioo_subset_Icc_self hu
  have huN := Icc_mem_nhds hu.1 hu.2
  have hwt := htime u hu
  have hD := HasDerivAt.of_local_left_inverse
    ((hwc u hu').continuousAt huN) (hyD _) (hh _ hwt).ne'
    (Filter.mem_of_superset huN (fun yy hyy => (hw yy hyy).2))
  have h := ((S.potential _ (hs (τ (w u)))).comp (w u) (hxD _)).comp u hD
  convert h using 1
  · rfl
  · change F (x (w u))-u =
      (g (x (w u))*(η*(y (w u)-F (x (w u))))) * (-η*g (x (w u)))⁻¹
    rw [(hw u hu').2]
    obtain ⟨hne,hgn⟩ := mul_ne_zero_iff.mp (hh _ hwt).ne'
    field_simp [neg_ne_zero.mp hne,hgn]; ring


abbrev PeriodicSol {F g : ℝ → ℝ} (I : Set ℝ) (γ : ℝ → Perko.Plane) :=
  A.IsNonconstPeriodicSolIn (fun p => (field F g p).1) (fun p => (field F g p).2) (InStrip I) γ

theorem Setup.axisPassages {F g V : ℝ → ℝ} {I : Set ℝ} (S : Setup F g V I)
    {γ : ℝ → Perko.Plane} (J : PeriodicSol (F:=F) (g:=g) I γ) :
    (∃ t, (γ t).1 = 1 ∧ 0 < (γ t).2) ∧
    (∀ a, (γ a).1 = 1 → 0 < (γ a).2 → ∃ p : Passage γ true, p.first = a) ∧
    (∀ a, (γ a).1 = 1 → (γ a).2 < 0 → ∃ p : Passage γ false, p.first = a) ∧
    (∀ a, (γ a).1 = 1 → (γ a).2 ≠ 0) := by
  let x (t : ℝ) := (γ t).1
  let y (t : ℝ) := (γ t).2
  let f (t : ℝ) := x t-1
  have hcoord := J
  obtain ⟨sol, ⟨T,hT,hper⟩, ⟨p,q,hn⟩, hmem⟩ := J
  have hxD (t : ℝ) : HasDerivAt x (y t-F (x t)) t := by
    simpa [x,y,field] using (sol t).hasFDerivAt.fst.hasDerivAt
  have hyD (t : ℝ) : HasDerivAt y (-g (x t)) t := by
    simpa [x,y,field] using (sol t).hasFDerivAt.snd.hasDerivAt
  have hfd (t : ℝ) : HasDerivAt f (y t-F (x t)) t := (hxD t).sub_const 1
  have hdf : Differentiable ℝ f := fun t => (hfd t).differentiableAt
  have hyc : Continuous y := (show Differentiable ℝ y from fun t => (hyD t).differentiableAt).continuous
  have hxper (t : ℝ) : x (t+T) = x t := congrArg Prod.fst (hper t)
  have hfper (t : ℝ) : f (t+T) = f t := by unfold f; rw [hxper t]
  have haxis (t : ℝ) (ht : x t = 1) : y t ≠ 0 := by
    intro hz
    have hf0 : (field F g (γ t)).1 = 0 ∧ (field F g (γ t)).2 = 0 := by
      change y t-F (x t) = 0 ∧ -g (x t) = 0
      rw [ht,hz,S.f1,S.g1,sub_zero,neg_zero]
      exact ⟨rfl,rfl⟩
    have hconst := const_of_zero (S.isOpen.preimage continuous_fst) S.field_smooth.fst
      S.field_smooth.snd hcoord hf0
    exact hn ((hconst p).trans (hconst q).symm)
  have hnextRight (a : ℝ) (ha : x a = 1) (hya : 0 < y a) :
      ∃ p : Passage γ true, p.first = a := by
    have hfa : f a = 0 := sub_eq_zero.mpr ha
    obtain ⟨b,hab,hfb,hsgn,hDb⟩ := Geometry.followingRoot hdf
      (lt_add_of_pos_right a hT) hfa ((hfper a).trans hfa)
      (by rw [(hfd a).deriv,ha,S.f1,sub_zero]; exact hya)
    have hxb : x b = 1 := sub_eq_zero.mp hfb
    rw [(hfd b).deriv,hxb,S.f1,sub_zero] at hDb
    exact ⟨⟨a,b,hab,ha,hxb,hya,lt_of_le_of_ne hDb (haxis b hxb),
      fun t ht => sub_pos.mp (hsgn t ht)⟩,rfl⟩
  have hnextLeft (a : ℝ) (ha : x a = 1) (hya : y a < 0) :
      ∃ p : Passage γ false, p.first = a := by
    have hfa : f a = 0 := sub_eq_zero.mpr ha
    have hd (t : ℝ) : deriv (-f) t = -(y t-F (x t)) := ((hfd t).neg).deriv
    have h₀ : (-f) a = 0 := by change -f a = 0; rw [hfa,neg_zero]
    have h₁ : (-f) (a+T) = 0 := by change -f (a+T) = 0; rw [hfper a,hfa,neg_zero]
    obtain ⟨b,hab,hfb,hsgn,hDb⟩ := Geometry.followingRoot hdf.neg
      (lt_add_of_pos_right a hT) h₀ h₁ (by rw [hd,ha,S.f1,sub_zero]; exact neg_pos.mpr hya)
    have hxb : x b = 1 := sub_eq_zero.mp (neg_eq_zero.mp hfb)
    rw [hd,hxb,S.f1,sub_zero] at hDb
    exact ⟨⟨a,b,hab,ha,hxb,hya,lt_of_le_of_ne (neg_nonpos.mp hDb) (haxis b hxb).symm,
      fun t ht => sub_neg.mp (neg_pos.mp (hsgn t ht))⟩,rfl⟩
  refine ⟨?_,hnextRight,hnextLeft,haxis⟩
  obtain ⟨t,_,ht⟩ := exists_hasDerivAt_eq_zero hT hyc.continuousOn
    (show y 0 = y T by simpa [y] using (congrArg Prod.snd (hper 0)).symm)
    (fun u _ => hyD u)
  have hg0 := neg_eq_zero.mp ht
  have ht1 : x t = 1 := by
    rcases lt_trichotomy (x t) 1 with h|h|h
    · exact False.elim ((S.gLeft _ (hmem t) h).ne hg0)
    · exact h
    · exact False.elim ((S.gRight _ (hmem t) h).ne' hg0)
  rcases lt_or_gt_of_ne (haxis t ht1) with H|H
  · obtain ⟨u,_⟩ := hnextLeft t ht1 H
    exact ⟨u.last,u.onLast,u.signLast⟩
  · exact ⟨t,ht1,H⟩

/-- No periodic trajectory has infinitely many transversal section hits
within one compact period segment. -/
theorem Setup.finite_upper {F g V : ℝ → ℝ} {I : Set ℝ} (S : Setup F g V I)
    {γ : ℝ → Perko.Plane} (J : PeriodicSol (F:=F) (g:=g) I γ) :
    ({b : ℝ | ∃ t, γ t = (1,b) ∧ 0 < b}).Finite := by
  obtain ⟨_,_,_,haxis⟩ := S.axisPassages J
  obtain ⟨sol,⟨T,hT,hper⟩,_,_⟩ := J
  let x (t : ℝ) := (γ t).1
  let y (t : ℝ) := (γ t).2
  have hper' : Function.Periodic γ T := hper
  have hγc : Continuous γ := (show Differentiable ℝ γ from fun t => (sol t).differentiableAt).continuous
  let K := Icc (0:ℝ) T ∩ (x ⁻¹' {1})
  have hKc : IsCompact K := isCompact_Icc.inter_right
    (isClosed_singleton.preimage hγc.fst)
  have hKd : IsDiscrete K := by
    rw [isDiscrete_iff_forall_mem_exists_isOpen]
    intro t ht
    have hx : x t = 1 := ht.2
    have hne := haxis t hx
    have hxd : HasDerivAt x (y t) t := by
      have HH : (field F g (γ t)).1 = y t := by change y t-F (x t) = y t; rw [hx,S.f1,sub_zero]
      have HD : HasDerivAt x ((field F g (γ t)).1) t := by
        simpa [x] using (sol t).hasFDerivAt.fst.hasDerivAt
      rwa [HH] at HD
    have h := hxd.eventually_ne (c:=1) hne
    obtain ⟨O,hO,hOo⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp h
    have hb : O ∈ 𝓝 t := hO
    obtain ⟨U,hU,hUo,htU⟩ := mem_nhds_iff.mp hb
    refine ⟨U,hUo,?_⟩
    ext u
    constructor
    · rintro ⟨huO,huK⟩
      change u = t
      by_contra H
      exact (hOo ⟨hU huO,H⟩) huK.2
    · intro hu
      have he : u = t := hu
      subst u
      exact ⟨htU,ht⟩
  apply ((hKc.finite hKd).image y).subset
  intro b hb
  obtain ⟨t,ht,_⟩ := hb
  have hr : (1,b) ∈ range γ := ⟨t,ht⟩
  rw [← hper'.image_Icc hT 0, zero_add] at hr
  obtain ⟨u,hu,huEq⟩ := hr
  exact ⟨u,⟨hu,congrArg Prod.fst huEq⟩,congrArg Prod.snd huEq⟩


/-- Every real periodic trajectory closes after one left and one right passage.
The first return strictly preserves order on the finite set of positive hits. -/
theorem Setup.onePair {F g V : ℝ → ℝ} {I : Set ℝ} (S : Setup F g V I)
    {γ : ℝ → Perko.Plane} (J : PeriodicSol (F:=F) (g:=g) I γ) :
    ∃ p : Passage γ true, ∃ q : Passage γ false,
      p.last = q.first ∧ p.upper = q.upper ∧ p.lower = q.lower ∧
      Function.Periodic γ (q.last - p.first) := by
  classical
  have hsol : Perko.Solves (field F g) γ := J.1
  have hmem : ∀ t, γ t ∈ InStrip I := J.2.2.2
  obtain ⟨hExists,hRight,hLeft,_⟩ := S.axisPassages J
  let A := {b : ℝ | ∃ t, γ t = (1,b) ∧ 0 < b}
  let : Finite A := (S.finite_upper J).to_subtype
  have make (x : A) : ∃ p : Passage γ true, ∃ q : Passage γ false,
      p.upper = x.1 ∧ p.last = q.first := by
    obtain ⟨t,ht,hpos⟩ := x.2
    have hxt : (γ t).1 = 1 := congrArg Prod.fst ht
    have hyt : 0 < (γ t).2 := (congrArg Prod.snd ht).symm ▸ hpos
    obtain ⟨p,hp⟩ := hRight t hxt hyt
    obtain ⟨q,hq⟩ := hLeft p.last p.onLast p.signLast
    refine ⟨p,q,?_,hq.symm⟩
    change (γ p.first).2 = x.1
    rw [hp,ht]
  choose p q hp hq using make
  let ret (x : A) : A :=
    ⟨(q x).upper, ⟨(q x).last,Prod.ext (q x).onLast rfl,(q x).upper_pos⟩⟩
  have hret : StrictMono ret := by
    intro x z hxz
    obtain ⟨px,_,_⟩ := S.graphAndArm hsol hmem (p x)
    obtain ⟨pz,_,_⟩ := S.graphAndArm hsol hmem (p z)
    obtain ⟨qx,_,_⟩ := S.graphAndArm hsol hmem (q x)
    obtain ⟨qz,_,_⟩ := S.graphAndArm hsol hmem (q z)
    have hA := PassageGraphs.endpoint_order px pz (fun _ _ h => S.align J J h)
      (show (p x).upper < (p z).upper by rw [hp,hp]; exact hxz)
    have hAl (x : A) : (p x).lower = (q x).lower := by
      change (γ (p x).last).2 = (γ (q x).first).2
      rw [hq]
    have hD : (q z).lower < (q x).lower := by rw [← hAl,← hAl]; exact hA
    change (q x).upper < (q z).upper
    rcases lt_trichotomy (q x).upper (q z).upper with h | h | h
    · exact h
    · have hpoint : γ (q x).last = γ (q z).last :=
        Prod.ext ((q x).onLast.trans (q z).onLast.symm) h
      have hEq := (Passage.same_ends_of_intersect (q x) (q z)
        ⟨(q x).before.le,le_rfl⟩ ⟨(q z).before.le,le_rfl⟩
        (S.align J J hpoint)).1
      exact False.elim (hD.ne hEq.symm)
    · have hA' := PassageGraphs.endpoint_order qz qx (fun _ _ h => S.align J J h) h
      exact False.elim (lt_asymm hA' hD)
  obtain ⟨t,ht,htp⟩ := hExists
  let x : A := ⟨(γ t).2,⟨t,Prod.ext ht rfl,htp⟩⟩
  have hFixed : ret x = x := congrFun hret.eq_id x
  have hU : (p x).upper = (q x).upper := (hp x).trans (congrArg Subtype.val hFixed).symm
  have hL : (p x).lower = (q x).lower := by
    change (γ (p x).last).2 = (γ (q x).first).2
    rw [hq]
  have hc : γ (p x).first = γ (q x).last :=
    Prod.ext ((p x).onFirst.trans (q x).onLast.symm) hU
  have hAlign := S.align J J hc
  refine ⟨p x,q x,hq x,hU,hL,?_⟩
  intro w
  have h := (hAlign (w-(p x).first)).symm
  have h₁ : (q x).last+(w-(p x).first) = w+((q x).last-(p x).first) := by ring
  have h₂ : (p x).first+(w-(p x).first) = w := by ring
  rwa [h₁,h₂] at h

/-- An actual orbit has matching geometric half-width and midpoint witnesses.
Both arms come from the same periodic representative. -/
structure CycleMatch (F V : ℝ → ℝ) (I : Set ℝ) (C : Set Perko.Plane) where
  A : ℝ
  B : ℝ
  Aneg : A < 0
  Bpos : 0 < B
  R : AxisArm F V I A B true
  L : AxisArm F V I A B false
  Bmem : (1,B) ∈ C

noncomputable def CycleMatch.width {F V : ℝ → ℝ} {I : Set ℝ} {C : Set Perko.Plane}
    (m : CycleMatch F V I C) : ℝ := (m.B-m.A)/2

noncomputable def CycleMatch.midpoint {F V : ℝ → ℝ} {I : Set ℝ} {C : Set Perko.Plane}
    (m : CycleMatch F V I C) : ℝ := (m.B+m.A)/2

/-- Genuine first-order trajectories give both (5.2) equations with
matching transverse endpoints. No assumption of global half-width coverage. -/
theorem Setup.cycleMatch {F g V : ℝ → ℝ} {I : Set ℝ} (S : Setup F g V I)
    {C : Set Perko.Plane} (P : Perko.IsPeriodicOrbit (field F g) C)
    (hC : C ⊆ InStrip I) :
    ∃ γ : ℝ → Perko.Plane, ∃ p : Passage γ true, ∃ _q : Passage γ false,
      ∃ m : CycleMatch F V I C, PeriodicSol (F:=F) (g:=g) I γ ∧
      range γ = C ∧ p.upper = m.B ∧ p.lower = m.A ∧
      Nonempty (PassageGraph p) := by
  obtain ⟨γ,T,hT,hper,hder,⟨t,ht⟩,hEq⟩ := P
  have hmem : ∀ u, γ u ∈ InStrip I := fun u => hC (hEq ▸ mem_range_self u)
  have PJ : PeriodicSol (F:=F) (g:=g) I γ := ⟨hder,⟨T,hT,hper⟩,⟨t,0,ht⟩,hmem⟩
  obtain ⟨p,q,_,hB,hA,_⟩ := S.onePair PJ
  obtain ⟨P₀,a,_⟩ := S.graphAndArm hder hmem p
  obtain ⟨_,b,_⟩ := S.graphAndArm hder hmem q
  have hBm : (1,p.upper) ∈ C := by
    rw [← hEq]
    exact ⟨p.first, Prod.ext p.onFirst rfl⟩
  have b' : AxisArm F V I p.lower p.upper false := by
    rw [hA,hB]
    exact b
  exact ⟨γ,p,q,⟨p.lower,p.upper,p.lower_neg,p.upper_pos,a,b',hBm⟩,PJ,hEq,rfl,rfl,⟨P₀⟩⟩

/-- Distinct geometric cycles give distinct matching half-widths, since
distinct upper ordinates strictly separate both endpoints. -/
theorem Setup.width_injective {F g V : ℝ → ℝ} {I : Set ℝ} (S : Setup F g V I)
    {γ δ : ℝ → Perko.Plane} (J : PeriodicSol (F:=F) (g:=g) I γ)
    (J' : PeriodicSol (F:=F) (g:=g) I δ)
    {p : Passage γ true} {q : Passage δ true}
    (P : PassageGraph p) (Q : PassageGraph q)
    (he : (p.upper-p.lower)/2 = (q.upper-q.lower)/2) :
    range γ = range δ := by
  have hB : p.upper = q.upper := by
    rcases lt_trichotomy p.upper q.upper with H|H|H
    · have h := PassageGraphs.endpoint_order P Q (fun _ _ h => S.align J J' h) H
      linarith
    · exact H
    · have h := PassageGraphs.endpoint_order Q P (fun _ _ h => S.align J' J h) H
      linarith
  have hp : γ p.first = δ q.first :=
    Prod.ext (p.onFirst.trans q.onFirst.symm) hB
  have h := S.align J J' hp
  ext w
  constructor
  · rintro ⟨t,rfl⟩
    refine ⟨q.first + (t-p.first),?_⟩
    have H := (h (t-p.first)).symm
    have eq : p.first+(t-p.first) = t := by ring
    rwa [eq] at H
  · rintro ⟨t,rfl⟩
    refine ⟨p.first + (t-q.first),?_⟩
    have H := h (t-q.first)
    have eq : q.first+(t-q.first) = t := by ring
    rwa [eq] at H

/-- Counting reduction requiring only the direction from an actual periodic
orbit to a matching width. Other widths do not need any geometric realization. -/
theorem Setup.atMostTwo_of_match {F g V : ℝ → ℝ} {I : Set ℝ} (S : Setup F g V I)
    (widthOK : ℝ → Prop) (hcount : Perko.AtMostTwo widthOK)
    (hW : ∀ C (m : CycleMatch F V I C), widthOK m.width) :
    Perko.AtMostTwo (fun C => Perko.IsPeriodicOrbit (field F g) C ∧ C ⊆ InStrip I) := by
  intro C₁ C₂ C₃ h₁ h₂ h₃
  obtain ⟨γ,p,_,m,J,hγ,hBp,hAp,⟨P⟩⟩ := S.cycleMatch h₁.1 h₁.2
  obtain ⟨δ,q,_,n,J',hδ,hBq,hAq,⟨Q⟩⟩ := S.cycleMatch h₂.1 h₂.2
  obtain ⟨ε,r,_,o,J'',hε,hBr,hAr,⟨R⟩⟩ := S.cycleMatch h₃.1 h₃.2
  rcases hcount _ _ _ (hW _ m) (hW _ n) (hW _ o) with H|H|H
  · left
    rw [← hγ,← hδ]
    apply S.width_injective J J' P Q
    simpa [hBp,hAp,hBq,hAq,CycleMatch.width] using H
  · right; left
    rw [← hγ,← hε]
    apply S.width_injective J J'' P R
    simpa [hBp,hAp,hBr,hAr,CycleMatch.width] using H
  · right; right
    rw [← hδ,← hε]
    apply S.width_injective J' J'' Q R
    simpa [hBq,hAq,hBr,hAr,CycleMatch.width] using H

end Perko.Standard
