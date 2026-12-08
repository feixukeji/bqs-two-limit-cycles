import Perko.MatchingGeometry

namespace Perko.Standard
open Set
open scoped Topology

private theorem PassageGraph.trajectory_eq {γ : ℝ → Plane} {right : Bool}
    {p : Passage γ right} (P : PassageGraph p)
    (hmono : StrictMonoOn (fun t => (γ t).2) (Icc p.first p.last) ∨
      StrictAntiOn (fun t => (γ t).2) (Icc p.first p.last)) :
    γ '' Icc p.first p.last = (fun y => (P.x y,y)) '' Icc p.lower p.upper := by
  ext z
  constructor
  · rintro ⟨t,ht,rfl⟩
    have hy : (γ t).2 ∈ Icc p.lower p.upper := by
      have hFirst : p.first ∈ Icc p.first p.last := ⟨le_rfl,p.before.le⟩
      have hLast : p.last ∈ Icc p.first p.last := ⟨p.before.le,le_rfl⟩
      rcases hmono with h|h
      · have h₁ := h.monotoneOn hFirst ht ht.1
        have h₂ := h.monotoneOn ht hLast ht.2
        cases right
        · exact ⟨h₁,h₂⟩
        · have hh : (γ p.last).2 < (γ p.first).2 := p.signLast.trans p.signFirst
          exact (hh.not_ge (h₁.trans h₂)).elim
      · have h₁ := h.antitoneOn hFirst ht ht.1
        have h₂ := h.antitoneOn ht hLast ht.2
        cases right
        · have hh : (γ p.first).2 < (γ p.last).2 := p.signFirst.trans p.signLast
          exact (hh.not_ge (h₂.trans h₁)).elim
        · exact ⟨h₂,h₁⟩
    obtain ⟨s,hs,h⟩ := P.witness (γ t).2 hy
    have he : (γ s).2=(γ t).2 := by rw [h]
    have hst : s=t := hmono.elim (fun H => H.injOn hs ht he) (fun H => H.injOn hs ht he)
    exact ⟨(γ t).2,hy,by simpa [hst] using h.symm⟩
  · rintro ⟨y,hy,rfl⟩
    exact P.witness y hy

/-- Both graphs of a closed orbit in the actual potential strip, with
an exact orbit-range identity. -/
structure OrbitLens (I : Set ℝ) (C : Set Plane) where
  a : ℝ
  b : ℝ
  aneg : a<0
  bpos : 0<b
  L : ℝ → ℝ
  R : ℝ → ℝ
  Lc : ContinuousOn L (Icc a b)
  Rc : ContinuousOn R (Icc a b)
  La : L a=1
  Lb : L b=1
  Ra : R a=1
  Rb : R b=1
  signs : ∀ y ∈ Ioo a b, L y<1 ∧ 1<R y
  bound : ∀ y ∈ Icc a b, L y∈I ∧ R y∈I
  eq_range : C = ((fun y => (L y,y)) '' Icc a b) ∪ ((fun y => (R y,y)) '' Icc a b)

private theorem Setup.passage_monotone {F g V : ℝ → ℝ} {I : Set ℝ}
    (S : Setup F g V I) {γ : ℝ → Plane} (J : PeriodicSol (F:=F) (g:=g) I γ)
    {right : Bool} (p : Passage γ right) :
    StrictMonoOn (fun t => (γ t).2) (Icc p.first p.last) ∨
      StrictAntiOn (fun t => (γ t).2) (Icc p.first p.last) := by
  have hγc : Continuous γ := (show Differentiable ℝ γ from fun t =>
    (J.1 t).differentiableAt).continuous
  have hd (t : ℝ) : HasDerivAt (fun t => (γ t).2) (-g (γ t).1) t := by
    simpa [field] using (J.1 t).hasFDerivAt.snd.hasDerivAt
  cases right
  · left
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) hγc.snd.continuousOn
    intro t ht
    rw [interior_Icc] at ht
    rw [(hd t).deriv]
    exact neg_pos.mpr (S.gLeft _ (J.2.2.2 t) (p.side t ht))
  · right
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _) hγc.snd.continuousOn
    intro t ht
    rw [interior_Icc] at ht
    rw [(hd t).deriv]
    exact neg_neg_of_pos (S.gRight _ (J.2.2.2 t) (p.side t ht))

/-- Produce both lenses and their actual return constituents in a common
representation, useful for arranging nested bounds. -/
theorem Setup.orbitLens {F g V : ℝ → ℝ} {I : Set ℝ} (S : Setup F g V I)
    {C : Set Plane} (hC : IsPeriodicOrbit (field F g) C) (hCI : C⊆InStrip I) :
    ∃ (γ : ℝ → Plane) (p : Passage γ true) (q : Passage γ false)
      (P : PassageGraph p) (Q : PassageGraph q) (D : OrbitLens I C),
      PeriodicSol (F:=F) (g:=g) I γ ∧ range γ=C ∧
      D.a=p.lower ∧ D.b=p.upper ∧ D.L=Q.x ∧ D.R=P.x := by
  obtain ⟨γ,T,hT,hper,hsol,⟨t,ht⟩,hr⟩ := hC
  have hmem (t : ℝ) : γ t ∈ InStrip I := hCI (hr ▸ mem_range_self t)
  let J : PeriodicSol (F:=F) (g:=g) I γ := ⟨hsol,⟨T,hT,hper⟩,⟨t,0,ht⟩,hmem⟩
  obtain ⟨p,q,hJoin,hu,hl,hPeriod⟩ := S.onePair J
  obtain ⟨P,_,_⟩ := S.graphAndArm hsol hmem p
  obtain ⟨Q,_,_⟩ := S.graphAndArm hsol hmem q
  have hT₀ : 0<q.last-p.first := by linarith [p.before,q.before,hJoin]
  have hR : C=γ '' Icc p.first q.last := by
    have hp' : Function.Periodic γ (q.last-p.first) := hPeriod
    rw [← hr,← hp'.image_Icc hT₀ p.first]
    congr 2
    ring
  have hj : Icc p.first q.last=Icc q.first q.last ∪ Icc p.first p.last := by
    rw [hJoin]
    rw [union_comm,Icc_union_Icc_eq_Icc (hJoin ▸ p.before.le) q.before.le]
  have he := Q.trajectory_eq (S.passage_monotone J q)
  have he' := P.trajectory_eq (S.passage_monotone J p)
  have hLi : ∀ y ∈ Icc p.lower p.upper, Q.x y ∈ I := by
    intro y hy
    obtain ⟨t,ht,H⟩ := Q.witness y (by rwa [← hl,← hu])
    have H' := hmem t
    rwa [H] at H'
  have hRi : ∀ y ∈ Icc p.lower p.upper, P.x y ∈ I := by
    intro y hy
    obtain ⟨t,ht,H⟩ := P.witness y hy
    have H' := hmem t
    rwa [H] at H'
  let D : OrbitLens I C := {
    a := p.lower
    b := p.upper
    aneg := p.lower_neg
    bpos := p.upper_pos
    L := Q.x
    R := P.x
    Lc := by rw [hl,hu]; exact Q.cont
    Rc := P.cont
    La := by rw [hl]; exact Q.lower_one
    Lb := by rw [hu]; exact Q.upper_one
    Ra := P.lower_one
    Rb := P.upper_one
    signs := fun y hy => ⟨Q.flank y (by rwa [← hl,← hu]),P.flank y hy⟩
    bound := fun y hy => ⟨hLi y hy,hRi y hy⟩
    eq_range := by rw [hR,hj,image_union,he,he',hl,hu]
  }
  refine ⟨γ,p,q,P,Q,D,J,?_,rfl,rfl,rfl,rfl⟩
  exact hr


namespace OrbitLens
variable {I : Set ℝ} {C : Set Plane} (D : OrbitLens I C)

def filled : Set Plane := {z | z.2 ∈ Icc D.a D.b ∧ D.L z.2 ≤ z.1 ∧ z.1 ≤ D.R z.2}
def opened : Set Plane := {z | z.2 ∈ Ioo D.a D.b ∧ D.L z.2 < z.1 ∧ z.1 < D.R z.2}

theorem opened_subset : D.opened ⊆ D.filled := fun _ h => ⟨⟨h.1.1.le,h.1.2.le⟩,h.2.1.le,h.2.2.le⟩

theorem flank_le (y : ℝ) (hy : y∈Icc D.a D.b) : D.L y≤D.R y := by
  by_cases ha : y=D.a
  · simp [ha,D.La,D.Ra]
  by_cases hb : y=D.b
  · simp [hb,D.Lb,D.Rb]
  obtain ⟨hl,hr⟩ := D.signs y ⟨lt_of_le_of_ne hy.1 (Ne.symm ha),lt_of_le_of_ne hy.2 hb⟩
  exact (hl.trans hr).le

theorem isOpen_opened : IsOpen D.opened := by
  rw [isOpen_iff_mem_nhds]
  intro z hz
  have hy : ∀ᶠ w : Plane in 𝓝 z, w.2 ∈ Ioo D.a D.b :=
    continuous_snd.continuousAt (isOpen_Ioo.mem_nhds hz.1)
  have hi : Icc D.a D.b ∈ 𝓝 z.2 :=
    Filter.mem_of_superset (isOpen_Ioo.mem_nhds hz.1) Ioo_subset_Icc_self
  have hL := (D.Lc z.2 (D.opened_subset hz).1).continuousAt hi
  have hR := (D.Rc z.2 (D.opened_subset hz).1).continuousAt hi
  have h₁ := (hL.comp continuous_snd.continuousAt).eventually_lt continuous_fst.continuousAt hz.2.1
  have h₂ := continuous_fst.continuousAt.eventually_lt (hR.comp continuous_snd.continuousAt) hz.2.2
  filter_upwards [hy,h₁,h₂] with w hw hl hr
  exact ⟨hw,hl,hr⟩

theorem isClosed_filled : IsClosed D.filled := by
  let A := {z : Plane | z.2∈Icc D.a D.b}
  have hA : IsClosed A := isClosed_Icc.preimage continuous_snd
  have hL : ContinuousOn (fun z : Plane => D.L z.2) A :=
    D.Lc.comp continuous_snd.continuousOn (fun _ h => h)
  have hR : ContinuousOn (fun z : Plane => D.R z.2) A :=
    D.Rc.comp continuous_snd.continuousOn (fun _ h => h)
  have h₁ := hA.isClosed_le hL continuous_fst.continuousOn
  have h₂ := hA.isClosed_le continuous_fst.continuousOn hR
  convert h₁.inter h₂ using 1
  ext z
  change (_ ∧ _ ∧ _) ↔ (_ ∧ _) ∧ (_ ∧ _)
  tauto

theorem isCompact_filled : IsCompact D.filled := by
  obtain ⟨l,hl⟩ := isCompact_Icc.bddBelow_image D.Lc
  obtain ⟨r,hr⟩ := isCompact_Icc.bddAbove_image D.Rc
  apply (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset D.isClosed_filled
  intro z hz
  exact ⟨⟨(hl ⟨z.2,hz.1,rfl⟩).trans hz.2.1,hz.2.2.trans (hr ⟨z.2,hz.1,rfl⟩)⟩,hz.1⟩

theorem filled_sdiff_opened : D.filled \ D.opened = C := by
  refine Eq.trans ?_ D.eq_range.symm
  ext z
  constructor
  · rintro ⟨hz,hn⟩
    have he : z.1=D.L z.2 ∨ z.1=D.R z.2 := by
      by_contra! h
      have hl := lt_of_le_of_ne hz.2.1 (Ne.symm h.1)
      have hr := lt_of_le_of_ne hz.2.2 h.2
      by_cases ha : z.2=D.a
      · rw [ha,D.La] at hl
        rw [ha,D.Ra] at hr
        exact (lt_irrefl _ (hl.trans hr))
      by_cases hb : z.2=D.b
      · rw [hb,D.Lb] at hl
        rw [hb,D.Rb] at hr
        exact (lt_irrefl _ (hl.trans hr))
      exact hn ⟨⟨lt_of_le_of_ne hz.1.1 (Ne.symm ha),lt_of_le_of_ne hz.1.2 hb⟩,hl,hr⟩
    change z∈_ ∨ z∈_
    rcases he with he|he
    · exact Or.inl ⟨z.2,hz.1,Prod.ext he.symm rfl⟩
    · exact Or.inr ⟨z.2,hz.1,Prod.ext he.symm rfl⟩
  · rintro (⟨y,hy,rfl⟩ | ⟨y,hy,rfl⟩)
    · exact ⟨⟨hy,le_rfl,D.flank_le y hy⟩,fun h => (lt_irrefl _) h.2.1⟩
    · exact ⟨⟨hy,D.flank_le y hy,le_rfl⟩,fun h => (lt_irrefl _) h.2.2⟩

end OrbitLens

private theorem lt_throughout {a b : ℝ} {f g : ℝ → ℝ} 
    (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b))
    (hne : ∀ y ∈ Icc a b, f y≠g y) (ha : f a<g a) :
    ∀ y ∈ Icc a b, f y<g y := by
  intro y hy
  by_contra! h
  let d := f-g
  have hc : ContinuousOn d (Icc a y) := (hf.sub hg).mono (Icc_subset_Icc_right hy.2)
  obtain ⟨z,hz,he⟩ := intermediate_value_Icc hy.1 hc
    (show (0:ℝ) ∈ Icc (d a) (d y) from ⟨sub_nonpos.mpr ha.le,sub_nonneg.mpr h⟩)
  exact hne z ⟨hz.1,hz.2.trans hy.2⟩ (sub_eq_zero.mp he)

namespace OrbitLens
variable {I : Set ℝ} {C E : Set Plane} (D : OrbitLens I C) (B : OrbitLens I E)

theorem filled_nested (ha : B.a<D.a) (hb : D.b<B.b) (hd : Disjoint C E) :
    D.filled ⊆ B.opened := by
  have hs : Icc D.a D.b ⊆ Icc B.a B.b :=
    fun _ h => ⟨ha.le.trans h.1,h.2.trans hb.le⟩
  have hd' : ∀ y ∈ Icc D.a D.b, B.L y≠D.L y ∧ D.R y≠B.R y := by
    intro y hy
    have hCl : (D.L y,y) ∈ C := (le_of_eq D.eq_range.symm) (Or.inl ⟨y,hy,rfl⟩)
    have hCr : (D.R y,y) ∈ C := (le_of_eq D.eq_range.symm) (Or.inr ⟨y,hy,rfl⟩)
    have hEl : (B.L y,y) ∈ E := (le_of_eq B.eq_range.symm) (Or.inl ⟨y,hs hy,rfl⟩)
    have hEr : (B.R y,y) ∈ E := (le_of_eq B.eq_range.symm) (Or.inr ⟨y,hs hy,rfl⟩)
    constructor
    · intro h
      rw [h] at hEl
      exact Set.disjoint_left.mp hd hCl hEl
    · intro h
      rw [h] at hCr
      exact Set.disjoint_left.mp hd hCr hEr
  have H := B.signs D.a ⟨ha,(D.aneg.trans D.bpos).trans hb⟩
  have hL := lt_throughout (B.Lc.mono hs) D.Lc (fun y hy => (hd' y hy).1)
    (show B.L D.a<D.L D.a by simpa [D.La] using H.1)
  have hR := lt_throughout D.Rc (B.Rc.mono hs) (fun y hy => (hd' y hy).2)
    (show D.R D.a<B.R D.a by simpa [D.Ra] using H.2)
  intro z hz
  exact ⟨⟨ha.trans_le hz.1.1,hz.1.2.trans_lt hb⟩,
    (hL _ hz.1).trans_le hz.2.1,hz.2.2.trans_lt (hR _ hz.1)⟩

theorem subset_filled : C ⊆ D.filled := by
  intro z hz
  have : z∈D.filled \ D.opened := D.filled_sdiff_opened.symm ▸ hz
  exact this.1

theorem disjoint_opened : Disjoint C D.opened := by
  apply Set.disjoint_left.mpr
  intro z hz h
  have : z∈D.filled \ D.opened := D.filled_sdiff_opened.symm ▸ hz
  exact this.2 h

theorem filled_inStrip (hc : Convex ℝ I) : D.filled ⊆ InStrip I := by
  intro z hz
  exact (convex_iff_ordConnected.mp hc).out (D.bound _ hz.1).1 (D.bound _ hz.1).2 hz.2

theorem frontier_filled : frontier D.filled ⊆ C := by
  rw [frontier,D.isClosed_filled.closure_eq]
  refine Subset.trans ?_ (le_of_eq D.filled_sdiff_opened)
  exact sdiff_subset_sdiff_right (interior_maximal D.opened_subset D.isOpen_opened)

theorem frontier_opened : frontier D.opened ⊆ C := by
  rw [frontier,D.isOpen_opened.interior_eq]
  refine Subset.trans ?_ (le_of_eq D.filled_sdiff_opened)
  exact sdiff_subset_sdiff_left (closure_minimal D.opened_subset D.isClosed_filled)

theorem section_mem_filled (y : ℝ) (hy : y∈Icc D.a D.b) :
    ((1,y) : Plane) ∈ D.filled := by
  by_cases ha : y=D.a
  · exact ⟨hy,by simp [ha,D.La],by simp [ha,D.Ra]⟩
  by_cases hb : y=D.b
  · exact ⟨hy,by simp [hb,D.Lb],by simp [hb,D.Rb]⟩
  obtain ⟨hl,hr⟩ := D.signs y ⟨lt_of_le_of_ne hy.1 (Ne.symm ha),lt_of_le_of_ne hy.2 hb⟩
  exact ⟨hy,hl.le,hr.le⟩

end OrbitLens

private theorem OrbitLens.section_only_endpoints {I : Set ℝ} {C : Set Plane}
    (D : OrbitLens I C) {y : ℝ} (h : ((1,y):Plane) ∈ C) : y=D.a ∨ y=D.b := by
  have hz : ((1,y):Plane) ∈ D.filled \ D.opened := D.filled_sdiff_opened.symm ▸ h
  by_contra! he
  have hy : y∈Ioo D.a D.b :=
    ⟨lt_of_le_of_ne hz.1.1.1 (Ne.symm he.1),lt_of_le_of_ne hz.1.1.2 he.2⟩
  exact hz.2 ⟨hy,D.signs y hy⟩

theorem Setup.positive_section_unique {F g V : ℝ → ℝ} {I : Set ℝ} (S : Setup F g V I)
    {C : Set Plane} (hC : IsPeriodicOrbit (field F g) C) (hCI : C ⊆ InStrip I)
    {y z : ℝ} (hy : 0<y) (hz : 0<z) (hym : ((1,y):Plane)∈C)
    (hzm : ((1,z):Plane)∈C) : y=z := by
  obtain ⟨_,_,_,_,_,D,_⟩ := S.orbitLens hC hCI
  have hy' := (D.section_only_endpoints hym).resolve_left (ne_of_gt (D.aneg.trans hy))
  have hz' := (D.section_only_endpoints hzm).resolve_left (ne_of_gt (D.aneg.trans hz))
  exact hy'.trans hz'.symm

private theorem OrbitLens.upper_mem {I : Set ℝ} {C : Set Plane}
    (D : OrbitLens I C) : ((1,D.b):Plane)∈C :=
  (le_of_eq D.eq_range.symm) (Or.inl ⟨D.b,⟨(D.aneg.trans D.bpos).le,le_rfl⟩,by simp [D.Lb]⟩)

/-- Two distinct cycles bound a compact annulus in the original strip.
The closed transverse segment belongs to the annulus and meets its bounding
cycles only at its endpoints. The annulus excludes the equilibrium. -/
theorem Setup.compact_between_cycles {F g V : ℝ → ℝ} {I : Set ℝ} (S : Setup F g V I)
    {C E : Set Plane} (hC : IsPeriodicOrbit (field F g) C) (hCI : C ⊆ InStrip I)
    (hE : IsPeriodicOrbit (field F g) E) (hEI : E ⊆ InStrip I) (hne : C≠E) :
    ∃ (K : Set Plane) (lo hi : ℝ),
      0<lo ∧ lo<hi ∧ IsCompact K ∧ K ⊆ InStrip I ∧ C ⊆ K ∧ E ⊆ K ∧
      frontier K ⊆ C ∪ E ∧ (∀ z ∈ K, field F g z ≠ 0) ∧
      (∀ y ∈ Icc lo hi, ((1,y):Plane) ∈ K) ∧
      (∀ y ∈ Ioo lo hi, ((1,y):Plane) ∉ C ∪ E) ∧
      (((1,lo):Plane)∈C ∧ ((1,hi):Plane)∈E ∨
        ((1,lo):Plane)∈E ∧ ((1,hi):Plane)∈C) := by
  obtain ⟨γ,p,q,P,Q,D,J,hr,ha,hb,_,_⟩ := S.orbitLens hC hCI
  obtain ⟨δ,p',q',P',Q',B,J',hr',ha',hb',_,_⟩ := S.orbitLens hE hEI
  have halign : ∀ s t, γ s = δ t → False := by
    intro s t h
    apply hne
    rw [← hr,← hr']
    have H := S.align J J' h
    ext z
    constructor
    · rintro ⟨v,rfl⟩
      exact ⟨t+(v-s),by simpa [show s+(v-s)=v by ring] using (H (v-s)).symm⟩
    · rintro ⟨v,rfl⟩
      exact ⟨s+(v-t),by simpa [show t+(v-t)=v by ring] using H (v-t)⟩
  have hd : Disjoint C E := by
    apply Set.disjoint_left.mpr
    intro z hz hz'
    obtain ⟨s,hs⟩ := hr.symm ▸ hz
    obtain ⟨t,ht⟩ := hr'.symm ▸ hz'
    exact halign s t (hs.trans ht.symm)
  have hm : D.b ≠ B.b := by
    intro he
    exact halign p.first p'.first (Prod.ext (p.onFirst.trans p'.onFirst.symm) (hb.symm.trans (he.trans hb')))
  have assemble {C E : Set Plane} (D : OrbitLens I C) (B : OrbitLens I E)
      (ha : B.a<D.a) (hb : D.b<B.b) (hd : Disjoint C E) :
      ∃ K : Set Plane, IsCompact K ∧ K ⊆ InStrip I ∧ C ⊆ K ∧ E ⊆ K ∧
        frontier K ⊆ C ∪ E ∧ (∀ z ∈ K, field F g z ≠ 0) ∧
        (∀ y ∈ Icc D.b B.b, ((1,y):Plane) ∈ K) ∧
        (∀ y ∈ Ioo D.b B.b, ((1,y):Plane) ∉ C ∪ E) := by
    let K := B.filled \ D.opened
    have hk : IsCompact K := B.isCompact_filled.inter_right D.isOpen_opened.isClosed_compl
    refine ⟨K,hk,(sdiff_subset.trans (B.filled_inStrip S.convex)),?_,?_,?_,?_,?_,?_⟩
    · intro z hz
      exact ⟨B.opened_subset (D.filled_nested B ha hb hd (D.subset_filled hz)),
        Set.disjoint_left.mp D.disjoint_opened hz⟩
    · intro z hz
      exact ⟨B.subset_filled hz,fun ho =>
        Set.disjoint_left.mp B.disjoint_opened hz (D.filled_nested B ha hb hd (D.opened_subset ho))⟩
    · have hF : frontier K ⊆ frontier B.filled ∪ frontier D.opened := by
        have hf := (frontier_inter_subset B.filled D.openedᶜ).trans
          (union_subset_union inter_subset_left inter_subset_right)
        change frontier (B.filled ∩ D.openedᶜ) ⊆ _
        simpa only [frontier_compl] using hf
      exact hF.trans (union_subset
        (B.frontier_filled.trans subset_union_right) (D.frontier_opened.trans subset_union_left))
    · intro z hz he
      have hI := B.filled_inStrip S.convex hz.1
      have hg : g z.1 = 0 := by
        have h := congrArg (fun w : Plane => w.2) he
        simpa [field] using h
      have h1 : z.1=1 := by
        rcases lt_trichotomy z.1 1 with h|h|h
        · exact ((S.gLeft _ hI h).ne hg).elim
        · exact h
        · exact ((S.gRight _ hI h).ne hg.symm).elim
      have hy : z.2=0 := by
        have h := congrArg (fun w : Plane => w.1) he
        simpa [field,h1,S.f1] using h
      have h₀ : z.2∈Ioo D.a D.b := by rw [hy]; exact ⟨D.aneg,D.bpos⟩
      obtain ⟨hl,hr⟩ := D.signs _ h₀
      exact hz.2 ⟨h₀,by rw [h1]; exact ⟨hl,hr⟩⟩
    · intro y hy
      refine ⟨B.section_mem_filled y ⟨(B.aneg.trans D.bpos).le.trans hy.1,hy.2⟩,?_⟩
      exact fun h => h.1.2.not_ge hy.1
    · intro y hy h
      rcases h with h|h
      · rcases D.section_only_endpoints h with he|he
        · exact ((D.aneg.trans D.bpos).trans hy.1).ne he.symm
        · exact hy.1.ne he.symm
      · rcases B.section_only_endpoints h with he|he
        · exact ((B.aneg.trans D.bpos).trans hy.1).ne he.symm
        · exact hy.2.ne he
  rcases lt_or_gt_of_ne hm with H|H
  · have hUpper : p.upper < p'.upper := by rwa [hb,hb'] at H
    have hLower := PassageGraphs.endpoint_order P P' (fun s t h => (halign s t h).elim) hUpper
    obtain ⟨K,hk,hi,hCk,hEk,hf,hn,hs,ht⟩ := assemble D B
      (by rwa [ha,ha']) H hd
    exact ⟨K,D.b,B.b,D.bpos,H,hk,hi,hCk,hEk,hf,hn,hs,ht,Or.inl ⟨D.upper_mem,B.upper_mem⟩⟩
  · have hUpper : p'.upper < p.upper := by rwa [hb,hb'] at H
    have hLower := PassageGraphs.endpoint_order P' P (fun s t h => (halign t s h.symm).elim) hUpper
    obtain ⟨K,hk,hi,hEk,hCk,hf,hn,hs,ht⟩ := assemble B D
      (by rwa [ha,ha']) H hd.symm
    exact ⟨K,B.b,D.b,B.bpos,H,hk,hi,hCk,hEk,hf.trans (le_of_eq (union_comm _ _)),hn,hs,(fun y hy h => ht y hy (by rwa [union_comm])),Or.inr ⟨B.upper_mem,D.upper_mem⟩⟩

end Perko.Standard
