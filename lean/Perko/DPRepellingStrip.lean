import Perko.DPFormIIINecessary
import OAI.Analysis.LienardCycles.GlobalODE

namespace Perko.NormalForms

open Set Filter OAI.QuinticLienard.GlobalODE
open scoped Topology ContDiff NNReal
noncomputable section

private theorem forward_unique_on_segment {X : Field} (hX : ContDiff ℝ 1 X)
    {T : ℝ} {γ β : ℝ → Plane}
    (hc : ContinuousOn γ (Icc 0 T)) (hb : ContinuousOn β (Icc 0 T))
    (hγ : ∀ t∈Ico 0 T, HasDerivWithinAt γ (X (γ t)) (Ici t) t)
    (hβ : ∀ t∈Ico 0 T, HasDerivWithinAt β (X (β t)) (Ici t) t)
    (h0 : γ 0 = β 0) : EqOn γ β (Icc 0 T) := by
  let K := γ '' Icc 0 T ∪ β '' Icc 0 T
  have hK : IsCompact K := (isCompact_Icc.image_of_continuousOn hc).union
    (isCompact_Icc.image_of_continuousOn hb)
  obtain ⟨W,k,b,hk,_,hW⟩ := exists_bounded_lipschitz_cutoff_on X hK
    isOpen_univ (subset_univ K) hX.contDiffOn
  apply ODE_solution_unique_of_mem_Icc_right
    (v := fun _ => W) (s:=fun _ => univ) (fun _ _ => hk.lipschitzOnWith) hc _ _ hb _ _ h0
  · intro t ht
    rw [(hW _ (Or.inl (mem_image_of_mem _ (Ico_subset_Icc_self ht)))).eq_of_nhds]
    exact hγ t ht
  · simp
  · intro t ht
    rw [(hW _ (Or.inr (mem_image_of_mem _ (Ico_subset_Icc_self ht)))).eq_of_nhds]
    exact hβ t ht
  · simp

private theorem family_agrees_locally {X : Field} (hX : ContDiff ℝ 1 X)
    {m : ℝ} {F : ℝ → ℝ → Plane} (hSol : ∀ y, ForwardFrom X (m,y) (F y))
    (y T : ℝ) :
    ∃ (W : Field) (k b : ℝ≥0) (hk : LipschitzWith k W) (hb : ∀ z, ‖W z‖≤b),
      (∀ᶠ q in 𝓝 y, ∀ t∈Icc 0 T, F q t = flow W hk hb (m,q) t) ∧
        ∀ t∈Icc 0 T, W (F y t) = X (F y t) := by
  have hCont (q : ℝ) : ContinuousOn (F q) (Ici 0) :=
    fun t ht => ((hSol q).2 t ht).continuousWithinAt
  let K := F y '' Icc 0 T
  have hkC : IsCompact K := isCompact_Icc.image_of_continuousOn ((hCont y).mono fun _ ht => ht.1)
  obtain ⟨W,k,b,hk,hb,hW⟩ := exists_bounded_lipschitz_cutoff_on X hkC
    isOpen_univ (subset_univ K) hX.contDiffOn
  let G (q : ℝ × ℝ) := flow W hk hb (m,q.1) q.2
  have hcG : Continuous G :=
    (continuous_flow W hk hb).comp
      (show Continuous (fun p : ℝ × ℝ => ((m,p.1),p.2)) by fun_prop)
  have hh (t : ℝ) (ht : t∈Icc 0 T) : W (F y t)=X (F y t) :=
    (hW _ (mem_image_of_mem _ ht)).eq_of_nhds
  have hEq0 : EqOn (F y) (G ∘ fun t => (y,t)) (Icc 0 T) := by
    apply ODE_solution_unique_of_mem_Icc_right
      (v:=fun _ => W) (s:=fun _ => univ) (fun _ _ => hk.lipschitzOnWith)
      ((hCont y).mono fun _ ht => ht.1) _ _ (hcG.comp (by fun_prop)).continuousOn _ _
      (by simp [G,(hSol y).1])
    · intro t ht
      rw [hh t (Ico_subset_Icc_self ht)]
      exact ((hSol y).2 t ht.1).mono (Ici_subset_Ici.mpr ht.1)
    · simp
    · intro t ht
      exact (flow_deriv W hk hb (m,y) t).hasDerivWithinAt
    · simp
  have hev : ∀ᶠ q in 𝓝 y, ∀ t∈Icc 0 T, W (G (q,t))=X (G (q,t)) := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro t ht
    have h : W =ᶠ[𝓝 (G (y,t))] X := by
      have h : F y t=G (y,t) := hEq0 ht
      rw [← h]
      exact hW _ (mem_image_of_mem _ ht)
    exact (hcG.continuousAt (x:=(y,t))).eventually (h.mono (fun _ h => h))
  refine ⟨W,k,b,hk,hb,?_,hh⟩
  filter_upwards [hev] with q hq
  change EqOn (F q) (G ∘ fun t => (q,t)) (Icc 0 T)
  apply forward_unique_on_segment hX ((hCont q).mono fun _ ht => ht.1)
    (hcG.comp (by fun_prop)).continuousOn _ _ (by simp [G,(hSol q).1])
  · intro t ht
    exact ((hSol q).2 t ht.1).mono (Ici_subset_Ici.mpr ht.1)
  · intro t ht
    change HasDerivWithinAt (fun s => G (q,s)) (X (G (q,t))) (Ici t) t
    rw [← hq t (Ico_subset_Icc_self ht)]
    exact (flow_deriv W hk hb (m,q) t).hasDerivWithinAt

private theorem strict_up_after {Y : ℝ → ℝ} {s v : ℝ}
    (hd : HasDerivAt Y v s) (hv : 0<v) :
    ∀ᶠ t in 𝓝[>] s, Y s < Y t := by
  have hh := (hd.tendsto_slope.mono_left (nhdsGT_le_nhdsNE s)).eventually (Ioi_mem_nhds hv)
  filter_upwards [hh,self_mem_nhdsWithin] with t ht hst
  rw [slope_def_field] at ht
  exact sub_pos.mp ((div_pos_iff_of_pos_right (sub_pos.mpr hst)).mp ht)

private theorem strict_down_after {Y : ℝ → ℝ} {s v : ℝ}
    (hd : HasDerivAt Y v s) (hv : v<0) :
    ∀ᶠ t in 𝓝[>] s, Y t < Y s := by
  filter_upwards [strict_up_after hd.neg (neg_pos.mpr hv)] with t ht
  exact neg_lt_neg_iff.mp ht

/-- A left half-strip with outward pointing horizontal sides can still
force forward escape. This is a shooting argument: the lower and upper
exit data are disjoint open sets of ordinates, and neither is empty. -/
theorem dp_repelling_halfstrip_no_forwardBounded {X : Field} (hX : ContDiff ℝ 1 X)
    {m a A k : ℝ} (ha : a<A) (hk : 0<k)
    (hxd : ∀ x ≤ m, ∀ y, y∈Icc a A → (X (x,y)).1≤-k)
    (hlow : ∀ x ≤ m, (X (x,a)).2<0)
    (hhigh : ∀ x ≤ m, 0<(X (x,A)).2) :
    ¬ForwardBounded X := by
  intro hB
  let m₀ := m-1
  have hm₀ : m₀ < m := by dsimp [m₀]; linarith
  choose F hSol using fun y : ℝ => (hB (m₀,y)).1
  let Y (y t : ℝ) := (F y t).2
  let x (y t : ℝ) := (F y t).1
  have hC (y : ℝ) : ContinuousOn (F y) (Ici 0) :=
    fun t ht => ((hSol y).2 t ht).continuousWithinAt
  have hy0 (y : ℝ) : Y y 0=y := congrArg Prod.snd (hSol y).1
  have hx0 (y : ℝ) : x y 0=m₀ := congrArg Prod.fst (hSol y).1
  let Up : Set ℝ := {y | ∃ T≥0, A<Y y T ∧ ∀ t∈Icc 0 T, a<Y y t}
  let Down : Set ℝ := {y | ∃ T≥0, Y y T<a ∧ ∀ t∈Icc 0 T, Y y t<A}
  have hOpen (M N : ℝ) (up : Bool) :
      IsOpen {y | ∃ T≥0,
        (if up then M<Y y T else Y y T<M) ∧
        ∀ t∈Icc 0 T, if up then N<Y y t else Y y t<N} := by
    apply isOpen_iff_mem_nhds.mpr
    rintro y ⟨T,hT,hM,hN⟩
    obtain ⟨W,l,b,hl,hb,hEq,_⟩ := family_agrees_locally hX hSol y T
    let G (p : ℝ × ℝ) := (flow W hl hb (m₀,p.1) p.2).2
    have hcG : Continuous G := continuous_snd.comp ((continuous_flow W hl hb).comp
      (show Continuous (fun p : ℝ × ℝ => ((m₀,p.1),p.2)) by fun_prop))
    have hG (t : ℝ) (ht : t∈Icc 0 T) : Y y t = G (y,t) :=
      congrArg Prod.snd ((hEq.self_of_nhds) t ht)
    have hE1 : ∀ᶠ q in 𝓝 y, if up then M<G (q,T) else G (q,T)<M := by
      have hc : ContinuousAt (fun q : ℝ => G (q,T)) y := hcG.continuousAt.comp
        (continuous_id.prodMk continuous_const).continuousAt
      rw [hG T ⟨hT,le_rfl⟩] at hM
      cases up <;> simp only [Bool.false_eq_true,ite_false,ite_true] at *
      · exact hc.eventually_lt_const hM
      · exact hc.eventually_const_lt hM
    have hE2 : ∀ᶠ q in 𝓝 y, ∀ t∈Icc 0 T, if up then N<G (q,t) else G (q,t)<N := by
      apply isCompact_Icc.eventually_forall_of_forall_eventually
      intro t ht
      have hN := hN t ht
      rw [hG t ht] at hN
      cases up <;> simp only [Bool.false_eq_true,ite_false,ite_true] at *
      · exact (hcG.continuousAt (x:=(y,t))).eventually_lt_const hN
      · exact (hcG.continuousAt (x:=(y,t))).eventually_const_lt hN
    filter_upwards [hEq,hE1,hE2] with q hq hq1 hq2
    refine ⟨T,hT,?_,?_⟩
    · have he : Y q T = G (q,T) := congrArg Prod.snd (hq T ⟨hT,le_rfl⟩)
      simpa only [he] using hq1
    · intro t ht
      have he : Y q t = G (q,t) := congrArg Prod.snd (hq t ht)
      simpa only [he] using hq2 t ht
  have hUp : IsOpen Up := hOpen A a true
  have hDown : IsOpen Down := hOpen a A false
  have hDisj : Disjoint Up Down := by
    apply disjoint_left.mpr
    rintro y ⟨T,hT,hTU,hpreU⟩ ⟨S,hS,hSD,hpreD⟩
    rcases le_total T S with h|h
    · exact (hpreD T ⟨hT,h⟩).not_gt hTU
    · exact (hpreU S ⟨hS,h⟩).not_gt hSD
  have before_gate (y T : ℝ) (hT : 0 ≤ T)
      (hy : ∀ t ∈ Icc 0 T, Y y t ∈ Icc a A) : x y T ≤ m := by
    by_contra! hgate
    have hcx : ContinuousOn (x y) (Icc 0 T) := (hC y).fst.mono fun t ht => ht.1
    let E := Icc 0 T ∩ {t | x y t=m}
    have hE : IsCompact E := isCompact_Icc.of_isClosed_subset
      (hcx.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) inter_subset_left
    obtain ⟨u,hu,he⟩ := intermediate_value_Icc hT hcx ⟨by rw [hx0]; exact hm₀.le,hgate.le⟩
    obtain ⟨s,hs,hmin⟩ := hE.exists_isLeast ⟨u,hu,he⟩
    have hprev (t : ℝ) (ht : t ∈ Ico 0 s) : x y t < m := by
      by_contra! hn
      obtain ⟨v,hv,hvEq⟩ := intermediate_value_Icc ht.1
        (hcx.mono (Icc_subset_Icc_right (ht.2.le.trans hs.1.2)))
        ⟨by rw [hx0]; exact hm₀.le,hn⟩
      have hvE : v∈E := ⟨⟨hv.1,hv.2.trans (ht.2.le.trans hs.1.2)⟩,hvEq⟩
      exact (hv.2.trans_lt ht.2).not_ge (hmin hvE)
    have hanti : AntitoneOn (x y) (Icc 0 s) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
        (hcx.mono (Icc_subset_Icc_right hs.1.2))
      · intro t ht
        rw [interior_Icc] at ht
        exact ((((hSol y).2 t ht.1.le).hasDerivAt (Ici_mem_nhds ht.1)).differentiableAt.fst).differentiableWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        have h : HasDerivAt (x y) (X (F y t)).1 t :=
          (((hSol y).2 t ht.1.le).hasDerivAt (Ici_mem_nhds ht.1)).fst
        rw [h.deriv]
        have htest := hxd (x y t) (hprev t ⟨ht.1.le,ht.2⟩).le
          (Y y t) (hy t ⟨ht.1.le,ht.2.le.trans hs.1.2⟩)
        exact htest.trans (neg_nonpos.mpr hk.le)
    have hbnd := hanti ⟨le_rfl,hs.1.1⟩ ⟨hs.1.1,le_rfl⟩ hs.1.1
    have hsEq : x y s=m := hs.2
    rw [hsEq,hx0] at hbnd
    exact hm₀.not_ge hbnd
  have noStay (y : ℝ) : ∃ T≥0, Y y T∉Icc a A := by
    by_contra! hstay
    let γ (t : ℝ) : Plane := (-x y t,Y y t)
    have hγ : ContinuousOn γ (Ici 0) := (hC y).fst.neg.prodMk (hC y).snd
    have hD (t : ℝ) (ht : 0<t) : HasDerivAt (fun t => (γ t).1) (-(X (F y t)).1) t := by
      have h := ((hSol y).2 t ht.le).hasDerivAt (Ici_mem_nhds ht)
      exact (show HasDerivAt (x y) (X (F y t)).1 t from h.fst).neg
    obtain ⟨B,hBound⟩ := (hB (m₀,y)).2 (F y) (hSol y)
    apply dp_no_bounded_linear_growth hγ hD hk _ ⟨B,?_⟩
    · intro t ht
      have hh := hxd (x y t) (before_gate y t ht.le (fun u hu => hstay u hu.1))
        (Y y t) (hstay t ht.le)
      have h : (X (F y t)).1≤-k := hh
      simpa only [neg_neg] using neg_le_neg h
    · intro t ht
      simpa [γ,x,Y,Prod.norm_def] using hBound t ht
  have exits (y : ℝ) (hy : y∈Icc a A) :
      (y∈Up ∨ y∈Down) ∧ (y=a → y∈Down) ∧ (y=A → y∈Up) := by
    obtain ⟨T,hT,hout⟩ := noStay y
    let S := Icc 0 T ∩ {t | Y y t≤a ∨ A≤Y y t}
    have hS : IsCompact S := isCompact_Icc.of_isClosed_subset
      (((hC y).snd.mono (show Icc (0:ℝ) T ⊆ Ici 0 from fun _ ht => ht.1)).preimage_isClosed_of_isClosed
        isClosed_Icc (isClosed_Iic.union isClosed_Ici)) inter_subset_left
    have htS : T ∈ S := by
      refine ⟨⟨hT,le_rfl⟩,?_⟩
      change Y y T≤a ∨ A≤Y y T
      by_contra! hh
      exact hout ⟨hh.1.le,hh.2.le⟩
    obtain ⟨s,hs,hmin⟩ := hS.exists_isLeast ⟨T,htS⟩
    have hPrev (t : ℝ) (ht : t∈Ico 0 s) : Y y t∈Ioo a A := by
      by_contra htbad
      exact ht.2.not_ge (hmin (show t∈S from by
        refine ⟨⟨ht.1,ht.2.le.trans hs.1.2⟩,?_⟩
        change Y y t≤a ∨ A≤Y y t
        by_cases h : Y y t≤a
        · exact Or.inl h
        · exact Or.inr (by by_contra! hh; exact htbad ⟨lt_of_not_ge h,hh⟩)))
    have hs_eq : Y y s=a ∨ Y y s=A := by
      have hh : Y y s ≤ a ∨ A ≤ Y y s := hs.2
      have hys : Y y s ∈ Icc a A := by
        rcases hs.1.1.eq_or_lt with he|hsp
        · simpa [← he,hy0] using hy
        · have hdy : ContinuousAt (Y y) s :=
            (((hSol y).2 s hsp.le).hasDerivAt (Ici_mem_nhds hsp)).continuousAt.snd
          have hn0 : ∀ᶠ t in 𝓝[<] s, 0<t := nhdsWithin_le_nhds (Ioi_mem_nhds hsp)
          have hn : ∀ᶠ t in 𝓝[<] s, t∈Ico 0 s :=
            (hn0.and self_mem_nhdsWithin).mono (fun t ht => ⟨ht.1.le,ht.2⟩)
          exact isClosed_Icc.mem_of_tendsto (hdy.tendsto.mono_left nhdsWithin_le_nhds)
            (hn.mono fun t ht => Ioo_subset_Icc_self (hPrev t ht))
      exact hh.elim (fun h => Or.inl (h.antisymm hys.1)) (fun h => Or.inr (hys.2.antisymm h))
    have hxs : x y s ≤ m := before_gate y s hs.1.1 (fun t ht => by
      rcases lt_or_eq_of_le ht.2 with h|rfl
      · exact Ioo_subset_Icc_self (hPrev t ⟨ht.1,h⟩)
      · exact hs_eq.elim (fun h => h.symm ▸ (show a ∈ Icc a A from ⟨le_rfl,ha.le⟩))
          (fun h => h.symm ▸ (show A ∈ Icc a A from ⟨ha.le,le_rfl⟩)))
    obtain ⟨W,l,b,hl,hb,hEq,hW⟩ := family_agrees_locally hX hSol y (s+1)
    let H (t : ℝ) := (flow W hl hb (m₀,y) t).2
    have hsMem : s∈Icc 0 (s+1) := ⟨hs.1.1,by linarith⟩
    have hH (t : ℝ) (ht : t∈Icc 0 (s+1)) : Y y t=H t :=
      congrArg Prod.snd (hEq.self_of_nhds t ht)
    have hD : HasDerivAt H (X (F y s)).2 s := by
      rw [← hW s hsMem, hEq.self_of_nhds s hsMem]
      exact (flow_deriv W hl hb (m₀,y) s).snd
    have hs0_low (hy' : y=a) : s=0 := by
      have hzero : 0∈S := ⟨⟨by simp,hT⟩,Or.inl (by simp [hy0,hy'])⟩
      exact (hmin hzero).antisymm hs.1.1
    have hs0_high (hy' : y=A) : s=0 := by
      have hzero : 0∈S := ⟨⟨by simp,hT⟩,Or.inr (by simp [hy0,hy'])⟩
      exact (hmin hzero).antisymm hs.1.1
    rcases hs_eq with hlow'|hhigh'
    · have hD' : (X (F y s)).2<0 := by
        have hargs : F y s=(x y s,a) := Prod.ext rfl hlow'
        rw [hargs]
        exact hlow _ hxs
      have hsmall := strict_down_after hD hD'
      have hhA : H s < A := by rw [←hH s hsMem,hlow']; exact ha
      have hCont : ContinuousAt H s := hD.continuousAt
      have hsInt := Iio_mem_nhds (show s < s+1 by linarith)
      have hg : ∀ᶠ t in 𝓝[>] s, H t<A := nhdsWithin_le_nhds (hCont.eventually_lt_const hhA)
      have hInside : ∀ᶠ t in 𝓝[>] s, t<s+1 := nhdsWithin_le_nhds hsInt
      obtain ⟨ε,hε,hεN⟩ := (mem_nhdsWithin_iff_exists_mem_nhds_inter.mp
        (hsmall.and (hg.and hInside)))
      obtain ⟨δ,hδ,hBall⟩ := Metric.mem_nhds_iff.mp hε
      let t := s+δ/2
      have hts : s<t := by dsimp [t]; linarith
      have hhNear (u : ℝ) (hu : u∈Ioc s t) : H u<H s ∧ H u<A ∧ u<s+1 := by
        apply hεN
        refine ⟨hBall ?_,hu.1⟩
        rw [Metric.mem_ball,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hu.1.le)]
        dsimp [t] at hu
        linarith [hu.2]
      have hDN : y∈Down := by
        have ht0 := hs.1.1.trans hts.le
        refine ⟨t,ht0,?_,?_⟩
        · have htN := hhNear t ⟨hts,le_rfl⟩
          rw [← hH t ⟨ht0,htN.2.2.le⟩,← hH s hsMem,hlow'] at htN
          exact htN.1
        · intro u hu
          rcases lt_trichotomy u s with h|rfl|h
          · exact (hPrev u ⟨hu.1,h⟩).2
          · exact hlow' ▸ ha
          · have huN := hhNear u ⟨h,hu.2⟩
            rw [hH u ⟨hu.1,huN.2.2.le⟩]
            exact huN.2.1
      refine ⟨Or.inr hDN,fun _ => hDN,?_⟩
      intro he
      rw [hs0_high he,hy0,he] at hlow'
      exact False.elim (ha.ne hlow'.symm)
    · have hD' : 0<(X (F y s)).2 := by
        have hargs : F y s=(x y s,A) := Prod.ext rfl hhigh'
        rw [hargs]
        exact hhigh _ hxs
      have hsmall := strict_up_after hD hD'
      have hhA : a < H s := by rw [←hH s hsMem,hhigh']; exact ha
      have hCont : ContinuousAt H s := hD.continuousAt
      have hsInt := Iio_mem_nhds (show s < s+1 by linarith)
      have hg : ∀ᶠ t in 𝓝[>] s, a<H t := nhdsWithin_le_nhds (hCont.eventually_const_lt hhA)
      have hInside : ∀ᶠ t in 𝓝[>] s, t<s+1 := nhdsWithin_le_nhds hsInt
      obtain ⟨ε,hε,hεN⟩ := (mem_nhdsWithin_iff_exists_mem_nhds_inter.mp
        (hsmall.and (hg.and hInside)))
      obtain ⟨δ,hδ,hBall⟩ := Metric.mem_nhds_iff.mp hε
      let t := s+δ/2
      have hts : s<t := by dsimp [t]; linarith
      have hhNear (u : ℝ) (hu : u∈Ioc s t) : H s<H u ∧ a<H u ∧ u<s+1 := by
        apply hεN
        refine ⟨hBall ?_,hu.1⟩
        rw [Metric.mem_ball,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hu.1.le)]
        dsimp [t] at hu
        linarith [hu.2]
      have hUN : y∈Up := by
        have ht0 := hs.1.1.trans hts.le
        refine ⟨t,ht0,?_,?_⟩
        · have htN := hhNear t ⟨hts,le_rfl⟩
          rw [← hH t ⟨ht0,htN.2.2.le⟩,← hH s hsMem,hhigh'] at htN
          exact htN.1
        · intro u hu
          rcases lt_trichotomy u s with h|rfl|h
          · exact (hPrev u ⟨hu.1,h⟩).1
          · exact hhigh' ▸ ha
          · have huN := hhNear u ⟨h,hu.2⟩
            rw [hH u ⟨hu.1,huN.2.2.le⟩]
            exact huN.2.1
      refine ⟨Or.inl hUN,?_,fun _ => hUN⟩
      intro he
      rw [hs0_low he,hy0,he] at hhigh'
      exact False.elim (ha.ne hhigh')
  have hcover : Icc a A ⊆ Up∪Down := fun y hy => (exits y hy).1
  have hLow : a∈Down := (exits a ⟨le_rfl,ha.le⟩).2.1 rfl
  have hHigh : A∈Up := (exits A ⟨ha.le,le_rfl⟩).2.2 rfl
  rcases isPreconnected_Icc.subset_or_subset hUp hDown hDisj hcover with h|h
  · exact Set.disjoint_left.mp hDisj (h ⟨le_rfl,ha.le⟩) hLow
  · exact Set.disjoint_left.mp hDisj hHigh (h ⟨ha.le,le_rfl⟩)

/-- The original full-width hypothesis is a special case. -/
theorem dp_repelling_strip_no_forwardBounded {X : Field} (hX : ContDiff ℝ 1 X)
    {m a A k : ℝ} (ha : a<A) (hk : 0<k)
    (hxd : ∀ x y, y∈Icc a A → (X (x,y)).1≤-k)
    (hlow : ∀ x ≤ m, (X (x,a)).2<0)
    (hhigh : ∀ x ≤ m, 0<(X (x,A)).2) :
    ¬ForwardBounded X :=
  dp_repelling_halfstrip_no_forwardBounded hX ha hk (fun x _ y hy => hxd x y hy)
    hlow hhigh

/-- If the constant drift on the slow line is negative, the repelling
left-hand strip still contains escaping forward data. -/
theorem formIII_slowSpeed_nonneg_of_forwardBounded {b d e c : ℝ}
    (hB : ForwardBounded (formIII 0 b d e c)) : 0≤b*d+d^2 := by
  by_contra! hP
  let P (y : ℝ) := b*y+y^2
  have hPc : Continuous P := by dsimp [P]; fun_prop
  have hNear : ∀ᶠ y in 𝓝 d, P y<P d/2 :=
    hPc.continuousAt.eventually_lt_const (by change b*d+d^2 < (b*d+d^2)/2; linarith)
  obtain ⟨r,hr,hN⟩ := Metric.eventually_nhds_iff.mp hNear
  let δ := r/2
  have hδ : 0<δ := half_pos hr
  let a := d-δ
  let A := d+δ
  have hOrd : a<A := by dsimp [a,A]; linarith
  let M := (|e*a+c*a^2|+|e*A+c*A^2|+1)/δ
  have hK : 0< -(P d/2) := neg_pos.mpr (div_neg_of_neg_of_pos hP (by norm_num))
  apply (dp_repelling_strip_no_forwardBounded (X:=formIII 0 b d e c)
    (m:=-M) (a:=a) (A:=A) (k:= -(P d/2))
    (by unfold formIII; fun_prop) hOrd hK ?_ ?_ ?_) hB
  · intro x y hy
    have hdist : dist y d<r := by rw [Real.dist_eq,abs_lt]; dsimp [a,A,δ] at hy; constructor <;> linarith [hy.1,hy.2]
    simpa [formIII,P] using (hN hdist).le
  · intro x hx
    have hx' : M≤-x := by linarith
    have hM := (div_le_iff₀ hδ).mp hx'
    have hh := le_abs_self (e*a+c*a^2)
    change (d-a)*x+e*a+c*a^2<0
    rw [show d-a=δ by dsimp [a]; ring]
    linarith [abs_nonneg (e*A+c*A^2)]
  · intro x hx
    have hx' : M≤-x := by linarith
    have hM := (div_le_iff₀ hδ).mp hx'
    have hh := neg_abs_le (e*A+c*A^2)
    change 0<(d-A)*x+e*A+c*A^2
    rw [show d-A = -δ by dsimp [A]; ring,neg_mul]
    linarith [abs_nonneg (e*a+c*a^2)]

/-- Complete slow-line necessity for a field already in Form III. -/
theorem formIII_linear_guard_of_forwardBounded {p b d e c : ℝ}
    (hB : ForwardBounded (formIII p b d e c)) :
    p < 0 ∨ (p = 0 ∧ d = 0) ∨ (p = 0 ∧ d ≠ 0 ∧ b = -d ∧ e+c*d ≤ 0) := by
  rcases (formIII_p_nonpos_of_forwardBounded hB).lt_or_eq with hp|rfl
  · exact Or.inl hp
  by_cases hd : d=0
  · exact Or.inr (Or.inl ⟨rfl,hd⟩)
  have hh := (formIII_slowSpeed_nonpos_of_forwardBounded hB).antisymm
    (formIII_slowSpeed_nonneg_of_forwardBounded hB)
  have he : d*(b+d)=0 := by linear_combination hh
  have hb : b = -d := eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp he).resolve_left hd)
  subst b
  exact Or.inr (Or.inr ⟨rfl,hd,rfl,formIII_slowOffset_nonpos_of_forwardBounded hd hB⟩)

end
end Perko.NormalForms
