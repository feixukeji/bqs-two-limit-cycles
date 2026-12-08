import Perko.FirstHitContinuity
import Perko.LocalReturnCutoff
import Perko.ReturnPeriodSign

namespace Perko.Standard
open Set Filter MeasureTheory OAI.QuinticLienard.GlobalODE
open scoped Topology NNReal
noncomputable section

private theorem cannot_downcross_every_fixed_point {f : ℝ → ℝ} {a b : ℝ}
    (hab : a < b) (hc : ContinuousOn f (Icc a b)) (hfa : f a=a) (hfb : f b=b)
    (sign : ∀ w∈Icc a b, f w=w → ∀ᶠ x in 𝓝[Icc a b] w,
      (w<x → f x<x) ∧ (x<w → x<f x)) : False := by
  let g := fun z => f z-z
  have gc : ContinuousOn g (Icc a b) := hc.sub continuous_id.continuousOn
  have ha := sign a (left_mem_Icc.mpr hab.le) hfa
  have hzN : ∀ᶠ x in 𝓝[>] a, x∈Ioo a b ∧ f x<x := by
    have h' : ∀ᶠ x in 𝓝[>] a, (a<x → f x<x) ∧ (x<a → x<f x) := ha.filter_mono (by
      exact nhdsWithin_le_of_mem (Icc_mem_nhdsGT hab))
    filter_upwards [Ioo_mem_nhdsGT hab,h'] with x hx hp using ⟨hx,hp.1 hx.1⟩
  obtain ⟨x,hx,hfx⟩ := hzN.exists
  let Z := Icc x b ∩ g ⁻¹' {0}
  have zc : IsCompact Z := (isCompact_Icc : IsCompact (Icc x b)).of_isClosed_subset
    ((gc.mono (Icc_subset_Icc_left hx.1.le)).preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) inter_subset_left
  have hzb : b ∈ Z := ⟨⟨hx.2.le,le_rfl⟩,sub_eq_zero.mpr hfb⟩
  obtain ⟨c,hcz,least⟩ := zc.exists_isLeast ⟨_,hzb⟩
  have cx : x<c := lt_of_le_of_ne hcz.1.1 (by intro e; have h : g x=0 := e ▸ hcz.2; exact (sub_neg.mpr hfx).ne h)
  have hcc : c ∈ Icc a b := ⟨hx.1.le.trans hcz.1.1,hcz.1.2⟩
  have hc' := sign c hcc (sub_eq_zero.mp hcz.2)
  have hlocal : 𝓝[<] c ≤ 𝓝[Icc a b] c :=
    nhdsWithin_le_of_mem (mem_of_superset (Ioo_mem_nhdsLT (hx.1.trans cx))
      (show Ioo a c ⊆ Icc a b from fun z hz => ⟨hz.1.le,hz.2.le.trans hcc.2⟩))
  have hboth : ∀ᶠ y in 𝓝[<] c, y∈Ioo x c ∧ y<f y := by
    filter_upwards [Ioo_mem_nhdsLT cx,hc'.filter_mono hlocal] with y hy H using ⟨hy,H.2 hy.2⟩
  obtain ⟨y,hy,hy'⟩ := hboth.exists
  have hfy := hy'
  obtain ⟨v,hv,he⟩ := intermediate_value_Icc hy.1.le
    (gc.mono (Icc_subset_Icc hx.1.le (hy.2.le.trans hcc.2)))
    (show 0 ∈ Icc (g x) (g y) from ⟨(sub_neg.mpr hfx).le,(sub_pos.mpr hfy).le⟩)
  exact (not_lt_of_ge (least ⟨⟨hv.1,hv.2.trans (hy.2.le.trans hcc.2)⟩,he⟩)) (hv.2.trans_lt hy.2)

/-- A single-well Liénard field whose every periodic orbit has a strict
negative divergence integral cannot have two periodic orbits. This
uses the genuine first-return time and its transverse first variation. -/
theorem Setup.atMostOne_of_negative_divergence {F g V : ℝ → ℝ} {I : Set ℝ}
    (S : Setup F g V I)
    (hNeg : ∀ C, IsPeriodicOrbit (field F g) C → C⊆InStrip I →
      ∃ (γ : ℝ → Plane) (t₀ T : ℝ), 0<T ∧ Function.Periodic γ T ∧
        Solves (field F g) γ ∧ range γ=C ∧ (∫ t in t₀..t₀+T, divergence (field F g) (γ t))<0) :
    AtMostOne (fun C => IsPeriodicOrbit (field F g) C ∧ C⊆InStrip I) := by
  classical
  intro C D hC hD
  by_contra ne
  let X := field F g
  obtain ⟨K,lo,hi,hlo,hlt,hK,hKU,hCK,hDK,hfr,hfree,hsect,_,ends⟩ :=
    S.compact_between_cycles hC.1 hC.2 hD.1 hD.2 ne
  obtain ⟨W,k,b,hk,hb,H,stay⟩ := trapped_cutoff_family (S.isOpen.preimage continuous_fst)
    S.field_smooth hK hKU hC.1 hD.1 hCK hDK hfr
  let E := Icc lo hi
  let Φ (p : ℝ×ℝ) := flow W hk hb ((1:ℝ),p.1) p.2
  have init (w : ℝ) : Φ (w,0)=(1,w) := flow_zero W hk hb _
  have Φc : Continuous Φ := (continuous_flow W hk hb).comp
    (show Continuous (fun p : ℝ×ℝ => (((1:ℝ),p.1),p.2)) by fun_prop)
  have sK {w} (hw : w∈E) (t) : Φ (w,t)∈K := stay _ (hsect _ hw) t
  have sol {w} (hw : w∈E) : Solves X (fun t => Φ (w,t)) := by
    intro t; change HasDerivAt (flow W hk hb (1,w)) (field F g (Φ (w,t))) t
    rw [←(H _ (sK hw t)).self_of_nhds]; exact flow_deriv W hk hb _ _
  have ex (w) (hw : w∈E) : ∃ T, FirstPositiveHit (fun t => Φ (w,t)) T := by
    apply S.exists_first_positive_hit hK hKU hfree (sol hw) (sK hw)
    · rw [init]
    · rw [init]; exact hlo.trans_le hw.1
  let τ := fun w => if hp : w∈E then (ex w hp).choose else 0
  have hfirst {w} (hw : w∈E) : FirstPositiveHit (fun t => Φ (w,t)) (τ w) := by
    simpa only [τ,dif_pos hw] using (ex w hw).choose_spec
  let P := fun w => (Φ (w,τ w)).2
  have Pg {w} (hw : w∈E) : Φ (w,τ w) = (1,P w) := Prod.ext (hfirst hw).2.1 rfl
  let vel (p : ℝ×ℝ) := (W (Φ p)).1
  have ct : ContinuousOn τ E := first_hit_time_continuous Φc (hk.continuous.comp Φc).fst
    (fun w _ t => (flow_deriv W hk hb ((1:ℝ),w) t).fst) (fun w _ => init w)
    (fun _ hw => hlo.trans_le hw.1)
    (fun w hw t hx => by change (W (Φ (w,t))).1= _; rw [(H _ (sK hw t)).self_of_nhds]; change (Φ (w,t)).2 - F (Φ (w,t)).1 = _; rw [hx,S.f1,sub_zero])
    (fun _ hw => hfirst hw)
  have cP : ContinuousOn P E := Φc.snd.comp_continuousOn (continuousOn_id.prodMk ct)
  have fix_on {A : Set Plane} (hA : IsPeriodicOrbit X A) (hI : A⊆InStrip I) (hAK : A⊆K)
      {w} (hw : w∈E) (hpoint : ((1,w):Plane)∈A) : P w=w := by
    obtain ⟨γ,T,hT,hper,solA,hn,rfl⟩ := hA
    obtain ⟨s,hs⟩ := hpoint
    have eq : (fun t => γ (t+s)) = flow W hk hb (1,w) := by
      apply flow_unique
      · intro t; have h := (H _ (hAK (mem_range_self (t+s)))).self_of_nhds
        change HasDerivAt (fun t => γ (t+s)) (W (γ (t+s))) t
        rw [h]; exact (solA (t+s)).comp_add_const t s
      · simpa using hs
    have h2 : ((1,P w):Plane)∈range γ := ⟨_,(congrFun eq (τ w)).trans (Pg hw)⟩
    exact S.positive_section_unique ⟨γ,T,hT,hper,solA,hn,rfl⟩ hI (hfirst hw).2.2.1 (hlo.trans_le hw.1) h2 ⟨_,hs⟩
  have hlo' : P lo=lo := by rcases ends with e|e; exact fix_on hC.1 hC.2 hCK (left_mem_Icc.mpr hlt.le) e.1; exact fix_on hD.1 hD.2 hDK (left_mem_Icc.mpr hlt.le) e.1
  have hhi' : P hi=hi := by rcases ends with e|e; exact fix_on hD.1 hD.2 hDK (right_mem_Icc.mpr hlt.le) e.2; exact fix_on hC.1 hC.2 hCK (right_mem_Icc.mpr hlt.le) e.2
  apply cannot_downcross_every_fixed_point hlt cP hlo' hhi'
  intro w hw fixed
  let p : Plane := (1,w)
  let γ := fun t => Φ (w,t)
  have ret : γ (τ w)=p := (Pg hw).trans (Prod.ext rfl fixed)
  have per : Function.Periodic γ (τ w) := by
    intro t; change flow W hk hb p (t+τ w) = _
    rw [add_comm t (τ w),flow_add,show flow W hk hb p (τ w)=p from ret]
  have non : ∃ t, γ t≠γ 0 := by
    by_contra! hn
    have eq : (fun t => (γ t).1) = fun _ => (γ 0).1 := funext fun t => congrArg Prod.fst (hn t)
    have hx : HasDerivAt (fun t => (γ t).1) ((X (γ 0)).1) 0 := (sol hw 0).fst
    rw [eq] at hx; have he := hx.unique (hasDerivAt_const _ _)
    change (Φ (w,0)).2 - F (Φ (w,0)).1=0 at he
    rw [init,S.f1,sub_zero] at he; exact (hlo.trans_le hw.1).ne' he
  have occ : IsPeriodicOrbit X (range γ) := ⟨γ,τ w,(hfirst hw).1,per,sol hw,non,rfl⟩
  obtain ⟨β,t₀,T,hT,hβp,hβ,hr,hint⟩ := hNeg _ occ (range_subset_iff.mpr (fun t => hKU (sK hw t)))
  have negative := (S.first_positive_hit_integral_sign hK hKU (sol hw) hβ (sK hw) hr.symm (hfirst hw)
    (ret.trans (init w).symm) hT hβp S.continuousOn_divergence).1.mp hint
  let L := τ w+1
  let e := (𝓝[E \ {w}] w)
  let μ := Filter.map (fun x => x-w) e
  have hE : e ≤ 𝓝[E] w := nhdsWithin_mono _ diff_subset
  have hmap : Tendsto (fun x => x-w) e (𝓝 0) := by
    have H := (continuousAt_id (x:=w)).sub (continuousAt_const (y:=w))
    simpa only [id_eq,Pi.sub_def,sub_self] using H.tendsto.mono_left (show e≤𝓝 w from nhdsWithin_le_nhds)
  have hne : ∀ᶠ t in μ, t≠0 := by
    apply Filter.eventually_map.mpr
    filter_upwards [self_mem_nhdsWithin (s:=E \ {w})] with z hz using sub_ne_zero.mpr hz.2
  have hback : Tendsto (fun h => w+h) μ (𝓝[E] w) := by
    apply tendsto_map'_iff.mpr
    have eq : (fun x : ℝ => w+(x-w)) = id := by funext x; dsimp; ring
    simpa only [Function.comp_def,eq] using (show Tendsto id e (𝓝[E] w) from hE)
  have time := (ct w hw).tendsto.comp hback
  have htMem : ∀ᶠ h in μ, w+h∈E := hback.eventually self_mem_nhdsWithin
  have htau := time.eventually (Iio_mem_nhds (show τ w<L by dsimp [L]; linarith))
  have hHit : ∀ᶠ h in μ, τ (w+h)∈Icc 0 L ∧
      flow W hk hb (p+(0,h)) (τ (w+h)) = (p.1,P (w+h)) := by
    filter_upwards [htMem,htau] with h hh ht
    refine ⟨⟨(hfirst hh).1.le,ht.le⟩,?_⟩
    rw [show p+(0,h) = ((1,w+h) : Plane) by apply Prod.ext <;> simp [p]]
    exact Pg hh
  have hs := Perko.LocalReturn.cutoff_return_secant_limit hk hb hmap hne
    (show 0<L by dsimp [L]; linarith [(hfirst hw).1])
    (show τ w∈Icc 0 L from ⟨(hfirst hw).1.le,by dsimp [L]; linarith⟩)
    (S.isOpen.preimage continuous_fst) S.field_smooth (fun t _ => hKU (sK hw t)) (fun t _ => H _ (sK hw t))
    ret (show (field F g p).1 ≠ 0 by change w-F 1≠0; rw [S.f1,sub_zero]; exact (hlo.trans_le hw.1).ne') time hHit
  have hpush := Perko.LocalReturn.eventual_return_crossing hs (Real.exp_lt_one_iff.mpr negative)
  have Hsign : ∀ᶠ z in e, (w<z → P z<z) ∧ (z<w → z<P z) := by
    have H := Filter.eventually_map.mp hpush
    filter_upwards [H] with z hz
    change (0<z-w → P (w+(z-w))<w+(z-w)) ∧ (z-w<0 → w+(z-w)<P (w+(z-w))) at hz
    simpa only [add_sub_cancel, sub_pos,sub_neg] using hz
  have hins : insert w (E \ {w}) = E := by ext z; simp only [mem_insert_iff,mem_diff,mem_singleton_iff]; grind
  have Hboth : ∀ᶠ z in 𝓝[insert w (E \ {w})] w, (w<z → P z<z) ∧ (z<w → z<P z) := by
    rw [insert_eq,nhdsWithin_union,Filter.eventually_sup]
    exact ⟨(by simp),Hsign⟩
  rwa [hins] at Hboth

end
end Perko.Standard
