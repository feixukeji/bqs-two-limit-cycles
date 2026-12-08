import Perko.TrappedReturn
namespace Perko.Standard
open Set Filter
open scoped Topology
noncomputable section

/-- A first *positive* horizontal crossing varies continuously in a
continuous family with a continuous horizontal velocity. This does not
assume differentiability of the time map or require a global section
beyond the given parameter set. -/
theorem first_hit_time_continuous {Φ : ℝ × ℝ → Plane} {v : ℝ × ℝ → ℝ}
    {E : Set ℝ} {τ : ℝ → ℝ} (hΦ : Continuous Φ) (hv : Continuous v)
    (hD : ∀ w∈E, ∀ t, HasDerivAt (fun y => (Φ (w,y)).1) (v (w,t)) t)
    (initial : ∀ w∈E, Φ (w,0)=(1,w)) (pos : ∀ w∈E, 0<w)
    (normal : ∀ w∈E, ∀ t, (Φ (w,t)).1=1 → v (w,t)=(Φ (w,t)).2)
    (first : ∀ w∈E, FirstPositiveHit (fun t => Φ (w,t)) (τ w)) :
    ContinuousOn τ E := by
  intro w hw
  obtain ⟨Tpos,xT,yT,before⟩ := first w hw
  let T := τ w
  have hv₀ : 0<v (w,0) := by rw [normal w hw 0 (by rw [initial w hw]),initial w hw]; exact pos w hw
  have hvT : 0<v (w,T) := (normal w hw T xT).symm ▸ yT
  have N0 := hv.continuousAt (x:=(w,0)) (Ioi_mem_nhds hv₀)
  rw [nhds_prod_eq] at N0
  obtain ⟨U,hU,O,hO,hpos⟩ := mem_prod_iff.mp N0
  obtain ⟨u,b,huv,hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp hO
  let ε := min (b/2) (T/2)
  have he : 0<ε := lt_min (half_pos huv.2) (half_pos Tpos)
  have heb : ε<b := (min_le_left ..).trans_lt (half_lt_self huv.2)
  have heT : ε<T := (min_le_right ..).trans_lt (half_lt_self Tpos)
  have initialFree : ∀ᶠ z in 𝓝[E] w, ∀ t ∈ Ioc 0 ε, (Φ (z,t)).1≠1 := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds hU,self_mem_nhdsWithin] with z hz hzE t ht
    have D (n : ℝ) (hn : n ∈ Icc 0 ε) : 0<v (z,n) :=
      hpos ⟨hz,hsub ⟨huv.1.trans_le hn.1,hn.2.trans_lt heb⟩⟩
    have m : StrictMonoOn (fun y => (Φ (z,y)).1) (Icc 0 ε) :=
      strictMonoOn_of_deriv_pos (convex_Icc ..)
        ((hΦ.fst.comp (continuous_const.prodMk continuous_id)).continuousOn)
        (fun n hn => (hD z hzE n).deriv ▸ D n (interior_subset hn))
    have hh := m (left_mem_Icc.mpr he.le) (Ioc_subset_Icc_self ht) ht.1
    dsimp at hh; rw [initial z hzE] at hh
    exact hh.ne'
  apply tendsto_order.mpr
  constructor
  · intro c hc
    by_cases hce : c≤ε
    · filter_upwards [initialFree,self_mem_nhdsWithin] with z hz hzE
      by_contra! h
      have H := first z hzE
      exact hz (τ z) ⟨H.1,h.trans hce⟩ H.2.1
    · have tube (t : ℝ) (ht : t∈Icc ε c) :
          ∀ᶠ p in 𝓝 (w,t), (Φ p).1 ≠ 1 ∨ (Φ p).2 < 0 := by
        by_cases hxt : (Φ (w,t)).1=1
        · have H := before t ⟨he.trans_le ht.1,ht.2.trans_lt hc⟩ hxt
          exact (hΦ.snd.continuousAt.eventually (Iio_mem_nhds H)).mono (fun _ h => Or.inr h)
        · exact (hΦ.fst.continuousAt.eventually (isOpen_ne.mem_nhds hxt)).mono (fun _ h => Or.inl h)
      have H := isCompact_Icc.eventually_forall_of_forall_eventually (P:=fun z t => (Φ (z,t)).1≠1 ∨ (Φ (z,t)).2<0) tube
      filter_upwards [initialFree,mem_nhdsWithin_of_mem_nhds H,self_mem_nhdsWithin] with z hz hz' hzE
      by_contra! le
      have HH := first z hzE
      rcases le_total (τ z) ε with h|h
      · exact hz _ ⟨HH.1,h⟩ HH.2.1
      · exact (((hz' _ ⟨h,le⟩).resolve_left (fun n => n HH.2.1))).not_gt HH.2.2.1
  · intro c hc
    let g := fun t => (Φ (w,t)).1-1
    have hg : HasDerivAt g (v (w,T)) T := (hD w hw T).sub_const _
    obtain ⟨hp,hm⟩ := Perko.Geometry.derivative_pos_zero_sign (v:=g) (by exact sub_eq_zero.mpr xT) hg hvT
    have NT := hΦ.snd.continuousAt (x:=(w,T)) (Ioi_mem_nhds yT)
    rw [nhds_prod_eq] at NT
    obtain ⟨U',hU',O',hO',hpos'⟩ := mem_prod_iff.mp NT
    obtain ⟨a,b,hab,hsub'⟩ := mem_nhds_iff_exists_Ioo_subset.mp hO'
    obtain ⟨s,hs,hsneg⟩ := (hm.and (Ioo_mem_nhdsLT (max_lt Tpos hab.1))).exists
    obtain ⟨t,ht,htpos⟩ := (hp.and (Ioo_mem_nhdsGT (lt_min hc hab.2))).exists
    change max 0 a < s ∧ s < T at hsneg; change T < t ∧ t < min c b at htpos
    have h1 : (Φ (w,s)).1 < 1 := sub_neg.mp hs
    have h2 : 1 < (Φ (w,t)).1 := sub_pos.mp ht
    have cs : Continuous (fun z : ℝ => (Φ (z,s)).1) := hΦ.fst.comp (continuous_id.prodMk continuous_const)
    have ct : Continuous (fun z : ℝ => (Φ (z,t)).1) := hΦ.fst.comp (continuous_id.prodMk continuous_const)
    filter_upwards [mem_nhdsWithin_of_mem_nhds hU', mem_nhdsWithin_of_mem_nhds (cs.continuousAt.eventually (Iio_mem_nhds h1)),
      mem_nhdsWithin_of_mem_nhds (ct.continuousAt.eventually (Ioi_mem_nhds h2)),self_mem_nhdsWithin] with z hU hS hT hzE
    have cc : Continuous (fun t : ℝ => (Φ (z,t)).1) := hΦ.fst.comp (continuous_const.prodMk continuous_id)
    obtain ⟨r,hr,hxr⟩ := intermediate_value_Icc (hsneg.2.trans htpos.1).le cc.continuousOn
      (show 1 ∈ Icc (Φ (z,s)).1 (Φ (z,t)).1 from ⟨hS.le,hT.le⟩)
    have haR : a<r := ((le_max_right 0 a).trans_lt hsneg.1).trans_le hr.1
    have hRb : r<b := hr.2.trans_lt (htpos.2.trans_le (min_le_right c b))
    have hpR : 0<(Φ (z,r)).2 := hpos' ⟨hU,hsub' ⟨haR,hRb⟩⟩
    by_contra! late
    have hrpos : 0<r := (le_max_left ..).trans_lt hsneg.1 |>.trans_le hr.1
    have hrl : r<τ z := (hr.2.trans_lt (htpos.2.trans_le (min_le_left ..))).trans_le late
    exact hpR.not_gt ((first z hzE).2.2.2 r ⟨hrpos,hrl⟩ hxr)

end
end Perko.Standard
