import Perko.AxisDomain

namespace Perko.Standard
open Set Filter OAI.QuinticLienard.PartialCalculus
open scoped Topology
noncomputable section
/-- A transverse top has a whole neighborhood of transverse tops. The
axis endpoints depend continuously on the top there, even though the
potential profile need not be C¹ at height zero. -/
theorem axis_continuity_at_transverse {cap : ℝ} {φ : ℝ → ℝ} {A B : ℝ → ℝ → ℝ} {a b : ℝ → ℝ}
    {t : ℝ} (ht : t ∈ Ioo 0 cap) (hat : a t < 0) (hbt : 0 < b t)
    (hφ : Tendsto φ (𝓝[>] (0:ℝ)) (𝓝 0))
    (hAl : ∀ T ∈ Ioo 0 cap, Tendsto (fun h => A h T) (𝓝[>] 0) (𝓝 (a T)))
    (hBl : ∀ T ∈ Ioo 0 cap, Tendsto (fun h => B h T) (𝓝[>] 0) (𝓝 (b T)))
    (hAreg : ∀ h ∈ Ioo 0 t, ContinuousAt (A h) t ∧ ContinuousAt (B h) t)
    (hmon : ∀ T ∈ Ioo 0 cap, MonotoneOn (fun u => A u T) (Ioo 0 T) ∧ AntitoneOn (fun u => B u T) (Ioo 0 T))
    (hder : ∀ T ∈ Ioo 0 cap, ∀ h ∈ Ioo 0 T,
      HasDerivAt (fun u => A u T) ((φ h-A h T)⁻¹) h ∧
      HasDerivAt (fun u => B u T) (-(B h T-φ h)⁻¹) h) :
    ContinuousAt a t ∧ ContinuousAt b t := by
  let ε := min (-a t) (b t)/5
  have he : 0 < ε := div_pos (lt_min (neg_pos.mpr hat) hbt) (by norm_num)
  have he₁ : a t < -(3*ε) := by dsimp [ε]; linarith [min_le_left (-a t) (b t)]
  have he₂ : 3*ε < b t := by dsimp [ε]; linarith [min_le_right (-a t) (b t)]
  have hsmall : ∀ᶠ h in 𝓝[>] (0:ℝ), |φ h| < ε := by
    have H : ∀ᶠ h in 𝓝[>] (0:ℝ), dist (φ h) 0 < ε := Metric.tendsto_nhds.mp hφ ε he
    filter_upwards [H] with h hh using (by simpa [Real.dist_eq] using hh)
  obtain ⟨ρ,hρ,Hρ⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hsmall
  change 0 < ρ at hρ
  have key (δ : ℝ) (hδ : 0 < δ) : ∀ᶠ T in 𝓝 t, |a T-a t| < δ ∧ |b T-b t| < δ := by
    have hεd : 0 < ε*(δ/4) := by positivity
    have ev : ∀ᶠ u in 𝓝[>] (0:ℝ),
        u ∈ Ioo 0 (min t (min ρ (ε*(δ/4)))) ∧ A u t < -(3*ε) ∧ 3*ε < B u t ∧
        |A u t-a t| < δ/4 ∧ |B u t-b t| < δ/4 := by
      have aev := (hAl t ht) (Metric.ball_mem_nhds (a t) (by positivity : 0 < δ/4))
      have bev := (hBl t ht) (Metric.ball_mem_nhds (b t) (by positivity : 0 < δ/4))
      filter_upwards [Ioo_mem_nhdsGT (lt_min ht.1 (lt_min hρ hεd)),
        hAl t ht (gt_mem_nhds he₁), hBl t ht (lt_mem_nhds he₂), aev,bev] with u hu h1 h2 h3 h4
      exact ⟨hu,h1,h2,by simpa [Real.dist_eq] using h3,by simpa [Real.dist_eq] using h4⟩
    obtain ⟨h,hh,hA,hB,ha₀,hb₀⟩ := ev.exists
    obtain ⟨hht,hhrest⟩ := lt_min_iff.mp hh.2
    obtain ⟨hhρ,hhε⟩ := lt_min_iff.mp hhrest
    have hhδ : h/ε < δ/4 := (div_lt_iff₀ he).2 (by linarith)
    obtain ⟨ac,bc⟩ := hAreg h ⟨hh.1,hht⟩
    have hA2 : A h t < -(2*ε) := by linarith
    have hB2 : 2*ε < B h t := by linarith
    filter_upwards [ac.eventually (gt_mem_nhds hA2),bc.eventually (lt_mem_nhds hB2),
      ac.eventually (Metric.ball_mem_nhds _ (by positivity : 0 < δ/4)),
      bc.eventually (Metric.ball_mem_nhds _ (by positivity : 0 < δ/4)),
      Ioo_mem_nhds hht ht.2] with T HA HB HTa HTb HT
    change h < T ∧ T < cap at HT
    have hT : T ∈ Ioo 0 cap := ⟨hh.1.trans HT.1,HT.2⟩
    have hsub : Ioc 0 h ⊆ Ioo 0 T := fun u hu => ⟨hu.1,hu.2.trans_lt HT.1⟩
    have hsmall' (u) (hu : u ∈ Ioc 0 h) : |φ u| ≤ ε := (Hρ ⟨hu.1,hu.2.trans_lt hhρ⟩).le
    have G := endpoint_extension_estimate hh.1 he (hAl T hT) (hBl T hT)
      (fun u hu => (hder T hT u (hsub hu)).1) (fun u hu => (hder T hT u (hsub hu)).2)
      hsmall' HA.le HB.le ((hmon T hT).1.mono hsub) ((hmon T hT).2.mono hsub)
    change dist (A h T) (A h t) < δ/4 at HTa
    change dist (B h T) (B h t) < δ/4 at HTb
    rw [Real.dist_eq,abs_lt] at HTa HTb
    rw [abs_lt] at ha₀ hb₀
    constructor <;> rw [abs_lt] <;> constructor <;> linarith [G.1,G.2.1,G.2.2.1,G.2.2.2]
  constructor
  · apply Metric.tendsto_nhds.mpr
    intro δ hδ; exact (key δ hδ).mono (fun T h => by simpa [Real.dist_eq] using h.1)
  · apply Metric.tendsto_nhds.mpr
    intro δ hδ; exact (key δ hδ).mono (fun T h => by simpa [Real.dist_eq] using h.2)
private theorem positive_limit_of_linear {f a : ℝ → ℝ} {b L : ℝ} (hb : 0 < b)
    (hc : ContinuousOn a (Icc 0 b)) (hlim : Tendsto f (𝓝[>] 0) (𝓝 L))
    (hd : ∀ x ∈ Ioc 0 b, HasDerivAt f (a x*f x) x) (hfb : 0 < f b) : 0 < L := by
  let A := fun x => ∫ u in (0:ℝ)..x,a u
  have hAc : ContinuousOn A (Icc 0 b) := by
    rw [← uIcc_of_le hb.le] at hc ⊢
    exact intervalIntegral.continuousOn_primitive_interval' hc.intervalIntegrable left_mem_uIcc
  have hA (x) (hx : x ∈ Ioo 0 b) : HasDerivAt A (a x) x := by
    apply intervalIntegral.integral_hasDerivAt_right
    · apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le hx.1.le]
      exact hc.mono (Icc_subset_Icc_right hx.2.le)
    · exact ⟨Icc 0 b,Icc_mem_nhds hx.1 hx.2,hc.aestronglyMeasurable measurableSet_Icc⟩
    · exact hc.continuousAt (Icc_mem_nhds hx.1 hx.2)
  let w := fun x => Real.exp (-A x)*f x
  have dw (x) (hx : x ∈ Ioo 0 b) : HasDerivAt w 0 x := by
    convert ((hA x hx).neg.exp.mul (hd x ⟨hx.1,hx.2.le⟩)) using 1 <;> first | rfl | ring
  have wconst (x : ℝ) (hx : x ∈ Ioo 0 b) : w x = w b := by
    have wcont : ContinuousOn w (Icc x b) := by
      apply ContinuousOn.mul
      · exact Real.continuous_exp.comp_continuousOn ((hAc.mono (Icc_subset_Icc_left hx.1.le)).neg)
      · exact fun y hy => (hd y ⟨hx.1.trans_le hy.1,hy.2⟩).continuousAt.continuousWithinAt
    obtain ⟨c,hc,he⟩ := exists_hasDerivAt_eq_slope w (fun _ => (0:ℝ)) hx.2 wcont
      (fun y hy => dw y ⟨hx.1.trans hy.1,hy.2⟩)
    have eq := (div_eq_zero_iff.mp he.symm).resolve_right (sub_ne_zero.mpr hx.2.ne')
    linarith
  have hac0 := (hAc 0 ⟨le_rfl,hb.le⟩).mono_of_mem_nhdsWithin (Icc_mem_nhdsGT hb)
  have hlimW : Tendsto w (𝓝[>] (0:ℝ)) (𝓝 (Real.exp (-A 0)*L)) := (Real.continuous_exp.continuousAt.tendsto.comp hac0.neg).mul hlim
  have heq : Real.exp (-A 0)*L = w b := tendsto_nhds_unique hlimW
    (tendsto_const_nhds.congr' (by filter_upwards [Ioo_mem_nhdsGT hb] with x hx using (wconst x hx).symm))
  have Hpos : 0 < Real.exp (-A 0)*L := heq ▸ (show 0 < w b from mul_pos (Real.exp_pos _) hfb)
  exact pos_of_mul_pos_right Hpos (Real.exp_pos _).le

/-- Two transversal tops cannot acquire the same lower endpoint in the
limit. Their gap solves a scalar homogeneous equation; its coefficient
extends continuously because both limiting endpoints are nonzero. -/
theorem separated_axis_lower {φ A B : ℝ → ℝ} {a b t : ℝ} (ht : 0 < t)
    (hφ : ContinuousOn φ (Icc 0 t)) (h0 : φ 0=0) (ha : a < 0) (hb : b < 0)
    (hA : Tendsto A (𝓝[>] 0) (𝓝 a)) (hB : Tendsto B (𝓝[>] 0) (𝓝 b))
    (hD : ∀ x ∈ Ioo 0 t, HasDerivAt A ((φ x-A x)⁻¹) x ∧ HasDerivAt B ((φ x-B x)⁻¹) x)
    (hlt : ∀ x ∈ Ioo 0 t, A x < B x) : a < b := by
  let K := fun x => 1/((φ x-A x)*(φ x-B x))
  have hcφ := (hφ 0 ⟨le_rfl,ht.le⟩).mono_of_mem_nhdsWithin (Icc_mem_nhdsGT ht)
  have hφ' : Tendsto φ (𝓝[>] 0) (𝓝 0) := by simpa only [ContinuousWithinAt,h0] using hcφ
  have hposA : ∀ᶠ x in 𝓝[>] 0, 0 < φ x-A x := (hφ'.sub hA).eventually (lt_mem_nhds (by linarith))
  have hposB : ∀ᶠ x in 𝓝[>] 0, 0 < φ x-B x := (hφ'.sub hB).eventually (lt_mem_nhds (by linarith))
  obtain ⟨m,hm,Hm⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (hposA.and hposB)
  change 0 < m at hm
  let v := min m t/2
  have hv : 0 < v := half_pos (lt_min hm ht)
  have hvm : v < m := (half_lt_self (lt_min hm ht)).trans_le (min_le_left _ _)
  have hvt : v < t := (half_lt_self (lt_min hm ht)).trans_le (min_le_right _ _)
  let K₀ : ℝ → ℝ := Function.update K 0 (1/((-a)*(-b)))
  have hlimK : Tendsto K (𝓝[>] 0) (𝓝 (1/((-a)*(-b)))) := by
    have H := (tendsto_const_nhds (x:=(1:ℝ))).div ((hφ'.sub hA).mul (hφ'.sub hB))
      (by simp [ha.ne,hb.ne])
    simpa only [K,Pi.div_def,zero_sub] using H
  have hK (x) (hx : x ∈ Ioc 0 v) : K₀ x = K x := Function.update_of_ne hx.1.ne' _ _
  have hKc : ContinuousOn K₀ (Icc 0 v) := by
    intro x hx
    rcases hx.1.lt_or_eq with hp|rfl
    · have hh : x ∈ Ioo 0 t := ⟨hp,hx.2.trans_lt hvt⟩
      have HA := hD x hh
      have pos := Hm ⟨hp,hx.2.trans_lt hvm⟩
      have Kc : ContinuousAt K x := by
        apply continuousAt_const.div
        · exact ((hφ.continuousAt (Icc_mem_nhds hh.1 hh.2)).sub HA.1.continuousAt).mul
            ((hφ.continuousAt (Icc_mem_nhds hh.1 hh.2)).sub HA.2.continuousAt)
        · exact mul_ne_zero pos.1.ne' pos.2.ne'
      apply Kc.congr_of_eventuallyEq _ |>.continuousWithinAt
      filter_upwards [Ioi_mem_nhds hp] with z hz
      exact Function.update_of_ne (show z ≠ 0 from hz.ne') _ _
    · have hc' : ContinuousWithinAt K₀ (Ioc 0 v) 0 := by
        change Tendsto K₀ (𝓝[Ioc 0 v] 0) (𝓝 (K₀ 0))
        simp only [K₀,Function.update_self]
        apply (hlimK.mono_left (nhdsWithin_mono _ Ioc_subset_Ioi_self)).congr'
        filter_upwards [self_mem_nhdsWithin] with u hu using (hK u hu).symm
      exact (continuousWithinAt_insert_self.mpr hc').mono (fun x hx => by
        rcases hx.1.lt_or_eq with h|h
        · exact Or.inr ⟨h,hx.2⟩
        · exact Or.inl h.symm)
  apply sub_pos.mp
  apply positive_limit_of_linear hv hKc (hB.sub hA) _ (sub_pos.mpr (hlt v ⟨hv,hvt⟩))
  intro u hu
  have hh : u ∈ Ioo 0 t := ⟨hu.1,hu.2.trans_lt hvt⟩
  have pos := Hm ⟨hu.1,hu.2.trans_lt hvm⟩
  rw [hK u hu]
  convert (hD u hh).2.sub (hD u hh).1 using 1
  dsimp [K]; field_simp [pos.1.ne',pos.2.ne']; ring

/-- Every usable width in an actual finite standard well is interior to
an interval of usable widths. Includes continuity of the separate physical
axis hits, not just of their difference. -/
theorem normalized_axis_domain {s j k η ξ zCap : ℝ}
    (hs : 0 < s) (hs1 : s < 1) (hj : 0 < j) (hz : s < zCap)
    (side rev : Bool) (hzside : if side then 1 < zCap else zCap < 1) :
    let V := potentialV s j
    let F := fun z => if rev then primitiveF k η ξ z else -primitiveF k η ξ z
    let φ := profile F V (Ioi s) side
    let cap := V zCap
    let T := transverseTops φ cap
    IsOpen T ∧ OrdConnected T ∧ ContinuousOn (axisLower φ) T ∧ ContinuousOn (axisUpper φ) T ∧
      StrictMonoOn (axisHalfWidth φ) T ∧ IsOpen (widthDomain φ cap) ∧ OrdConnected (widthDomain φ cap) := by
  intro V F φ cap T
  let S := normalized_setup (k:=k) (η:=η) (ξ:=ξ) hs hs1 hj rev
  obtain ⟨hData,hord⟩ := normalized_axis_data (k:=k) (η:=η) (ξ:=ξ) hs hs1 hj hz side rev hzside
  have hcI := S.inverse_continuousOn_closed hz side hzside
  have hpc : ContinuousOn φ (Icc 0 cap) :=
    S.smoothF.continuousOn.comp hcI.1 (fun _ hu => (hcI.2 hu).1)
  obtain ⟨Ω,oΩ,hΩ,cd⟩ := normalized_profile_open_of_top (k:=k) (η:=η) (ξ:=ξ) hs hs1 hj hz side rev hzside
  have hcd : ContDiffOn ℝ 1 φ (Ioo 0 cap) := (cd.of_le (by norm_num)).mono (fun _ h => hΩ ⟨h.1,h.2.le⟩)
  have hzφ : φ 0 = 0 := S.profile_zero side
  have reg (t : ℝ) (ht : t ∈ Ioo 0 cap) (h : ℝ) (hh : h ∈ Ioo 0 t) :=
    canonical_endpoints_analytic (k:=k) (η:=η) (ξ:=ξ) hs hs1 hj hz side rev hzside hh.1 hh.2 ht.2
  have der (t : ℝ) (ht : t ∈ Ioo 0 cap) (h : ℝ) (hh : h ∈ Ioo 0 t) :
      HasDerivAt (fun u => finiteLower φ u t) ((φ h-finiteLower φ h t)⁻¹) h ∧
      HasDerivAt (fun u => finiteUpper φ u t) (-(finiteUpper φ h t-φ h)⁻¹) h := by
    obtain ⟨A,B,_,_,dA,dB⟩ := reg t ht h hh
    have DA := second_hasDerivAt (A.differentiableAt (by simp))
    have DB := second_hasDerivAt (B.differentiableAt (by simp))
    rw [dA] at DA; rw [dB] at DB
    exact ⟨by simpa [one_div] using DA,by simpa [←inv_neg,neg_sub,one_div] using DB⟩
  have cont (t : ℝ) (hT : t ∈ T) :
      ContinuousAt (axisLower φ) t ∧ ContinuousAt (axisUpper φ) t := by
    obtain ⟨ht,hlo,hup⟩ := hT
    have capPos := ht.1.trans ht.2
    have φc := (hpc 0 ⟨le_rfl,capPos.le⟩).mono_of_mem_nhdsWithin (Icc_mem_nhdsGT capPos)
    have φlim : Tendsto φ (𝓝[>] (0:ℝ)) (𝓝 0) := by simpa only [ContinuousWithinAt,hzφ] using φc
    apply axis_continuity_at_transverse ht hlo hup φlim (fun t H => (hData t H).1) (fun t H => (hData t H).2.1) _ _ der
    · intro h hh
      obtain ⟨A,B,_⟩ := reg t ht h hh
      exact ⟨(first_hasDerivAt (A.differentiableAt (by simp))).continuousAt,
        (first_hasDerivAt (B.differentiableAt (by simp))).continuousAt⟩
    · intro t ht
      have H := finite_end_order hcd ht
      exact ⟨H.1.monotoneOn,H.2.antitoneOn⟩
  have hTopen : IsOpen T := by
    apply isOpen_iff_mem_nhds.mpr
    intro t ht
    obtain ⟨lc,uc⟩ := cont t ht
    obtain ⟨hc,la,ub⟩ := ht
    filter_upwards [Ioo_mem_nhds hc.1 hc.2,lc.eventually (gt_mem_nhds la),uc.eventually (lt_mem_nhds ub)]
      with u hu hl hright using ⟨hu,hl,hright⟩
  have strong : StrictMonoOn (axisHalfWidth φ) T := by
    intro x hx y hy hxy
    have ord (h : ℝ) (hh : h ∈ Ioo 0 x) :
        finiteLower φ h y < finiteLower φ h x ∧ finiteUpper φ h x < finiteUpper φ h y := by
      have H := normalized_end_top_order (k:=k) (η:=η) (ξ:=ξ) hs hs1 hj hz side rev hzside hh.1
      exact ⟨H.1 ⟨hh.2,hx.1.2⟩ ⟨hh.2.trans hxy,hy.1.2⟩ hxy,
        H.2 ⟨hh.2,hx.1.2⟩ ⟨hh.2.trans hxy,hy.1.2⟩ hxy⟩
    have H1 := hData x hx.1
    have H2 := hData y hy.1
    have L := separated_axis_lower hx.1.1 (hpc.mono (Icc_subset_Icc_right hx.1.2.le)) hzφ
      hy.2.1 hx.2.1 H2.1 H1.1 (fun h hh => ⟨(der y hy.1 h ⟨hh.1,hh.2.trans hxy⟩).1,(der x hx.1 h hh).1⟩)
      (fun h hh => (ord h hh).1)
    have H : axisUpper φ x ≤ axisUpper φ y := le_of_tendsto_of_tendsto H1.2.1 H2.2.1 (by
      filter_upwards [Ioo_mem_nhdsGT hx.1.1] with h hh using (ord h hh).2.le)
    change (axisUpper φ x-axisLower φ x)/2 < (axisUpper φ y-axisLower φ y)/2
    linarith
  have lw : ContinuousOn (axisLower φ) T := fun t ht => (cont t ht).1.continuousWithinAt
  have uw : ContinuousOn (axisUpper φ) T := fun t ht => (cont t ht).2.continuousWithinAt
  have rc : ContinuousOn (axisHalfWidth φ) T := (uw.sub lw).div_const 2
  exact ⟨hTopen,hord,lw,uw,strong,open_width_image hTopen hord rc strong,
    isPreconnected_iff_ordConnected.mp ((isPreconnected_iff_ordConnected.mpr hord).image _ rc)⟩

end
end Perko.Standard
