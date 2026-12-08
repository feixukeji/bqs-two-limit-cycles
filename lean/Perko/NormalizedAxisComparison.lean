import Perko.AxisFixedTopCharts
import Perko.NormalizedFixedTop
import Perko.StandardUnique

namespace Perko.Standard
open Set Filter MeasureTheory Perko.Residues
open scoped Topology ContDiff
noncomputable section

theorem actual_largeB_branch_axis_chart
    {s j k η ξ a b : ℝ} (hs : 0 < s) (hj : 0 < j) (hk : 0 < k)
    (hη : s < η) (hη1 : η < 1) (hξ : 1 ≤ ξ)
    (hB : residueC s j k η ξ * (theta s j)^2 ≤ residueB s j k η ξ)
    (side : Bool) (ha : a < 0) (hb : 0 < b)
    (arm : AxisArm (primitiveF k η ξ) (potentialV s j) (Ioi s) a b side)
    (hI : IntervalIntegrable (fun y => deriv (profile (primitiveF k η ξ) (potentialV s j) (Ioi s) side)
      (potentialV s j (arm.z y))) volume a b) :
    let r := (b-a)/2
    let K := -residueC s j k η ξ * omega s j (theta s j) (theta s j)
    let φ := profile (primitiveF k η ξ) (potentialV s j) (Ioi s) side
    ∃ d : Perko.ArcComparison.AxisFixedTop r, d.ratio r = (b+a)/(b-a) ∧
      d.v r = FixedTopEndpoints.untanh
        (((∫ y in a..b, deriv φ (potentialV s j (arm.z y))) + Real.log (-a)-Real.log b)/2) ∧
      ∀ w ∈ Ioo 0 r, if side then K < d.q (d.height w) else d.q (d.height w) < K := by
  intro r K φ
  let V := potentialV s j
  let F := primitiveF k η ξ
  have hs1 := hη.trans hη1
  let S := normalized_setup (k:=k) (η:=η) (ξ:=ξ) hs hs1 hj true
  obtain ⟨t,U⟩ := S.arm_isAxisArch arm ha hb
  have hZ := arm.lives (Ioo_subset_Icc_self U.peak_mem)
  have hSide := arm.side (φ t) U.peak_mem
  have hEQ : V (arm.z (φ t)) = t := U.peak
  obtain ⟨Ω,hΩ,hmem,hφ⟩ := normalized_profile_open_of_top (k:=k) (η:=η) (ξ:=ξ)
    hs hs1 hj hZ side true hSide
  change Ioc 0 (V (arm.z (φ t))) ⊆ Ω at hmem
  have hmem' : Ioc 0 t ⊆ Ω := by rwa [hEQ] at hmem
  have hφ0 : Tendsto φ (𝓝[>] (0:ℝ)) (𝓝 0) := by
    let p := φ t
    have hp : a < p := U.peak_mem.1
    have hp' : p < b := U.peak_mem.2
    obtain ⟨A,hAc,hAi,hA0,hAt⟩ := intervalInverse hp
      (U.continuous.mono (Icc_subset_Icc_right hp'.le)) U.inc U.lower U.peak
    have hAA : Tendsto A (𝓝[>] (0:ℝ)) (𝓝 a) := by
      have H := (hAc 0 ⟨le_rfl,U.top_pos.le⟩).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGT U.top_pos)
      change Tendsto A _ (𝓝 (A 0)) at H
      rwa [hA0] at H
    have hc : Tendsto (F ∘ arm.z ∘ A) (𝓝[>] (0:ℝ)) (𝓝 0) := by
      have haI : a ∈ Icc a b := ⟨le_rfl,(ha.trans hb).le⟩
      have hA' : Tendsto A (𝓝[>] (0:ℝ)) (𝓝[Icc a b] a) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨hAA,?_⟩
        filter_upwards [Ioo_mem_nhdsGT U.top_pos] with h hh
        exact ⟨(hAi h (Ioo_subset_Icc_self hh)).1.1,
          (hAi h (Ioo_subset_Icc_self hh)).1.2.trans hp'.le⟩
      have hzT : Tendsto arm.z (𝓝[Icc a b] a) (𝓝 1) := by
        have H := arm.z_cont a haI
        change Tendsto arm.z _ (𝓝 (arm.z a)) at H
        rwa [arm.left] at H
      have hf := (primitiveF_deriv (k := k) (η := η) (ξ := ξ) (z := 1)
        zero_lt_one).continuousAt.tendsto
      simpa only [F,Function.comp_apply,Function.comp_def,primitiveF, Real.log_one, div_one, sub_self,
        mul_zero,add_zero,sub_zero] using hf.comp (hzT.comp hA')
    apply hc.congr'
    filter_upwards [Ioo_mem_nhdsGT U.top_pos] with h hh
    obtain ⟨hAz,hAh⟩ := hAi h (Ioo_subset_Icc_self hh)
    have hAb : A h ∈ Ioo a b := by
      refine ⟨lt_of_le_of_ne hAz.1 ?_,hAz.2.trans_lt hp'⟩
      intro e
      rw [← e,U.lower] at hAh
      exact hh.1.ne' hAh.symm
    have hz' : arm.z (A h) ∈ Branch (Ioi s) side := by
      refine ⟨arm.lives (Ioo_subset_Icc_self hAb),?_⟩
      have H := arm.side (A h) hAb
      cases side <;> exact H.le
    change F (arm.z (A h)) = φ h
    have he : potentialV s j (arm.z (A h)) = h := hAh
    unfold φ profile
    simp only [Function.comp_apply]
    rw [← S.branchInverse_value hz',he]
  obtain ⟨d,hrat,hv,hhei,hq⟩ := U.axisFixedTop_chart hφ0 hI hΩ hmem' hφ
  refine ⟨d,hrat,hv,?_⟩
  intro w hw
  let u := d.height w
  obtain ⟨y,hy,hye⟩ := intermediate_value_Icc U.peak_mem.1.le
    (U.continuous.mono (Icc_subset_Icc_right U.peak_mem.2.le))
    (show u ∈ Icc ((V ∘ arm.z) a) ((V ∘ arm.z) (φ t)) by
      rw [U.lower]
      change u ∈ Icc 0 (V (arm.z (φ t)))
      rw [hEQ]; exact Ioo_subset_Icc_self (hhei w hw))
  have hY : y ∈ Ioo a b := by
    refine ⟨lt_of_le_of_ne hy.1 ?_,hy.2.trans_lt U.peak_mem.2⟩
    intro e
    rw [← e,U.lower] at hye
    exact (hhei w hw).1.ne hye
  let z := arm.z y
  have hz : s < z := arm.lives (Ioo_subset_Icc_self hY)
  have hzside := arm.side y hY
  have hzB : z ∈ Branch (Ioi s) side := ⟨hz, by cases side <;> exact hzside.le⟩
  have hne : z ≠ 1 := by cases side <;> first | exact hzside.ne | exact hzside.ne'
  have hdV := potentialV_deriv (s := s) (j := j) (hs.trans hz)
  have hbg : g s j z ≠ 0 := by
    cases side
    · exact (S.gLeft z hz hzside).ne
    · exact (S.gRight z hz hzside).ne'
  have hlocal :
      (fun x => deriv φ (V x)) =ᶠ[nhds z] (fun x => damping k η ξ x/g s j x) := by
    have hsideN : ∀ᶠ x in nhds z, if side then 1 < x else x < 1 := by
      cases side
      · exact gt_mem_nhds hzside
      · exact lt_mem_nhds hzside
    filter_upwards [isOpen_Ioi.eventually_mem hz,hsideN] with x hx hsx
    have hb' : x ∈ Branch (Ioi s) side := ⟨hx,by cases side <;> exact hsx.le⟩
    have hne' : x ≠ 1 := by cases side <;> first | exact hsx.ne | exact hsx.ne'
    exact (S.profile_deriv hb' hne' (primitiveF_deriv (hs.trans hx))).deriv
  have huΩ : u ∈ Ω := hmem' ⟨(hhei w hw).1,(hhei w hw).2.le⟩
  have hdu := ((contDiffOn_succ_iff_deriv_of_isOpen hΩ).mp
    (show ContDiffOn ℝ (1+1) φ Ω from hφ)).2.2
  have hdu' : HasDerivAt (deriv φ) (deriv (deriv φ) u) u :=
    ((hdu.differentiableOn one_ne_zero u huΩ).differentiableAt (hΩ.mem_nhds huΩ)).hasDerivAt
  have huV : V z = u := hye
  have hm : HasDerivAt (fun x => deriv φ (V x))
      (deriv (deriv φ) u*g s j z) z := by
    have H : HasDerivAt (deriv φ) (deriv (deriv φ) u) (V z) := huV ▸ hdu'
    exact H.comp z hdV
  have hf : 0 < (deriv (deriv φ) u-K)*g s j z := by
    have hd := (hm.congr_of_eventuallyEq hlocal.symm).sub (hdV.const_mul K)
    have hpos := Perko.StandardUnique.fixed_curvature_deriv_pos hs hj hk hη hη1 hξ hB hz hne
    change 0 < deriv (fun x => damping k η ξ x/g s j x-K*V x) z at hpos
    rw [show deriv (fun x => damping k η ξ x/g s j x-K*V x) z =
      deriv (deriv φ) u*g s j z-K*g s j z from hd.deriv] at hpos
    linarith only [hpos]
  rw [hq]
  change if side then K < deriv (deriv φ) u else deriv (deriv φ) u < K
  cases side
  · exact sub_neg.1 (neg_of_mul_pos_left hf (S.gLeft z hz hzside).le)
  · exact sub_pos.1 (pos_of_mul_pos_left hf (S.gRight z hz hzside).le)


/-- For actual matched half-passages of the reversed physical field, the
axis moments strictly order the two width-coordinate derivatives. -/
theorem actual_largeB_matching_axis
    {s j k η ξ : ℝ} (hs : 0 < s) (hj : 0 < j) (hk : 0 < k)
    (hη : s < η) (hη1 : η < 1) (hξ : 1 ≤ ξ)
    (hB : residueC s j k η ξ * (theta s j)^2 ≤ residueB s j k η ξ)
    {γ : ℝ → Plane} (hsol : Solves (field (primitiveF k η ξ) (g s j)) γ)
    (hstrip : ∀ t, γ t ∈ InStrip (Ioi s))
    (p : Passage γ true) (q : Passage γ false)
    (hp : PassageGraph p) (hq : PassageGraph q)
    (hl : q.lower = p.lower) (hu : q.upper = p.upper) :
    let F := primitiveF k η ξ
    let V := potentialV s j
    let phiL := profile F V (Ioi s) false
    let phiR := profile F V (Ioi s) true
    let cL := fun y => deriv phiL (V (hq.x y))
    let cR := fun y => deriv phiR (V (hp.x y))
    let a := p.lower
    let b := p.upper
    let v := fun c : ℝ → ℝ => FixedTopEndpoints.untanh
      (((∫ y in a..b, c y) + Real.log (-a)-Real.log b)/2)
    v cL < v cR := by
  intro F V phiL phiR cL cR a b v
  let S := normalized_setup (k:=k) (η:=η) (ξ:=ξ) hs (hη.trans hη1) hj true
  have hcont : ContinuousOn (damping k η ξ) (Ioi s) := by
    intro z hz
    change s < z at hz
    have hz' := hs.trans hz
    unfold damping
    fun_prop (disch := positivity)
  have hFd (z : ℝ) (hz : z ∈ Ioi s) : HasDerivAt F (damping k η ξ z) z :=
    primitiveF_deriv (hs.trans hz)
  have hIR := S.graph_axis_integrable hsol hstrip hp hcont hFd
  have hIL := S.graph_axis_integrable hsol hstrip hq hcont hFd
  -- Derive arms with the chosen graph, using ordinate injectivity. The
  -- graphAndArm graph is the unique graph on the closed ordinate interval.
  obtain ⟨pp,A,hpA⟩ := S.graphAndArm hsol hstrip p
  obtain ⟨qq,B,hqB⟩ := S.graphAndArm hsol hstrip q
  have eqGraph {side : Bool} {p : Passage γ side} (G H : PassageGraph p)
      (y : ℝ) (hy : y ∈ Icc p.lower p.upper) : G.x y = H.x y := by
    obtain ⟨t,ht,he⟩ := G.witness y hy
    obtain ⟨u,hu,hf⟩ := H.witness y hy
    have hh : (γ t).2 = (γ u).2 := by rw [he,hf]
    have Yd (t : ℝ) : HasDerivAt (fun t => (γ t).2) (-g s j (γ t).1) t := (hsol t).snd
    have hγ : Continuous γ := (show Differentiable ℝ γ from fun t => (hsol t).differentiableAt).continuous
    have hd : StrictMonoOn (fun t => (γ t).2) (Icc p.first p.last) ∨
        StrictAntiOn (fun t => (γ t).2) (Icc p.first p.last) := by
      cases side
      · apply Or.inl
        apply strictMonoOn_of_deriv_pos (convex_Icc _ _) hγ.snd.continuousOn
        intro t ht
        rw [interior_Icc] at ht
        rw [(Yd t).deriv]
        exact neg_pos.2 (S.gLeft _ (hstrip t) (p.side t ht))
      · apply Or.inr
        apply strictAntiOn_of_deriv_neg (convex_Icc _ _) hγ.snd.continuousOn
        intro t ht
        rw [interior_Icc] at ht
        rw [(Yd t).deriv]
        exact neg_neg_of_pos (S.gRight _ (hstrip t) (p.side t ht))
    have ht' := hd.elim (fun h => h.injOn ht hu hh) (fun h => h.injOn ht hu hh)
    subst u
    exact congrArg Prod.fst (he.symm.trans hf)
  have hpX (y : ℝ) (hy : y ∈ Icc p.lower p.upper) : hp.x y = A.z y := by
    rw [← hpA]
    exact eqGraph hp pp y hy
  have hqX (y : ℝ) (hy : y ∈ Icc q.lower q.upper) : hq.x y = B.z y := by
    rw [← hqB]
    exact eqGraph hq qq y hy
  have hIA : IntervalIntegrable (fun y => deriv phiR (V (A.z y))) volume p.lower p.upper :=
    hIR.congr (fun y hy => by rw [hpX y (Ioc_subset_Icc_self (by rwa [uIoc_of_le (p.lower_neg.trans p.upper_pos).le] at hy))]; rfl)
  have hIB : IntervalIntegrable (fun y => deriv phiL (V (B.z y))) volume q.lower q.upper :=
    hIL.congr (fun y hy => by rw [hqX y (Ioc_subset_Icc_self (by rwa [uIoc_of_le (q.lower_neg.trans q.upper_pos).le] at hy))]; rfl)
  obtain ⟨R,hRr,hRv,hR⟩ := actual_largeB_branch_axis_chart hs hj hk hη hη1 hξ hB true p.lower_neg p.upper_pos A hIA
  obtain ⟨L,hLr,hLv,hL⟩ := actual_largeB_branch_axis_chart hs hj hk hη hη1 hξ hB false q.lower_neg q.upper_pos B hIB
  have hiR : (∫ y in p.lower..p.upper, deriv phiR (V (A.z y))) = ∫ y in p.lower..p.upper, cR y := by
    apply intervalIntegral.integral_congr
    intro y hy
    rw [uIcc_of_le (p.lower_neg.trans p.upper_pos).le] at hy
    exact congrArg (fun z => deriv phiR (V z)) (hpX y hy).symm
  have hiL : (∫ y in q.lower..q.upper, deriv phiL (V (B.z y))) = ∫ y in q.lower..q.upper, cL y := by
    apply intervalIntegral.integral_congr
    intro y hy
    rw [uIcc_of_le (q.lower_neg.trans q.upper_pos).le] at hy
    exact congrArg (fun z => deriv phiL (V z)) (hqX y hy).symm
  change L.v ((q.upper-q.lower)/2) = _ at hLv
  rw [hiL] at hLv
  change R.v ((p.upper-p.lower)/2) = _ at hRv
  rw [hiR] at hRv
  have combine {rp rq : ℝ} (he : rq = rp)
      (R : Perko.ArcComparison.AxisFixedTop rp) (L : Perko.ArcComparison.AxisFixedTop rq)
      (hR : ∀ w ∈ Ioo 0 rp, -residueC s j k η ξ * omega s j (theta s j) (theta s j) <
        R.q (R.height w))
      (hL : ∀ w ∈ Ioo 0 rq, L.q (L.height w) <
        -residueC s j k η ξ * omega s j (theta s j) (theta s j))
      (hm : R.ratio rp = L.ratio rq) : L.v rq < R.v rp := by
    subst rq
    exact Perko.ArcComparison.AxisFixedTop.matching_v_of_curvatures R L hR hL hm
  have hh := combine (by rw [hl,hu]) R L hR hL
    (by rw [hRr,hLr,hl,hu])
  rw [hLv,hRv] at hh
  have hhleft : (∫ y in q.lower..q.upper, cL y) + Real.log (-q.lower)-Real.log q.upper =
      (∫ y in p.lower..p.upper, cL y) + Real.log (-p.lower)-Real.log p.upper := by rw [hl,hu]
  rw [hhleft] at hh
  exact hh

end
end Perko.Standard
