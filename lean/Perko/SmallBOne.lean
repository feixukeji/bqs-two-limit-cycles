import Perko.FixedTopIntercept
import Perko.ReflectedArch
import Perko.PeriodComparison
import Perko.MatchingCount

namespace Perko.Standard
open Set Filter MeasureTheory Perko.Residues Perko.Intercept
open OAI.QuinticLienard.QuadraticCoordinates OAI.QuinticLienard.QuadraticFit
open scoped Topology ContDiff
open FixedTopEndpoints
noncomputable section

/-- On attained heights the physical branch profile extends continuously to axis,
and its inverse potential coordinate tends to 1 from its own side. -/
theorem actual_branch_inverse_axis
    {s j k η ξ zT : ℝ} (hs : 0 < s) (hs1 : s < 1) (hj : 0 < j) (hZ : s < zT)
    (side : Bool) (hside : if side then 1 < zT else zT < 1) :
    let V := potentialV s j
    let X := branchInverse V (Ioi s) side
    Tendsto X (𝓝[>] (0:ℝ)) (𝓝 1) ∧
    (∀ h ∈ Ioc 0 (V zT), s < X h ∧ V (X h)=h ∧
      if side then 1 < X h else X h < 1) := by
  intro V X
  let S := normalized_setup (k := k) (η := η) (ξ := ξ) hs hs1 hj true
  have hV1 : V 1 = 0 := S.v1
  have data (h : ℝ) (hh : h ∈ Ioc 0 (V zT)) :
      ∃ z, z ∈ Branch (Ioi s) side ∧ V z = h ∧
        (if side then z ∈ Ioc 1 zT else z ∈ Ico zT 1) := by
    have hVc : ContinuousOn V (Ioi s) := fun z hz =>
      (S.potential z hz).continuousAt.continuousWithinAt
    cases side
    · have hh' : zT < 1 := hside
      obtain ⟨z,hz,hv⟩ := intermediate_value_Icc' hh'.le
        (hVc.mono (fun _ hx => hZ.trans_le hx.1))
        (show h ∈ Icc (V 1) (V zT) by rw [hV1]; exact ⟨hh.1.le,hh.2⟩)
      have he : z ≠ 1 := by intro he; rw [he,hV1] at hv; exact hh.1.ne' hv.symm
      exact ⟨z,⟨hZ.trans_le hz.1,hz.2⟩,hv,⟨hz.1,lt_of_le_of_ne hz.2 he⟩⟩
    · have hh' : 1 < zT := hside
      obtain ⟨z,hz,hv⟩ := intermediate_value_Icc hh'.le
        (hVc.mono (fun _ hx => hs1.trans_le hx.1))
        (show h ∈ Icc (V 1) (V zT) by rw [hV1]; exact ⟨hh.1.le,hh.2⟩)
      have he : z ≠ 1 := by intro he; rw [he,hV1] at hv; exact hh.1.ne' hv.symm
      exact ⟨z,⟨hs1.trans_le hz.1,hz.1⟩,hv,⟨lt_of_le_of_ne hz.1 he.symm,hz.2⟩⟩
  have hsdata (h : ℝ) (hh : h ∈ Ioc 0 (V zT)) :
      s < X h ∧ V (X h)=h ∧ (if side then 1 < X h else X h < 1) := by
    obtain ⟨z,hz,hv,hI⟩ := data h hh
    have he : X h = z := hv ▸ S.branchInverse_value hz
    rw [he]
    exact ⟨hz.1,hv,by cases side <;> first | exact hI.1 | exact hI.2⟩
  refine ⟨?_,hsdata⟩
  have ht : 0 < V zT := S.potential_pos hZ (by cases side <;> first | exact hside.ne | exact hside.ne')
  apply tendsto_order.2
  constructor
  · intro z hz
    cases side
    · obtain ⟨z',hza,hzb⟩ := exists_between (max_lt hz (max_lt (show zT < 1 from hside) hs1))
      have h' : z' ∈ Branch (Ioi s) false := ⟨((le_max_right zT s).trans (le_max_right z (max zT s))).trans_lt hza,hzb.le⟩
      have hp := S.potential_pos h'.1 hzb.ne
      filter_upwards [Ioo_mem_nhdsGT (lt_min ht hp)] with h hh
      have hh' : h ∈ Ioc 0 (V zT) := ⟨hh.1,hh.2.le.trans (min_le_left ..)⟩
      have hd := hsdata h hh'
      have ht' : z' < X h := by
        by_contra! H
        have HH := S.branch_anti.antitoneOn ⟨hd.1,hd.2.2.le⟩ h' H
        change V z' ≤ V (X h) at HH
        rw [hd.2.1] at HH
        exact (hh.2.trans_le (min_le_right ..)).not_ge HH
      exact ((le_max_left z (max zT s)).trans_lt hza).trans ht'
    · filter_upwards [Ioo_mem_nhdsGT ht] with h hh
      exact hz.trans (hsdata h ⟨hh.1,hh.2.le⟩).2.2
  · intro z hz
    cases side
    · filter_upwards [Ioo_mem_nhdsGT ht] with h hh
      exact (hsdata h ⟨hh.1,hh.2.le⟩).2.2.trans hz
    · obtain ⟨z',hza,hzb⟩ := exists_between (lt_min hz (show 1 < zT from hside))
      have h' : z' ∈ Branch (Ioi s) true := ⟨hs1.trans hza,hza.le⟩
      have hp := S.potential_pos h'.1 hza.ne'
      filter_upwards [Ioo_mem_nhdsGT (lt_min ht hp)] with h hh
      have hh' : h ∈ Ioc 0 (V zT) := ⟨hh.1,hh.2.le.trans (min_le_left ..)⟩
      have hd := hsdata h hh'
      have H : X h < z' := by
        by_contra! hn
        have he := S.branch_mono.monotoneOn h' ⟨hd.1,hd.2.2.le⟩ hn
        change V z' ≤ V (X h) at he
        rw [hd.2.1] at he
        exact (hh.2.trans_le (min_le_right ..)).not_ge he
      exact H.trans (hzb.trans_le (min_le_left ..))


/-- Fixed-top intercept of either physical branch, with the left branch
already reflected. The sole additional left hypothesis is its strict axis
midpoint margin against the affine model. -/
theorem actual_smallB_branch_intercept
    {s j k η ξ zT a b t : ℝ} (hs : 0 < s) (hj : 0 < j) (hk : 0 < k)
    (hη : s < η) (hη1 : η < 1) (hξ : 1 ≤ ξ)
    (hB : residueB s j k η ξ < residueC s j k η ξ * (theta s j)^2)
    (side : Bool) (hzt : s < zT) (hside : if side then 1 < zT else zT < 1)
    (ht : t = potentialV s j zT) {u : ℝ → ℝ} :
    let F := primitiveF k η ξ
    let V := potentialV s j
    let _g := Perko.Residues.g s j
    let φ := if side then profile F V (Ioi s) true else -profile F V (Ioi s) false
    let _A := residueA s j k η ξ
    let B := residueB s j k η ξ
    let C := residueC s j k η ξ
    let d := if side then intercept s j B C else -intercept s j B C
    IsAxisArch φ u t a b →
    IntervalIntegrable (fun y => deriv φ (u y)) volume a b →
    (side = false → H ((d,0),(b-a)/2) < (a+b)/2) →
    fitD (((b-a)/2,(b+a)/2),untanh
      (((∫ y in a..b, deriv φ (u y)) + Real.log (-a)-Real.log b)/2)) < d := by
  intro F V G φ A B C d U hInt hM
  let X := branchInverse V (Ioi s) side
  have hs1 := hη.trans hη1
  let S := normalized_setup (k := k) (η := η) (ξ := ξ) hs hs1 hj true
  have hηξ := hη1.trans_le hξ
  have hA : A ≤ 0 := by
    unfold A residueA
    exact div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (mul_pos hk (sub_pos.2 hη1)).le (sub_nonpos.2 hξ))
      (by positivity)
  have hη0 := hs.trans hη
  have hξ0 := zero_lt_one.trans_le hξ
  have hξs := hη.trans hηξ
  have hBp : 0 < B := by unfold B residueB; positivity
  have hCp : 0 < C := by unfold C residueC; positivity
  obtain ⟨hXt,hXdata⟩ := actual_branch_inverse_axis (k:=k) (η:=η) (ξ:=ξ) hs hs1 hj hzt side hside
  have Xdata (x : ℝ) (hx : x ∈ Ioc 0 t) :
      s < X x ∧ V (X x)=x ∧ (if side then 1 < X x else X x < 1) :=
    hXdata x ⟨hx.1,hx.2.trans_eq ht⟩
  obtain ⟨Ω,hΩ,hΩmem,hReg⟩ := normalized_profile_open_of_top (k:=k) (η:=η) (ξ:=ξ) hs hs1 hj hzt side true hside
  have hΩm : Ioc 0 t ⊆ Ω := by rwa [ht]
  have hφ : ContDiffOn ℝ 2 φ Ω := by
    cases side
    · exact hReg.neg
    · exact hReg
  have hφz : φ 0 = 0 := by
    cases side
    · simpa [φ] using congrArg Neg.neg (S.profile_zero false)
    · exact S.profile_zero true
  have hφ0 : Tendsto φ (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have hc : Tendsto (F ∘ X) (𝓝[>] (0:ℝ)) (𝓝 0) := by
      have hh := (primitiveF_deriv (k:=k) (η:=η) (ξ:=ξ) (z:=1) zero_lt_one).continuousAt.tendsto.comp hXt
      have hz : primitiveF k η ξ 1 = 0 := by simp [primitiveF]
      rwa [hz] at hh
    cases side
    · change Tendsto (fun h => -(F ∘ X) h) _ _
      exact hc.neg
    · exact hc
  have hf : ContinuousOn φ (Icc 0 t) := by
    intro h hh
    by_cases he : h = 0
    · subst h
      have ht : ContinuousWithinAt φ (Ici 0) 0 := by
        rw [← continuousWithinAt_Ioi_iff_Ici]
        change Tendsto φ _ (𝓝 (φ 0))
        rwa [hφz]
      exact ht.mono (fun _ h => h.1)
    · have hhpos : 0 < h := lt_of_le_of_ne hh.1 (Ne.symm he)
      exact (hφ.continuousOn.continuousAt (hΩ.mem_nhds (hΩm ⟨hhpos,hh.2⟩))).continuousWithinAt
  let Rt := Rz s j A B C
  have hR (z : ℝ) (hz : s < z) (hne : z ≠ 1) : damping k η ξ z/G z = Rt z :=
    residues_eq hs1.ne (by positivity) (by positivity) (hs.trans hz).ne'
      (sub_ne_zero.2 hne) (sub_ne_zero.2 hz.ne') (add_pos (hs.trans hz) hj).ne'
  have hpZ (z : ℝ) (hz : s < z) (hside : if side then 1 < z else z < 1) :
      deriv φ (V z) = (if side then Rt z else -Rt z) := by
    have hB : z ∈ Branch (Ioi s) side := ⟨hz,by cases side <;> exact hside.le⟩
    have hne : z ≠ 1 := by cases side <;> first | exact hside.ne | exact hside.ne'
    have hd := S.profile_deriv hB hne (primitiveF_deriv (hs.trans hz))
    have hd' : HasDerivAt (profile F V (Ioi s) side) (damping k η ξ z/G z) (V z) := hd
    cases side
    · change deriv (-profile F V (Ioi s) false) (V z) = -Rt z
      rw [deriv.neg,hd'.deriv,hR z hz hne]
    · change deriv (profile F V (Ioi s) true) (V z) = Rt z
      rw [hd'.deriv,hR z hz hne]
  have hTder (x : ℝ) (hx : x ∈ Ioc 0 t) (hc : side = false → d ≤ deriv φ x) :
      0 < deriv (fun h => (deriv φ h-d)/h) x := by
    obtain ⟨hz,he,hys⟩ := Xdata x hx
    let z := X x
    have hne : z ≠ 1 := by cases side <;> first | exact hys.ne | exact hys.ne'
    have hG : G z ≠ 0 := by cases side <;> first | exact (S.gLeft z hz hys).ne | exact (S.gRight z hz hys).ne'
    have hdV := potentialV_deriv (s:=s) (j:=j) (hs.trans hz)
    have hh : z ∈ Branch (Ioi s) side := ⟨hz, by cases side <;> exact hys.le⟩
    have hXd := S.branchInverse_deriv hh hne
    have hXd' : HasDerivAt X (G z)⁻¹ (V z) := hXd
    have hXdz : HasDerivAt X (G z)⁻¹ x := by rwa [show V z=x from he] at hXd'
    have hZ : 0 ≤ (z-cut s j B C)*(z-1) := by
      cases side
      · have hle : z ≤ cut s j B C := by
          by_contra! hn
          have hp := hc rfl
          have hh := (slope_sides hs hs1 hj hA hBp hCp hB hz).2 hn hys
          have hh' : deriv φ x = -Rt z := by
            have q := hpZ z hz hys
            rwa [he] at q
          change -intercept s j B C ≤ deriv φ x at hp
          unfold Rt at hh'
          linarith
        exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 hle) (sub_nonpos.2 hys.le)
      · have hcut := (cut_order hs hs1 hj hBp hCp hB).2.2
        exact mul_nonneg (sub_nonneg.2 (hcut.trans hys).le) (sub_nonneg.2 hys.le)
    let T := fun y => (Rt y-intercept s j B C)/V y
    have hTd : 0 < deriv T z :=
      normalized_intercept_increasing hs hs1 hj hA hBp hCp hB hz hne hZ
    have hTr : DifferentiableAt ℝ T z := by
      unfold T Rt Rz
      have v : V z ≠ 0 := (S.potential_pos hz hne).ne'
      have h1 : DifferentiableAt ℝ (fun y : ℝ => A/(y-1)) z :=
        (hasDerivAt_const z A).div ((hasDerivAt_id z).sub_const 1) (sub_ne_zero.2 hne) |>.differentiableAt
      have h2 : DifferentiableAt ℝ (fun y : ℝ => B/(y-s)) z :=
        (hasDerivAt_const z B).div ((hasDerivAt_id z).sub_const s) (sub_ne_zero.2 hz.ne') |>.differentiableAt
      have h3 : DifferentiableAt ℝ (fun y : ℝ => C/(y+j)) z :=
        (hasDerivAt_const z C).div ((hasDerivAt_id z).add_const j) (add_pos (hs.trans hz) hj).ne' |>.differentiableAt
      exact (((h1.sub h2).add h3).sub_const _).div hdV.differentiableAt v
    -- Equation on an open neighborhood avoids differentiating a
    -- one-sided expression through the equilibrium.
    let sign : ℝ := if side then 1 else -1
    have heq : (fun y => (deriv φ y-d)/y) =ᶠ[nhds x] (fun y => sign*T (X y)) := by
      have hsideN : ∀ᶠ y in nhds x, if side then 1 < X y else X y < 1 := by
        cases side
        · exact hXdz.continuousAt.eventually (gt_mem_nhds hys)
        · exact hXdz.continuousAt.eventually (lt_mem_nhds hys)
      filter_upwards [hXdz.continuousAt.eventually (lt_mem_nhds hz),hsideN] with y hy hy'
      have hBr : X y ∈ Branch (Ioi s) side := ⟨hy,by cases side <;> exact hy'.le⟩
      have hX : V (X y)=y := by
        by_cases hh : ∃ z ∈ Branch (Ioi s) side, V z = y
        · have hz : X y=Classical.choose hh := by unfold X branchInverse; rw [dite_eq_left hh]
          rw [hz]
          exact (Classical.choose_spec hh).2
        · have hz : X y=1 := by unfold X branchInverse; rw [dite_eq_right hh]
          rw [hz] at hy'
          cases side <;> exact (lt_irrefl _ hy').elim
      have hp := hpZ (X y) hy hy'
      rw [hX] at hp
      change (deriv φ y-d)/y = sign*((Rt (X y)-intercept s j B C)/V (X y))
      rw [hX,hp]
      cases side
      · norm_num [d,sign]
        ring
      · norm_num [d,sign]
    have hDC := (hTr.hasDerivAt.comp x hXdz).const_mul sign
    have hDD := hDC.congr_of_eventuallyEq heq
    rw [hDD.deriv]
    cases side
    · have hg := S.gLeft z hz hys
      have hn : deriv T z*(G z)⁻¹ < 0 := mul_neg_of_pos_of_neg hTd (inv_lt_zero.2 hg)
      simpa [sign] using neg_pos.2 hn
    · have hg := S.gRight z hz hys
      simpa [sign] using mul_pos hTd (inv_pos.2 hg)
  obtain ⟨gap,M,hgap,hMpos,hnear⟩ := axis_gap hs hs1 hj hA hBp hCp hB
  have hnear' := hXt.eventually hnear
  let dist (x : ℝ) := if side then X x-1 else 1-X x
  have dist0 : Tendsto dist (𝓝[>] (0:ℝ)) (𝓝 0) := by
    cases side
    · simpa [dist] using (tendsto_const_nhds (x := (1:ℝ))).sub hXt
    · simpa [dist] using hXt.sub_const 1
  obtain ⟨ε,hε,hclos⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hnear'
  let δ := min ε t
  have hδ : 0 < δ := lt_min hε U.top_pos
  have E (h : ℝ) (hh : h ∈ Ioo 0 δ) :=
    Xdata h ⟨hh.1,hh.2.le.trans (min_le_right ..)⟩
  have distP (h : ℝ) (hh : h ∈ Ioo 0 δ) : 0 < dist h := by
    have h := (E h hh).2.2
    cases side
    · exact sub_pos.2 h
    · exact sub_pos.2 h
  have hpot (h : ℝ) (hh : h ∈ Ioo 0 δ) : h ≤ M*(dist h)^2 := by
    have he := (hclos ⟨hh.1,hh.2.trans_le (min_le_left ..)⟩).1
    have hv := (E h hh).2.1
    change V (X h) ≤ _ at he
    rw [hv] at he
    cases side
    · dsimp [dist]; nlinarith only [he]
    · exact he
  have hdrop (h : ℝ) (hh : h ∈ Ioo 0 δ) : deriv φ h ≤ d-gap*dist h := by
    obtain ⟨hz,hpot,hys⟩ := E h hh
    have hDat := hclos ⟨hh.1,hh.2.trans_le (min_le_left ..)⟩
    have hh := hpZ _ hz hys
    rw [hpot] at hh
    rw [hh]
    cases side
    · exact hDat.2.2 hys
    · exact hDat.2.1 hys
  obtain ⟨e,he⟩ := U.inverseEndpoints
  have hδI : ∀ᶠ h in 𝓝[>] (0:ℝ), deriv φ h < d := by
    filter_upwards [Ioo_mem_nhdsGT hδ] with h hh
    exact (hdrop h hh).trans_lt (sub_lt_self _ (mul_pos hgap (distP h hh)))
  have H : ∀ h ∈ Ioo 0 t, e.axisSlope (u:=u) h-h*e.axisCurvature (u:=u) h-d ≤ 0 := by
    cases side
    · exact e.fitted_intercept_nonpos_threshold U he hΩ hΩm hφ hφz hf hφ0 d (hM rfl) hδI
        (fun x hx hz => hTder x hx (fun _ => hz))
    · have D (x : ℝ) (hx : x ∈ Ioc 0 t) :
          HasDerivAt (fun h => (deriv φ h-d)/h)
            ((deriv (deriv φ) x*x-(deriv φ x-d))/x^2) x := by
        have hh := (contDiffOn_succ_iff_deriv_of_isOpen hΩ).mp
          (show ContDiffOn ℝ (1+1) φ Ω from hφ)
        have hd := ((hh.2.2.differentiableOn one_ne_zero x (hΩm hx)).differentiableAt
          (hΩ.mem_nhds (hΩm hx))).hasDerivAt
        simpa only [Pi.div_def,id_eq,mul_one] using (hd.sub_const d).div (hasDerivAt_id x) hx.1.ne'
      have hM' : StrictMonoOn (fun h => (deriv φ h-d)/h) (Ioo 0 t) :=
        strictMonoOn_of_deriv_pos (convex_Ioo _ _)
          (fun x hx => (D x ⟨hx.1,hx.2.le⟩).continuousAt.continuousWithinAt)
          (fun x hx => have H : x ∈ Ioo 0 t := interior_subset hx
                       hTder x ⟨H.1,H.2.le⟩ (by simp))
      have htD := hTder t ⟨U.top_pos,le_rfl⟩ (by simp)
      rw [(D t ⟨U.top_pos,le_rfl⟩).deriv] at htD
      have htt := (div_pos_iff_of_pos_right (sq_pos_of_pos U.top_pos)).1 htD
      exact e.fitted_intercept_nonpos_strictMono U he hΩ hΩm hφ d (by linarith) hM'
  exact e.fixed_top_axis_intercept U he hΩ hΩm hφ hφ0 hInt d hgap hMpos hδ distP hpot hdrop dist0 H


set_option maxHeartbeats 1500000 in
theorem actual_smallB_axis_order {s j k η ξ : ℝ} (hs : 0 < s) (hj : 0 < j) (hk : 0 < k)
    (hη : s < η) (hη1 : η < 1) (hξ : 1 ≤ ξ)
    (hsmall : residueB s j k η ξ < residueC s j k η ξ*(theta s j)^2) :
    AxisOrder s j k η ξ := by
  intro γ hsol hstrip p q hp hq hl hu F V phiL phiR cL cR a b v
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

  let d := intercept s j (residueB s j k η ξ) (residueC s j k η ξ)
  let α := p.lower
  let β := p.upper
  let r := (β-α)/2
  let m := (β+α)/2
  have hα : α < 0 := p.lower_neg
  have hβ : 0 < β := p.upper_pos
  have hr : 0 < r := by dsimp [r]; linarith
  have hm : |m| < r := abs_lt.2 ⟨by dsimp [r,m]; linarith,by dsimp [r,m]; linarith⟩
  have hA : AxisArm F V (Ioi s) α β true := A
  -- Keep the underlying left path unchanged when identifying the common endpoints.
  have hLarch : ∃ t, IsAxisArch phiL (V ∘ B.z) t α β := by
    change ∃ t, IsAxisArch phiL (V ∘ B.z) t p.lower p.upper
    rw [← hl,← hu]
    exact S.arm_isAxisArch B q.lower_neg q.upper_pos
  obtain ⟨tL,UL⟩ := hLarch
  obtain ⟨tR,UR⟩ := S.arm_isAxisArch A p.lower_neg p.upper_pos
  have hmid := right_midpoint_lt_affine hs hj hk hη hη1 hξ hsmall hA (hα.trans hβ)
  change (α+β)/2 < H ((d,0),r) at hmid
  let zR := A.z (phiR tR)
  let zL := B.z (phiL tL)
  have hzR : s < zR := A.lives (Ioo_subset_Icc_self UR.peak_mem)
  have hRs : 1 < zR := A.side _ UR.peak_mem
  have zLmem : phiL tL ∈ Ioo q.lower q.upper := by rw [hl,hu]; exact UL.peak_mem
  have hzL : s < zL := B.lives (Ioo_subset_Icc_self zLmem)
  have hLs : zL < 1 := B.side _ zLmem
  have hvR : tR = V zR := UR.peak.symm
  have hvL : tL = V zL := UL.peak.symm
  have hR := actual_smallB_branch_intercept hs hj hk hη hη1 hξ hsmall true hzR hRs hvR
    UR hIA (by simp)
  let ul := fun y => V (B.z (-y))
  have hUL : IsAxisArch (-phiL) ul tL (-β) (-α) := UL.reflect
  have hIL' : IntervalIntegrable (fun y => deriv phiL (V (B.z y))) volume α β := by
    change IntervalIntegrable (fun y => deriv phiL (V (B.z y))) volume p.lower p.upper
    rw [← hl,← hu]
    exact hIB
  have hIntL : IntervalIntegrable (fun y => deriv (-phiL) (ul y)) volume (-β) (-α) := by
    have hh := (IntervalIntegrable.iff_comp_neg).1 hIL'.symm
    simp only [deriv.neg]
    exact hh.neg
  have hLeftMid : H ((-d,0),((-α)-(-β))/2) < ((-β)+(-α))/2 := by
    rw [show ((-α)-(-β))/2=r by dsimp [r]; ring,affine_reflection d r hr]
    linarith only [hmid]
  have hL := actual_smallB_branch_intercept hs hj hk hη hη1 hξ hsmall false hzL hLs hvL
    hUL hIntL (fun _ => hLeftMid)
  let vm (f : ℝ → ℝ) := untanh (((∫ y in α..β, f y) + Real.log (-α)-Real.log β)/2)
  let CR := fun y => deriv phiR (V (A.z y))
  let CL := fun y => deriv phiL (V (B.z y))
  have hVR : |vm CR| < 1 := untanh_abs _
  have hVL : |vm CL| < 1 := untanh_abs _
  have hRR : fitD ((r,m),vm CR) < d := hR
  have hLR : fitD ((r,-m),-(vm CL)) < -d := by
    have he := reflected_axis_moment phiL (V ∘ B.z) α β
    change untanh (((∫ y in -β.. -α, deriv (-phiL) (ul y)) + Real.log (-(-β))-Real.log (-α))/2) =
      -(vm CL) at he
    change fitD (((-α-(-β))/2,(-α+ -β)/2),
      untanh (((∫ y in -β.. -α, deriv (-phiL) (ul y))+Real.log (-(-β))-Real.log (-α))/2)) < -d at hL
    rw [show (-α-(-β))/2=r by dsimp [r]; ring,
      show (-α+ -β)/2=-m by dsimp [m]; ring,he] at hL
    exact hL
  rw [(fit_reflected hr hm hVL).1] at hLR
  have ht : vm CL < vm CR := (Perko.fit_slope_lt_iff_derivative_gt hr hm hVR hVL).1
    (hRR.trans (by linarith [hLR]))
  have hiL' : (∫ y in α..β, CL y) = ∫ y in α..β,cL y := by
    change (∫ y in p.lower..p.upper, deriv phiL (V (B.z y))) = ∫ y in p.lower..p.upper,cL y
    rw [← hl,← hu]
    exact hiL
  have hh1 : vm CL = v cL := by unfold vm v; rw [hiL']
  have hh2 : vm CR = v cR := by unfold vm v; rw [hiR]
  rwa [hh1,hh2] at ht

theorem atMostOne_standard_smallB
    {s j k η ξ : ℝ} (hs : 0 < s) (hj : 0 < j) (hk : 0 < k)
    (hη : s < η) (hη1 : η < 1) (hξ : 1 ≤ ξ)
    (hsmall : residueB s j k η ξ < residueC s j k η ξ*(theta s j)^2) :
    AtMostOne (fun C => IsPeriodicOrbit (standardField s j k η ξ) C ∧ ∀ p ∈ C, s < p.1) :=
  atMostOne_standard_of_matching_axis_order hs (hη.trans hη1) hj
    (actual_smallB_axis_order hs hj hk hη hη1 hξ hsmall)

theorem original_case6_smallB
    {q b d e c S B σ ℓ h r η ξ : ℝ} (row : Chart.Row d S B σ ℓ h r)
    (hq : 0 < q) (hℓ : 0 < ℓ) (hℓh : ℓ < h) (hr : 0 < r) (hk : 0 < σ*c)
    (hL : b-d-q*c = -(S+B)) (hD : -q*e-d*b = S*B)
    (hη : ℓ/h < η) (hη1 : η < 1) (hξ : 1 ≤ ξ)
    (hfac : ∀ z : ℝ, (σ*c)*z^2-(q/h)*z+(-σ*d*(e+c*d)/h^2) = (σ*c)*(z-η)*(z-ξ))
    (hB : residueB (ℓ/h) (r/h) (σ*c) η ξ <
      residueC (ℓ/h) (r/h) (σ*c) η ξ * (theta (ℓ/h) (r/h))^2) :
    AtMostOne (IsLimitCycle (NormalForms.formIII (-q) b d e c)) := by
  intro A D hA hD'
  have hh := hℓ.trans hℓh
  have hs := row.elim (fun t => Or.inl t.1) (fun t => Or.inr t.1)
  have hs' : σ ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
  apply Set.image_injective.mpr (Chart.inj (e := e) (c := c) (d := d) hs' hh.ne')
  have convert_one (C : Set Plane) (hC : IsLimitCycle (NormalForms.formIII (-q) b d e c) C) :
      IsPeriodicOrbit (standardField (ℓ/h) (r/h) (σ*c) η ξ) (Chart.map e c d σ h '' C) ∧
        ∀ p ∈ Chart.map e c d σ h '' C, ℓ/h < p.1 := by
    have hi := Chart.interior_cycle_image row hq hℓ hℓh hr hk.le hL hD hC
    refine ⟨Chart.orbit_congr_on ?_ hi.1.1, hi.2⟩
    intro p hp
    unfold OneRoot.damping OneRoot.normalizedG standardField g damping
    dsimp only
    rw [hfac]
    simp [sub_eq_add_neg,neg_mul]
  exact atMostOne_standard_smallB (div_pos hℓ hh) (div_pos hr hh) hk hη hη1 hξ hB
    _ _ (convert_one A hA) (convert_one D hD')

end
end Perko.Standard
