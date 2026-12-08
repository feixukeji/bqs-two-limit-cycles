import Perko.ChartCycles

namespace Perko.EdgeCases
open Set Chart NormalForms
noncomputable section

theorem not_three_of_sides {X : Field} (P Q : Set Plane → Prop)
    (hcover : ∀ C, IsLimitCycle X C → P C ∨ Q C)
    (hp : AtMostOne fun C => IsLimitCycle X C ∧ P C)
    (hq : AtMostOne fun C => IsLimitCycle X C ∧ Q C) :
    AtMostTwo (IsLimitCycle X) := by
  intro a b c ha hb hc
  rcases hcover a ha with h₁|h₁ <;>
    rcases hcover b hb with h₂|h₂ <;>
    rcases hcover c hc with h₃|h₃
  all_goals first |
    exact Or.inl (hp a b ⟨ha,h₁⟩ ⟨hb,h₂⟩) |
    exact Or.inl (hq a b ⟨ha,h₁⟩ ⟨hb,h₂⟩) |
    exact Or.inr (Or.inl (hp a c ⟨ha,h₁⟩ ⟨hc,h₃⟩)) |
    exact Or.inr (Or.inl (hq a c ⟨ha,h₁⟩ ⟨hc,h₃⟩)) |
    exact Or.inr (Or.inr (hp b c ⟨hb,h₂⟩ ⟨hc,h₃⟩)) |
    exact Or.inr (Or.inr (hq b c ⟨hb,h₂⟩ ⟨hc,h₃⟩))

private theorem no_min_of_positive_rest {x v : ℝ → ℝ} {g β : ℝ → ℝ} {t₀ : ℝ}
    (hx : ∀ t, HasDerivAt x (v t) t)
    (hv : ∀ t, HasDerivAt v (-g (x t)+β (x t)*v t) t)
    (hm : ∀ t, x t₀ ≤ x t) (hg : 0 < g (x t₀)) : False := by
  have hloc : IsLocalMin x t₀ := Filter.Eventually.of_forall hm
  have hzero : v t₀ = 0 := (hx t₀).deriv.symm.trans hloc.deriv_eq_zero
  have hdd : HasDerivAt (-v) (g (x t₀)) t₀ := by simpa [hzero] using (hv t₀).neg
  have hn := (Geometry.derivative_pos_zero_sign (by simp [hzero] : (-v) t₀ = 0) hdd hg).1
  obtain ⟨b,hb,hvb⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hn
  change t₀ < b at hb
  have hd : t₀ < (t₀+b)/2 := by linarith
  have hcx : Continuous x := continuous_iff_continuousAt.2 fun t => (hx t).continuousAt
  obtain ⟨c,hc,hsec⟩ := exists_hasDerivAt_eq_slope x (fun t => v t) hd hcx.continuousOn (fun t _ => hx t)
  have hvneg : v c < 0 := by
    simpa using hvb (show c ∈ Ioo t₀ b from ⟨hc.1,by linarith [hc.2]⟩)
  have hnon : 0 ≤ (x ((t₀+b)/2)-x t₀)/(((t₀+b)/2)-t₀) :=
    div_nonneg (sub_nonneg.2 (hm _)) (sub_nonneg.2 hd.le)
  linarith

theorem rest_positive_no_orbit {g β : ℝ → ℝ} {C : Set Plane}
    (hG : ∀ z > 0, 0 < g z)
    (hpos : ∀ z ∈ C, 0 < z.1) : ¬ IsPeriodicOrbit (lienard g β) C := by
  rintro ⟨γ,T,hT,hper,sol,hn,rfl⟩
  let x (t : ℝ) := (γ t).1
  let v (t : ℝ) := (γ t).2
  have dx (t) : HasDerivAt x (v t) t := (sol t).fst
  have dv (t) : HasDerivAt v (-g (x t)+β (x t)*v t) t := (sol t).snd
  have hcx : Continuous x := continuous_iff_continuousAt.2 fun t => (dx t).continuousAt
  have hc := Function.Periodic.compact_of_continuous (f := x) (c := T)
    (fun t => congrArg Prod.fst (hper t)) hT.ne' hcx
  obtain ⟨_,⟨t₀,rfl⟩,hm⟩ := hc.exists_isMinOn (range_nonempty x) continuousOn_id
  exact no_min_of_positive_rest dx dv (fun t => hm (mem_range_self t))
    (hG _ (hpos _ (mem_range_self t₀)))

/-- With precisely two roots in the positive-distance coordinate, the
minimum is beyond the smaller root. For zo≤0 positivity already implies it. -/
theorem two_roots_strip {g β : ℝ → ℝ} {zo zf : ℝ} {C : Set Plane}
    (hfo : max 0 zo < zf) (hG : ∀ z > 0, g z = (z-zf)*(z-zo)/z)
    (hB : ContDiffOn ℝ 1 β (Ioi 0))
    (hpos : ∀ z ∈ C, 0 < z.1) (hC : IsPeriodicOrbit (lienard g β) C) :
    ∀ z ∈ C, max 0 zo < z.1 := by
  obtain ⟨γ,T,hT,hper,sol,⟨u,hu⟩,rfl⟩ := hC
  let x (t : ℝ) := (γ t).1
  let v (t : ℝ) := (γ t).2
  have dx (t) : HasDerivAt x (v t) t := (sol t).fst
  have dv (t) : HasDerivAt v (-g (x t)+β (x t)*v t) t := (sol t).snd
  have hcx : Continuous x := continuous_iff_continuousAt.2 fun t => (dx t).continuousAt
  have hc := Function.Periodic.compact_of_continuous (f := x) (c := T)
    (fun t => congrArg Prod.fst (hper t)) hT.ne' hcx
  obtain ⟨_,⟨t₀,rfl⟩,hm⟩ := hc.exists_isMinOn (range_nonempty x) continuousOn_id
  have hmi : ∀ t, x t₀ ≤ x t := fun t => hm (mem_range_self t)
  have hz : 0 < x t₀ := hpos _ (mem_range_self t₀)
  have hlt : zo < x t₀ := by
    by_contra! hn
    rcases hn.lt_or_eq with h | h
    · have hzf : x t₀ < zf := h.trans ((le_max_right 0 zo).trans_lt hfo)
      have hGpos : 0 < g (x t₀) := by
        rw [hG _ hz]
        exact div_pos (mul_pos_of_neg_of_neg (sub_neg.2 hzf) (sub_neg.2 h)) hz
      exact no_min_of_positive_rest dx dv hmi hGpos
    · have hloc : IsLocalMin x t₀ := Filter.Eventually.of_forall hmi
      have hv₀ : v t₀ = 0 := (dx t₀).deriv.symm.trans hloc.deriv_eq_zero
      let U : Set Plane := Ioi (0 : ℝ) ×ˢ univ
      have hU : IsOpen U := isOpen_Ioi.prod isOpen_univ
      have hb : ContDiffOn ℝ 1 (fun p : Plane => β p.1) U :=
        hB.comp contDiff_fst.contDiffOn fun _ h => h.1
      have hg₀ : ContDiffOn ℝ 1 (fun z : ℝ => (z-zf)*(z-zo)/z) (Ioi 0) :=
        ((contDiff_id.contDiffOn.sub contDiffOn_const).mul (contDiff_id.contDiffOn.sub contDiffOn_const)).div
          contDiff_id.contDiffOn (fun z hz => (show 0 < z from hz).ne')
      have hg : ContDiffOn ℝ 1 (fun p : Plane => g p.1) U :=
        (hg₀.congr (fun z hz => hG z hz)).comp contDiff_fst.contDiffOn (fun _ hp => hp.1)
      have hthe : TuriMath.BendixsonDulac.A.IsNonconstPeriodicSolIn (fun p : Plane => p.2)
          (fun p => -g p.1+β p.1*p.2) U γ :=
        ⟨sol,⟨T,hT,hper⟩,⟨u,0,hu⟩,fun t => ⟨hpos _ (mem_range_self t),trivial⟩⟩
      have hzero := TuriMath.BendixsonDulac.const_of_zero hU contDiff_snd.contDiffOn
        (hg.neg.add (hb.mul contDiff_snd.contDiffOn)) hthe (s:=t₀)
        (show v t₀ = 0 ∧ -g (x t₀)+β (x t₀)*v t₀ = 0 from
          ⟨hv₀,by rw [hG _ hz,hv₀,h]; ring⟩)
      exact hu ((hzero u).trans (hzero 0).symm)
  rintro _ ⟨t,rfl⟩
  exact max_lt (hz.trans_le (hmi t)) (hlt.trans_le (hmi t))

theorem scaled_case11_side {q b d e c S B σ zf zo : ℝ}
    (hq : 0 < q) (hs : σ = 1 ∨ σ = -1)
    (hL : b-d-q*c = -(S+B)) (hD : -q*e-d*b = S*B) (hE : d*(e+c*d) = 0)
    (hF : ∀ z > 0, G d S B σ 1 z = (z-zf)*(z-zo)/z)
    (hfo : max 0 zo < zf) :
    AtMostOne (fun C => IsLimitCycle (formIII (-q) b d e c) C ∧
      ∀ z ∈ C, 0 < σ*(z.2-d)) := by
  intro A B' hA hB
  have hσ : σ ≠ 0 := by rcases hs with rfl|rfl <;> norm_num
  let f := fun z : ℝ => (q-(σ*c)*z)/z
  let g := fun z : ℝ => (z-zf)*(z-zo)/z
  let V := {z : Plane | max 0 zo < z.1}
  have hVo : IsOpen V := (isOpen_Ioi (a := max 0 zo)).preimage continuous_fst
  have eh (z : Plane) (hz : z ∈ V) :
      lienard (G d S B σ 1) (K d e c q σ 1) z = OneRoot.damping g f z := by
    have hp : 0 < z.1 := (le_max_left _ _).trans_lt hz
    have hgain : K d e c q σ 1 z.1 = -f z.1 := by
      unfold K f
      have hE' : σ*d*(e+c*d) = 0 := by rw [mul_assoc,hE,mul_zero]
      rw [hE']
      field_simp
      ring
    simp [lienard,OneRoot.damping,g,hF z.1 hp,hgain,sub_eq_add_neg,neg_mul]
  have cyc (C : Set Plane) (hC : IsLimitCycle (formIII (-q) b d e c) C)
      (hside : ∀ z ∈ C, 0 < σ*(z.2-d)) :
      OneRoot.IsLimitCycleIn (OneRoot.damping g f) V (map e c d σ 1 '' C) := by
    have him := limitCycle_image hs zero_lt_one hL hD hside hC
    have hsm : ∀ z ∈ map e c d σ 1 '' C, 0 < z.1 := by
      rintro _ ⟨p,hp,rfl⟩
      exact div_pos (hside _ hp) zero_lt_one
    have hK : ContDiffOn ℝ 1 (K d e c q σ 1) (Ioi 0) := by
      intro z hz
      change 0 < z at hz
      unfold K
      fun_prop (disch := positivity)
    have hmem := two_roots_strip hfo hF hK hsm him.1
    exact ⟨(OneRoot.cycle_congr_on hVo eh hmem).1 him,hmem⟩
  by_cases hk : 0 < σ*c
  · apply Set.image_injective.mpr (inj hσ one_ne_zero)
    exact OneRoot.case11_normalized zf zo (σ*c) q hfo hk _ _
      (cyc A hA.1 hA.2) (cyc B' hB.1 hB.2)
  · have hA' := cyc A hA.1 hA.2
    have hz (z : ℝ) (hz : z ∈ Ioi (max 0 zo)) : 0 < z := (le_max_left _ _).trans_lt hz
    have hc1 : ContDiffOn ℝ 1 g (Ioi (max 0 zo)) :=
      ((contDiff_id.contDiffOn.sub contDiffOn_const).mul
        (contDiff_id.contDiffOn.sub contDiffOn_const)).div contDiff_id.contDiffOn
        (fun z h => (hz z h).ne')
    have hc2 : ContDiffOn ℝ 1 f (Ioi (max 0 zo)) :=
      (contDiffOn_const.sub (contDiffOn_const.mul contDiff_id.contDiffOn)).div
        contDiff_id.contDiffOn (fun z h => (hz z h).ne')
    have hpos (z : ℝ) (h : z ∈ Ioi (max 0 zo)) : 0 < f z :=
      div_pos (sub_pos.2 ((mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hk) (hz z h).le).trans_lt hq))
        (hz z h)
    exact (OneRoot.positive_damping_no_periodic isOpen_Ioi (convex_Ioi _) nonempty_Ioi
      hc1 hc2 hpos hA'.2 hA'.1.1).elim

/-- Case 11 row geometries, written directly for the positive-distance chart. -/
theorem case11_left_endpoint_force (S B z : ℝ) (hz : 0 < z) :
    G 0 S B 1 1 z = (z-B)*(z-S)/z := by unfold G; field_simp; ring

theorem case11_middle_above_force (S B z : ℝ) (hz : 0 < z) :
    G S S B 1 1 z = (z-(B-S))*(z-(-S))/z := by unfold G; field_simp; ring

theorem case11_middle_below_force (S B z : ℝ) (hz : 0 < z) :
    G S S B (-1) 1 z = (z-S)*(z-(S-B))/z := by unfold G; field_simp; ring

theorem case11_right_endpoint_force (S B z : ℝ) (hz : 0 < z) :
    G B S B (-1) 1 z = (z-B)*(z-(B-S))/z := by unfold G; field_simp; ring

private theorem positive_side_empty {q b d e c S B σ : ℝ}
    (hs : σ = 1 ∨ σ = -1)
    (hL : b-d-q*c = -(S+B)) (hD : -q*e-d*b = S*B)
    (hG : ∀ z > 0, 0 < G d S B σ 1 z) :
    AtMostOne (fun C => IsLimitCycle (formIII (-q) b d e c) C ∧
      ∀ z ∈ C, 0 < σ*(z.2-d)) := by
  intro A B' hA hB
  have him := periodic_image hs zero_lt_one hL hD hA.2 hA.1.1
  have hpos : ∀ z ∈ map e c d σ 1 '' A, 0 < z.1 := by
    rintro _ ⟨p,hp,rfl⟩
    exact div_pos (hA.2 _ hp) zero_lt_one
  exact (rest_positive_no_orbit hG hpos him).elim

theorem case11_original {q b d e c S B : ℝ} (hq : 0 < q) (hS : 0 < S) (hSB : S < B)
    (hL : b-d-q*c = -(S+B)) (hD : -q*e-d*b = S*B)
    (hd : d = 0 ∨ d = S ∨ d = B) :
    AtMostTwo (IsLimitCycle (formIII (-q) b d e c)) := by
  have eqE : q*(e+c*d) = (d-S)*(B-d) := by linear_combination -hD-d*hL
  have hE : d*(e+c*d) = 0 := by
    rcases hd with rfl|hdS|hdB
    · simp
    · subst d
      have he : e+c*S = 0 := by
        rw [sub_self,zero_mul] at eqE
        exact (mul_eq_zero.mp eqE).resolve_left hq.ne'
      rw [he,mul_zero]
    · subst d
      have he : e+c*B = 0 := by
        rw [sub_self,mul_zero] at eqE
        exact (mul_eq_zero.mp eqE).resolve_left hq.ne'
      rw [he,mul_zero]
  apply not_three_of_sides (fun C => ∀ z ∈ C, 0 < (1:ℝ)*(z.2-d))
    (fun C => ∀ z ∈ C, 0 < (-1:ℝ)*(z.2-d))
  · intro C hC
    rcases formIII_one_side hC.1 with ha | ha
    · right; intro p hp; linarith [ha p hp]
    · left; intro p hp; linarith [ha p hp]
  · rcases hd with rfl|hdS|hdB
    · exact scaled_case11_side hq (Or.inl rfl) hL hD hE
        (case11_left_endpoint_force S B) (max_lt (hS.trans hSB) hSB)
    · subst d
      exact scaled_case11_side hq (Or.inl rfl) hL hD hE
        (case11_middle_above_force S B) (max_lt (sub_pos.2 hSB) (by linarith))
    · subst d
      apply positive_side_empty (Or.inl rfl) hL hD
      intro z hz
      unfold G
      have hB := hS.trans hSB
      have h1 : 0 < B+1*1*z := by linarith
      have h2 : 0 < B+1*1*z-S := by linarith
      have h3 : 0 < B+1*1*z-B := by linarith
      exact div_pos (mul_pos (mul_pos h1 h2) h3) (by positivity)
  · rcases hd with rfl|hdS|hdB
    · apply positive_side_empty (Or.inr rfl) hL hD
      intro z hz
      unfold G
      have hB := hS.trans hSB
      have h1 : (0:ℝ)+(-1)*1*z < 0 := by linarith
      have h2 : (0:ℝ)+(-1)*1*z-S < 0 := by linarith
      have h3 : (0:ℝ)+(-1)*1*z-B < 0 := by linarith
      exact div_pos_of_neg_of_neg (mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg h1 h2) h3)
        (by have := sq_pos_of_ne_zero hz.ne'; nlinarith)
    · subst d
      exact scaled_case11_side hq (Or.inr rfl) hL hD hE
        (case11_middle_below_force S B) (max_lt hS (by linarith))
    · subst d
      exact scaled_case11_side hq (Or.inr rfl) hL hD hE
        (case11_right_endpoint_force S B) (max_lt (hS.trans hSB) (by linarith))

def reciprocate (p : Plane) : Plane := (p.1⁻¹,p.2)

def reflectedRest (g : ℝ → ℝ) (Z : ℝ) : ℝ := -(Z⁻¹)^2*g (Z⁻¹)
def reflectedGain (β : ℝ → ℝ) (Z : ℝ) : ℝ := -(Z⁻¹)^2*β (Z⁻¹)

theorem reciprocate_involutive (p : Plane) : reciprocate (reciprocate p) = p := by
  simp [reciprocate]

theorem reciprocal_periodic {g β : ℝ → ℝ} {C : Set Plane}
    (hpos : ∀ p ∈ C, 0 < p.1) (hC : IsPeriodicOrbit (lienard g β) C) :
    IsPeriodicOrbit (lienard (reflectedRest g) (reflectedGain β)) (reciprocate '' C) := by
  let F := lienard (reflectedRest g) (reflectedGain β)
  let Y := fun p : Plane => (-p.1^2) • F p
  have hY : IsPeriodicOrbit Y (reciprocate '' C) := by
    obtain ⟨γ,T,hT,hper,hsol,⟨s,hs⟩,rfl⟩ := hC
    refine ⟨reciprocate ∘ γ,T,hT,fun t => congrArg reciprocate (hper t),?_,
      ⟨s,fun h => hs (by simpa only [Function.comp_apply,reciprocate_involutive] using congrArg reciprocate h)⟩,
      Set.range_comp _ _⟩
    intro t
    have hz : (γ t).1 ≠ 0 := (hpos _ ⟨t,rfl⟩).ne'
    have hk : HasDerivAt (fun t => (γ t).1) (γ t).2 t := (hsol t).fst
    have hv : HasDerivAt (fun t => (γ t).2) (-g (γ t).1+β (γ t).1*(γ t).2) t := (hsol t).snd
    convert (hk.inv hz).prodMk hv using 1
    · rfl
    · apply Prod.ext
      · simp [Y,F,reciprocate,lienard, div_eq_mul_inv, mul_comm]
      · dsimp [Y,F,reciprocate,lienard,reflectedRest,reflectedGain]
        simp only [inv_inv]
        field_simp
        ring
  have hp (p : Plane) (hp : p ∈ reciprocate '' C) : 0 < p.1 := by
    obtain ⟨p,hp,rfl⟩ := hp
    exact inv_pos.2 (hpos p hp)
  let ρ := fun p : Plane => (-p.1^2)⁻¹
  have hneg : Continuous (fun p : Plane => -p.1^2) := by fun_prop
  have hρ : ContinuousOn ρ (reciprocate '' C) :=
    hneg.continuousOn.inv₀ (fun p hp' => neg_ne_zero.2 (pow_ne_zero _ (hp p hp').ne'))
  exact TimeChange.periodic_image hρ
    (fun p hp' => inv_ne_zero (neg_ne_zero.2 (pow_ne_zero _ (hp p hp').ne')))
    (fun p hp' => by dsimp [ρ,Y]; rw [inv_smul_smul₀ (neg_ne_zero.2 (pow_ne_zero _ (hp p hp').ne'))]) hY

theorem reciprocal_limitCycle {g β : ℝ → ℝ} {C : Set Plane}
    (hpos : ∀ p ∈ C, 0 < p.1) (hC : IsLimitCycle (lienard g β) C) :
    IsLimitCycle (lienard (reflectedRest g) (reflectedGain β)) (reciprocate '' C) := by
  obtain ⟨hC,U,hU,hCU,hIso⟩ := hC
  let V : Set Plane := {p | 0 < p.1}
  let W : Set Plane := V ∩ reciprocate ⁻¹' U
  have hVo : IsOpen V := (isOpen_Ioi (a := (0:ℝ))).preimage continuous_fst
  have hF : ContinuousOn (fun p : Plane => p.1) V := continuous_fst.continuousOn
  have hR : ContinuousOn reciprocate V :=
    (hF.inv₀ (fun p hp => (show 0 < p.1 from hp).ne')).prodMk continuous_snd.continuousOn
  refine ⟨reciprocal_periodic hpos hC,W,hR.isOpen_inter_preimage hVo hU,?_,?_⟩
  · rintro _ ⟨p,hp,rfl⟩
    exact ⟨inv_pos.2 (hpos _ hp),by
      change reciprocate (reciprocate p) ∈ U
      rw [reciprocate_involutive]
      exact hCU hp⟩
  · intro D hD hDW
    have hD' := reciprocal_periodic (fun p hp => (hDW hp).1) hD
    have hD'' : IsPeriodicOrbit (lienard g β) (reciprocate '' D) := by
      apply Chart.orbit_congr_on _ hD'
      rintro p ⟨z,hz,rfl⟩
      have hn : (reciprocate z).1 ≠ 0 := (inv_pos.2 (show 0 < z.1 from (hDW hz).1)).ne'
      unfold lienard reflectedRest reflectedGain
      simp only [inv_inv]
      field_simp
    have hsub : reciprocate '' D ⊆ U := by
      rintro _ ⟨z,hz,rfl⟩
      exact (hDW hz).2
    have h := hIso _ hD'' hsub
    rw [← h, ← Set.image_comp]
    have he : reciprocate ∘ reciprocate = id := funext reciprocate_involutive
    rw [he,Set.image_id]

private theorem one_sided_crossing_no_hit {f : ℝ → ℝ} {T : ℝ}
    (hT : 0 < T) (hper : Function.Periodic f T) (hf : Continuous f)
    (hcross : (∀ t, f t = 0 → ∃ a < 0, HasDerivAt f a t) ∨
      (∀ t, f t = 0 → ∃ a > 0, HasDerivAt f a t)) :
    ∀ t, f t ≠ 0 := by
  intro t ht
  have ht' : f (t+T) = 0 := (hper t).trans ht
  have hlt : t < t+T := by linarith
  rcases hcross with hn|hp
  · exact HalfOrbits.strictDowncross_no_two (I := univ) inferInstance hf.continuousOn
      (fun u _ hu => hn u hu) (mem_univ t) (mem_univ _) hlt ht ht'
  · apply HalfOrbits.strictDowncross_no_two (I := univ) (Q := -f) inferInstance hf.neg.continuousOn
      (fun u _ hu => ?_) (mem_univ t) (mem_univ _) hlt
      (by simpa using ht) (by simpa using ht')
    obtain ⟨a,ha,had⟩ := hp u (by simpa using hu)
    exact ⟨-a,neg_neg_of_pos ha,had.neg⟩

/-- The non-horizontal saddle eigenline and then the horizontal saddle
height are each avoided. This proof uses same-direction crossings of
periodic scalar observables and does not require an index theorem. -/
theorem saddle_height_cover {q b d e c S B : ℝ} (hq : 0 < q) (hS : 0 < S)
    (hSB : S < B) (hc : |c| < 2) (hdS : d ≠ S)
    (hL : b-d-q*c = -(S+B)) (hD : -q*e-d*b = S*B)
    {C : Set Plane} (hC : IsPeriodicOrbit (formIII (-q) b d e c) C) :
    (∀ p ∈ C, p.2 < S) ∨ (∀ p ∈ C, S < p.2) := by
  let F := formIII (-q) b d e c
  let xS := S*(b+S)/q
  let a := d-S
  let k := -xS+e+2*c*S
  let j := b+2*S
  have haz : a ≠ 0 := sub_ne_zero.2 hdS
  have hEq : F (xS,S) = 0 := by
    apply (formIII_equilibrium_iff q b d e c hq.ne' _).2
    exact ⟨rfl, by rw [hL,hD]; ring⟩
  have hraw : q*xS = S*(b+S) := by dsimp [xS]; field_simp
  have hadd : q*k+a*j = S*(B-S) := by
    dsimp [k,a,j]
    linear_combination -hraw-hD-2*S*hL
  have hδ : 0 < (q+k)^2+4*a*j := by
    nlinarith [sq_nonneg (q-k),mul_pos hS (sub_pos.2 hSB)]
  let t := Real.sqrt ((q+k)^2+4*a*j)
  have ht : t^2 = (q+k)^2+4*a*j := Real.sq_sqrt hδ.le
  let m := (-(q+k)+t)/(2*a)
  have hroot : a*m^2+(q+k)*m-j = 0 := by
    dsimp [m]
    field_simp
    nlinarith [congrArg (fun x : ℝ => a*x) ht]
  have hcn : -2 < c ∧ c < 2 := abs_lt.1 hc
  have hcp : c^2 < 4 := by nlinarith [mul_pos (show 0 < 2-c by linarith) (show 0 < 2+c by linarith)]
  have hκ : 0 < 1+m^2-m*c := by nlinarith [sq_nonneg (m-c/2)]
  have hF : ContDiff ℝ 1 F := by unfold F formIII; fun_prop
  have hnz := TimeChange.periodic_avoids_zero hF hC
  obtain ⟨γ,T,hT,hper,hsol,hn,rfl⟩ := hC
  let x (t : ℝ) := (γ t).1-xS
  let y (t : ℝ) := (γ t).2-S
  let L (t : ℝ) := x t-m*y t
  have hpEq (p : Plane) : F p =
      (-q*(p.1-xS)+j*(p.2-S)+(p.2-S)^2,
        a*(p.1-xS)+k*(p.2-S)-(p.1-xS)*(p.2-S)+c*(p.2-S)^2) := by
    have hxEq := congrArg Prod.fst hEq
    have hyEq := congrArg Prod.snd hEq
    apply Prod.ext
    · dsimp [F,formIII,j] at hxEq ⊢
      linear_combination hxEq
    · dsimp [F,formIII,a,k] at hyEq ⊢
      linear_combination hyEq
  have dx (t : ℝ) : HasDerivAt x (-q*x t+j*y t+(y t)^2) t := by
    have h : HasDerivAt (fun t => (γ t).1) (F (γ t)).1 t := (hsol t).fst
    rw [hpEq] at h
    exact h.sub_const _
  have dy (t : ℝ) : HasDerivAt y (a*x t+k*y t-x t*y t+c*(y t)^2) t := by
    have h : HasDerivAt (fun t => (γ t).2) (F (γ t)).2 t := (hsol t).snd
    rw [hpEq] at h
    exact h.sub_const _
  have hcy : Continuous y := continuous_iff_continuousAt.2 fun t => (dy t).continuousAt
  have hcL : Continuous L := (continuous_iff_continuousAt.2 fun t => (dx t).continuousAt).sub
    (continuous_const.mul hcy)
  have hlper : Function.Periodic L T := fun t => by dsimp [L,x,y]; rw [hper]
  have hyper : Function.Periodic y T := fun t => by dsimp [y]; rw [hper]
  have hLcross (u : ℝ) (hu : L u = 0) : ∃ r > 0, HasDerivAt L r u := by
    have hmx : x u = m*y u := sub_eq_zero.1 hu
    have hy : y u ≠ 0 := by
      intro hy
      have hx : x u = 0 := by rw [hmx,hy,mul_zero]
      have he : γ u = (xS,S) := Prod.ext (sub_eq_zero.1 hx) (sub_eq_zero.1 hy)
      exact hnz _ ⟨u,rfl⟩ (by rw [he,hEq])
    refine ⟨(1+m^2-m*c)*(y u)^2,mul_pos hκ (sq_pos_of_ne_zero hy),?_⟩
    have h := (dx u).sub ((dy u).const_mul m)
    convert h using 1
    rw [hmx]
    linear_combination y u*hroot
  have hLno := one_sided_crossing_no_hit hT hlper hcL (Or.inr hLcross)
  have split (f : ℝ → ℝ) (hf : Continuous f) (hn : ∀ t, f t ≠ 0) :
      (∀ t, f t < 0) ∨ (∀ t, 0 < f t) := by
    rcases lt_or_gt_of_ne (hn 0) with h|h
    · left
      intro t
      by_contra! ht
      obtain ⟨s,hs⟩ := intermediate_value_univ₂ hf continuous_const
        (a := 0) (b := t) h.le ht
      exact hn s hs
    · right
      intro t
      by_contra! ht
      obtain ⟨s,hs⟩ := intermediate_value_univ₂ hf continuous_const
        (a := t) (b := 0) ht h.le
      exact hn s hs
  have hsign (u : ℝ) (hu : y u = 0) :
      HasDerivAt y (a*L u) u := by
    have h := dy u
    rw [hu,mul_zero,mul_zero,zero_pow (by norm_num),mul_zero,add_zero,sub_zero,add_zero] at h
    have hx : L u = x u := by simp [L,hu]
    rwa [hx]
  have hycross : (∀ u, y u = 0 → ∃ r < 0, HasDerivAt y r u) ∨
      (∀ u, y u = 0 → ∃ r > 0, HasDerivAt y r u) := by
    rcases split L hcL hLno with hn|hp
    · rcases lt_or_gt_of_ne haz with ha|ha
      · exact Or.inr fun u hu => ⟨_,mul_pos_of_neg_of_neg ha (hn u),hsign u hu⟩
      · exact Or.inl fun u hu => ⟨_,mul_neg_of_pos_of_neg ha (hn u),hsign u hu⟩
    · rcases lt_or_gt_of_ne haz with ha|ha
      · exact Or.inl fun u hu => ⟨_,mul_neg_of_neg_of_pos ha (hp u),hsign u hu⟩
      · exact Or.inr fun u hu => ⟨_,mul_pos ha (hp u),hsign u hu⟩
  have hyno := one_sided_crossing_no_hit hT hyper hcy hycross
  rcases split y hcy hyno with h|h
  · left
    rintro _ ⟨u,rfl⟩
    exact sub_neg.1 (h u)
  · right
    rintro _ ⟨u,rfl⟩
    exact sub_pos.1 (h u)

theorem case12_above_empty {q b d e c S B : ℝ} (hS : 0 < S) (hSB : S < B)
    (hd : B < d) (hL : b-d-q*c = -(S+B)) (hD : -q*e-d*b = S*B)
    {C : Set Plane} (hside : ∀ p ∈ C, d < p.2) :
    ¬ IsPeriodicOrbit (formIII (-q) b d e c) C := by
  intro hC
  have h := periodic_image (σ := 1) (h := 1) (Or.inl rfl) zero_lt_one hL hD
    (fun p hp => by linarith [hside p hp]) hC
  apply rest_positive_no_orbit _ _ h
  · intro z hz
    unfold G
    have h1 : 0 < d+1*1*z := by linarith
    have h2 : 0 < d+1*1*z-S := by linarith
    have h3 : 0 < d+1*1*z-B := by linarith
    exact div_pos (mul_pos (mul_pos h1 h2) h3) (by positivity)
  · rintro p ⟨x,hx,rfl⟩
    exact div_pos (by linarith [hside x hx]) zero_lt_one

private theorem case12_force (d S B z : ℝ) (hz : 0 < z) :
    G d S B (-1) 1 z = (z-d)*(z-(d-S))*(z-(d-B))/z^2 := by
  unfold G
  field_simp
  ring

private theorem case12_gain_neg {q d e c S B : ℝ} (hq : 0 < q) (hS : 0 < S)
    (hSB : S < B) (hd : B < d) (hE : q*(e+c*d) = (d-S)*(B-d)) :
    d*(e+c*d) < 0 := by
  have hqE : q*(e+c*d) < 0 := hE ▸
    mul_neg_of_pos_of_neg (sub_pos.2 (hSB.trans hd)) (sub_neg.2 hd)
  exact mul_neg_of_pos_of_neg (hS.trans (hSB.trans hd))
    (neg_of_mul_neg_right hqE hq.le)

/-- Case 12: given the two-strip cover at the saddle height, the original
system has at most two limit cycles. Every chart and cycle count in the
two open strips is derived below, including the reciprocal inner chart. -/
theorem case12_original_aboveB {q b d e c S B : ℝ} (hq : 0 < q) (hS : 0 < S) (hSB : S < B)
    (hd : B < d) (hL : b-d-q*c = -(S+B)) (hD : -q*e-d*b = S*B)
    (hcover : ∀ C, IsPeriodicOrbit (formIII (-q) b d e c) C →
      (∀ p ∈ C, p.2 < S) ∨ (∀ p ∈ C, S < p.2)) :
    AtMostTwo (IsLimitCycle (formIII (-q) b d e c)) := by
  have hE : q*(e+c*d) = (d-S)*(B-d) := by linear_combination -hD-d*hL
  have hA : d*(e+c*d) < 0 := case12_gain_neg hq hS hSB hd hE
  have hbel (C : Set Plane) (hC : IsPeriodicOrbit (formIII (-q) b d e c) C) :
      ∀ p ∈ C, p.2 < d := by
    rcases formIII_one_side hC with h | h
    · exact h
    · exact (case12_above_empty hS hSB hd hL hD h hC).elim
  let a := d-S
  let b₀ := d-B
  let M := map e c d (-1) 1
  let g := G d S B (-1) 1
  let K₀ := K d e c q (-1) 1
  have ha : 0 < a := sub_pos.2 (hSB.trans hd)
  have hb₀ : 0 < b₀ := sub_pos.2 hd
  have hba : b₀ < a := by dsimp [b₀,a]; linarith
  have had : a < d := by dsimp [a]; linarith
  have hinj : Function.Injective M := inj (by norm_num) one_ne_zero
  have chart (C : Set Plane) (hC : IsLimitCycle (formIII (-q) b d e c) C) :
      IsLimitCycle (lienard g K₀) (M '' C) ∧ ∀ z ∈ M '' C, 0 < z.1 := by
    have hside : ∀ z ∈ C, 0 < (-1:ℝ)*(z.2-d) := fun z hz => by linarith [hbel C hC.1 z hz]
    exact ⟨limitCycle_image (Or.inr rfl) zero_lt_one hL hD hside hC, by
      rintro _ ⟨z,hz,rfl⟩
      exact div_pos (hside z hz) zero_lt_one⟩
  by_cases hc : 0 ≤ c
  · intro A _ _ hA' _ _
    obtain ⟨hKc,hpc⟩ := chart A hA'
    have hgo : ContDiffOn ℝ 1 g (Ioi 0) := by
      have hh : ContDiffOn ℝ 1 (fun z : ℝ => (z-d)*(z-(d-S))*(z-(d-B))/z^2) (Ioi 0) := by
        intro z hz
        change 0 < z at hz
        fun_prop (disch := positivity)
      exact hh.congr (fun z hz => case12_force d S B z hz)
    have hk₀ : ContDiffOn ℝ 1 K₀ (Ioi 0) := by
      intro z hz
      change 0 < z at hz
      change ContDiffWithinAt ℝ 1 (K d e c q (-1) 1) (Ioi 0) z
      unfold K
      fun_prop (disch := positivity)
    have hneg (z : ℝ) (hz : z ∈ Ioi 0) : K₀ z < 0 := by
      change 0 < z at hz
      dsimp [K₀,K]
      have h₁ := div_pos hq hz
      have h₂ := div_neg_of_neg_of_pos hA (sq_pos_of_pos hz)
      simp only [one_mul,one_pow,neg_mul,neg_div,sub_neg_eq_add]
      linarith
    exact (lemma3_1 (g := g) (β := K₀) (J := fun _ => 0) isOpen_Ioi (convex_Ioi 0)
      nonempty_Ioi hgo hk₀ contDiffOn_const (fun p => K₀ p.1) (by simp)
      (Or.inr fun p hp => (hneg _ hp).le)
      (fun V _ hV hVI => by obtain ⟨p,hp⟩ := hV; exact ⟨p,hp,(hneg _ (hVI p hp)).ne⟩)
      hpc hKc.1).elim
  · let k := -c
    have hk : 0 < k := neg_pos.2 (lt_of_not_ge hc)
    obtain ⟨ν,ξ,hν,hξ,hF⟩ := OneRoot.case12_gain_roots k q _ hk hq hA
    have hgain (z : ℝ) (hz : 0 < z) : K₀ z = k*(z+ν)*(z-ξ)/z^2 := by
      rw [← hF z]
      dsimp [K₀,K,k]
      field_simp
      ring
    apply not_three_of_sides (fun C => ∀ p ∈ C, p.2 < S) (fun C => ∀ p ∈ C, S < p.2)
      (fun C hC => hcover C hC.1)
    · intro C D hC hD'
      have hopen : IsOpen {p : Plane | a < p.1} := (isOpen_Ioi (a := a)).preimage continuous_fst
      have eq (p : Plane) (hp : p ∈ {p : Plane | a < p.1}) :
          lienard g K₀ p = OneRoot.damping (fun z => (z-d)*(z-a)*(z-b₀)/z^2)
            (fun z => -(k*(z+ν)*(z-ξ)/z^2)) p := by
        have hh : 0 < p.1 := ha.trans hp
        simp [g,lienard,OneRoot.damping,case12_force d S B p.1 hh,hgain _ hh,a,b₀]
      have transfer (C : Set Plane) (hC' : IsLimitCycle (formIII (-q) b d e c) C ∧ ∀ p ∈ C, p.2 < S) :
          OneRoot.IsLimitCycleIn (OneRoot.damping (fun z => (z-d)*(z-a)*(z-b₀)/z^2)
            (fun z => -(k*(z+ν)*(z-ξ)/z^2))) {p : Plane | a < p.1} (M '' C) := by
        have hh := (chart C hC'.1).1
        have hc' : M '' C ⊆ {p : Plane | a < p.1} := by
          rintro _ ⟨p,hp,rfl⟩
          have hh : p.2 < S := hC'.2 _ hp
          change a < (-1)*(p.2-d)/1
          dsimp [a]
          linarith
        exact ⟨(OneRoot.cycle_congr_on hopen eq hc').1 hh,hc'⟩
      exact Set.image_injective.mpr hinj (OneRoot.case12_outer_normalized d a b₀ k ν ξ ha had hba hk hν _ _
        (transfer C hC) (transfer D hD'))
    · intro C D hC hD'
      have hopen : IsOpen {p : Plane | 1/a < p.1} := (isOpen_Ioi (a := 1/a)).preimage continuous_fst
      have eq (p : Plane) (hp : p ∈ {p : Plane | 1/a < p.1}) :
          lienard (reflectedRest g) (reflectedGain K₀) p = OneRoot.damping
            (fun Z => -((1/Z-d)*(1/Z-a)*(1/Z-b₀))) (fun Z => k*(1/Z+ν)*(1/Z-ξ)) p := by
        have hh : 0 < p.1 := (one_div_pos.2 ha).trans hp
        have hi : 0 < p.1⁻¹ := inv_pos.2 hh
        unfold lienard reflectedRest reflectedGain OneRoot.damping g
        rw [case12_force d S B _ hi,hgain _ hi]
        apply Prod.ext
        · rfl
        · dsimp [a,b₀]
          field_simp
          ring
      have transfer (C : Set Plane) (hC' : IsLimitCycle (formIII (-q) b d e c) C ∧ ∀ p ∈ C, S < p.2) :
          OneRoot.IsLimitCycleIn (OneRoot.damping (fun Z => -((1/Z-d)*(1/Z-a)*(1/Z-b₀)))
            (fun Z => k*(1/Z+ν)*(1/Z-ξ))) {p : Plane | 1/a < p.1} (reciprocate '' (M '' C)) := by
        obtain ⟨hh,hpos⟩ := chart C hC'.1
        have hc' : reciprocate '' (M '' C) ⊆ {p : Plane | 1/a < p.1} := by
          rintro _ ⟨z,hz,rfl⟩
          obtain ⟨p,hp,rfl⟩ := hz
          have h1 := hpos _ (mem_image_of_mem M hp)
          have h2 : (M p).1 < a := by
            have hb : S < p.2 := hC'.2 _ hp
            change (-1)*(p.2-d)/1 < a
            dsimp [a]
            linarith
          change 1/a < (M p).1⁻¹
          rw [← one_div]
          exact one_div_lt_one_div_of_lt h1 h2
        exact ⟨(OneRoot.cycle_congr_on hopen eq hc').1 (reciprocal_limitCycle hpos hh),hc'⟩
      exact Set.image_injective.mpr hinj
        (Set.image_injective.mpr (Function.Involutive.injective reciprocate_involutive)
          (OneRoot.case12_inner_reflected d a b₀ k ν ξ hb₀ hba had hk hν hξ _ _ (transfer C hC) (transfer D hD')))

private noncomputable def flipY : Plane ≃L[ℝ] Plane :=
  (ContinuousLinearEquiv.refl ℝ ℝ).prodCongr (ContinuousLinearEquiv.neg ℝ)

/-- The reflection used to reduce the other exterior component d<0 to d>B. -/
noncomputable def reflect_formIII {q b d e c S B : ℝ} (hq : 0 < q)
    (hL : b-d-q*c = -(S+B)) (hD : -q*e-d*b = S*B) :
    AffineTime (formIII (-q) b d e c)
      (formIII (-q) (-b-2*B) (B-d) (e+2*c*B-B*(b+B)/q) (-c)) where
  A := flipY
  b := (-B*(b+B)/q,B)
  r := 1
  hr := zero_lt_one
  fieldEq z := by
    apply Prod.ext
    · simp [flipY,formIII]
      field_simp
      ring
    · simp [flipY,formIII]
      have heq : q*e + q*c*B + (d-B)*(b+B) = 0 := by
        linear_combination -hD-B*hL
      field_simp
      linear_combination -B*heq

theorem case12_original_below0 {q b d e c S B : ℝ} (hq : 0 < q) (hS : 0 < S) (hSB : S < B)
    (hd : d < 0) (hL : b-d-q*c = -(S+B)) (hD : -q*e-d*b = S*B)
    (hcover : ∀ C, IsPeriodicOrbit (formIII (-q) b d e c) C →
      (∀ p ∈ C, p.2 < S) ∨ (∀ p ∈ C, S < p.2)) :
    AtMostTwo (IsLimitCycle (formIII (-q) b d e c)) := by
  let R := reflect_formIII hq hL hD
  have hL' : (-b-2*B)-(B-d)-q*(-c) = -((B-S)+B) := by linear_combination -hL
  have hD' : -q*(e+2*c*B-B*(b+B)/q) - (B-d)*(-b-2*B) = (B-S)*B := by
    field_simp
    linear_combination hD + 2*B*hL
  apply R.count_le_two
  apply case12_original_aboveB hq (sub_pos.2 hSB) (show B-S < B by linarith)
    (show B < B-d by linarith) hL' hD'
  intro C hC
  have hI := R.symm.periodic_image hC
  rcases hcover _ hI with ht|ht
  · right
    intro p hp
    have hh := ht (R.symm.coordinates p) (mem_image_of_mem R.symm.coordinates hp)
    have he := R.symm_coordinates p
    have hrr := R.coordinates.apply_symm_apply p
    have hy := congrArg Prod.snd hrr
    change -(R.coordinates.symm p).2+B = p.2 at hy
    rw [he] at hh
    linarith
  · left
    intro p hp
    have hh := ht (R.symm.coordinates p) (mem_image_of_mem R.symm.coordinates hp)
    have he := R.symm_coordinates p
    have hrr := R.coordinates.apply_symm_apply p
    have hy := congrArg Prod.snd hrr
    change -(R.coordinates.symm p).2+B = p.2 at hy
    rw [he] at hh
    linarith

theorem case12_original {q b d e c S B : ℝ} (hq : 0 < q) (hS : 0 < S) (hSB : S < B)
    (hc : |c| < 2) (hd : d < 0 ∨ B < d)
    (hL : b-d-q*c = -(S+B)) (hD : -q*e-d*b = S*B) :
    AtMostTwo (IsLimitCycle (formIII (-q) b d e c)) := by
  have hdS : d ≠ S := by rcases hd with hd|hd <;> linarith
  have hcover (C : Set Plane) (hC : IsPeriodicOrbit (formIII (-q) b d e c) C) :=
    saddle_height_cover hq hS hSB hc hdS hL hD hC
  rcases hd with hd|hd
  · exact case12_original_below0 hq hS hSB hd hL hD hcover
  · exact case12_original_aboveB hq hS hSB hd hL hD hcover

end
end Perko.EdgeCases
