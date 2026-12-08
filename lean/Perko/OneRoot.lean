import Perko.NormalForms
import Perko.Dulac
import Perko.ZhangRECount

namespace Perko.OneRoot

open Set

def strip (a b : ℝ) : Set Plane := {z | a < z.1 ∧ z.1 < b}

def IsLimitCycleIn (X : Field) (V C : Set Plane) : Prop := IsLimitCycle X C ∧ C ⊆ V

def damping (g f : ℝ → ℝ) : Field := fun z => (z.2, -g z.1-f z.1*z.2)

noncomputable def primitive (f : ℝ → ℝ) (x : ℝ) : ℝ := ∫ t in 0..x, f t

noncomputable def zhaoField (g f : ℝ → ℝ) : Field := fun z => (z.2-primitive f z.1, -g z.1)

theorem periodic_congr_on {X Y : Field} {V C : Set Plane}
    (hXY : ∀ z ∈ V, X z = Y z) (hCV : C ⊆ V) :
    IsPeriodicOrbit X C ↔ IsPeriodicOrbit Y C := by
  suffices h : ∀ (X Y : Field), (∀ z ∈ V, X z = Y z) →
      IsPeriodicOrbit X C → IsPeriodicOrbit Y C by
    exact ⟨h _ _ hXY, h _ _ (fun z hz => (hXY z hz).symm)⟩
  intro X Y hXY hC
  obtain ⟨γ,T,hT,hper,hγ,hne,rfl⟩ := hC
  refine ⟨γ,T,hT,hper,?_,hne,rfl⟩
  intro t
  rw [← hXY _ (hCV ⟨t,rfl⟩)]
  exact hγ t

theorem cycle_congr_on {X Y : Field} {V C : Set Plane}
    (hV : IsOpen V) (hXY : ∀ z ∈ V, X z = Y z) (hCV : C ⊆ V) :
    IsLimitCycle X C ↔ IsLimitCycle Y C := by
  suffices h : ∀ (X Y : Field), (∀ z ∈ V, X z = Y z) → IsLimitCycle X C →
      IsLimitCycle Y C by
    exact ⟨h _ _ hXY, h _ _ (fun z hz => (hXY z hz).symm)⟩
  intro X Y heq hC
  obtain ⟨hC,U,hU,hCU,hiso⟩ := hC
  refine ⟨(periodic_congr_on heq hCV).1 hC,U∩V,hU.inter hV,
    fun z hz => ⟨hCU hz,hCV hz⟩,?_⟩
  intro D hd hdU
  exact hiso _ ((periodic_congr_on heq (fun z hz => (hdU hz).2)).2 hd)
    (fun z hz => (hdU hz).1)

theorem cycle_image_iff {X Y : Field} (e : Plane ≃ₜ Plane)
    (hp : ∀ C, IsPeriodicOrbit Y (e '' C) ↔ IsPeriodicOrbit X C) (C : Set Plane) :
    IsLimitCycle Y (e '' C) ↔ IsLimitCycle X C := by
  have hrev (D : Set Plane) : e '' (e.symm '' D) = D := by
    rw [← Set.image_comp]
    simp
  constructor
  · rintro ⟨hc,U,hU,hCU,hi⟩
    refine ⟨(hp C).1 hc,e ⁻¹' U,e.continuous.isOpen_preimage U hU,
      fun z hz => hCU ⟨z,hz,rfl⟩,?_⟩
    intro D hD hDU
    apply Set.image_injective.mpr e.injective
    exact hi _ ((hp D).2 hD) (by rintro _ ⟨x,hx,rfl⟩; exact hDU hx)
  · rintro ⟨hc,U,hU,hCU,hi⟩
    refine ⟨(hp C).2 hc,e '' U,e.isOpenMap U hU,Set.image_mono hCU,?_⟩
    intro D hD hDU
    have hD' : IsPeriodicOrbit X (e.symm '' D) := by
      apply (hp _).1
      rwa [hrev]
    have hs : e.symm '' D ⊆ U := by
      rintro _ ⟨z,hz,rfl⟩
      obtain ⟨x,hx,he⟩ := hDU hz
      simpa [← he] using hx
    rw [← hrev D, hi _ hD' hs]

theorem primitive_deriv {f : ℝ → ℝ} (hf : Continuous f) (x : ℝ) :
    HasDerivAt (primitive f) (f x) x :=
  intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable _ _)
    hf.aestronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt

noncomputable def shear (f : ℝ → ℝ) (hf : Continuous f) : Plane ≃ₜ Plane where
  toFun z := (z.1,z.2+primitive f z.1)
  invFun z := (z.1,z.2-primitive f z.1)
  left_inv z := by simp
  right_inv z := by simp
  continuous_toFun := by
    have hc : Continuous (primitive f) := continuous_iff_continuousAt.2
      fun x => (primitive_deriv hf x).continuousAt
    exact continuous_fst.prodMk (continuous_snd.add (hc.comp continuous_fst))
  continuous_invFun := by
    have hc : Continuous (primitive f) := continuous_iff_continuousAt.2
      fun x => (primitive_deriv hf x).continuousAt
    exact continuous_fst.prodMk (continuous_snd.sub (hc.comp continuous_fst))

theorem shear_periodic {g f : ℝ → ℝ} (hf : Continuous f) (C : Set Plane) :
    IsPeriodicOrbit (zhaoField g f) (shear f hf '' C) ↔ IsPeriodicOrbit (damping g f) C := by
  let e := shear f hf
  constructor
  · rintro ⟨γ,T,hT,hper,hγ,⟨s,hs⟩,hC⟩
    refine ⟨e.symm ∘ γ,T,hT,fun t => congrArg e.symm (hper t),?_,
      ⟨s,fun h => hs (e.symm.injective h)⟩,?_⟩
    · intro t
      have hx : HasDerivAt (fun t => (γ t).1) ((zhaoField g f (γ t)).1) t := by
        simpa using (hγ t).hasFDerivAt.fst.hasDerivAt
      have hy : HasDerivAt (fun t => (γ t).2) ((zhaoField g f (γ t)).2) t := by
        simpa using (hγ t).hasFDerivAt.snd.hasDerivAt
      have hφ := (primitive_deriv hf (γ t).1).comp t hx
      convert hx.prodMk (hy.sub hφ) using 1
      · rfl
      · rfl
    · rw [Set.range_comp,hC,← Set.image_comp]
      simp [e]
  · rintro ⟨γ,T,hT,hper,hγ,⟨s,hs⟩,rfl⟩
    refine ⟨e ∘ γ,T,hT,fun t => congrArg e (hper t),?_,⟨s,fun h => hs (e.injective h)⟩,
      Set.range_comp e γ⟩
    intro t
    have hx : HasDerivAt (fun t => (γ t).1) ((damping g f (γ t)).1) t := by
      simpa using (hγ t).hasFDerivAt.fst.hasDerivAt
    have hy : HasDerivAt (fun t => (γ t).2) ((damping g f (γ t)).2) t := by
      simpa using (hγ t).hasFDerivAt.snd.hasDerivAt
    have hφ := (primitive_deriv hf (γ t).1).comp t hx
    convert hx.prodMk (hy.add hφ) using 1
    · rfl
    · apply Prod.ext
      · change (γ t).2+primitive f (γ t).1-primitive f (γ t).1 = (γ t).2
        ring
      · change -g (γ t).1 =
          -g (γ t).1-f (γ t).1*(γ t).2+f (γ t).1*(γ t).2
        ring

theorem strict_root_below_focus
    {z C W : ℝ → ℝ} (l zₘ ζ zf x₀ : ℝ)
    (hl : l < x₀) (h₀ : x₀ < 0) (hζ : ζ < zf)
    (hz : ContDiffOn ℝ 1 z (Ioi l)) (hz' : ∀ x > l, 0 < deriv z x)
    (hmono : StrictMonoOn z (Ioi l)) (h₀z : z x₀ = ζ) (hfz : z 0 = zf)
    (hdom : ∀ x > l, zₘ < z x)
    (hC : ContDiffOn ℝ 1 C (Ioi zₘ)) (hCp : ∀ x > zₘ, 0 < C x)
    (hW : ContDiffOn ℝ 1 W (Ioi zₘ)) (hWp : ∀ x > zₘ, 0 < W x)
    (hWd : ∀ x > zₘ, 0 < deriv W x) :
    AtMostOne (IsLimitCycleIn
      (damping (fun x => C (z x)*W (z x)*(z x-zf)) (fun x => C (z x)*(z x-ζ)))
      {w | l < w.1}) := by
  let g := fun x => C (z x)*W (z x)*(z x-zf)
  let f := fun x => C (z x)*(z x-ζ)
  have hmaps : MapsTo z (Ioi l) (Ioi zₘ) := fun x hx => hdom x hx
  have hCC := hC.comp hz hmaps
  have hWW := hW.comp hz hmaps
  have hg : ContDiffOn ℝ 1 g (Ioi l) := (hCC.mul hWW).mul (hz.sub contDiffOn_const)
  have hf : ContDiffOn ℝ 1 f (Ioi l) := hCC.mul (hz.sub contDiffOn_const)
  have hl0 : l < 0 := hl.trans h₀
  have hgs (x : ℝ) (hx : l < x) (hn : x ≠ 0) : 0 < x*g x := by
    rcases lt_or_gt_of_ne hn with hn | hp
    · have hnx : z x < zf := hfz ▸ hmono hx hl0 hn
      exact mul_pos_of_neg_of_neg hn
        (mul_neg_of_pos_of_neg (mul_pos (hCp _ (hdom _ hx)) (hWp _ (hdom _ hx))) (sub_neg.2 hnx))
    · have hpx : zf < z x := hfz ▸ hmono hl0 hx hp
      exact mul_pos hp
        (mul_pos (mul_pos (hCp _ (hdom _ hx)) (hWp _ (hdom _ hx))) (sub_pos.2 hpx))
  have hfs (x : ℝ) (hx : l < x) (hn : x ≠ x₀) : 0 < (x-x₀)*f x := by
    rcases lt_or_gt_of_ne hn with hn | hp
    · have hnx : z x < ζ := h₀z ▸ hmono hx hl hn
      exact mul_pos_of_neg_of_neg (sub_neg.2 hn)
        (mul_neg_of_pos_of_neg (hCp _ (hdom _ hx)) (sub_neg.2 hnx))
    · have hpx : ζ < z x := h₀z ▸ hmono hl hx hp
      exact mul_pos (sub_pos.2 hp) (mul_pos (hCp _ (hdom _ hx)) (sub_pos.2 hpx))
  have hder (x : ℝ) (hx : l < x)
      (hs : z x < ζ ∨ zf < z x) : 0 < deriv (fun x => g x/f x) x := by
    let Q := fun t : ℝ => (t-zf)/(t-ζ)
    have hd : z x ≠ ζ := hs.elim (fun h => h.ne) (fun h => (hζ.trans h).ne')
    have hQ : 0 < Q (z x) := by
      rcases hs with h | h
      · exact div_pos_of_neg_of_neg (sub_neg.2 (h.trans hζ)) (sub_neg.2 h)
      · exact div_pos (sub_pos.2 h) (sub_pos.2 (hζ.trans h))
    have hdeq : (fun x => g x/f x) =ᶠ[nhds x] (fun x => W (z x)*Q (z x)) := by
      apply (isOpen_Ioi.eventually_mem (show x ∈ Ioi l from hx)).mono
      intro y hy
      have hh := (hCp _ (hdom _ hy)).ne'
      dsimp [g,f,Q]
      rw [mul_assoc, mul_div_mul_left _ _ hh, mul_div_assoc]
    rw [hdeq.deriv_eq]
    have hzD := ((hz.contDiffAt (isOpen_Ioi.mem_nhds hx)).differentiableAt (by decide)).hasDerivAt
    have hwD := ((hW.contDiffAt (isOpen_Ioi.mem_nhds (hdom _ hx))).differentiableAt (by decide)).hasDerivAt
    have hwz := hwD.comp x hzD
    have hql : HasDerivAt Q ((zf-ζ)/(z x-ζ)^2) (z x) := by
      have hh := ((hasDerivAt_id (z x)).sub_const zf).div
        ((hasDerivAt_id (z x)).sub_const ζ) (sub_ne_zero.2 hd)
      convert hh using 1
      · rfl
      · simp only [id_eq,one_mul,mul_one]
        ring
    have hqz := hql.comp x hzD
    have hmd : HasDerivAt (fun t => W (z t)*Q (z t))
        ((deriv W (z x)*deriv z x)*Q (z x) + W (z x)*((zf-ζ)/(z x-ζ)^2*deriv z x)) x := hwz.mul hqz
    rw [hmd.deriv]
    exact add_pos (mul_pos (mul_pos (hWd _ (hdom _ hx)) (hz' _ hx)) hQ)
      (mul_pos (hWp _ (hdom _ hx)) (mul_pos (div_pos (sub_pos.2 hζ)
        (sq_pos_of_ne_zero (sub_ne_zero.2 hd))) (hz' _ hx)))
  have hg0 : g 0=0 := by simp [g,hfz]
  have hRatio : ∀ x ∈ Ioo l x₀ ∪ Ioi (0:ℝ), 0 < deriv (fun x => g x/f x) x := by
    intro x hx
    rcases hx with hx|hx
    · exact hder x hx.1 (Or.inl (h₀z ▸ hmono hx.1 hl hx.2))
    · exact hder x (hl0.trans hx) (Or.inr (hfz ▸ hmono hl0 (hl0.trans hx) hx))
  have hU := ZhangRE.atMostOne_of_ratio_signs hl h₀ hg hf hg0 hgs hfs
    (by simp [f,h₀z]) hRatio
  intro A B hA hB
  exact hU A B ⟨hA.1.1,hA.2⟩ ⟨hB.1.1,hB.2⟩

open NormalForms

theorem reverse_cycle {X : Field} {C : Set Plane} (h : IsLimitCycle X C) :
    IsLimitCycle (fun z => -X z) C := by
  obtain ⟨hC,U,hU,hCU,hIso⟩ := h
  refine ⟨TimeChange.reverse_periodic hC,U,hU,hCU,?_⟩
  intro D hD hDU
  exact hIso D (by simpa using TimeChange.reverse_periodic hD) hDU

noncomputable def reflectVelocity (g f : ℝ → ℝ) :
    AffineTime (fun z => -damping g (-f) z) (damping g f) where
  A := (ContinuousLinearEquiv.refl ℝ ℝ).prodCongr (ContinuousLinearEquiv.neg ℝ)
  b := 0
  r := 1
  hr := zero_lt_one
  fieldEq z := by
    apply Prod.ext <;> simp [damping]

theorem opposite_gain_same_count (g f : ℝ → ℝ) (l : ℝ)
    (h : AtMostOne (IsLimitCycleIn (damping g f) {z | l < z.1})) :
    AtMostOne (IsLimitCycleIn (damping g (-f)) {z | l < z.1}) := by
  intro A B hA hB
  let T := reflectVelocity g f
  apply Set.image_injective.mpr T.coordinates.injective
  apply h
  · exact ⟨T.limitCycle_image (reverse_cycle hA.1),by
      rintro _ ⟨x,hx,rfl⟩
      have hh : l < x.1 := hA.2 hx
      change l < (T.coordinates x).1
      simpa [T,reflectVelocity] using hh⟩
  · exact ⟨T.limitCycle_image (reverse_cycle hB.1),by
      rintro _ ⟨x,hx,rfl⟩
      have hh : l < x.1 := hB.2 hx
      change l < (T.coordinates x).1
      simpa [T,reflectVelocity] using hh⟩

noncomputable def translateFocus (g f : ℝ → ℝ) (u : ℝ) :
    AffineTime (damping g f) (damping (fun x => g (x+u)) (fun x => f (x+u))) where
  A := ContinuousLinearEquiv.refl ℝ Plane
  b := (-u,0)
  r := 1
  hr := zero_lt_one
  fieldEq z := by
    apply Prod.ext <;> simp [damping]

theorem translate_gain_count (g f : ℝ → ℝ) (l u : ℝ)
    (h : AtMostOne (IsLimitCycleIn
      (damping (fun x => g (x+u)) (fun x => f (x+u))) {z | l-u < z.1})) :
    AtMostOne (IsLimitCycleIn (damping g f) {z | l < z.1}) := by
  intro A B hA hB
  let T := translateFocus g f u
  apply Set.image_injective.mpr T.coordinates.injective
  apply h
  · exact ⟨T.limitCycle_image hA.1,by
      rintro _ ⟨x,hx,rfl⟩
      have hlt : l < x.1 := hA.2 hx
      change l-u < x.1 + -u
      linarith⟩
  · exact ⟨T.limitCycle_image hB.1,by
      rintro _ ⟨x,hx,rfl⟩
      have hlt : l < x.1 := hB.2 hx
      change l-u < x.1 + -u
      linarith⟩

/-- Unshifted version with either sign of the original gain. The damping
coefficient is the negative of the gain of §3.2. -/
theorem strict_root_original
    {z C W : ℝ → ℝ} (l zₘ ζ zf u₀ uf ε : ℝ)
    (hl : l < u₀) (h₀ : u₀ < uf) (hζ : ζ < zf) (hε : ε = 1 ∨ ε = -1)
    (hz : ContDiffOn ℝ 1 z (Ioi l)) (hz' : ∀ x > l, 0 < deriv z x)
    (hmono : StrictMonoOn z (Ioi l)) (h₀z : z u₀ = ζ) (hfz : z uf = zf)
    (hdom : ∀ x > l, zₘ < z x)
    (hC : ContDiffOn ℝ 1 C (Ioi zₘ)) (hCp : ∀ x > zₘ, 0 < C x)
    (hW : ContDiffOn ℝ 1 W (Ioi zₘ)) (hWp : ∀ x > zₘ, 0 < W x)
    (hWd : ∀ x > zₘ, 0 < deriv W x) :
    AtMostOne (IsLimitCycleIn
      (damping (fun x => C (z x)*W (z x)*(z x-zf)) (fun x => ε*(C (z x)*(z x-ζ))))
      {w | l < w.1}) := by
  let Z : ℝ → ℝ := fun x => z (x+uf)
  have hm (x : ℝ) (hx : x ∈ Ioi (l-uf)) : x+uf ∈ Ioi l := by
    change l-uf < x at hx
    change l < x+uf
    linarith
  have hZ : ContDiffOn ℝ 1 Z (Ioi (l-uf)) :=
    hz.comp (contDiff_id.add contDiff_const).contDiffOn hm
  have hZ' (x : ℝ) (hx : l-uf < x) : 0 < deriv Z x := by
    have hd : HasDerivAt (fun t : ℝ => t+uf) 1 x := (hasDerivAt_id x).add_const uf
    have hzD := ((hz.contDiffAt (isOpen_Ioi.mem_nhds (hm x hx))).differentiableAt (by decide)).hasDerivAt
    have hdd : HasDerivAt Z (deriv z (x+uf) * 1) x := hzD.comp x hd
    rw [hdd.deriv,mul_one]
    exact hz' _ (hm x hx)
  have hZmono : StrictMonoOn Z (Ioi (l-uf)) := fun x hx y hy hxy =>
    hmono (hm x hx) (hm y hy) (by linarith)
  have hZ₀ : Z (u₀-uf) = ζ := by simpa [Z] using h₀z
  have hZf : Z 0 = zf := by simpa [Z] using hfz
  have h := strict_root_below_focus (z := Z) (l-uf) zₘ ζ zf (u₀-uf)
    (sub_lt_sub_right hl uf) (sub_neg.2 h₀) hζ hZ hZ' hZmono hZ₀ hZf
    (fun x hx => hdom _ (hm x hx)) hC hCp hW hWp hWd
  let G := fun x => C (z x)*W (z x)*(z x-zf)
  let F := fun x => C (z x)*(z x-ζ)
  have ht : AtMostOne (IsLimitCycleIn (damping G F) {w | l < w.1}) :=
    translate_gain_count G F l uf h
  rcases hε with rfl | rfl
  · simpa only [one_mul] using ht
  · simpa only [neg_one_mul,Pi.neg_def] using opposite_gain_same_count G F l ht

/-- The case of an original u-domain equal to all of ℝ (for example z = exp u
with z_min = 0). A compact pair of candidate cycles supplies a finite
lower clipping margin. -/
theorem strict_root_original_univ
    {z C W : ℝ → ℝ} (zₘ ζ zf u₀ uf ε : ℝ)
    (h₀ : u₀ < uf) (hζ : ζ < zf) (hε : ε = 1 ∨ ε = -1)
    (hz : ContDiff ℝ 1 z) (hz' : ∀ x, 0 < deriv z x)
    (hmono : StrictMono z) (h₀z : z u₀ = ζ) (hfz : z uf = zf)
    (hdom : ∀ x, zₘ < z x)
    (hC : ContDiffOn ℝ 1 C (Ioi zₘ)) (hCp : ∀ x > zₘ, 0 < C x)
    (hW : ContDiffOn ℝ 1 W (Ioi zₘ)) (hWp : ∀ x > zₘ, 0 < W x)
    (hWd : ∀ x > zₘ, 0 < deriv W x) :
    AtMostOne (IsLimitCycle
      (damping (fun x => C (z x)*W (z x)*(z x-zf)) (fun x => ε*(C (z x)*(z x-ζ))))) := by
  intro A B hA hB
  obtain ⟨hcA,hnA,_⟩ := TimeChange.periodic_compact hA.1
  obtain ⟨hcB,_,_⟩ := TimeChange.periodic_compact hB.1
  obtain ⟨m,hm,hmmin⟩ := (hcA.union hcB).exists_isMinOn
    (hnA.mono (subset_union_left : A ⊆ A ∪ B)) continuous_fst.continuousOn
  let l := min u₀ m.1 - 1
  have hlt : l < u₀ := by dsimp [l]; linarith [min_le_left u₀ m.1]
  have hsub (x : Plane) (hx : x ∈ A ∪ B) : l < x.1 := by
    have hh : m.1 ≤ x.1 := hmmin hx
    dsimp [l]
    linarith [min_le_right u₀ m.1]
  exact strict_root_original l zₘ ζ zf u₀ uf ε hlt h₀ hζ hε hz.contDiffOn
    (fun x _ => hz' x) (hmono.strictMonoOn _) h₀z hfz (fun x _ => hdom x)
    hC hCp hW hWp hWd A B ⟨hA,fun x hx => hsub x (Or.inl hx)⟩
    ⟨hB,fun x hx => hsub x (Or.inr hx)⟩

private theorem periodic_damping_iff (g f : ℝ → ℝ) (C : Set Plane) :
    IsPeriodicOrbit (damping g f) C ↔ IsPeriodicOrbit (lienard g (-f)) C := by
  apply periodic_congr_on (V := univ) _ (subset_univ _)
  intro z _
  simp [lienard,damping,sub_eq_add_neg,neg_mul]

private theorem open_has_nonzero_velocity {V : Set Plane}
    (ho : IsOpen V) (hn : V.Nonempty) :
    ∃ p ∈ V, p.2 ≠ 0 := by
  obtain ⟨p,hp⟩ := hn
  by_cases h : p.2 = 0
  · obtain ⟨δ,hδ,hball⟩ := Metric.isOpen_iff.1 ho p hp
    refine ⟨(p.1, δ/2), hball ?_, by positivity⟩
    rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq, h, sub_self,
      abs_zero, sub_zero, abs_of_pos (by positivity)]
    exact max_lt (by positivity) (by linarith)
  · exact ⟨p,hp,h⟩

/-- Both Dulac endpoint branches of §3.2, including ζ = zmin and ζ = zf.
Here f is the damping coefficient, so the field's gain is -f. -/
theorem endpoints_no_periodic
    {I : Set ℝ} {z C W : ℝ → ℝ} (zₘ ζ zf : ℝ)
    (ho : IsOpen I) (hc : Convex ℝ I) (hn : I.Nonempty)
    (hz : ContDiffOn ℝ 1 z I) (hz' : ∀ x ∈ I, 0 < deriv z x)
    (hdom : ∀ x ∈ I, zₘ < z x)
    (hC : ContDiffOn ℝ 1 C (Ioi zₘ)) (hCp : ∀ x > zₘ, 0 < C x)
    (hW : ContDiffOn ℝ 1 W (Ioi zₘ)) (hWp : ∀ x > zₘ, 0 < W x)
    (hWd : ∀ x > zₘ, 0 < deriv W x) (he : ζ ≤ zₘ ∨ zf ≤ ζ)
    {Γ : Set Plane} (hΓ : ∀ p ∈ Γ, p.1 ∈ I) :
    ¬IsPeriodicOrbit
      (damping (fun x => C (z x)*W (z x)*(z x-zf)) (fun x => C (z x)*(z x-ζ))) Γ := by
  let g := fun x => C (z x)*W (z x)*(z x-zf)
  let f := fun x => C (z x)*(z x-ζ)
  have hmaps : MapsTo z I (Ioi zₘ) := fun x hx => hdom x hx
  have hCC := hC.comp hz hmaps
  have hWW := hW.comp hz hmaps
  have hg : ContDiffOn ℝ 1 g I := (hCC.mul hWW).mul (hz.sub contDiffOn_const)
  have hf : ContDiffOn ℝ 1 f I := hCC.mul (hz.sub contDiffOn_const)
  intro hΓo
  have hΓ' := (periodic_damping_iff g f Γ).1 hΓo
  rcases he with he | he
  · have hneg (p : Plane) (hp : p.1 ∈ I) : -f p.1 < 0 := neg_neg_of_pos
      (mul_pos (hCp _ (hdom _ hp)) (sub_pos.2 (he.trans_lt (hdom _ hp))))
    exact lemma3_1 (g := g) (β := -f) (J := fun _ => 0) ho hc hn hg hf.neg
      contDiffOn_const (fun p => -f p.1) (by intro p; simp)
      (Or.inr fun p hp => (hneg p hp).le)
      (fun V _ hV hVI => by obtain ⟨p,hp⟩ := hV; exact ⟨p,hp,(hneg p (hVI p hp)).ne⟩)
      hΓ hΓ'
  · let J := fun x => (W (z x))⁻¹
    have hj : ContDiffOn ℝ 1 J I := hWW.inv (fun x hx => (hWp _ (hdom _ hx)).ne')
    have hneg (x : ℝ) (hx : x ∈ I) : deriv J x < 0 := by
      have hzD := ((hz.contDiffAt (ho.mem_nhds hx)).differentiableAt (by decide)).hasDerivAt
      have hWD := ((hW.contDiffAt (isOpen_Ioi.mem_nhds (hdom _ hx))).differentiableAt (by decide)).hasDerivAt
      have hD : HasDerivAt J (-(deriv W (z x)*deriv z x)/(W (z x))^2) x :=
        (hWD.comp x hzD).inv (hWp _ (hdom _ hx)).ne'
      rw [hD.deriv]
      exact div_neg_of_neg_of_pos (neg_neg_of_pos (mul_pos (hWd _ (hdom _ hx)) (hz' x hx)))
        (sq_pos_of_ne_zero (hWp _ (hdom _ hx)).ne')
    let D : Plane → ℝ := fun p => -f p.1 + J p.1*g p.1 - deriv J p.1*p.2^2
    have hD (p : Plane) (hp : p.1 ∈ I) :
        D p = C (z p.1)*(ζ-zf) - deriv J p.1*p.2^2 := by
      dsimp [D]
      have hw : W (z p.1) ≠ 0 := (hWp _ (hdom _ hp)).ne'
      unfold f g J
      field_simp
      ring
    have hlo (p : Plane) (hp : p.1 ∈ I) : 0 ≤ D p := by
      rw [hD p hp]
      exact sub_nonneg.2 ((mul_nonpos_of_nonpos_of_nonneg (hneg _ hp).le (sq_nonneg _)).trans
        (mul_nonneg (hCp _ (hdom _ hp)).le (sub_nonneg.2 he)))
    have hpos (p : Plane) (hp : p.1 ∈ I) (hv : p.2 ≠ 0) : 0 < D p := by
      rw [hD p hp]
      exact sub_pos.2 ((mul_neg_of_neg_of_pos (hneg _ hp) (sq_pos_of_ne_zero hv)).trans_le
        (mul_nonneg (hCp _ (hdom _ hp)).le (sub_nonneg.2 he)))
    have hdis : ∀ V : Set Plane, IsOpen V → V.Nonempty → (∀ p ∈ V, p.1 ∈ I) →
        ∃ p ∈ V, D p ≠ 0 := by
      intro V hV hVn hVI
      obtain ⟨p,hp,hv⟩ := open_has_nonzero_velocity hV hVn
      exact ⟨p,hp,(hpos p (hVI p hp) hv).ne'⟩
    exact lemma3_1 (g := g) (β := -f) (J := J) ho hc hn hg hf.neg hj D (fun _ => rfl)
      (Or.inl hlo) hdis hΓ hΓ'

/-- Lemma 3.2 for limit cycles in a half-strip. The strict branch
uses the paired-width argument and the classical sign-to-count theorem;
both side branches use §3.1. -/
theorem one_root
    {z C W : ℝ → ℝ} (l zₘ ζ zf uf ε : ℝ)
    (huf : l < uf) (hε : ε = 1 ∨ ε = -1)
    (hz : ContDiffOn ℝ 1 z (Ioi l)) (hz' : ∀ x > l, 0 < deriv z x)
    (honto : ∀ y > zₘ, ∃ x > l, z x = y) (hfz : z uf = zf)
    (hdom : ∀ x > l, zₘ < z x)
    (hC : ContDiffOn ℝ 1 C (Ioi zₘ)) (hCp : ∀ x > zₘ, 0 < C x)
    (hW : ContDiffOn ℝ 1 W (Ioi zₘ)) (hWp : ∀ x > zₘ, 0 < W x)
    (hWd : ∀ x > zₘ, 0 < deriv W x) :
    AtMostOne (IsLimitCycleIn
      (damping (fun x => C (z x)*W (z x)*(z x-zf)) (fun x => ε*(C (z x)*(z x-ζ))))
      {w | l < w.1}) := by
  have hm : StrictMonoOn z (Ioi l) := strictMonoOn_of_deriv_pos (convex_Ioi l)
    hz.continuousOn (fun x hx => hz' x (interior_subset hx))
  by_cases he : ζ ≤ zₘ ∨ zf ≤ ζ
  · let G := fun x => C (z x)*W (z x)*(z x-zf)
    let F := fun x => C (z x)*(z x-ζ)
    have hp : AtMostOne (IsLimitCycleIn (damping G F) {w | l < w.1}) := by
      intro A B hA hB
      exact (endpoints_no_periodic zₘ ζ zf isOpen_Ioi (convex_Ioi l) nonempty_Ioi
        hz hz' hdom hC hCp hW hWp hWd he hA.2 hA.1.1).elim
    rcases hε with rfl | rfl
    · simpa only [one_mul] using hp
    · simpa only [neg_one_mul,Pi.neg_def] using opposite_gain_same_count G F l hp
  · have hzl : zₘ < ζ := lt_of_not_ge (fun h => he (Or.inl h))
    have hzr : ζ < zf := lt_of_not_ge (fun h => he (Or.inr h))
    obtain ⟨u₀,hu₀,hroot⟩ := honto ζ hzl
    have ho : u₀ < uf := (hm.lt_iff_lt hu₀ huf).1 (by rwa [hroot,hfz])
    exact strict_root_original l zₘ ζ zf u₀ uf ε hu₀ ho hzr hε hz hz' hm hroot hfz
      hdom hC hCp hW hWp hWd

noncomputable def normalizedG (s j z : ℝ) : ℝ := (z-1)*(z-s)*(z+j)/z^2

theorem normalize_one_root_count {g f g' f' : ℝ → ℝ} {l : ℝ}
    (hG : ∀ x > l, g x = g' x) (hF : ∀ x > l, f x = f' x)
    (h : AtMostOne (IsLimitCycleIn (damping g' f') {w | l < w.1})) :
    AtMostOne (IsLimitCycleIn (damping g f) {w | l < w.1}) := by
  have ho : IsOpen {w : Plane | l < w.1} := isOpen_Ioi.preimage continuous_fst
  have he (w : Plane) (hw : w ∈ {w : Plane | l < w.1}) :
      damping g f w = damping g' f' w := by
    unfold damping
    rw [hG _ hw,hF _ hw]
  intro A B hA hB
  exact h _ _ ⟨(cycle_congr_on ho he hA.2).1 hA.1,hA.2⟩
    ⟨(cycle_congr_on ho he hB.2).1 hB.1,hB.2⟩

/-- The common rational model of Case 3 and the outer strip of Case 12. -/
theorem rational_outer_count (s j k η ξ zf : ℝ) (hs : 0 < s) (hsf : s < zf)
    (hj : 0 < s+j) (hk : 0 < k) (hη : η ≤ s) :
    AtMostOne (IsLimitCycleIn
      (damping (fun z => (z-zf)*(z-s)*(z+j)/z^2) (fun z => -(k*(z-η)*(z-ξ)/z^2)))
      {w | s < w.1}) := by
  let C := fun z : ℝ => k*(z-η)/z^2
  let R := fun z : ℝ => (z-s)/(z-η)
  let W := fun z : ℝ => R z*(z+j)/k
  have hz (z : ℝ) (hzs : s < z) : 0 < z := hs.trans hzs
  have hzj (z : ℝ) (hzs : s < z) : 0 < z+j := by linarith
  have hzη (z : ℝ) (hzs : s < z) : 0 < z-η := sub_pos.2 (hη.trans_lt hzs)
  have hC : ContDiffOn ℝ 1 C (Ioi s) :=
    (contDiffOn_const.mul (contDiff_id.contDiffOn.sub contDiffOn_const)).div
      (contDiff_id.contDiffOn.pow _) (fun z hzs => pow_ne_zero _ (hz _ hzs).ne')
  have hR : ContDiffOn ℝ 1 R (Ioi s) :=
    (contDiff_id.contDiffOn.sub contDiffOn_const).div (contDiff_id.contDiffOn.sub contDiffOn_const)
      (fun z hzs => (hzη _ hzs).ne')
  have hW : ContDiffOn ℝ 1 W (Ioi s) :=
    (hR.mul (contDiff_id.contDiffOn.add contDiffOn_const)).div contDiffOn_const (fun _ _ => hk.ne')
  have hCp (z : ℝ) (hzs : s < z) : 0 < C z :=
    div_pos (mul_pos hk (hzη _ hzs)) (sq_pos_of_ne_zero (hz _ hzs).ne')
  have hRp (z : ℝ) (hzs : s < z) : 0 < R z := div_pos (sub_pos.2 hzs) (hzη _ hzs)
  have hWp (z : ℝ) (hzs : s < z) : 0 < W z :=
    div_pos (mul_pos (hRp z hzs) (hzj _ hzs)) hk
  have hWd (z : ℝ) (hzs : s < z) : 0 < deriv W z := by
    have hRR₀ := ((hasDerivAt_id z).sub_const s).div ((hasDerivAt_id z).sub_const η)
      (hzη _ hzs).ne'
    have hRR : HasDerivAt R ((s-η)/(z-η)^2) z := by
      convert hRR₀ using 1
      · rfl
      · simp only [id_eq,one_mul,mul_one]
        ring
    have hWW : HasDerivAt W (((s-η)/(z-η)^2*(z+j)+R z*1)/k) z :=
      (hRR.mul ((hasDerivAt_id z).add_const j)).div_const k
    rw [hWW.deriv,mul_one]
    have hnon : 0 ≤ (s-η)/(z-η)^2*(z+j) :=
      mul_nonneg (div_nonneg (sub_nonneg.2 hη) (sq_nonneg _)) (hzj z hzs).le
    exact div_pos (add_pos_of_nonneg_of_pos hnon (hRp z hzs)) hk
  have hh := one_root (z := id) s s ξ zf zf (-1) hsf (Or.inr rfl) contDiff_id.contDiffOn
    (by intro x hx; simp) (fun y hy => ⟨y,hy,rfl⟩) rfl (fun x hx => hx)
    hC hCp hW hWp hWd
  apply normalize_one_root_count _ _ hh
  · intro x hx
    have hZ : x ≠ 0 := (hz x hx).ne'
    have hZE : x-η ≠ 0 := (hzη x hx).ne'
    dsimp [C,W,R]
    field_simp
  · intro x hx
    dsimp [C]
    ring


/-- Case 3 in the actual normalized saddle-side z-equation (7.1). -/
theorem case3_normalized (s j k η ξ : ℝ) (hs : 0 < s) (hs1 : s < 1)
    (hj : 0 < j) (hk : 0 < k) (hη : η ≤ s) :
    AtMostOne (IsLimitCycleIn
      (damping (normalizedG s j) (fun z => -(k*(z-η)*(z-ξ)/z^2)))
      {w | s < w.1}) :=
  rational_outer_count s j k η ξ 1 hs hs1 (add_pos hs hj) hk hη

/-- Case 12 on the outer strip, after the standard positive distance coordinate
and division of the field by z. -/
theorem case12_outer_normalized (d a b₀ k ν ξ : ℝ) (ha : 0 < a) (had : a < d)
    (hba : b₀ < a) (hk : 0 < k) (hν : 0 < ν) :
    AtMostOne (IsLimitCycleIn
      (damping (fun z => (z-d)*(z-a)*(z-b₀)/z^2) (fun z => -(k*(z+ν)*(z-ξ)/z^2)))
      {w | a < w.1}) := by
  simpa only [sub_neg_eq_add, ← sub_eq_add_neg] using
    rational_outer_count a (-b₀) k (-ν) ξ d ha had
      (by linarith) hk (by linarith)

/-- Case 7 in the normalized z field; the gain has k=0, without
introducing a logarithmic chart. -/
theorem case7_normalized (s j m w : ℝ) (hs : 0 < s) (hs1 : s < 1)
    (hj : 0 < j) (hm : 0 < m) :
    AtMostOne (IsLimitCycleIn
      (damping (normalizedG s j) (fun z => (m*z-w)/z^2)) {p | s < p.1}) := by
  let C := fun z : ℝ => m/z^2
  let W := fun z : ℝ => (z-s)*(z+j)/m
  have hz (z : ℝ) (hzs : s < z) : 0 < z := hs.trans hzs
  have hC : ContDiffOn ℝ 1 C (Ioi s) :=
    contDiffOn_const.div (contDiff_id.contDiffOn.pow _) (fun z hzs => pow_ne_zero _ (hz _ hzs).ne')
  have hW : ContDiffOn ℝ 1 W (Ioi s) :=
    ((contDiff_id.contDiffOn.sub contDiffOn_const).mul
      (contDiff_id.contDiffOn.add contDiffOn_const)).div contDiffOn_const (fun _ _ => hm.ne')
  have hCp (z : ℝ) (hzs : s < z) : 0 < C z :=
    div_pos hm (sq_pos_of_ne_zero (hz _ hzs).ne')
  have hWp (z : ℝ) (hzs : s < z) : 0 < W z :=
    div_pos (mul_pos (sub_pos.2 hzs) (add_pos (hz _ hzs) hj)) hm
  have hWd (z : ℝ) (hzs : s < z) : 0 < deriv W z := by
    have hWW : HasDerivAt W ((1*(z+j)+(z-s)*1)/m) z :=
      (((hasDerivAt_id z).sub_const s).mul ((hasDerivAt_id z).add_const j)).div_const m
    rw [hWW.deriv,one_mul,mul_one]
    exact div_pos (add_pos (add_pos (hz _ hzs) hj) (sub_pos.2 hzs)) hm
  have hh := one_root (z := id) s s (w/m) 1 1 1 hs1 (Or.inl rfl) contDiff_id.contDiffOn
    (by intro x hx; simp) (fun y hy => ⟨y,hy,rfl⟩) rfl (fun x hx => hx)
    hC hCp hW hWp hWd
  apply normalize_one_root_count _ _ hh
  · intro x hx
    have hZ : x ≠ 0 := (hz x hx).ne'
    dsimp [normalizedG,C,W]
    field_simp
  · intro x hx
    have hZ : x ≠ 0 := (hz x hx).ne'
    dsimp [C]
    field_simp

/-- Case 11 on each side containing a focus, in positive distance
coordinates z, with the field divided by z. -/
theorem case11_normalized (zf zo k q : ℝ) (hf : max 0 zo < zf) (hk : 0 < k) :
    AtMostOne (IsLimitCycleIn
      (damping (fun z => (z-zf)*(z-zo)/z) (fun z => (q-k*z)/z))
      {w | max 0 zo < w.1}) := by
  let s := max 0 zo
  let C := fun z : ℝ => k/z
  let W := fun z : ℝ => (z-zo)/k
  have hz (z : ℝ) (hzs : s < z) : 0 < z := (le_max_left _ _).trans_lt hzs
  have hC : ContDiffOn ℝ 1 C (Ioi s) :=
    contDiffOn_const.div contDiff_id.contDiffOn (fun z hzs => (hz _ hzs).ne')
  have hW : ContDiffOn ℝ 1 W (Ioi s) :=
    (contDiff_id.contDiffOn.sub contDiffOn_const).div contDiffOn_const (fun _ _ => hk.ne')
  have hCp (z : ℝ) (hzs : s < z) : 0 < C z := div_pos hk (hz _ hzs)
  have hWp (z : ℝ) (hzs : s < z) : 0 < W z :=
    div_pos (sub_pos.2 ((le_max_right _ _).trans_lt hzs)) hk
  have hWd (z : ℝ) (hzs : s < z) : 0 < deriv W z := by
    have hWW : HasDerivAt W (1/k) z := ((hasDerivAt_id z).sub_const zo).div_const k
    rw [hWW.deriv]
    exact one_div_pos.2 hk
  have hh := one_root (z := id) s s (q/k) zf zf (-1) hf (Or.inr rfl) contDiff_id.contDiffOn
    (by intro x hx; simp) (fun y hy => ⟨y,hy,rfl⟩) rfl (fun x hx => hx)
    hC hCp hW hWp hWd
  apply normalize_one_root_count _ _ hh
  · intro x hx
    have hZ : x ≠ 0 := (hz x hx).ne'
    dsimp [C,W]
    field_simp
  · intro x hx
    have hZ : x ≠ 0 := (hz x hx).ne'
    dsimp [C]
    field_simp
    ring

/-- Case 12 inner strip in the reflected coordinate Z = 1/z, after
time reversal and positive division by Z. The statement uses the
actual reflected restoring force and damping. -/
theorem case12_inner_reflected (d a b₀ k ν ξ : ℝ) (hb : 0 < b₀) (hba : b₀ < a)
    (had : a < d) (hk : 0 < k) (hν : 0 < ν) (hξ : 0 < ξ) :
    AtMostOne (IsLimitCycleIn
      (damping (fun Z => -((1/Z-d)*(1/Z-a)*(1/Z-b₀)))
        (fun Z => k*(1/Z+ν)*(1/Z-ξ))) {w | 1/a < w.1}) := by
  let s := 1/a
  let R := fun z : ℝ => z⁻¹
  let P := fun z : ℝ => (R z+ν)⁻¹
  let C := fun z : ℝ => ξ*k*(R z+ν)/z
  let W := fun z : ℝ => (b₀/(ξ*k))*((d-R z)*(a-R z)*P z)
  have ha : 0 < a := hb.trans hba
  have hs : 0 < s := one_div_pos.2 ha
  have hz (z : ℝ) (hzs : s < z) : 0 < z := hs.trans hzs
  have hRpos (z : ℝ) (hzs : s < z) : 0 < R z := inv_pos.2 (hz _ hzs)
  have hRa (z : ℝ) (hzs : s < z) : R z < a := by
    change z⁻¹ < a
    rw [← one_div]
    apply (div_lt_iff₀ (hz _ hzs)).2
    have h := (div_lt_iff₀ ha).1 hzs
    linarith [mul_comm z a]
  have hRν (z : ℝ) (hzs : s < z) : 0 < R z+ν := add_pos (hRpos z hzs) hν
  have hR : ContDiffOn ℝ 1 R (Ioi s) :=
    contDiff_id.contDiffOn.inv (fun z hz' => (hz _ hz').ne')
  have hP : ContDiffOn ℝ 1 P (Ioi s) :=
    (hR.add contDiffOn_const).inv (fun z hz' => (hRν _ hz').ne')
  have hC : ContDiffOn ℝ 1 C (Ioi s) :=
    (contDiffOn_const.mul (hR.add contDiffOn_const)).div contDiff_id.contDiffOn
      (fun z hz' => (hz _ hz').ne')
  have hW : ContDiffOn ℝ 1 W (Ioi s) :=
    contDiffOn_const.mul (((contDiffOn_const.sub hR).mul (contDiffOn_const.sub hR)).mul hP)
  have hCp (z : ℝ) (hzs : s < z) : 0 < C z :=
    div_pos (mul_pos (mul_pos hξ hk) (hRν z hzs)) (hz z hzs)
  have hPP (z : ℝ) (hzs : s < z) : 0 < P z := inv_pos.2 (hRν _ hzs)
  have hW₀ : 0 < b₀/(ξ*k) := div_pos hb (mul_pos hξ hk)
  have hWp (z : ℝ) (hzs : s < z) : 0 < W z :=
    mul_pos hW₀ (mul_pos (mul_pos (sub_pos.2 ((hRa _ hzs).trans had))
      (sub_pos.2 (hRa _ hzs))) (hPP _ hzs))
  have hWd (z : ℝ) (hzs : s < z) : 0 < deriv W z := by
    let r := (-1 : ℝ)/z^2
    have hRp : HasDerivAt R r z := (hasDerivAt_id z).inv (hz _ hzs).ne'
    have hrn : r < 0 := div_neg_of_neg_of_pos (by norm_num) (sq_pos_of_ne_zero (hz _ hzs).ne')
    have hp₁ := (hasDerivAt_const z d).sub hRp
    have hp₂ := (hasDerivAt_const z a).sub hRp
    have hp₃ := (hRp.add_const ν).inv (hRν _ hzs).ne'
    have hD := ((hp₁.mul hp₂).mul hp₃).const_mul (b₀/(ξ*k))
    have hDw :
        deriv W z = (b₀/(ξ*k))*
          (((0-r)*(a-R z)+(d-R z)*(0-r))*P z+
            ((d-R z)*(a-R z))*(-r/(R z+ν)^2)) := hD.deriv
    rw [hDw]
    exact mul_pos hW₀ (add_pos
      (mul_pos (add_pos (mul_pos (sub_pos.2 hrn) (sub_pos.2 (hRa _ hzs)))
        (mul_pos (sub_pos.2 ((hRa _ hzs).trans had)) (sub_pos.2 hrn))) (hPP _ hzs))
      (mul_pos (mul_pos (sub_pos.2 ((hRa _ hzs).trans had)) (sub_pos.2 (hRa _ hzs)))
        (div_pos (neg_pos.2 hrn) (sq_pos_of_ne_zero (hRν _ hzs).ne'))))
  have hf : s < 1/b₀ := one_div_lt_one_div_of_lt hb hba
  have hh := one_root (z := id) s s (1/ξ) (1/b₀) (1/b₀) (-1) hf (Or.inr rfl)
    contDiff_id.contDiffOn (by intro x hx; simp) (fun y hy => ⟨y,hy,rfl⟩) rfl (fun x hx => hx)
    hC hCp hW hWp hWd
  apply normalize_one_root_count _ _ hh
  · intro x hx
    have hx0 : x ≠ 0 := (hz _ hx).ne'
    have hb0 : b₀ ≠ 0 := hb.ne'
    have hξk : ξ*k ≠ 0 := mul_ne_zero hξ.ne' hk.ne'
    have hRν0 : x⁻¹+ν ≠ 0 := (hRν _ hx).ne'
    dsimp [C,W,R,P]
    rw [one_div]
    have hxP : 0 < x := hz _ hx
    have hpoly : 1+x*ν ≠ 0 := (show 0 < 1+x*ν by positivity).ne'
    field_simp [hx0,hb0,hξk,hRν0,hpoly]
    ring
  · intro x hx
    have hx0 : x ≠ 0 := (hz _ hx).ne'
    dsimp [C,R]
    field_simp
    ring

/-- A strictly positive damping coefficient excludes any periodic orbit
on the open strip, even when g and f have singularities outside it. -/
theorem positive_damping_no_periodic {I : Set ℝ} {g f : ℝ → ℝ}
    (ho : IsOpen I) (hc : Convex ℝ I) (hn : I.Nonempty)
    (hg : ContDiffOn ℝ 1 g I) (hf : ContDiffOn ℝ 1 f I)
    (hp : ∀ x ∈ I, 0 < f x) {Γ : Set Plane} (hΓ : ∀ z ∈ Γ, z.1 ∈ I) :
    ¬ IsPeriodicOrbit (damping g f) Γ := by
  intro hC
  exact lemma3_1 (g := g) (β := -f) (J := fun _ => 0) ho hc hn hg hf.neg
    contDiffOn_const (fun p => -f p.1) (by simp) (Or.inr fun z hz => (neg_neg_of_pos (hp z.1 hz)).le)
    (fun V _ hn' hVI => by
      obtain ⟨p,hp'⟩ := hn'
      exact ⟨p,hp',(neg_neg_of_pos (hp p.1 (hVI p hp'))).ne⟩)
    hΓ ((periodic_damping_iff g f Γ).1 hC)

/-- For Case 12, when c<0 the positive quadratic coefficient and the
negative constant force one negative and one positive root. -/
theorem case12_gain_roots (k q A : ℝ) (hk : 0 < k) (hq : 0 < q) (hA : A < 0) :
    ∃ ν ξ : ℝ, 0 < ν ∧ 0 < ξ ∧ ∀ z : ℝ, k*z^2-q*z+A = k*(z+ν)*(z-ξ) := by
  let D := q^2 - 4*k*A
  have hd : 0 < D := by dsimp [D]; nlinarith [mul_neg_of_pos_of_neg hk hA]
  let t := Real.sqrt D
  have ht : 0 < t := Real.sqrt_pos.2 hd
  have ht2 : t^2 = D := Real.sq_sqrt hd.le
  have hqt : q < t := by
    by_contra! h
    nlinarith [mul_nonneg (sub_nonneg.2 h) (show 0 ≤ q+t by positivity),
      mul_neg_of_pos_of_neg hk hA, show t^2 = q^2-4*k*A from ht2]
  refine ⟨(t-q)/(2*k),(t+q)/(2*k),div_pos (sub_pos.2 hqt) (by positivity), by positivity,?_⟩
  intro z
  field_simp
  dsimp [D] at ht2
  nlinarith [congrArg (fun x : ℝ => k*x) ht2]

end Perko.OneRoot
