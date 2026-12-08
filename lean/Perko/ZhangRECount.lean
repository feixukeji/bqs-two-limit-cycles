import Perko.ZhangREPeriod
import Perko.MechanicalSetupBridge
import Perko.GlobalReturnCount
import Perko.MechanicalTurns
import Perko.TimeChange

/-! Uniqueness for separated ratio signs after the paired-width proof.
The count follows from the checked common-section return theorem; no
planar-flow or Zhao–Zhang admission is used. -/

namespace Perko.OneRoot.ZhangRE

open Perko.Standard
open Set Filter MeasureTheory
open scoped Topology ContDiff

private theorem reversed_field_eq (g f : ℝ → ℝ) :
    (fun p => -mechanical g f p) = fun p => (-p.2,g p.1+f p.1*p.2) := by
  funext p
  apply Prod.ext
  · rfl
  · simp only [mechanical,Prod.snd_neg]
    ring

theorem reversed_mechanical_divergence {g f : ℝ → ℝ} {p : Plane}
    (hg : DifferentiableAt ℝ g p.1) (hf : DifferentiableAt ℝ f p.1) :
    divergence (fun q => -mechanical g f q) p = f p.1 := by
  have a := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x:=p)
  have b := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x:=p)
  have gd := hg.hasFDerivAt.comp p a
  have fd := hf.hasFDerivAt.comp p a
  have h := b.neg.prodMk (gd.add (fd.mul b))
  have hd := h.fderiv
  have he : HasFDerivAt (fun q : Plane => (-q.2,g q.1+f q.1*q.2)) _ p := h
  unfold divergence
  rw [reversed_field_eq,he.fderiv]
  simp

private theorem reversed_mechanical_contDiffOn {g f : ℝ → ℝ} {l : ℝ}
    (hg : ContDiffOn ℝ 1 g (Ioi l)) (hf : ContDiffOn ℝ 1 f (Ioi l)) :
    ContDiffOn ℝ 1 (fun p => -mechanical g f p) (InStrip (Ioi l)) := by
  have hm : MapsTo (Prod.fst : Plane → ℝ) (InStrip (Ioi l)) (Ioi l) := fun _ h => h
  have hc : ContDiffOn ℝ 1 (Prod.fst : Plane→ℝ) (InStrip (Ioi l)) :=
    contDiff_fst.contDiffOn
  have hb : ContDiffOn ℝ 1 (Prod.snd : Plane→ℝ) (InStrip (Ioi l)) :=
    contDiff_snd.contDiffOn
  rw [reversed_field_eq]
  exact hb.neg.prodMk ((hg.comp hc hm).add ((hf.comp hc hm).mul hb))

/-- From the negative damping integral over every real orbit of the
mechanical field to its geometric uniqueness, via the classical
count after time reversal. -/
theorem atMostOne_of_negative_damping
    {g f : ℝ → ℝ} {l : ℝ} (hl : l<0)
    (hg : ContDiffOn ℝ 1 g (Ioi l)) (hf : ContDiffOn ℝ 1 f (Ioi l))
    (hg0 : g 0=0) (hgs : ∀ x>l, x≠0 → 0<x*g x)
    (hPer : ∀ C, IsPeriodicOrbit (mechanical g f) C → C⊆InStrip (Ioi l) →
      ∃ γ : ℝ → Plane, ∃ t₀ T : ℝ, 0<T ∧ Function.Periodic γ T ∧
        Solves (mechanical g f) γ ∧ range γ=C ∧ (∫ t in t₀..t₀+T, f (γ t).1)<0) :
    AtMostOne (fun C => IsPeriodicOrbit (mechanical g f) C ∧ C⊆InStrip (Ioi l)) := by
  exact atMostOne_of_negative_damping_via_setup hl hg hf hg0 hgs
    (fun S hneg => S.atMostOne_of_negative_divergence hneg) hPer

/-- Actual one-root use in the bounded-quadratic proof. Unlike the
external Zhao–Zhang count, this proof uses the separated ratio signs
available for the actual C,W reduction and counts all periodic orbits. -/
theorem atMostOne_of_ratio_threshold
    {g f : ℝ → ℝ} {l x₀ : ℝ} (hl : l<x₀) (h0 : x₀<0)
    (hg : ContDiffOn ℝ 1 g (Ioi l)) (hf : ContDiffOn ℝ 1 f (Ioi l))
    (hg0 : g 0=0) (hgs : ∀ x>l, x≠0 → 0<x*g x)
    (hfs : ∀ x>l, x≠x₀ → 0<(x-x₀)*f x) (hf0 : f x₀=0)
    (cut : ℝ) (hCut : 0≤cut)
    (hLeftThreshold : ∀ x ∈ Ioo l x₀, deriv (fun t => g t/f t) x/f x < cut)
    (hRightThreshold : ∀ x ∈ Ioi (0:ℝ), cut < deriv (fun t => g t/f t) x/f x) :
    AtMostOne (fun C => IsPeriodicOrbit (mechanical g f) C ∧ C⊆InStrip (Ioi l)) := by
  apply atMostOne_of_negative_damping (hl.trans h0) hg hf hg0 hgs
  intro C hC hDom
  obtain ⟨γ,T,hT,hPer,hSol,hne,hRange⟩ := hC
  have hm (t : ℝ) : l<(γ t).1 := hDom (hRange ▸ mem_range_self t)
  obtain ⟨t₀,t₁,t₂,h01,h12,hp,ha,hb,hx,hva,hvb,hva',hVp,hVn⟩ :=
    mechanical_turns (hl.trans h0) hg hf hg0 hgs hSol hT hPer hne hm
  have h02 := h01.trans h12
  let x (t : ℝ) := (γ t).1
  have hxd (t : ℝ) : HasDerivAt x (γ t).2 t := (hSol t).fst
  have hcX : Continuous x := continuous_iff_continuousAt.mpr (fun t => (hxd t).continuousAt)
  have hmP : StrictMonoOn x (Icc t₀ t₁) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc t₀ t₁) hcX.continuousOn
    intro t ht
    rw [interior_Icc] at ht
    rw [(hxd t).deriv]
    exact hVp t ht
  have hmN : StrictAntiOn x (Icc t₁ t₂) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc t₁ t₂) hcX.continuousOn
    intro t ht
    rw [interior_Icc] at ht
    rw [(hxd t).deriv]
    exact hVn t ht
  have hT' := sub_pos.mpr h02
  have ht' : t₀+(t₂-t₀)=t₂ := by ring
  have hRange' := hp.image_Icc hT' t₀
  rw [ht'] at hRange'
  have hMin (t : ℝ) : x t₀≤x t := by
    have h : γ t ∈ γ '' Icc t₀ t₂ := hRange'.symm ▸ mem_range_self t
    obtain ⟨u,hu,he⟩ := h
    have hEq : x u=x t := congrArg Prod.fst he
    rw [←hEq]
    rcases le_total u t₁ with h|h
    · exact hmP.monotoneOn ⟨le_rfl,h01.le⟩ ⟨hu.1,h⟩ hu.1
    · exact (show x t₂=x t₀ from hx) ▸ hmN.antitoneOn ⟨h,hu.2⟩ ⟨h12.le,le_rfl⟩ hu.2
  refine ⟨γ,t₀,t₂-t₀,hT',hp,hSol,hRange,?_⟩
  rw [ht']
  exact period_damping_neg_of_threshold hl h0 hg hf hgs hfs hf0 cut hCut hLeftThreshold hRightThreshold hT hPer hSol hne hm h01 h12
    rfl rfl hx hva hvb hva' hVp hVn hMin hb

/-- Zero threshold, exactly the two outer signs available for the
C,W one-root reduction of the manuscript. -/
theorem atMostOne_of_ratio_signs
    {g f : ℝ → ℝ} {l x₀ : ℝ} (hl : l<x₀) (h0 : x₀<0)
    (hg : ContDiffOn ℝ 1 g (Ioi l)) (hf : ContDiffOn ℝ 1 f (Ioi l))
    (hg0 : g 0=0) (hgs : ∀ x>l, x≠0 → 0<x*g x)
    (hfs : ∀ x>l, x≠x₀ → 0<(x-x₀)*f x) (hf0 : f x₀=0)
    (hRatio : ∀ x ∈ Ioo l x₀ ∪ Ioi (0:ℝ), 0<deriv (fun t => g t/f t) x) :
    AtMostOne (fun C => IsPeriodicOrbit (mechanical g f) C ∧ C⊆InStrip (Ioi l)) := by
  apply atMostOne_of_ratio_threshold hl h0 hg hf hg0 hgs hfs hf0 0 le_rfl
  · intro x hx
    exact div_neg_of_pos_of_neg (hRatio x (Or.inl hx))
      (neg_of_mul_pos_right (hfs x hx.1 hx.2.ne) (sub_nonpos.mpr hx.2.le))
  · intro x hx
    have hx0 : 0<x := hx
    have hi := h0.trans hx0
    exact div_pos (hRatio x (Or.inr hx))
      (pos_of_mul_pos_right (hfs x (hl.trans hi) hi.ne') (sub_nonneg.mpr hi.le))

end Perko.OneRoot.ZhangRE
