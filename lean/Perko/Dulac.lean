import Perko.Energy
import Theorems.BendixsonDulac.Proof
/-! §3.1. Uses the pinned public proofs of Jordan separation and Green's
formula. The paper's zero set may have *positive* measure; it is enough
that it has empty interior. We therefore use Green directly. -/

namespace Perko
open Set MeasureTheory TuriMath.BendixsonDulac
open scoped Topology

private theorem no_zero_integral {U D : Set Plane} {f : Plane → ℝ}
    (hDo : IsOpen D) (hDn : D.Nonempty) (hDU : D ⊆ U) (hf : ContinuousOn f D)
    (hi : IntegrableOn f D) (hz : ∫ p in D, f p = 0)
    (hs : (∀ p ∈ U, 0 ≤ f p) ∨ (∀ p ∈ U, f p ≤ 0))
    (hd : ∀ V : Set Plane, IsOpen V → V.Nonempty → V ⊆ U → ∃ p ∈ V, f p ≠ 0) : False := by
  obtain ⟨p, hp, hne⟩ := hd D hDo hDn hDU
  have ha : f =ᵐ[volume.restrict D] 0 := by
    rcases hs with hs | hs
    · apply (integral_eq_zero_iff_of_nonneg_ae _ hi).1 hz
      exact (ae_restrict_mem hDo.measurableSet).mono (fun x hx => hs x (hDU hx))
    · have hn : 0 ≤ᵐ[volume.restrict D] -f :=
        (ae_restrict_mem hDo.measurableSet).mono (fun x hx => by simpa using hs x (hDU hx))
      have hnz : ∫ x in D, (-f) x = 0 := by simpa [integral_neg] using congrArg Neg.neg hz
      have h := (integral_eq_zero_iff_of_nonneg_ae hn hi.neg).1 hnz
      filter_upwards [h] with x hx using by simpa using hx
  exact hne (Measure.eqOn_open_of_ae_eq ha hDo hf continuousOn_const hp)

/-- A Green-flux formulation of the exact weak-sign criterion in Lemma 3.1.
There is deliberately no assumption that the zero set has measure zero.
The 1-form P dx+Q dy vanishes on the actual vector field. -/
theorem no_cycle_of_green {X : Field} {U : Set Plane} (hU : IsOpen U)
    (hS : SimplyConnectedSpace U) (hX : ContDiffOn ℝ 1 X U)
    {P Q H : Plane → ℝ} (hP : ContDiffOn ℝ 1 P U) (hQ : ContDiffOn ℝ 1 Q U)
    (hH : ContinuousOn H U)
    (hcurl : ∀ p ∈ U, fderiv ℝ Q p (1,0) - fderiv ℝ P p (0,1) = H p)
    (hflux : ∀ p ∈ U, P p*(X p).1 + Q p*(X p).2 = 0)
    (hs : (∀ p ∈ U, 0 ≤ H p) ∨ (∀ p ∈ U, H p ≤ 0))
    (hd : ∀ V : Set Plane, IsOpen V → V.Nonempty → V ⊆ U → ∃ p ∈ V, H p ≠ 0)
    {C : Set Plane} (hCU : C ⊆ U) : ¬IsPeriodicOrbit X C := by
  rintro ⟨γ,T,hT,hper,sol,⟨a,ha⟩,rfl⟩
  have hmem (t) := hCU (mem_range_self t)
  have hcoord : A.IsNonconstPeriodicSolIn (fun p => (X p).1) (fun p => (X p).2) U γ :=
    ⟨sol, ⟨T,hT,hper⟩, ⟨a,0,ha⟩, hmem⟩
  obtain ⟨T',D,ε,hT',hper',hDo,hDn,hDb,hDU,hε,hw,hout⟩ :=
    jordan_interior hU hS hX.fst hX.snd hcoord
  have hγd : Differentiable ℝ γ := fun t => (sol t).differentiableAt
  have hder : deriv γ = X ∘ γ := funext fun t => (sol t).deriv
  have hγ : ContDiff ℝ 1 γ := contDiff_one_iff_deriv.mpr
    ⟨hγd,hder ▸ hX.continuousOn.comp_continuous hγd.continuous hmem⟩
  obtain ⟨integrable,green⟩ := green_winding hT' hper' hγ hU hP hQ hCU hDo hDb hDU hε hw hout
  have curl_ae : (fun p => fderiv ℝ Q p (1,0) - fderiv ℝ P p (0,1)) =ᵐ[volume.restrict D] H :=
    (ae_restrict_mem hDo.measurableSet).mono fun x hx => hcurl x (hDU hx)
  rw [integral_congr_ae curl_ae] at green
  have vanish (t : ℝ) : P (γ t)*(deriv γ t).1 + Q (γ t)*(deriv γ t).2 = 0 := by
    rw [(sol t).deriv]
    exact hflux _ (hmem t)
  simp_rw [vanish] at green
  rw [intervalIntegral.integral_zero] at green
  exact no_zero_integral hDo hDn hDU (hH.mono hDU) (integrable.congr curl_ae)
    ((mul_eq_zero.mp green.symm).resolve_left hε) hs hd


/-- The logarithm of the density in (3.2) uses a primitive K of Jβ.
This local formulation also works if that integrand has a pole at a
finite endpoint of I. -/
theorem lienard_dulac_with_primitive {I : Set ℝ} {g β J K : ℝ → ℝ}
    (ho : IsOpen I) (hc : Convex ℝ I) (hn : I.Nonempty)
    (hg : ContDiffOn ℝ 1 g I) (hb : ContDiffOn ℝ 1 β I)
    (hj : ContDiffOn ℝ 1 J I) (hk : ContDiffOn ℝ 1 K I)
    (hkd : ∀ x ∈ I, HasDerivAt K (J x * β x) x)
    (D : Plane → ℝ) (hD : ∀ p : Plane, D p = β p.1 + J p.1*g p.1 - deriv J p.1*p.2^2)
    (hs : (∀ p : Plane, p.1 ∈ I → 0 ≤ D p) ∨ (∀ p : Plane, p.1 ∈ I → D p ≤ 0))
    (hd : ∀ V : Set Plane, IsOpen V → V.Nonempty → (∀ p ∈ V, p.1 ∈ I) →
      ∃ p ∈ V, D p ≠ 0)
    {C : Set Plane} (hC : ∀ p ∈ C, p.1 ∈ I) : ¬IsPeriodicOrbit (lienard g β) C := by
  let U : Set Plane := I ×ˢ univ
  have hU : IsOpen U := ho.prod isOpen_univ
  have inst : ContractibleSpace U := (hc.prod (convex_univ : Convex ℝ (univ : Set ℝ))).contractibleSpace
    (hn.prod univ_nonempty)
  let ρ : Plane → ℝ := fun p => Real.exp (-J p.1*p.2 + K p.1)
  let X := lienard g β
  let P : Plane → ℝ := fun p => -(ρ p*(X p).2)
  let Q : Plane → ℝ := fun p => ρ p*p.2
  have pull {f : ℝ → ℝ} (hf : ContDiffOn ℝ 1 f I) :
      ContDiffOn ℝ 1 (fun p : Plane => f p.1) U :=
    hf.comp contDiff_fst.contDiffOn (fun _ hp => hp.1)
  have hρ : ContDiffOn ℝ 1 ρ U :=
    Real.contDiff_exp.comp_contDiffOn (((pull hj).neg.mul contDiff_snd.contDiffOn).add (pull hk))
  have hXv : ContDiffOn ℝ 1 (fun p => (X p).2) U :=
    (pull hg).neg.add ((pull hb).mul contDiff_snd.contDiffOn)
  have hX : ContDiffOn ℝ 1 X U := contDiff_snd.contDiffOn.prodMk hXv
  have hP : ContDiffOn ℝ 1 P U := (hρ.mul hXv).neg
  have hQ : ContDiffOn ℝ 1 Q U := hρ.mul contDiff_snd.contDiffOn
  have hDJ : ContinuousOn (deriv J) I := hj.continuousOn_deriv_of_isOpen ho le_rfl
  have hDC : ContinuousOn D U := by
    apply (((pull hb).continuousOn.add ((pull hj).continuousOn.mul (pull hg).continuousOn)).sub
      ((hDJ.comp continuous_fst.continuousOn (fun _ (hp : _ ∈ U) => hp.1)).mul
        (continuous_snd.pow 2).continuousOn)).congr
    exact fun p _ => hD p
  apply no_cycle_of_green hU inferInstance hX hP hQ (hρ.continuousOn.mul hDC) _ _ _ _ (fun p hp => ⟨hC p hp,trivial⟩)
  · rintro ⟨x,v⟩ hxm
    have hx := hxm.1
    have hj' := (hj.differentiableOn one_ne_zero x hx).differentiableAt (ho.mem_nhds hx) |>.hasDerivAt
    have hxline : HasDerivAt (fun y : ℝ => (y,v)) (1,0) x := (hasDerivAt_id x).prodMk (hasDerivAt_const x v)
    have hvline : HasDerivAt (fun y : ℝ => (x,y)) (0,1) v := (hasDerivAt_const v x).prodMk (hasDerivAt_id v)
    have hqline := ((hQ.differentiableOn one_ne_zero _ hxm).differentiableAt (hU.mem_nhds hxm)).hasFDerivAt.comp_hasDerivAt x hxline
    have hpline := ((hP.differentiableOn one_ne_zero _ hxm).differentiableAt (hU.mem_nhds hxm)).hasFDerivAt.comp_hasDerivAt v hvline
    have hqr := (((hj'.neg.mul_const v).add (hkd x hx)).exp).mul_const v
    have hpr := (((((hasDerivAt_id v).const_mul (-J x)).add_const (K x)).exp).mul
      (((hasDerivAt_id v).const_mul (β x)).const_add (-g x))).neg
    have qeq := hqline.unique hqr
    have peq := hpline.unique hpr
    rw [qeq, peq, Pi.mul_apply, hD]
    dsimp [ρ]
    ring
  · intro p _
    dsimp [Q,P,X,lienard]; ring
  · rcases hs with h | h
    · exact Or.inl fun p hp => mul_nonneg (Real.exp_pos _).le (h p hp.1)
    · exact Or.inr fun p hp => mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (h p hp.1)
  · intro V hVo hVn hVU
    obtain ⟨p,hp,hnz⟩ := hd V hVo hVn (fun x hx => (hVU hx).1)
    exact ⟨p,hp,mul_ne_zero (Real.exp_pos _).ne' hnz⟩

/-- The primitive of a continuous function on a nonempty open interval.
No extension of its values at an endpoint is used. -/
theorem open_interval_primitive {I : Set ℝ} (ho : IsOpen I) (hc : Convex ℝ I)
    (hn : I.Nonempty) {b : ℝ → ℝ} (hb : ContinuousOn b I) :
    ∃ K : ℝ → ℝ, ContDiffOn ℝ 1 K I ∧ ∀ x ∈ I, HasDerivAt K (b x) x := by
  obtain ⟨a, ha⟩ := hn
  let K := fun x => ∫ u in a..x, b u
  have H (x : ℝ) (hx : x ∈ I) : HasDerivAt K (b x) x := by
    have hcx := hb.continuousAt (ho.mem_nhds hx)
    have hseg := hb.mono (hc.ordConnected.uIcc_subset ha hx)
    exact intervalIntegral.integral_hasDerivAt_right hseg.intervalIntegrable
      ⟨I, ho.mem_nhds hx, hb.aestronglyMeasurable ho.measurableSet⟩ hcx
  refine ⟨K, ?_, H⟩
  apply (contDiffOn_succ_iff_deriv_of_isOpen (n := 0) ho).2
  refine ⟨fun x hx => (H x hx).differentiableAt.differentiableWithinAt, by simp, ?_⟩
  rw [contDiffOn_zero]
  exact hb.congr (fun x hx => (H x hx).deriv)

/-- Lemma 3.1: weak one-sided divergence with no open set of zeros. -/
theorem lemma3_1 {I : Set ℝ} {g β J : ℝ → ℝ}
    (ho : IsOpen I) (hc : Convex ℝ I) (hn : I.Nonempty)
    (hg : ContDiffOn ℝ 1 g I) (hb : ContDiffOn ℝ 1 β I) (hj : ContDiffOn ℝ 1 J I)
    (D : Plane → ℝ) (hD : ∀ p : Plane, D p = β p.1 + J p.1*g p.1 - deriv J p.1*p.2^2)
    (hs : (∀ p : Plane, p.1 ∈ I → 0 ≤ D p) ∨ (∀ p : Plane, p.1 ∈ I → D p ≤ 0))
    (hd : ∀ V : Set Plane, IsOpen V → V.Nonempty → (∀ p ∈ V, p.1 ∈ I) →
      ∃ p ∈ V, D p ≠ 0)
    {C : Set Plane} (hC : ∀ p ∈ C, p.1 ∈ I) : ¬IsPeriodicOrbit (lienard g β) C := by
  obtain ⟨K,hK,hKd⟩ := open_interval_primitive ho hc hn (hj.continuousOn.mul hb.continuousOn)
  exact lienard_dulac_with_primitive ho hc hn hg hb hj hK hKd D hD hs hd hC

end Perko
