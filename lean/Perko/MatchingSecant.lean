import Perko.MatchingCount

/-! The continuous midpoint secant in (5.22), including where the
two actual midpoints are equal. -/

namespace Perko

open OAI.QuinticLienard
open QuadraticFit QuadraticCoordinates PartialCalculus
open Set Filter MeasureTheory
open scoped Topology ContDiff

private noncomputable def midpointPartial :
    (ℝ × ℝ) × ℝ → ℝ := direction ((0,0),1) conditionalV

private theorem midpointPartial_continuous {k r m : ℝ} (hr : 0 < r) (hm : |m| < r) :
    ContinuousAt midpointPartial ((k,r),m) :=
  (direction_contDiffAt (conditionalV_analytic hr hm) ((0,0),1)).continuousAt

private theorem midpointPartial_derivative {k r m : ℝ} (hr : 0 < r) (hm : |m| < r) :
    HasDerivAt (fun u => conditionalV ((k,r),u)) (midpointPartial ((k,r),m)) m :=
  slice_r ((conditionalV_analytic hr hm).differentiableAt (by simp))

/-- The parametric integral on an open real interval. Clipping the
interpolation parameter keeps it in the required compact interval. -/
private theorem continuousOn_integrate01 {I : Set ℝ} (ho : IsOpen I)
    {f : ℝ → ℝ → ℝ}
    (hf : ContinuousOn (fun p : ℝ × ℝ => f p.1 p.2) (I ×ˢ Icc (0:ℝ) 1)) :
    ContinuousOn (fun r => ∫ t in (0:ℝ)..1, f r t) I := by
  letI : LocallyCompactSpace I := ho.locallyCompactSpace
  let clip (s : ℝ) := max 0 (min 1 s)
  have hclip : Continuous clip := continuous_const.max (continuous_const.min continuous_id)
  have hclip_mem (s : ℝ) : clip s ∈ Icc (0:ℝ) 1 :=
    ⟨le_max_left ..,max_le (by norm_num) (min_le_left ..)⟩
  let F (r : I) (s : ℝ) := f r.val (clip s)
  have hF : Continuous F.uncurry := by
    have hP : Continuous (fun p : I × ℝ => ((p.1:ℝ),clip p.2)) :=
      (continuous_subtype_val.comp continuous_fst).prodMk (hclip.comp continuous_snd)
    exact hf.comp_continuous hP (fun p => ⟨p.1.property,hclip_mem p.2⟩)
  have hc := continuous_parametric_integral_of_continuous (μ := volume) hF
    (isCompact_Icc : IsCompact (Icc (0:ℝ) 1))
  rw [continuousOn_iff_continuous_domRestrict]
  convert hc using 1
  funext r
  change (∫ t in (0:ℝ)..1, f (r:ℝ) t) = ∫ t in Icc (0:ℝ) 1, F r t
  rw [intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1), integral_Icc_eq_integral_Ioc]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro s hs
  change f (r:ℝ) s = f (r:ℝ) (clip s)
  rw [show clip s=s by dsimp [clip]; rw [min_eq_right hs.2, max_eq_right hs.1.le]]

private theorem interpolation_dom {r p m u : ℝ}
    (hp : |p|<r) (hm : |m|<r) (hu : u ∈ Icc (0:ℝ) 1) :
    |m+u*(p-m)|<r := by
  have hconv : Convex ℝ (Ioo (-r) r) := convex_Ioo (-r) r
  have hh := hconv (abs_lt.mp hm) (abs_lt.mp hp)
    (sub_nonneg.mpr hu.2) hu.1 (by ring : 1-u+u=1)
  have hEq : m+u*(p-m)=(1-u)*m+u*p := by ring
  apply abs_lt.mpr
  rw [hEq]
  exact hh

set_option maxHeartbeats 600000 in
/-- A continuous secant across two actual midpoint functions; continuity
holds through their matches without dividing by their difference. -/
theorem continuous_midpoint_secant {I : Set ℝ} (ho : IsOpen I)
    {P M K : ℝ → ℝ}
    (hP : ContinuousOn P I) (hM : ContinuousOn M I) (hK : ContinuousOn K I)
    (hdom : ∀ r ∈ I, 0<r ∧ |P r|<r ∧ |M r|<r) :
    ∃ a : ℝ → ℝ, ContinuousOn a I ∧
      ∀ r ∈ I, conditionalV ((K r,r),P r)-conditionalV ((K r,r),M r)=a r*(P r-M r) := by
  let packed (p : ℝ × ℝ) := ((K p.1,p.1),M p.1+p.2*(P p.1-M p.1))
  let D := I ×ˢ Icc (0:ℝ) 1
  let F (r u : ℝ) := midpointPartial (packed (r,u))
  let a (r : ℝ) := ∫ u in (0:ℝ)..1, F r u
  have hfst : MapsTo Prod.fst D I := fun _ hp => hp.1
  have hPc := hP.comp continuousOn_fst hfst
  have hMc := hM.comp continuousOn_fst hfst
  have hKc := hK.comp continuousOn_fst hfst
  have hPacked : ContinuousOn packed D :=
    (hKc.prodMk continuousOn_fst).prodMk (hMc.add (continuousOn_snd.mul (hPc.sub hMc)))
  have hC : ContinuousOn (fun p : ℝ × ℝ => F p.1 p.2) D := by
    intro p hp
    have h := hdom p.1 hp.1
    have hM := interpolation_dom h.2.1 h.2.2 hp.2
    have hMP : ContinuousAt midpointPartial (packed p) :=
      midpointPartial_continuous (k:=K p.1) h.1 hM
    exact hMP.comp_continuousWithinAt (f:=packed) (g:=midpointPartial) (hPacked p hp)
  refine ⟨a,continuousOn_integrate01 ho hC,?_⟩
  intro r hr
  have ⟨hrp,hPr,hMr⟩ := hdom r hr
  have hF : ContinuousOn (F r) (Icc (0:ℝ) 1) := by
    have hc : ContinuousOn (fun u : ℝ => (r,u)) (Icc (0:ℝ) 1) :=
      continuousOn_const.prodMk continuousOn_id
    exact hC.comp (f := fun u : ℝ => (r,u)) (g := fun p : ℝ × ℝ => F p.1 p.2)
      hc (fun _ hu => ⟨hr,hu⟩)
  let δ := P r-M r
  let V (u : ℝ) := conditionalV ((K r,r),M r+u*δ)
  have hV (u : ℝ) (hu : u ∈ uIcc (0:ℝ) 1) : HasDerivAt V (F r u*δ) u := by
    have hu' : u ∈ Icc (0:ℝ) 1 := by simpa [uIcc_of_le (by norm_num : (0:ℝ) ≤ 1)] using hu
    have hp := midpointPartial_derivative (k := K r) hrp (interpolation_dom hPr hMr hu')
    have hd : HasDerivAt (fun x : ℝ => M r+x*δ) δ u := by
      simpa only [id_eq, one_mul] using ((hasDerivAt_id u).mul_const δ).const_add (M r)
    exact hp.comp (h := fun x : ℝ => M r+x*δ)
      (h₂ := fun x => conditionalV ((K r,r),x)) u hd
  have hInt : IntervalIntegrable (F r) volume 0 1 :=
    hF.intervalIntegrable_of_Icc (by norm_num)
  have hEq := intervalIntegral.integral_eq_sub_of_hasDerivAt hV (hInt.mul_const δ)
  rw [intervalIntegral.integral_mul_const] at hEq
  have hV₀ : V 0 = conditionalV ((K r,r),M r) := by simp [V]
  have hV₁ : V 1 = conditionalV ((K r,r),P r) := by
    have h : M r+1*δ=P r := by dsimp [δ]; ring
    unfold V
    rw [h]
  rw [hV₀,hV₁] at hEq
  exact hEq.symm

/-- Direct interface to the axis count: real midpoint and curvature
functions on the actual common interval, with only their ordinary
one-dimensional derivatives. -/
theorem count_two_from_axis_model {I : Set ℝ} (hI : OrdConnected I) (ho : IsOpen I)
    {P M K L : ℝ → ℝ} (hK : ContinuousOn K I) (hL : ContinuousOn L I)
    (hdP : ∀ r ∈ I, HasDerivAt P (conditionalV ((K r,r),P r)) r)
    (hdM : ∀ r ∈ I, HasDerivAt M (conditionalV ((L r,r),M r)) r)
    (hdom : ∀ r ∈ I, 0<r ∧ |P r|<r ∧ |M r|<r)
    (hc : ∀ r ∈ I, K r=L r → ∃ k l : ℝ, k<l ∧ HasDerivAt K k r ∧ HasDerivAt L l r) :
    AtMostTwo (fun r => r ∈ I ∧ P r=M r) := by
  have hP : ContinuousOn P I := fun r hr => (hdP r hr).continuousAt.continuousWithinAt
  have hM : ContinuousOn M I := fun r hr => (hdM r hr).continuousAt.continuousWithinAt
  obtain ⟨a,ha,hsec⟩ := continuous_midpoint_secant ho hP hM hK hdom
  exact count_two_from_curvatures hI ho ha hK hL hdP hdM
    (fun r hr => ⟨(hdom r hr).1,(hdom r hr).2.2⟩) hsec hc

end Perko
