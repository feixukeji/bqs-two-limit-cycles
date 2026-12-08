import Perko.QuadraticModel

/-! Local fit transport (5.19) in the variables of Sun–Li–Xia.  The scalar
arc transport is an input, as opposed to assuming global analytic profiles.
The chain-rule proof adapts OpenAI's Apache-2.0 ActualFitTransport.lean
(commit pinned in OAI/PROVENANCE.md) from quintic profiles to local data. -/

namespace Perko.QuadraticModel

open OAI.QuinticLienard
open QuadraticCoordinates QuadraticFit PartialCalculus ModelEndpoint
open Filter
open scoped Topology ContDiff

noncomputable def actualSlope (M v : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  fitD ((q.2,M q),v q)
noncomputable def actualCurvature (M v : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  fitK ((q.2,M q),v q)
noncomputable def advect (α : ℝ) (f : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  first f q - α * second f q

private theorem model_pull_derivatives {f : (ℝ × ℝ) × ℝ → ℝ} {X L K : ℝ × ℝ → ℝ}
    {h r : ℝ} (hf : DifferentiableAt ℝ f ((L (h,r),K (h,r)),r))
    (hX : DifferentiableAt ℝ X (h,r)) (hL : DifferentiableAt ℝ L (h,r))
    (hK : DifferentiableAt ℝ K (h,r))
    (he : ∀ᶠ q in 𝓝 (h,r), X q=f ((L q,K q),q.2)) :
    first X (h,r)=first L (h,r)*direction ((1,0),0) f ((L (h,r),K (h,r)),r)+
      first K (h,r)*direction ((0,1),0) f ((L (h,r),K (h,r)),r) ∧
    second X (h,r)=second L (h,r)*direction ((1,0),0) f ((L (h,r),K (h,r)),r)+
      second K (h,r)*direction ((0,1),0) f ((L (h,r),K (h,r)),r)+
      direction ((0,0),1) f ((L (h,r),K (h,r)),r) := by
  have hd₁ := hf.hasFDerivAt.comp_hasDerivAt h
    (f := fun u => ((L (u,r),K (u,r)),r))
    (((first_hasDerivAt hL).prodMk (first_hasDerivAt hK)).prodMk (hasDerivAt_const h r))
  have hd₂ := hf.hasFDerivAt.comp_hasDerivAt r (f := fun s => ((L (h,s),K (h,s)),s))
    (((second_hasDerivAt hL).prodMk (second_hasDerivAt hK)).prodMk (hasDerivAt_id r))
  rw [fderiv_model] at hd₁ hd₂
  simp only [zero_mul,add_zero,one_mul] at hd₁ hd₂
  exact ⟨(first_hasDerivAt hX).unique (hd₁.congr_of_eventuallyEq
    ((continuousAt_id.prodMk continuousAt_const).eventually he)),
    (second_hasDerivAt hX).unique (hd₂.congr_of_eventuallyEq
    ((continuousAt_const.prodMk continuousAt_id).eventually he))⟩

/-- The fit in (5.19) can be differentiated locally without global
analyticity of the actual branch. The input consists of differentiable
actual data M and v, together with their genuine scalar transport laws. -/
theorem actual_fit_transport {M v : ℝ × ℝ → ℝ} {h r k : ℝ} (hr : 0 < r)
    (hM : DifferentiableAt ℝ M (h,r)) (hv : DifferentiableAt ℝ v (h,r))
    (hmDom : |M (h,r)| < r) (hvDom : |v (h,r)| < 1)
    (hMv : second M (h,r) = v (h,r))
    (hMt : advect (r/(r^2-M (h,r)^2)) M (h,r) = M (h,r)/(r^2-M (h,r)^2)-k)
    (hvt : advect (r/(r^2-M (h,r)^2)) v (h,r) =
      -2*M (h,r)*r*(1-v (h,r)^2)/(r^2-M (h,r)^2)^2) :
    let L := actualSlope M v
    let K := actualCurvature M v
    let p := ((L (h,r), K (h,r)),r)
    let α := r/(r^2-M (h,r)^2)
    P p * second L (h,r) + Q p * second K (h,r) = 0 ∧
      advect α L (h,r) - K (h,r) = S p*(L (h,r)-k)/G p ∧
      advect α K (h,r) = -R p*(L (h,r)-k)/G p := by
  intro L K q α
  have hPar : DifferentiableAt ℝ (fun u : ℝ × ℝ => ((u.2,M u),v u)) (h,r) :=
    (differentiableAt_snd.prodMk hM).prodMk hv
  have hL : DifferentiableAt ℝ L (h,r) :=
    ((fitD_analytic hr hmDom hvDom).differentiableAt (by simp)).comp (h,r) hPar
  have hK : DifferentiableAt ℝ K (h,r) :=
    ((fitK_analytic hr hmDom hvDom).differentiableAt (by simp)).comp (h,r) hPar
  have hs : H q = M (h,r) ∧ Hr q = v (h,r) := fit_spec hr hmDom hvDom
  have hFit : ∀ᶠ u in 𝓝 (h,r), H ((L u,K u),u.2)=M u ∧ Hr ((L u,K u),u.2)=v u := by
    filter_upwards [continuousAt_const.eventually_lt continuousAt_snd hr,
      hM.continuousAt.abs.eventually_lt continuousAt_snd hmDom,
      hv.continuousAt.abs.eventually_lt continuousAt_const hvDom] with u hur hum huv
    exact fit_spec hur hum huv
  have hm := model_pull_derivatives ((H_analytic hr).differentiableAt (by simp))
    hM hL hK (hFit.mono fun _ hu => hu.1.symm)
  have hn := model_pull_derivatives ((Hr_analytic hr).differentiableAt (by simp))
    hv hL hK (hFit.mono fun _ hu => hu.2.symm)
  have hrD : direction ((1,0),0) Hr q = R q := direction_comm (H_analytic hr) _ _
  have hrK : direction ((0,1),0) Hr q = S q := direction_comm (H_analytic hr) _ _
  change first M (h,r)=first L (h,r)*P q + first K (h,r)*Q q ∧
    second M (h,r)=second L (h,r)*P q + second K (h,r)*Q q + Hr q at hm
  change first v (h,r)=first L (h,r)*direction ((1,0),0) Hr q +
    first K (h,r)*direction ((0,1),0) Hr q ∧
    second v (h,r)=second L (h,r)*direction ((1,0),0) Hr q +
    second K (h,r)*direction ((0,1),0) Hr q + Hrr q at hn
  rw [hrD,hrK] at hn
  have hb := transport_H (d := L (h,r)) (k := K (h,r)) hr
  have hbv := transport_Hr (d := L (h,r)) (k := K (h,r)) hr
  change K (h,r)*P q - alpha q*Hr q = H q/gap q-L (h,r) at hb
  change K (h,r)*R q - alpha q*Hrr q =
    -2*H q*r*(1-(Hr q)^2)/(gap q)^2 at hbv
  have ha : alpha q = α := by dsimp only [alpha,gap,α]; rw [hs.1]
  have hg : gap q = r^2-M (h,r)^2 := by dsimp only [gap]; rw [hs.1]
  rw [ha,hg,hs.1,hs.2] at hb hbv
  have ht : first M (h,r) - α * v (h,r) = M (h,r)/(r^2-M (h,r)^2)-k := by
    simpa only [advect, hMv] using hMt
  have htv : first v (h,r) - α * second v (h,r) =
      -2*M (h,r)*r*(1-v (h,r)^2)/(r^2-M (h,r)^2)^2 := hvt
  have h₁ : P q*(advect α L (h,r)-K (h,r))+Q q*advect α K (h,r)=L (h,r)-k := by
    dsimp only [advect]
    linear_combination -hm.1 + ht - hb + α*hm.2 + α*hs.2 - α*hMv
  have h₂ : R q*(advect α L (h,r)-K (h,r))+S q*advect α K (h,r)=0 := by
    dsimp only [advect]
    linear_combination -hn.1 + htv - hbv + α*hn.2
  refine ⟨?_, ?_⟩
  · linear_combination hMv - hs.2 - hm.2
  · exact fit_transport_solve h₁ h₂ (G_pos hr).ne'

/-- Formula (5.20) from the differentiated characteristic equation.
The characteristic variation, rather than a classical second partial
derivative of the actual fitted curvature, is the premise. -/
theorem curvature_width_transport_algebra {P Q C Clam Ckap Cr αr lamr p Dp e : ℝ}
    (hp : P ≠ 0) (hfit : P*lamr+Q*p=0)
    (hvar : Dp-αr*p = -(Clam*lamr+Ckap*p+Cr)*e-C*lamr) :
    Dp = (αr+C*Q/P-(Ckap-Clam*Q/P)*e)*p-Cr*e := by
  have hL : lamr = -Q*p/P := by
    apply (eq_div_iff hp).2
    linarith only [hfit]
  rw [hL] at hvar
  field_simp [hp] at hvar ⊢
  linear_combination hvar

end Perko.QuadraticModel
