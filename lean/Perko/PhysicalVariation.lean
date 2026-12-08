import Perko.StandardAnalyticFlow
import Perko.AnalyticFitTransport

/-! Determinant variant of the peak-to-endpoint variational equation.
It is regular at a transverse physical axis hit even though the
ordinate is not a clock at z=1. -/

namespace Perko.StandardAnalyticFlow

open OAI.QuinticLienard.PartialCalculus
open Filter Set
open scoped Topology ContDiff

noncomputable def det (x y : Plane) : ℝ := x.1*y.2-x.2*y.1

/-- The determinant of two columns satisfying the same linear system
has derivative given by the trace, pointwise. -/
theorem det_trace_derivative {X Y : ℝ → Plane} {t a b c d : ℝ}
    (hX : HasDerivAt X (a*(X t).1+b*(X t).2,c*(X t).1+d*(X t).2) t)
    (hY : HasDerivAt Y (a*(Y t).1+b*(Y t).2,c*(Y t).1+d*(Y t).2) t) :
    HasDerivAt (fun u => det (X u) (Y u)) ((a+d)*det (X t) (Y t)) t := by
  have hX₁ : HasDerivAt (fun u => (X u).1) (a*(X t).1+b*(X t).2) t := hX.fst
  have hX₂ : HasDerivAt (fun u => (X u).2) (c*(X t).1+d*(X t).2) t := hX.snd
  have hY₁ : HasDerivAt (fun u => (Y u).1) (a*(Y t).1+b*(Y t).2) t := hY.fst
  have hY₂ : HasDerivAt (fun u => (Y u).2) (c*(Y t).1+d*(Y t).2) t := hY.snd
  convert (hX₁.mul hY₂).sub (hX₂.mul hY₁) using 1
  · funext u
    rfl
  · unfold det
    ring

/-- Velocity-damping field, without restricting the restoring and damping
laws to rational functions. -/
def physicalLaw (g β : ℝ → ℝ) : Field :=
  fun x => (x.2,-g x.1+β x.1*x.2)

private theorem physicalLaw_deriv_along {g β : ℝ → ℝ}
    {u : ℝ → Plane} {t : ℝ} {vel : Plane} {g₁ β₁ : ℝ}
    (hu : HasDerivAt u vel t)
    (hg : HasDerivAt g g₁ (u t).1) (hβ : HasDerivAt β β₁ (u t).1) :
    HasDerivAt (fun s => physicalLaw g β (u s))
      (vel.2,(-g₁+β₁*(u t).2)*vel.1+β (u t).1*vel.2) t := by
  have h₁ : HasDerivAt (fun s => (u s).1) vel.1 t := hu.fst
  have h₂ : HasDerivAt (fun s => (u s).2) vel.2 t := hu.snd
  have h := h₂.prodMk (((hg.comp t h₁).neg).add ((hβ.comp t h₁).mul h₂))
  convert h using 1
  · rfl
  · ext <;> simp only [Function.comp_apply] <;> ring

/-- Analytic local parameter families satisfy the determinant variation
of the actual physical field. At a fixed parameter the determinant
uses the parameter variational column and the time vector. -/
theorem physical_parameter_det_derivative {g β : ℝ → ℝ} {Φ : ℝ × ℝ → Plane}
    {z t g₁ β₁ : ℝ} (hΦ : ContDiffAt ℝ ω Φ (z,t))
    (hΩ : ∀ᶠ q in 𝓝 (z,t),
      HasDerivAt (fun y => Φ (q.1,y)) (physicalLaw g β (Φ q)) q.2)
    (hg : HasDerivAt g g₁ (Φ (z,t)).1) (hβ : HasDerivAt β β₁ (Φ (z,t)).1) :
    let J := fun u => first Φ (z,u)
    let X := fun u => physicalLaw g β (Φ (z,u))
    HasDerivAt (fun u => det (J u) (X u))
      (β (Φ (z,t)).1*det (J t) (X t)) t := by
  intro J X
  have hΦevent : ∀ᶠ q in 𝓝 (z,t), ContDiffAt ℝ ω Φ q := hΦ.eventually (by simp)
  have hTime : second Φ =ᶠ[𝓝 (z,t)] (fun q => physicalLaw g β (Φ q)) := by
    filter_upwards [hΩ,hΦevent] with q hO hA
    exact (second_hasDerivAt (hA.differentiableAt (by simp))).unique hO
  have hJd := physicalLaw_deriv_along
    (first_hasDerivAt (hΦ.differentiableAt (by simp))) hg hβ
  have hE : (fun x => second Φ (x,t)) =ᶠ[𝓝 z] (fun x => physicalLaw g β (Φ (x,t))) := by
    have hh : ContinuousAt (fun x : ℝ => (x,t)) z := continuousAt_id.prodMk continuousAt_const
    exact hh.eventually hTime
  have hMixed : HasDerivAt (fun x => second Φ (x,t))
      ((J t).2,(-g₁+β₁*(Φ (z,t)).2)*(J t).1+β (Φ (z,t)).1*(J t).2) z :=
    hJd.congr_of_eventuallyEq hE
  have hD' := (first_hasDerivAt ((second_contDiffAt hΦ).differentiableAt (by simp))).unique hMixed
  have hJ : HasDerivAt J
      ((J t).2,(-g₁+β₁*(Φ (z,t)).2)*(J t).1+β (Φ (z,t)).1*(J t).2) t := by
    rw [mixed_comm hΦ] at hD'
    rw [← hD']
    exact second_hasDerivAt ((first_contDiffAt hΦ).differentiableAt (by simp))
  have hX : HasDerivAt X
      ((X t).2,(-g₁+β₁*(Φ (z,t)).2)*(X t).1+β (Φ (z,t)).1*(X t).2) t :=
    physicalLaw_deriv_along hΩ.self_of_nhds hg hβ
  have hJ' : HasDerivAt J (0*(J t).1+1*(J t).2,
      (-g₁+β₁*(Φ (z,t)).2)*(J t).1+β (Φ (z,t)).1*(J t).2) t := by
    simpa only [zero_mul,one_mul,zero_add] using hJ
  have hX' : HasDerivAt X (0*(X t).1+1*(X t).2,
      (-g₁+β₁*(Φ (z,t)).2)*(X t).1+β (Φ (z,t)).1*(X t).2) t := by
    simpa only [zero_mul,one_mul,zero_add] using hX
  simpa only [zero_add] using det_trace_derivative hJ' hX'


/-- Exact propagation of the determinant on a compact trajectory piece. -/
theorem scalar_trace_solution {w trace : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hw : ContinuousOn w (Icc a b)) (ht : ContinuousOn trace (Icc a b))
    (hD : ∀ x ∈ Ioo a b, HasDerivAt w (trace x*w x) x) :
    w b = Real.exp (∫ u in a..b, trace u)*w a := by
  let P (x : ℝ) := ∫ u in a..x, trace u
  let W (x : ℝ) := Real.exp (-P x)*w x
  have hi : IntervalIntegrable trace MeasureTheory.volume a b := ht.intervalIntegrable_of_Icc hab
  have hcP : ContinuousOn P (Icc a b) := by
    rw [←uIcc_of_le hab]
    exact intervalIntegral.continuousOn_primitive_interval' hi left_mem_uIcc
  have hcW : ContinuousOn W (Icc a b) := (Real.continuous_exp.comp_continuousOn hcP.neg).mul hw
  have hDW (x : ℝ) (hx : x ∈ Ioo a b) : HasDerivAt W 0 x := by
    have hsub : uIcc a x ⊆ uIcc a b := by
      rw [uIcc_of_le hx.1.le,uIcc_of_le hab]
      exact Icc_subset_Icc_right hx.2.le
    have hto : ContinuousOn trace (Ioo a b) := ht.mono Ioo_subset_Icc_self
    have hdP : HasDerivAt P (trace x) x := intervalIntegral.integral_hasDerivAt_right
      (hi.mono_set hsub) (hto.stronglyMeasurableAtFilter isOpen_Ioo x hx)
      (hto.continuousAt (isOpen_Ioo.mem_nhds hx))
    convert hdP.neg.exp.mul (hD x hx) using 1
    simp only [Pi.neg_apply]
    ring
  have hWDer : ∀ x ∈ interior (Icc a b), DifferentiableWithinAt ℝ W (interior (Icc a b)) x := by
    intro x hx
    rw [interior_Icc] at hx
    exact (hDW x hx).differentiableAt.differentiableWithinAt
  have hW0 : ∀ x ∈ interior (Icc a b), deriv W x = 0 := by
    intro x hx
    rw [interior_Icc] at hx
    exact (hDW x hx).deriv
  have hm := monotoneOn_of_deriv_nonneg (convex_Icc a b) hcW hWDer
    (fun x hx => (hW0 x hx).ge)
  have ha := antitoneOn_of_deriv_nonpos (convex_Icc a b) hcW hWDer
    (fun x hx => (hW0 x hx).le)
  have h := le_antisymm (ha ⟨le_rfl,hab⟩ ⟨hab,le_rfl⟩ hab) (hm ⟨le_rfl,hab⟩ ⟨hab,le_rfl⟩ hab)
  have hPa : P a = 0 := by simp [P]
  dsimp only [W] at h
  rw [hPa,neg_zero,Real.exp_zero,one_mul] at h
  rw [←h,←mul_assoc,←Real.exp_add,add_neg_cancel,Real.exp_zero,one_mul]

/-- The transverse hit derivative can be read directly from the
physical determinant, including when the potential derivative is zero
on the axis. -/
theorem transverse_hit_det_identity {Φ : ℝ × ℝ → Plane} {τ : ℝ → ℝ}
    {g β : ℝ → ℝ} {p t τd ord : ℝ}
    (hΦ : DifferentiableAt ℝ Φ (p,t)) (hτ0 : τ p=t) (hτ : HasDerivAt τ τd p)
    (hF : HasDerivAt (fun u => Φ (p,u)) (physicalLaw g β (Φ (p,t))) t)
    (hHit : (fun u => (Φ (u,τ u)).1) =ᶠ[𝓝 p] (fun _ => (Φ (p,t)).1))
    (hOrd : HasDerivAt (fun u => (Φ (u,τ u)).2) ord p) :
    det (first Φ (p,t)) (physicalLaw g β (Φ (p,t))) =
      -(Φ (p,t)).2*ord := by
  have hC : DifferentiableAt ℝ Φ (p,τ p) := by rw [hτ0]; exact hΦ
  have h := hC.hasFDerivAt.comp_hasDerivAt (f := fun u => (u,τ u)) p
    ((hasDerivAt_id p).prodMk hτ)
  rw [hτ0] at h
  have hvec : ((1:ℝ),τd)=((1:ℝ),(0:ℝ))+τd • ((0:ℝ),(1:ℝ)) := by ext <;> simp
  rw [hvec,map_add,map_smul] at h
  change HasDerivAt (fun u => Φ (u,τ u)) (first Φ (p,t)+τd • second Φ (p,t)) p at h
  have h2 : second Φ (p,t)=physicalLaw g β (Φ (p,t)) :=
    (second_hasDerivAt hΦ).unique hF
  rw [h2] at h
  have hFull : HasDerivAt (fun u => Φ (u,τ u)) (0,ord) p :=
    ((hasDerivAt_const p ((Φ (p,t)).1)).congr_of_eventuallyEq hHit).prodMk hOrd
  have he := h.unique hFull
  have hvec' : τd • physicalLaw g β (Φ (p,t)) =
      (τd*(physicalLaw g β (Φ (p,t))).1, τd*(physicalLaw g β (Φ (p,t))).2) := rfl
  rw [hvec'] at he
  have hDet := congrArg (fun x : Plane => det x (physicalLaw g β (Φ (p,t)))) he
  simp only [det,Prod.fst_add,Prod.snd_add,
    physicalLaw,zero_mul,zero_sub] at hDet ⊢
  linear_combination hDet

end Perko.StandardAnalyticFlow
