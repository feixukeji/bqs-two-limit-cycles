import Perko.StandardMultiplierCore
import Perko.CanonicalReturnCount

namespace Perko.Standard
open Set Filter MeasureTheory Perko.Residues
open Perko.StandardAnalyticFlow
open scoped Topology ContDiff
noncomputable section

/-- Theorem 6.1. It counts all geometric periodic orbits and certifies
repelling hyperbolicity by the actual first-return derivative in the
original physical time. A one-dimensional return germ fixing the
section point with derivative greater than one is the hyperbolicity
certificate; it is stronger than merely stating an exponential bound. -/
theorem theorem6_1
    {s j k η ξ : ℝ} (hs : 0 < s) (hj : 0 < j) (hk : 0 < k)
    (hη : s < η) (hη1 : η < 1) (hξ : 1 ≤ ξ) :
    AtMostOne (fun C => IsPeriodicOrbit (standardField s j k η ξ) C ∧ ∀ z ∈ C, s < z.1) ∧
    (∀ C, IsPeriodicOrbit (standardField s j k η ξ) C → (∀ z ∈ C, s < z.1) →
      ∃ (γ : ℝ → Plane) (t₀ T : ℝ) (R : PositiveFirstReturn s j k η ξ (γ t₀).2 T),
        Solves (standardField s j k η ξ) γ ∧ range γ=C ∧
        0<T ∧ Function.Periodic γ T ∧ (γ t₀).1=1 ∧ 0<(γ t₀).2 ∧
        HasDerivAt R.ret (Real.exp (∫ t in t₀..t₀+T,damping k η ξ (γ t).1)) (γ t₀).2 ∧
        1 < Real.exp (∫ t in t₀..t₀+T,damping k η ξ (γ t).1)) := by
  refine ⟨?_,?_⟩
  · exact atMostOne_standard_of_actual_section hs hj hk hη hη1 hξ
  · intro C hC hstrip
    obtain ⟨γ,P,hP,hper,hsol,hn,hRan⟩ := hC
    have hStrip (t : ℝ) : s < (γ t).1 := hstrip _ (hRan ▸ mem_range_self t)
    obtain ⟨t₀,T,hT,hP',hz,hv,hfirst,hI⟩ :=
      standard_divergence_positive hs hj hk hη hη1 hξ hsol hStrip ⟨P,hP,hper⟩ hn
    obtain ⟨R,hR⟩ := positive_first_return_multiplier hsol (fun t => hs.trans (hStrip t))
      hT hP' hz hv hfirst
    exact ⟨γ,t₀,T,R,hsol,hRan,hT,hP',hz,hv,hR,Real.one_lt_exp_iff.2 hI⟩
end
end Perko.Standard
