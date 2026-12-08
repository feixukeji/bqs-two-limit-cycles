import Perko.ZhangREGraphs
import Perko.Dulac

/-! Strict sign of the mechanical damping integral in §3.2, from an
actual closed orbit's two consecutive velocity passages. -/

namespace Perko.OneRoot.ZhangRE

open Set Filter MeasureTheory
open scoped Topology ContDiff

def mechanical (g f : ℝ → ℝ) : Field := fun p => (p.2,-g p.1-f p.1*p.2)

/-- Terminal result of the paired-width calculation. The turning
interval is an actual full traversal of the periodic solution. -/
theorem period_damping_neg_of_threshold
    {g f : ℝ → ℝ} {l x₀ : ℝ} (hl : l<x₀) (h0 : x₀<0)
    (hg : ContDiffOn ℝ 1 g (Ioi l)) (hf : ContDiffOn ℝ 1 f (Ioi l))
    (hgs : ∀ x>l, x≠0 → 0<x*g x)
    (hfs : ∀ x>l, x≠x₀ → 0<(x-x₀)*f x)
    (hf0 : f x₀=0)
    (cut : ℝ) (hCut : 0≤cut)
    (hLeftThreshold : ∀ x ∈ Ioo l x₀, deriv (fun t => g t/f t) x/f x < cut)
    (hRightThreshold : ∀ x ∈ Ioi (0:ℝ), cut < deriv (fun t => g t/f t) x/f x)
    {γ : ℝ → Plane} {T t₀ t₁ t₂ a b : ℝ}
    (hT : 0<T) (hPer : Function.Periodic γ T) (hSol : Solves (mechanical g f) γ)
    (hne : ∃ t, γ t≠γ 0) (hDom : ∀ t, l<(γ t).1)
    (h01 : t₀<t₁) (h12 : t₁<t₂)
    (hxa : (γ t₀).1=a) (hxb : (γ t₁).1=b) (hxa' : (γ t₂).1=a)
    (hva : (γ t₀).2=0) (hvb : (γ t₁).2=0) (hva' : (γ t₂).2=0)
    (hVp : ∀ t ∈ Ioo t₀ t₁, 0<(γ t).2)
    (hVn : ∀ t ∈ Ioo t₁ t₂, (γ t).2<0)
    (hmin : ∀ t, a≤(γ t).1) (hb : 0<b) :
    (∫ t in t₀..t₂, f (γ t).1)<0 := by
  have ha : l<a := by rw [←hxa]; exact hDom t₀
  have fPos (x : ℝ) (hx : x₀<x) : 0<f x := by
    have h := hfs x (hl.trans hx) hx.ne'
    exact pos_of_mul_pos_right h (sub_nonneg.mpr hx.le)
  have fNeg (x : ℝ) (hx : x ∈ Ioo l x₀) : f x<0 := by
    have h := hfs x hx.1 hx.2.ne
    exact neg_of_mul_pos_right h (sub_nonpos.mpr hx.2.le)
  have ha0 : a<x₀ := by
    by_contra! hn
    obtain ⟨V,hV,hVd⟩ := open_interval_primitive isOpen_Ioi (convex_Ioi l)
      nonempty_Ioi hg.continuousOn
    let C := range γ
    have hC : IsPeriodicOrbit (lienard g fun x => -f x) C := by
      refine ⟨γ,T,hT,hPer,?_,hne,rfl⟩
      intro t
      have h := hSol t
      have he : mechanical g f (γ t)=(lienard g (fun x => -f x)) (γ t) := by
        simp only [mechanical,lienard,Prod.mk.injEq,true_and]
        ring
      rwa [←he]
    apply (no_cycle_of_signed_gain (σ := -1) (root := x₀)
      (strip := Ici x₀) (g:=g) (β:=fun x => -f x) (G:=V) (by norm_num) _ _ _ _ ) hC
    · intro x hx
      exact hVd x (hl.trans_le hx)
    · intro x hx
      rcases (show x₀≤x from hx).lt_or_eq with hh | hh
      · simpa only [neg_mul_neg,one_mul] using (fPos x hh).le
      · rw [←hh,hf0,neg_zero,mul_zero]
    · intro x hx he
      rcases (show x₀≤x from hx).lt_or_eq with hh | hh
      · have hf := fPos x hh
        exact (hf.ne' (neg_eq_zero.mp he)).elim
      · exact hh.symm
    · rintro p ⟨t,rfl⟩
      exact hn.trans (hmin t)
  have hfC : ContinuousOn f (Icc a b) := hf.continuousOn.mono (fun x hx => ha.trans_le hx.1)
  obtain ⟨S,hEq⟩ := graphs_of_velocity_passages (g:=g) (f:=f) h01 h12
    hxa hxb hxa' hva hvb hva' hVp hVn
    (fun t _ => (hSol t).fst) (fun t _ => (hSol t).snd) hfC
  rw [←hEq]
  apply S.moment_decreases_of_threshold (cut:=cut) ha0 h0 hb
    (hg.continuousOn.mono (fun x hx => ha.trans_le hx.1)) hfC
  · intro x hx
    exact neg_of_mul_pos_right (hgs x (ha.trans hx.1) hx.2.ne) hx.2.le
  · intro x hx
    exact fNeg x ⟨ha.trans_le hx.1,hx.2⟩
  · intro x hx
    exact fPos x hx.1
  · exact hCut
  · intro x hx
    have hI : x ∈ Ioi l := by
      rcases hx with h|h
      · exact ha.trans h.1
      · exact hl.trans (h0.trans h.1)
    have hF : f x≠0 := by
      rcases hx with h|h
      · exact (fNeg x ⟨hI,h.2⟩).ne
      · exact (fPos x (h0.trans h.1)).ne'
    have hD : DifferentiableAt ℝ (fun u => g u/f u) x :=
      ((hg.contDiffAt (isOpen_Ioi.mem_nhds hI)).differentiableAt (by simp)).div
        ((hf.contDiffAt (isOpen_Ioi.mem_nhds hI)).differentiableAt (by simp)) hF
    exact hD
  · intro x hx
    exact hLeftThreshold x ⟨ha.trans hx.1,hx.2⟩
  · intro x hx
    exact hRightThreshold x hx.1

end Perko.OneRoot.ZhangRE
