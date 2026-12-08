import Perko.Transport
import Perko.EdgeCases
import Perko.CoppelRECase9

namespace Perko.CaseNine
open Set NormalForms Chart
noncomputable section

theorem original_case9 {q b d e c S B σ ℓ h r : ℝ} (row : Row d S B σ ℓ h r)
    (hq : 0 < q) (hℓ : 0 < ℓ) (hℓh : ℓ < h) (hr : 0 < r) (hk : σ*c < 0)
    (hc : |c| < 2) (hL : b-d-q*c = -(S+B)) (hD : -q*e-d*b = S*B)
    (hH : Section7.normalH (h/q) (ℓ/q) (r/q) (-σ*c) ≤ 0)
    (hT : 0 < Section7.normalTB (h/q) (ℓ/q) (r/q) (-σ*c)) :
    AtMostOne (IsLimitCycle (formIII (-q) b d e c)) := by
  intro C D hC hD'
  have cp : 0 < -σ*c := by linarith
  have hh := div_pos (hℓ.trans hℓh) hq
  have ha := div_pos hℓ hq
  have hr' := div_pos hr hq
  have hs := row.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)
  have hs' : -σ ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
  have hcs : |-σ*c| < 2 := by rcases hs with rfl|rfl <;> simpa using hc
  have simp (A : Set Plane) (hA : IsLimitCycle (formIII (-q) b d e c) A) :=
    (Transport.original_split row hq hℓ hℓh hr hL hD hA).resolve_left
      (fun hl => Transport.lower_empty hh ha hr' cp hH hl.2 hl.1.1)
  apply Set.image_injective.mpr (inj (e := e) (c := c) (d := d) hs' hq.ne')
  have H₀ : (h/q+ℓ/q)^2*(r/q) ≤ h/q+ℓ/q+(-σ*c)*(h/q*(ℓ/q)) := by
    unfold Section7.normalH at hH
    linarith
  have T₀ : 1+h/q*(ℓ/q) < (-σ*c)*(r/q) := by
    unfold Section7.normalTB at hT
    linarith
  exact Perko.CoppelRE.case9_upper_count ha hh hr' cp (lt_of_abs_lt hcs) H₀ T₀ _ _
    (simp C hC) (simp D hD')

end
end Perko.CaseNine
