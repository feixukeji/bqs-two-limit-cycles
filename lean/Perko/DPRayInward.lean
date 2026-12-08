import Perko.DPFormIIINecessary

namespace Perko.NormalForms

open Set
open scoped Topology

/-- Strictly inward sides trap a forward orbit in the left half-strip,
where a uniform negative horizontal speed contradicts forward boundedness. -/
theorem dp_attracting_halfstrip_no_forwardBounded {X : Field}
    {m a A k : ℝ} (ha : a < A) (hk : 0 < k)
    (hxd : ∀ x ≤ m, ∀ y ∈ Icc a A, (X (x,y)).1 ≤ -k)
    (hlow : ∀ x ≤ m, 0 < (X (x,a)).2)
    (hhigh : ∀ x ≤ m, (X (x,A)).2 < 0) :
    ¬ ForwardBounded X := by
  intro hB
  obtain ⟨⟨γ,h0,hsol⟩,hBound⟩ := hB (m-1,(a+A)/2)
  let x (t : ℝ) := (γ t).1
  let y (t : ℝ) := (γ t).2
  let dx (t : ℝ) := (X (x t,y t)).1
  let dy (t : ℝ) := (X (x t,y t)).2
  have hC : ContinuousOn γ (Ici 0) := fun t ht => (hsol t ht).continuousWithinAt
  have hS (t : ℝ) (ht : 0 < t) : HasDerivAt γ (X (γ t)) t :=
    (hsol t ht.le).hasDerivAt (Ici_mem_nhds ht)
  have hDx (t : ℝ) (ht : 0 < t) : HasDerivAt x (dx t) t := (hS t ht).fst
  have hDy (t : ℝ) (ht : 0 < t) : HasDerivAt y (dy t) t := (hS t ht).snd
  let f : Fin 3 → ℝ → ℝ := ![fun t => x t-m,fun t => a-y t,fun t => y t-A]
  let D : Fin 3 → ℝ → ℝ := ![dx,fun t => -dy t,dy]
  have hs := dp_forward_barriers (f:=f) (D:=D)
    (fun i => by
      fin_cases i
      · exact hC.fst.sub continuousOn_const
      · exact continuousOn_const.sub hC.snd
      · exact hC.snd.sub continuousOn_const)
    (fun i t ht => by
      fin_cases i
      · exact (hDx t ht).sub_const m
      · exact (hDy t ht).const_sub a
      · exact (hDy t ht).sub_const A)
    (fun i => by
      fin_cases i <;> dsimp [f,x,y] <;> rw [h0] <;> dsimp <;> linarith)
    (fun t _ all i hi => by
      have hL : x t ≤ m := sub_nonpos.mp (all 0)
      have hY : y t ∈ Icc a A := ⟨sub_nonpos.mp (all 1),sub_nonpos.mp (all 2)⟩
      fin_cases i
      · exact (hxd (x t) hL (y t) hY).trans_lt (neg_lt_zero.mpr hk)
      · change a-y t=0 at hi
        have he : y t=a := (sub_eq_zero.mp hi).symm
        exact neg_neg_of_pos (show 0 < dy t by dsimp only [dy]; rw [he]; exact hlow _ hL)
      · change y t-A=0 at hi
        have he : y t=A := sub_eq_zero.mp hi
        change dy t < 0
        dsimp only [dy]
        rw [he]
        exact hhigh _ hL)
  let β : ℝ → Plane := fun t => (-x t,y t)
  have hBc : ContinuousOn β (Ici 0) := hC.fst.neg.prodMk hC.snd
  have hBd (t : ℝ) (ht : 0 < t) : HasDerivAt (fun u => (β u).1) (-dx t) t :=
    (hDx t ht).neg
  obtain ⟨B,hBγ⟩ := hBound γ ⟨h0,hsol⟩
  apply dp_no_bounded_linear_growth hBc hBd hk _ ⟨B,?_⟩
  · intro t ht
    have hx : x t ≤ m := sub_nonpos.mp (hs t ht.le 0).le
    have hy : y t ∈ Icc a A := ⟨sub_nonpos.mp (hs t ht.le 1).le,sub_nonpos.mp (hs t ht.le 2).le⟩
    simpa only [neg_neg] using neg_le_neg (hxd (x t) hx (y t) hy)
  · intro t ht
    simpa [β,x,y,Prod.norm_def] using hBγ t ht

end Perko.NormalForms
