import Perko.NormalForms

namespace Perko.NormalForms
open Set
noncomputable section

/-- An affine change of coordinates preserves forward boundedness when
the time multiplier is one. This is used for translations and basis changes. -/
theorem AffineTime.forwardBounded_one {X Y : Field} (h : AffineTime X Y)
    (h₁ : h.r=1) (hB : ForwardBounded X) : ForwardBounded Y := by
  let F := fun z => h.A z+h.b
  let G := fun w => h.A.symm (w-h.b)
  have hFG (w : Plane) : F (G w)=w := by simp [F,G]
  have hGF (z : Plane) : G (F z)=z := by simp [F,G]
  have hEq (z : Plane) : h.A (X z)=Y (F z) := by simpa [F,h₁] using h.fieldEq z
  have hEq' (w : Plane) : h.A.symm (Y w)=X (G w) := by
    rw [← hFG w,← hEq,h.A.symm_apply_apply]
    rw [hGF]
  intro w
  obtain ⟨⟨γ,hγ⟩,hbound⟩ := hB (G w)
  refine ⟨⟨fun t => F (γ t),?_⟩,?_⟩
  · refine ⟨?_,?_⟩
    · change F (γ 0)=w
      rw [hγ.1,hFG]
    · intro t ht
      have hh := (h.A.toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt t (hγ.2 t ht)).add_const h.b
      change HasDerivWithinAt (fun t => F (γ t)) (h.A (X (γ t))) (Ici 0) t at hh
      rwa [hEq] at hh
  · intro δ hδ
    let ξ := fun t => G (δ t)
    have hξ : ForwardFrom X (G w) ξ := by
      refine ⟨?_,?_⟩
      · change G (δ 0)=G w
        rw [hδ.1]
      · intro t ht
        have hh := h.A.symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt t
          ((hδ.2 t ht).sub_const h.b)
        change HasDerivWithinAt ξ (h.A.symm (Y (δ t))) (Ici 0) t at hh
        rwa [hEq'] at hh
    obtain ⟨R,hR⟩ := hbound ξ hξ
    refine ⟨‖h.A.toContinuousLinearMap‖*R+‖h.b‖,?_⟩
    intro t ht
    have hδt : δ t=F (ξ t) := (hFG (δ t)).symm
    rw [hδt]
    calc
      ‖F (ξ t)‖ ≤ ‖h.A (ξ t)‖+‖h.b‖ := norm_add_le _ _
      _ ≤ ‖h.A.toContinuousLinearMap‖*‖ξ t‖+‖h.b‖ :=
        add_le_add (h.A.toContinuousLinearMap.le_opNorm (ξ t)) le_rfl
      _ ≤ ‖h.A.toContinuousLinearMap‖*R+‖h.b‖ :=
        add_le_add (mul_le_mul_of_nonneg_left (hR t ht) (norm_nonneg _)) le_rfl

end
end Perko.NormalForms

