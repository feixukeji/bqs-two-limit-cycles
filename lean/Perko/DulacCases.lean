import Perko.Dulac
import Perko.Cases

namespace Perko
open Set

theorem open_exists_fst_ne (V : Set Plane) (hV : IsOpen V) (hn : V.Nonempty) (r : ℝ) :
    ∃ p ∈ V, p.1 ≠ r := by
  by_contra! h
  have hopen : IsOpen (Prod.fst '' V) := isOpenMap_fst V hV
  have heq : Prod.fst '' V = ({r} : Set ℝ) := (hn.image _).subset_singleton_iff.mp (by
    rintro _ ⟨x, hx, rfl⟩
    exact h x hx)
  exact not_isOpen_singleton r (heq ▸ hopen)

/-- Table 1, case 4, *in the field (7.1) itself*. The same constant J can
be used in the original variable z, since the two expressions for the
modified divergence differ by the strictly positive factor z. -/
theorem case4_no_periodic {s j k m w η ξ : ℝ} (hk : 0 < k) (hs : 0 < s) (hs1 : s < 1)
    (hj : 0 < j) (hη : 1 ≤ η) (hξ : η < ξ)
    (hn : ∀ z : ℝ, k*z^2-m*z+w = k*(z-η)*(z-ξ)) {C : Set Plane}
    (hC : ∀ p ∈ C, s < p.1) :
    ¬IsPeriodicOrbit (lienard (normalRest s j) (fun z => (k*z^2-m*z+w)/z^2)) C := by
  let b := fun z : ℝ => (k*z^2-m*z+w)/z^2
  obtain ⟨t,_,ht⟩ := Section7.case4_sign k m w s j η ξ hk hs hs1 hj hη hξ hn
  let D := fun p : Plane => b p.1 + t*normalRest s j p.1
  have hB (z : ℝ) (hz : 0 < z) :
      z*(b z+t*normalRest s j z) = k*z-m+w/z+t*((z-1)*(z-s)*(z+j)/z) := by
    dsimp [b,normalRest]
    field_simp
  have hG : ContDiffOn ℝ 1 (normalRest s j) (Ioi s) := by
    intro z hz
    have h0 : z ≠ 0 := (hs.trans hz).ne'
    unfold normalRest
    fun_prop (disch := positivity)
  have hb : ContDiffOn ℝ 1 b (Ioi s) := by
    intro z hz
    have h0 : z ≠ 0 := (hs.trans hz).ne'
    dsimp [b]
    fun_prop (disch := positivity)
  apply lemma3_1 isOpen_Ioi (convex_Ioi _) nonempty_Ioi hG hb (J := fun _ => t) contDiffOn_const D _ _ _ hC
  · intro p
    simp [D]
  · left
    intro p hp
    exact nonneg_of_mul_nonneg_right ((hB _ (hs.trans hp)).symm ▸ (ht _ (hs.trans hp)).1) (hs.trans hp)
  · intro V ho hn hsub
    obtain ⟨p,hp,hp1⟩ := open_exists_fst_ne V ho hn 1
    have hz := hs.trans (hsub p hp)
    have hp0 := (ht _ hz).2 hp1
    rw [← hB _ hz] at hp0
    exact ⟨p,hp,(pos_of_mul_pos_right hp0 hz.le).ne'⟩

end Perko
