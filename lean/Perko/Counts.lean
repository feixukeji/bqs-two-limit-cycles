import Perko.Dynamics

namespace Perko
open Set

/-- A total-cardinality characterization: an infinite set cannot pass the
geometric triple test. In contrast, ncard alone is zero for infinite sets. -/
theorem atMostTwo_iff_encard_le_two {α : Type*} (P : α → Prop) :
    AtMostTwo P ↔ ({a | P a} : Set α).encard ≤ 2 := by
  classical
  constructor
  · intro h
    by_cases existsP : ∃ x, P x
    · obtain ⟨x,hx⟩ := existsP
      by_cases other : ∃ y, P y ∧ y ≠ x
      · obtain ⟨y,hy,hne⟩ := other
        have sub : {a | P a} ⊆ ({x,y}: Set α) := by
          intro z hz
          rcases h x y z hx hy hz with wh|wh|wh
          · exact (hne wh.symm).elim
          · exact .inl wh.symm
          · exact .inr wh.symm
        exact (encard_le_encard sub).trans (by norm_num [encard_insert_of_notMem, hne.symm])
      · have sub : {a | P a} ⊆ ({x} : Set α) := by
          intro y hy; by_contra hn; exact other ⟨y,hy,hn⟩
        exact (encard_le_encard sub).trans (by simp)
    · have he : {a | P a} = ∅ := eq_empty_iff_forall_notMem.mpr (fun x hx => existsP ⟨x,hx⟩)
      simp [he]
  · intro h x y z hx hy hz
    by_contra! hn
    have sub : ({x,y,z} : Set α) ⊆ {a | P a} := by
      intro t ht; simp only [mem_insert_iff,mem_singleton_iff] at ht
      rcases ht with rfl|rfl|rfl <;> assumption
    have hsize := (encard_le_encard sub).trans h
    have ex : x ∉ ({y,z} : Set α) := by simpa only [mem_insert_iff,mem_singleton_iff,not_or] using (show x ≠ y ∧ x ≠ z from ⟨hn.1,hn.2.1⟩)
    have ey : y ∉ ({z} : Set α) := hn.2.2
    rw [encard_insert_of_notMem ex, encard_insert_of_notMem ey, encard_singleton] at hsize
    norm_num at hsize

end Perko
