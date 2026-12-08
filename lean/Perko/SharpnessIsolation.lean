import Perko.SharpnessWells
import Perko.AllPeriodicOneRoot

namespace Perko.SharpnessWitness
open Set NormalForms Transport
noncomputable section
set_option maxRecDepth 4096

private theorem witness_row : Chart.Row (1:ℝ) (1/16) (46/15) (-1) (15/16) 1 (31/15) := by
  apply Or.inr
  norm_num

private theorem witness_lin : b-1-1*c = -(1/16+46/15) := by norm_num [b,c,eps]
private theorem witness_det : -1*e-1*b = (1/16)*(46/15) := by norm_num [e,b,eps]
private theorem witness_cpos : 0 < c := by norm_num [c,eps]

private theorem lower_image {C : Set Plane} (hC : IsPeriodicOrbit X C)
    (hlo : ∀ z ∈ C, z.2<1/16) :
    OneRoot.IsPeriodicOrbitIn (lienard (minusG 1 (15/16) (31/15))
      (minusK 1 (15/16) (31/15) c)) {p | 15/16<p.1} (Chart.map e c 1 (-1) 1 '' C) := by
  have hs (z : Plane) (hz : z∈C) : 0<(-1:ℝ)*(z.2-1) := by
    linarith [hlo z hz]
  have hI : Chart.map e c 1 (-1) 1 '' C ⊆ {p | 15/16<p.1} := by
    rintro _ ⟨z,hz,rfl⟩
    have hh := hlo z hz
    change 15/16 < (-1:ℝ)*(z.2-1)/1
    linarith
  have heq (z : Plane) (hz : z ∈ {p : Plane | 15/16<p.1}) :
      lienard (Chart.G 1 (1/16) (46/15) (-1) 1) (Chart.K 1 e c 1 (-1) 1) z =
        lienard (minusG 1 (15/16) (31/15)) (minusK 1 (15/16) (31/15) c) z := by
    have hpos : 0<z.1 := (by norm_num : (0:ℝ)<15/16).trans hz
    obtain ⟨hg,_,hk,_⟩ :=
      field_in_chart witness_row zero_lt_one witness_lin witness_det z.1 hpos
    unfold lienard
    rw [hg,hk]
    simp
  have hp := Chart.periodic_image (Or.inr rfl) zero_lt_one witness_lin witness_det hs hC
  exact ⟨(OneRoot.periodic_congr_on heq hI).mp hp,hI⟩

private theorem upper_image {C : Set Plane} (hC : IsPeriodicOrbit X C)
    (hhi : ∀ z ∈ C, 1<z.2) :
    OneRoot.IsPeriodicOrbitIn (lienard (plusG 1 (15/16) (31/15))
      (plusK 1 (15/16) (31/15) c)) {p | 0<p.1} (Chart.map e c 1 1 1 '' C) := by
  have hs (z : Plane) (hz : z∈C) : 0<(1:ℝ)*(z.2-1) := by
    linarith [hhi z hz]
  have hI : Chart.map e c 1 1 1 '' C ⊆ {p | 0<p.1} := by
    rintro _ ⟨z,hz,rfl⟩
    exact div_pos (hs z hz) zero_lt_one
  have heq (z : Plane) (hz : z ∈ {p : Plane | 0<p.1}) :
      lienard (Chart.G 1 (1/16) (46/15) 1 1) (Chart.K 1 e c 1 1 1) z =
        lienard (plusG 1 (15/16) (31/15)) (plusK 1 (15/16) (31/15) c) z := by
    obtain ⟨_,hg,_,hk⟩ := field_in_chart witness_row zero_lt_one witness_lin witness_det z.1 hz
    norm_num at hg hk
    unfold lienard
    rw [hg,hk]
  have hp := Chart.periodic_image (Or.inl rfl) zero_lt_one witness_lin witness_det hs hC
  exact ⟨(OneRoot.periodic_congr_on heq hI).mp hp,hI⟩

theorem two_isolated : ∃ C D : Set Plane, IsLimitCycle X C ∧ IsLimitCycle X D ∧ C ≠ D := by
  obtain ⟨C,D,hC,hD,hlo,hhi,hne⟩ := two_separated_periodic_strong
  have hlo' (z : Plane) (hz : z∈C) : z.2<1/16 := (hlo z hz).trans (by norm_num)
  have hhi' (z : Plane) (hz : z∈D) : 1<z.2 := (by norm_num : (1:ℝ)<2).trans (hhi z hz)
  refine ⟨C,D,?_,?_,hne⟩
  · refine ⟨hC,{z | z.2<1/16},isOpen_lt continuous_snd continuous_const,hlo',?_⟩
    intro E hE hsub
    apply Set.image_injective.mpr (Chart.inj (e:=e) (c:=c) (d:=1) (σ:=(-1)) (h:=1) (by norm_num) (by norm_num))
    exact lower_periodic_unique (d:=1) (a:=15/16) (h:=31/15) (by norm_num) (by norm_num) (by norm_num) witness_cpos
      _ _ (lower_image hE (fun z hz => hsub hz)) (lower_image hC hlo')
  · refine ⟨hD,{z | 1<z.2},isOpen_lt continuous_const continuous_snd,hhi',?_⟩
    intro E hE hsub
    apply Set.image_injective.mpr (Chart.inj (e:=e) (c:=c) (d:=1) (σ:=1) (h:=1) (by norm_num) (by norm_num))
    have hn : 0<Section7.normalH 1 (15/16) (31/15) c := by norm_num [Section7.normalH,c,eps]
    exact upper_periodic_unique (d:=1) (a:=15/16) (h:=31/15) (by norm_num) (by norm_num) (by norm_num) witness_cpos hn
      _ _ (upper_image hE (fun z hz => hsub hz)) (upper_image hD hhi')

def system : System :=
  ⟨⟨0,-1,b,0,0,1⟩, ⟨0,1,e,0,-1,c⟩⟩

theorem system_field : system.field = X := by
  funext z
  unfold system System.field Quad.eval X formIII
  apply Prod.ext <;> simp <;> ring

theorem system_quadratic : system.quadratic := by
  exact Or.inl (Or.inr (Or.inr one_ne_zero))

theorem exists_quadratic_two_isolated (h : ForwardBounded X) :
    ∃ s : System, s.quadratic ∧ ForwardBounded s.field ∧
      ∃ C D : Set Plane, IsLimitCycle s.field C ∧ IsLimitCycle s.field D ∧ C ≠ D := by
  refine ⟨system,system_quadratic,?_,?_⟩ <;> rw [system_field]
  · exact h
  · exact two_isolated

end
end Perko.SharpnessWitness
