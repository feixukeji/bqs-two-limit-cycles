import Perko.AxisPhysicalWitness

/-! Construct the analytic physical width chart from an actual compact
transversal half-trajectory and its peak. -/

namespace Perko.StandardAnalyticFlow

open Perko.Standard Perko.Residues
open Set Filter
open scoped Topology ContDiff

structure PhysicalAxisGerms
    {s j k η ξ a b p0 : ℝ} {z : ℝ → ℝ} (T : TimedAxisArc s j k η ξ a b p0 z) where
  flow : Plane × ℝ → Plane
  continuous : Continuous flow
  initial : ∀ x, flow (x,0)=x
  actual : ∀ t ∈ Icc T.lo T.hi, flow ((p0,0),t)=T.γ t
  analytic_at : ∀ t ∈ Icc T.lo T.hi, ContDiffAt ℝ ω flow ((p0,0),t)
  ode : ∀ t ∈ Icc T.lo T.hi, ∀ᶠ q in 𝓝 (((p0,0):Plane),t),
    HasDerivAt (fun u => flow (q.1,u)) (standardField s j k η ξ (flow q)) q.2
  lower : PhysicalEndpointGerm flow k η ξ 1 p0 (T.clock a)
  upper : PhysicalEndpointGerm flow k η ξ 1 p0 (T.clock b)
  lowerEq : lower.ordinate (1,p0)=a
  upperEq : upper.ordinate (1,p0)=b
  width : PhysicalWidthGerm (primitiveF k η ξ) lower.ordinate upper.ordinate 1 p0

/-- Construct the actual axis physical germs and their width chart
from a genuine compact timed half-trajectory. -/
theorem axis_germs_of_timed_arc
    {s j k η ξ a b p0 : ℝ} {z : ℝ → ℝ} (T : TimedAxisArc s j k η ξ a b p0 z)
    (hs : 0<s) (ha : a<0) (hb : 0<b)
    (hEnds : z a=1 ∧ z b=1) (hg : g s j p0≠0) :
    Nonempty (PhysicalAxisGerms T) := by
  obtain ⟨f,hfc,hInit,hActual,hReg,hOde⟩ := compact_physical_family T.lo_neg T.hi_pos
    T.continuous (fun t ht => hs.trans (T.positions t ht)) T.trueODE
  rw [T.peak] at hActual hReg hOde
  simp only [sub_zero] at hActual hReg hOde
  have hab := ha.trans hb
  have hlo : a ∈ Icc a b := ⟨le_rfl,hab.le⟩
  have hhi : b ∈ Icc a b := ⟨hab.le,le_rfl⟩
  have hτa := T.clock_mem a hlo
  have hτb := T.clock_mem b hhi
  have hPos (t : ℝ) (ht : t ∈ Icc T.lo T.hi) : 0 < (f ((p0,0),t)).1 := by
    rw [hActual t ht]
    exact hs.trans (T.positions t ht)
  have haF : f ((p0,0),T.clock a)=(1,a) := by
    rw [hActual _ hτa, T.realizes a hlo,hEnds.1]
    simp [primitiveF]
  have hbF : f ((p0,0),T.clock b)=(1,b) := by
    rw [hActual _ hτb, T.realizes b hhi,hEnds.2]
    simp [primitiveF]
  have haV : (f ((p0,0),T.clock a)).2 ≠ 0 := by rw [haF]; exact ha.ne
  have hbV : (f ((p0,0),T.clock b)).2 ≠ 0 := by rw [hbF]; exact hb.ne'
  have ha0 := physical_endpoint_germ_from_compact (s:=s) (j:=j) (k:=k) (η:=η) (ξ:=ξ)
    ⟨T.lo_neg.le,T.hi_pos.le⟩ hτa hInit hReg hOde hPos haV
  have hb0 := physical_endpoint_germ_from_compact (s:=s) (j:=j) (k:=k) (η:=η) (ξ:=ξ)
    ⟨T.lo_neg.le,T.hi_pos.le⟩ hτb hInit hReg hOde hPos hbV
  dsimp only at ha0 hb0
  rw [haF] at ha0
  rw [hbF] at hb0
  obtain ⟨L,ca,hca,haD⟩ := ha0
  obtain ⟨U,cb,hcb,hbD⟩ := hb0
  have hLe : L.ordinate (1,p0)=a := by
    rw [L.ordinateAt,haF]
    simp [primitiveF]
  have hUe : U.ordinate (1,p0)=b := by
    rw [U.ordinateAt,hbF]
    simp [primitiveF]
  have hOpp : L.ordinateDeriv*U.ordinateDeriv<0 := by
    change L.ordinateDeriv=ca*g s j p0/a at haD
    change U.ordinateDeriv=cb*g s j p0/b at hbD
    rw [haD,hbD,←mul_div_mul_comm]
    have hNum : 0 < (ca*g s j p0)*(cb*g s j p0) := by
      rw [show (ca*g s j p0)*(cb*g s j p0)=(ca*cb)*(g s j p0*g s j p0) by ring]
      exact mul_pos (mul_pos hca hcb) (mul_self_pos.mpr hg)
    exact div_neg_of_pos_of_neg hNum (mul_neg_of_neg_of_pos ha hb)
  obtain ⟨W⟩ := physical_width_of_endpoint_germs
    (F := primitiveF k η ξ) (primitive_contDiffAt (by norm_num : (1:ℝ)≠0))
    L.ordinateReg U.ordinateReg L.ordinatePeakDer U.ordinatePeakDer hOpp
  exact ⟨⟨f,hfc,hInit,hActual,hReg,hOde,L,U,hLe,hUe,W⟩⟩

end Perko.StandardAnalyticFlow
