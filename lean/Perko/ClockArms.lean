import Perko.EqualLevel

namespace Perko.Geometry
open Set Filter
open scoped Topology

def dir (b : Bool) : ℝ := if b then 1 else -1

/-- A signed time segment of the upper-nest system from the vertical section
to one turning point. The segment may traverse actual time backwards. -/
structure ClockArm (d a h c : ℝ) (side positive : Bool) where
  T : ℝ
  T_pos : 0 < T
  z : ℝ → ℝ
  v : ℝ → ℝ
  z_cont : ContinuousOn z (Icc 0 T)
  v_cont : ContinuousOn v (Icc 0 T)
  z_pos : ∀ t ∈ Icc 0 T, 0 < z t
  onSection : z 0 = h
  atTurn : v T = 0
  flank : ∀ t ∈ Ioo 0 T, if side then h < z t else z t < h
  sign : ∀ t ∈ Ico 0 T, if positive then 0 < v t else v t < 0
  odeZ : ∀ t ∈ Ioo 0 T, HasDerivAt z (dir side * dir positive * (z t * v t)) t
  odeV : ∀ t ∈ Ioo 0 T, HasDerivAt v (dir side * dir positive *
    (-restoring (d*a) (d+a) h (z t) + gain c (d*a) h (z t) * v t)) t

noncomputable def ClockArm.endpoint {d a h c : ℝ} {side positive : Bool}
    (q : ClockArm d a h c side positive) : ℝ :=
  potential (d*a) (d+a) h (q.z q.T) - potential (d*a) (d+a) h h

set_option maxHeartbeats 900000 in
/-- Every raw time arm gives an energy arm. This proves the continuity at both
endpoints, including at the turning point where the inverse need not be differentiable. -/
theorem ClockArm.toEnergy {d a h c : ℝ} {side positive : Bool}
    (q : ClockArm d a h c side positive) (hd : 0 < d) (ha : 0 < a) :
    0 < q.endpoint ∧
      ∃ arm : EnergyArm d a h c q.endpoint side positive, arm.speed 0 = q.v 0 := by
  let T := q.T
  let G := potential (d*a) (d+a) h
  let g := restoring (d*a) (d+a) h
  let K := gain c (d*a) h
  let κ := dir side * dir positive
  let E (t : ℝ) := G (q.z t) - G h
  have hT : 0 < T := q.T_pos
  have ht0 : (0:ℝ) ∈ Icc 0 T := ⟨le_rfl,hT.le⟩
  have htT : T ∈ Icc 0 T := ⟨hT.le,le_rfl⟩
  have he0 : E 0 = 0 := by simp [E,q.onSection]
  have heT : E T = q.endpoint := rfl
  have hZ (t : ℝ) (ht : t ∈ Ioo 0 T) : 0 < q.z t :=
    q.z_pos t ⟨ht.1.le,ht.2.le⟩
  have hEc : ContinuousOn E (Icc 0 T) := by
    have hGc : ContinuousOn G (Ioi (0:ℝ)) := by
      intro z hz
      exact (hasDerivAt_potential hz).continuousAt.continuousWithinAt
    exact (hGc.comp q.z_cont q.z_pos).sub continuousOn_const
  have hEd (t : ℝ) (ht : t ∈ Ioo 0 T) :
      HasDerivAt E (κ * (g (q.z t) * q.v t)) t := by
    have h := (((hasDerivAt_potential (s:=d*a) (t:=d+a) (h:=h) (hZ t ht)).comp
      t (q.odeZ t ht)).sub_const (G h))
    convert h using 1
    · rfl
    · change κ * (g (q.z t) * q.v t) =
        g (q.z t) / q.z t * (κ * (q.z t * q.v t))
      field_simp [(hZ t ht).ne']
  have hG (t : ℝ) (ht : t ∈ Ioo 0 T) : 0 < dir side * g (q.z t) := by
    have hz := hZ t ht
    have hp : 0 < q.z t + (d+a) + d*a/q.z t := by positivity
    have hflank := q.flank t ht
    cases side <;> simp only [Bool.false_eq_true, ↓reduceIte] at hflank
    · have hg : g (q.z t) < 0 := mul_neg_of_neg_of_pos (sub_neg.mpr hflank) hp
      simpa [dir] using neg_pos.mpr hg
    · have hg : 0 < g (q.z t) := mul_pos (sub_pos.mpr hflank) hp
      simpa [dir] using hg
  have hV (t : ℝ) (ht : t ∈ Ioo 0 T) : 0 < dir positive * q.v t := by
    have hv := q.sign t ⟨ht.1.le,ht.2⟩
    cases positive <;> simp only [Bool.false_eq_true, ↓reduceIte] at hv
    · simpa [dir] using neg_pos.mpr hv
    · simpa [dir] using hv
  have hEpos (t : ℝ) (ht : t ∈ Ioo 0 T) : 0 < κ * (g (q.z t) * q.v t) := by
    have hid : κ * (g (q.z t) * q.v t) =
        (dir side * g (q.z t)) * (dir positive * q.v t) := by dsimp [κ]; ring
    rw [hid]
    exact mul_pos (hG t ht) (hV t ht)
  have hm : StrictMonoOn E (Icc 0 T) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc 0 T) hEc
    intro t ht
    rw [interior_Icc] at ht
    rw [(hEd t ht).deriv]
    exact hEpos t ht
  have hEnd : 0 < q.endpoint := by
    have h := hm ht0 htT hT
    rwa [he0,heT] at h
  let Ef (t : Icc (0:ℝ) T) : Icc (0:ℝ) q.endpoint :=
    ⟨E t, by
      constructor
      · calc
          0 = E 0 := he0.symm
          _ ≤ E t := hm.monotoneOn ht0 t.2 t.2.1
      · rw [← heT]
        exact hm.monotoneOn t.2 htT t.2.2⟩
  have hEi : Function.Injective Ef := by
    intro x y h
    apply Subtype.ext
    exact hm.injOn x.2 y.2 (congrArg Subtype.val h)
  have hEs : Function.Surjective Ef := by
    intro x
    obtain ⟨t,ht,he⟩ := intermediate_value_Icc hT.le hEc
      (show x.1 ∈ Icc (E 0) (E T) by rw [he0,heT]; exact x.2)
    exact ⟨⟨t,ht⟩, Subtype.ext he⟩
  let eq := Equiv.ofBijective Ef ⟨hEi,hEs⟩
  have heqC : Continuous eq := by
    change Continuous Ef
    apply Continuous.subtype_mk _
    exact continuousOn_iff_continuous_domRestrict.mp hEc
  let : CompactSpace (Icc (0:ℝ) T) := isCompact_iff_compactSpace.mp isCompact_Icc
  let hom := heqC.homeoOfEquivCompactToT2
  let time (e : ℝ) : ℝ := if he : e ∈ Icc 0 q.endpoint then
    (hom.symm ⟨e,he⟩ : ℝ) else 0
  have htime (e : ℝ) (he : e ∈ Icc 0 q.endpoint) : time e ∈ Icc 0 T := by
    simp only [time,dite_eq_left he]
    exact (hom.symm ⟨e,he⟩).2
  have htimeE (e : ℝ) (he : e ∈ Icc 0 q.endpoint) : E (time e) = e := by
    simp only [time,dite_eq_left he]
    exact congrArg Subtype.val (hom.apply_symm_apply ⟨e,he⟩)
  have htime0 : time 0 = 0 :=
    hm.injOn (htime 0 ⟨le_rfl,hEnd.le⟩) ht0
      ((htimeE 0 ⟨le_rfl,hEnd.le⟩).trans he0.symm)
  have htimeT : time q.endpoint = T :=
    hm.injOn (htime q.endpoint ⟨hEnd.le,le_rfl⟩) htT
      ((htimeE q.endpoint ⟨hEnd.le,le_rfl⟩).trans heT.symm)
  have htimeI (e : ℝ) (he : e ∈ Ioo 0 q.endpoint) : time e ∈ Ioo 0 T := by
    have he' : e ∈ Icc 0 q.endpoint := ⟨he.1.le,he.2.le⟩
    have h := htime e he'
    have hE := htimeE e he'
    rcases lt_or_eq_of_le h.1 with h0|h0
    · rcases lt_or_eq_of_le h.2 with h1|h1
      · exact ⟨h0,h1⟩
      · rw [h1,heT] at hE
        exact False.elim (he.2.ne hE.symm)
    · rw [← h0, he0] at hE
      exact False.elim (he.1.ne' hE.symm)
  have htc : ContinuousOn time (Icc 0 q.endpoint) := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    have H : Continuous (fun e : Icc (0:ℝ) q.endpoint => (hom.symm e : ℝ)) :=
      continuous_subtype_val.comp hom.symm.continuous
    convert H using 1
    ext e
    change time (e : ℝ) = (hom.symm e : ℝ)
    simp only [time, dite_eq_left e.2]
  have hDiff (e : ℝ) (he : e ∈ Ioo 0 q.endpoint) :
      HasDerivAt time (κ * (g (q.z (time e)) * q.v (time e)))⁻¹ e := by
    have he' : e ∈ Icc 0 q.endpoint := ⟨he.1.le,he.2.le⟩
    have hn := Icc_mem_nhds he.1 he.2
    exact HasDerivAt.of_local_left_inverse
      ((htc e he').continuousAt hn) (hEd _ (htimeI e he))
      (hEpos _ (htimeI e he)).ne' (Filter.mem_of_superset hn (fun x hx => htimeE x hx))
  refine ⟨hEnd, ⟨⟨q.z ∘ time, q.v ∘ time, q.v_cont.comp htc htime, ?_, ?_,
    ?_, ?_, ?_, ?_⟩, ?_⟩⟩
  · intro e he
    have he' : e ∈ Icc 0 q.endpoint := ⟨he.1,he.2.le⟩
    have h := htime e he'
    have hlt : time e < T := lt_of_le_of_ne h.2 (fun hEq => by
      have hE := htimeE e he'
      rw [hEq,heT] at hE
      exact he.2.ne hE.symm)
    exact q.sign _ ⟨h.1,hlt⟩
  · simpa only [Function.comp_apply, htimeT] using q.atTurn
  · intro e he
    exact hZ _ (htimeI e he)
  · intro e he
    exact q.flank _ (htimeI e he)
  · intro e he
    have h := htimeE e ⟨he.1.le,he.2.le⟩
    dsimp [E] at h
    exact sub_eq_iff_eq_add'.mp h
  · intro e he
    have ht := htimeI e he
    have h := (q.odeV _ ht).comp e (hDiff e he)
    have hg0 : g (q.z (time e)) ≠ 0 :=
      (mul_ne_zero_iff.mp (hG _ ht).ne').2
    have hv0 : q.v (time e) ≠ 0 :=
      (mul_ne_zero_iff.mp (hV _ ht).ne').2
    have hκ : κ ≠ 0 := by dsimp [κ]; cases side <;> cases positive <;> norm_num [dir]
    convert h using 1
    change K (q.z (time e)) / g (q.z (time e)) - 1 / q.v (time e) =
      (κ * (-g (q.z (time e)) + K (q.z (time e)) * q.v (time e))) *
        (κ * (g (q.z (time e)) * q.v (time e)))⁻¹
    field_simp [hg0,hv0,hκ]; ring
  · simp [htime0]

/-- Periodic orbit geometry only has to produce four signed time segments
with matching positions at turns and matching velocities at the section. -/
theorem no_sharedClockArms {d a h c : ℝ} (hd : 0 < d) (ha : 0 < a)
    (hc : c ≤ 2) (hB : c*h ≤ 1+d*a)
    (lp : ClockArm d a h c false true) (rp : ClockArm d a h c true true)
    (ln : ClockArm d a h c false false) (rn : ClockArm d a h c true false)
    (hleft : lp.z lp.T = ln.z ln.T) (hright : rp.z rp.T = rn.z rn.T)
    (hplus : lp.v 0 = rp.v 0) (hminus : ln.v 0 = rn.v 0) : False := by
  obtain ⟨hL, la, hl⟩ := lp.toEnergy hd ha
  obtain ⟨hR, ra, hr⟩ := rp.toEnergy hd ha
  obtain ⟨_, lb, hlb⟩ := ln.toEnergy hd ha
  obtain ⟨_, rb, hrb⟩ := rn.toEnergy hd ha
  have hLe : ln.endpoint = lp.endpoint := by simp [ClockArm.endpoint,hleft]
  have hRe : rn.endpoint = rp.endpoint := by simp [ClockArm.endpoint,hright]
  revert lb rb
  rw [hLe,hRe]
  intro lb hlb rb hrb
  exact no_sharedTurningEnergyArms hd ha hc hB hL hR la ra lb rb
    (hl.trans (hplus.trans hr.symm)) (hlb.trans (hminus.trans hrb.symm))

end Perko.Geometry
