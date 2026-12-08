import Perko.ZhangREPeriod
import Perko.TimeChange
import Perko.ReturnPeriodSign

namespace Perko.OneRoot.ZhangRE

open Perko.Standard Set MeasureTheory
open scoped Topology ContDiff

noncomputable section

def shiftedPrimitive (f : ℝ → ℝ) (x : ℝ) : ℝ := ∫ t in (1:ℝ)..x, f (t-1)

private theorem shiftedPrimitive_deriv {f : ℝ → ℝ} {l : ℝ} (hl : l<0)
    (hf : ContinuousOn f (Ioi l)) {x : ℝ} (hx : x ∈ Ioi (l+1)) :
    HasDerivAt (shiftedPrimitive f) (f (x-1)) x := by
  have hS : ContinuousOn (fun t : ℝ => f (t-1)) (Ioi (l+1)) :=
    hf.comp (continuous_id.sub continuous_const).continuousOn (fun z hz => by
      change l+1 < z at hz
      show l < z-1
      linarith)
  have h1 : (1:ℝ) ∈ Ioi (l+1) := by change l+1 < 1; linarith
  have hC := hS.continuousAt (isOpen_Ioi.mem_nhds hx)
  have hui : uIcc (1:ℝ) x ⊆ Ioi (l+1) := by
    intro y hy
    exact (lt_min h1 hx).trans_le hy.1
  exact intervalIntegral.integral_hasDerivAt_right
    (hS.mono hui).intervalIntegrable
    (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioi hS x hx) hC

def reverseShear (F : ℝ → ℝ) : Plane ≃ Plane where
  toFun z := (z.1+1,F (z.1+1)-z.2)
  invFun z := (z.1-1,F z.1-z.2)
  left_inv z := by simp
  right_inv z := by simp

private theorem shear_reversed_solves {F G f g : ℝ → ℝ} {l : ℝ}
    (hF : ∀ z ∈ Ioi (l+1), HasDerivAt F (-f (z-1)) z)
    (hG : ∀ z, G z = g (z-1))
    {γ : ℝ → Plane} (hγ : Solves (fun z => -mechanical g f z) γ)
    (hγI : ∀ t, γ t ∈ InStrip (Ioi l)) :
    Solves (field F G) (reverseShear F ∘ γ) := by
  intro t
  have hxd : HasDerivAt (fun t => (γ t).1+1) (-(γ t).2) t :=
    (show HasDerivAt (fun t => (γ t).1) (-(γ t).2) t from (hγ t).fst).add_const 1
  have hyd : HasDerivAt (fun t => (γ t).2) (g (γ t).1+f (γ t).1*(γ t).2) t := by
    convert (show HasDerivAt (fun t => (γ t).2) (-(mechanical g f (γ t)).2) t from (hγ t).snd) using 1
    simp only [mechanical]; ring
  have hxm : (γ t).1+1 ∈ Ioi (l+1) := by
    have he : l < (γ t).1 := hγI t
    change l+1 < (γ t).1+1
    linarith
  have hd := ((hF _ hxm).comp t hxd).sub hyd
  convert hxd.prodMk hd using 1
  · rfl
  · apply Prod.ext
    · simp [reverseShear,field]
    · simp only [Function.comp_def,reverseShear,Equiv.coe_fn_mk,field,hG,add_sub_cancel_right]
      ring

private theorem unshear_reversed_solves {F G f g : ℝ → ℝ} {l : ℝ}
    (hF : ∀ z ∈ Ioi (l+1), HasDerivAt F (-f (z-1)) z)
    (hG : ∀ z, G z = g (z-1))
    {γ : ℝ → Plane} (hγ : Solves (field F G) γ)
    (hγI : ∀ t, γ t ∈ InStrip (Ioi (l+1))) :
    Solves (fun z => -mechanical g f z) ((reverseShear F).symm ∘ γ) := by
  intro t
  have hxd : HasDerivAt (fun t => (γ t).1) ((γ t).2-F (γ t).1) t := (hγ t).fst
  have hyd : HasDerivAt (fun t => (γ t).2) (-G (γ t).1) t := (hγ t).snd
  have hd := ((hF _ (hγI t)).comp t hxd).sub hyd
  convert (hxd.sub_const 1).prodMk hd using 1
  · rfl
  · apply Prod.ext
    · simp [reverseShear,mechanical]
    · simp only [Function.comp_def,reverseShear,Equiv.symm_mk,Equiv.coe_fn_mk,mechanical,
        Prod.snd_neg,hG]
      ring

/-- Conversion to the normalized Liénard chart. The minus sign in the
primitive is due to reversing time and reflecting the velocity. -/
theorem atMostOne_of_negative_damping_via_setup
    {g f : ℝ → ℝ} {l : ℝ} (hl : l<0)
    (hg : ContDiffOn ℝ 1 g (Ioi l)) (hf : ContDiffOn ℝ 1 f (Ioi l))
    (hg0 : g 0=0) (hgs : ∀ x>l, x≠0 → 0<x*g x)
    (hCount : ∀ {F G V : ℝ → ℝ} {I : Set ℝ}, Setup F G V I →
      (∀ C, IsPeriodicOrbit (field F G) C → C⊆InStrip I →
        ∃ (γ : ℝ → Plane) (t₀ T : ℝ), 0<T ∧ Function.Periodic γ T ∧
          Solves (field F G) γ ∧ range γ=C ∧
          (∫ t in t₀..t₀+T, divergence (field F G) (γ t))<0) →
      AtMostOne (fun C => IsPeriodicOrbit (field F G) C ∧ C⊆InStrip I))
    (hPer : ∀ C, IsPeriodicOrbit (mechanical g f) C → C⊆InStrip (Ioi l) →
      ∃ γ : ℝ → Plane, ∃ t₀ T : ℝ, 0<T ∧ Function.Periodic γ T ∧
        Solves (mechanical g f) γ ∧ range γ=C ∧ (∫ t in t₀..t₀+T, f (γ t).1)<0) :
    AtMostOne (fun C => IsPeriodicOrbit (mechanical g f) C ∧ C⊆InStrip (Ioi l)) := by
  let I := Ioi (l+1)
  let F := -shiftedPrimitive f
  let G (z : ℝ) := g (z-1)
  let V := shiftedPrimitive g
  let e := reverseShear F
  have h1 : (1:ℝ) ∈ I := by change l+1 < 1; linarith
  have hF (z : ℝ) (hz : z ∈ I) : HasDerivAt F (-f (z-1)) z :=
    (shiftedPrimitive_deriv hl hf.continuousOn hz).neg
  have hG (z : ℝ) : G z = g (z-1) := rfl
  have hV (z : ℝ) (hz : z ∈ I) : HasDerivAt V (G z) z :=
    shiftedPrimitive_deriv hl hg.continuousOn hz
  have hm : Set.MapsTo (fun z : ℝ => z-1) I (Ioi l) := fun z hz => by
    change l+1<z at hz; show l<z-1; linarith
  have hs : ContDiff ℝ 1 (fun z : ℝ => z-1) := by fun_prop
  have hGs : ContDiffOn ℝ 1 G I := hg.comp hs.contDiffOn hm
  have hFs : ContDiffOn ℝ 1 F I := by
    rw [show (1:ℕ∞ω)=0+1 by rfl,contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
    refine ⟨fun z hz => (hF z hz).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    rw [contDiffOn_zero]
    exact ((hf.continuousOn.comp hs.continuous.continuousOn hm).neg).congr
      (fun z hz => (hF z hz).deriv)
  have S : Setup F G V I := by
    refine ⟨isOpen_Ioi,convex_Ioi _,h1,hFs,hGs,by simp [F,shiftedPrimitive],
      by simp [G,hg0],by simp [V,shiftedPrimitive],?_,?_,hV⟩
    · intro z hz hz1
      exact neg_of_mul_pos_right (hgs _ (hm hz) (sub_ne_zero.mpr hz1.ne)) (sub_nonpos.mpr hz1.le)
    · intro z hz hz1
      exact pos_of_mul_pos_right (hgs _ (hm hz) (sub_ne_zero.mpr hz1.ne')) (sub_nonneg.mpr hz1.le)
  have hForward : MapsTo e (InStrip (Ioi l)) (InStrip I) :=
    fun z hz => by
      change l < z.1 at hz
      change l+1 < z.1+1
      linarith
  have hBack : MapsTo e.symm (InStrip I) (InStrip (Ioi l)) :=
    fun _ hz => hm hz
  have hMap (C : Set Plane) (hc : IsPeriodicOrbit (mechanical g f) C)
      (hCI : C⊆InStrip (Ioi l)) : IsPeriodicOrbit (field F G) (e '' C) := by
    obtain ⟨γ,T,hT,hP,hSol,⟨s,hs⟩,rfl⟩ := TimeChange.reverse_periodic hc
    exact ⟨e ∘ γ,T,hT,fun t => congrArg e (hP t),
      shear_reversed_solves hF hG hSol (fun t => hCI (mem_range_self t)),
      ⟨s,fun hh => hs (e.injective hh)⟩,range_comp e γ⟩
  have hNeg (C : Set Plane) (hc : IsPeriodicOrbit (field F G) C) (hCI : C⊆InStrip I) :
      ∃ (δ : ℝ → Plane) (t₀ T : ℝ), 0<T ∧ Function.Periodic δ T ∧
        Solves (field F G) δ ∧ range δ=C ∧
        (∫ t in t₀..t₀+T, divergence (field F G) (δ t))<0 := by
    obtain ⟨β,P,hP,hPerβ,hSolβ,⟨s,hs⟩,hRanβ⟩ := hc
    have hD : e.symm '' C ⊆ InStrip (Ioi l) := by
      rintro z ⟨w,hw,rfl⟩
      exact hBack (hCI hw)
    have hMo : IsPeriodicOrbit (mechanical g f) (e.symm '' C) := by
      have hO : IsPeriodicOrbit (fun z => -mechanical g f z) (e.symm '' C) :=
        ⟨e.symm ∘ β,P,hP,fun t => congrArg e.symm (hPerβ t),
          unshear_reversed_solves hF hG hSolβ (fun t => hCI (hRanβ ▸ mem_range_self t)),
          ⟨s,fun he => hs (e.symm.injective he)⟩,by rw [range_comp,hRanβ]⟩
      simpa only [neg_neg] using TimeChange.reverse_periodic hO
    obtain ⟨γ,a,T,hT,hPe,hSol,hRange,hInt⟩ := hPer _ hMo hD
    let η (t : ℝ) := γ (-t)
    let δ := e ∘ η
    have hRa : range η = e.symm '' C := by
      rw [← hRange]
      ext z
      constructor
      · rintro ⟨t,ht⟩
        exact ⟨-t,ht⟩
      · rintro ⟨t,ht⟩
        exact ⟨-t,by simpa [η] using ht⟩
    have hηS : Solves (fun z => -mechanical g f z) η := by
      intro t
      have h := (hSol (-t)).scomp t ((hasDerivAt_id t).neg)
      simpa only [Function.comp_def,η,neg_one_smul] using h
    have hηI (t : ℝ) : η t ∈ InStrip (Ioi l) := hD (hRa ▸ mem_range_self t)
    have hδI (t : ℝ) : δ t ∈ InStrip I := hForward (hηI t)
    have hδP : Function.Periodic δ T := by
      intro t
      dsimp [δ,η]
      rw [neg_add_rev,add_comm,hPe.neg]
    have hδR : range δ=C := by rw [range_comp,hRa,← image_comp]; simp [e]
    let b := -(a+T)
    refine ⟨δ,b,T,hT,hδP,shear_reversed_solves hF hG hηS hηI,hδR,?_⟩
    have hDiv (t : ℝ) : divergence (field F G) (δ t) = f (γ (-t)).1 := by
      rw [S.divergence_eq_neg_deriv (hδI t),(hF _ (hδI t)).deriv,neg_neg]
      simp [δ,e,η,reverseShear]
    simp only [hDiv]
    rw [intervalIntegral.integral_comp_neg (fun t => f (γ t).1)]
    have hb1 : -(b+T)=a := by dsimp [b]; ring
    have hb2 : -b=a+T := by simp [b]
    rwa [hb1,hb2]
  have hUniq := hCount S hNeg
  intro C D hc hd
  apply Set.image_injective.mpr e.injective
  exact hUniq _ _ ⟨hMap _ hc.1 hc.2, fun _ hz => by
    obtain ⟨z,hz,rfl⟩ := hz
    exact hForward (hc.2 hz)⟩
    ⟨hMap _ hd.1 hd.2, fun _ hz => by
    obtain ⟨z,hz,rfl⟩ := hz
    exact hForward (hd.2 hz)⟩

end
end Perko.OneRoot.ZhangRE
