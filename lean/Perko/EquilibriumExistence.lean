import Perko.Dynamics
import Theorems.PoincareBendixson.Proof
import Theorems.BendixsonDulac.Lemmas.Orbit
import Mathlib.Analysis.Complex.CoveringMap

namespace Perko
open Set Filter
open scoped Topology
noncomputable section

/-- A nonvanishing complex map on a simply connected domain has a unique
continuous logarithm after fixing its value at one point. -/
private theorem log_lift_unique {A : Type*} [TopologicalSpace A]
    [SimplyConnectedSpace A] [LocallyPathConnectedSpace A]
    (f : A → ℂ) (hf : Continuous f) (hn : ∀ a, f a ≠ 0)
    (a₀ : A) (z₀ : ℂ) (h₀ : Complex.exp z₀ = f a₀) :
    ∃! F : C(A,ℂ), F a₀=z₀ ∧ ∀ a, Complex.exp (F a)=f a := by
  let g : C(A,{z : ℂ // z ≠ 0}) := ⟨fun a => ⟨f a,hn a⟩,hf.subtype_mk _⟩
  have hh := Complex.isCoveringMap_exp.existsUnique_continuousMap_lifts g a₀ z₀
    (Subtype.ext h₀)
  obtain ⟨F,⟨hF₀,hFe⟩,hFu⟩ := hh
  refine ⟨F,⟨hF₀,fun a => congrArg Subtype.val (congrFun hFe a)⟩,?_⟩
  rintro G ⟨hG₀,hGe⟩
  exact hFu G ⟨hG₀,funext fun a => Subtype.ext (hGe a)⟩

/-- An entire continuous secant family with a periodic log on the tangent
edge cannot contain an antipodal chord loop. -/
private theorem log_secant_obstruction {S : ℝ × ℝ → ℂ} {T h : ℝ}
    (hc : Continuous S) (hn : ∀ a, S a ≠ 0)
    (hp : ∀ t s, S (t+T,s)=S (t,s)) (hh : h+h=T)
    (ha : ∀ t, S (t+h,h) = -S (t,h))
    (L : ℝ → ℂ) (hL : Continuous L) (hLp : Function.Periodic L T)
    (hLe : ∀ t, Complex.exp (L t)=S (t,0)) : False := by
  obtain ⟨F,⟨hF₀,hFe⟩,hFu⟩ := log_lift_unique S hc hn (0,0) (L 0) (hLe 0)
  let F₀ : C(ℝ,ℂ) := ⟨fun t => F (t,0),
    F.continuous.comp (continuous_id.prodMk continuous_const)⟩
  let M : C(ℝ,ℂ) := ⟨L,hL⟩
  have hF₀M : F₀=M := by
    obtain ⟨G,_,hGu⟩ := log_lift_unique (fun t => S (t,0))
      (hc.comp (continuous_id.prodMk continuous_const)) (fun t => hn (t,0))
      0 (L 0) (hLe 0)
    exact (hGu F₀ ⟨hF₀,fun t => hFe (t,0)⟩).trans (hGu M ⟨rfl,hLe⟩).symm
  have hFzero (t : ℝ) : F (t,0)=L t := DFunLike.congr_fun hF₀M t
  let Fshift : C(ℝ × ℝ,ℂ) := ⟨fun a => F (a.1+T,a.2),by fun_prop⟩
  have hFshift : Fshift=F := by
    apply hFu
    refine ⟨?_,fun ⟨t,s⟩ => (hFe _).trans (hp t s)⟩
    change F (0+T,0)=L 0
    rw [hFzero,hLp]
  have hFp (t s : ℝ) : F (t+T,s)=F (t,s) := DFunLike.congr_fun hFshift (t,s)
  let N : ℝ → ℂ := fun t => F (t,h)
  let B := N h-N 0
  have hB : Complex.exp B = -1 := by
    unfold B N
    have hh' := ha 0
    rw [zero_add] at hh'
    rw [Complex.exp_sub,hFe,hFe,hh',neg_div,div_self (hn (0,h))]
  have hN₀ : Complex.exp (N 0)=S (0,h) := hFe _
  let N₀ : C(ℝ,ℂ) := ⟨N,F.continuous.comp (continuous_id.prodMk continuous_const)⟩
  let N₁ : C(ℝ,ℂ) := ⟨fun t => N (t+h)-B,by
    unfold N
    fun_prop⟩
  have hNe (t : ℝ) : Complex.exp (N (t+h)-B)=S (t,h) := by
    unfold N
    rw [Complex.exp_sub,hFe,hB,ha]
    simp
  have hNshift : N₁=N₀ := by
    obtain ⟨G,_,hGu⟩ := log_lift_unique (fun t => S (t,h))
      (hc.comp (continuous_id.prodMk continuous_const)) (fun t => hn (t,h))
      0 (N 0) hN₀
    have hg₁ : N₁ 0 = N 0 := by change N (0+h)-B=N 0; rw [zero_add]; unfold B; ring
    exact (hGu N₁ ⟨hg₁,hNe⟩).trans (hGu N₀ ⟨rfl,fun t => hFe (t,h)⟩).symm
  have hNeq (t : ℝ) : N (t+h)-B=N t := DFunLike.congr_fun hNshift t
  have hfull : N (h+h)=N 0 := hh ▸ (show N T=N 0 from by simpa [N] using hFp 0 h)
  have hB0 : B=0 := by
    have hNstep := hNeq h
    rw [hfull] at hNstep
    unfold B at *
    linear_combination -hNstep / 2
  rw [hB0,Complex.exp_zero] at hB
  norm_num at hB

/-- The secant slope, with its tangent value on the diagonal, given by an
integral of the actual curve velocity. -/
private theorem secant_average {δ v : ℝ → ℂ}
    (hv : Continuous v) (hδ : ∀ t, HasDerivAt δ (v t) t) :
    ∃ A : ℝ × ℝ → ℂ, Continuous A ∧ (∀ t, A (t,0)=v t) ∧
      (∀ t s, s • A (t,s)=δ (t+s)-δ t) := by
  let A : ℝ × ℝ → ℂ := fun a => ∫ u in (0:ℝ)..1, v (a.1+a.2*u)
  refine ⟨A,?_,?_,?_⟩
  · exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun (a : ℝ × ℝ) (u : ℝ) => v (a.1+a.2*u)) (by
        change Continuous (fun a : (ℝ × ℝ) × ℝ => v (a.1.1+a.1.2*a.2))
        fun_prop) 0 1
  · intro t
    change (∫ u in (0:ℝ)..1, v (t+0*u))=v t
    simp
  · intro t s
    have hc : Continuous (fun u : ℝ => s • v (t+s*u)) := by
      fun_prop
    have hd (u : ℝ) : HasDerivAt (fun u => δ (t+s*u)) (s • v (t+s*u)) u := by
      have hs : HasDerivAt (fun u : ℝ => t+s*u) s u := by
        simpa using ((hasDerivAt_id u).const_mul s).const_add t
      exact HasDerivAt.scomp_of_eq (h:=fun u : ℝ => t+s*u) u (hδ (t+s*u)) hs rfl
    have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun u _ => hd u) (hc.intervalIntegrable 0 1)
    change s • (∫ u in (0:ℝ)..1, v (t+s*u))=_
    rw [← intervalIntegral.integral_smul]
    simpa using he

/-- A globally nonvanishing smooth planar autonomous field cannot have a
periodic orbit. The contradiction uses complex logarithms of secants, and
does not invoke a planar index theorem. -/
theorem no_periodic_of_global_nonvanishing {X : Field}
    (hX : ContDiff ℝ 1 X) (hn : ∀ z, X z ≠ 0) (C : Set Plane) :
    ¬ IsPeriodicOrbit X C := by
  rintro ⟨γ,T₀,hT₀,hp₀,hγ,⟨s,hs⟩,hC⟩
  let P := fun z => (X z).1
  let Q := fun z => (X z).2
  have hsol : TuriMath.BendixsonDulac.A.IsNonconstPeriodicSolIn P Q univ γ :=
    ⟨hγ,⟨T₀,hT₀,hp₀⟩,⟨s,0,hs⟩,fun _ => trivial⟩
  obtain ⟨T,hT,hp,hinj⟩ := TuriMath.BendixsonDulac.exists_minimal_period
    isOpen_univ hX.fst.contDiffOn hX.snd.contDiffOn hsol
  have hneq (t s : ℝ) (hs : 0 < s) (hsT : s < T) : γ (t+s) ≠ γ t := by
    intro h
    have hper := TuriMath.BendixsonDulac.period_of_eq isOpen_univ
      hX.fst.contDiffOn hX.snd.contDiffOn hsol h.symm 0
    rw [zero_add,show t+s-t=s by ring] at hper
    exact hs.ne' (hinj s ⟨hs.le,hsT⟩ 0 ⟨le_rfl,hT⟩ hper)
  let J := Complex.equivRealProdCLM.symm
  let δ := fun t => J (γ t)
  let f : Plane → ℂ := fun z => J (X z)
  let v := fun t => f (γ t)
  have hγc : Continuous γ := continuous_iff_continuousAt.mpr (fun t => (hγ t).continuousAt)
  have hf : Continuous f := J.continuous.comp hX.continuous
  have hfn (z : Plane) : f z ≠ 0 := by
    intro hz
    exact hn z (J.injective (hz.trans J.map_zero.symm))
  have hv : Continuous v := hf.comp hγc
  have hδ (t : ℝ) : HasDerivAt δ (v t) t := by
    exact J.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t (hγ t)
  obtain ⟨A,hA,hA₀,hAs⟩ := secant_average hv hδ
  let h := T/2
  have hh : 0 < h := by dsimp [h]; linarith
  have hhT : h < T := by dsimp [h]; linarith
  have hhalf : h+h=T := by dsimp [h]; ring
  have hpδ : Function.Periodic δ T := fun t => congrArg J (hp t)
  have hpv : Function.Periodic v T := fun t => congrArg f (hp t)
  have hnA (t s : ℝ) (h₁ : 0 ≤ s) (h₂ : s ≤ h) : A (t,s) ≠ 0 := by
    intro H
    rcases h₁.eq_or_lt with h₀|hs
    · rw [← h₀,hA₀] at H
      exact hfn _ H
    · have hdiff := hAs t s
      rw [H,smul_zero] at hdiff
      exact hneq t s hs (h₂.trans_lt hhT) (J.injective (sub_eq_zero.mp hdiff.symm))
  have hpA (t s : ℝ) (hs : 0 ≤ s) : A (t+T,s)=A (t,s) := by
    rcases hs.eq_or_lt with h₀|hs
    · rw [← h₀,hA₀,hA₀,hpv]
    · apply smul_right_injective ℂ hs.ne'
      change s • A (t+T,s)=s • A (t,s)
      rw [hAs,hAs,add_right_comm t T s,hpδ,hpδ]
  have haA (t : ℝ) : A (t+h,h) = -A (t,h) := by
    apply smul_right_injective ℂ hh.ne'
    change h • A (t+h,h)=h • (-A (t,h))
    rw [hAs,smul_neg,hAs,add_assoc,hhalf,hpδ]
    abel
  let clamp := fun s : ℝ => min h (max 0 s)
  have hcl₁ (s : ℝ) : 0 ≤ clamp s := le_min hh.le (le_max_left ..)
  have hcl₂ (s : ℝ) : clamp s ≤ h := min_le_left ..
  have hcl₀ : clamp 0=0 := by simp [clamp,min_eq_right hh.le]
  have hclh : clamp h=h := by simp [clamp,max_eq_right hh.le]
  let S : ℝ × ℝ → ℂ := fun a => A (a.1,clamp a.2)
  have hSc : Continuous S := hA.comp (by unfold clamp; fun_prop)
  have hSn (a : ℝ × ℝ) : S a ≠ 0 := hnA a.1 _ (hcl₁ _) (hcl₂ _)
  have hSp (t s : ℝ) : S (t+T,s)=S (t,s) := hpA t _ (hcl₁ _)
  have hSa (t : ℝ) : S (t+h,h) = -S (t,h) := by simpa [S,hclh] using haA t
  obtain ⟨ℓ,⟨_,hℓ⟩,_⟩ := log_lift_unique f hf hfn 0 (Complex.log (f 0))
    (Complex.exp_log (hfn 0))
  exact log_secant_obstruction hSc hSn hSp hhalf hSa (fun t => ℓ (γ t))
    (ℓ.continuous.comp hγc) (fun t => congrArg ℓ (hp t)) fun t => by
      rw [hℓ]
      change v t = A (t,clamp 0)
      rw [hcl₀,hA₀]

/-- A forward-bounded smooth planar field has at least one finite equilibrium.
The proof needs one bounded forward orbit; no uniform bound or backwards
completeness is assumed. -/
theorem forwardBounded_has_equilibrium {X : Field} (hX : ContDiff ℝ 1 X)
    (hb : ForwardBounded X) : ∃ z, Equilibrium X z := by
  by_contra! hn
  obtain ⟨γ,hγ⟩ := (hb 0).1
  obtain ⟨R,hR⟩ := (hb 0).2 γ hγ
  let K := Metric.closedBall (0:Plane) R
  have hK : IsCompact K := isCompact_closedBall _ _
  have hmem : ∀ᶠ t in atTop, γ t ∈ K := (eventually_ge_atTop (0:ℝ)).mono
    (fun t ht => by simpa [K,Metric.mem_closedBall,dist_zero_right] using hR t ht)
  let Ω := TuriMath.PoincareBendixson.A.omegaLim γ
  have hmap : Filter.map γ atTop ≤ 𝓟 K := le_principal_iff.mpr hmem
  have hΩn : Ω.Nonempty := by
    obtain ⟨p,_,hp⟩ := hK.exists_mapClusterPt hmap
    exact ⟨p,(TuriMath.PoincareBendixson.A.mem_omegaLim_iff γ p).2 hp⟩
  have hΩK : Ω ⊆ K := by
    intro p hp
    have hcp := (TuriMath.PoincareBendixson.A.mem_omegaLim_iff γ p).1 hp
    rw [mapClusterPt_iff_frequently] at hcp
    rw [← hK.isClosed.closure_eq,mem_closure_iff_nhds]
    intro s hs
    obtain ⟨t,ht⟩ := ((hcp s hs).and_eventually hmem).exists
    exact ⟨γ t,ht.1,ht.2⟩
  have hΩc : IsCompact Ω := hK.of_isClosed_subset (isClosed_omegaLimit _ _ _) hΩK
  have hforward : TuriMath.PoincareBendixson.A.IsForwardSolution X univ γ :=
    fun t ht => ⟨trivial,hγ.2 t ht⟩
  have hfin : {p | p ∈ Ω ∧ X p = 0}.Finite := by
    have he : {p | p ∈ Ω ∧ X p = 0} = ∅ :=
      eq_empty_iff_forall_notMem.mpr (fun p hp => hn p hp.2)
    rw [he]
    exact finite_empty
  rcases TuriMath.PoincareBendixson.main univ X γ isOpen_univ hX.contDiffOn hforward
    hΩn hΩc (subset_univ _) hfin with ⟨p,hp,_⟩|⟨δ,hδ,⟨T,hT,hp⟩,⟨a,b,hab⟩,hr⟩|
    ⟨_,E,O,_,hE,hO,heq⟩
  · exact hn p hp
  · have hnon : ∃ t, δ t ≠ δ 0 := by
      by_contra! h
      exact hab ((h a).trans (h b).symm)
    exact no_periodic_of_global_nonvanishing hX hn Ω
      ⟨δ,T,hT,hp,fun t => (hδ t).2,hnon,hr.symm⟩
  · have he : E = ∅ := eq_empty_iff_forall_notMem.mpr (fun p hp => hn p (hE _ hp))
    have ho : O = ∅ := eq_empty_iff_forall_notMem.mpr (fun δ hδ => by
      obtain ⟨_,e,he',_⟩ := hO δ hδ
      simpa only [he,notMem_empty] using he')
    simp [he,ho] at heq
    exact hΩn.ne_empty heq

/-- In particular, every forward-bounded quadratic field has an equilibrium,
without the Dickson–Perko normal-form theorem. -/
theorem system_forwardBounded_has_equilibrium (s : System) (hb : ForwardBounded s.field) :
    ∃ z, Equilibrium s.field z := by
  apply forwardBounded_has_equilibrium _ hb
  unfold System.field Quad.eval
  fun_prop

/-- Translate the variables of a quadratic polynomial by a fixed point. -/
def Quad.shift (p : Quad) (z : Plane) : Quad where
  c := p.eval z
  x := p.x+2*p.xx*z.1+p.xy*z.2
  y := p.y+p.xy*z.1+2*p.yy*z.2
  xx := p.xx
  xy := p.xy
  yy := p.yy

def System.shift (s : System) (z : Plane) : System := ⟨s.P.shift z,s.Q.shift z⟩

theorem Quad.shift_eval (p : Quad) (z w : Plane) : (p.shift z).eval w = p.eval (w+z) := by
  simp only [Quad.shift,Quad.eval,Prod.fst_add,Prod.snd_add]
  ring

theorem System.shift_field (s : System) (z w : Plane) : (s.shift z).field w = s.field (w+z) :=
  Prod.ext (s.P.shift_eval z w) (s.Q.shift_eval z w)

theorem System.shift_quadratic (s : System) (z : Plane) : (s.shift z).quadratic ↔ s.quadratic := Iff.rfl

theorem forwardBounded_translate {X : Field} (hB : ForwardBounded X) (z : Plane) :
    ForwardBounded (fun w => X (w+z)) := by
  intro w
  rcases hB (w+z) with ⟨⟨γ,hγ⟩,hbound⟩
  refine ⟨⟨fun t => γ t-z,?_⟩,?_⟩
  · refine ⟨by change γ 0-z=w; rw [hγ.1,add_sub_cancel_right],?_⟩
    intro t ht
    simpa only [sub_add_cancel] using (hγ.2 t ht).sub_const z
  · intro δ hδ
    let ξ := fun t => δ t+z
    have hξ : ForwardFrom X (w+z) ξ := by
      refine ⟨by simp [ξ,hδ.1],?_⟩
      intro t ht
      exact (hδ.2 t ht).add_const z
    obtain ⟨R,hR⟩ := hbound ξ hξ
    refine ⟨R+‖z‖,?_⟩
    intro t ht
    have h := calc
      ‖ξ t-z‖ ≤ ‖ξ t‖+‖z‖ := norm_sub_le _ _
      _ ≤ R+‖z‖ := add_le_add (hR t ht) le_rfl
    simpa only [ξ,add_sub_cancel_right] using h

/-- Produce a shifted polynomial system whose constant terms vanish, and
retain exact field conjugacy and forward boundedness. -/
theorem system_centered_witness (s : System) (hs : s.quadratic) (hb : ForwardBounded s.field) :
    ∃ (z : Plane) (s₀ : System), Equilibrium s.field z ∧ s₀.P.c=0 ∧ s₀.Q.c=0 ∧
      s₀.quadratic ∧ ForwardBounded s₀.field ∧ ∀ w, s₀.field w=s.field (w+z) := by
  obtain ⟨z,hz⟩ := system_forwardBounded_has_equilibrium s hb
  refine ⟨z,s.shift z,hz,congrArg Prod.fst hz,congrArg Prod.snd hz,
    (s.shift_quadratic z).2 hs,?_,s.shift_field z⟩
  have hf := funext (s.shift_field z)
  rw [hf]
  exact forwardBounded_translate hb z

end
end Perko
