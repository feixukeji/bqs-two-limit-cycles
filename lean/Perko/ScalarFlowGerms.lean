import Perko.WidthVariation
import Perko.SectionMap

namespace Perko.Standard
open Set Filter
open scoped Topology ContDiff
open OAI.QuinticLienard

/-- Build a single local inverse-clock family from analytic germs of a
common genuine time family. Uniqueness is obtained by one tube around a
compact time segment. -/
theorem scalar_family_of_clock
    {Y X : ℝ × ℝ → ℝ} {φ : ℝ → ℝ} {p a b l r : ℝ}
    (hl : l < a) (_hab : a < b) (hbr : b < r)
    (hYa : ∀ t ∈ Icc l r, ContDiffAt ℝ ω Y (p,t))
    (hXa : ∀ t ∈ Icc l r, ContDiffAt ℝ ω X (p,t))
    (hD : ∀ t ∈ Icc l r, ∀ᶠ q in 𝓝 (p,t),
      0 < deriv (fun t' => Y (q.1,t')) q.2)
    (hODE : ∀ t ∈ Icc l r, ∀ᶠ q in 𝓝 (p,t),
      HasDerivAt (fun t' => X (q.1,t'))
        (deriv (fun t' => Y (q.1,t')) q.2 * (φ (X q)-Y q)) q.2) :
    ∃ W : ℝ × ℝ → ℝ,
      (∀ᶠ q in 𝓝 p, ∀ t ∈ Icc l r, W (q,Y (q,t)) = X (q,t)) ∧
      (∀ᶠ q in 𝓝 p, StrictMonoOn (fun t => Y (q,t)) (Icc l r)) ∧
      ∀ t ∈ Icc a b,
      W (p,Y (p,t)) = X (p,t) ∧
      ContDiffAt ℝ ω W (p,Y (p,t)) ∧
      ∀ᶠ q in 𝓝 (p,Y (p,t)),
        HasDerivAt (fun y => W (q.1,y)) (φ (W q)-q.2) q.2 := by
  classical
  let G : Set (ℝ × ℝ) := {q | ContDiffAt ℝ ω Y q ∧
    0 < deriv (fun t' => Y (q.1,t')) q.2}
  let U := interior G
  have hUo : IsOpen U := isOpen_interior
  have hYmem (t : ℝ) (ht : t ∈ Icc l r) : (p,t) ∈ U := by
    rw [mem_interior_iff_mem_nhds]
    have ha := (hYa t ht).eventually (by simp)
    exact (ha.and (hD t ht))
  have hprod : ({p}:Set ℝ) ×ˢ Icc l r ⊆ U := by
    rintro ⟨u,t⟩ ⟨hu,ht⟩
    have H : u = p := hu
    subst u
    exact hYmem t ht
  obtain ⟨N,T,hNo,_,hpN,hTr,hNT⟩ := generalized_tube_lemma
    isCompact_singleton isCompact_Icc hUo hprod
  have hp : p ∈ N := hpN rfl
  have hM (q : ℝ) (hq : q ∈ N) : StrictMonoOn (fun t => Y (q,t)) (Icc l r) := by
    have hY (t : ℝ) (ht : t ∈ Icc l r) : (q,t) ∈ G := interior_subset (hNT ⟨hq,hTr ht⟩)
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
    · intro t ht
      have hc := (hY t ht).1.continuousAt.comp (continuousAt_const.prodMk continuousAt_id)
      exact hc.continuousWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      exact (hY t (Ioo_subset_Icc_self ht)).2
  let clock (q : ℝ × ℝ) := if H : ∃ t ∈ Icc l r, Y (q.1,t)=q.2 then Classical.choose H else l
  let W (q : ℝ × ℝ) := X (q.1,clock q)
  have clock_eq {q : ℝ × ℝ} {t : ℝ} (hq : q.1 ∈ N)
      (ht : t ∈ Icc l r) (h : Y (q.1,t)=q.2) : clock q = t := by
    have H : ∃ t ∈ Icc l r, Y (q.1,t)=q.2 := ⟨t,ht,h⟩
    unfold clock
    rw [dite_eq_left H]
    exact (hM q.1 hq).injOn (Classical.choose_spec H).1 ht
      ((Classical.choose_spec H).2.trans h.symm)
  refine ⟨W,?_,?_,?_⟩
  · filter_upwards [hNo.mem_nhds hp] with u hu
    intro t ht
    have h := clock_eq (q:=(u,Y (u,t))) hu ht rfl
    unfold W
    rw [h]
  · exact Filter.mem_of_superset (hNo.mem_nhds hp) (fun q hq => hM q hq)
  intro t ht
  have ht' : t ∈ Ioo l r := ⟨hl.trans_le ht.1,ht.2.trans_lt hbr⟩
  have htC : t ∈ Icc l r := Ioo_subset_Icc_self ht'
  let q := (p,Y (p,t))
  have hYd : HasDerivAt (fun t' => Y (p,t'))
      (deriv (fun t' => Y (p,t')) t) t :=
    ((hYa t htC).differentiableAt (by simp)).comp t
      ((by fun_prop)) |>.hasDerivAt
  obtain ⟨τ,hτ,hτ0,hτEq⟩ := ArcEndpoints.level_hit (hYa t htC) hYd rfl
    ((hD t htC).self_of_nhds.ne')
  have hτp : τ q = t := hτ0
  have hτ' : ContDiffAt ℝ ω τ q := hτ
  have hτI : ∀ᶠ z in 𝓝 q, τ z ∈ Icc l r := by
    have H := hτ'.continuousAt.tendsto
    rw [hτp] at H
    exact H (Icc_mem_nhds ht'.1 ht'.2)
  have hpI : ∀ᶠ z in 𝓝 q, z.1 ∈ N :=
    continuousAt_fst.tendsto (hNo.mem_nhds hp)
  have heq : (fun z => X (z.1,τ z)) =ᶠ[𝓝 q] W := by
    filter_upwards [hτI,hpI,hτEq] with z hz hN hy
    change X (z.1,τ z) = X (z.1,clock z)
    rw [clock_eq hN hz hy]
  have hpair : ContDiffAt ℝ ω (fun z : ℝ × ℝ => (z.1,τ z)) q := contDiffAt_fst.prodMk hτ'
  have hF : ContDiffAt ℝ ω X (q.1,τ q) := by
    rw [hτp]
    exact hXa t htC
  have hXφ := hF.comp q hpair
  have hWa : ContDiffAt ℝ ω W q := hXφ.congr_of_eventuallyEq heq.symm
  have hW₀ : W q = X (p,t) := by
    have H := heq.self_of_nhds
    change X (q.1,τ q) = W q at H
    rw [hτp] at H
    exact H.symm
  refine ⟨hW₀,hWa,?_⟩
  have hPT : ContinuousAt (fun z : ℝ × ℝ => (z.1,τ z)) q := hpair.continuousAt
  have hEq' : ∀ᶠ z in 𝓝 q, (fun z => Y (z.1,τ z)) =ᶠ[𝓝 z] Prod.snd :=
    hτEq.eventually_nhds
  have hW' : ∀ᶠ z in 𝓝 q, (fun z => X (z.1,τ z)) =ᶠ[𝓝 z] W :=
    heq.eventually_nhds
  have hτD : ∀ᶠ z in 𝓝 q, ContDiffAt ℝ ω τ z := hτ'.eventually (by simp)
  have hY'D : ∀ᶠ z in 𝓝 q, ContDiffAt ℝ ω Y (z.1,τ z) := by
    have hc : (fun z : ℝ × ℝ => (z.1,τ z)) q = (p,t) := by simp [q,hτ0]
    exact hPT.eventually (hc.symm ▸ (hYa _ htC).eventually (by simp))
  have hXD : ∀ᶠ z in 𝓝 q, HasDerivAt (fun t' => X (z.1,t'))
        (deriv (fun t' => Y (z.1,t')) (τ z) * (φ (X (z.1,τ z))-Y (z.1,τ z))) (τ z) := by
    have hc : (fun z : ℝ × ℝ => (z.1,τ z)) q = (p,t) := by simp [q,hτ0]
    exact hPT.eventually (hc.symm ▸ hODE _ htC)
  filter_upwards [hEq',hW',hτD,hY'D,hXD] with z hYE hWE hτZ hYZ hXZ
  let f := fun y : ℝ => (z.1,y)
  have hfC : ContinuousAt f z.2 := continuousAt_const.prodMk continuousAt_id
  have hτd : DifferentiableAt ℝ (τ ∘ f) z.2 :=
    (hτZ.differentiableAt (by simp)).comp _ ((by fun_prop))
  have hYZ' : DifferentiableAt ℝ (fun y' => Y (z.1,y')) (τ z) :=
    (hYZ.differentiableAt (by simp)).comp _ ((by fun_prop))
  have hInv : deriv (fun y' => Y (z.1,y')) (τ z) * deriv (τ ∘ f) z.2 = 1 := by
    apply (hYZ'.hasDerivAt.comp z.2 hτd.hasDerivAt).unique
    exact (hasDerivAt_id z.2).congr_of_eventuallyEq (hfC.eventually hYE)
  have H := hXZ.comp z.2 hτd.hasDerivAt
  have Hd : HasDerivAt (fun y => X (z.1,τ (z.1,y))) (φ (W z)-z.2) z.2 := by
    convert H using 1
    · rfl
    · have hXeq : X (z.1,τ z) = W z := hWE.self_of_nhds
      have hYeq : Y (z.1,τ z) = z.2 := hYE.self_of_nhds
      rw [hXeq,hYeq,mul_right_comm,hInv,one_mul]
  exact Hd.congr_of_eventuallyEq (hfC.eventually hWE.symm)


open Perko.Residues Perko.StandardAnalyticFlow

/-- On a compact branch segment with time directed toward larger ordinate, the actual
standard field has a single analytic energy-versus-ordinate family, parametrized by peak
energy. The actual normalized clock orientation uses a sign in each coordinate, so
this result covers both half-planes and both time choices. -/
theorem standard_scalar_family {s j k η ξ z₀ l a b r : ℝ} {γ : ℝ → Perko.Plane}
    (hs : 0 < s) (hs1 : s < 1) (hj : 0 < j) (side rev : Bool) (ε : ℝ)
    (hε : ε = (if side then -1 else 1) * (if rev then -1 else 1))
    (hl : l < a) (hab : a < b) (hbr : b < r) (hl0 : l < 0) (h0r : 0 < r)
    (hc : Continuous γ) (hz₀ : γ 0 = (z₀,0))
    (hZ : ∀ t ∈ Icc l r, s < (γ t).1)
    (hside : ∀ t ∈ Icc l r, if side then 1 < (γ t).1 else (γ t).1 < 1)
    (hγ : ∀ t ∈ Icc l r, HasDerivAt γ (ε • standardField s j k η ξ (γ t)) t) :
    let V := potentialV s j
    let F := fun z => if rev then primitiveF k η ξ z else -primitiveF k η ξ z
    let ordinate := fun p : Perko.Plane =>
      if rev then -p.2+primitiveF k η ξ p.1 else p.2-primitiveF k η ξ p.1
    let φ := profile F V (Ioi s) side
    let t₀ := V z₀
    ∃ W : ℝ × ℝ → ℝ,
      (∀ᶠ x in 𝓝 t₀, W (x,φ x) = x) ∧
      ∀ t ∈ Icc a b, W (t₀,ordinate (γ t)) = V (γ t).1 ∧
        ContDiffAt ℝ ω W (t₀,ordinate (γ t)) ∧
        ∀ᶠ q in 𝓝 (t₀,ordinate (γ t)),
          HasDerivAt (fun y => W (q.1,y)) (φ (W q)-q.2) q.2 := by
  intro V F ordinate φ t₀
  let S := normalized_setup (k:=k) (η:=η) (ξ:=ξ) hs hs1 hj rev
  have hεsq : ε*ε=1 := by rw [hε]; cases side <;> cases rev <;> norm_num
  have hε0 : ε ≠ 0 := fun h => by rw [h,zero_mul] at hεsq; norm_num at hεsq
  have hzero : (0:ℝ) ∈ Icc l r := ⟨hl0.le,h0r.le⟩
  have hsZ₀ : s < z₀ := by simpa [hz₀] using hZ 0 hzero
  have hsS₀ : if side then 1 < z₀ else z₀ < 1 := by simpa [hz₀] using hside 0 hzero
  have hg₀ : g s j z₀ ≠ 0 := by
    cases side
    · exact (S.gLeft z₀ hsZ₀ hsS₀).ne
    · exact (S.gRight z₀ hsZ₀ hsS₀).ne'
  obtain ⟨ζ,hζ,hζ0,hζinv⟩ := local_potential_inverse (hs.trans hsZ₀) hg₀
  have hζs : ∀ᶠ u in 𝓝 t₀, ζ u ∈ Branch (Ioi s) side := by
    have hz : ∀ᶠ u in 𝓝 t₀, s < ζ u :=
      continuousAt_const.eventually_lt hζ.continuousAt (by rw [hζ0]; exact hsZ₀)
    cases side
    · have h1 := hζ.continuousAt.eventually_lt (continuousAt_const (y:=(1:ℝ)))
        (show ζ t₀ < 1 by rw [hζ0]; exact hsS₀)
      filter_upwards [hz,h1] with u hu hu'
      exact ⟨hu,hu'.le⟩
    · have h1 := (continuousAt_const (y:=(1:ℝ))).eventually_lt hζ.continuousAt
        (show 1 < ζ t₀ by rw [hζ0]; exact hsS₀)
      filter_upwards [hz,h1] with u hu hu'
      exact ⟨hu,hu'.le⟩
  -- Reuse the analytic physical field with the scalar time orientation.
  let G := fun p : Perko.Plane => ε • standardField s j k η ξ p
  let U : Set Perko.Plane := {p | 0 < p.1}
  have hU : IsOpen U := isOpen_lt continuous_const continuous_fst
  have hG : ContDiffOn ℝ 1 G U := by
    have h := (show ContDiffOn ℝ 1 (fun _ : Perko.Plane => ε) U from contDiffOn_const).smul
      (Perko.SectionMap.physical_smooth s j k η ξ)
    exact h
  have hlocal (x : Perko.Plane) (hx : x ∈ U) :
      ∃ f : Perko.Plane × ℝ → Perko.Plane, ContDiffAt ℝ ω f (x,0) ∧
      ∀ᶠ p in 𝓝 (x,(0:ℝ)), f (p.1,0)=p.1 ∧
        HasDerivAt (fun t => f (p.1,t)) (G (f p)) p.2 := by
    obtain ⟨f,hfa,hfe⟩ := local_physical_flow (s:=s) (j:=j) (k:=k) (η:=η) (ξ:=ξ)
      (show 0 < x.1 from hx).ne'
    let T (p : Perko.Plane × ℝ) := (p.1,ε*p.2)
    have hT : ContDiffAt ℝ ω T (x,0) :=
      contDiffAt_fst.prodMk (contDiffAt_const.mul contDiffAt_snd)
    have hT₀ : T (x,0) = (x,0) := by simp [T]
    refine ⟨f ∘ T,?_,?_⟩
    · have ha : ContDiffAt ℝ ω f (T (x,0)) := hT₀.symm ▸ hfa
      exact ha.comp (x,0) hT
    · have he := hT.continuousAt.eventually (hT₀.symm ▸ hfe)
      filter_upwards [he] with p hp
      refine ⟨by simpa [T,Function.comp_apply] using hp.1,?_⟩
      have d := hp.2.scomp p.2 (((hasDerivAt_id p.2).const_mul ε))
      simpa [T,G,Function.comp_def,physical_eq_standard] using d
  obtain ⟨flow,_,hinit,hmatch,hana,hode⟩ :=
    OAI.QuinticLienard.GlobalODE.analytic_family_along_compact_solution G hU hG hlocal
      hl0 h0r hc (fun t ht => hs.trans (hZ t ht)) hγ
  have hmatch' (t : ℝ) (ht : t ∈ Icc l r) : flow ((z₀,0),t) = γ t := by
    simpa [hz₀] using hmatch t ht
  let w (q : ℝ × ℝ) := flow ((ζ q.1,(0:ℝ)),q.2)
  let Y (q : ℝ × ℝ) := ordinate (w q)
  let X (q : ℝ × ℝ) := V (w q).1
  have wmatch (t : ℝ) (ht : t ∈ Icc l r) : w (t₀,t) = γ t := by
    unfold w
    rw [hζ0]
    exact hmatch' t ht
  have hWa (t : ℝ) (ht : t ∈ Icc l r) : ContDiffAt ℝ ω w (t₀,t) := by
    have ha : ContDiffAt ℝ ω flow ((ζ t₀,0),t) := by
      rw [hζ0]
      simpa [hz₀] using hana t ht
    exact ha.comp (f:=fun q : ℝ × ℝ => ((ζ q.1,(0:ℝ)),q.2)) (t₀,t)
      ((((hζ.comp (f:=(@Prod.fst ℝ ℝ)) (g:=ζ) (t₀,t) contDiffAt_fst).prodMk contDiffAt_const).prodMk contDiffAt_snd))
  have hZev (t : ℝ) (ht : t ∈ Icc l r) :
      ∀ᶠ q in 𝓝 (t₀,t), s < (w q).1 ∧ (if side then 1 < (w q).1 else (w q).1 < 1) := by
    have hc := (hWa t ht).fst.continuousAt
    have h1 : ∀ᶠ q in 𝓝 (t₀,t), s < (w q).1 :=
      continuousAt_const.eventually_lt hc (by rw [wmatch t ht]; exact hZ t ht)
    cases side
    · have h2 := hc.eventually_lt (continuousAt_const (y:=(1:ℝ)))
        (show (w (t₀,t)).1 < 1 by rw [wmatch t ht]; exact hside t ht)
      exact h1.and h2
    · have h2 := (continuousAt_const (y:=(1:ℝ))).eventually_lt hc
        (show 1 < (w (t₀,t)).1 by rw [wmatch t ht]; exact hside t ht)
      exact h1.and h2
  have hY (t : ℝ) (ht : t ∈ Icc l r) : ContDiffAt ℝ ω Y (t₀,t) := by
    have hz : 0 < (w (t₀,t)).1 := hs.trans (hZev t ht).self_of_nhds.1
    have hF := (primitive_contDiffAt (k:=k) (η:=η) (ξ:=ξ) hz.ne').comp (f:=fun q : ℝ × ℝ => (w q).1) (t₀,t) (hWa t ht).fst
    cases rev
    · exact (hWa t ht).snd.sub hF
    · exact (hWa t ht).snd.neg.add hF
  have hX (t : ℝ) (ht : t ∈ Icc l r) : ContDiffAt ℝ ω X (t₀,t) := by
    have hz : 0 < (w (t₀,t)).1 := hs.trans (hZev t ht).self_of_nhds.1
    exact (potential_contDiffAt (s:=s) (j:=j) hz.ne').comp (f:=fun q : ℝ × ℝ => (w q).1) (t₀,t) (hWa t ht).fst
  have hO (t : ℝ) (ht : t ∈ Icc l r) : ∀ᶠ q in 𝓝 (t₀,t),
      HasDerivAt (fun u => w (q.1,u)) (G (w q)) q.2 := by
    have hc : ContinuousAt (fun q : ℝ × ℝ => ((ζ q.1,(0:ℝ)),q.2)) (t₀,t) :=
      (((hζ.continuousAt.comp (f:=(@Prod.fst ℝ ℝ)) continuousAt_fst).prodMk continuousAt_const).prodMk continuousAt_snd)
    have heq : (fun q : ℝ × ℝ => ((ζ q.1,(0:ℝ)),q.2)) (t₀,t) = (γ 0,t-0) := by
      change ((ζ t₀,(0:ℝ)),t) = (γ 0,t-0)
      have H : ζ t₀ = z₀ := hζ0
      rw [H,hz₀,sub_zero]
    exact hc.eventually (heq.symm ▸ hode t ht)
  have hder (t : ℝ) (ht : t ∈ Icc l r) : ∀ᶠ q in 𝓝 (t₀,t),
      0 < deriv (fun u => Y (q.1,u)) q.2 ∧
      HasDerivAt (fun u => X (q.1,u))
        (deriv (fun u => Y (q.1,u)) q.2*(φ (X q)-Y q)) q.2 := by
    filter_upwards [hO t ht,hZev t ht] with q hq hzs
    have hp := hs.trans hzs.1
    have hz : (w q).1 ∈ Branch (Ioi s) side := by
      refine ⟨hzs.1,?_⟩
      cases side <;> exact hzs.2.le
    have hφq : φ (X q) = F (w q).1 := by
      unfold φ X profile
      rw [Function.comp_apply,S.branchInverse_value hz]
    have hx := hq.hasFDerivAt.fst.hasDerivAt
    have hv := hq.hasFDerivAt.snd.hasDerivAt
    have hxd : HasDerivAt (fun t => (w (q.1,t)).1) (ε*(w q).2) q.2 := by simpa [G,standardField] using hx
    have hvd : HasDerivAt (fun t => (w (q.1,t)).2)
        (ε*(-g s j (w q).1+damping k η ξ (w q).1*(w q).2)) q.2 := by
      simpa [G,standardField] using hv
    have hFd := (primitiveF_deriv (k:=k) (η:=η) (ξ:=ξ) hp).comp q.2 hxd
    have hVd := (potentialV_deriv (s:=s) (j:=j) hp).comp q.2 hxd
    cases rev
    · have Hd : HasDerivAt (fun t => Y (q.1,t)) (-ε*g s j (w q).1) q.2 := by
        convert hvd.sub hFd using 1 <;> first | rfl | ring
      rw [Hd.deriv]
      refine ⟨?_,?_⟩
      · cases side
        · have hn := S.gLeft (w q).1 hzs.1 hzs.2
          simpa [hε] using neg_pos.mpr hn
        · have hn := S.gRight (w q).1 hzs.1 hzs.2
          simpa [hε] using hn
      · rw [hφq]
        convert hVd using 1
        · rfl
        · dsimp [F,Y,ordinate]; ring
    · have Hd : HasDerivAt (fun t => Y (q.1,t)) (ε*g s j (w q).1) q.2 := by
        convert hvd.neg.add hFd using 1 <;> first | rfl | ring
      rw [Hd.deriv]
      refine ⟨?_,?_⟩
      · cases side
        · have hn := S.gLeft (w q).1 hzs.1 hzs.2
          simpa [hε] using neg_pos.mpr hn
        · have hn := S.gRight (w q).1 hzs.1 hzs.2
          simpa [hε] using hn
      · rw [hφq]
        convert hVd using 1
        · rfl
        · dsimp [F,Y,ordinate]; ring
  obtain ⟨W,hInv,_,hW⟩ := scalar_family_of_clock (φ:=φ) hl hab hbr hY hX
    (fun t ht => (hder t ht).mono fun _ hz => hz.1)
    (fun t ht => (hder t ht).mono fun _ hz => hz.2)
  refine ⟨W,?_,?_⟩
  · filter_upwards [hInv,hζinv,hζs] with u hI hu hs'
    have he := hI 0 hzero
    have hw : w (u,0) = (ζ u,0) := hinit _
    have hy : Y (u,0) = φ u := by
      unfold φ profile Y
      rw [Function.comp_apply]
      have H := S.branchInverse_value hs'
      rw [hu] at H
      rw [H,hw]
      cases rev <;> simp [ordinate,F]
    have hx : X (u,0) = u := by unfold X; rw [hw]; exact hu
    rwa [hy,hx] at he
  · intro t ht
    have htC : t ∈ Icc l r := ⟨hl.le.trans ht.1,ht.2.trans hbr.le⟩
    have h := hW t ht
    unfold X Y at h
    rwa [wmatch t htC] at h

end Perko.Standard
