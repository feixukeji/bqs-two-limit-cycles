import Perko.MatchingGeometry
import Perko.HalfOrbits
import Perko.Dulac

/-! A true period of a damped mechanical orbit, written as exactly two velocity
graphs. The two crossings of the equilibrium height are obtained from the actual
flow, not imposed as extra input. -/
namespace Perko.OneRoot.ZhangRE
open Set Filter Perko.Standard
open scoped Topology
noncomputable section

private theorem one_downward_turn {v : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hv : Continuous v) (ha : 0 < v a) (hb : v b < 0)
    (hz : ∀ t ∈ Ioo a b, v t = 0 → ∃ d < 0, HasDerivAt v d t) :
    ∃ c ∈ Ioo a b, v c=0 ∧ (∀ t ∈ Ico a c, 0 < v t) ∧ (∀ t ∈ Ioc c b, v t < 0) := by
  obtain ⟨c,hc,hc0⟩ := intermediate_value_Icc' hab.le hv.continuousOn
    (show 0 ∈ Icc (v b) (v a) from ⟨hb.le,ha.le⟩)
  have hac : a<c := lt_of_le_of_ne hc.1 (by rintro rfl; exact ha.ne' hc0)
  have hcb : c<b := lt_of_le_of_ne hc.2 (by rintro rfl; exact hb.ne hc0)
  have hcm : c ∈ Ioo a b := ⟨hac,hcb⟩
  refine ⟨c,hcm,hc0,?_,?_⟩
  · intro t ht; by_contra! H
    obtain ⟨s,hs,he⟩ := intermediate_value_Icc' ht.1 hv.continuousOn (show 0 ∈ Icc (v t) (v a) from ⟨H,ha.le⟩)
    have h1 : a<s := lt_of_le_of_ne hs.1 (by rintro rfl; exact ha.ne' he)
    exact HalfOrbits.strictDowncross_no_two (ordConnected_Ioo : OrdConnected (Ioo a b)) hv.continuousOn hz
      ⟨h1,hs.2.trans_lt (ht.2.trans hcb)⟩ hcm (hs.2.trans_lt ht.2) he hc0
  · intro t ht; by_contra! H
    obtain ⟨s,hs,he⟩ := intermediate_value_Icc' ht.2 hv.continuousOn (show 0 ∈ Icc (v b) (v t) from ⟨hb.le,H⟩)
    have h2 : s<b := lt_of_le_of_ne hs.2 (by rintro rfl; exact hb.ne he)
    exact HalfOrbits.strictDowncross_no_two (ordConnected_Ioo : OrdConnected (Ioo a b)) hv.continuousOn hz
      hcm ⟨(hac.trans ht.1).trans_le hs.1,h2⟩ (ht.1.trans_le hs.1) hc0 he

theorem mechanical_turns {g f : ℝ → ℝ} {l : ℝ} (hl : l<0)
    (hg : ContDiffOn ℝ 1 g (Ioi l)) (hf : ContDiffOn ℝ 1 f (Ioi l)) (hg0 : g 0=0)
    (hgsgn : ∀ x ∈ Ioi l, x≠0 → 0<x*g x)
    {γ : ℝ → Plane} (sol : ∀ t, HasDerivAt γ ((γ t).2,-g (γ t).1-f (γ t).1*(γ t).2) t)
    {T : ℝ} (hT : 0<T) (hper : Function.Periodic γ T)
    (hn : ∃ t, γ t ≠ γ 0) (hmem : ∀ t, l<(γ t).1) :
    ∃ t₀ t₁ t₂ : ℝ, t₀<t₁ ∧ t₁<t₂ ∧ Function.Periodic γ (t₂-t₀) ∧
      (γ t₀).1<0 ∧ 0<(γ t₁).1 ∧ (γ t₂).1=(γ t₀).1 ∧
      (γ t₀).2=0 ∧ (γ t₁).2=0 ∧ (γ t₂).2=0 ∧
      (∀ t ∈ Ioo t₀ t₁, 0<(γ t).2) ∧ (∀ t ∈ Ioo t₁ t₂, (γ t).2<0) := by
  let x := fun t => (γ t).1
  let v := fun t => (γ t).2
  have dx (t) : HasDerivAt x (v t) t := (sol t).fst
  have dv (t) : HasDerivAt v (-g (x t)-f (x t)*v t) t := (sol t).snd
  have vc : Continuous v := continuous_iff_continuousAt.mpr fun t => (dv t).continuousAt
  let I := Ioi (l+1)
  let g' := fun w : ℝ => g (w-1)
  let f' := fun w : ℝ => f (w-1)
  have hin (w : ℝ) (h : w ∈ I) : l < w-1 := by change l+1<w at h; linarith
  have gc : ContDiffOn ℝ 1 g' I := hg.comp (contDiff_id.sub contDiff_const).contDiffOn hin
  have fc : ContDiffOn ℝ 1 f' I := hf.comp (contDiff_id.sub contDiff_const).contDiffOn hin
  obtain ⟨F, hF, DF⟩ := open_interval_primitive isOpen_Ioi (convex_Ioi _) nonempty_Ioi fc.continuousOn
  obtain ⟨V, hV, DV⟩ := open_interval_primitive isOpen_Ioi (convex_Ioi _) nonempty_Ioi gc.continuousOn
  let A w := F w-F 1
  let V₀ w := V w-V 1
  have S : Setup A g' V₀ I := {
    isOpen := isOpen_Ioi, convex := convex_Ioi _, one_mem := by change l+1<1; linarith
    smoothF := hF.sub contDiffOn_const, smoothG := gc, f1 := sub_self _, v1 := sub_self _
    g1 := by simp [g',hg0]
    gLeft := by intro w hw hw1; have h := hgsgn _ (hin w hw) (sub_ne_zero.mpr hw1.ne); exact (mul_pos_iff.mp h).resolve_left (by intro hp; exact (sub_neg.mpr hw1).not_gt hp.1) |>.2
    gRight := by intro w hw hw1; have h := hgsgn _ (hin w hw) (sub_ne_zero.mpr hw1.ne'); exact pos_of_mul_pos_right h (sub_pos.mpr hw1).le
    potential := fun w hw => (DV w hw).sub_const _
  }
  let Φ (t : ℝ) : Plane := (x t+1,v t+A (x t+1))
  have Φper : Function.Periodic Φ T := fun t => by simp [Φ,x,v,hper t]
  have hI t : x t+1 ∈ I := by change l+1<x t+1; linarith [hmem t]
  have φsol (t) : HasDerivAt Φ (field A g' (Φ t)) t := by
    have dx' := (dx t).add_const 1
    have DA : HasDerivAt A (f' (x t+1)) (x t+1) := (DF _ (hI t)).sub_const _
    have dy := (dv t).add (DA.comp t dx')
    convert dx'.prodMk dy using 1
    · rfl
    · apply Prod.ext <;> simp [Φ,field,g',f',A] <;> ring
  have φne : ∃ t u, Φ t ≠ Φ u := by
    obtain ⟨u,hu⟩ := hn
    refine ⟨u,0,fun hh => hu ?_⟩
    have h1 := congrArg Prod.fst hh
    have h2 := congrArg Prod.snd hh
    change x u+1=x 0+1 at h1; change v u+A (x u+1)=v 0+A (x 0+1) at h2
    have hx := add_right_cancel h1
    exact Prod.ext hx (by rw [hx] at h2; exact add_right_cancel h2)
  have j : PeriodicSol (F:=A) (g:=g') I Φ := ⟨φsol,⟨T,hT,Φper⟩,φne,fun t => hI t⟩
  obtain ⟨p,q,hjoin,_,_,hpq⟩ := S.onePair j
  let D := q.last-p.first
  have per : Function.Periodic γ D := by
    intro t
    have h := hpq t
    have h₁ := congrArg Prod.fst h
    have h₂ := congrArg Prod.snd h
    change x (t+D)+1=x t+1 at h₁
    change v (t+D)+A (x (t+D)+1) = v t+A (x t+1) at h₂
    have hx := add_right_cancel h₁
    exact Prod.ext hx (by rw [hx] at h₂; exact add_right_cancel h₂)
  have axis (w : ℝ) (he : (Φ w).1=1) : (Φ w).2=v w := by
    change x w+1=1 at he
    simp [Φ,show x w=0 by linarith,A]
  have pA := p.signFirst; have pB := p.signLast
  have qA := q.signFirst; have qB := q.signLast
  rw [axis _ p.onFirst] at pA; rw [axis _ p.onLast] at pB
  rw [axis _ q.onFirst] at qA; rw [axis _ q.onLast] at qB
  obtain ⟨r,hr,vr,pPos,pNeg⟩ := one_downward_turn p.before vc pA pB (by
    intro t ht hv
    have H := p.side t ht; change 1<x t+1 at H
    have hx : 0<x t := by linarith
    have hgp := pos_of_mul_pos_right (hgsgn _ (hmem t) hx.ne') hx.le
    exact ⟨_,neg_lt_zero.mpr hgp,by simpa [hv] using dv t⟩)
  obtain ⟨s,hs,vs,qNeg,qPos⟩ := one_downward_turn q.before vc.neg
    (show 0 < (-v) q.first from neg_pos.mpr qA) (show (-v) q.last < 0 from neg_lt_zero.mpr qB) (by
      intro t ht hv
      have H := q.side t ht; change x t+1<1 at H
      have hx : x t<0 := by linarith
      have hgn : g (x t)<0 := ((mul_pos_iff.mp (hgsgn _ (hmem t) hx.ne)).resolve_left
        (fun h => (not_lt_of_ge hx.le) h.1)).2
      have hz : v t=0 := by simpa using hv
      exact ⟨_,hgn,by simpa [hz] using (dv t).neg⟩)
  have hpR := p.side r hr; change 1<x r+1 at hpR
  have hpL := q.side s hs; change x s+1<1 at hpL
  have hD : p.first+D=q.last := by dsimp [D]; ring
  have pV (t : ℝ) : v (t+D)=v t := congrArg Prod.snd (per t)
  have ds : s-D<p.first := by linarith [hs.2,hD]
  have dsr : s-D<r := by linarith [hr.1]
  have rs : r<s := by linarith [hr.2,hjoin,hs.1]
  refine ⟨s-D,r,s,dsr,rs,?_,?_,by linarith [hpR],?_,?_,vr,?_,?_,?_⟩
  · simpa [show s-(s-D)=D by ring] using per
  · have H := congrArg Prod.fst (per (s-D)); change x (s-D)<0; rw [show (s-D)+D=s by ring] at H; change x s=x (s-D) at H; linarith
  · have H := congrArg Prod.fst (per (s-D)); simpa only [sub_add_cancel] using H
  · simpa only [sub_add_cancel] using (pV (s-D)).symm.trans (show v (s-D+D)=0 by simpa using (neg_eq_zero.mp vs))
  · exact neg_eq_zero.mp vs
  · intro t ht; change 0<v t
    rcases lt_or_ge t p.first with hh|hh
    · have h := qPos (t+D) (show t+D ∈ Ioc s q.last by constructor <;> linarith [ht.1])
      change -(v (t+D))<0 at h; rw [pV] at h; linarith
    · exact pPos t ⟨hh,ht.2⟩
  · intro t ht; change v t<0
    rcases le_or_gt t p.last with hh|hh
    · exact pNeg t ⟨ht.1,hh⟩
    · have h := qNeg t ⟨hjoin ▸ hh.le,ht.2⟩; change 0 < -(v t) at h; linarith

end
end Perko.OneRoot.ZhangRE
