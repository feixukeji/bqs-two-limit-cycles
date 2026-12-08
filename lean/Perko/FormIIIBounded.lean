import Perko.NormalForms
import OAI.Analysis.LienardCycles.GlobalODE

namespace Perko

open Set Filter OAI.QuinticLienard.GlobalODE
open scoped Topology ContDiff
noncomputable section

/-- A proper differentiable barrier with inward direction on sufficiently
large levels supplies global forward solutions and bounds every such
solution. -/
theorem forwardBounded_of_barrier {X : Field} {E : Plane → ℝ}
    (hX : ContDiff ℝ 1 X) (hE : Differentiable ℝ E)
    (hproper : ∀ M, IsCompact {z | E z ≤ M})
    (hin : ∃ M, ∀ z, M ≤ E z → fderiv ℝ E z (X z) < 0) :
    ForwardBounded X := by
  obtain ⟨M,hin⟩ := hin
  have barrier {γ : ℝ → Plane} {H : ℝ}
      (hc : ContinuousOn γ (Ici 0)) (h0 : E (γ 0)<H)
      (hd : ∀ t>0, E (γ t)=H →
        ∃ d<0, HasDerivAt (E ∘ γ) d t) : ∀ t≥0, E (γ t)<H := by
    intro t ht
    by_contra! hb
    let K := Icc 0 t ∩ {s | H≤E (γ s)}
    have hp : ContinuousOn (E ∘ γ) (Icc 0 t) :=
      hE.continuous.comp_continuousOn (hc.mono fun _ h => h.1)
    have hk : IsCompact K := isCompact_Icc.of_isClosed_subset
      (hp.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici) inter_subset_left
    obtain ⟨s,hs,hm⟩ := hk.exists_isLeast ⟨t,⟨ht,le_rfl⟩,hb⟩
    have hspos : 0<s := lt_of_le_of_ne hs.1.1 (by
      intro he; have : H≤E (γ 0) := he ▸ hs.2; exact h0.not_ge this)
    have he : E (γ s)=H := by
      obtain ⟨u,hu,heu⟩ := intermediate_value_Icc hs.1.1
        (hp.mono (Icc_subset_Icc_right hs.1.2)) ⟨h0.le,hs.2⟩
      have hue : E (γ u)=H := heu
      have hus : s≤u := hm ⟨⟨hu.1,hu.2.trans hs.1.2⟩,hue.ge⟩
      exact (hus.antisymm hu.2) ▸ hue
    obtain ⟨d,hneg,hder⟩ := hd s hspos he
    have hslope := (hder.tendsto_slope.mono_left (nhdsLT_le_nhdsNE s)).eventually (Iio_mem_nhds hneg)
    have hp0 : ∀ᶠ u in 𝓝[<] s, 0<u := nhdsWithin_le_nhds (Ioi_mem_nhds hspos)
    obtain ⟨u,hu,hup,hul⟩ := (hslope.and (hp0.and self_mem_nhdsWithin)).exists
    have hlt : E (γ u)<H := by
      by_contra! heu
      exact hul.not_ge (hm ⟨⟨hup.le,hul.le.trans hs.1.2⟩,heu⟩)
    have hb := div_pos_of_neg_of_neg (show E (γ u)-E (γ s)<0 by rw [he]; exact sub_neg.mpr hlt)
      (sub_neg.mpr hul)
    exact hb.not_gt (by simpa only [slope_def_field,Function.comp_apply] using hu)
  intro z
  let H := max M (E z)+1
  let K := {p | E p≤H}
  have hH : E z<H := lt_add_of_le_of_pos (le_max_right _ _) zero_lt_one
  have hMH : M≤H := (le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one)
  have hK : IsCompact K := hproper H
  constructor
  · obtain ⟨W,k,b,hk,hb,hW⟩ := exists_bounded_lipschitz_cutoff_on X hK
      isOpen_univ (subset_univ K) hX.contDiffOn
    let γ := flow W hk hb z
    have hg0 : γ 0=z := flow_zero W hk hb z
    have hg (t : ℝ) := flow_deriv W hk hb z t
    have hc : Continuous γ := continuous_iff_continuousAt.mpr fun t => (hg t).continuousAt
    have hstay : ∀ t≥0, E (γ t)<H := barrier hc.continuousOn (by rwa [hg0])
      (fun t _ hEq => by
        have hpK : γ t ∈ K := hEq.le
        have hval := (hW _ hpK).eq_of_nhds
        have hd : HasDerivAt γ (X (γ t)) t := hval ▸ hg t
        exact ⟨_,hin _ (hEq ▸ hMH),
          (hE _).hasFDerivAt.comp_hasDerivAt t hd⟩)
    exact ⟨γ,hg0,fun t ht => by
      rw [← (hW _ (hstay t ht).le).eq_of_nhds]
      exact (hg t).hasDerivWithinAt⟩
  · intro γ hg
    have hc : ContinuousOn γ (Ici 0) := fun t ht => (hg.2 t ht).continuousWithinAt
    have hstay : ∀ t≥0, E (γ t)<H := barrier hc (by rwa [hg.1])
      (fun t ht hEq => by
        have hd := (hg.2 t ht.le).hasDerivAt (Ici_mem_nhds ht)
        exact ⟨_,hin _ (hEq ▸ hMH),(hE _).hasFDerivAt.comp_hasDerivAt t hd⟩)
    obtain ⟨R,hR⟩ := hK.exists_bound_of_continuousOn continuous_id.continuousOn
    exact ⟨R,fun t ht => hR _ (hstay t ht).le⟩

namespace NormalForms

def smoothRadius (z : Plane) := Real.sqrt (1+z.1^2+z.2^2)
def barrierWeight (a : ℝ) (z : Plane) := smoothRadius z * Real.exp (-a*(z.1/smoothRadius z))

private theorem radius_pos (z : Plane) : 0 < smoothRadius z := by
  apply Real.sqrt_pos.2
  positivity

private theorem radius_sq (z : Plane) : smoothRadius z^2=1+z.1^2+z.2^2 :=
  Real.sq_sqrt (by positivity)

private theorem radius_component (z : Plane) :
    |z.1| ≤ smoothRadius z ∧ |z.2| ≤ smoothRadius z := by
  constructor
  · nlinarith [sq_abs z.1,abs_nonneg z.1,radius_sq z,(radius_pos z).le,sq_nonneg z.2]
  · nlinarith [sq_abs z.2,abs_nonneg z.2,radius_sq z,(radius_pos z).le,sq_nonneg z.1]

private theorem barrier_derivative (a : ℝ) (z w : Plane) :
    HasDerivAt (fun t : ℝ => barrierWeight a (z+t • w))
      (barrierWeight a z *
        ((1+a*(z.1/smoothRadius z)) *
          ((z.1*w.1+z.2*w.2)/(smoothRadius z)^2)-a*w.1/smoothRadius z)) 0 := by
  have xid : HasDerivAt (fun t : ℝ => z.1+t*w.1) w.1 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).mul_const w.1).const_add z.1
  have yid : HasDerivAt (fun t : ℝ => z.2+t*w.2) w.2 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).mul_const w.2).const_add z.2
  let R (t : ℝ) := Real.sqrt (1+(z.1+t*w.1)^2+(z.2+t*w.2)^2)
  have hS : HasDerivAt (fun t : ℝ => 1+(z.1+t*w.1)^2+(z.2+t*w.2)^2)
      (2*(z.1*w.1+z.2*w.2)) 0 := by
    convert (((xid.pow 2).const_add 1).add (yid.pow 2)) using 1
    simp only [zero_mul,add_zero,Nat.cast_ofNat]
    ring
  have hR : HasDerivAt R ((z.1*w.1+z.2*w.2)/smoothRadius z) 0 := by
    convert hS.sqrt (by simp; positivity) using 1
    simp only [zero_mul,add_zero,smoothRadius]
    ring
  have hr0 : R 0 = smoothRadius z := by simp [R,smoothRadius]
  have hr : R 0 ≠ 0 := hr0 ▸ (radius_pos z).ne'
  have hC := hR.mul (((xid.div hR hr).const_mul (-a)).exp)
  convert hC using 1
  · funext t
    simp [barrierWeight,smoothRadius,R,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  · simp only [hr0,zero_mul,mul_zero,add_zero,barrierWeight,Pi.div_apply]
    field_simp [(radius_pos z).ne']
    ring

private theorem barrier_diff (a : ℝ) : Differentiable ℝ (barrierWeight a) := by
  intro z
  have h : DifferentiableAt ℝ (fun z : Plane => 1+z.1^2+z.2^2) z := by fun_prop
  have hr : DifferentiableAt ℝ smoothRadius z := by
    exact h.sqrt (by positivity)
  have hx : DifferentiableAt ℝ (Prod.fst : Plane → ℝ) z := differentiableAt_fst
  have hy : DifferentiableAt ℝ (fun t : Plane => t.1/smoothRadius t) z :=
    by
      convert hx.mul (hr.inv (radius_pos z).ne') using 1
      funext t
      exact div_eq_mul_inv _ _
  have hE : DifferentiableAt ℝ (fun t : Plane => Real.exp (-a*(t.1/smoothRadius t))) z := by
    fun_prop
  exact DifferentiableAt.mul hr hE

private theorem barrier_lie (a : ℝ) (z w : Plane) :
    fderiv ℝ (barrierWeight a) z w =
      barrierWeight a z *
        ((1+a*(z.1/smoothRadius z)) *
          ((z.1*w.1+z.2*w.2)/(smoothRadius z)^2)-a*w.1/smoothRadius z) := by
  have hn : HasDerivAt (fun t : ℝ => z+t • w) w 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).smul_const w).const_add z
  have hAt : HasFDerivAt (barrierWeight a) (fderiv ℝ (barrierWeight a) z) (z+(0:ℝ) • w) := by
    simpa using (barrier_diff a z).hasFDerivAt
  have hd := (hAt.comp_hasDerivAt 0 hn).deriv
  exact hd.symm.trans (barrier_derivative a z w).deriv

private theorem barrier_sandwich {a : ℝ} (ha : 0 ≤ a) (z : Plane) :
    smoothRadius z*Real.exp (-a) ≤ barrierWeight a z ∧
      barrierWeight a z ≤ smoothRadius z*Real.exp a := by
  have h : |z.1/smoothRadius z| ≤ 1 := by
    rw [abs_div,abs_of_pos (radius_pos z),div_le_iff₀ (radius_pos z),one_mul]
    exact (radius_component z).1
  have h1 := (abs_le.mp h).1
  have h2 := (abs_le.mp h).2
  constructor <;> apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) (radius_pos z).le
  · nlinarith only [mul_nonneg ha (sub_nonneg.mpr h2)]
  · nlinarith only [mul_nonneg ha (show 0 ≤ z.1/smoothRadius z+1 by linarith)]

private theorem proper_barrier {a : ℝ} (ha : 0 ≤ a) (M : ℝ) :
    IsCompact {z : Plane | barrierWeight a z ≤ M} := by
  apply IsCompact.of_isClosed_subset (isCompact_closedBall (0:Plane) (M/Real.exp (-a)))
  · exact isClosed_Iic.preimage (barrier_diff a).continuous
  · intro z hz
    have hS := (barrier_sandwich ha z).1.trans (show barrierWeight a z≤M from hz)
    have hr := (le_div_iff₀ (Real.exp_pos (-a))).2 hS
    rw [Metric.mem_closedBall,dist_zero_right,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
    exact max_le ((radius_component z).1.trans hr) ((radius_component z).2.trans hr)

/-- Strict part of the Form III forward-bounded domain. The smoothed radial
weight avoids a differentiability exception at the origin. The quadratic
angular term dissipates transverse motion at infinity; the linear horizontal
term controls points close to the horizontal axis. -/
theorem formIII_forwardBounded_of_strict {q b d e c : ℝ} (hq : 0 < q) (hc : |c| < 2) :
    ForwardBounded (formIII (-q) b d e c) := by
  let κ := 1-|c|/2
  have hκ : 0<κ := by dsimp [κ]; linarith
  let a := (|c|+1)/κ
  have ha : 0≤a := (div_pos (by positivity) hκ).le
  have hak : a*κ = |c|+1 := div_mul_cancel₀ _ hκ.ne'
  let C := q*(1+a)+(1+a)*(|b+d|+|e|)+a*|b|
  have hC : 0 ≤ C := by dsimp [C]; positivity
  let R := 2+(C^2/4+C)/q
  have hR : 1<R := by dsimp [R]; linarith [div_nonneg (show 0≤C^2/4+C by positivity) hq.le]
  have hRq : (C^2/4+C)<q*R := by
    dsimp [R]
    rw [mul_add, mul_comm q (_ / q),div_mul_cancel₀ _ hq.ne']
    linarith
  apply forwardBounded_of_barrier (E:=barrierWeight a)
    (by unfold formIII; fun_prop) (barrier_diff a) (proper_barrier ha)
  refine ⟨R*Real.exp a,?_⟩
  intro z hz
  let r := smoothRadius z
  let u := z.1/r
  let v := z.2/r
  have hr : 0<r := radius_pos z
  have hRb : R≤r := (mul_le_mul_iff_left₀ (Real.exp_pos a)).mp
    (by simpa only [mul_comm] using hz.trans (barrier_sandwich ha z).2)
  have hr1 : 1≤r := hR.le.trans hRb
  have hu : |u|≤1 := by
    dsimp [u]
    rw [abs_div,abs_of_pos hr,div_le_iff₀ hr,one_mul]
    exact (radius_component z).1
  have hv : |v|≤1 := by
    dsimp [v]
    rw [abs_div,abs_of_pos hr,div_le_iff₀ hr,one_mul]
    exact (radius_component z).2
  have huv : u^2+v^2+1/r^2=1 := by
    dsimp [u,v]
    field_simp [hr.ne']
    nlinarith only [radius_sq z]
  have hsq : |v| *|v|≤|v| := by simpa using mul_le_mul_of_nonneg_left hv (abs_nonneg v)
  have huv' : |u*v|≤1/2 := by
    rw [abs_mul]
    have hs := sq_nonneg (|u|-|v|)
    have hi : 0≤1/r^2 := by positivity
    nlinarith only [hs,huv,hi,sq_abs u,sq_abs v]
  have hquad : c*v*(1+a*u)-a ≤ -1 := by
    have hcv : c*v ≤ |c| := calc
      _ ≤ |c*v| := le_abs_self _
      _ = |c| *|v| := abs_mul _ _
      _ ≤ |c| := by simpa using mul_le_mul_of_nonneg_left hv (abs_nonneg c)
    have hcu : c*(u*v) ≤ |c|/2 := calc
      _ ≤ |c*(u*v)| := le_abs_self _
      _ = |c| *|u*v| := abs_mul _ _
      _ ≤ |c|/2 := by simpa only [mul_one_div] using mul_le_mul_of_nonneg_left huv' (abs_nonneg c)
    have hmul := mul_le_mul_of_nonneg_left hcu ha
    dsimp [κ] at hak
    linarith only [hak,hcv,hmul,
      show c*v*(1+a*u)-a=c*v+a*(c*(u*v))-a by ring]
  let lin := (1+a*u)*(-q*u^2+(b+d)*u*v+e*v^2) + a*q*u-a*b*v
  have hL : lin ≤ -q+C*(|v|+1/r^2) := by
    have h1 : |1+a*u|≤1+a := calc
      _ ≤ |(1:ℝ)|+|a*u| := abs_add_le _ _
      _ = 1+a*|u| := by simp [abs_mul,abs_of_nonneg ha]
      _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_left hu ha]
    have hv2 : v^2 ≤ |v| := by nlinarith only [hsq,sq_abs v]
    have hs : 0≤v^2+1/r^2 := by positivity
    have hlin1 : q*(1+a*u)*(v^2+1/r^2) ≤ q*(1+a)*(|v|+1/r^2) := by
      have hh := (le_abs_self (1+a*u)).trans h1
      rw [mul_assoc,mul_assoc]
      apply mul_le_mul_of_nonneg_left _ hq.le
      exact (mul_le_mul_of_nonneg_right hh hs).trans
        (mul_le_mul_of_nonneg_left (add_le_add_left hv2 _) (by positivity))
    have huv2 : |u*v|≤|v| := by
      simpa only [abs_mul,one_mul] using mul_le_mul_of_nonneg_right hu (abs_nonneg v)
    have hlin2 : (1+a*u)*((b+d)*u*v+e*v^2) ≤ (1+a)*(|b+d|+|e|)*|v| := by
      have hsum : |(b+d)*u*v+e*v^2|≤ (|b+d|+|e|)*|v| := by
        calc
          _ ≤ |(b+d)*u*v|+|e*v^2| := abs_add_le _ _
          _ = |b+d| *|u*v|+|e| *v^2 := by rw [mul_assoc,abs_mul (b+d),abs_mul e,abs_of_nonneg (sq_nonneg v)]
          _ ≤ |b+d| *|v|+|e| *|v| := add_le_add
            (mul_le_mul_of_nonneg_left huv2 (abs_nonneg _))
            (mul_le_mul_of_nonneg_left hv2 (abs_nonneg _))
          _ = _ := by ring
      calc
        _ ≤ |(1+a*u)*((b+d)*u*v+e*v^2)| := le_abs_self _
        _ = |1+a*u| *|(b+d)*u*v+e*v^2| := abs_mul _ _
        _ ≤ (1+a)*((|b+d|+|e|)*|v|) := mul_le_mul h1 hsum (abs_nonneg _) (by positivity)
        _ = _ := by ring
    have hlin3 : -a*b*v ≤ a*|b| *|v| := by
      calc
        _ ≤ |-a*b*v| := le_abs_self _
        _ = _ := by simp [abs_mul,abs_of_nonneg ha]
    have hform : lin = -q+q*(1+a*u)*(v^2+1/r^2)+(1+a*u)*((b+d)*u*v+e*v^2)-a*b*v := by
      dsimp [lin]
      linear_combination (-q*(1+a*u))*huv
    rw [hform]
    dsimp [C]
    have hExtra : 0≤((1+a)*(|b+d|+|e|)+a*|b|)*(1/r^2) := by positivity
    linarith only [hlin1,hlin2,hlin3,hExtra]
  have hterm : C*|v|-r*v^2 ≤ (C^2/4)/r := by
    apply (le_div_iff₀ hr).mpr
    nlinarith only [sq_nonneg (2*r*|v|-C),
      show r^2*|v|^2=r^2*v^2 by rw [sq_abs]]
  have hsmall : C*(1/r^2) ≤ C/r := by
    apply (le_div_iff₀ hr).mpr
    have he : C*(1/r^2)*r = C/r := by field_simp
    rw [he]
    exact (div_le_iff₀ hr).mpr (by nlinarith only [mul_nonneg hC (sub_nonneg.mpr hr1)])
  have hneg : lin+r*v^2*(c*v*(1+a*u)-a)<0 := by
    have hh := mul_le_mul_of_nonneg_left hquad (show 0≤r*v^2 by positivity)
    have hrr : C^2/4+C < q*r := hRq.trans_le (mul_le_mul_of_nonneg_left hRb hq.le)
    have hss := (div_lt_iff₀ hr).mpr hrr
    rw [add_div] at hss
    linarith only [hL,hterm,hsmall,hh,hss]
  rw [barrier_lie]
  apply mul_neg_of_pos_of_neg (mul_pos hr (Real.exp_pos _))
  have hxy : z.1=u*r ∧ z.2=v*r := ⟨(div_mul_cancel₀ _ hr.ne').symm,(div_mul_cancel₀ _ hr.ne').symm⟩
  have hEq : (1+a*(z.1/smoothRadius z)) *
      ((z.1*(formIII (-q) b d e c z).1+z.2*(formIII (-q) b d e c z).2)/(smoothRadius z)^2)
        - a*(formIII (-q) b d e c z).1/smoothRadius z
      = lin+r*v^2*(c*v*(1+a*u)-a) := by
    change (1+a*(z.1/r)) *
      ((z.1*(formIII (-q) b d e c z).1+z.2*(formIII (-q) b d e c z).2)/r^2)
        - a*(formIII (-q) b d e c z).1/r = _
    unfold formIII
    rw [hxy.1,hxy.2]
    dsimp only [lin]
    field_simp [hr.ne']
    ring
  rwa [hEq]

end NormalForms
end
end Perko
