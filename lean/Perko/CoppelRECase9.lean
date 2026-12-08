import Perko.Transport

namespace Perko.CoppelRE

/-- In case 9 the residue at the negative damping root is small enough
to recover the stronger cross-branch quotient comparison. -/
theorem negativeResidue_bound {a d h c beta zeta : ℝ}
    (ha : 0<a) (hd : 0<d) (hh : 0<h) (hc : 0<c) (hc2 : c<2)
    (hb : 0<beta) (hz : 0<zeta)
    (hprod : c*zeta*beta=d*a*h) (hbeta : beta*(d+a) ≤ d*a)
    (htrace : 1+d*a < c*h) :
    0 < (h+beta)*(d-beta)*(a-beta)/(zeta+beta) ∧
    (h+beta)*(d-beta)*(a-beta)/(zeta+beta) < c*beta := by
  let s := d*a
  let t := d+a
  have hs : 0<s := mul_pos hd ha
  have ht : 0<t := add_pos hd ha
  have hda : beta<d := by
    by_contra! H
    have := mul_nonneg (sub_nonneg.mpr H) ht.le
    have h := mul_pos hd hd
    change beta*t ≤ s at hbeta
    dsimp [s,t] at *
    nlinarith
  have had : beta<a := by
    by_contra! H
    have := mul_nonneg (sub_nonneg.mpr H) ht.le
    have h := mul_pos ha ha
    change beta*t ≤ s at hbeta
    dsimp [s,t] at *
    nlinarith
  refine ⟨div_pos (mul_pos (mul_pos (add_pos hh hb) (sub_pos.mpr hda))
    (sub_pos.mpr had)) (add_pos hz hb),?_⟩
  have hts : 4*s ≤ t^2 := by dsimp [s,t]; nlinarith [sq_nonneg (d-a)]
  have hbt : 4*beta≤t := by
    change beta*t ≤ s at hbeta
    apply le_of_mul_le_mul_right _ ht
    nlinarith
  have ht1 : 4*s ≤ t*(1+s) := by
    have hsq : (4*s)^2 ≤ (t*(1+s))^2 := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr hts) (sq_nonneg (1+s)),
        mul_nonneg hs.le (sq_nonneg (s-1))]
    by_contra! H
    have H0 : 0 < t*(1+s)+4*s := by positivity
    nlinarith only [hsq,mul_pos H0 (sub_pos.mpr H)]
  have ht2 : c*s < (1+s)*(t-beta) := by
    have H : 0 ≤ (t-4*beta)*(1+s) := mul_nonneg (by linarith) (by positivity)
    nlinarith only [H, ht1, mul_pos (sub_pos.mpr hc2) hs,hs]
  have htb : 0 < t-beta := by linarith
  have H : s*(1+s)<c*(beta*c*zeta) := by
    change c*zeta*beta=s*h at hprod
    change 1+s<c*h at htrace
    nlinarith only [mul_lt_mul_of_pos_left htrace hs, congrArg (fun x=>c*x) hprod]
  have H' : c*s^2 < c*((beta*c*zeta)*(t-beta)) := by
    have hin := mul_lt_mul_of_pos_right H htb
    have hin' := mul_lt_mul_of_pos_left ht2 hs
    nlinarith only [hin,hin']
  have H'' : s^2 < (beta*c*zeta)*(t-beta) := by
    exact lt_of_mul_lt_mul_left H' hc.le
  have Hbig : s^2 < (c*zeta+s)*beta*(t-beta) := by
    nlinarith only [H'',mul_pos (mul_pos hs hb) htb]
  have hmul : (h+beta)*s=beta*(c*zeta+s) := by
    change c*zeta*beta=s*h at hprod
    nlinarith only [hprod]
  apply (div_lt_iff₀ (add_pos hz hb)).mpr
  apply lt_of_mul_lt_mul_right _ hs.le
  have hp : c*s*beta*(zeta+beta) - beta*(c*zeta+s)*(d-beta)*(a-beta) =
      beta*(c*s*beta-s^2+(c*zeta+s)*beta*(t-beta)) := by dsimp [s,t]; ring
  have hb' : 0 < beta*(c*s*beta-s^2+(c*zeta+s)*beta*(t-beta)) :=
    mul_pos hb (by nlinarith only [Hbig,mul_pos (mul_pos hc hs) hb])
  nlinarith only [hp, hb',congrArg (fun x => x*(d-beta)*(a-beta)) hmul]

/-- Quotient-slope bound on both outer branches of case 9.
The left and right branches compare against the same explicit constant. -/
theorem slope_threshold {c z beta zeta A B : ℝ}
    (hc : 0<c) (hc2 : c<2) (hz : 0<z) (hb : 0<beta)
    (hA : A≤0) (hB : B<c*beta)  :
    c*z*(1-A/(z-zeta)^2-B/(z+beta)^2) > c*z-1 := by
  have hp : 0<(z+beta)^2 := by positivity
  have h0 : c*z*B < (z+beta)^2 := by
    have h1 := mul_lt_mul_of_pos_left hB (mul_pos hc hz)
    have h2 := mul_pos (show 0 < 4-c^2 by nlinarith [mul_pos (sub_pos.mpr hc2) (show 0 < c+2 by linarith)])
      (mul_pos hz hb)
    nlinarith only [h1,h2,sq_nonneg (z-beta)]
  have h1 : c*z*B/(z+beta)^2 < 1 := (div_lt_iff₀ hp).mpr (by simpa using h0)
  have h2 : 0≤ -(c*z)*(A/(z-zeta)^2) := mul_nonneg_of_nonpos_of_nonpos
    (neg_nonpos.mpr (mul_pos hc hz).le) (div_nonpos_of_nonpos_of_nonneg hA (sq_nonneg _))
  rw [mul_div_assoc] at h1
  nlinarith only [h1,h2]


theorem case9_positive_roots {a d h c : ℝ}
    (ha : 0<a) (hd : 0<d) (hh : 0<h) (hc : 0<c)
    (hH : (d+a)^2*h ≤ d+a+c*(d*a)) (hTB : 1+d*a<c*h) :
    ∃ beta zeta, 0<beta ∧ 0<zeta ∧ zeta<h ∧ c*zeta*beta=d*a*h ∧
      zeta-beta=1/c ∧ beta*(d+a)≤d*a := by
  let s := d*a
  let t := d+a
  let Q := Real.sqrt (1+4*c*s*h)
  let beta := (Q-1)/(2*c)
  let zeta := (Q+1)/(2*c)
  have hs : 0<s := mul_pos hd ha
  have ht : 0<t := add_pos hd ha
  have hQ : Q^2=1+4*c*s*h := Real.sq_sqrt (by positivity)
  have hq0 : 0≤Q := Real.sqrt_nonneg _
  have hq1 : 1<Q := by
    by_contra! H
    nlinarith only [hQ,mul_nonneg hq0 (sub_nonneg.mpr H),mul_pos (mul_pos hc hs) hh,
      H]
  have hb : 0<beta := div_pos (sub_pos.mpr hq1) (by positivity)
  have hz : 0<zeta := div_pos (by linarith) (by positivity)
  have hprod : c*zeta*beta=s*h := by
    unfold zeta beta
    field_simp [hc.ne']
    nlinarith only [hQ]
  have hdiff : zeta-beta=1/c := by
    unfold zeta beta
    field_simp [hc.ne']
    ring
  have hcz : c*zeta=1+c*beta := by
    have H := congrArg (fun x:ℝ => c*x) hdiff
    rw [mul_one_div_cancel hc.ne'] at H
    nlinarith only [H]
  have hzh : zeta<h := by
    by_contra! H
    have hmono : c*(zeta-h)*(h+beta)≥0 := mul_nonneg (mul_nonneg hc.le (sub_nonneg.mpr H)) (add_pos hh hb).le
    change 1+s<c*h at hTB
    nlinarith only [hmono,hprod,congrArg (fun x:ℝ=>x*h) hcz,mul_pos hh (sub_pos.mpr hTB)]
  have hbT : beta*t ≤ s := by
    by_contra! H
    have hT : 0 < t^2*(beta-s/t)*(1+c*(beta+s/t)) := by
      have hf : s/t<beta := (div_lt_iff₀ ht).mpr H
      positivity
    have hEq : t^2*(beta-s/t)*(1+c*(beta+s/t)) =
        t^2*(beta*(1+c*beta))-s*(t+c*s) := by field_simp [ht.ne']; ring
    change t^2*h≤t+c*s at hH
    have hC : t^2*(s*h)≤ s*(t+c*s) := by
      nlinarith only [mul_le_mul_of_nonneg_left hH hs.le]
    have hP : beta*(1+c*beta)=s*h := by rw [← hcz]; nlinarith only [hprod]
    rw [hEq,hP] at hT
    linarith
  exact ⟨beta,zeta,hb,hz,hzh,hprod,hdiff,hbT⟩

/-- Rational partial fraction formula on the two outer branches. -/
theorem partial_fraction {d a h beta zeta z : ℝ}
    (hZB : zeta+beta ≠ 0) (hZ : z-zeta ≠ 0) (hB : z+beta ≠ 0) :
    (z-h)*(z+d)*(z+a)/((z-zeta)*(z+beta)) =
    z+(d+a-h+zeta-beta)
      + ((zeta-h)*(zeta+d)*(zeta+a)/(zeta+beta))/(z-zeta)
      + ((h+beta)*(d-beta)*(a-beta)/(zeta+beta))/(z+beta) := by
  field_simp [hZB,hZ,hB]
  ring

/-- Explicit comparison that replaces monotonicity of the weight
in the difficult upper-nest case. The same separating threshold works
for all positions left of the damping root or right of the focus. -/
theorem case9_quotient_threshold
    {a d h c beta zeta : ℝ}
    (ha : 0<a) (hd : 0<d) (hh : 0<h) (hc : 0<c) (hc2 : c<2)
    (hb : 0<beta) (hz : 0<zeta) (hzh : zeta<h)
    (hprod : c*zeta*beta=d*a*h) (hdiff : zeta-beta=1/c)
    (hbeta : beta*(d+a)≤d*a) (hTB : 1+d*a<c*h) :
    let G := fun z : ℝ => (z-h)*(z+d)*(z+a)/z^2
    let f := fun z : ℝ => c-1/z-(d*a*h)/z^2
    ∀ zl zr, 0<zl → zl<zeta → h<zr →
      deriv (fun z => G z/f z) zl/f zl < 1/c^2 ∧
        1/c^2 < deriv (fun z => G z/f z) zr/f zr := by
  intro G f zl zr hl hlz hr
  let A := (zeta-h)*(zeta+d)*(zeta+a)/(zeta+beta)
  let B := (h+beta)*(d-beta)*(a-beta)/(zeta+beta)
  have hAn : A≤0 := (div_neg_of_neg_of_pos
    (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (sub_neg.mpr hzh) (add_pos hz hd)) (add_pos hz ha)) (add_pos hz hb)).le
  have hBc : B<c*beta := (negativeResidue_bound ha hd hh hc hc2 hb hz hprod hbeta hTB).2
  have hcz : c*(zeta-beta)=1 := by rw [hdiff, mul_one_div_cancel hc.ne']
  have hFn (x : ℝ) (hx : 0<x) : f x = c*(x-zeta)*(x+beta)/x^2 := by
    unfold f
    field_simp [hx.ne']
    linear_combination hprod+x*hcz
  have hFk (x : ℝ) (hx : 0<x) (hh : x ≠ zeta) :
      HasDerivAt (fun z => G z/f z)
        ((1-A/(x-zeta)^2-B/(x+beta)^2)/c) x := by
    have hL : x-zeta ≠ 0 := sub_ne_zero.mpr hh
    have hR : x+beta ≠ 0 := (add_pos hx hb).ne'
    have hF (x : ℝ) (hx : 0<x) (hh : x ≠ zeta) :
        G x/f x = (x+(d+a-h+zeta-beta)+A/(x-zeta)+B/(x+beta))/c := by
      rw [← partial_fraction (add_pos hz hb).ne' (sub_ne_zero.mpr hh) (add_pos hx hb).ne']
      rw [hFn x hx]
      unfold G
      field_simp [hc.ne',hx.ne',sub_ne_zero.mpr hh,(add_pos hx hb).ne']
    have hd := ((((hasDerivAt_id x).add_const (d+a-h+zeta-beta)).add
      ((hasDerivAt_const x A).div ((hasDerivAt_id x).sub_const zeta) hL)).add
      ((hasDerivAt_const x B).div ((hasDerivAt_id x).add_const beta) hR)).div_const c
    have hd' : HasDerivAt (fun x => (x+(d+a-h+zeta-beta)+A/(x-zeta)+B/(x+beta))/c)
        ((1-A/(x-zeta)^2-B/(x+beta)^2)/c) x := by
      convert hd using 1
      · rfl
      · simp [id_eq,mul_one]
        ring
    apply hd'.congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds hx,(continuousAt_id (x:=x)).eventually_ne hh] with x hx hnx
    exact hF x hx hnx
  have hfl : f zl<0 := by
    rw [hFn zl hl]
    exact div_neg_of_neg_of_pos
      (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hc (sub_neg.mpr hlz)) (add_pos hl hb)) (by positivity)
  have hzR := hzh.trans hr
  have hzr : 0<zr := hh.trans hr
  have hfr : 0<f zr := by
    rw [hFn zr (hh.trans hr)]
    exact div_pos (mul_pos (mul_pos hc (sub_pos.mpr hzR)) (add_pos (hh.trans hr) hb)) (by positivity)
  rw [(hFk zl hl hlz.ne).deriv,(hFk zr (hh.trans hr) hzR.ne').deriv]
  have hsep (x : ℝ) (hx : 0<x) (_hneq : x≠zeta) :
      f x/c^2 < ((1-A/(x-zeta)^2-B/(x+beta)^2)/c) := by
    have hslope := slope_threshold (zeta:=zeta) hc hc2 hx hb hAn hBc
    have hf : f x*x = c*x-1-(d*a*h)/x := by
      unfold f; field_simp [hx.ne']
    have hp : 0<d*a*h/x := by positivity
    apply (div_lt_iff₀ (show 0<c^2 by positivity)).mpr
    apply lt_of_mul_lt_mul_right _ hx.le
    rw [hf]
    have he : (((1-A/(x-zeta)^2-B/(x+beta)^2)/c)*c^2)*x =
        c*x*(1-A/(x-zeta)^2-B/(x+beta)^2) := by field_simp [hc.ne']
    rw [he]
    linarith only [hslope,hp]
  have hleft : ((1-A/(zl-zeta)^2-B/(zl+beta)^2)/c)/f zl < 1/c^2 := by
    apply (div_lt_iff_of_neg hfl).mpr
    simpa [div_eq_inv_mul, mul_comm] using hsep zl hl hlz.ne
  have hright : 1/c^2 < ((1-A/(zr-zeta)^2-B/(zr+beta)^2)/c)/f zr := by
    apply (lt_div_iff₀ hfr).mpr
    simpa [div_eq_inv_mul, mul_comm] using hsep zr (hh.trans hr) hzR.ne'
  exact ⟨hleft,hright⟩


open Set OneRoot

/-- Case 9 quotient comparison in centered logarithmic coordinate.
No unproved generalized-velocity count is invoked. -/
theorem case9_centered_count {a d h c : ℝ}
    (ha : 0<a) (hd : 0<d) (hh : 0<h) (hc : 0<c) (hc2 : c<2)
    (hH : (d+a)^2*h ≤ d+a+c*(d*a)) (hTB : 1+d*a<c*h) :
    let Z := fun u : ℝ => h*Real.exp u
    AtMostOne (IsLimitCycle (damping
      (fun u => Z u*Transport.plusG d a h (Z u))
      (fun u => -(Z u*Transport.plusK d a h c (Z u))))) := by
  intro Z
  let G := Transport.plusG d a h
  let f := Transport.plusK d a h c
  let g₁ := fun u => Z u*G (Z u)
  let f₁ := fun u => Z u*f (Z u)
  obtain ⟨beta,zeta,hb,hz,hzh,hprod,hdiff,hbeta⟩ := case9_positive_roots ha hd hh hc hH hTB
  let u₀ := Real.log (zeta/h)
  have hp (x : ℝ) : 0<Z x := mul_pos hh (Real.exp_pos _)
  have hMono : StrictMono Z := fun _ _ h => mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr h) hh
  have hZ0 : Z 0=h := by simp [Z]
  have hZu : Z u₀=zeta := by unfold Z u₀; rw [Real.exp_log (div_pos hz hh)]; field_simp
  have hu₀ : u₀<0 := hMono.lt_iff_lt.mp (by rwa [hZu,hZ0])
  have hZDer (u : ℝ) : HasDerivAt Z (Z u) u := by
    simpa using (Real.hasDerivAt_exp u).const_mul h
  have hGs : ContDiff ℝ 1 g₁ := by
    unfold g₁ G Transport.plusG
    have hD : ContDiff ℝ 1 Z := contDiff_const.mul Real.contDiff_exp
    exact hD.mul (((hD.sub contDiff_const).mul (hD.add contDiff_const)).mul
      (hD.add contDiff_const) |>.div (hD.pow _) (fun x => pow_ne_zero _ (hp x).ne'))
  have hFs : ContDiff ℝ 1 f₁ := by
    unfold f₁ f Transport.plusK
    have hD : ContDiff ℝ 1 Z := contDiff_const.mul Real.contDiff_exp
    exact hD.mul ((contDiff_const.sub (contDiff_const.div hD (fun x => (hp x).ne'))).sub
      (contDiff_const.div (hD.pow _) (fun x => pow_ne_zero _ (hp x).ne')))
  have hcz : c*(zeta-beta)=1 := by rw [hdiff, mul_one_div_cancel hc.ne']
  have hFn (x : ℝ) (hx : 0<x) : f x = c*(x-zeta)*(x+beta)/x^2 := by
    unfold f Transport.plusK
    field_simp [hx.ne']
    linear_combination hprod+x*hcz
  have hgsgn (u : ℝ) (hu : u≠0) : 0<u*g₁ u := by
    have hp' := hp u
    have hd' : 0<(Z u+d)*(Z u+a)/Z u:=by positivity
    have H : u*g₁ u=(u*(Z u-h))*((Z u+d)*(Z u+a)/Z u) := by
      unfold g₁ G Transport.plusG; field_simp [hp'.ne']
    rw [H]
    apply mul_pos _ hd'
    rcases lt_or_gt_of_ne hu with h|h
    · exact mul_pos_of_neg_of_neg h (sub_neg.mpr (hZ0 ▸ hMono h))
    · exact mul_pos h (sub_pos.mpr (hZ0 ▸ hMono h))
  have hfsgn (u : ℝ) (hu : u≠u₀) : 0<(u-u₀)*f₁ u := by
    have hp' := hp u
    have hd' : 0<c*(Z u+beta)/Z u:=by positivity
    have H : (u-u₀)*f₁ u=((u-u₀)*(Z u-zeta))*(c*(Z u+beta)/Z u) := by
      unfold f₁; rw [hFn _ hp']; field_simp [hp'.ne']
    rw [H]
    apply mul_pos _ hd'
    rcases lt_or_gt_of_ne hu with h|h
    · exact mul_pos_of_neg_of_neg (sub_neg.mpr h) (sub_neg.mpr (hZu ▸ hMono h))
    · exact mul_pos (sub_pos.mpr h) (sub_pos.mpr (hZu ▸ hMono h))
  have hf0 : f₁ u₀=0 := by unfold f₁; rw [hZu,hFn _ hz]; simp
  have hcv (u : ℝ) (hu : u≠u₀) :
      deriv (fun u => g₁ u/f₁ u) u/f₁ u = deriv (fun x => G x/f x) (Z u)/f (Z u) := by
    have he : (fun u => g₁ u/f₁ u) = (fun x => G x/f x) ∘ Z := by
      funext x
      change Z x*G (Z x)/(Z x*f (Z x))=G (Z x)/f (Z x)
      rw [mul_div_mul_left _ _ (hp x).ne']
    have hp' := hp u
    have hfu : f (Z u) ≠ 0 := by
      rw [hFn _ hp']
      exact div_ne_zero (mul_ne_zero (mul_ne_zero hc.ne'
        (sub_ne_zero.mpr (fun H => hu (hMono.injective (H.trans hZu.symm)))))
        (add_pos hp' hb).ne') (pow_ne_zero _ hp'.ne')
    have hD : DifferentiableAt ℝ (fun x => G x/f x) (Z u) := by
      apply DifferentiableAt.div
      · change DifferentiableAt ℝ (fun x : ℝ => (x-h)*(x+d)*(x+a)/x^2) (Z u)
        fun_prop (disch := positivity)
      · change DifferentiableAt ℝ (fun x : ℝ => c-1/x-d*a*h/x^2) (Z u)
        fun_prop (disch := positivity)
      · exact hfu
    rw [he,(hD.hasDerivAt.comp u (hZDer u)).deriv]
    unfold f₁
    rw [mul_comm (Z u),mul_div_mul_right _ _ (hp u).ne']
  have hcount : AtMostOne (IsLimitCycle (damping g₁ f₁)) := by
    intro A B hA hB
    obtain ⟨hcA,hnA,_⟩ := TimeChange.periodic_compact hA.1
    obtain ⟨hcB,_,_⟩ := TimeChange.periodic_compact hB.1
    obtain ⟨m,hm,hmin⟩ := (hcA.union hcB).exists_isMinOn
      (hnA.mono (subset_union_left : A ⊆ A ∪ B)) continuous_fst.continuousOn
    let l := min u₀ m.1 - 1
    have hlt : l<u₀ := by dsimp [l]; linarith [min_le_left u₀ m.1]
    have hs (x : Plane) (hx : x ∈ A ∪ B) : l<x.1 := by
      have hh : m.1≤x.1 := hmin hx
      dsimp [l]; linarith [min_le_right u₀ m.1]
    have hg0 : g₁ 0=0 := by simp [g₁,G,hZ0,Transport.plusG]
    have hcross := case9_quotient_threshold ha hd hh hc hc2 hb hz hzh hprod hdiff hbeta hTB
    have hLo (y : ℝ) (hy : y ∈ Ioo l u₀) :
        deriv (fun x => g₁ x/f₁ x) y/f₁ y < 1/c^2 := by
      rw [hcv y hy.2.ne]
      have H := hMono hy.2
      rw [hZu] at H
      exact (hcross _ (h+1) (hp y) H (by linarith)).1
    have hHi (x : ℝ) (hx : x ∈ Ioi (0:ℝ)) :
        1/c^2 < deriv (fun x => g₁ x/f₁ x) x/f₁ x := by
      rw [hcv x (ne_of_gt (hu₀.trans hx))]
      have H := hMono (show 0 < x from hx)
      rw [hZ0] at H
      exact (hcross (zeta/2) _ (by positivity) (by linarith) H).2
    exact ZhangRE.atMostOne_of_ratio_threshold hlt hu₀ hGs.contDiffOn hFs.contDiffOn hg0
      (fun x _ => hgsgn x) (fun x _ => hfsgn x) hf0 (1/c^2) (by positivity) hLo hHi
      A B ⟨hA.1,fun x hx => hs x (Or.inl hx)⟩ ⟨hB.1,fun x hx => hs x (Or.inr hx)⟩
  have hReverse (A B : Set Plane) (hA : IsLimitCycle (damping g₁ (-f₁)) A)
      (hB : IsLimitCycle (damping g₁ (-f₁)) B) : A=B := by
    let T := reflectVelocity g₁ f₁
    exact Set.image_injective.mpr T.coordinates.injective
      (hcount _ _ (T.limitCycle_image (reverse_cycle hA)) (T.limitCycle_image (reverse_cycle hB)))
  exact hReverse


/-- Transfer the centered logarithmic criterion back to the actual positive
z-strip. Only the local field on that open strip is used for isolation. -/
theorem case9_upper_count {a d h c : ℝ}
    (ha : 0<a) (hd : 0<d) (hh : 0<h) (hc : 0<c) (hc2 : c<2)
    (hH : (d+a)^2*h ≤ d+a+c*(d*a)) (hTB : 1+d*a<c*h) :
    AtMostOne (IsLimitCycleIn
      (lienard (Transport.plusG d a h) (Transport.plusK d a h c)) {p | 0<p.1}) := by
  let Z (x : ℝ) := h*Real.exp x
  let G := Transport.plusG d a h
  let f := Transport.plusK d a h c
  let Y := lienard G f
  let X := damping (fun x => Z x*G (Z x)) (fun x => -(Z x*f (Z x)))
  let U : Set Plane := {p | 0<p.1}
  let E (p : Plane) : Plane := (Z p.1,p.2)
  let P (q : Plane) : Plane := (Real.log (q.1/h),q.2)
  have ho : IsOpen U := isOpen_lt continuous_const continuous_fst
  have hp (x : ℝ) : 0<Z x := mul_pos hh (Real.exp_pos _)
  have hEc : Continuous E := (continuous_const.mul (Real.continuous_exp.comp continuous_fst)).prodMk continuous_snd
  have hleft (p : Plane) : P (E p)=p := by
    apply Prod.ext
    · change Real.log (h*Real.exp p.1/h)=p.1
      rw [mul_div_cancel_left₀ _ hh.ne',Real.log_exp]
    · rfl
  have hright (q : Plane) (hq : q∈U) : E (P q)=q := by
    apply Prod.ext
    · change h*Real.exp (Real.log (q.1/h))=q.1
      rw [Real.exp_log (div_pos hq hh),mul_div_cancel₀ _ hh.ne']
    · rfl
  have Hinj : Function.Injective E := Function.LeftInverse.injective hleft
  have hPinj : InjOn P U := fun x hx y hy he => by
    rw [← hright x hx,← hright y hy,he]
  have hEper (D : Set Plane) (hD : IsPeriodicOrbit X D) : IsPeriodicOrbit Y (E '' D) := by
    let R := fun p : Plane => p.1
    obtain ⟨γ,T,hT,hper,hsol,⟨i,hi⟩,rfl⟩ := hD
    have hd : IsPeriodicOrbit (fun p => R p • Y p) (E '' range γ) := by
      refine ⟨E ∘ γ,T,hT,fun t => congrArg E (hper t),?_,⟨i,fun H => hi (Hinj H)⟩,Set.range_comp _ _⟩
      intro t
      have hx : HasDerivAt (fun t => (γ t).1) (γ t).2 t := by
        simpa [X,damping] using (hsol t).hasFDerivAt.fst.hasDerivAt
      have hy : HasDerivAt (fun t => (γ t).2) (Z (γ t).1*(-G (Z (γ t).1)+f (Z (γ t).1)*(γ t).2)) t := by
        have H : HasDerivAt (fun t => (γ t).2) (X (γ t)).2 t := by
          simpa using (hsol t).hasFDerivAt.snd.hasDerivAt
        convert H using 1
        change _ = -(Z (γ t).1*G (Z (γ t).1)) - (-(Z (γ t).1*f (Z (γ t).1)))*(γ t).2
        ring
      have hzD : HasDerivAt Z (Z (γ t).1) (γ t).1 := (Real.hasDerivAt_exp _).const_mul h
      have H := (hzD.comp t hx).prodMk hy
      exact H
    exact TimeChange.positive_periodic_image (ρ:=fun p=>p.1⁻¹)
      (continuous_fst.continuousOn.inv₀ (by rintro _ ⟨t,ht,rfl⟩; exact (hp _).ne'))
      (by rintro _ ⟨t,ht,rfl⟩; exact inv_pos.mpr (hp _))
      (by rintro _ ⟨t,ht,rfl⟩; change Y (E t) = (Z t.1)⁻¹ • ((Z t.1) • Y (E t)); rw [inv_smul_smul₀ (hp _).ne'])
      hd
  have hPper (D : Set Plane) (hD : IsPeriodicOrbit Y D) (hDU : D⊆U) :
      IsPeriodicOrbit X (P '' D) := by
    have hd := TimeChange.positive_periodic_image (ρ:=Prod.fst) continuous_fst.continuousOn
      (fun p hp => hDU hp) (fun _ _ => rfl) hD
    obtain ⟨γ,T,hT,hper,hsol,⟨i,hi⟩,hγ⟩ := hd
    have hMem (t : ℝ) : γ t∈U := hDU (hγ ▸ mem_range_self t)
    refine ⟨P ∘ γ,T,hT,fun t => congrArg P (hper t),?_,
      ⟨i,fun H => hi (hPinj (hMem i) (hMem 0) H)⟩,?_⟩
    · intro t
      have hn : 0<(γ t).1 := hMem t
      have hx : HasDerivAt (fun t => (γ t).1) ((γ t).1*(γ t).2) t := by
        simpa [Y,lienard] using (hsol t).hasFDerivAt.fst.hasDerivAt
      have hy : HasDerivAt (fun t => (γ t).2)
          ((γ t).1*(-G (γ t).1+f (γ t).1*(γ t).2)) t := by
        simpa [Y,lienard] using (hsol t).hasFDerivAt.snd.hasDerivAt
      have hx' := (hx.div_const h).log (div_ne_zero hn.ne' hh.ne')
      have hv : Z ((P (γ t)).1)=(γ t).1 := congrArg Prod.fst (hright _ (hMem t))
      convert hx'.prodMk hy using 1
      · rfl
      · apply Prod.ext
        · dsimp [X,damping,P]; field_simp [hn.ne',hh.ne']
        · change -(Z (P (γ t)).1*G (Z (P (γ t)).1)) -
            (-(Z (P (γ t)).1*f (Z (P (γ t)).1)))*(γ t).2 = _
          rw [hv]
          ring
    · rw [Set.range_comp,hγ]
  have hCycle (D : Set Plane) (hD : IsLimitCycle Y D) (hDU : D⊆U) :
      IsLimitCycle X (P '' D) := by
    obtain ⟨hD,W,hWo,hDW,hIso⟩ := hD
    refine ⟨hPper D hD hDU, E ⁻¹' W,hEc.isOpen_preimage W hWo,?_,?_⟩
    · rintro _ ⟨q,hq,rfl⟩
      change E (P q)∈W
      rw [hright _ (hDU hq)]
      exact hDW hq
    · intro C hC hCW
      have he : E '' C=D := hIso _ (hEper C hC)
        (by rintro _ ⟨p,hp,rfl⟩; exact hCW hp)
      calc
        C = P '' (E '' C) := by rw [←Set.image_comp]; simp only [show P ∘ E=id from funext hleft,Set.image_id]
        _ = P '' D := by rw [he]
  intro A B hA hB
  have h := case9_centered_count ha hd hh hc hc2 hH hTB
    _ _ (hCycle _ hA.1 hA.2) (hCycle _ hB.1 hB.2)
  have hi (D : Set Plane) (hD : D⊆U) : E '' (P '' D)=D := by
    rw [←Set.image_comp]
    exact Set.image_congr (fun _ hx => hright _ (hD hx)) |>.trans (Set.image_id D)
  rw [←hi A hA.2,←hi B hB.2,h]

end Perko.CoppelRE
