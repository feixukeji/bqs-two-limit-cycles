import Perko.Transport

/-! All-periodic version of the strict one-root comparison. The existing
limit-cycle API is unchanged; the stronger quantifier is needed to deduce
isolation of the periodic orbits constructed by the rational witness. -/
namespace Perko.OneRoot
open Set NormalForms
noncomputable section

def IsPeriodicOrbitIn (X : Field) (V C : Set Plane) : Prop := IsPeriodicOrbit X C ∧ C ⊆ V

theorem strict_root_below_focus_periodic
    {z C W : ℝ → ℝ} (l zₘ ζ zf x₀ : ℝ)
    (hl : l < x₀) (h₀ : x₀ < 0) (hζ : ζ < zf)
    (hz : ContDiffOn ℝ 1 z (Ioi l)) (hz' : ∀ x > l, 0 < deriv z x)
    (hmono : StrictMonoOn z (Ioi l)) (h₀z : z x₀ = ζ) (hfz : z 0 = zf)
    (hdom : ∀ x > l, zₘ < z x)
    (hC : ContDiffOn ℝ 1 C (Ioi zₘ)) (hCp : ∀ x > zₘ, 0 < C x)
    (hW : ContDiffOn ℝ 1 W (Ioi zₘ)) (hWp : ∀ x > zₘ, 0 < W x)
    (hWd : ∀ x > zₘ, 0 < deriv W x) :
    AtMostOne (IsPeriodicOrbitIn
      (damping (fun x => C (z x)*W (z x)*(z x-zf)) (fun x => C (z x)*(z x-ζ)))
      {w | l < w.1}) := by
  let g := fun x => C (z x)*W (z x)*(z x-zf)
  let f := fun x => C (z x)*(z x-ζ)
  have hmaps : MapsTo z (Ioi l) (Ioi zₘ) := fun x hx => hdom x hx
  have hCC := hC.comp hz hmaps
  have hWW := hW.comp hz hmaps
  have hg : ContDiffOn ℝ 1 g (Ioi l) := (hCC.mul hWW).mul (hz.sub contDiffOn_const)
  have hf : ContDiffOn ℝ 1 f (Ioi l) := hCC.mul (hz.sub contDiffOn_const)
  have hl0 : l < 0 := hl.trans h₀
  have hgs (x : ℝ) (hx : l < x) (hn : x ≠ 0) : 0 < x*g x := by
    rcases lt_or_gt_of_ne hn with hn | hp
    · have hnx : z x < zf := hfz ▸ hmono hx hl0 hn
      exact mul_pos_of_neg_of_neg hn
        (mul_neg_of_pos_of_neg (mul_pos (hCp _ (hdom _ hx)) (hWp _ (hdom _ hx))) (sub_neg.2 hnx))
    · have hpx : zf < z x := hfz ▸ hmono hl0 hx hp
      exact mul_pos hp
        (mul_pos (mul_pos (hCp _ (hdom _ hx)) (hWp _ (hdom _ hx))) (sub_pos.2 hpx))
  have hfs (x : ℝ) (hx : l < x) (hn : x ≠ x₀) : 0 < (x-x₀)*f x := by
    rcases lt_or_gt_of_ne hn with hn | hp
    · have hnx : z x < ζ := h₀z ▸ hmono hx hl hn
      exact mul_pos_of_neg_of_neg (sub_neg.2 hn)
        (mul_neg_of_pos_of_neg (hCp _ (hdom _ hx)) (sub_neg.2 hnx))
    · have hpx : ζ < z x := h₀z ▸ hmono hl hx hp
      exact mul_pos (sub_pos.2 hp) (mul_pos (hCp _ (hdom _ hx)) (sub_pos.2 hpx))
  have hder (x : ℝ) (hx : l < x)
      (hs : z x < ζ ∨ zf < z x) : 0 < deriv (fun x => g x/f x) x := by
    let Q := fun t : ℝ => (t-zf)/(t-ζ)
    have hd : z x ≠ ζ := hs.elim (fun h => h.ne) (fun h => (hζ.trans h).ne')
    have hQ : 0 < Q (z x) := by
      rcases hs with h | h
      · exact div_pos_of_neg_of_neg (sub_neg.2 (h.trans hζ)) (sub_neg.2 h)
      · exact div_pos (sub_pos.2 h) (sub_pos.2 (hζ.trans h))
    have hdeq : (fun x => g x/f x) =ᶠ[nhds x] (fun x => W (z x)*Q (z x)) := by
      apply (isOpen_Ioi.eventually_mem (show x ∈ Ioi l from hx)).mono
      intro y hy
      have hh := (hCp _ (hdom _ hy)).ne'
      dsimp [g,f,Q]
      rw [mul_assoc, mul_div_mul_left _ _ hh, mul_div_assoc]
    rw [hdeq.deriv_eq]
    have hzD := ((hz.contDiffAt (isOpen_Ioi.mem_nhds hx)).differentiableAt (by decide)).hasDerivAt
    have hwD := ((hW.contDiffAt (isOpen_Ioi.mem_nhds (hdom _ hx))).differentiableAt (by decide)).hasDerivAt
    have hwz := hwD.comp x hzD
    have hql : HasDerivAt Q ((zf-ζ)/(z x-ζ)^2) (z x) := by
      have hh := ((hasDerivAt_id (z x)).sub_const zf).div
        ((hasDerivAt_id (z x)).sub_const ζ) (sub_ne_zero.2 hd)
      convert hh using 1
      · rfl
      · simp only [id_eq,one_mul,mul_one]
        ring
    have hqz := hql.comp x hzD
    have hmd : HasDerivAt (fun t => W (z t)*Q (z t))
        ((deriv W (z x)*deriv z x)*Q (z x) + W (z x)*((zf-ζ)/(z x-ζ)^2*deriv z x)) x := hwz.mul hqz
    rw [hmd.deriv]
    exact add_pos (mul_pos (mul_pos (hWd _ (hdom _ hx)) (hz' _ hx)) hQ)
      (mul_pos (hWp _ (hdom _ hx)) (mul_pos (div_pos (sub_pos.2 hζ)
        (sq_pos_of_ne_zero (sub_ne_zero.2 hd))) (hz' _ hx)))
  have hg0 : g 0=0 := by simp [g,hfz]
  have hRatio : ∀ x ∈ Ioo l x₀ ∪ Ioi (0:ℝ), 0 < deriv (fun x => g x/f x) x := by
    intro x hx
    rcases hx with hx|hx
    · exact hder x hx.1 (Or.inl (h₀z ▸ hmono hx.1 hl hx.2))
    · exact hder x (hl0.trans hx) (Or.inr (hfz ▸ hmono hl0 (hl0.trans hx) hx))
  exact ZhangRE.atMostOne_of_ratio_signs hl h₀ hg hf hg0 hgs hfs
    (by simp [f,h₀z]) hRatio

theorem opposite_gain_periodic_count (g f : ℝ → ℝ) (l : ℝ)
    (h : AtMostOne (IsPeriodicOrbitIn (damping g f) {z | l < z.1})) :
    AtMostOne (IsPeriodicOrbitIn (damping g (-f)) {z | l < z.1}) := by
  intro A B hA hB
  let T := reflectVelocity g f
  apply Set.image_injective.mpr T.coordinates.injective
  apply h
  · exact ⟨T.periodic_image (TimeChange.reverse_periodic hA.1),by
      rintro _ ⟨x,hx,rfl⟩
      have hh : l < x.1 := hA.2 hx
      change l < (T.coordinates x).1
      simpa [T,reflectVelocity] using hh⟩
  · exact ⟨T.periodic_image (TimeChange.reverse_periodic hB.1),by
      rintro _ ⟨x,hx,rfl⟩
      have hh : l < x.1 := hB.2 hx
      change l < (T.coordinates x).1
      simpa [T,reflectVelocity] using hh⟩

theorem translate_periodic_count (g f : ℝ → ℝ) (l u : ℝ)
    (h : AtMostOne (IsPeriodicOrbitIn
      (damping (fun x => g (x+u)) (fun x => f (x+u))) {z | l-u < z.1})) :
    AtMostOne (IsPeriodicOrbitIn (damping g f) {z | l < z.1}) := by
  intro A B hA hB
  let T := translateFocus g f u
  apply Set.image_injective.mpr T.coordinates.injective
  apply h
  · exact ⟨T.periodic_image hA.1,by
      rintro _ ⟨x,hx,rfl⟩
      have hlt : l < x.1 := hA.2 hx
      change l-u < x.1 + -u
      linarith⟩
  · exact ⟨T.periodic_image hB.1,by
      rintro _ ⟨x,hx,rfl⟩
      have hlt : l < x.1 := hB.2 hx
      change l-u < x.1 + -u
      linarith⟩

/-- Unshifted version with either sign of the original gain. The damping
coefficient is the negative of the gain of §3.2. -/
theorem strict_root_original_periodic
    {z C W : ℝ → ℝ} (l zₘ ζ zf u₀ uf ε : ℝ)
    (hl : l < u₀) (h₀ : u₀ < uf) (hζ : ζ < zf) (hε : ε = 1 ∨ ε = -1)
    (hz : ContDiffOn ℝ 1 z (Ioi l)) (hz' : ∀ x > l, 0 < deriv z x)
    (hmono : StrictMonoOn z (Ioi l)) (h₀z : z u₀ = ζ) (hfz : z uf = zf)
    (hdom : ∀ x > l, zₘ < z x)
    (hC : ContDiffOn ℝ 1 C (Ioi zₘ)) (hCp : ∀ x > zₘ, 0 < C x)
    (hW : ContDiffOn ℝ 1 W (Ioi zₘ)) (hWp : ∀ x > zₘ, 0 < W x)
    (hWd : ∀ x > zₘ, 0 < deriv W x) :
    AtMostOne (IsPeriodicOrbitIn
      (damping (fun x => C (z x)*W (z x)*(z x-zf)) (fun x => ε*(C (z x)*(z x-ζ))))
      {w | l < w.1}) := by
  let Z : ℝ → ℝ := fun x => z (x+uf)
  have hm (x : ℝ) (hx : x ∈ Ioi (l-uf)) : x+uf ∈ Ioi l := by
    change l-uf < x at hx
    change l < x+uf
    linarith
  have hZ : ContDiffOn ℝ 1 Z (Ioi (l-uf)) :=
    hz.comp (contDiff_id.add contDiff_const).contDiffOn hm
  have hZ' (x : ℝ) (hx : l-uf < x) : 0 < deriv Z x := by
    have hd : HasDerivAt (fun t : ℝ => t+uf) 1 x := (hasDerivAt_id x).add_const uf
    have hzD := ((hz.contDiffAt (isOpen_Ioi.mem_nhds (hm x hx))).differentiableAt (by decide)).hasDerivAt
    have hdd : HasDerivAt Z (deriv z (x+uf) * 1) x := hzD.comp x hd
    rw [hdd.deriv,mul_one]
    exact hz' _ (hm x hx)
  have hZmono : StrictMonoOn Z (Ioi (l-uf)) := fun x hx y hy hxy =>
    hmono (hm x hx) (hm y hy) (by linarith)
  have hZ₀ : Z (u₀-uf) = ζ := by simpa [Z] using h₀z
  have hZf : Z 0 = zf := by simpa [Z] using hfz
  have h := strict_root_below_focus_periodic (z := Z) (l-uf) zₘ ζ zf (u₀-uf)
    (sub_lt_sub_right hl uf) (sub_neg.2 h₀) hζ hZ hZ' hZmono hZ₀ hZf
    (fun x hx => hdom _ (hm x hx)) hC hCp hW hWp hWd
  let G := fun x => C (z x)*W (z x)*(z x-zf)
  let F := fun x => C (z x)*(z x-ζ)
  have ht : AtMostOne (IsPeriodicOrbitIn (damping G F) {w | l < w.1}) :=
    translate_periodic_count G F l uf h
  rcases hε with rfl | rfl
  · simpa only [one_mul] using ht
  · simpa only [neg_one_mul,Pi.neg_def] using opposite_gain_periodic_count G F l ht

theorem one_root_periodic
    {z C W : ℝ → ℝ} (l zₘ ζ zf uf ε : ℝ)
    (huf : l < uf) (hε : ε = 1 ∨ ε = -1)
    (hz : ContDiffOn ℝ 1 z (Ioi l)) (hz' : ∀ x > l, 0 < deriv z x)
    (honto : ∀ y > zₘ, ∃ x > l, z x = y) (hfz : z uf = zf)
    (hdom : ∀ x > l, zₘ < z x)
    (hC : ContDiffOn ℝ 1 C (Ioi zₘ)) (hCp : ∀ x > zₘ, 0 < C x)
    (hW : ContDiffOn ℝ 1 W (Ioi zₘ)) (hWp : ∀ x > zₘ, 0 < W x)
    (hWd : ∀ x > zₘ, 0 < deriv W x) :
    AtMostOne (IsPeriodicOrbitIn
      (damping (fun x => C (z x)*W (z x)*(z x-zf)) (fun x => ε*(C (z x)*(z x-ζ))))
      {w | l < w.1}) := by
  have hm : StrictMonoOn z (Ioi l) := strictMonoOn_of_deriv_pos (convex_Ioi l)
    hz.continuousOn (fun x hx => hz' x (interior_subset hx))
  by_cases he : ζ ≤ zₘ ∨ zf ≤ ζ
  · let G := fun x => C (z x)*W (z x)*(z x-zf)
    let F := fun x => C (z x)*(z x-ζ)
    have hp : AtMostOne (IsPeriodicOrbitIn (damping G F) {w | l < w.1}) := by
      intro A B hA hB
      exact (endpoints_no_periodic zₘ ζ zf isOpen_Ioi (convex_Ioi l) nonempty_Ioi
        hz hz' hdom hC hCp hW hWp hWd he hA.2 hA.1).elim
    rcases hε with rfl | rfl
    · simpa only [one_mul] using hp
    · simpa only [neg_one_mul,Pi.neg_def] using opposite_gain_periodic_count G F l hp
  · have hzl : zₘ < ζ := lt_of_not_ge (fun h => he (Or.inl h))
    have hzr : ζ < zf := lt_of_not_ge (fun h => he (Or.inr h))
    obtain ⟨u₀,hu₀,hroot⟩ := honto ζ hzl
    have ho : u₀ < uf := (hm.lt_iff_lt hu₀ huf).1 (by rwa [hroot,hfz])
    exact strict_root_original_periodic l zₘ ζ zf u₀ uf ε hu₀ ho hzr hε hz hz' hm hroot hfz
      hdom hC hCp hW hWp hWd


end
end Perko.OneRoot

namespace Perko.Transport
open Set Chart OneRoot NormalForms
noncomputable section

private theorem gain_roots_periodic {d a h c : ℝ} (hd : 0 < d) (ha : 0 < a) (hh : 0 < h) (hc : 0 < c) :
    ∃ r ν : ℝ, 0 < r ∧ 0 < ν ∧ ν = r+1/c ∧ r+c*r^2 = d*a*h := by
  let A := d*a*h
  have hp : 0 < A := mul_pos (mul_pos hd ha) hh
  let f := fun x : ℝ => x+c*x^2
  have H : A ∈ Icc (f 0) (f (A+1)) := by
    dsimp [f]; constructor <;> nlinarith [mul_nonneg hc.le (sq_nonneg (A+1))]
  obtain ⟨r,hr,he⟩ := intermediate_value_Icc (show 0 ≤ A+1 by linarith)
    (show ContinuousOn f _ from (by fun_prop : Continuous f).continuousOn) H
  have hr0 : 0 < r := lt_of_le_of_ne hr.1 (by rintro rfl; simp [f] at he; linarith)
  exact ⟨r,r+1/c,hr0,by positivity,rfl,he⟩

/-- In the normal form of §4.1 the lower nest always has at most one
periodic orbit. For H₊≤0 the earlier lemma excludes it altogether. -/
theorem lower_periodic_unique {d a h c : ℝ} (had : a < d) (ha : 0 < a) (hh : 0 < h) (hc : 0 < c) :
    AtMostOne (IsPeriodicOrbitIn (lienard (minusG d a h) (minusK d a h c)) {p | a < p.1}) := by
  obtain ⟨r,ν,hr,hν,hνeq,hreq⟩ := gain_roots_periodic (ha.trans had) ha hh hc
  let C := fun z : ℝ => c*(z+ν)/z^2
  let W := fun z : ℝ => (z-a)*(z+h)/(c*(z+ν))
  have cp (z : ℝ) (hz : a < z) : 0 < C z := by dsimp [C]; have := ha.trans hz; positivity
  have wp (z : ℝ) (hz : a < z) : 0 < W z := by dsimp [W]; have := ha.trans hz; have := sub_pos.mpr hz; positivity
  have cdef : ContDiffOn ℝ 1 C (Ioi a) := by
    intro z hz; have hz' := ha.trans hz; unfold C; fun_prop (disch := positivity)
  have wdef : ContDiffOn ℝ 1 W (Ioi a) := by
    intro z hz; have hz' := ha.trans hz; unfold W; fun_prop (disch := positivity)
  have dw (z : ℝ) (hz : a < z) : 0 < deriv W z := by
    have hp := ha.trans hz; have hn : z+ν ≠ 0 := (add_pos hp hν).ne'
    have hd := (((hasDerivAt_id z).sub_const a).mul ((hasDerivAt_id z).add_const h)).div
      (((hasDerivAt_id z).add_const ν).const_mul c) (mul_ne_zero hc.ne' hn)
    have hder : deriv W z = ((a+ν)*(z+h)+(z-a)*(z+ν))/(c*(z+ν)^2) := by
      rw [show deriv W z = _ from hd.deriv]; dsimp; field_simp; ring
    rw [hder]; have := sub_pos.mpr hz; positivity
  have H := one_root_periodic (z:=id) a a r d d 1 had (Or.inl rfl) contDiff_id.contDiffOn
    (by intro z hz; simp) (fun z hz => ⟨z,hz,rfl⟩) rfl (fun z hz => hz) cdef cp wdef wp dw
  intro A B hA hB
  have heq (p : Plane) (hp : a < p.1) : lienard (minusG d a h) (minusK d a h c) p =
      damping (fun z => C (id z)*W (id z)*(id z-d)) (fun z => 1*(C (id z)*(id z-r))) p := by
    have hp0 := ha.trans hp; have hpn := add_pos hp0 hν
    have hpol : c*(p.1+ν)*(p.1-r) = c*p.1^2+p.1-d*a*h := by
      rw [hνeq]; field_simp
      linear_combination -hreq
    have hg : C p.1*W p.1*(p.1-d) = minusG d a h p.1 := by
      dsimp [C,W,minusG]; field_simp
    have hk : C p.1*(p.1-r) = -minusK d a h c p.1 := by
      unfold C minusK; field_simp; linear_combination hpol
    change (p.2, -minusG d a h p.1 + minusK d a h c p.1*p.2) =
      (p.2, -(C p.1*W p.1*(p.1-d)) - (1*(C p.1*(p.1-r)))*p.2)
    rw [hg,hk]; simp
  exact H _ _ ⟨(periodic_congr_on heq hA.2).mp hA.1,hA.2⟩ ⟨(periodic_congr_on heq hB.2).mp hB.1,hB.2⟩

/-- Upper nest in case 8 (H₊>0); strict monotonicity of its weight is
proved after solving the positive quadratic root condition. -/
theorem upper_periodic_unique {d a h c : ℝ} (hd : 0 < d) (ha : 0 < a) (hh : 0 < h) (hc : 0 < c)
    (hH : 0 < Section7.normalH d a h c) :
    AtMostOne (IsPeriodicOrbitIn (lienard (plusG d a h) (plusK d a h c)) {p | 0 < p.1}) := by
  obtain ⟨r,ν,hr,hν,hνeq,hreq⟩ := gain_roots_periodic hd ha hh hc
  have ht := add_pos hd ha
  have hbase : d*a/(d+a)+c*(d*a/(d+a))^2 < d*a*h := by
    field_simp
    unfold Section7.normalH at hH
    nlinarith only [hH]
  have hx : d*a/(d+a) < r := by
    by_contra! hx
    have hsq := mul_le_mul_of_nonneg_left ((sq_le_sq₀ hr.le (by positivity)).2 hx) hc.le
    linarith
  have hprod := (div_lt_iff₀ ht).mp hx
  let C := fun z : ℝ => c*(z+r)/z^2
  let W := fun z : ℝ => (z+d)*(z+a)/(c*(z+r))
  have cp (z : ℝ) (hz : 0 < z) : 0 < C z := by dsimp [C]; positivity
  have wp (z : ℝ) (hz : 0 < z) : 0 < W z := by dsimp [W]; positivity
  have cdef : ContDiffOn ℝ 1 C (Ioi 0) := by
    intro z hz; change 0 < z at hz; unfold C; fun_prop (disch := positivity)
  have wdef : ContDiffOn ℝ 1 W (Ioi 0) := by
    intro z hz; change 0 < z at hz; unfold W; fun_prop (disch := positivity)
  have dw (z : ℝ) (hz : 0 < z) : 0 < deriv W z := by
    have hn := (add_pos hz hr).ne'
    have HD := (((hasDerivAt_id z).add_const d).mul ((hasDerivAt_id z).add_const a)).div
      (((hasDerivAt_id z).add_const r).const_mul c) (mul_ne_zero hc.ne' hn)
    have hder : deriv W z = (z^2+2*r*z+(r*(d+a)-d*a))/(c*(z+r)^2) := by
      rw [show deriv W z = _ from HD.deriv]; dsimp; field_simp; ring
    rw [hder]; have := sub_pos.mpr hprod; positivity
  have H := one_root_periodic (z:=id) 0 0 ν h h (-1) hh (Or.inr rfl) contDiff_id.contDiffOn
    (by intro z hz; simp) (fun z hz => ⟨z,hz,rfl⟩) rfl (fun z hz => hz) cdef cp wdef wp dw
  intro A B hA hB
  have heq (p : Plane) (hp : 0 < p.1) : lienard (plusG d a h) (plusK d a h c) p =
      damping (fun z => C (id z)*W (id z)*(id z-h)) (fun z => -1*(C (id z)*(id z-ν))) p := by
    have hpn := add_pos hp hr
    have hpol : c*(p.1+r)*(p.1-ν) = c*p.1^2-p.1-d*a*h := by
      rw [hνeq]; field_simp
      linear_combination -hreq
    have hg : C p.1*W p.1*(p.1-h) = plusG d a h p.1 := by
      dsimp [C,W,plusG]; field_simp
    have hk : C p.1*(p.1-ν) = plusK d a h c p.1 := by
      unfold C plusK; field_simp; linear_combination hpol
    change (p.2, -plusG d a h p.1 + plusK d a h c p.1*p.2) =
      (p.2, -(C p.1*W p.1*(p.1-h)) - (-1*(C p.1*(p.1-ν)))*p.2)
    rw [hg,hk]; simp
  exact H _ _ ⟨(periodic_congr_on heq hA.2).mp hA.1,hA.2⟩ ⟨(periodic_congr_on heq hB.2).mp hB.1,hB.2⟩


end
end Perko.Transport
