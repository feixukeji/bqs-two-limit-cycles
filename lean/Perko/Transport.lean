import Perko.ChartCycles
import Perko.NoUpperCycle
namespace Perko.Transport
open Set Chart OneRoot NormalForms
noncomputable section

def plusG (d a h z : ℝ) := (z-h)*(z+d)*(z+a)/z^2
def minusG (d a h z : ℝ) := (z-d)*(z-a)*(z+h)/z^2
def plusK (d a h c z : ℝ) := c-1/z-(d*a*h)/z^2
def minusK (d a h c z : ℝ) := -c-1/z+(d*a*h)/z^2

/-- Lower nest when H₊≤0. Here z is the *positive* distance to the
separating line; division of time by z has already been accounted for. -/
theorem lower_empty {d a h c : ℝ} (hd : 0 < d) (ha : 0 < a) (hh : 0 < h)
    (hc : 0 < c) (hH : Section7.normalH d a h c ≤ 0) {C : Set Plane}
    (hstrip : ∀ p ∈ C, a < p.1) : ¬ IsPeriodicOrbit (lienard (minusG d a h) (minusK d a h c)) C := by
  have hts := Section7.normal_saddle_trace_neg d a h c hd ha hc hH
  have hn (z : ℝ) (hz : a < z) : minusK d a h c z < 0 := by
    have hp := ha.trans hz
    have frac : d*a*h/z < d*h := (div_lt_iff₀ hp).mpr (by nlinarith [mul_pos (mul_pos hd hh) (sub_pos.mpr hz)])
    have hh' : (-c*z-1+d*a*h/z)/z < 0 := div_neg_of_neg_of_pos (by nlinarith [mul_pos hc (sub_pos.mpr hz)]) hp
    convert hh' using 1
    unfold minusK; field_simp
  have hgc : ContinuousOn (minusG d a h) (Ioi a) := by
    intro z hz
    have hp := ha.trans hz
    unfold minusG
    fun_prop (disch := positivity)
  obtain ⟨V,_,hV⟩ := open_interval_primitive isOpen_Ioi (convex_Ioi a) nonempty_Ioi hgc
  apply no_cycle_of_signed_gain (strip := Ioi a) (σ := -1) (root := 0) (by norm_num) hV _ _ hstrip
  · intro z hz; simpa using (hn z hz).le
  · intro z hz he; exact ((hn z hz).ne he).elim

/-- Opposite nest for TB≤0, in the same z-coordinate and time as lower_empty. -/
theorem upper_empty {d a h c : ℝ} (hd : 0 < d) (ha : 0 < a) (hc : c ≤ 2)
    (hT : Section7.normalTB d a h c ≤ 0) {C : Set Plane} (hstrip : ∀ p ∈ C, 0 < p.1) :
    ¬IsPeriodicOrbit (lienard (plusG d a h) (plusK d a h c)) C := by
  intro hC
  apply Geometry.noPeriodicUpperNonposTrace hd ha hc (by unfold Section7.normalTB at hT; linarith) hstrip
  apply TimeChange.positive_periodic_image (X := lienard (plusG d a h) (plusK d a h c)) (ρ := Prod.fst)
    continuous_fst.continuousOn hstrip _ hC
  intro p hp
  obtain ⟨z,v⟩ := p
  have hz := hstrip _ hp
  change 0 < z at hz
  apply Prod.ext
  · rfl
  · dsimp [Geometry.upperField,Geometry.gain,Geometry.restoring,lienard,plusG,plusK]
    field_simp; ring

/-- Unit-scale upper/lower field identification: an affine change of chart
followed by an actual periodic time change. -/
theorem field_in_chart {q b d e c S B σ ℓ h r : ℝ} (row : Row d S B σ ℓ h r)
    (hq : 0 < q) (hL : b-d-q*c = -(S+B)) (hD : -q*e-d*b = S*B) (z : ℝ) (hz : 0 < z) :
    G d S B σ q z = minusG (h/q) (ℓ/q) (r/q) z ∧
    G d S B (-σ) q z = plusG (h/q) (ℓ/q) (r/q) z ∧
    K d e c q σ q z = minusK (h/q) (ℓ/q) (r/q) (-σ*c) z ∧
    K d e c q (-σ) q z = plusK (h/q) (ℓ/q) (r/q) (-σ*c) z := by
  have he : q*(e+c*d) = (d-S)*(B-d) := by linear_combination -hD-d*hL
  have he' : e+c*d = (d-S)*(B-d)/q := (eq_div_iff hq.ne').2 (by linarith [he])
  rcases row with ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ <;>
    simp only [G,K,minusG,plusG,minusK,plusK,he'] <;>
    refine ⟨?_,?_,?_,?_⟩ <;> field_simp <;> ring

private theorem gain_roots {d a h c : ℝ} (hd : 0 < d) (ha : 0 < a) (hh : 0 < h) (hc : 0 < c) :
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
isolated orbit. For H₊≤0 the earlier lemma excludes it altogether. -/
theorem lower_unique {d a h c : ℝ} (had : a < d) (ha : 0 < a) (hh : 0 < h) (hc : 0 < c) :
    AtMostOne (IsLimitCycleIn (lienard (minusG d a h) (minusK d a h c)) {p | a < p.1}) := by
  obtain ⟨r,ν,hr,hν,hνeq,hreq⟩ := gain_roots (ha.trans had) ha hh hc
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
  have H := one_root (z:=id) a a r d d 1 had (Or.inl rfl) contDiff_id.contDiffOn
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
  have ho : IsOpen {p : Plane | a < p.1} := isOpen_lt continuous_const continuous_fst
  exact H _ _ ⟨(cycle_congr_on ho heq hA.2).mp hA.1,hA.2⟩ ⟨(cycle_congr_on ho heq hB.2).mp hB.1,hB.2⟩

/-- Upper nest in case 8 (H₊>0); strict monotonicity of its weight is
proved after solving the positive quadratic root condition. -/
theorem upper_unique {d a h c : ℝ} (hd : 0 < d) (ha : 0 < a) (hh : 0 < h) (hc : 0 < c)
    (hH : 0 < Section7.normalH d a h c) :
    AtMostOne (IsLimitCycleIn (lienard (plusG d a h) (plusK d a h c)) {p | 0 < p.1}) := by
  obtain ⟨r,ν,hr,hν,hνeq,hreq⟩ := gain_roots hd ha hh hc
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
  have H := one_root (z:=id) 0 0 ν h h (-1) hh (Or.inr rfl) contDiff_id.contDiffOn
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
  have ho : IsOpen {p : Plane | 0 < p.1} := isOpen_lt continuous_const continuous_fst
  exact H _ _ ⟨(cycle_congr_on ho heq hA.2).mp hA.1,hA.2⟩ ⟨(cycle_congr_on ho heq hB.2).mp hB.1,hB.2⟩


/-- Split into the two *actual* half-planes for §4 and apply any proven
bounds there. Handles both d<S and S<d and arbitrary q>0 directly. -/
theorem original_split {q b d e c S B σ ℓ h r : ℝ} (row : Row d S B σ ℓ h r)
    (hq : 0 < q) (hℓ : 0 < ℓ) (hℓh : ℓ < h) (hr : 0 < r)
    (hL : b-d-q*c = -(S+B)) (hD : -q*e-d*b = S*B)
    {C : Set Plane} (hC : IsLimitCycle (formIII (-q) b d e c) C) :
    IsLimitCycleIn (lienard (minusG (h/q) (ℓ/q) (r/q)) (minusK (h/q) (ℓ/q) (r/q) (-σ*c)))
      {p | ℓ/q < p.1} (map e c d σ q '' C) ∨
    IsLimitCycleIn (lienard (plusG (h/q) (ℓ/q) (r/q)) (plusK (h/q) (ℓ/q) (r/q) (-σ*c)))
      {p | 0 < p.1} (map e c d (-σ) q '' C) := by
  have hs := row.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)
  have hs' : -σ = 1 ∨ -σ = -1 := by rcases hs with H|H <;> rw [H] <;> norm_num
  have hh := hℓ.trans hℓh
  have side : (∀ z ∈ C, 0 < σ*(z.2-d)) ∨ (∀ z ∈ C, 0 < (-σ)*(z.2-d)) := by
    rcases formIII_one_side hC.1 with H|H <;> rcases hs with Hs|Hs <;> rw [Hs]
    · right; intro p hp; linarith [H p hp]
    · left; intro p hp; linarith [H p hp]
    · left; intro p hp; linarith [H p hp]
    · right; intro p hp; linarith [H p hp]
  let U : Set Plane := {p | 0 < p.1}
  have ho : IsOpen U := isOpen_lt continuous_const continuous_fst
  have hf := field_in_chart row hq hL hD
  rcases side with H|H
  · left
    have hp := limitCycle_image hs hq hL hD H hC
    have hu : map e c d σ q '' C ⊆ U := by rintro _ ⟨p,hp,rfl⟩; exact div_pos (H _ hp) hq
    have he (z : Plane) (hz : z ∈ U) :
        lienard (G d S B σ q) (K d e c q σ q) z =
          lienard (minusG (h/q) (ℓ/q) (r/q)) (minusK (h/q) (ℓ/q) (r/q) (-σ*c)) z := by
      have h := hf z.1 hz
      simp [lienard,h.1,h.2.2.1]
    refine ⟨(cycle_congr_on ho he hu).mp hp,?_⟩
    have range := (saddle_image row hℓ hℓh hr hL hD H hC.1).2
    rintro _ ⟨p,hp,rfl⟩
    have hx := range _ ⟨p,hp,rfl⟩
    change ℓ/h < σ*(p.2-d)/h at hx
    exact (div_lt_div_iff_of_pos_right hq).mpr ((div_lt_div_iff_of_pos_right hh).mp hx)
  · right
    have hp := limitCycle_image hs' hq hL hD H hC
    have hu : map e c d (-σ) q '' C ⊆ U := by rintro _ ⟨p,hp,rfl⟩; exact div_pos (H _ hp) hq
    have he (z : Plane) (hz : z ∈ U) :
        lienard (G d S B (-σ) q) (K d e c q (-σ) q) z =
          lienard (plusG (h/q) (ℓ/q) (r/q)) (plusK (h/q) (ℓ/q) (r/q) (-σ*c)) z := by
      have h := hf z.1 hz
      simp [lienard,h.2.1,h.2.2.2]
    exact ⟨(cycle_congr_on ho he hu).mp hp,hu⟩

theorem count_two_sides {α β γ : Type*} {P : α → Prop} {L : β → Prop} {R : γ → Prop}
    {f : α → β} {g : α → γ} (hf : Function.Injective f) (hg : Function.Injective g)
    (hs : ∀ z, P z → L (f z) ∨ R (g z)) (hL : AtMostOne L) (hR : AtMostOne R) : AtMostTwo P := by
  intro x y z hx hy hz
  rcases hs x hx with a|a <;> rcases hs y hy with b|b <;> rcases hs z hz with c|c
  all_goals first | exact Or.inl (hf (hL _ _ a b)) | exact Or.inl (hg (hR _ _ a b)) |
    exact Or.inr (Or.inl (hf (hL _ _ a c))) | exact Or.inr (Or.inl (hg (hR _ _ a c))) |
    exact Or.inr (Or.inr (hf (hL _ _ b c))) | exact Or.inr (Or.inr (hg (hR _ _ b c)))

/-- Full case 8 of the original system (both nests, k<0, H₊>0). -/
theorem original_case8 {q b d e c S B σ ℓ h r : ℝ} (row : Row d S B σ ℓ h r)
    (hq : 0 < q) (hℓ : 0 < ℓ) (hℓh : ℓ < h) (hr : 0 < r) (hk : σ*c < 0)
    (hL : b-d-q*c = -(S+B)) (hD : -q*e-d*b = S*B)
    (hH : 0 < Section7.normalH (h/q) (ℓ/q) (r/q) (-σ*c)) :
    AtMostTwo (IsLimitCycle (formIII (-q) b d e c)) := by
  have hσ : σ ≠ 0 := by rcases row with h|h <;> rw [h.1] <;> norm_num
  have hi (δ : ℝ) (hδ : δ ≠ 0) : Function.Injective (fun C : Set Plane => map e c d δ q '' C) :=
    Set.image_injective.mpr (inj hδ hq.ne')
  have cp : 0 < -σ*c := by linarith
  apply count_two_sides (hi σ hσ) (hi (-σ) (neg_ne_zero.mpr hσ))
    (fun _ hC => original_split row hq hℓ hℓh hr hL hD hC)
  · exact lower_unique ((div_lt_div_iff_of_pos_right hq).mpr hℓh) (div_pos hℓ hq) (div_pos hr hq) cp
  · exact upper_unique (div_pos (hℓ.trans hℓh) hq) (div_pos hℓ hq) (div_pos hr hq) cp hH

/-- Full case 10 of the original system; both nests are empty even as
sets of limit cycles, with H₊=0 and TB=0 permitted. -/
theorem original_case10 {q b d e c S B σ ℓ h r : ℝ} (row : Row d S B σ ℓ h r)
    (hq : 0 < q) (hℓ : 0 < ℓ) (hℓh : ℓ < h) (hr : 0 < r) (hk : σ*c < 0) (hc : -σ*c ≤ 2)
    (hL : b-d-q*c = -(S+B)) (hD : -q*e-d*b = S*B)
    (hH : Section7.normalH (h/q) (ℓ/q) (r/q) (-σ*c) ≤ 0)
    (hT : Section7.normalTB (h/q) (ℓ/q) (r/q) (-σ*c) ≤ 0) (C : Set Plane) :
    ¬IsLimitCycle (formIII (-q) b d e c) C := by
  intro hC
  rcases original_split row hq hℓ hℓh hr hL hD hC with hl|hu
  · exact lower_empty (div_pos (hℓ.trans hℓh) hq) (div_pos hℓ hq) (div_pos hr hq)
      (show 0 < -σ*c by linarith) hH hl.2 hl.1.1
  · exact upper_empty (div_pos (hℓ.trans hℓh) hq) (div_pos hℓ hq) hc hT hu.2 hu.1.1
end
end Perko.Transport
