import Mathlib

namespace Perko.Geometry

/-- The contradiction in Lemma 4.5, Step 1. The scalar identities are (4.3);
    the last one writes the equal-potential condition with A = sh. -/
theorem equalPotential_boundary
    {C h s t n l lam X Y U : ℝ}
    (hC : 0 < C) (hC2 : C ≤ 2) (hh : 0 < h) (hs : 0 < s)
    (ht : 0 < t) (hn : 0 < n) (hl : 0 < l) (hlam : 0 < lam)
    (hU : 0 < U) (hts : 4 * s ≤ t ^ 2)
    (hb : C * h = 1 + s)
    (hx : X - h = (s - n) * U)
    (hy : Y - s = s * (l + t) * U)
    (he : s * h / n = l / 2 + t - h + (s - t * h) / lam) :
    C * X - 1 - Y < 0 := by
  by_contra! hcontra
  have hproduct : 0 ≤ (C * (s - n) - s * (l + t)) * U := by
    calc
      0 ≤ C * X - 1 - Y := hcontra
      _ = C * (X - h) - (Y - s) := by linarith
      _ = (C * (s - n) - s * (l + t)) * U := by rw [hx, hy]; ring
  have hcost : s * (l + t) ≤ C * (s - n) := by
    have := nonneg_of_mul_nonneg_left hproduct hU
    linarith
  have hsn : n < s := by
    have hp : 0 < s * (l + t) := mul_pos hs (by linarith)
    exact sub_pos.mp (pos_of_mul_pos_right (lt_of_lt_of_le hp hcost) hC.le)
  have hsum : s * (l + t) ≤ 2 * (s - n) := by
    exact hcost.trans (mul_le_mul_of_nonneg_right hC2 (sub_pos.mpr hsn).le)
  have hsum' : s * (l + 2 * t) < 4 * (s - n) := by
    nlinarith [mul_pos hs hl]
  have hh2 : 1 + s ≤ 2 * h := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hC2) hh.le]
  have hts' : 2 * s ≤ t * (1 + s) := by
    have ht' : 0 < t * (1 + s) := mul_pos ht (by linarith)
    have hsq : (2 * s)^2 ≤ (t * (1 + s))^2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hts) (sq_nonneg (1 + s)),
        mul_nonneg hs.le (sq_nonneg (s - 1))]
    by_contra! H
    nlinarith [mul_pos (by linarith : 0 < t * (1 + s) + 2 * s) (sub_pos.mpr H)]
  have hnume : s - t * h ≤ 0 := by
    nlinarith [mul_nonneg ht.le (sub_nonneg.mpr hh2)]
  have hsumlow : 2 * (s * h / n + h) ≤ l + 2 * t := by
    linarith [div_nonpos_of_nonpos_of_nonneg hnume hlam.le]
  have hm : 1 + s / n ≤ l + 2 * t := by
    have hp : 0 < 1 + s / n := by positivity
    have h1 := mul_le_mul_of_nonneg_right hh2 hp.le
    have h2 : 1 + s / n ≤ (1 + s) * (1 + s / n) := by
      nlinarith [mul_nonneg hs.le hp.le]
    have h3 : 2 * h * (1 + s / n) = 2 * (s * h / n + h) := by
      field_simp [hn.ne']; ring
    linarith
  have hm' := mul_le_mul_of_nonneg_left hm hs.le
  have hsn' : s * (1 + s / n) - 4 * (s - n) = s + (2 * n - s)^2 / n := by
    field_simp [hn.ne']; ring
  linarith [div_nonneg (sq_nonneg (2 * n - s)) hn.le]


/-- Formulas (4.3) for the auxiliary quantities from the two equipotential points.
    Here p = -g(i), m = g(j) and Dp = 1/m + 1/p. -/
theorem equalPotential_identities
    {i j d a h lam : ℝ} (hi : 0 < i) (hih : i < h) (hhj : h < j)
    (hd : 0 < d) (ha : 0 < a) (hlam : 0 < lam)
    (heq : (j ^ 2 - i ^ 2) / 2 + (d + a - h) * (j - i) +
      (d * a - (d + a) * h) * ((j - i) / lam) +
      d * a * h * (1 / j - 1 / i) = 0) :
    let V (z : ℝ) := (z + d) * (z + a)
    let p := V i * (h - i) / i
    let m := V j * (j - h) / j
    let Dp := 1 / m + 1 / p
    let X := (j / m + i / p) / Dp
    let Y := d * a * h * (1 / (j * m) + 1 / (i * p)) / Dp
    let U := (j - i) / (V i * V j * Dp)
    X - h = (d * a - i * j) * U ∧
    Y - d * a = d * a * (i + j + (d + a)) * U ∧
    d * a * h / (i * j) = (i + j) / 2 + (d + a) - h + (d * a - (d + a) * h) / lam := by
  dsimp
  have hj : 0 < j := by linarith
  have hV₁ : 0 < (i + d) * (i + a) := by positivity
  have hV₂ : 0 < (j + d) * (j + a) := by positivity
  have hp : 0 < (i + d) * (i + a) * (h - i) / i := by positivity
  have hm : 0 < (j + d) * (j + a) * (j - h) / j := by positivity
  have hDp : 0 < 1 / ((j + d) * (j + a) * (j - h) / j) +
      1 / ((i + d) * (i + a) * (h - i) / i) := by positivity
  have hleft : h - i ≠ 0 := (sub_pos.mpr hih).ne'
  have hright : j - h ≠ 0 := (sub_pos.mpr hhj).ne'
  have hdiff : j - i ≠ 0 := (show 0 < j - i by linarith).ne'
  refine ⟨?_, ?_, ?_⟩
  · field_simp [hi.ne', hj.ne', hleft, hright, hV₁.ne', hV₂.ne', hDp.ne']; ring
  · field_simp [hi.ne', hj.ne', hleft, hright, hV₁.ne', hV₂.ne', hDp.ne']; ring
  · have hfactor : (j - i) * ((i + j) / 2 + (d + a) - h +
        (d * a - (d + a) * h) / lam - d * a * h / (i * j)) = 0 := by
      calc
        _ = (j ^ 2 - i ^ 2) / 2 + (d + a - h) * (j - i) +
            (d * a - (d + a) * h) * ((j - i) / lam) +
            d * a * h * (1 / j - 1 / i) := by
            field_simp [hi.ne', hj.ne', hlam.ne']; ring
        _ = 0 := heq
    have := (mul_eq_zero.mp hfactor).resolve_left hdiff
    linarith

/-- Alternative to the paper's differentiated-potential proof of m > p.
    It only needs the arithmetic/logarithmic mean inequality l ≥ 2λ. -/
theorem equalPotential_positiveGainSum
    {i j h s t lam : ℝ} (hi : 0 < i) (hij : i < j) (hlam : 0 < lam)
    (hm : 2 * lam ≤ i + j) (hst : s ≤ t * h)
    (he : s * h / (i * j) = (i + j) / 2 + t - h + (s - t * h) / lam) :
    (j ^ 2 + (t - h) * j + (s - t * h) - s * h / j) +
    (i ^ 2 + (t - h) * i + (s - t * h) - s * h / i) > 0 := by
  have hj : 0 < j := hi.trans hij
  have hcross : s * h / j + s * h / i = (i + j) * (s * h / (i * j)) := by
    field_simp [hi.ne', hj.ne']
  have hpos : 0 < (j - i) ^ 2 / 2 := by positivity
  have hmean : 0 ≤ (i + j) / lam - 2 := by
    have := (le_div_iff₀ hlam).mpr hm
    linarith
  calc
    _ = (j - i)^2 / 2 + (t * h - s) * ((i + j) / lam - 2) := by
      linear_combination -hcross - (i + j) * he
    _ > 0 := by nlinarith [mul_nonneg (sub_nonneg.mpr hst) hmean]


/-- Step 2 expressed with the two width comparisons proved separately in the paper.
    The scaling argument uses an intermediate value instead of the explicit roots. -/
theorem equalPotential_atTwo
    {h s t n l lam X Y U : ℝ}
    (hh : 0 < h) (hs : 0 < s) (ht : 0 < t) (hn : 0 < n) (hl : 0 < l)
    (hlam : 0 < lam) (hU : 0 < U) (hts : 4 * s ≤ t ^ 2)
    (hb : 2 * h ≤ 1 + s)
    (hx : X - h = (s - n) * U) (hy : Y - s = s * (l + t) * U)
    (he : s * h / n = l / 2 + t - h + (s - t * h) / lam)
    (hw : X + h < l) (hw₂ : s < h^2 → 2 * X < l) :
    2 * X - 1 - Y < 0 := by
  have hY : s < Y := by linarith [mul_pos (mul_pos hs (add_pos hl ht)) hU]
  by_cases hns : s ≤ n
  · nlinarith [mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hns) hU.le]
  have hnx : 0 < X - h := by
    rw [hx]
    exact mul_pos (sub_pos.mpr (lt_of_not_ge hns)) hU
  have hX : 0 < X := by linarith
  have htwo : l * (X - h) < Y - s := by
    rw [hx, hy]
    rw [← mul_assoc]
    apply mul_lt_mul_of_pos_right _ hU
    nlinarith [mul_pos hl hn, mul_pos hs ht]
  by_cases hhs : h^2 ≤ s
  · nlinarith [mul_pos (sub_pos.mpr hw) hnx, sq_nonneg (X - 1)]
  have hsum : 2 * X * (X - h) < Y - s := by
    calc
      _ < l * (X - h) := mul_lt_mul_of_pos_right (hw₂ (lt_of_not_ge hhs)) hnx
      _ < _ := htwo
  by_contra! hP
  have hYX : Y ≤ X^2 := by nlinarith [sq_nonneg (X - 1)]
  have hT : 0 < 2 * (1 / X) * h - 1 - (1 / X)^2 * s := by
    have hT' : 0 < 2 * X * h - X^2 - s := by linarith
    have heq : 2 * (1 / X) * h - 1 - (1 / X)^2 * s =
        (2 * X * h - X^2 - s) / X^2 := by field_simp
    rw [heq]
    positivity
  let R (w : ℝ) := (1 - w) + w * (1 / X)
  let T (w : ℝ) := 2 * R w * h - 1 - (R w)^2 * s
  have hT0 : T 0 ≤ 0 := by dsimp [T, R]; linarith
  have hT1 : 0 ≤ T 1 := by simpa [T, R] using hT.le
  have hTc : Continuous T := by unfold T R; fun_prop
  have him := intermediate_value_Icc (show (0:ℝ) ≤ 1 by norm_num) hTc.continuousOn
    (show (0:ℝ) ∈ Set.Icc (T 0) (T 1) from ⟨hT0, hT1⟩)
  obtain ⟨w, hwI, hTw⟩ := him
  have hR : 0 < R w := by
    rcases hwI with ⟨hw0, hw1⟩
    by_cases hwlt : w < 1
    · exact add_pos_of_pos_of_nonneg (sub_pos.mpr hwlt) (by positivity)
    · have : w = 1 := le_antisymm hw1 (le_of_not_gt hwlt)
      subst w
      simpa [R] using (one_div_pos.mpr hX)
  let r := R w
  have hr : 0 < r := hR
  have hTs : 2 * (r * h) = 1 + r^2 * s := by dsimp [T, r] at hTw ⊢; linarith
  have hs' : 4 * (r^2 * s) ≤ (r * t)^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hts) (sq_nonneg r)]
  have hx' : r * X - r * h = (r^2 * s - r^2 * n) * (U / r) := by
    linear_combination (norm := (field_simp [hr.ne']; ring)) r * hx
  have hy' : r^2 * Y - r^2 * s = r^2 * s * (r * l + r * t) * (U / r) := by
    linear_combination (norm := (field_simp [hr.ne']; ring)) r^2 * hy
  have he' : (r^2 * s) * (r * h) / (r^2 * n) =
      (r * l) / 2 + r * t - r * h + (r^2 * s - (r * t) * (r * h)) / (r * lam) := by
    linear_combination (norm := (field_simp [hr.ne', hn.ne', hlam.ne']; ring)) r * he
  have hstrict := equalPotential_boundary (C := 2) (by norm_num) (by norm_num)
    (show 0 < r * h by positivity) (show 0 < r^2 * s by positivity)
    (show 0 < r * t by positivity) (show 0 < r^2 * n by positivity)
    (show 0 < r * l by positivity) (show 0 < r * lam by positivity)
    (show 0 < U / r by positivity) hs' hTs hx' hy' he'
  have hP1 : 0 ≤ 2 * (1 / X) * X - 1 - (1 / X)^2 * Y := by
    have heq : 2 * (1 / X) * X - 1 - (1 / X)^2 * Y = (X^2 - Y) / X^2 := by
      field_simp; ring
    rw [heq]
    exact div_nonneg (sub_nonneg.mpr hYX) (sq_nonneg X)
  have hPc : 0 ≤ (1 - w) * (2 * X - 1 - Y) +
      w * (2 * (1 / X) * X - 1 - (1 / X)^2 * Y) +
      ((1 - w) * w * (1 - 1/X)^2) * Y := by
    have hw0 := hwI.1
    have hw1 := sub_nonneg.mpr hwI.2
    have hYpos : 0 < Y := hs.trans hY
    positivity
  have hPeq : 2 * (r * X) - 1 - r^2 * Y =
      (1 - w) * (2 * X - 1 - Y) +
      w * (2 * (1 / X) * X - 1 - (1 / X)^2 * Y) +
      ((1 - w) * w * (1 - 1/X)^2) * Y := by dsimp [r, R]; ring
  linarith


/-- The potential in §4.5 uses z rather than the logarithmic coordinate u. -/
noncomputable def potential (s t h z : ℝ) : ℝ :=
  z^2 / 2 + (t-h)*z + (s-t*h)*Real.log z + s*h/z

noncomputable def restoring (s t h z : ℝ) : ℝ :=
  (z-h)*(z+t+s/z)

theorem hasDerivAt_potential {s t h z : ℝ} (hz : 0 < z) :
    HasDerivAt (potential s t h) (restoring s t h z / z) z := by
  unfold potential restoring
  have hD := ((((hasDerivAt_id z).pow 2).div_const 2).add
      ((hasDerivAt_id z).const_mul (t-h))).add
      ((Real.hasDerivAt_log hz.ne').const_mul (s-t*h))
  have hD' := hD.add ((hasDerivAt_const z (s*h)).div (hasDerivAt_id z) hz.ne')
  convert hD' using 1
  · rfl
  · dsimp; field_simp [hz.ne']; ring

/-- The strict integrated derivative in Step 2:
    equal potential on either side of h implies the weighted width inequality. -/
theorem equalPotential_weightedWidth {s t h i j : ℝ}
    (hs : 0 < s) (ht : 0 < t) (hi : 0 < i) (hih : i < h) (hhj : h < j)
    (he : potential s t h i = potential s t h j) :
    (i-h)*restoring s t h i < (j-h)*restoring s t h j := by
  let F (z : ℝ) := (z-h)*restoring s t h z - 2*h*potential s t h z
  have hD (z : ℝ) (hz : 0 < z) :
      HasDerivAt F ((z-h)^2*(3 + 2*t/z + s/z^2)) z := by
    unfold F restoring
    have hw := (((hasDerivAt_id z).add_const t).add
      ((hasDerivAt_const z s).div (hasDerivAt_id z) hz.ne'))
    have hlin := (hasDerivAt_id z).sub_const h
    have hh := (hlin.mul (hlin.mul hw)).sub
      ((hasDerivAt_potential (s:=s) (t:=t) (h:=h) hz).const_mul (2*h))
    convert hh using 1
    · rfl
    · dsimp [restoring]; field_simp [hz.ne']; ring
  have hmono (a b : ℝ) (ha : 0 < a) (hne : ∀ z ∈ Set.Ioo a b, z ≠ h) :
      StrictMonoOn F (Set.Icc a b) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc a b)
    · intro z hz
      exact (hD z (ha.trans_le hz.1)).continuousAt.continuousWithinAt
    · intro z hz
      rw [interior_Icc] at hz
      rw [(hD z (ha.trans hz.1)).deriv]
      have hzh : z-h ≠ 0 := sub_ne_zero.mpr (hne z hz)
      have hzp := ha.trans hz.1
      positivity
  have hL := hmono i h hi (fun _ hz => ne_of_lt hz.2)
    (show i ∈ Set.Icc i h from ⟨le_rfl, hih.le⟩)
    (show h ∈ Set.Icc i h from ⟨hih.le, le_rfl⟩) hih
  have hR := hmono h j (hi.trans hih) (fun _ hz => ne_of_gt hz.1)
    (show h ∈ Set.Icc h j from ⟨le_rfl, hhj.le⟩)
    (show j ∈ Set.Icc h j from ⟨hhj.le, le_rfl⟩) hhj
  have hlt := hL.trans hR
  dsimp [F] at hlt
  rw [he] at hlt
  linarith


/-- The logarithmic mean of positive distinct numbers is below their arithmetic mean. -/
theorem two_le_logMeanRatio {i j : ℝ} (hi : 0 < i) (hij : i < j) :
    2 * ((j-i)/(Real.log j - Real.log i)) ≤ i+j := by
  let F (x : ℝ) := Real.log x - 2*(x-1)/(x+1)
  have hD (x : ℝ) (hx : 0 < x) :
      HasDerivAt F ((x-1)^2/(x*(x+1)^2)) x := by
    unfold F
    have hsum : x+1 ≠ 0 := by positivity
    have h := (Real.hasDerivAt_log hx.ne').sub
      ((((hasDerivAt_id x).sub_const 1).const_mul 2).div
        ((hasDerivAt_id x).add_const 1) hsum)
    convert h using 1
    · rfl
    · dsimp; field_simp [hx.ne', hsum]; ring
  have hm : StrictMonoOn F (Set.Ici 1) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici 1)
    · intro x hx
      have hx' : 0 < x := zero_lt_one.trans_le hx
      exact (hD x hx').continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      have hx' : 1 < x := hx
      rw [(hD x (zero_lt_one.trans hx')).deriv]
      have hp : 0 < x-1 := sub_pos.mpr hx'
      positivity
  have hj := hi.trans hij
  have hr : 1 < j/i := by exact (lt_div_iff₀ hi).mpr (by simpa)
  have hF := hm (show (1:ℝ) ∈ Set.Ici 1 from (le_rfl : (1:ℝ) ≤ 1))
    (show j/i ∈ Set.Ici 1 from hr.le) hr
  have hlog : 0 < Real.log j - Real.log i :=
    sub_pos.mpr (Real.strictMonoOn_log hi hj hij)
  have hid : 2 * (j/i - 1) / (j/i + 1) = 2 * (j-i)/(i+j) := by
    have hsum : i+j ≠ 0 := by positivity
    have hsum' : j/i+1 ≠ 0 := by positivity
    field_simp [hi.ne', hsum, hsum']; ring
  have hF' : 2 * (j-i)/(i+j) < Real.log j - Real.log i := by
    simpa [F, hid, Real.log_div hj.ne' hi.ne', sub_pos] using hF
  have hsum : 0 < i+j := by positivity
  have hmul := (div_lt_iff₀ hsum).mp hF'
  rw [← mul_div_assoc]
  exact ((div_lt_iff₀ hlog).mpr (by linarith)).le


noncomputable def gain (c s h z : ℝ) : ℝ := c*z - 1 - s*h/z

set_option maxHeartbeats 1000000 in
/-- Lemma 4.5: every positive equipotential pair on opposite sides of h
    has strictly ordered gain/restoring-force ratios. No width or scaling
    conclusions are assumed. -/
theorem equalPotential_gainRatio {i j d a h c : ℝ}
    (hi : 0 < i) (hih : i < h) (hhj : h < j)
    (hd : 0 < d) (ha : 0 < a) (hc2 : c ≤ 2)
    (hb : c*h ≤ 1 + d*a)
    (heq : potential (d*a) (d+a) h i = potential (d*a) (d+a) h j) :
    gain c (d*a) h j / restoring (d*a) (d+a) h j <
    gain c (d*a) h i / restoring (d*a) (d+a) h i := by
  let s := d*a
  let t := d+a
  let n := i*j
  let l := i+j
  let lam := (j-i) / (Real.log j-Real.log i)
  let V (z : ℝ) := (z+d)*(z+a)
  let p := V i*(h-i)/i
  let m := V j*(j-h)/j
  let W := 1/m + 1/p
  let X := (j/m + i/p)/W
  let Y := s*h*(1/(j*m) + 1/(i*p))/W
  let U := (j-i)/(V i * V j * W)
  have hh := hi.trans hih
  have hj := hh.trans hhj
  have hij := hih.trans hhj
  have hdiff : 0 < j-i := sub_pos.mpr hij
  have hlog : 0 < Real.log j-Real.log i :=
    sub_pos.mpr (Real.strictMonoOn_log hi hj hij)
  have hlam : 0 < lam := div_pos hdiff hlog
  have hV_i : 0 < V i := by unfold V; positivity
  have hV_j : 0 < V j := by unfold V; positivity
  have hleft : 0 < h-i := sub_pos.mpr hih
  have hright : 0 < j-h := sub_pos.mpr hhj
  have hp : 0 < p := by unfold p; positivity
  have hm : 0 < m := by unfold m; positivity
  have hW : 0 < W := by unfold W; positivity
  have hX : 0 < X := by unfold X; positivity
  have hU : 0 < U := by unfold U; positivity
  have hs : 0 < s := by unfold s; positivity
  have ht : 0 < t := by unfold t; positivity
  have hn : 0 < n := by unfold n; positivity
  have hl : 0 < l := by unfold l; positivity
  have hts : 4*s ≤ t^2 := by unfold s t; nlinarith [sq_nonneg (d-a)]
  have hla : (j-i)/lam = Real.log j-Real.log i := by
    unfold lam
    field_simp [hdiff.ne', hlog.ne']
  have hiden := equalPotential_identities hi hih hhj hd ha hlam (by
    rw [hla]
    unfold potential at heq
    linear_combination (norm := ring_nf) -heq)
  change X - h = (s - n)*U ∧ Y - s = s*(l+t)*U ∧
    s*h/n = l/2+t-h+(s-t*h)/lam at hiden
  obtain ⟨hXeq, hYeq, hE⟩ := hiden
  have hgi : restoring s t h i = -p := by
    unfold restoring s t p V; field_simp [hi.ne']; ring
  have hgj : restoring s t h j = m := by
    unfold restoring s t m V; field_simp [hj.ne']; ring
  have hXw : X*(p+m) = j*p+i*m := by
    unfold X W
    field_simp [hp.ne', hm.ne', (show 0 < p+m by positivity).ne']
  have hw : X+h < l := by
    have hwidth := equalPotential_weightedWidth hs ht hi hih hhj heq
    rw [hgi, hgj] at hwidth
    have hp' : 0 < p+m := by positivity
    refine lt_of_mul_lt_mul_right ?_ hp'.le
    rw [add_mul, hXw]
    unfold l
    nlinarith
  have hw₂ (hhs : s < h^2) : 2*X < l := by
    have hst : s ≤ t*h := by
      by_contra! H
      have hT : 0 < t*h := mul_pos ht hh
      have hS : (t*h)^2 < s^2 := by
        nlinarith [mul_pos (sub_pos.mpr H) (add_pos hs hT)]
      nlinarith [mul_nonneg (sub_nonneg.mpr hts) (sq_nonneg h),
        mul_pos hs (sub_pos.mpr hhs)]
    have hforce : ∀ z : ℝ, 0 < z → restoring s t h z =
        z^2 + (t-h)*z + (s-t*h) - s*h/z := by
      intro z hz
      unfold restoring
      field_simp [hz.ne']; ring
    have hpos := equalPotential_positiveGainSum hi hij hlam
      (two_le_logMeanRatio hi hij) hst hE
    rw [← hforce j hj, ← hforce i hi, hgj, hgi] at hpos
    have hp' : 0 < p+m := by positivity
    refine lt_of_mul_lt_mul_right ?_ hp'.le
    rw [mul_assoc, hXw]
    unfold l
    nlinarith [mul_pos hdiff (show 0 < m-p by linarith)]
  have hsign : c*X - 1 - Y < 0 := by
    by_cases h2 : 2*h ≤ 1+s
    · have h := equalPotential_atTwo hh hs ht hn hl hlam hU hts h2 hXeq hYeq hE hw hw₂
      linarith [mul_le_mul_of_nonneg_right hc2 hX.le]
    · let C := (1+s)/h
      have hC : 0 < C := by unfold C; positivity
      have hC2 : C ≤ 2 := (div_le_iff₀ hh).mpr (le_of_lt (lt_of_not_ge h2))
      have h' : C*h = 1+s := div_mul_cancel₀ (1+s) hh.ne'
      have hcC : c ≤ C := (le_div_iff₀ hh).mpr hb
      have h := equalPotential_boundary hC hC2 hh hs ht hn hl hlam hU hts h' hXeq hYeq hE
      linarith [mul_le_mul_of_nonneg_right hcC hX.le]
  have hgain : gain c s h j / restoring s t h j -
      gain c s h i / restoring s t h i = W*(c*X - 1 - Y) := by
    rw [hgj, hgi]
    unfold gain X Y W
    field_simp [hi.ne', hj.ne', hp.ne', hm.ne', (show 0 < p+m by positivity).ne']; ring
  change gain c s h j / restoring s t h j < gain c s h i / restoring s t h i
  apply sub_neg.mp
  rw [hgain]
  exact mul_neg_of_pos_of_neg hW hsign


/-- The integrating-factor comparison in Proposition 4.4. A forcing which
    is strictly negative on the open interval need not have a derivative,
    or even a finite limit at the initial endpoint. -/
theorem negativeDifference_of_integratingFactor
    {x : ℝ} {D A coeff force : ℝ → ℝ}
    (hx : 0 < x) (hDc : ContinuousOn D (Set.Icc 0 x))
    (hAc : ContinuousOn A (Set.Icc 0 x)) (hD0 : D 0 = 0)
    (hA : ∀ z ∈ Set.Ioo 0 x, HasDerivAt A (coeff z) z)
    (hD : ∀ z ∈ Set.Ioo 0 x, HasDerivAt D (force z + coeff z * D z) z)
    (hforce : ∀ z ∈ Set.Ioo 0 x, force z < 0) :
    D x < 0 := by
  let F (z : ℝ) := Real.exp (-A z) * D z
  have hFc : ContinuousOn F (Set.Icc 0 x) :=
    hAc.neg.rexp.mul hDc
  have hF (z : ℝ) (hz : z ∈ Set.Ioo 0 x) :
      HasDerivAt F (Real.exp (-A z) * force z) z := by
    convert ((hA z hz).neg.exp.mul (hD z hz)) using 1
    dsimp
    ring
  have hanti : StrictAntiOn F (Set.Icc 0 x) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc 0 x) hFc
    intro z hz
    rw [interior_Icc] at hz
    rw [(hF z hz).deriv]
    exact mul_neg_of_pos_of_neg (Real.exp_pos _) (hforce z hz)
  have hs := hanti (show 0 ∈ Set.Icc (0 : ℝ) x from ⟨le_rfl, hx.le⟩)
    (show x ∈ Set.Icc (0 : ℝ) x from ⟨hx.le, le_rfl⟩) hx
  dsimp [F] at hs
  rw [hD0, mul_zero] at hs
  exact neg_of_mul_neg_right hs (Real.exp_pos _).le

end Perko.Geometry
