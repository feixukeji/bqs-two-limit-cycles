import Mathlib

namespace Perko.Section7

/-- The scalar tests of Table 1. The two roots are relevant only when
`k > 0` and the discriminant is positive. -/
structure Parameters where
  d : ℝ
  S : ℝ
  B : ℝ
  s : ℝ
  η : ℝ
  ξ : ℝ
  k : ℝ
  δ : ℝ
  H : ℝ
  T : ℝ

def Interior (p : Parameters) : Prop :=
  0 < p.d ∧ p.d < p.B ∧ p.d ≠ p.S

def Boundary (p : Parameters) : Prop :=
  p.d = 0 ∨ p.d = p.S ∨ p.d = p.B

def Exterior (p : Parameters) : Prop :=
  p.d < 0 ∨ p.B < p.d

def PositiveRoots (p : Parameters) : Prop :=
  Interior p ∧ 0 < p.k ∧ 0 < p.δ

inductive CaseId where
  | c1 | c2 | c3 | c4 | c5 | c6 | c7 | c8 | c9 | c10 | c11 | c12
  deriving DecidableEq

def Table (p : Parameters) : CaseId → Prop
  | .c1 => Interior p ∧ 0 < p.k ∧ p.δ ≤ 0
  | .c2 => PositiveRoots p ∧ p.ξ ≤ p.s
  | .c3 => PositiveRoots p ∧ p.η ≤ p.s ∧ p.s < p.ξ
  | .c4 => PositiveRoots p ∧ p.s < p.η ∧ 1 ≤ p.η
  | .c5 => PositiveRoots p ∧ p.s < p.η ∧ p.ξ < 1
  | .c6 => PositiveRoots p ∧ p.s < p.η ∧ p.η < 1 ∧ 1 ≤ p.ξ
  | .c7 => Interior p ∧ p.k = 0
  | .c8 => Interior p ∧ p.k < 0 ∧ 0 < p.H
  | .c9 => Interior p ∧ p.k < 0 ∧ p.H ≤ 0 ∧ 0 < p.T
  | .c10 => Interior p ∧ p.k < 0 ∧ p.H ≤ 0 ∧ p.T ≤ 0
  | .c11 => Boundary p
  | .c12 => Exterior p

theorem table_exhaustive (p : Parameters) : ∃ i, Table p i := by
  by_cases hi : Interior p
  · rcases lt_trichotomy p.k 0 with hk | hk | hk
    · by_cases hH : 0 < p.H
      · exact ⟨.c8, hi, hk, hH⟩
      · by_cases hT : 0 < p.T
        · exact ⟨.c9, hi, hk, le_of_not_gt hH, hT⟩
        · exact ⟨.c10, hi, hk, le_of_not_gt hH, le_of_not_gt hT⟩
    · exact ⟨.c7, hi, hk⟩
    · by_cases hδ : 0 < p.δ
      · have hr : PositiveRoots p := ⟨hi, hk, hδ⟩
        by_cases hξ : p.ξ ≤ p.s
        · exact ⟨.c2, hr, hξ⟩
        · by_cases hη : p.η ≤ p.s
          · exact ⟨.c3, hr, hη, lt_of_not_ge hξ⟩
          · by_cases h1 : 1 ≤ p.η
            · exact ⟨.c4, hr, lt_of_not_ge hη, h1⟩
            · by_cases hξ1 : p.ξ < 1
              · exact ⟨.c5, hr, lt_of_not_ge hη, hξ1⟩
              · exact ⟨.c6, hr, lt_of_not_ge hη, lt_of_not_ge h1, le_of_not_gt hξ1⟩
      · exact ⟨.c1, hi, hk, le_of_not_gt hδ⟩
  · by_cases hb : Boundary p
    · exact ⟨.c11, hb⟩
    · refine ⟨.c12, ?_⟩
      unfold Interior at hi
      unfold Boundary at hb
      change p.d < 0 ∨ p.B < p.d
      push Not at hi hb
      by_contra! he
      exact hb.2.1 (hi (lt_of_le_of_ne he.1 (Ne.symm hb.1))
        (lt_of_le_of_ne he.2 hb.2.2))

theorem table_disjoint (p : Parameters) (hS : 0 < p.S) (hSB : p.S < p.B)
    (hroots : PositiveRoots p → p.η < p.ξ) (i j : CaseId)
    (hi : Table p i) (hj : Table p j) : i = j := by
  cases i <;> cases j <;> simp_all [Table, Boundary, Exterior]
  all_goals grind [PositiveRoots, Interior]

theorem table_unique (p : Parameters) (hS : 0 < p.S) (hSB : p.S < p.B)
    (hroots : PositiveRoots p → p.η < p.ξ) : ∃! i, Table p i := by
  obtain ⟨i, hi⟩ := table_exhaustive p
  exact ⟨i, hi, fun j hj => table_disjoint p hS hSB hroots j i hj hi⟩

/-- The roots used in Table 1 exist, are positive and ordered, and give the
stated polynomial factorization. -/
theorem quadratic_roots (k m w : ℝ) (hk : 0 < k) (hm : 0 < m) (hw : 0 < w)
    (hδ : 0 < m^2 - 4*k*w) :
    ∃ η ξ : ℝ, 0 < η ∧ η < ξ ∧
      (∀ z : ℝ, k*z^2 - m*z + w = k*(z-η)*(z-ξ)) := by
  let t := Real.sqrt (m^2 - 4*k*w)
  have ht : 0 < t := Real.sqrt_pos.2 hδ
  have ht2 : t^2 = m^2 - 4*k*w := Real.sq_sqrt hδ.le
  have htlt : t < m := by
    nlinarith [mul_pos hk hw]
  refine ⟨(m-t)/(2*k), (m+t)/(2*k), div_pos (sub_pos.2 htlt) (by positivity),
    (div_lt_div_iff_of_pos_right (by positivity)).2 (by linarith), ?_⟩
  intro z
  field_simp
  nlinarith [congrArg (fun x : ℝ => k*x) ht2]

/-- The distance formula in §7.1, in either of the two interior intervals. -/
theorem distance_data (d S B q E : ℝ) (_hq : 0 < q) (hS : 0 < S) (hSB : S < B)
    (hE : q*E = -(d-S)*(d-B))
    (hd : (0 < d ∧ d < S) ∨ (S < d ∧ d < B)) :
    ∃ σ ℓ h r : ℝ,
      (σ = 1 ∧ ℓ = S-d ∧ h = B-d ∧ r = d ∨
       σ = -1 ∧ ℓ = d-S ∧ h = d ∧ r = B-d) ∧
      0 < ℓ ∧ ℓ < h ∧ 0 < r ∧ q*(-σ*d*E) = r*ℓ*h := by
  rcases hd with hd | hd
  · refine ⟨1, S-d, B-d, d, Or.inl ⟨rfl,rfl,rfl,rfl⟩, by linarith, by linarith, hd.1, ?_⟩
    linear_combination -d*hE
  · refine ⟨-1, d-S, d, B-d, Or.inr ⟨rfl,rfl,rfl,rfl⟩, by linarith, by linarith, by linarith, ?_⟩
    linear_combination d*hE

theorem mw_eq_sj (q w₀ r ℓ h : ℝ) (hh : h ≠ 0) (he : q*w₀ = r*ℓ*h) :
    (q/h)*(w₀/h^2) = (ℓ/h)*(r/h) := by
  field_simp
  linear_combination he

theorem discriminant_identity (k m w z : ℝ) :
    4*k*(k*z^2-m*z+w) = (2*k*z-m)^2 - (m^2-4*k*w) := by ring

/-- Case 3: positivity and strict increase of the weight, including s = η. -/
theorem case3_weight (k s η j : ℝ) (hk : 0 < k) (hη : η ≤ s) (hj : 0 < j)
    (hs : 0 < s) :
    (∀ z > s, 0 < (z-s)*(z+j)/(k*(z-η))) ∧
    StrictMonoOn (fun z : ℝ => (z-s)*(z+j)/(k*(z-η))) (Set.Ioi s) := by
  have hp : ∀ z > s, 0 < (z-s)/(z-η) := fun z hz =>
    div_pos (by linarith) (by linarith)
  constructor
  · intro z hz
    exact div_pos (mul_pos (by linarith) (by linarith)) (mul_pos hk (by linarith))
  · intro x hx y hy hxy
    have hx' : s < x := hx
    have hy' : s < y := hy
    have hrat : (x-s)/(x-η) ≤ (y-s)/(y-η) := by
      apply (div_le_div_iff₀ (by linarith) (by linarith)).2
      nlinarith [mul_nonneg (sub_nonneg.2 hη) (sub_nonneg.2 hxy.le)]
    have hprod : (x-s)/(x-η)*(x+j) < (y-s)/(y-η)*(y+j) := by
      calc
        _ < (x-s)/(x-η)*(y+j) := mul_lt_mul_of_pos_left (by linarith) (hp x hx')
        _ ≤ _ := mul_le_mul_of_nonneg_right hrat (by linarith)
    have hid : ∀ z : ℝ, (z-s)*(z+j)/(k*(z-η)) = ((z-s)/(z-η)*(z+j))/k := by
      intro z
      simp only [div_mul_eq_mul_div, div_div, mul_comm k (z-η)]
    dsimp only
    rw [hid, hid]
    exact (div_lt_div_iff_of_pos_right hk).2 hprod

/-- Case 7: the weight is increasing in distance, on the whole saddle strip. -/
theorem case7_weight (q ℓ r : ℝ) (hq : 0 < q) (hℓ : 0 < ℓ) (hr : 0 < r) :
    (∀ z > ℓ, 0 < (z-ℓ)*(z+r)/q) ∧
    StrictMonoOn (fun z : ℝ => (z-ℓ)*(z+r)/q) (Set.Ioi ℓ) := by
  constructor
  · intro z hz
    exact div_pos (mul_pos (by linarith) (by linarith)) hq
  · intro x hx y hy hxy
    have hx' : ℓ < x := hx
    apply (div_lt_div_iff_of_pos_right hq).2
    nlinarith [mul_pos (sub_pos.2 hxy) (show 0 < x+y+r-ℓ by linarith)]

/-- The four active sides in case 11 all satisfy the necessary root order. -/
theorem case11_root_orders (S B : ℝ) (hS : 0 < S) (hSB : S < B) :
    max 0 S < B ∧ max 0 (-S) < B-S ∧
    max 0 (S-B) < S ∧ max 0 (B-S) < B := by
  simp only [max_lt_iff]
  exact ⟨⟨by linarith,hSB⟩, ⟨by linarith,by linarith⟩,
    ⟨hS,by linarith⟩, ⟨by linarith,by linarith⟩⟩

theorem case11_weight (k zo : ℝ) (hk : 0 < k) :
    (∀ z > max 0 zo, 0 < (z-zo)/k) ∧
    StrictMonoOn (fun z : ℝ => (z-zo)/k) (Set.Ioi (max 0 zo)) := by
  constructor
  · intro z hz
    exact div_pos (sub_pos.2 ((le_max_right 0 zo).trans_lt hz)) hk
  · intro x hx y hy hxy
    exact (div_lt_div_iff_of_pos_right hk).2 (by linarith)

theorem dE_eq_zero (d S B q E : ℝ) (hq : q ≠ 0)
    (hE : q*E = -(d-S)*(d-B)) :
    d*E = 0 ↔ d = 0 ∨ d = S ∨ d = B := by
  have he : E = 0 ↔ d = S ∨ d = B := by
    rw [← sub_eq_zero (a := d) (b := S), ← sub_eq_zero (a := d) (b := B),
      ← mul_eq_zero]
    constructor
    · intro h
      rw [h, mul_zero, neg_mul] at hE
      linarith
    · intro h
      rw [neg_mul, h, neg_zero] at hE
      exact (mul_eq_zero.mp hE).resolve_left hq
  rw [mul_eq_zero, he]

theorem opposite_gain_neg (k q w₀ Z : ℝ) (hk : 0 ≤ k)
    (hq : 0 < q) (hw : 0 < w₀) (hZ : 0 < Z) :
    -k*Z - q - w₀/Z < 0 := by
  linarith [mul_nonneg hk hZ.le, div_pos hw hZ]

theorem case1_nonnegative (k m w z : ℝ) (hk : 0 < k) (hδ : m^2-4*k*w ≤ 0) :
    0 ≤ k*z^2-m*z+w := by
  have h : 0 ≤ 4*k*(k*z^2-m*z+w) := by
    rw [discriminant_identity]
    linarith [sq_nonneg (2*k*z-m)]
  exact nonneg_of_mul_nonneg_right h (by positivity)

theorem case1_only_possible_zero (k m w z : ℝ)
    (hδ : m^2-4*k*w ≤ 0) (hz : k*z^2-m*z+w = 0) :
    2*k*z = m := by
  have h := discriminant_identity k m w z
  rw [hz, mul_zero] at h
  have hs : (2*k*z-m)^2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
  have : 2*k*z-m = 0 := by
    rcases mul_eq_zero.mp (show (2*k*z-m)*(2*k*z-m) = 0 by simpa only [pow_two] using hs) with h | h <;> exact h
  exact sub_eq_zero.mp this

theorem case2_positive (k η ξ s z : ℝ) (hk : 0 < k) (hr : η < ξ)
    (hξ : ξ ≤ s) (hz : s < z) :
    0 < k*(z-η)*(z-ξ) := by
  have := hr.trans_le hξ
  exact mul_pos (mul_pos hk (by linarith)) (by linarith)

noncomputable def case4U (k w t s j z : ℝ) : ℝ :=
  k-w/z+t*((z-s)/z)*(z+j)

theorem case4_decomposition (k m w t s j z : ℝ) (hz : z ≠ 0) :
    k*z-m+w/z+t*((z-1)*(z-s)*(z+j)/z) =
      k-m+w+(z-1)*case4U k w t s j z := by
  unfold case4U
  field_simp
  ring

theorem case4_U_increase (k w t s j : ℝ) (hw : 0 < w) (ht : 0 ≤ t)
    (hs : 0 < s) (hj : 0 < j) :
    StrictMonoOn (case4U k w t s j) (Set.Ioi 0) := by
  intro x hx y hy hxy
  have hx' : 0 < x := hx
  have hy' : 0 < y := hy
  have hdiff :
      case4U k w t s j y - case4U k w t s j x =
      (y-x)*(w/(x*y)+t*(1+s*j/(x*y))) := by
    unfold case4U
    field_simp
    ring
  have hpos : 0 < (y-x)*(w/(x*y)+t*(1+s*j/(x*y))) := by
    apply mul_pos (sub_pos.2 hxy)
    have hp : 0 < w/(x*y) := by positivity
    have hn : 0 ≤ t*(1+s*j/(x*y)) := by positivity
    linarith
  linarith

/-- The constant multiplier in Case 4: its signed gain is strictly positive
except possibly at the equilibrium, including the equality η = 1. -/
theorem case4_sign (k m w s j η ξ : ℝ) (hk : 0 < k) (hs : 0 < s)
    (hs1 : s < 1) (hj : 0 < j) (hη : 1 ≤ η) (hξ : η < ξ)
    (hn : ∀ z : ℝ, k*z^2-m*z+w = k*(z-η)*(z-ξ)) :
    ∃ t : ℝ, 0 ≤ t ∧ ∀ z : ℝ, 0 < z →
      0 ≤ k*z-m+w/z+t*((z-1)*(z-s)*(z+j)/z) ∧
      (z ≠ 1 → 0 < k*z-m+w/z+t*((z-1)*(z-s)*(z+j)/z)) := by
  have hξ1 : 1 ≤ ξ := hη.trans hξ.le
  have hwk : k ≤ w := by
    have h := hn 0
    have hp : 1 ≤ η*ξ := by
      calc
        1 ≤ ξ := hξ1
        _ ≤ η*ξ := by nlinarith [mul_nonneg (sub_nonneg.2 hη) (show 0 ≤ ξ by linarith)]
    nlinarith [mul_le_mul_of_nonneg_left hp hk.le]
  have hb : 0 ≤ k-m+w := by
    have h := hn 1
    have hp := mul_nonneg (sub_nonneg.2 hη) (sub_nonneg.2 hξ1)
    have hpp := mul_nonneg hk.le hp
    nlinarith
  let t := (w-k)/((1-s)*(1+j))
  have hden : 0 < (1-s)*(1+j) := by positivity
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.2 hwk) hden.le
  have hU : case4U k w t s j 1 = 0 := by
    have ht' : t*((1-s)*(1+j)) = w-k := div_mul_cancel₀ _ hden.ne'
    unfold case4U
    simp only [div_one]
    nlinarith
  refine ⟨t, ht, fun z hz => ?_⟩
  rw [case4_decomposition _ _ _ _ _ _ _ hz.ne']
  have hm := case4_U_increase k w t s j (hk.trans_le hwk) ht hs hj
  have hz' : z ∈ Set.Ioi (0 : ℝ) := hz
  have h1 : (1 : ℝ) ∈ Set.Ioi 0 := by simp
  rcases lt_trichotomy z 1 with h | rfl | h
  · have hu : case4U k w t s j z < 0 := hU ▸ hm hz' h1 h
    have hp := mul_pos_of_neg_of_neg (sub_neg.2 h) hu
    exact ⟨by linarith, fun _ => by linarith⟩
  · simpa using hb
  · have hu : 0 < case4U k w t s j z := hU ▸ hm h1 hz' h
    have hp := mul_pos (sub_pos.2 h) hu
    exact ⟨by linarith, fun _ => by linarith⟩

/-- The normal-form quantities in cases 8–10. Here d, a, h are distances
after the scaling of §4.1; they are not the original height d. -/
noncomputable def normalH (d a h c : ℝ) : ℝ :=
  (d+a)^2*h - (d+a) - c*(d*a)

noncomputable def normalTB (d a h c : ℝ) : ℝ :=
  c*h - 1 - d*a

theorem normal_saddle_trace_neg (d a h c : ℝ) (hd : 0 < d) (ha : 0 < a)
    (hc : 0 < c) (hH : normalH d a h c ≤ 0) :
    d*h - 1 - c*a < 0 := by
  have h : -(d+a)^2*(d*h-1-c*a) =
      a*(d+a)+c*a^2*(2*d+a)-d*normalH d a h c := by unfold normalH; ring
  have hp : 0 < a*(d+a) := by positivity
  have hpp : 0 ≤ c*a^2*(2*d+a) := by positivity
  have hpn := mul_nonneg hd.le (neg_nonneg.2 hH)
  have hs : 0 < (d+a)^2 := by positivity
  by_contra! hn
  have hh := mul_nonpos_of_nonpos_of_nonneg (neg_nonpos_of_nonneg hs.le) hn
  nlinarith only [h, hp, hpp, hpn, hh]

/-- Compute the Table 1 data from the original coordinates. Expressions
involving h or k are only used in the table on the branch where they matter.
Here the saddle distances are ℓ, h and r, as in §7.1. -/
noncomputable def paperParameters (d S B c q E : ℝ) : Parameters :=
  let σ : ℝ := if d < S then 1 else -1
  let ℓ := if d < S then S-d else d-S
  let h := if d < S then B-d else d
  let r := if d < S then d else B-d
  let k := σ*c
  let m := q/h
  let w := -σ*d*E/h^2
  let δ := m^2-4*k*w
  ⟨d, S, B, ℓ/h, (m-Real.sqrt δ)/(2*k), (m+Real.sqrt δ)/(2*k), k, δ,
    normalH (h/q) (ℓ/q) (r/q) |c|, normalTB (h/q) (ℓ/q) (r/q) |c|⟩

/-- Exhaustiveness and uniqueness for the actual real data of the paper. -/
theorem paper_table_unique (d S B c q E : ℝ) (hS : 0 < S) (hSB : S < B) :
    ∃! i, Table (paperParameters d S B c q E) i := by
  apply table_unique _ hS hSB
  intro hh
  have hk := hh.2.1
  have hδ := hh.2.2
  change
    ((q / (if d < S then B-d else d)) - Real.sqrt ((paperParameters d S B c q E).δ)) /
        (2 * (paperParameters d S B c q E).k) <
    ((q / (if d < S then B-d else d)) + Real.sqrt ((paperParameters d S B c q E).δ)) /
        (2 * (paperParameters d S B c q E).k)
  apply (div_lt_div_iff_of_pos_right (mul_pos (by norm_num) hk)).2
  linarith [Real.sqrt_pos.2 hδ]

theorem paper_interior_iff (d S B c q E : ℝ) (hq : q ≠ 0)
    (hE : q*E = -(d-S)*(d-B)) :
    Interior (paperParameters d S B c q E) ↔ 0 < d ∧ d < B ∧ d*E ≠ 0 := by
  change (0 < d ∧ d < B ∧ d ≠ S) ↔ (0 < d ∧ d < B ∧ d*E ≠ 0)
  simp only [ne_eq, dE_eq_zero d S B q E hq hE]
  constructor
  · rintro ⟨hd, hdb, hds⟩
    exact ⟨hd, hdb, fun h => h.elim hd.ne' (fun h => h.elim hds hdb.ne)⟩
  · rintro ⟨hd, hdb, hn⟩
    exact ⟨hd, hdb, fun h => hn (Or.inr (Or.inl h))⟩

/-- The outer strip weight in Case 12. -/
theorem case12_outer_weight (k a b₀ ν : ℝ) (hk : 0 < k) (ha : 0 < a)
    (hba : b₀ < a) (hν : 0 < ν) :
    (∀ z > a, 0 < (z-a)*(z-b₀)/(k*(z+ν))) ∧
    StrictMonoOn (fun z : ℝ => (z-a)*(z-b₀)/(k*(z+ν))) (Set.Ioi a) := by
  have hp : ∀ z > a, 0 < (z-a)/(z+ν) := fun z hz =>
    div_pos (by linarith) (by linarith)
  constructor
  · intro z hz
    exact div_pos (mul_pos (by linarith) (by linarith)) (mul_pos hk (by linarith))
  · intro x hx y hy hxy
    have hx' : a < x := hx
    have hy' : a < y := hy
    have hrat : (x-a)/(x+ν) ≤ (y-a)/(y+ν) := by
      apply (div_le_div_iff₀ (by linarith) (by linarith)).2
      nlinarith [mul_pos (show 0 < a+ν by linarith) (sub_pos.2 hxy)]
    have hprod : (x-a)/(x+ν)*(x-b₀) < (y-a)/(y+ν)*(y-b₀) := by
      calc
        _ < (x-a)/(x+ν)*(y-b₀) := mul_lt_mul_of_pos_left (by linarith) (hp x hx')
        _ ≤ _ := mul_le_mul_of_nonneg_right hrat (by linarith)
    have hid : ∀ z : ℝ, (z-a)*(z-b₀)/(k*(z+ν)) = ((z-a)/(z+ν)*(z-b₀))/k := by
      intro z
      simp only [div_mul_eq_mul_div, div_div, mul_comm k (z+ν)]
    dsimp only
    rw [hid, hid]
    exact (div_lt_div_iff_of_pos_right hk).2 hprod

noncomputable def case12Wi (d a k ν z : ℝ) : ℝ := (d-z)*(a-z)/(k*(z+ν))

theorem case12_inner_weight (d a k ν : ℝ) (had : a < d) (hk : 0 < k)
    (hν : 0 < ν) :
    (∀ z ∈ Set.Ioo 0 a, 0 < case12Wi d a k ν z) ∧
    StrictAntiOn (case12Wi d a k ν) (Set.Ioo 0 a) := by
  constructor
  · intro z hz
    obtain ⟨hz₀,hza⟩ := hz
    exact div_pos (mul_pos (by linarith) (by linarith)) (by positivity)
  · intro x hx y hy hxy
    obtain ⟨hx₀,hxa⟩ := hx
    obtain ⟨hy₀,hya⟩ := hy
    have hN : (d-y)*(a-y) < (d-x)*(a-x) := by
      nlinarith [mul_pos (sub_pos.2 hxy) (show 0 < d+a-x-y by linarith)]
    have hP : 0 ≤ (d-y)*(a-y) := mul_nonneg (by linarith) (by linarith)
    have hD : 0 < k*(x+ν) := by positivity
    have hD' : 0 < k*(y+ν) := by positivity
    have hDD : k*(x+ν) ≤ k*(y+ν) := by gcongr
    unfold case12Wi
    calc
      _ ≤ (d-y)*(a-y)/(k*(x+ν)) := (div_le_div_iff₀ hD' hD).2 (mul_le_mul_of_nonneg_left hDD hP)
      _ < _ := (div_lt_div_iff_of_pos_right hD).2 hN

/-- Reciprocation in the inner strip turns the decreasing weight into an
increasing weight on the whole half-line used after time reversal. -/
theorem case12_reflected_weight (d a b₀ k ν ξ : ℝ) (ha : 0 < a)
    (had : a < d) (hb : 0 < b₀) (hk : 0 < k) (hν : 0 < ν) (hξ : 0 < ξ) :
    (∀ Z > 1/a, 0 < b₀*case12Wi d a k ν (1/Z)/ξ) ∧
    StrictMonoOn (fun Z : ℝ => b₀*case12Wi d a k ν (1/Z)/ξ) (Set.Ioi (1/a)) := by
  obtain ⟨hp, hm⟩ := case12_inner_weight d a k ν had hk hν
  have he : ∀ Z > 1/a, 1/Z ∈ Set.Ioo 0 a := by
    intro Z hZ
    have hZa : 0 < Z := (one_div_pos.2 ha).trans hZ
    refine ⟨one_div_pos.2 hZa, ?_⟩
    apply (div_lt_iff₀ hZa).2
    have := (div_lt_iff₀ ha).1 hZ
    linarith [mul_comm Z a]
  constructor
  · intro Z hZ
    exact div_pos (mul_pos hb (hp _ (he Z hZ))) hξ
  · intro x hx y hy hxy
    have hx' : 0 < x := (one_div_pos.2 ha).trans hx
    have hrev := one_div_lt_one_div_of_lt hx' hxy
    exact (div_lt_div_iff_of_pos_right hξ).2
      (mul_lt_mul_of_pos_left (hm (he y hy) (he x hx) hrev) hb)

/-- Case 12: the two reflected factors after setting Z = 1/z. -/
theorem case12_reflection (C Wi ξ b₀ z : ℝ) (hξ : ξ ≠ 0) (hb : b₀ ≠ 0) (hz : z ≠ 0) :
    -C*(z-ξ) = (ξ*z*C)*(1/z-1/ξ) ∧
    -(C*Wi*(z-b₀)) = (ξ*z*C)*(b₀*Wi/ξ)*(1/z-1/b₀) := by
  constructor <;> field_simp <;> ring

/-- Counts are for geometric orbits (the members of each nest), with each
orbit assigned to exactly one nest. This arithmetic result does not assert
the per-nest dynamical bounds; those are the hypotheses encoded in `Bounds`. -/
def Bounds : CaseId → ℕ → ℕ → Prop
  | .c1 | .c2 | .c4 | .c10 => fun opposite saddle => opposite = 0 ∧ saddle = 0
  | .c3 | .c6 | .c7 => fun opposite saddle => opposite = 0 ∧ saddle ≤ 1
  | .c5 => fun opposite saddle => opposite = 0 ∧ saddle ≤ 2
  | .c9 => fun opposite saddle => opposite ≤ 1 ∧ saddle = 0
  | .c8 | .c11 | .c12 => fun opposite saddle => opposite ≤ 1 ∧ saddle ≤ 1

theorem bounds_total (i : CaseId) (a b : ℕ) (h : Bounds i a b) : a + b ≤ 2 := by
  cases i <;> simp [Bounds] at h <;> omega

/-- An equivalence to the sum records that the assignment to a nest is exhaustive
and disjoint, and that the objects counted are geometric orbits. -/
theorem geometric_orbit_count {O N₁ N₂ : Type*}
    [Fintype O] [Fintype N₁] [Fintype N₂] (split : O ≃ N₁ ⊕ N₂)
    (i : CaseId) (h : Bounds i (Fintype.card N₁) (Fintype.card N₂)) :
    Fintype.card O ≤ 2 := by
  rw [Fintype.card_congr split, Fintype.card_sum]
  exact bounds_total _ _ _ h

/-- The finite bounds can be represented directly by injections into finite
sets. Thus the gluing does not assume in advance that all orbits are finite. -/
def geometric_orbit_embedding {O N₁ N₂ : Type*} (split : O ≃ N₁ ⊕ N₂)
    (i : CaseId) (a b : ℕ) (h : Bounds i a b)
    (e₁ : N₁ ↪ Fin a) (e₂ : N₂ ↪ Fin b) : O ↪ Fin 2 := by
  let f : N₁ ⊕ N₂ ↪ Fin a ⊕ Fin b := Function.Embedding.sumMap e₁ e₂
  exact (split.toEmbedding.trans f).trans
    (finSumFinEquiv.toEmbedding.trans
      ⟨fun x => ⟨x.val, x.isLt.trans_le (bounds_total i a b h)⟩,
       fun _ _ hxy => Fin.ext (congrArg (fun z : Fin 2 => z.val) hxy)⟩)

/-- Full Section 7 gluing, conditional on the two-nest decomposition and each
case's analytic orbit bounds. For a dynamical instantiation `O` is the type
of geometric periodic orbits (images of nonconstant periodic trajectories). -/
theorem conditional_section7 {O N₁ N₂ : Type*} (split : O ≃ N₁ ⊕ N₂)
    (p : Parameters)
    (analyticBounds : ∀ i, Table p i →
      ∃ a b : ℕ, Bounds i a b ∧ Nonempty (N₁ ↪ Fin a) ∧ Nonempty (N₂ ↪ Fin b)) :
    Nonempty (O ↪ Fin 2) := by
  obtain ⟨i, hi⟩ := table_exhaustive p
  obtain ⟨a, b, hab, ⟨e₁⟩, ⟨e₂⟩⟩ := analyticBounds i hi
  exact ⟨geometric_orbit_embedding split i a b hab e₁ e₂⟩

end Perko.Section7
