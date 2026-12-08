import Perko.DPProgress

namespace Perko.NormalForms

open Set
noncomputable section

def formA (p b d e : ℝ) : Field :=
  fun z => (p*z.1+b*z.2,d*z.1+e*z.2+z.1*z.2)

def formB (p b d e : ℝ) : Field :=
  fun z => (p*z.1+b*z.2+z.2^2,d*z.1+e*z.2)

private theorem typeA_offDiag_pos {p b d e : ℝ} (hb : 0 < b) :
    ¬ForwardBounded (formA p b d e) := by
  let k := (|p|+1)/b
  have hk : 0 < k := div_pos (by positivity) hb
  have hbk : b*k=|p|+1 := by dsimp [k]; rw [mul_comm,div_mul_cancel₀ _ hb.ne']
  let C := d+e*k-k*p-b*k^2
  let M := 1+|C|/k
  have hM : 1 ≤ M := by dsimp [M]; linarith [div_nonneg (abs_nonneg C) hk.le]
  apply dp_wedge_excludes_forwardBounded (X:=formA p b d e) false (m:=M) (k:=k)
  · intro z hz hzy
    have hx : 1 ≤ z.1 := hM.trans hz
    have hv := mul_le_mul_of_nonneg_left (show k*z.1 ≤ z.2 from hzy) hb.le
    have hp := mul_le_mul_of_nonneg_right (neg_abs_le p) (zero_le_one.trans hx)
    change 1 ≤ p*z.1+b*z.2
    nlinarith only [hx,hv,hp,hbk,congrArg (fun u : ℝ => u*z.1) hbk]
  · intro z hz hzy
    change M ≤ z.1 at hz
    change k*z.1=z.2 at hzy
    have hC : |C|<k*z.1 := by
      rw [mul_comm k]
      apply (div_lt_iff₀ hk).mp
      exact (lt_add_of_pos_left _ zero_lt_one).trans_le hz
    have hx : 0 < z.1 := zero_lt_one.trans_le (hM.trans hz)
    have hp : 0 < z.1*(C+k*z.1) := mul_pos hx (by linarith [neg_abs_le C])
    change k*(p*z.1+b*z.2) < d*z.1+e*z.2+z.1*z.2
    rw [←hzy]
    dsimp [C] at hp
    nlinarith only [hp]

private theorem typeB_offDiag_pos {p b d e : ℝ} (hd : 0 < d) :
    ¬ForwardBounded (formB p b d e) := by
  let k := (|e|+1)/d
  have hdk : d*k=|e|+1 := by dsimp [k]; rw [mul_comm,div_mul_cancel₀ _ hd.ne']
  let C := p*k+b-k*(d*k+e)
  let M := |C|+1
  have hM : 1 ≤ M := by dsimp [M]; linarith [abs_nonneg C]
  apply dp_wedge_excludes_forwardBounded (X:=formB p b d e) true (m:=M) (k:=k)
  · intro z hz hzy
    have hx : 1 ≤ z.2 := hM.trans hz
    have hv := mul_le_mul_of_nonneg_left (show k*z.2 ≤ z.1 from hzy) hd.le
    have hp := mul_le_mul_of_nonneg_right (neg_abs_le e) (zero_le_one.trans hx)
    change 1 ≤ d*z.1+e*z.2
    nlinarith only [hx,hv,hp,congrArg (fun u : ℝ => u*z.2) hdk]
  · intro z hz hzy
    change M ≤ z.2 at hz
    change k*z.2=z.1 at hzy
    have hC : |C|<z.2 := (lt_add_of_pos_right _ zero_lt_one).trans_le hz
    have hx : 0 < z.2 := zero_lt_one.trans_le (hM.trans hz)
    have hp : 0 < z.2*(C+z.2) := mul_pos hx (by linarith [neg_abs_le C])
    change k*(d*z.1+e*z.2) < p*z.1+b*z.2+z.2^2
    rw [←hzy]
    dsimp [C] at hp
    nlinarith only [hp]

theorem typeA_offDiag_zero_of_forwardBounded {p b d e : ℝ}
    (hB : ForwardBounded (formA p b d e)) : b=0 := by
  rcases lt_trichotomy b 0 with hn|he|hp
  · have hR : ForwardBounded (formA p (-b) (-d) e) :=
      dp_forwardBounded_reflectY (X:=formA p b d e) (fun z => by
        apply Prod.ext <;> dsimp [formA] <;> ring) hB
    exact False.elim (typeA_offDiag_pos (neg_pos.mpr hn) hR)
  · exact he
  · exact False.elim (typeA_offDiag_pos hp hB)

theorem typeB_offDiag_zero_of_forwardBounded {p b d e : ℝ}
    (hB : ForwardBounded (formB p b d e)) : d=0 := by
  rcases lt_trichotomy d 0 with hn|he|hp
  · have hR : ForwardBounded (formB p (-b) (-d) e) :=
      dp_forwardBounded_reflectY (X:=formB p b d e) (fun z => by
        apply Prod.ext <;> dsimp [formB] <;> ring) hB
    exact False.elim (typeB_offDiag_pos (neg_pos.mpr hn) hR)
  · exact he
  · exact False.elim (typeB_offDiag_pos hp hB)

private theorem dp_positive_exp_no_upper_bound {f : ℝ → ℝ} {a : ℝ} (ha : 0 < a)
    (hf : 0 < f 0) (hexp : ∀ t≥0, f t=f 0*Real.exp (a*t)) :
    ¬∃ M, ∀ t≥0, f t ≤ M := by
  rintro ⟨M,hM⟩
  let t := (max 0 M / f 0+1)/a
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have h1 : max 0 M / f 0 < a*t := by
    dsimp [t]
    rw [mul_comm a,div_mul_cancel₀ _ ha.ne']
    linarith
  have h2 := (div_lt_iff₀ hf).mp h1
  have h3 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (a*t)) hf.le
  have hMt := hM t ht
  rw [hexp t ht] at hMt
  linarith only [le_max_right 0 M,h2,h3,hMt,hf]

private theorem dp_coord_upper {γ : ℝ → Plane} {M : ℝ}
    (hB : ∀ t≥0, ‖γ t‖≤M) (i : Bool) :
    ∀ t≥0, (if i then (γ t).2 else (γ t).1) ≤ M := by
  intro t ht
  cases i
  · have h := norm_fst_le (γ t)
    rw [Real.norm_eq_abs] at h
    exact (le_abs_self _).trans (h.trans (hB t ht))
  · have h := norm_snd_le (γ t)
    rw [Real.norm_eq_abs] at h
    exact (le_abs_self _).trans (h.trans (hB t ht))

/-- Full necessity in the Type A chart, with no normalization of d. -/
theorem typeA_necessary_guards_of_forwardBounded {p b d e : ℝ}
    (hB : ForwardBounded (formA p b d e)) : b=0 ∧ p < 0 ∧ e ≤ 0 := by
  have hb := typeA_offDiag_zero_of_forwardBounded hB
  subst b
  have lift {u v : ℝ} {γ : ℝ → Plane} (H : ForwardFrom (formA p 0 d e) (u,v) γ) :
      (∀ t≥0, (γ t).1=u*Real.exp (p*t)) ∧
      ∀ t>0, HasDerivAt (fun t => (γ t).2) (d*(γ t).1+e*(γ t).2+(γ t).1*(γ t).2) t := by
    have hC : ContinuousOn γ (Ici 0) := fun t ht => (H.2 t ht).continuousWithinAt
    have hD (t : ℝ) (ht : 0 < t) : HasDerivAt γ (formA p 0 d e (γ t)) t :=
      (H.2 t ht.le).hasDerivAt (Ici_mem_nhds ht)
    have hP (t : ℝ) (ht : 0 < t) : HasDerivAt (fun s => (γ s).1) (p*(γ t).1) t := by
      have h : HasDerivAt (fun s => (γ s).1) (p*(γ t).1+0*(γ t).2) t := (hD t ht).fst
      simpa only [zero_mul,add_zero] using h
    have h₀ : (γ 0).1=u := congrArg Prod.fst H.1
    exact ⟨fun t ht => by simpa only [h₀] using dp_scalar_forward_exp hC.fst hP t ht,
      fun t ht => (hD t ht).snd⟩
  refine ⟨rfl,?_,?_⟩
  · by_contra! hp
    rcases hp.eq_or_lt with hEq|hLt
    · have hp0 : p=0 := hEq.symm
      let u := |e|+1
      let a := e+u
      have ha : 0 < a := by dsimp [a,u]; linarith [neg_abs_le e]
      let v := 1-d*u/a
      obtain ⟨⟨γ,hγ⟩,hAll⟩ := hB (u,v)
      obtain ⟨R,hR⟩ := hAll γ hγ
      obtain ⟨hx,hy⟩ := lift hγ
      have hxc (t : ℝ) (ht : 0 ≤ t) : (γ t).1=u := by simpa [hp0] using hx t ht
      let f (t : ℝ) := (γ t).2+d*u/a
      have h0 : f 0=1 := by
        have ho : (γ 0).2=v := congrArg Prod.snd hγ.1
        dsimp [f]
        rw [ho]
        dsimp [v]
        linarith
      have hC : ContinuousOn γ (Ici 0) := fun t ht => (hγ.2 t ht).continuousWithinAt
      have hD (t : ℝ) (ht : 0 < t) : HasDerivAt f (a*f t) t := by
        have h := (hy t ht).add_const (d*u/a)
        rw [hxc t ht.le] at h
        convert h using 1
        dsimp [a,f]
        have he : (e+u)*(d*u/a)=d*u := by
          change a*(d*u/a)=d*u
          rw [mul_comm,div_mul_cancel₀ _ ha.ne']
        linear_combination he
      exact dp_positive_exp_no_upper_bound ha (by change 0 < f 0; rw [h0]; exact zero_lt_one)
        (dp_scalar_forward_exp (hC.snd.add continuousOn_const) hD)
        ⟨R+d*u/a,fun t ht => add_le_add_left (dp_coord_upper hR true t ht) _⟩
    · obtain ⟨⟨γ,hγ⟩,hAll⟩ := hB (1,0)
      obtain ⟨R,hR⟩ := hAll γ hγ
      have he : (γ 0).1=1 := congrArg Prod.fst hγ.1
      exact dp_positive_exp_no_upper_bound hLt (by rw [he]; exact zero_lt_one)
        (fun t ht => by rw [he]; exact (lift hγ).1 t ht)
        ⟨R,dp_coord_upper hR false⟩
  · by_contra! he
    obtain ⟨⟨γ,hγ⟩,hAll⟩ := hB (0,1)
    obtain ⟨R,hR⟩ := hAll γ hγ
    obtain ⟨hx,hy⟩ := lift hγ
    have hD (t : ℝ) (ht : 0 < t) : HasDerivAt (fun s => (γ s).2) (e*(γ t).2) t := by
      have h := hy t ht
      rw [hx t ht.le] at h
      simpa using h
    have hc : ContinuousOn γ (Ici 0) := fun t ht => (hγ.2 t ht).continuousWithinAt
    have h0 : (γ 0).2=1 := congrArg Prod.snd hγ.1
    exact dp_positive_exp_no_upper_bound he (by rw [h0]; exact zero_lt_one)
      (dp_scalar_forward_exp hc.snd hD) ⟨R,dp_coord_upper hR true⟩

/-- Full necessity in the Type B chart, with no normalization of b. -/
theorem typeB_necessary_guards_of_forwardBounded {p b d e : ℝ}
    (hB : ForwardBounded (formB p b d e)) : d=0 ∧ p ≤ 0 ∧ e ≤ 0 ∧ p+e < 0 := by
  have hd := typeB_offDiag_zero_of_forwardBounded hB
  subst d
  have lift {u v : ℝ} {γ : ℝ → Plane} (H : ForwardFrom (formB p b 0 e) (u,v) γ) :
      (∀ t≥0, (γ t).2=v*Real.exp (e*t)) ∧
      ∀ t>0, HasDerivAt (fun t => (γ t).1) (p*(γ t).1+b*(γ t).2+(γ t).2^2) t := by
    have hC : ContinuousOn γ (Ici 0) := fun t ht => (H.2 t ht).continuousWithinAt
    have hD (t : ℝ) (ht : 0 < t) : HasDerivAt γ (formB p b 0 e (γ t)) t :=
      (H.2 t ht.le).hasDerivAt (Ici_mem_nhds ht)
    have hP (t : ℝ) (ht : 0 < t) : HasDerivAt (fun s => (γ s).2) (e*(γ t).2) t := by
      have h : HasDerivAt (fun s => (γ s).2) (0*(γ t).1+e*(γ t).2) t := (hD t ht).snd
      simpa only [zero_mul,zero_add] using h
    have h₀ : (γ 0).2=v := congrArg Prod.snd H.1
    exact ⟨fun t ht => by simpa only [h₀] using dp_scalar_forward_exp hC.snd hP t ht,
      fun t ht => (hD t ht).fst⟩
  have hp : p ≤ 0 := by
    by_contra! hp
    obtain ⟨⟨γ,hγ⟩,hAll⟩ := hB (1,0)
    obtain ⟨R,hR⟩ := hAll γ hγ
    obtain ⟨hy,hx⟩ := lift hγ
    have hD (t : ℝ) (ht : 0 < t) : HasDerivAt (fun s => (γ s).1) (p*(γ t).1) t := by
      have h := hx t ht
      rw [hy t ht.le] at h
      simpa using h
    have hc : ContinuousOn γ (Ici 0) := fun t ht => (hγ.2 t ht).continuousWithinAt
    have h0 : (γ 0).1=1 := congrArg Prod.fst hγ.1
    exact dp_positive_exp_no_upper_bound hp (by rw [h0]; exact zero_lt_one)
      (dp_scalar_forward_exp hc.fst hD) ⟨R,dp_coord_upper hR false⟩
  have he : e ≤ 0 := by
    by_contra! he
    obtain ⟨⟨γ,hγ⟩,hAll⟩ := hB (0,1)
    obtain ⟨R,hR⟩ := hAll γ hγ
    have h0 : (γ 0).2=1 := congrArg Prod.snd hγ.1
    exact dp_positive_exp_no_upper_bound he (by rw [h0]; exact zero_lt_one)
      (fun t ht => by rw [h0]; exact (lift hγ).1 t ht)
      ⟨R,dp_coord_upper hR true⟩
  refine ⟨rfl,hp,he,?_⟩
  by_contra! heq
  have hp0 : p=0 := by linarith
  have he0 : e=0 := by linarith
  let v := |b|+1
  obtain ⟨⟨γ,hγ⟩,hAll⟩ := hB (0,v)
  obtain ⟨R,hR⟩ := hAll γ hγ
  obtain ⟨hy,hx⟩ := lift hγ
  have hk : 0 < b*v+v^2 := by
    have h := mul_pos (show 0 < v by dsimp [v]; positivity)
      (show 0 < b+v by dsimp [v]; linarith [neg_abs_le b])
    nlinarith only [h]
  have hD (t : ℝ) (ht : 0 < t) : HasDerivAt (fun s => (γ s).1) (b*v+v^2) t := by
    have h := hx t ht
    rw [hy t ht.le,hp0,he0] at h
    simpa using h
  have hc : ContinuousOn γ (Ici 0) := fun t ht => (hγ.2 t ht).continuousWithinAt
  exact dp_no_bounded_linear_growth hc hD hk (fun _ _ => le_rfl) ⟨R,hR⟩

end
end Perko.NormalForms
