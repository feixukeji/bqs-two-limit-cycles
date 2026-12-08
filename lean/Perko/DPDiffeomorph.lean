import Perko.Dynamics

namespace Perko
open Set
open scoped ContDiff

/-- A global C¹ diffeomorphism transfers forward boundedness along the
ordinary field pushforward. A bounded trajectory has bounded image because
a continuous map sends its containing compact ball to a compact set. -/
theorem forwardBounded_of_smooth_pushforward {X Y : Field} {f g : Plane → Plane}
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (hg_f : Function.LeftInverse g f) (hf_g : Function.RightInverse g f)
    (hEq : ∀ z, fderiv ℝ f z (X z)=Y (f z)) (hB : ForwardBounded X) :
    ForwardBounded Y := by
  have hfD (z : Plane) : HasFDerivAt f (fderiv ℝ f z) z :=
    (hf.differentiable (by decide) z).hasFDerivAt
  have hgD (z : Plane) : HasFDerivAt g (fderiv ℝ g z) z :=
    (hg.differentiable (by decide) z).hasFDerivAt
  have hEq' (w : Plane) : fderiv ℝ g w (Y w)=X (g w) := by
    let z := g w
    have he : f z=w := hf_g w
    rw [← he,← hEq,hg_f]
    have hcomp := (hgD (f z)).comp z (hfD z)
    have hid : g ∘ f = id := funext hg_f
    rw [hid] at hcomp
    have H := hcomp.unique (hasFDerivAt_id z)
    exact DFunLike.congr_fun H (X z)
  intro w
  obtain ⟨⟨γ,hγ⟩,hbound⟩ := hB (g w)
  refine ⟨⟨f ∘ γ,?_⟩,?_⟩
  · refine ⟨?_,?_⟩
    · change f (γ 0)=w
      rw [hγ.1,hf_g]
    · intro t ht
      have h := (hfD (γ t)).comp_hasDerivWithinAt t (hγ.2 t ht)
      rwa [hEq] at h
  · intro δ hδ
    let ξ := g ∘ δ
    have hξ : ForwardFrom X (g w) ξ := by
      refine ⟨?_,?_⟩
      · change g (δ 0)=g w
        rw [hδ.1]
      · intro t ht
        have h := (hgD (δ t)).comp_hasDerivWithinAt t (hδ.2 t ht)
        rwa [hEq'] at h
    obtain ⟨R,hR⟩ := hbound ξ hξ
    have hc : IsCompact (f '' Metric.closedBall (0:Plane) R) :=
      (isCompact_closedBall _ _).image hf.continuous
    obtain ⟨B,hB⟩ := hc.isBounded.exists_norm_le
    refine ⟨B,?_⟩
    intro t ht
    apply hB (δ t)
    refine ⟨ξ t,?_,hf_g (δ t)⟩
    simpa [Metric.mem_closedBall,dist_zero_right] using hR t ht

/-- Map the rightward curved strip to a leftward straight strip. -/
noncomputable def rayChartMap (w : ℝ → ℝ) (z : Plane) : Plane := (-z.1,z.2/w z.1)

def rayChartInverse (w : ℝ → ℝ) (p : Plane) : Plane :=
  (-p.1,p.2*w (-p.1))

noncomputable def rayChartField (X : Field) (w dw : ℝ → ℝ) (p : Plane) : Plane :=
  let z := rayChartInverse w p
  (-(X z).1, ((X z).2-p.2*dw (-p.1)*(X z).1)/w (-p.1))

theorem contDiff_rayChartMap {w : ℝ → ℝ} (hw : ContDiff ℝ 1 w)
    (hpos : ∀ x, 0 < w x) : ContDiff ℝ 1 (rayChartMap w) :=
  contDiff_fst.neg.prodMk (contDiff_snd.div (hw.comp contDiff_fst)
    (fun z => (hpos z.1).ne'))

theorem contDiff_rayChartInverse {w : ℝ → ℝ} (hw : ContDiff ℝ 1 w) :
    ContDiff ℝ 1 (rayChartInverse w) := by
  unfold rayChartInverse
  fun_prop

theorem rayChart_leftInverse {w : ℝ → ℝ} (hpos : ∀ x, 0 < w x) :
    Function.LeftInverse (rayChartInverse w) (rayChartMap w) := by
  intro z
  apply Prod.ext <;> simp [rayChartInverse,rayChartMap,(hpos z.1).ne']

theorem rayChart_rightInverse {w : ℝ → ℝ} (hpos : ∀ x, 0 < w x) :
    Function.RightInverse (rayChartInverse w) (rayChartMap w) := by
  intro p
  apply Prod.ext <;> simp [rayChartInverse,rayChartMap,(hpos (-p.1)).ne']

theorem contDiff_rayChartField {X : Field} {w dw : ℝ → ℝ}
    (hX : ContDiff ℝ 1 X) (hw : ContDiff ℝ 1 w) (hdw : ContDiff ℝ 1 dw)
    (hpos : ∀ x, 0 < w x) :
    ContDiff ℝ 1 (rayChartField X w dw) := by
  have hZ := contDiff_rayChartInverse hw
  have hQ := hX.comp hZ
  have hw' := hw.comp (contDiff_fst.neg : ContDiff ℝ 1 (fun p : Plane => -p.1))
  have hdw' := hdw.comp (contDiff_fst.neg : ContDiff ℝ 1 (fun p : Plane => -p.1))
  exact hQ.fst.neg.prodMk
    ((hQ.snd.sub ((contDiff_snd.mul hdw').mul hQ.fst)).div hw'
      (fun p => (hpos (-p.1)).ne'))

theorem rayChart_pushforward {X : Field} {w dw : ℝ → ℝ}
    (hw : ContDiff ℝ 1 w) (hwd : ∀ x, HasDerivAt w (dw x) x)
    (hpos : ∀ x, 0 < w x) (z : Plane) :
    fderiv ℝ (rayChartMap w) z (X z)=rayChartField X w dw (rayChartMap w z) := by
  let γ := fun t : ℝ => z+t • X z
  have hγ : HasDerivAt γ (X z) 0 := by
    simpa [γ] using ((hasDerivAt_id (0:ℝ)).smul_const (X z)).const_add z
  have hγ0 : γ 0=z := by simp [γ]
  have hx : HasDerivAt (fun t => (γ t).1) (X z).1 0 := by
    simpa using hγ.hasFDerivAt.fst.hasDerivAt
  have hy : HasDerivAt (fun t => (γ t).2) (X z).2 0 := by
    simpa using hγ.hasFDerivAt.snd.hasDerivAt
  have hwγ : HasDerivAt (fun t => w (γ t).1) (dw z.1*(X z).1) 0 :=
    HasDerivAt.comp_of_eq (h := fun t => (γ t).1) 0 (hwd z.1) hx
      (by rw [hγ0])
  have hden : w (γ 0).1 ≠ 0 := (hpos _).ne'
  have hcalc := hx.neg.prodMk (hy.div hwγ hden)
  have hchain := ((contDiff_rayChartMap hw hpos).differentiable
    (by decide) (γ 0)).hasFDerivAt.comp_hasDerivAt 0 hγ
  rw [hγ0] at hchain hcalc
  have he := hchain.unique hcalc
  rw [he]
  rw [rayChartField, rayChart_leftInverse hpos z]
  apply Prod.ext
  · rfl
  · simp only [rayChartMap,neg_neg]
    field_simp [(hpos z.1).ne']

theorem forwardBounded_rayChartField {X : Field} {w dw : ℝ → ℝ}
    (hX : ForwardBounded X) (hw : ContDiff ℝ 1 w)
    (hwd : ∀ x, HasDerivAt w (dw x) x) (hpos : ∀ x, 0 < w x) :
    ForwardBounded (rayChartField X w dw) :=
  forwardBounded_of_smooth_pushforward (contDiff_rayChartMap hw hpos)
    (contDiff_rayChartInverse hw) (rayChart_leftInverse hpos) (rayChart_rightInverse hpos)
    (rayChart_pushforward hw hwd hpos) hX

end Perko
