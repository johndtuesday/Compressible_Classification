import UniversalCompressible.Construction

namespace UC
noncomputable section
open Set Filter Topology
open scoped ContDiff

namespace Rows
open scoped NNReal
variable {x y : Pt} {u v : Fn} {r : ℝ}
/-! ## Converse and Theorem 6.5 -/

/-- Pull zero first variation back through a map with a Lipschitz
inverse on its image. We never differentiate the row slope. -/
lemma recover_zero {F φ : ℝ → ℝ} {t d : ℝ} (c : Continuous φ)
    (b : ∀ x y, |x-y| ≤ 2 * |φ x-φ y|) (h : HasDerivAt F d (φ t))
    (e : HasDerivAt (F ∘ φ) 0 t) : d = 0 := by
  by_contra hn
  have p := abs_pos.mpr hn
  have A := (hasDerivAt_iff_isLittleO_nhds_zero.mp h).bound (half_pos p)
  have B := (hasDerivAt_iff_isLittleO_nhds_zero.mp e).bound (show 0 < |d|/8 by positivity)
  have ct : Tendsto (fun s => φ (t+s)-φ t) (𝓝 (0:ℝ)) (𝓝 0) :=
    (show Continuous (fun s => φ (t+s)-φ t) from
      (c.comp (continuous_const.add continuous_id)).sub continuous_const).tendsto' _ _ (by simp)
  have near : ∀ᶠ s in 𝓝[≠] (0:ℝ), s ≠ 0 := self_mem_nhdsWithin
  obtain ⟨s,hs,a,g⟩ := (near.and (((ct.eventually A).and B).filter_mono nhdsWithin_le_nhds)).exists
  simp only [ 
    Function.comp_apply,smul_eq_mul,mul_zero,sub_zero,Real.norm_eq_abs] at a g
  rw [show φ t + (φ (t+s) - φ t) = φ (t+s) by ring] at a
  have l := b (t+s) t
  rw [add_sub_cancel_left] at l
  have r := abs_sub (F (φ (t+s))-F (φ t)) (F (φ (t+s))-F (φ t)-(φ (t+s)-φ t)*d)
  rw [sub_sub_cancel,abs_mul] at r
  linarith [mul_le_mul_of_nonneg_left l p.le,mul_pos p (abs_pos.mpr hs)]

variable {K : ℝ≥0} {f g : ℝ → ℝ} {t s : ℝ}
def AssembledSmooth (u v : Fn) := ∀ᶠ z in 𝓝 (0:Pt), SmoothAt u z ∧ SmoothAt v z

lemma vertical {z : Pt} (sm : SmoothAt u (row f z.1 z.2))
    (cp : ∀ᶠ q in 𝓝 z, u (row f q.1 q.2) = u (q.1,0)) :
    f z.1 * X u (row f z.1 z.2) + Y u (row f z.1 z.2) = 0 := by
  have h : ContinuousAt (fun y => (z.1,y)) z.2 := continuousAt_const.prodMk continuousAt_id
  have eq : u ∘ row f z.1 =ᶠ[𝓝 z.2] fun _ => u (z.1,0) := h.eventually cp
  have e := ((dx sm).hasFDerivAt.comp_hasDerivAt z.2 (row_deriv f)).unique
    ((hasDerivAt_const _ _).congr_of_eventuallyEq eq)
  rw [dir] at e
  simpa using e

lemma horizontal_row {z : Pt} (hf : LipschitzWith K f) (hs : Thin K z.2)
    (a : SmoothAt u (z.1,0)) (b : SmoothAt v (z.1,0))
    (c : SmoothAt u (row f z.1 z.2)) (d : SmoothAt v (row f z.1 z.2))
    (axis : X u (z.1,0) = g z.1 * f z.1) (ax : X v (z.1,0) = g z.1)
    (cp : ∀ᶠ q in 𝓝 z, Copied u v f q) :
    X u (row f z.1 z.2) - f z.1 * X v (row f z.1 z.2) = 0 := by
  let φ := fun t => t + z.2*f t
  let U := fun x => u (x,z.2) - f z.1 * v (x,z.2)
  have h : ContinuousAt (fun y => (y,z.2)) z.1 := continuousAt_id.prodMk continuousAt_const
  have eq : U ∘ φ =ᶠ[𝓝 z.1] fun t => u (t,0) - f z.1 * v (t,0) := by
    filter_upwards [h.eventually cp] with t ht
    change u (row f t z.2) - f z.1 * v (row f t z.2) = _
    rw [ht.1,ht.2]
  have D : HasDerivAt (fun t => (t,z.2)) ((1,0):Pt) (φ z.1) :=
    (hasDerivAt_id' (φ z.1)).prodMk (hasDerivAt_const (φ z.1) z.2)
  apply recover_zero (F := U) (φ := φ) (t := z.1)
    (continuous_id.add (continuous_const.mul hf.continuous)) (lower_bound hf hs)
  · exact ((dx c).hasFDerivAt.comp_hasDerivAt (f := fun t => (t,z.2)) (φ z.1) D).sub
      (((dx d).hasFDerivAt.comp_hasDerivAt (f := fun t => (t,z.2)) (φ z.1) D).const_mul _)
  · exact (((on_axis a).sub ((on_axis b).const_mul _)).congr_deriv
      (by rw [axis,ax]; ring)).congr_of_eventuallyEq eq

theorem assembled (h : AssembledSmooth u v) (hf : LipschitzWith K f)
    (a : Assembly u v f g) : Patch u v := by
  have P : ∀ᶠ z in 𝓝 (0:Pt), PDE u v (row f z.1 z.2) := by
    have C : Continuous (fun z : Pt => row f z.1 z.2) :=
      (continuous_fst.add (continuous_snd.mul (hf.continuous.comp continuous_fst))).prodMk continuous_snd
    have ct : Tendsto (fun z : Pt => row f z.1 z.2) (𝓝 0) (𝓝 0) :=
      C.tendsto' _ _ (by simp [row])
    have ax : ContinuousAt (fun z : Pt => (z.1,(0:ℝ))) 0 := continuousAt_fst.prodMk continuousAt_const
    have fst : ContinuousAt Prod.fst (0:Pt) := continuousAt_fst
    have snd : ContinuousAt Prod.snd (0:Pt) := continuousAt_snd
    filter_upwards [ct.eventually h,ax.eventually h,fst.eventually a.2,
      a.1.eventually_nhds,snd.eventually (thin_near K)] with z sm hz hd cp hs
    have A := vertical (z := z) (f := f) sm.1 (cp.mono fun _ he => he.1)
    have B := vertical (z := z) (f := f) sm.2 (cp.mono fun _ he => he.2)
    have E := horizontal_row hf hs hz.1 hz.2 sm.1 sm.2 hd.1 hd.2.1 cp
    refine ⟨sm.1,sm.2,?_,?_⟩
    · linear_combination E+B
    · linear_combination X u (row f z.1 z.2)*B-X v (row f z.1 z.2)*A
  filter_upwards [coverage hf P] with z hz
  obtain ⟨t,ht,he,_⟩ := hz
  rw [← he]; exact ht

/-- Local Cartesian coordinates are centred at the chosen entry site.
The disjunction implements a possible interchange of axes. The smoothness
qualification concerns the assembled slope, not the auxiliary f. -/
theorem theorem6_5 (h : AssembledSmooth u v) :
    Patch u v ↔ Constructed u v ∨ Constructed (flip v) (flip u) := by
  constructor
  · intro e
    rcases select_axes e with b|⟨p,b⟩
    · exact Or.inl (construct e b)
    · exact Or.inr (construct p b)
  · rintro (⟨K,f,g,hf,a⟩|⟨K,f,g,hf,a⟩)
    · exact assembled h hf a
    have ct : ContinuousAt Prod.swap (0:Pt) := continuous_swap.continuousAt
    have sw : AssembledSmooth (flip v) (flip u) := by
      filter_upwards [ct.eventually h] with z hz
      have e := (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ).contDiff (n := ∞)
      exact ⟨hz.2.comp _ e.contDiffAt,hz.1.comp _ e.contDiffAt⟩
    filter_upwards [ct.eventually (assembled sw hf a)] with z hz
    exact hz.flip

/-- Proposition 6.4 in the chart with nonzero second component of the
horizontal derivative. -/
theorem theorem6_4 (h : Patch u v) (a : X v 0 ≠ 0) (b : Adapted u v) :
    ∃ (f g : ℝ → ℝ), Assembly u v f g ∧ ContDiffAt ℝ ∞ f 0 ∧ ∀ᶠ t in 𝓝 (0:ℝ), g t ≠ 0 := by
  obtain ⟨_,f,g,_,e⟩ := construct h b
  exact ⟨f,g,e,regular_data e a⟩
end Rows

end
end UC
