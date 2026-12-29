import UniversalCompressible.Labels
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

namespace UC
noncomputable section
open Set Filter Topology
open scoped ContDiff

namespace Rows
open scoped NNReal
variable {x y : Pt} {u v : Fn} {r : ℝ}
/-! ## From the planar equations to the full row construction -/

def Assembly (u v : Fn) (f g : ℝ → ℝ) :=
  (∀ᶠ z in 𝓝 (0:Pt), Copied u v f z) ∧
  ∀ᶠ t in 𝓝 (0:ℝ), X u (t,0) = g t * f t ∧ X v (t,0) = g t ∧
    ContDiffAt ℝ ∞ (fun a => g a * f a) t ∧ ContDiffAt ℝ ∞ g t

def Constructed (u v : Fn) := ∃ (K : ℝ≥0) (f g : ℝ → ℝ), LipschitzWith K f ∧ Assembly u v f g

lemma on_axis (h : SmoothAt u (r,0)) : HasDerivAt (fun t => u (t,0)) (X u (r,0)) r :=
  (dx h).hasFDerivAt.comp_hasDerivAt r ((hasDerivAt_id' r).prodMk (hasDerivAt_const r 0))

lemma axisC : ContDiff ℝ ∞ (fun t : ℝ => (t,(0:ℝ))) := contDiff_id.prodMk contDiff_const

theorem construct (h : Patch u v) (b : Adapted u v) : Constructed u v := by
  obtain ⟨R,hr,H⟩ := Metric.mem_nhds_iff.mp (h.and b)
  obtain ⟨K,f,hf,e⟩ := extend_labels (u := u) (v := v) hr (fun _ ht => H ht)
  let g := fun t => X v (t,0)
  have ne : ∀ᶠ t in 𝓝 (0:ℝ), |t| < R/8 := by
    filter_upwards [Metric.ball_mem_nhds (0:ℝ) (show 0 < R/8 by positivity)] with t ht
    simpa [Metric.mem_ball] using ht
  have d : ∀ᶠ t in 𝓝 (0:ℝ), X u (t,0) = g t * f t := by
    filter_upwards [ne] with t ht
    have m : (t,0) ∈ Metric.ball (0:Pt) R := ball_iff.mpr
      ⟨by dsimp; linarith,by simpa using hr⟩
    rcases (H m).2 with a|a
    · simp [a.1,g,a.2.2.1]
    · have z := a.1
      rw [← e (show t ∈ labelSet v R from ⟨ht,z⟩)]
      unfold g atAxis ratio
      field_simp
  refine ⟨K,f,g,hf,copy_row (row_transport hr (fun _ ht => H ht) hf e),?_⟩
  have pa : ∀ᶠ t in 𝓝 (0:ℝ), PDE u v (t,0) :=
    (axisC.continuous.continuousAt (x := 0)).eventually h
  filter_upwards [d.eventually_nhds,pa] with t he hp
  have su : ContDiffAt ℝ ∞ (fun a => X u (a,0)) t := ContDiffAt.comp (f := fun a => (a,(0:ℝ))) (g := X u) t (sx hp.su) axisC.contDiffAt
  have sv : ContDiffAt ℝ ∞ g t := ContDiffAt.comp (f := fun a => (a,(0:ℝ))) (g := X v) t (sx hp.sv) axisC.contDiffAt
  exact ⟨he.self_of_nhds,rfl,su.congr_of_eventuallyEq (he.mono fun _ hx => hx.symm),sv⟩

/-- At a regular origin covered by this orientation the slope is smooth
on the label axis. -/
theorem regular_data {f g} (a : Assembly u v f g) (h : X v 0 ≠ 0) :
    ContDiffAt ℝ ∞ f 0 ∧ ∀ᶠ t in 𝓝 (0:ℝ), g t ≠ 0 := by
  have z := a.2.self_of_nhds
  have hz : g 0 ≠ 0 := by rw [← z.2.1]; exact h
  have ne := z.2.2.2.continuousAt.eventually_ne hz
  refine ⟨(z.2.2.1.div z.2.2.2 hz).congr_of_eventuallyEq ?_,ne⟩
  filter_upwards [ne] with t ht
  simp only [mul_div_cancel_left₀ _ ht]

lemma axis_integral {b : ℝ → ℝ}
    (h : ∀ᶠ t in 𝓝 (0:ℝ), SmoothAt u (t,0) ∧ X u (t,0) = b t ∧ ContinuousAt b t) :
    ∀ᶠ t in 𝓝 (0:ℝ), u (t,0) = u (0,0) + ∫ s in (0:ℝ)..t, b s := by
  obtain ⟨d,hd,H⟩ := Metric.mem_nhds_iff.mp h
  filter_upwards [Metric.ball_mem_nhds (0:ℝ) hd] with t ht
  have sub : uIcc (0:ℝ) t ⊆ Metric.ball (0:ℝ) d :=
    (convex_ball _ _).ordConnected.uIcc_subset (Metric.mem_ball_self hd) ht
  have co : ContinuousOn b (uIcc 0 t) := fun _ hs => (H (sub hs)).2.2.continuousWithinAt
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun y => u (y,0))
    (f' := b) (fun _ hs => (on_axis (H (sub hs)).1).congr_deriv (H (sub hs)).2.1)
    co.intervalIntegrable
  rw [e]; ring

theorem row_integral {f g} (h : Patch u v) (a : Assembly u v f g) :
    ∀ᶠ z in 𝓝 (0:Pt),
      u (row f z.1 z.2) = u (0,0) + ∫ s in (0:ℝ)..z.1, g s * f s ∧
      v (row f z.1 z.2) = v (0,0) + ∫ s in (0:ℝ)..z.1, g s := by
  have pa : ∀ᶠ t in 𝓝 (0:ℝ), PDE u v (t,0) :=
    (axisC.continuous.continuousAt (x := 0)).eventually h
  have A := axis_integral (u := u) (b := fun t => g t*f t)
    ((pa.and a.2).mono fun _ e => ⟨e.1.su,e.2.1,e.2.2.2.1.continuousAt⟩)
  have B := axis_integral (u := v) (b := g)
    ((pa.and a.2).mono fun _ e => ⟨e.1.sv,e.2.2.1,e.2.2.2.2.continuousAt⟩)
  have C : ContinuousAt Prod.fst (0:Pt) := continuousAt_fst
  filter_upwards [a.1,C.eventually (A.and B)] with z hz he
  exact ⟨hz.1.trans he.1,hz.2.trans he.2⟩

variable {K : ℝ≥0} {f : ℝ → ℝ}
/-- Every sufficiently close point has a unique label, and the label
can be required to satisfy any condition valid near (0,0). -/
theorem coverage (hf : LipschitzWith K f) {P : Pt → Prop}
    (h : ∀ᶠ z in 𝓝 (0:Pt), P z) :
    ∀ᶠ z in 𝓝 (0:Pt), ∃ t, P (t,z.2) ∧ row f t z.2 = z ∧
      ∀ b, row f b z.2 = z → b = t := by
  obtain ⟨d,hd,H⟩ := Metric.mem_nhds_iff.mp h
  let l := -d/2
  let r := d/2
  have l0 : l < 0 := by unfold l; linarith
  have r0 : 0 < r := half_pos hd
  have C (t : ℝ) : ContinuousAt (fun z : Pt => t+z.2*f t) 0 :=
    continuousAt_const.add (continuousAt_snd.mul continuousAt_const)
  have A : ∀ᶠ z : Pt in 𝓝 0, l + z.2*f l < z.1 :=
    (C l).eventually_lt continuousAt_fst (by simpa using l0)
  have B : ∀ᶠ z : Pt in 𝓝 0, z.1 < r + z.2*f r :=
    continuousAt_fst.eventually_lt (C r) (by simpa using r0)
  have S : ContinuousAt Prod.snd (0:Pt) := continuousAt_snd
  filter_upwards [A,B,S.eventually (thin_near K),Metric.ball_mem_nhds (0:Pt) hd]
    with z ha hb hs hz
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc (l0.le.trans r0.le)
    (f := fun t => t+z.2*f t) (continuous_id.add (continuous_const.mul hf.continuous)).continuousOn
    (show z.1 ∈ Icc (l+z.2*f l) (r+z.2*f r) from ⟨ha.le,hb.le⟩)
  have b : |t| < d := by
    unfold l r at ht
    rw [abs_lt]; constructor <;> linarith [ht.1,ht.2]
  refine ⟨t,H (ball_iff.mpr ⟨b,(ball_iff.mp hz).2⟩),Prod.ext he rfl,fun y hy => ?_⟩
  exact row_unique hf hs ((congrArg Prod.fst hy).trans he.symm)
end Rows

end
end UC
