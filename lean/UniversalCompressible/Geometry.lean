import UniversalCompressible.Isotropic

/-! # Unit fields and the dyad equation (§6.5)
We keep Cartesian coordinates for differentiation and rotate only the
algebraic calculation at a fixed point. No derivative of an arbitrarily
chosen pointwise orthonormal completion occurs.
-/
namespace UC
noncomputable section
open Set Filter Topology
open scoped ContDiff

abbrev D (u : Field) := fderiv ℝ u
def tr (A : EndV) := ∑ i, A (basisVector i) i
def grad (f : V → ℝ) (x : V) : V := fun i => partialD i f x

lemma expand (A : EndV) (v : V) : ∑ i, v i • A (basisVector i) = A v := by
  simpa only [map_sum, map_smul] using congrArg A (basis_expansion v)

lemma grad_dir (f : V → ℝ) (x v : V) : v ⬝ᵥ grad f x = fderiv ℝ f x v := by
  simpa only [map_sum, map_smul, smul_eq_mul] using congrArg (fderiv ℝ f x) (basis_expansion v)

lemma dot_self_zero {v : V} (h : v ⬝ᵥ v = 0) : v = 0 := by
  funext i
  exact mul_self_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg
    (fun j _ => mul_self_nonneg (v j))).mp h i (Finset.mem_univ _))

lemma dot_ext {v w : V} (h : ∀ t, t ⬝ᵥ v = t ⬝ᵥ w) : v = w := by
  apply sub_eq_zero.mp
  apply dot_self_zero
  rw [dotProduct_sub, h, sub_self]

lemma diff {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : V → E} {x}
    (h : Sm f x) : DifferentiableAt ℝ f x := h.differentiableAt (by simp)

lemma smoothD {f : Field} {x} (h : Sm f x) : Sm (D f) x :=
  h.fderiv_right (m := ∞) (by simp)

lemma sm_dot {u v : Field} {x} (hu : Sm u x) (hv : Sm v x) :
    Sm (fun y => u y ⬝ᵥ v y) x :=
  ContDiffAt.sum fun i _ => (contDiffAt_pi.mp hu i).mul (contDiffAt_pi.mp hv i)

lemma dcoord {u : Field} {x} (h : Sm u x) (w : V) (i : I) :
    fderiv ℝ (fun y => u y i) x w = D u x w i :=
  congrArg (fun L : V →L[ℝ] ℝ => L w) (((ContinuousLinearMap.proj i :
    V →L[ℝ] ℝ).hasFDerivAt.comp x (diff h).hasFDerivAt).fderiv)

lemma d_dot {u v : Field} {x} (hu : Sm u x) (hv : Sm v x) (t : V) :
    fderiv ℝ (fun y => u y ⬝ᵥ v y) x t = u x ⬝ᵥ D v x t + v x ⬝ᵥ D u x t := by
  have a i := diff (contDiffAt_pi.mp hu i)
  have b i := diff (contDiffAt_pi.mp hv i)
  unfold dotProduct
  rw [fderiv_sum (fun i _ => (a i).mul (b i)), ContinuousLinearMap.sum_apply,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [fderiv_mul (a i) (b i)]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    dcoord hu, dcoord hv, smul_eq_mul]

lemma orthD {u v : Field} {x} {a : ℝ} (hu : Sm u x) (hv : Sm v x)
    (h : ∀ᶠ y in 𝓝 x, u y ⬝ᵥ v y = a) (t : V) :
    u x ⬝ᵥ D v x t + v x ⬝ᵥ D u x t = 0 := by
  rw [← d_dot hu hv, (EventuallyEq.fderiv_eq (𝕜 := ℝ)
    (show (fun y => u y ⬝ᵥ v y) =ᶠ[𝓝 x] fun _ => a from h))]
  simp

def UnitField (p : V) (u : Field) := ∀ᶠ x in 𝓝 p, Sm u x ∧ u x ⬝ᵥ u x = 1

lemma UnitField.sm {p u} (h : UnitField p u) : Sm u p := h.self_of_nhds.1
lemma UnitField.unit {p u} (h : UnitField p u) : u p ⬝ᵥ u p = 1 := h.self_of_nhds.2
lemma UnitField.perp {p u} (h : UnitField p u) (t : V) : u p ⬝ᵥ D u p t = 0 := by
  have he := orthD h.sm h.sm (a := 1) (h.mono fun _ e => e.2) t
  linarith

/-- Orthonormal coordinates including the resolution of the identity. -/
structure ON (u v w : V) : Prop where
  uu : u ⬝ᵥ u = 1
  vv : v ⬝ᵥ v = 1
  ww : w ⬝ᵥ w = 1
  uv : u ⬝ᵥ v = 0
  uw : u ⬝ᵥ w = 0
  vw : v ⬝ᵥ w = 0
  resolve : ∀ z : V, z = (u ⬝ᵥ z) • u + (v ⬝ᵥ z) • v + (w ⬝ᵥ z) • w

namespace ON
variable {u v w : V} (h : ON u v w)
include h
lemma vu : v ⬝ᵥ u = 0 := (dotProduct_comm _ _).trans h.uv
lemma wu : w ⬝ᵥ u = 0 := (dotProduct_comm _ _).trans h.uw
lemma wv : w ⬝ᵥ v = 0 := (dotProduct_comm _ _).trans h.vw
lemma rot : ON v w u := by
  refine ⟨h.vv,h.ww,h.uu,h.vw,h.vu,h.wu,fun z => (h.resolve z).trans ?_⟩
  abel
lemma swap : ON v u w := by
  refine ⟨h.vv,h.uu,h.ww,h.vu,h.vw,h.uw,fun z => (h.resolve z).trans ?_⟩
  abel
lemma axes {A : EndV} (a : A u = 0) (b : A v = 0) (c : A w = 0) : A = 0 := by
  ext z
  rw [h.resolve z]
  simp [a,b,c]
lemma trace (A : EndV) : tr A = u ⬝ᵥ A u + v ⬝ᵥ A v + w ⬝ᵥ A w := by
  unfold tr dotProduct
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [h.resolve (basisVector i)]
  simp [basisVector, dotProduct_single, Pi.add_apply]
end ON

/-- Product-rule divergence of u ⊗ v. -/
def dy (u v : Field) (x : V) := D u x (v x) + tr (D v x) • u x
def Straight (u : Field) (x : V) := D u x (u x) = 0 ∧ tr (D u x) = 0

theorem dyad_iff {x u} (hu : UnitField x u) : dy u u x = 0 ↔ Straight u x := by
  unfold dy Straight
  constructor
  · intro h
    have e := congrArg (fun t => u x ⬝ᵥ t) h
    simp only [dotProduct_add, hu.perp, dotProduct_smul, hu.unit, smul_eq_mul,
      mul_one, zero_add, dotProduct_zero] at e
    exact ⟨by simpa [e] using h, e⟩
  · rintro ⟨a,b⟩
    simp [a,b]

/-- Differentiate the zero acceleration and take the trace.
The convective term is the directional derivative of zero divergence. -/
theorem trace_square {x u} (hu : UnitField x u)
    (hs : ∀ᶠ y in 𝓝 x, Straight u y) : tr ((D u x).comp (D u x)) = 0 := by
  let A := D u x
  have ha := diff (smoothD hu.sm)
  have sym := hu.sm.isSymmSndFDerivAt (by
    simp only [minSmoothness_of_isRCLikeNormedField]
    exact WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ from le_top))
  have dz (v : V) : A (A v) + fderiv ℝ (D u) x (u x) v = 0 := by
    have e : (fun y => D u y (u y)) =ᶠ[𝓝 x] fun _ => (0 : V) := hs.mono fun _ h => h.1
    have h := congrArg (fun L : EndV => L v) (e.fderiv_eq (𝕜 := ℝ))
    rw [fderiv_clm_apply ha (diff hu.sm)] at h
    change A (A v) + fderiv ℝ (D u) x v (u x) = _ at h
    rw [← sym v (u x)]
    simpa using h
  let B (i : I) (y : V) := D u y (basisVector i)
  have hb (i) : Sm (B i) x := (smoothD hu.sm).clm_apply contDiffAt_const
  have e : (fun y => ∑ i, B i y i) =ᶠ[𝓝 x] fun _ => (0 : ℝ) := hs.mono fun _ h => h.2
  have z := congrArg (fun L : V →L[ℝ] ℝ => L (u x)) (e.fderiv_eq (𝕜 := ℝ))
  simp only [fderiv_sum (fun i _ => diff (contDiffAt_pi.mp (hb i) i)),
    ContinuousLinearMap.sum_apply, fderiv_const_apply, ContinuousLinearMap.zero_apply] at z
  unfold tr
  rw [← neg_zero, ← z, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [dcoord (hb i)]
  unfold B D
  rw [fderiv_clm_apply ha (differentiableAt_const _)]
  simpa using congrFun (eq_neg_of_add_eq_zero_left (dz (basisVector i))) i
end
end UC
