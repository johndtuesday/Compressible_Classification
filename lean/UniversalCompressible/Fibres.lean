import UniversalCompressible.Classification
import Mathlib.Analysis.ODE.Gronwall

namespace UC
noncomputable section
open Set Filter Topology
open scoped ContDiff

/-! # Straight fibres and a horizontal cut through p (§6.6.1)
The vertical coordinate is any Cartesian coordinate transverse to the
fibres at p. Here it is numbered 2. Scaling to vertical speed one
retains the two differential conditions.
-/
variable {x p : V} {u W : Field}

def rise (u : Field) (x : V) := (u x 2)⁻¹ • u x
def Transversal (p : V) (u : Field) := UnitField p u ∧ u p 2 ≠ 0
lemma Transversal.near (h : Transversal p u) : ∀ᶠ x in 𝓝 p, Transversal x u :=
  h.1.eventually_nhds.and ((contDiffAt_pi.mp h.1.sm 2).continuousAt.eventually_ne h.2)
lemma Transversal.sm (h : Transversal p u) : Sm (rise u) p :=
  ((contDiffAt_pi.mp h.1.sm 2).inv h.2).smul h.1.sm
lemma Transversal.up (h : Transversal p u) : rise u p 2 = 1 := inv_mul_cancel₀ h.2
lemma Transversal.rep (h : Transversal p u) : u p 2 • rise u p = u p :=
  smul_inv_smul₀ h.2 _

lemma horizontal (hw : Sm W x) (hv : ∀ᶠ y in 𝓝 x, W y 2 = 1) (t : V) : D W x t 2 = 0 := by
  rw [← dcoord hw]
  have e : (fun y => W y 2) =ᶠ[𝓝 x] fun _ => 1 := hv
  rw [e.fderiv_eq]; simp

lemma Transversal.der (h : Transversal p u) (v : V) :
    D u p v = u p 2 • D (rise u) p v + D u p v 2 • rise u p := by
  have e : u =ᶠ[𝓝 p] fun x => u x 2 • rise u x := h.near.mono fun _ he => he.rep.symm
  change fderiv ℝ u p v = _
  rw [e.fderiv_eq, fderiv_smul (diff (contDiffAt_pi.mp h.1.sm 2)) (diff h.sm)]
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smulRight_apply,dcoord h.1.sm]

lemma Transversal.div (h : Transversal p u) :
    tr (D u p) = u p 2 * tr (D (rise u) p) + D u p (rise u p) 2 := by
  conv_rhs => rw [← expand (D u p) (rise u p)]
  unfold tr
  rw [Finset.mul_sum,Finset.sum_apply,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  conv_lhs => rw [h.der]
  simp [mul_comm]

lemma Transversal.equiv (h : Transversal p u) : Straight u p ↔ Straight (rise u) p := by
  have e : D u p (u p) = u p 2 • D u p (rise u p) := by rw [← map_smul,h.rep]
  unfold Straight
  rw [e,h.div,smul_eq_zero,or_iff_right h.2]
  constructor
  · rintro ⟨z,y⟩
    have d := h.der (rise u p)
    rw [z] at d y
    simp only [Pi.zero_apply,zero_smul,add_zero] at d y
    exact ⟨(smul_eq_zero.mp d.symm).resolve_left h.2,(mul_eq_zero.mp y).resolve_left h.2⟩
  · rintro ⟨z,y⟩
    have d := h.der (rise u p)
    rw [z,smul_zero,zero_add] at d
    have e' := h.1.perp (rise u p)
    conv_lhs at e' => rw [d]
    rw [dotProduct_smul] at e'
    have nz : u p ⬝ᵥ rise u p ≠ 0 := by
      simp only [rise,dotProduct_smul,smul_eq_mul,h.1.unit,mul_one,ne_eq,inv_eq_zero,h.2,not_false_eq_true]
    have q := (mul_eq_zero.mp e').resolve_right nz
    exact ⟨d.trans (by rw [q,zero_smul]),by rw [y,q,mul_zero,add_zero]⟩

lemma rise_square (h : Transversal p u) (a : ∀ᶠ x in 𝓝 p, Straight u x) (t : V) :
    D (rise u) p (D (rise u) p t) = 0 := by
  let v := D (rise u) p t
  have r := square_zero h.1.director a t
  have z : D u p (rise u p) = 0 := by simp [rise,a.self_of_nhds.1]
  rw [h.der t] at r
  rw [map_add,map_smul,map_smul,z,smul_zero,add_zero] at r
  have b : D u p v = 0 := (smul_eq_zero.mp r).resolve_left h.2
  have e := h.der v
  rw [b,Pi.zero_apply,zero_smul,add_zero] at e
  exact (smul_eq_zero.mp e.symm).resolve_left h.2

/-- Transport along a whole straight chord. The error from a fixed
direction satisfies a linear differential inequality along the segment. -/
theorem chord {B : Set V} (cv : Convex ℝ B) (hw : ∀ y ∈ B, Sm W y)
    (ha : ∀ y ∈ B, D W y (W y) = 0) {r : ℝ} (hx : x ∈ B)
    (hy : x + r • W x ∈ B) : W (x + r • W x) = W x := by
  let γ := fun t : ℝ => x + t • (r • W x)
  let g := fun t => W (γ t) - W x
  have d (t : ℝ) : HasDerivAt γ (r • W x) t := by
    simpa [γ] using ((hasDerivAt_id' t).smul_const (r • W x)).const_add x
  have inside (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : γ t ∈ B := by
    have eq : γ t = (1-t) • x + t • (x + r • W x) := by unfold γ; module
    rw [eq]
    exact cv hx hy (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel _ _)
  have hg (t) (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivAt g ((-r) • D W (γ t) (g t)) t := by
    have eq : D W (γ t) (r • W x) = -r • D W (γ t) (g t) := by
      simp [g,map_sub,ha _ (inside t ht)]
    rw [← eq]
    exact ((diff (hw _ (inside t ht))).hasFDerivAt.comp_hasDerivAt t (d t)).sub_const (W x)
  obtain ⟨t,_,mt⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr (zero_le_one : (0:ℝ) ≤ 1))
    (f := fun t => ‖D W (γ t)‖) (fun z hz =>
      ((smoothD (hw _ (inside z hz))).continuousAt.comp (d z).continuousAt).norm.continuousWithinAt)
  have bound (z) (hz : z ∈ Ico (0 : ℝ) 1) :
      ‖-r • D W (γ z) (g z)‖ ≤ ‖-r‖ * ‖D W (γ t)‖ * ‖g z‖ + 0 := by
    rw [add_zero,norm_smul,mul_assoc]
    exact mul_le_mul_of_nonneg_left (((D W (γ z)).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (mt (Ico_subset_Icc_self hz)) (norm_nonneg _))) (norm_nonneg _)
  have e := norm_le_gronwallBound_of_norm_deriv_right_le
    (f := g) (f' := fun z => -r • D W (γ z) (g z)) (δ := 0)
    (fun z hz => (hg z hz).continuousAt.continuousWithinAt)
    (fun z hz => (hg z (Ico_subset_Icc_self hz)).hasDerivWithinAt)
    (by simp [g,γ]) bound 1 (right_mem_Icc.mpr zero_le_one)
  rw [gronwallBound_ε0_δ0] at e
  simpa [g,γ,sub_eq_zero] using norm_le_zero_iff.mp e

end
end UC
