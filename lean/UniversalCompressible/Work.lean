import UniversalCompressible.Variation

namespace UC
noncomputable section
open Set Filter Topology
open scoped ContDiff

namespace Variation
open Matrix
/-! ## First variation and the physical nominal stress (4.3) -/

lemma table_symm (A : Mat) (u n : Field) (x : V) (k : Slot) :
    ∀ i j, (frozen A u n).T k x j i = (frozen A u n).T k x i j := by
  intro i j
  have g := sym_gram A i j
  have t : (cofactor A).transpose = cofactor A := by
    simp [cofactor,gram,adjugate_transpose,transpose_mul]
  fin_cases k
  · change basisVector j i = basisVector i j
    simp [basisVector,Pi.single_apply,eq_comm]
  · change iso2 A (basisVector j) i = iso2 A (basisVector i) j
    simp [iso2,strainOp,op_apply,basisVector,mulVec_single_one,Pi.single_apply,eq_comm,g]
  · change volumeOp A (basisVector j) i = volumeOp A (basisVector i) j
    simp only [volumeOp,op_apply,basisVector,mulVec_single_one]
    exact congrArg (fun B : Mat => B i j) t.symm
  · exact mul_comm (u x j) (u x i)
  · change wt (strainOp A) u x j i = wt (strainOp A) u x i j
    simp [wt,outer]; ring
  · exact mul_comm (n x j) (n x i)
  · change wt (strainOp A) n x j i = wt (strainOp A) n x i j
    simp [wt,outer]; ring
  · change obliqueAtom u n x j i = obliqueAtom u n x i j
    simp [obliqueAtom,duo,outer,scaleP]; left; ring
  · rfl

lemma gram_work (A H : Mat) (T : I → V) (s : ∀ i j, T j i = T i j) :
    pairing (diffGram A H) T = 2 * pairing H (fun j => matrixOp A (T j)) := by
  simp only [pairing,diffGram,add_apply,mul_apply,transpose_apply,op_apply,mulVec,dotProduct,
    Fin.sum_univ_three,s 1 0,s 2 0,s 2 1]
  ring

lemma chain_vec {b : ℝ → State} {d : State} (h : ∀ i, HasDerivAt (fun t => b t i) (d i) 0) :
    HasDerivAt b d 0 := by
  apply hasDerivAt_iff_hasFDerivAt.mpr
  apply hasFDerivAt_pi'.mpr
  intro i
  exact (h i).hasFDerivAt

lemma state_expand (L : State →L[ℝ] ℝ) (d : State) :
    L d = ∑ i, L (Pi.single i 1) * d i := by
  have h : ∑ i, d i • (Pi.single i 1 : State) = d := by
    funext j
    simp [Finset.sum_apply,Pi.single_apply]
  conv_lhs => rw [← h]
  rw [map_sum]
  simp [mul_comm]

lemma pairing_sum (H : Mat) (a : State) (P : Slot → I → V) :
    pairing H (∑ k, a k • P k) = ∑ k, a k * pairing H (P k) := by
  unfold pairing
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm (f := fun k j => ∑ i, a k * (P k j i * H i j))]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_comm]
  simp [mul_assoc]

/-- First variation at a fixed particle along an arbitrary differentiable
path of gradients. It equals the contraction of the gradient increment
with twice our stored stress. -/
theorem nominal_work {B : ℝ → Mat} {H : Mat} (d : Vary B H)
    {c u n : Field} {x : V} (h : Sm c x) (e : B 0 = F c x)
    {W : Law} (hw : ContDiffAt ℝ ∞ W ((material c u n).state x)) :
    HasDerivAt (fun t => W ((frozen (B t) u n).state x))
      (2 * pairing H (stress (material c u n) W x)) 0 := by
  let b := fun t => (frozen (B t) u n).state x
  let v := fun k => pairing (diffGram (B 0) H) ((frozen (B 0) u n).T k x)
  have db : HasDerivAt b v 0 := chain_vec (table2 d u n x)
  have z : b 0 = (material c u n).state x := by unfold b; rw [e]; rfl
  rw [← z] at hw
  apply (((hw.differentiableAt (by simp)).hasFDerivAt).comp_hasDerivAt 0 db).congr_deriv
  rw [state_expand,z]
  unfold stress
  rw [pairing_sum H (part W ((material c u n).state x)) (fun k => (material c u n).T k x),
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  have y : (material c u n).T k x =
      (fun j => matrixOp (B 0) ((frozen (B 0) u n).T k x j)) := by
    rw [e]
    simp only [material,Piola,push,frozen,strain_match c x h]
    rfl
  unfold v
  rw [gram_work _ _ _ (table_symm _ _ _ _ _), y]
  unfold part
  ring
end Variation

end
end UC
