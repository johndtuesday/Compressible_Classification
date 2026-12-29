import UniversalCompressible.Cauchy

namespace UC
noncomputable section
open Set Filter Topology
open scoped ContDiff

/-! # Recovering Table 2 by differentiation
We follow an arbitrary differentiable matrix path through A. The line
fields stay fixed at the material particle during the strain variation.
-/
namespace Variation
open Matrix
def pairing (K : Mat) (T : I → V) := ∑ j, ∑ i, T j i * K i j
def Sym (A : Mat) := ∀ i j, A i j = A j i
def diffGram (A H : Mat) := A.transpose * H + H.transpose * A

lemma sym_gram (A : Mat) : Sym (gram A) := by
  intro i j
  simp only [gram,mul_apply,transpose_apply]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
lemma sym_diff (A H : Mat) : Sym (diffGram A H) := by
  intro i j
  simp only [diffGram,add_apply,mul_apply,transpose_apply]
  simp [mul_comm,add_comm]

def Vary (F : ℝ → Mat) (H : Mat) := ∀ i j, HasDerivAt (fun t => F t i j) (H i j) 0
variable {B : ℝ → Mat} {K : Mat}
lemma gramD (h : Vary B K) : Vary (fun t => gram (B t)) (diffGram (B 0) K) := by
  intro i j
  simp only [gram,diffGram,add_apply,mul_apply,transpose_apply]
  rw [add_comm,← Finset.sum_add_distrib]
  exact HasDerivAt.sum fun k _ => (h k i).mul (h k j)

lemma traceD (h : Vary B K) : HasDerivAt (fun t => (B t).trace) K.trace 0 :=
  HasDerivAt.sum fun i _ => h i i

lemma traceSqD (h : Vary B K) :
    HasDerivAt (fun t => (B t * B t).trace)
      (∑ i, ∑ j, (K i j * B 0 j i + B 0 i j * K j i)) 0 :=
  HasDerivAt.sum fun i _ => HasDerivAt.sum (u := Finset.univ) fun j _ => (h i j).mul (h j i)

lemma detD (h : Vary B K) (s : Sym (B 0)) :
    HasDerivAt (fun t => (B t).det) (pairing K (tensor (matrixOp (B 0).adjugate) 0)) 0 := by
  have d (i j k : I) := ((h 0 i).mul (h 1 j)).mul (h 2 k)
  simp_rw [det_fin_three]
  refine (((((d 0 1 2).sub (d 0 2 1)).sub (d 1 0 2)).add (d 1 2 0)).add
    (d 2 0 1)).sub (d 2 1 0) |>.congr_deriv ?_
  simp only [pairing,tensor,op_apply,basisVector,mulVec_single_one,Fin.sum_univ_three,
    transpose_apply,adjugate_fin_three]
  simp [s 1 0,s 2 0,s 2 1]
  ring

lemma firstD (h : Vary B K) :
    HasDerivAt (fun t => sqNorm (B t))
      (pairing (diffGram (B 0) K) (tensor (ContinuousLinearMap.id ℝ V) 0)) 0 := by
  have e (t) : sqNorm (B t) = (gram (B t)).trace := by
    simp only [sqNorm,gram,trace,diag_apply,mul_apply,transpose_apply]
  simp_rw [e]
  apply (traceD (gramD h)).congr_deriv
  simp [pairing,tensor,basisVector,Pi.single_apply,trace]

lemma secondD (h : Vary B K) (s : Sym (B 0)) :
    HasDerivAt (fun t => ((B t).trace ^ 2 - (B t * B t).trace) / 2)
      (pairing K (tensor ((B 0).trace • (ContinuousLinearMap.id ℝ V) - matrixOp (B 0)) 0)) 0 := by
  apply ((((traceD h).pow 2).sub (traceSqD h)).div_const 2).congr_deriv
  simp [pairing,tensor,op_apply,basisVector,mulVec_single_one,trace,
    Fin.sum_univ_three,Pi.single_apply,s 1 0,s 2 0,s 2 1]
  ring

lemma applied (h : Vary B K) (v : V) (i : I) :
    HasDerivAt (fun t => matrixOp (B t) v i) (matrixOp K v i) 0 := by
  simp only [op_apply,mulVec,dotProduct]
  exact HasDerivAt.sum fun j _ => (h i j).mul_const (v j)

lemma momentD (h : Vary B K) (u v : V) :
    HasDerivAt (fun t => u ⬝ᵥ matrixOp (B t) v) (u ⬝ᵥ matrixOp K v) 0 :=
  HasDerivAt.sum fun i _ => (applied h v i).const_mul (u i)

lemma fibreD (h : Vary B K) (u : Field) (x : V) :
    HasDerivAt (fun t => u x ⬝ᵥ matrixOp (B t) (u x)) (pairing K (outer u u x)) 0 := by
  apply (momentD h _ _).congr_deriv
  simp [op_apply,mulVec,dotProduct,pairing,outer,Fin.sum_univ_three]
  ring

lemma fibreSqD (h : Vary B K) (sk : Sym K) (u : Field) (x : V) :
    HasDerivAt (fun t => matrixOp (B t) (u x) ⬝ᵥ matrixOp (B t) (u x))
      (pairing K (wt (matrixOp (B 0)) u x)) 0 := by
  have d := HasDerivAt.sum (u := Finset.univ) (fun i _ =>
    (applied h (u x) i).mul (applied h (u x) i))
  apply d.congr_deriv
  generalize matrixOp (B 0) = C
  simp [op_apply,mulVec,dotProduct,pairing,outer,wt,Fin.sum_univ_three,sk 1 0,sk 2 0,sk 2 1]
  ring

lemma mixD (h : Vary B K) (sk : Sym K) (u n : Field) (x : V) :
    HasDerivAt (fun t => cosine u n x * (u x ⬝ᵥ matrixOp (B t) (n x)))
      (pairing K (obliqueAtom u n x)) 0 := by
  apply ((momentD h _ _).const_mul _).congr_deriv
  simp [op_apply,mulVec,dotProduct,pairing,outer,duo,obliqueAtom,scaleP,Fin.sum_univ_three,
    sk 1 0,sk 2 0,sk 2 1]
  ring

def frozen (A : Mat) (u n : Field) := tableAt A (strainOp A) (volumeOp A) u n

theorem table2 (h : Vary B K) (u n : Field) (x : V) (i : Slot) :
    HasDerivAt (fun t => (frozen (B t) u n).val i x)
      (pairing (diffGram (B 0) K) ((frozen (B 0) u n).T i x)) 0 := by
  have g := gramD h
  have q := sym_diff (B 0) K
  fin_cases i
  · exact firstD h
  · exact secondD g (sym_gram _)
  · exact detD g (sym_gram _)
  · exact fibreD g u x
  · exact fibreSqD g q u x
  · exact fibreD g n x
  · exact fibreSqD g q n x
  · exact mixD g q u n x
  · change HasDerivAt (fun _ => angle u n x) (pairing _ 0) (0:ℝ)
    simpa [pairing] using hasDerivAt_const (0:ℝ) (angle u n x)
end Variation

end
end UC
