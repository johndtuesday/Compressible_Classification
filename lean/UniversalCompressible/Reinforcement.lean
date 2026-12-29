import UniversalCompressible.Cauchy
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

namespace UC
noncomputable section
open Set Filter Topology
open scoped ContDiff

/-! # §9.2. A nonuniform reinforcement in the identity placement

All three layouts below share a rotating line. At the origin its
derivative in the vertical direction is nonzero. The result concerns
interior equilibrium alone.
-/
namespace Example
def M := basisVector 2
def turn (t : ℝ) : V := ![Real.cos t,Real.sin t,0]
def side (t : ℝ) : V := ![-Real.sin t,Real.cos t,0]
def bias (t : ℝ) : V := (3/5 : ℝ) • turn t + (4/5 : ℝ) • side t
def lift (f : ℝ → V) : Field := fun x => f (x 2)

lemma ortho (t : ℝ) : ON (turn t) (side t) M := by
  apply orthonormal <;> simp [turn,side,M,basisVector,Pi.single_apply,dotProduct,Fin.sum_univ_three]
  all_goals nlinarith [Real.sin_sq_add_cos_sq t]

lemma bias_unit (t : ℝ) : bias t ⬝ᵥ bias t = 1 ∧ turn t ⬝ᵥ bias t = 3/5 := by
  have o := ortho t
  simp only [bias,dotProduct_add,add_dotProduct,dotProduct_smul,smul_dotProduct,smul_eq_mul,
    o.uu,o.vv,o.uv,o.vu]
  norm_num

lemma turn_sm : ContDiff ℝ ∞ turn := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i
  · exact Real.contDiff_cos
  · exact Real.contDiff_sin
  · exact contDiff_const
lemma side_sm : ContDiff ℝ ∞ side := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i
  · exact Real.contDiff_sin.neg
  · exact Real.contDiff_cos
  · exact contDiff_const
lemma bias_sm : ContDiff ℝ ∞ bias :=
  (contDiff_const.smul turn_sm).add (contDiff_const.smul side_sm)

lemma layered {f : ℝ → V} (h : ContDiff ℝ ∞ f) (a : ∀ t, f t ⬝ᵥ f t = 1)
    (b : ∀ t, M ⬝ᵥ f t = 0) (p : V) : UnitField p (lift f) ∧ Plane p M (lift f) := by
  let L := (ContinuousLinearMap.proj 2 : V →L[ℝ] ℝ)
  refine ⟨Eventually.of_forall fun x => ⟨(h.comp L.contDiff).contDiffAt,a _⟩,
    Eventually.of_forall fun x v hv => ?_,Eventually.of_forall fun _ => b _⟩
  have z : L v = 0 := by simpa [M,basisVector,single_dotProduct,L] using hv
  change fderiv ℝ (f ∘ L) x v = 0
  rw [fderiv_comp x (h.differentiable (by simp) _) L.differentiableAt,
    L.hasFDerivAt.fderiv,ContinuousLinearMap.comp_apply,z,map_zero]

lemma identity_F (p : V) : F id p = 1 := by
  ext i j
  rw [← entry (c := id) (x := p) contDiffAt_id]
  simp [basisVector,Pi.single_apply,Matrix.one_apply]
lemma identity_p (p : V) : Placement p id := Eventually.of_forall fun x =>
  ⟨contDiffAt_id,by rw [identity_F,Matrix.det_one]; norm_num⟩
lemma identity_a (p : V) : Affine p id :=
  ⟨ContinuousLinearMap.id ℝ V,0,Eventually.of_forall fun _ => (add_zero _).symm⟩
lemma identity_s (p : V) : Spherical (strainOp (F id p)) := by
  refine ⟨1,fun z => ?_⟩
  simp [strainOp,op_apply,gram,identity_F]

theorem nonuniform : ¬Uniform 0 (lift turn) := by
  intro e
  have c : Tendsto (fun t : ℝ => t • M) (𝓝 0) (𝓝 0) :=
    (continuous_id.smul continuous_const).tendsto' _ _ (by simp)
  have eq : Real.sin =ᶠ[𝓝 (0:ℝ)] fun _ => 0 := by
    filter_upwards [c.eventually e] with t ht
    simpa [lift,turn,M,basisVector] using congrFun ht 1
  have hn := (Real.hasDerivAt_sin 0).unique ((hasDerivAt_const _ _).congr_of_eventuallyEq eq)
  simp at hn

theorem reinforcement (p : V) :
    UniversalPair p id (lift turn) 0 ∧ UniversalPair p id (lift turn) (lift side) ∧
      UniversalPair p id (lift turn) (lift bias) := by
  obtain ⟨hu,pu⟩ := layered turn_sm (fun t => (ortho t).uu) (fun t => (ortho t).wu) p
  obtain ⟨hv,pv⟩ := layered side_sm (fun t => (ortho t).vv) (fun t => (ortho t).wv) p
  obtain ⟨hn,pn⟩ := layered bias_sm (fun t => (bias_unit t).1)
    (fun t => by simp [bias,dotProduct_add,dotProduct_smul,(ortho t).wu,(ortho t).wv]) p
  have a := identity_a p
  have hp := identity_p p
  have k := matches_physical hp
  have m : M ⬝ᵥ M = 1 := (ortho 0).ww
  have comp : Compatible (physical hp).C M := compatible_spherical (identity_s p) M
  have eu := compatible_line (S := physical hp) hu m pu comp
  have ev := compatible_line (S := physical hp) hv m pv comp
  have f := frame_pair hu hv (Eventually.of_forall fun x => (ortho (x 2)).uv)
  have q (x : V) : cosine (lift turn) (lift bias) x = 3/5 := (bias_unit _).2
  have ob : Oblique p (lift turn) (lift bias) :=
    ⟨hu,hn,by norm_num [angle,q],by norm_num [angle,q]⟩
  exact ⟨(universal_ti hp k hu).mpr ⟨a,eu⟩,(universal_ortho hp k f).mpr
    ⟨a,(orthotropic f).mp ⟨eu,ev⟩⟩,(universal_mono hp k ob).mpr
      ⟨a,const_value (Eventually.of_forall q),Or.inr ⟨M,m,comp,pu,pn⟩⟩⟩
end Example

end
end UC
