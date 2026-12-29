import UniversalCompressible.Cut
import Mathlib.Topology.MetricSpace.Lipschitz

namespace UC
noncomputable section
open Set Filter Topology
open scoped ContDiff

namespace Rows
/-! ## The equations for the regular row direction
The cut has its own two Cartesian coordinates. The two horizontal
components of the slope are u,v. Work first in the chart where vₓ ≠ 0.
-/
abbrev Pt := ℝ × ℝ
abbrev Fn := Pt → ℝ
abbrev SmoothAt (u : Fn) (p : Pt) := ContDiffAt ℝ ∞ u p
def X (u : Fn) (p : Pt) := fderiv ℝ u p (1,0)
def Y (u : Fn) (p : Pt) := fderiv ℝ u p (0,1)
def ratio (u v : Fn) (p : Pt) := X u p / X v p
def T (f g : Fn) (p : Pt) := fderiv ℝ g p (f p, 1)
def Stationary (u v : Fn) (p : Pt) := X u p = 0 ∧ Y u p = 0 ∧ X v p = 0 ∧ Y v p = 0

structure PDE (u v : Fn) (p : Pt) : Prop where
  su : SmoothAt u p
  sv : SmoothAt v p
  trace : X u p + Y v p = 0
  det : X u p * Y v p - Y u p * X v p = 0

variable {x y p : Pt} {u v f g : Fn}
lemma dx (h : SmoothAt u x) : DifferentiableAt ℝ u x := h.differentiableAt (by simp)
lemma sx (h : SmoothAt u x) : SmoothAt (X u) x :=
  (h.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
lemma sy (h : SmoothAt u x) : SmoothAt (Y u) x :=
  (h.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const

lemma dir (g : Fn) (p : Pt) (z : Pt) :
    fderiv ℝ g p z = z.1 * X g p + z.2 * Y g p := by
  have e : z = z.1 • ((1,0) : Pt) + z.2 • ((0,1) : Pt) := by ext <;> simp
  conv_lhs => rw [e]
  rw [map_add,map_smul,map_smul]
  rfl
lemma T_eq (f g : Fn) (p : Pt) : T f g p = f p * X g p + Y g p := by
  rw [T,dir]; simp
lemma T_mul (h : SmoothAt u p) (k : SmoothAt v p) (f : Fn) :
    T f (fun z => u z * v z) p = u p * T f v p + v p * T f u p := by
  unfold T
  rw [fderiv_mul (dx h) (dx k)]
  rfl
lemma T_sub (h : SmoothAt u p) (k : SmoothAt v p) (f : Fn) :
    T f (fun z => u z - v z) p = T f u p - T f v p :=
  DFunLike.congr_fun (fderiv_sub (dx h) (dx k)) _
lemma T_same (e : u =ᶠ[𝓝 p] v) (f : Fn) : T f u p = T f v p :=
  DFunLike.congr_fun e.fderiv_eq _
lemma comm (h : SmoothAt u p) : X (Y u) p = Y (X u) p := by
  have dd := (h.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have sym := h.isSymmSndFDerivAt (by
    simp only [minSmoothness_of_isRCLikeNormedField]
    exact WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ from le_top))
  unfold X Y
  rw [fderiv_clm_apply dd (differentiableAt_const _),
    fderiv_clm_apply dd (differentiableAt_const _)]
  simpa using sym ((1,0) : Pt) ((0,1) : Pt)

/-- Differentiate a transport equation in the transverse direction. -/
lemma Tx (hf : SmoothAt f p) (hg : SmoothAt g p) (e : ∀ᶠ z in 𝓝 p, T f g z = 0) :
    T f (X g) p = -(X f p) * X g p := by
  have he : (fun z => f z * X g z + Y g z) =ᶠ[𝓝 p] fun _ => (0:ℝ) :=
    e.mono fun z hz => (T_eq f g z).symm.trans hz
  have d := he.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_add ((dx hf).mul (dx (sx hg))) (dx (sy hg)),fderiv_mul (dx hf) (dx (sx hg)),
      fderiv_const_apply] at d
  have a : f p * X (X g) p + X g p * X f p + X (Y g) p = 0 :=
    DFunLike.congr_fun d ((1,0) : Pt)
  rw [comm hg] at a
  rw [T_eq]
  linarith

def Good (u v : Fn) (p : Pt) := PDE u v p ∧ X v p ≠ 0
lemma Good.sr (h : Good u v p) : SmoothAt (ratio u v) p :=
  (sx h.1.su).div (sx h.1.sv) h.2

lemma Good.ann (h : Good u v p) : T (ratio u v) u p = 0 ∧ T (ratio u v) v p = 0 := by
  have e := h.1.trace
  have d := h.1.det
  have a := h.2
  rw [T_eq,T_eq]
  unfold ratio
  constructor <;> field_simp
  · linear_combination X u p * e - d
  · linear_combination e

lemma ratio_transport (h : ∀ᶠ z in 𝓝 p, Good u v z) :
    T (ratio u v) (ratio u v) p = 0 := by
  let r := ratio u v
  have a := h.self_of_nhds
  have b := Tx a.sr a.1.su (h.mono fun _ e => e.ann.1)
  have c := Tx a.sr a.1.sv (h.mono fun _ e => e.ann.2)
  have e : (fun z => r z * X v z) =ᶠ[𝓝 p] X u :=
    h.mono fun _ hz => div_mul_cancel₀ _ hz.2
  have g := T_same e r
  rw [T_mul a.sr (sx a.1.sv),b,c] at g
  have z : X v p * T r r p = 0 := by
    have y : r p * X v p = X u p := e.self_of_nhds
    change r p * (-(X r p) * X v p) + X v p * T r r p = -(X r p) * X u p at g
    rw [← y] at g
    linear_combination g
  exact (mul_eq_zero.mp z).resolve_left a.2

def rate (u v : Fn) (z : Pt) := X (ratio u v) z / X v z
def intercept (u v : Fn) (z : Pt) := (X v z)⁻¹ - z.2 * rate u v z
lemma Good.sk (h : Good u v p) : SmoothAt (rate u v) p := (sx h.sr).div (sx h.1.sv) h.2
lemma Good.si (h : Good u v p) : SmoothAt (intercept u v) p :=
  ((sx h.1.sv).inv h.2).sub (contDiffAt_snd.mul h.sk)

theorem conserved (h : ∀ᶠ z in 𝓝 p, Good u v z) :
    T (ratio u v) (rate u v) p = 0 ∧ T (ratio u v) (intercept u v) p = 0 := by
  let r := ratio u v
  let k := rate u v
  let a := X v
  have hp := h.self_of_nhds
  have b : T r a p = -(X r p) * a p := Tx hp.sr hp.1.sv (h.mono fun _ e => e.ann.2)
  have c : T r (X r) p = -(X r p) * X r p :=
    Tx hp.sr hp.sr (h.eventually_nhds.mono fun _ e => ratio_transport e)
  have e : (fun z => k z * a z) =ᶠ[𝓝 p] X r := h.mono fun _ hz => div_mul_cancel₀ _ hz.2
  have g := T_same e r
  rw [T_mul hp.sk (sx hp.1.sv),b,c] at g
  have y : k p * a p = X r p := e.self_of_nhds
  have t : T r k p = 0 := by
    apply (mul_eq_zero.mp (show a p * T r k p = 0 from ?_)).resolve_left hp.2
    change k p * (-(X r p) * a p) + a p * T r k p = -(X r p) * X r p at g
    rw [← y] at g
    linear_combination g
  refine ⟨t,?_⟩
  have s : SmoothAt (fun z => (a z)⁻¹) p := (sx hp.1.sv).inv hp.2
  have l : (fun z => (a z)⁻¹ * a z) =ᶠ[𝓝 p] (fun _ => 1) :=
    h.mono fun _ hz => inv_mul_cancel₀ hz.2
  have j := T_same l r
  rw [T_mul s (sx hp.1.sv),b,show T r (fun _ => 1) p = 0 from by simp [T]] at j
  have d : T r (fun z => (a z)⁻¹) p = k p := by
    have nz : a p ≠ 0 := hp.2
    rw [← y] at j
    change (a p)⁻¹ * (-(k p * a p) * a p) + a p * T r (fun z => (a z)⁻¹) p = 0 at j
    rw [neg_mul,mul_neg,← mul_assoc, mul_comm (k p) (a p),← mul_assoc,inv_mul_cancel₀ nz,one_mul] at j
    apply mul_left_cancel₀ nz
    linear_combination j
  have g2 : T r Prod.snd p = 1 := by
    exact DFunLike.congr_fun (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.fderiv (r p,1)
  unfold intercept
  rw [T_sub s (contDiffAt_snd.mul hp.sk),T_mul contDiffAt_snd hp.sk,t,d,g2]
  change k p - (_ * 0 + k p * 1) = 0
  ring
end Rows

end
end UC
