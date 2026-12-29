/-
Parts adapted from John A. Evans, Ericksen_Classification,
lean/Ericksen/Compressible.lean (Apache-2.0). Changes include the germ
formulation, direct Cartesian coordinates, and constitutive interface.
-/
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Module

/-! # The two tests of §5
All equalities near p hold on some open neighbourhood of that particle.
The neighbourhood in the definition of universality may depend on the law.
-/
namespace UC
noncomputable section
open Set Filter Topology Matrix
open scoped ContDiff
abbrev I := Fin 3
abbrev V := I → ℝ
abbrev Mat := Matrix I I ℝ
abbrev Field := V → V
abbrev EndV := V →L[ℝ] V
abbrev Sm {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : V → E) (x : V) :=
  ContDiffAt ℝ ∞ f x
def basisVector (j : I) : V := Pi.single j 1
/-- Material Cartesian derivative in direction j. -/
def partialD (j : Fin 3) (f : V → ℝ) (x : V) : ℝ := fderiv ℝ f x (basisVector j)

/-- Scalar Cartesian coordinate of the prescribed placement. -/
def placementCoord (c : Field) (i : Fin 3) (x : V) : ℝ := c x i

private abbrev G (c : Field) (i j : I) := partialD j (placementCoord c i)
private def lap (f : V → ℝ) (x : V) := ∑ j : I, partialD j (partialD j f) x
def intensity (c : Field) (x : V) := ∑ i : I, ∑ j : I, G c i j x * G c i j x
private abbrev Smooth (f : V → ℝ) (x : V) := ContDiffAt ℝ ∞ f x

lemma pd_congr {f g : V → ℝ} {x : V} (h : f =ᶠ[𝓝 x] g) (j : I) :
    partialD j f x = partialD j g x := by simp only [partialD, h.fderiv_eq]

lemma pd_zero (j : I) (x : V) : partialD j (fun _ => 0) x = 0 := by
  simp [partialD]

lemma pd_smooth {x : V} {f : V → ℝ} (h : Smooth f x) (j : I) :
    Smooth (partialD j f) x :=
  (h.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const

lemma pd_sum (f : I → V → ℝ) (j : I) (x : V)
    (h : ∀ i, Smooth (f i) x) :
    partialD j (fun y => ∑ i, f i y) x = ∑ i, partialD j (f i) x := by
  simp only [partialD, fderiv_sum (fun i _ => (h i).differentiableAt (by simp)),
    ContinuousLinearMap.sum_apply]

lemma pd_mul {f g : V → ℝ} {x : V} (hf : Smooth f x) (hg : Smooth g x) (j : I) :
    partialD j (fun y => f y * g y) x =
      f x * partialD j g x + g x * partialD j f x := by
  simp [partialD, fderiv_mul (hf.differentiableAt (by simp)) (hg.differentiableAt (by simp))]

lemma pd_comm {f : V → ℝ} {x : V} (hf : Smooth f x) (i j : I) :
    partialD i (partialD j f) x = partialD j (partialD i f) x := by
  have dd := (hf.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have entry (a b : I) : partialD a (partialD b f) x =
      fderiv ℝ (fderiv ℝ f) x (basisVector a) (basisVector b) := by
    change (fderiv ℝ (fun y => (fderiv ℝ f y) (basisVector b)) x) (basisVector a) = _
    rw [fderiv_clm_apply dd (differentiableAt_const (basisVector b))]
    simp
  rw [entry, entry]
  exact
    hf.isSymmSndFDerivAt (by simp only [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ from le_top)) (basisVector i) (basisVector j)

lemma basis_expansion (v : V) : ∑ j : I, v j • basisVector j = v := by
  funext i
  simp [Finset.sum_apply, basisVector, Pi.single_apply, smul_eq_mul]

lemma clm_basis_ext {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {A B : V →L[ℝ] W} (h : ∀ j, A (basisVector j) = B (basisVector j)) : A = B := by
  apply ContinuousLinearMap.ext
  intro v
  calc
    A v = A (∑ j : I, v j • basisVector j) := by rw [basis_expansion]
    _ = B (∑ j : I, v j • basisVector j) := by simp only [map_sum, map_smul, h]
    _ = B v := by rw [basis_expansion]


def F (c : Field) (x : V) : Mat := Matrix.of fun i j => G c i j x
def Div (P : V → Mat) (x : V) : V := fun i => ∑ j, partialD j (fun y => P y i j) x
def Balance (p : V) (P : V → Mat) := ∀ᶠ x in 𝓝 p, Div P x = 0
def Placement (p : V) (c : Field) := ∀ᶠ x in 𝓝 p, Sm c x ∧ 0 < (F c x).det
def Affine (p : V) (c : Field) := ∃ L : EndV, ∃ b : V, ∀ᶠ x in 𝓝 p, c x = L x + b

def Two (p : V) (c : Field) :=
  Balance p (F c) ∧ Balance p (fun x => intensity c x • F c x)

lemma coord_smooth {c : Field} {x : V} (h : Sm c x) (i : I) : Smooth (placementCoord c i) x :=
  contDiffAt_pi.mp h i

lemma entry {c : Field} {x : V} (h : Sm c x) (i j : I) :
    fderiv ℝ c x (basisVector j) i = F c x i j := by
  have e := ((ContinuousLinearMap.proj i : V →L[ℝ] ℝ).hasFDerivAt.comp x
    (h.differentiableAt (by simp)).hasFDerivAt).fderiv
  exact (congrArg (fun L : V →L[ℝ] ℝ => L (basisVector j)) e).symm

private lemma tests {c : Field} {p : V} (hp : Placement p c) (h : Two p c) :
    ∀ᶠ x in 𝓝 p, (∀ i, lap (placementCoord c i) x = 0) ∧
      (∀ j, partialD j (intensity c) x = 0) := by
  filter_upwards [hp, h.1, h.2] with x hx h1 h2
  have eq1 (i : I) : lap (placementCoord c i) x = 0 := congrFun h1 i
  refine ⟨eq1, ?_⟩
  have hg (i j) := pd_smooth (coord_smooth hx.1 i) j
  have hs : Smooth (intensity c) x :=
    ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ => (hg i j).mul (hg i j)
  let t : V := fun j => partialD j (intensity c) x
  have hz : (F c x).mulVec t = 0 := by
    funext i
    have e := congrFun h2 i
    change ∑ j, partialD j (fun y => intensity c y * G c i j y) x = 0 at e
    simp_rw [fun j => pd_mul hs (hg i j) j] at e
    rw [Finset.sum_add_distrib, ← Finset.mul_sum] at e
    change intensity c x * lap (placementCoord c i) x + _ = 0 at e
    rw [eq1, mul_zero, zero_add] at e
    exact e
  exact congrFun (Matrix.eq_zero_of_mulVec_eq_zero hx.2.ne' hz)

private lemma lap_sum {U : Set V} (hU : IsOpen U) (f : I → V → ℝ)
    (h : ∀ x ∈ U, ∀ i, Smooth (f i) x) {x : V} (hx : x ∈ U) :
    lap (fun y => ∑ i, f i y) x = ∑ i, lap (f i) x := by
  unfold lap
  rw [Finset.sum_comm (f := fun i j => partialD j (partialD j (f i)) x)]
  apply Finset.sum_congr rfl
  intro j _
  rw [← pd_sum _ _ _ (fun i => pd_smooth (h x hx i) j)]
  apply pd_congr
  filter_upwards [hU.mem_nhds hx] with y hy
  exact pd_sum f j y (h y hy)

private lemma lap_square {U : Set V} (hU : IsOpen U) (f : V → ℝ)
    (h : ∀ x ∈ U, Smooth f x) {x : V} (hx : x ∈ U) :
    lap (fun y => f y * f y) x = 2 * (∑ j, (partialD j f x)^2) + 2 * f x * lap f x := by
  unfold lap
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  have he : partialD j (fun y => f y * f y) =ᶠ[𝓝 x]
      fun y => (f y * partialD j f y) + (f y * partialD j f y) := by
    filter_upwards [hU.mem_nhds hx] with y hy
    exact pd_mul (h y hy) (h y hy) j
  rw [pd_congr he]
  have hf := h x hx
  have hd := pd_smooth hf j
  have hm := (hf.mul hd).differentiableAt (by simp)
  have add : partialD j (fun y => f y * partialD j f y + f y * partialD j f y) x =
      partialD j (fun y => f y * partialD j f y) x +
      partialD j (fun y => f y * partialD j f y) x := by
    exact congrArg (fun L : V →L[ℝ] ℝ => L (basisVector j)) (fderiv_add hm hm)
  rw [add, pd_mul hf hd]
  ring

private lemma partial_harmonic {U : Set V} (hU : IsOpen U) (f : V → ℝ)
    (hf : ∀ x ∈ U, Smooth f x) (hh : ∀ x ∈ U, lap f x = 0) {x : V} (hx : x ∈ U) (k : I) :
    lap (partialD k f) x = 0 := by
  have hzero : lap f =ᶠ[𝓝 x] fun _ => 0 := Filter.mem_of_superset (hU.mem_nhds hx) (fun y hy => hh y hy)
  rw [← pd_zero k x, ← pd_congr hzero]
  unfold lap
  rw [pd_sum _ _ _ (fun i => pd_smooth (pd_smooth (hf x hx) i) i)]
  apply Finset.sum_congr rfl
  intro j _
  rw [← pd_comm (pd_smooth (hf x hx) j) j k]
  apply pd_congr
  filter_upwards [hU.mem_nhds hx] with y hy
  exact pd_comm (hf y hy) j k

theorem hessianZero {c : Field} {p : V} (hp : Placement p c) (ht : Two p c) :
    ∀ᶠ x in 𝓝 p, ∀ i j k, partialD k (partialD j (placementCoord c i)) x = 0 := by
  obtain ⟨U, hu, hU, hbase⟩ := mem_nhds_iff.mp (hp.and (tests hp ht))
  have he (y) (hy : y ∈ U) := (hu hy).2
  have hc (y) (hy : y ∈ U) := (hu hy).1.1
  filter_upwards [hU.mem_nhds hbase] with x hx
  have sG (y) (hy : y ∈ U) (i j : I) := pd_smooth (coord_smooth (hc y hy) i) j
  have harmonic (i j : I) : lap (G c i j) x = 0 :=
    partial_harmonic hU _ (fun y hy => coord_smooth (hc y hy) i)
      (fun y hy => (he y hy).1 i) hx j
  have energyZero : lap (intensity c) x = 0 := by
    apply Finset.sum_eq_zero
    intro k _
    have heq : partialD k (intensity c) =ᶠ[𝓝 x] fun _ => 0 :=
      Filter.mem_of_superset (hU.mem_nhds hx) (fun y hy => (he y hy).2 k)
    exact (pd_congr heq k).trans (pd_zero k x)
  have row (i : I) : lap (fun y => ∑ j, G c i j y * G c i j y) x =
      ∑ j : I, 2 * ∑ k : I, (partialD k (G c i j) x)^2 := by
    rw [lap_sum hU _ (fun y hy j => (sG y hy i j).mul (sG y hy i j)) hx]
    apply Finset.sum_congr rfl
    intro j _
    simp [lap_square hU _ (fun y hy => sG y hy i j) hx, harmonic]
  unfold intensity at energyZero
  rw [lap_sum hU _ (fun y hy i => ContDiffAt.sum fun j _ => (sG y hy i j).mul (sG y hy i j)) hx] at energyZero
  simp_rw [row] at energyZero
  intro i j k
  have a := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => Finset.sum_nonneg
    (fun j _ => mul_nonneg (by norm_num) (Finset.sum_nonneg (fun k _ => sq_nonneg _))))).mp energyZero i (Finset.mem_univ _)
  have b := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ =>
    mul_nonneg (by norm_num) (Finset.sum_nonneg (fun k _ => sq_nonneg _)))).mp a j (Finset.mem_univ _)
  have d : (∑ k : I, (partialD k (G c i j) x)^2) = 0 := by linarith
  have z := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => sq_nonneg _)).mp d k (Finset.mem_univ _)
  exact sq_eq_zero_iff.mp z

lemma flat {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {p : V} {f : V → E}
    (hs : ∀ᶠ x in 𝓝 p, Sm f x) (hz : ∀ᶠ x in 𝓝 p, fderiv ℝ f x = 0) :
    ∀ᶠ x in 𝓝 p, f x = f p := by
  obtain ⟨r, hr, h⟩ := Metric.mem_nhds_iff.mp (hs.and hz)
  filter_upwards [Metric.ball_mem_nhds p hr] with x hx
  exact Metric.isOpen_ball.is_const_of_fderiv_eq_zero (𝕜 := ℝ) (convex_ball p r).isPreconnected
    (fun _ hy => ((h hy).1.differentiableAt (by simp)).differentiableWithinAt)
    (fun _ hy => (h hy).2) hx (Metric.mem_ball_self hr)

theorem two_affine {c : Field} {p : V} (hp : Placement p c) (ht : Two p c) : Affine p c := by
  let L := fderiv ℝ c p
  have fixed (i j : I) : ∀ᶠ x in 𝓝 p, G c i j x = G c i j p :=
    flat (hp.mono fun _ h => pd_smooth (coord_smooth h.1 i) j)
      ((hessianZero hp ht).mono fun _ h => clm_basis_ext (h i j))
  have hL : ∀ᶠ x in 𝓝 p, fderiv ℝ c x = L := by
    filter_upwards [hp, eventually_all.mpr (fun i => eventually_all.mpr (fixed i))] with x hx hg
    apply clm_basis_ext
    intro j
    funext i
    rw [entry hx.1]
    exact (hg i j).trans (entry hp.self_of_nhds.1 i j).symm
  obtain ⟨r, hr, h⟩ := Metric.mem_nhds_iff.mp (hp.and hL)
  obtain ⟨b,hb⟩ := Metric.isOpen_ball.exists_eq_add_of_fderiv_eq (𝕜 := ℝ)
    (convex_ball p r).isPreconnected (f := c) (g := fun x => L x)
    (fun _ hx => ((h hx).1.1.differentiableAt (by simp)).differentiableWithinAt)
    L.differentiable.differentiableOn (fun _ hx => (h hx).2.trans L.hasFDerivAt.fderiv.symm)
  refine ⟨L,b,?_⟩
  filter_upwards [Metric.ball_mem_nhds p hr] with x hx using hb hx

lemma affine_F {p c} (hp : Placement p c) (ha : Affine p c) : ∀ᶠ x in 𝓝 p, F c x = F c p := by
  obtain ⟨L,b,h⟩ := ha
  have hh : ∀ᶠ x in 𝓝 p, fderiv ℝ c x = L := by
    filter_upwards [h.eventually_nhds] with x hx
    exact (EventuallyEq.fderiv_eq (𝕜 := ℝ) hx).trans ((L.hasFDerivAt.add_const b).fderiv)
  filter_upwards [hp, hh] with x hx hl
  ext i j
  rw [← entry hx.1, ← entry hp.self_of_nhds.1, hl, hh.self_of_nhds]

lemma constant_balance {p : V} {P : V → Mat} {A : Mat} (h : ∀ᶠ x in 𝓝 p, P x = A) :
    Balance p P := by
  filter_upwards [h.eventually_nhds] with x hx
  funext i
  apply Finset.sum_eq_zero
  intro j _
  have e : (fun y => P y i j) =ᶠ[𝓝 x] fun _ => A i j := hx.mono fun _ hy => by simp only [hy]
  rw [pd_congr e]
  simp [partialD]

lemma affine_two {p c} (hp : Placement p c) (ha : Affine p c) : Two p c := by
  have h := affine_F hp ha
  refine ⟨constant_balance h, constant_balance (A := intensity c p • F c p) ?_⟩
  filter_upwards [h] with x hx
  have hi : intensity c x = intensity c p :=
    congrArg (fun A : Mat => ∑ i, ∑ j, A i j * A i j) hx
  rw [hi,hx]

/-- The common stored energy is differentiated in F, not in the particle X. -/
abbrev Entries := I → V
def sqNorm (A : Entries) : ℝ := ∑ j, ∑ i, A i j * A i j

private def entryMap (i j : I) : (I → V) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj j : V →L[ℝ] ℝ).comp (ContinuousLinearMap.proj i)
private def normLinear (F : I → V) : (I → V) →L[ℝ] ℝ :=
  ∑ j : I, ∑ i : I, (F i j + F i j) • entryMap i j

private lemma norm_deriv (F : I → V) : HasFDerivAt sqNorm (normLinear F) F := by
  apply HasFDerivAt.sum
  intro j _
  apply HasFDerivAt.sum
  intro i _
  have h := (entryMap i j).hasFDerivAt (x := F)
  simpa only [add_smul] using h.mul h

private lemma norm_entry (F : I → V) (i j : I) :
    normLinear F (fun k l => if k=i ∧ l=j then 1 else 0) = F i j + F i j := by
  classical
  simp [normLinear, ContinuousLinearMap.sum_apply, entryMap, apply_ite, ite_and]

def invariants (A : Entries) : V :=
  let B : Mat := Matrix.of A
  let C := Bᵀ * B
  ![sqNorm A, (C.trace ^ 2 - (C * C).trace) / 2, C.det]

def nominal (c : Field) (W : V → ℝ) (x : V) : Mat :=
  Matrix.of fun i j => fderiv ℝ (fun A => W (invariants A)) (F c x : Entries)
    (fun k l => if k = i ∧ l = j then 1 else 0)

def Isotropic (p : V) (c : Field) :=
  ∀ W : V → ℝ, Sm W (invariants (F c p)) → Balance p (nominal c W)

def trialOne (s : V) := s 0 / 2
def trialTwo (s : V) := s 0 ^ 2 / 4

theorem trialStress (c : Field) :
    nominal c trialOne = F c ∧ nominal c trialTwo = fun x => intensity c x • F c x := by
  have eq (x : V) : intensity c x = sqNorm (F c x) := Finset.sum_comm
  constructor
  · funext x
    ext i j
    let A : Entries := F c x
    have h := norm_deriv A
    change fderiv ℝ (fun M => sqNorm M / 2) A (fun k l => if k=i ∧ l=j then 1 else 0) = A i j
    simp only [div_eq_mul_inv, (h.mul_const (2 : ℝ)⁻¹).fderiv]
    simp [norm_entry, div_eq_mul_inv, ContinuousLinearMap.smul_apply]
    ring
  · funext x
    rw [eq]
    ext i j
    let A : Entries := F c x
    have h := norm_deriv A
    change fderiv ℝ (fun M => sqNorm M ^ 2 / 4) A (fun k l => if k=i ∧ l=j then 1 else 0) =
      sqNorm A * A i j
    simp only [pow_two]
    simp only [div_eq_mul_inv, ((h.mul h).mul_const (4 : ℝ)⁻¹).fderiv]
    simp [norm_entry, div_eq_mul_inv, ContinuousLinearMap.smul_apply]
    ring

theorem isotropic_two {p c} (h : Isotropic p c) : Two p c := by
  have proj := (ContinuousLinearMap.proj 0 : V →L[ℝ] ℝ).contDiff (n := ∞)
  unfold Two
  rw [← (trialStress c).2, ← (trialStress c).1]
  exact ⟨h _ (proj.div_const 2).contDiffAt, h _ ((proj.pow 2).div_const 4).contDiffAt⟩

/-- Theorem 5.2. -/
theorem isotropic_iff_affine {p c} (hp : Placement p c) : Isotropic p c ↔ Affine p c := by
  refine ⟨fun h => two_affine hp (isotropic_two h), ?_⟩
  intro ha W _
  apply constant_balance (A := nominal c W p)
  filter_upwards [affine_F hp ha] with x hx
  unfold nominal
  rw [hx]

theorem isotropic_iff_two {p c} (hp : Placement p c) : Isotropic p c ↔ Two p c :=
  ⟨isotropic_two, fun h => (isotropic_iff_affine hp).mpr (two_affine hp h)⟩

end
end UC
