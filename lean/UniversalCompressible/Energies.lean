import UniversalCompressible.Stress

namespace UC
noncomputable section
open Set Filter Topology
open scoped ContDiff

/-! # From all common stored energies to finitely many equations
Nine slots are used throughout. Unavailable invariants and their
derivatives are zero. Indices in Lean start at zero. A law only has
to be smooth at the invariant tuple of the marked particle.
-/
abbrev Slot := Fin 9
abbrev State := Slot → ℝ
abbrev Law := State → ℝ
structure Table where
  val : Slot → V → ℝ
  T : Slot → Stress

def Table.state (b : Table) (x : V) : State := fun i => b.val i x
def part (W : Law) (s : State) (i : Slot) := fderiv ℝ W s (Pi.single i 1)
def stress (b : Table) (W : Law) : Stress :=
  fun x => ∑ i, part W (b.state x) i • b.T i x
def Universal (p : V) (b : Table) :=
  ∀ W : Law, ContDiffAt ℝ ∞ W (b.state p) → Eqm p (stress b W)
def coord (i : Slot) : Law := fun s => s i
def product (i j : Slot) : Law := fun s => s i * s j

lemma coord_sm (i : Slot) : ContDiff ℝ ∞ (coord i) :=
  (ContinuousLinearMap.proj i : State →L[ℝ] ℝ).contDiff
lemma product_sm (i j : Slot) : ContDiff ℝ ∞ (product i j) := (coord_sm i).mul (coord_sm j)

lemma part_coord (i : Slot) (s : State) (j : Slot) :
    part (coord i) s j = if i = j then 1 else 0 := by
  unfold part
  rw [show fderiv ℝ (coord i) s = (ContinuousLinearMap.proj i : State →L[ℝ] ℝ) from
    (ContinuousLinearMap.proj i : State →L[ℝ] ℝ).hasFDerivAt.fderiv]
  simp [Pi.single_apply]

lemma stress_coord (b : Table) (i : Slot) : stress b (coord i) = b.T i := by
  funext x
  simp [stress,part_coord,ite_smul]

lemma stress_product (b : Table) (i j : Slot) :
    stress b (product i j) = scaleP (b.val i) (b.T j) + scaleP (b.val j) (b.T i) := by
  have g (s : State) (k : Slot) : part (product i j) s k =
      s i * part (coord j) s k + s j * part (coord i) s k := by
    have h := fderiv_mul ((coord_sm i).differentiable (by simp) s)
      ((coord_sm j).differentiable (by simp) s)
    exact DFunLike.congr_fun h (Pi.single k 1)
  funext x
  simp [stress,g,part_coord,add_smul,ite_smul,Finset.sum_add_distrib,scaleP,Table.state]

lemma stress_add (b : Table) {W U : Law} (hw : ContDiff ℝ ∞ W) (hu : ContDiff ℝ ∞ U) :
    stress b (fun s => W s + U s) = stress b W + stress b U := by
  have g (s : State) (i : Slot) : part (fun t => W t + U t) s i = part W s i + part U s i :=
    DFunLike.congr_fun (fderiv_add (hw.differentiable (by simp) s)
      (hu.differentiable (by simp) s)) _
  funext x
  simp [stress,g,add_smul,Finset.sum_add_distrib]

lemma stress_scale (b : Table) {W : Law} (hw : ContDiff ℝ ∞ W) (a : ℝ) :
    stress b (fun s => a • W s) = a • stress b W := by
  have g (s : State) (i : Slot) : part (fun t => a • W t) s i = a * part W s i :=
    DFunLike.congr_fun (fderiv_const_smul (c := a) (hw.differentiable (by simp) s)) _
  funext x
  simp only [stress,g,mul_smul,Pi.smul_apply,Finset.smul_sum]

variable {p : V} {b : Table}

lemma Universal.atom (h : Universal p b) (i : Slot) : Eqm p (b.T i) := by
  rw [← stress_coord]
  exact h _ (coord_sm _).contDiffAt

lemma Universal.pair (h : Universal p b) (i j : Slot) :
    Eqm p (scaleP (b.val i) (b.T j) + scaleP (b.val j) (b.T i)) := by
  rw [← stress_product]
  exact h _ (product_sm _ _).contDiffAt

lemma eqm_scale {P : Stress} (hr : Reg p P) {a : ℝ} (ha : a ≠ 0) :
    Eqm p (a • P) ↔ Eqm p P := by
  apply eventually_congr
  filter_upwards [hr.near] with x h
  rw [div_const h,smul_eq_zero]
  simp [ha]

lemma reg_scale {P : Stress} (hr : Reg p P) (a : ℝ) : Reg p (a • P) :=
  hr.scale (a := fun _ => a) (Eventually.of_forall fun _ => contDiffAt_const)

lemma reg_sum {ι : Type} (s : Finset ι) (P : ι → Stress) (h : ∀ i, Reg p (P i)) :
    Reg p (∑ i ∈ s, P i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (show Reg p (0 : Stress) from Eventually.of_forall fun _ _ => contDiffAt_const)
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i).add ih

lemma eqm_sum {ι : Type} (s : Finset ι) (P : ι → Stress) (h : ∀ i, Reg p (P i))
    (e : ∀ i, Eqm p (P i)) : Eqm p (∑ i ∈ s, P i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact (constant_stress (A := 0) EventuallyEq.rfl).2
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (e i).add ih (h i) (reg_sum _ _ h)

lemma response {ι : Type} [Fintype ι] (P : ι → Stress) (a : V → ι → ℝ)
    (h : ∀ i, Reg p (P i)) (e : ∀ i, Eqm p (P i)) (ha : ConstantNear p a) :
    Eqm p (fun x => ∑ i, a x i • P i x) := by
  have he : (fun x => ∑ i, a x i • P i x) =ᶠ[𝓝 p] ∑ i, a p i • P i := by
    filter_upwards [ha] with x hx
    simp [hx,Finset.sum_apply]
  apply (eqm_congr he).mpr
  apply eqm_sum _ (fun i => a p i • P i) (fun i => reg_scale (h i) _)
  intro i
  filter_upwards [(h i).near,e i] with x hr hz
  rw [div_const hr,hz,smul_zero]

structure Reduced (p : V) (b : Table) : Prop where
  scalar : ∀ i, ConstantNear p (b.val i)
  atom : ∀ i, Eqm p (b.T i)

lemma Reduced.state (h : Reduced p b) : ConstantNear p b.state := by
  filter_upwards [eventually_all.mpr h.scalar] with x hx
  exact funext hx

theorem Reduced.universal (h : Reduced p b) (r : ∀ i, Reg p (b.T i)) : Universal p b := by
  intro W _
  exact response b.T (fun x => part W (b.state x)) r h.atom
    (h.state.mono fun _ he => congrArg (part W) he)

/-- The volume invariant is constant in the affine chart. Its tensor
multiplier is invertible, even in a slot whose own tensor is zero. -/
theorem volume_reduction (r : ∀ i, Reg p (b.T i))
    (s : ∀ i, ∀ᶠ x in 𝓝 p, Sm (b.val i) x)
    (a : ConstantNear p (b.val 2)) {L : EndV} (hi : Function.Injective L)
    (v : b.T 2 =ᶠ[𝓝 p] tensor L) : Universal p b ↔ Reduced p b := by
  refine ⟨fun h => ⟨?_,h.atom⟩,fun h => h.universal r⟩
  intro i
  have e : scaleP (b.val 2) (b.T i) + scaleP (b.val i) (b.T 2) =ᶠ[𝓝 p]
      b.val 2 p • b.T i + scaleP (b.val i) (tensor L) := by
    filter_upwards [a,v] with x ha hv
    simp only [Pi.add_apply,Pi.smul_apply,scaleP,ha,hv]
  have hz := (eqm_congr e).mp (h.pair 2 i)
  apply flat (s i)
  filter_upwards [hz,h.atom i,(r i).near,(s i).eventually_nhds] with x hx ha hr hs
  rw [div_add (reg_scale hr _) ((reg_tensor L).scale hs),div_const hr,ha,
    smul_zero,zero_add,div_tensor L hs.self_of_nhds] at hx
  exact clm_basis_ext (congrFun (show grad (b.val i) x = 0 from hi (hx.trans (map_zero L).symm)))

end
end UC
