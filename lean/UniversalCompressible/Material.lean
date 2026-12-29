import UniversalCompressible.Energies

namespace UC
noncomputable section
open Set Filter Topology
open scoped ContDiff

/-! # Table 2 and its first Piola stresses
The second field is zero for transverse isotropy. In orthotropy its dot
product with the first vanishes identically. Hence the extra slots in
either case give zero stresses and constant extra invariant entries.
-/

def matrixOp (A : Mat) : EndV :=
  ∑ j, (ContinuousLinearMap.proj j : V →L[ℝ] ℝ).smulRight (fun i => A i j)

lemma op_apply (A : Mat) (v : V) : matrixOp A v = A.mulVec v := by
  funext i
  simp [matrixOp,ContinuousLinearMap.sum_apply,Finset.sum_apply,Matrix.mulVec,dotProduct,mul_comm]

def gram (A : Mat) := A.transpose * A
def cofactor (A : Mat) := (gram A).adjugate
def strainOp (A : Mat) := matrixOp (gram A)
def volumeOp (A : Mat) := matrixOp (cofactor A)
def iso2 (A : Mat) := (gram A).trace • (ContinuousLinearMap.id ℝ V) - strainOp A

/-- The two stored operators in S refer to the placement at p. -/
def Matches (p : V) (c : Field) (S : Strain) :=
  strainOp (F c p) = S.C ∧ volumeOp (F c p) = S.J

def tableAt (A : Mat) (C J : EndV) (u n : Field) : Table where
  val := ![fun _ => sqNorm A, fun _ => invariants A 1, fun _ => (gram A).det,
    fun x => u x ⬝ᵥ C (u x), fun x => C (u x) ⬝ᵥ C (u x),
    fun x => n x ⬝ᵥ C (n x), fun x => C (n x) ⬝ᵥ C (n x),
    fun x => cosine u n x * (u x ⬝ᵥ C (n x)),angle u n]
  T := ![tensor (ContinuousLinearMap.id ℝ V),tensor (iso2 A),tensor J,
    outer u u,wt C u,outer n n,wt C n,
    scaleP (fun x => cosine u n x / 2) (duo u n),0]

def affineTable (A : Mat) (S : Strain) (u n : Field) :=
  tableAt A S.C S.J u n

def Piola (L : EndV) (b : Table) : Table where
  val := b.val
  T := fun i => push L (b.T i)

/-- Coefficients and nominal stress columns are evaluated at the
actual gradient of the placement at each particle. -/
def material (c u n : Field) : Table where
  val := fun i x =>
    let A := F c x
    (tableAt A (strainOp A) (volumeOp A) u n).val i x
  T := fun i x =>
    let A := F c x
    (Piola (D c x) (tableAt A (strainOp A) (volumeOp A) u n)).T i x

def UniversalPair (p : V) (c u n : Field) := Universal p (material c u n)

variable {p : V} {u n c : Field} {S : Strain} {A : Mat} {L : EndV}

lemma strain_match (c : Field) (x : V) (h : Sm c x) : D c x = matrixOp (F c x) := by
  apply clm_basis_ext
  intro j
  funext i
  rw [op_apply]
  simp [Matrix.mulVec,basisVector,dotProduct_single,D,entry h]
  exact entry h i j

lemma F_inj (hp : Placement p c) : Function.Injective (D c p) := by
  intro v w h
  have hz : D c p (v-w) = 0 := by rw [map_sub,h,sub_self]
  rw [strain_match c p hp.self_of_nhds.1,op_apply] at hz
  exact sub_eq_zero.mp (Matrix.eq_zero_of_mulVec_eq_zero hp.self_of_nhds.2.ne' hz)

lemma J_inj (S : Strain) : Function.Injective S.J := by
  intro v w h
  by_contra hn
  have e := S.pos (v-w) (sub_ne_zero.mpr hn)
  simp [map_sub,h] at e

def Columns (P : V → Mat) : Stress := fun x j i => P x i j

lemma balance_columns {P : V → Mat} (h : Reg p (Columns P)) :
    Eqm p (Columns P) ↔ Balance p P := by
  apply eventually_congr
  filter_upwards [h] with x hx
  have e : divP (Columns P) x = Div P x := by
    funext i
    unfold divP Div
    rw [Finset.sum_apply]
    apply Finset.sum_congr rfl
    intro j _
    exact (dcoord (hx j) (basisVector j) i).symm
  rw [e]

lemma regF (hp : Placement p c) : Reg p (Columns (F c)) := by
  filter_upwards [hp] with x hx j
  apply contDiffAt_pi.mpr
  intro i
  exact pd_smooth (coord_smooth hx.1 i) j

lemma regI (hp : Placement p c) : ∀ᶠ x in 𝓝 p, Sm (intensity c) x := by
  filter_upwards [hp] with x hx
  have a (i j : I) := pd_smooth (coord_smooth hx.1 i) j
  exact ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ => (a i j).mul (a i j)

lemma atom_zero (hp : Placement p c) :
    (material c u n).T 0 =ᶠ[𝓝 p] Columns (F c) := by
  filter_upwards [hp] with x hx
  funext j i
  exact entry hx.1 i j

lemma atom_intensity (c u n : Field) (x : V) :
    (material c u n).val 0 x = intensity c x := by
  change sqNorm (F c x) = _
  exact Finset.sum_comm

lemma tests_Piola (hp : Placement p c) :
    Eqm p (stress (material c u n) (coord 0)) ∧
    Eqm p (stress (material c u n) (product 0 0)) ↔ Two p c := by
  let b := material c u n
  have e := atom_zero (u := u) (n := n) hp
  have r : Reg p (scaleP (intensity c) (Columns (F c))) := (regF hp).scale (regI hp)
  have y : scaleP (b.val 0) (b.T 0) + scaleP (b.val 0) (b.T 0) =ᶠ[𝓝 p]
      (2 : ℝ) • scaleP (intensity c) (Columns (F c)) := by
    rw [two_smul]
    filter_upwards [e] with x hx
    simp only [Pi.add_apply,scaleP,b,atom_intensity,hx]
  rw [stress_coord,stress_product,eqm_congr e,eqm_congr y,eqm_scale r (by norm_num),
    balance_columns (regF hp)]
  exact and_congr_right fun _ => balance_columns (P := fun x => intensity c x • F c x) r

theorem placement_of_universal (hp : Placement p c) (h : UniversalPair p c u n) :
    Affine p c := two_affine hp ((tests_Piola (u := u) (n := n) hp).mp
  ⟨h _ (coord_sm _).contDiffAt,h _ (product_sm _ _).contDiffAt⟩)

lemma freeze (hp : Placement p c) (ha : Affine p c) (hc : Matches p c S) :
    ∀ᶠ x in 𝓝 p, ∀ i, (material c u n).val i x = (affineTable (F c p) S u n).val i x ∧
      (material c u n).T i x = (Piola (D c p) (affineTable (F c p) S u n)).T i x := by
  filter_upwards [hp,affine_F hp ha] with x hx he i
  have d : D c x = D c p := by rw [strain_match c _ hx.1,strain_match c _ hp.self_of_nhds.1,he]
  simp only [material,he,d,hc.1,hc.2,affineTable,and_self]

lemma stress_freeze (hp : Placement p c) (ha : Affine p c) (hc : Matches p c S) (W : Law) :
    stress (material c u n) W =ᶠ[𝓝 p]
      push (D c p) (stress (affineTable (F c p) S u n) W) := by
  filter_upwards [freeze (u := u) (n := n) hp ha hc] with x hx
  have e : (material c u n).state x = (affineTable (F c p) S u n).state x :=
    funext fun i => (hx i).1
  funext j
  simp only [stress,e,fun i => (hx i).2,Piola,push,Finset.sum_apply,
    Pi.smul_apply,map_sum,map_smul]

lemma universal_freeze (hp : Placement p c) (ha : Affine p c) (hc : Matches p c S) :
    UniversalPair p c u n ↔ Universal p (Piola (D c p) (affineTable (F c p) S u n)) := by
  let t := Piola (D c p) (affineTable (F c p) S u n)
  have h := freeze (u := u) (n := n) hp ha hc
  have e : (material c u n).state p = t.state p := funext fun i => (h.self_of_nhds i).1
  unfold UniversalPair Universal
  rw [e]
  apply forall_congr'
  intro W
  apply forall_congr'
  intro _
  apply eqm_congr
  filter_upwards [h] with x hx
  have z : (material c u n).state x = t.state x := funext fun i => (hx i).1
  unfold stress
  rw [z]
  exact Finset.sum_congr rfl fun i _ => congrArg (fun a => part W (t.state x) i • a) (hx i).2

end
end UC
