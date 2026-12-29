import UniversalCompressible.Reduction

namespace UC
noncomputable section
open Set Filter Topology
open scoped ContDiff

/-! # Classification at the original particle, with the physical strain
No spectral decomposition or positivity of the adjugate needs to be
supplied by the user of the classification theorems.
-/
open Matrix
lemma gram_form (A : Mat) (v w : V) :
    v ⬝ᵥ strainOp A w = (A *ᵥ v) ⬝ᵥ (A *ᵥ w) := by
  rw [strainOp,op_apply,gram,← mulVec_mulVec,dotProduct_mulVec,vecMul_transpose]

lemma gram_sym (A : Mat) (v w : V) : v ⬝ᵥ strainOp A w = strainOp A v ⬝ᵥ w := by
  rw [dotProduct_comm (strainOp A v),gram_form,gram_form,dotProduct_comm]

lemma gram_pos {A : Mat} (ha : 0 < A.det) {v : V} (h : v ≠ 0) : 0 < v ⬝ᵥ strainOp A v := by
  rw [gram_form]
  exact lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg ((A *ᵥ v) i))
    (fun e => h (eq_zero_of_mulVec_eq_zero ha.ne' (dot_self_zero e.symm)))

lemma adj_gram (A : Mat) (v : V) :
    strainOp A (volumeOp A v) = (gram A).det • v := by
  simp only [strainOp,volumeOp,cofactor,op_apply,mulVec_mulVec,mul_adjugate]
  funext i
  simp [mulVec,smul_dotProduct,one_apply,dotProduct]

lemma adj_pos {A : Mat} (ha : 0 < A.det) (v : V) (h : v ≠ 0) : 0 < v ⬝ᵥ volumeOp A v := by
  have hp : 0 < (gram A).det := by rw [gram,det_mul,det_transpose]; exact mul_pos ha ha
  have hn : volumeOp A v ≠ 0 := by
    intro e
    have a := adj_gram A v
    rw [e,map_zero] at a
    exact h ((smul_eq_zero.mp a.symm).resolve_left hp.ne')
  have e := gram_pos ha hn
  rw [adj_gram,dotProduct_smul,smul_eq_mul,dotProduct_comm] at e
  exact pos_of_mul_pos_right e hp.le

variable {p : V} {c u v w : Field}

def physical (hp : Placement p c) : Strain :=
  ⟨strainOp (F c p), volumeOp (F c p),gram_sym _,adj_pos hp.self_of_nhds.2⟩
lemma matches_physical (hp : Placement p c) : Matches p c (physical hp) := ⟨rfl,rfl⟩

/-- An orthogonal eigenpair forces a scalar action on its span. By
symmetry its unit normal is itself an eigenvector. -/
theorem spectra (S : Strain) :
    Simple S.C ∨ (∃ m, Axial S.C m) ∨ Spherical S.C := by
  by_cases h : Simple S.C
  · exact Or.inl h
  unfold Simple at h
  push_neg at h
  obtain ⟨d,n,a,hn,ha,cn,ca,ne⟩ := h
  have hp : 0 < a ⬝ᵥ a := lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg (a i))
    (fun e => ne (dot_self_zero e.symm))
  let t := (Real.sqrt (a ⬝ᵥ a))⁻¹
  let b := t • a
  have hb : b ⬝ᵥ b = 1 := by
    simp only [b,t,smul_dotProduct,dotProduct_smul,smul_eq_mul]
    have hs := Real.sqrt_pos_of_pos hp
    field_simp
  have cb : S.C b = d • b := by rw [show b = t • a from rfl,map_smul,ca,smul_comm]
  let m := cross n b
  have o : ON n b m := complete_pair hn hb (by simp [b,dotProduct_smul,ha])
  let e := m ⬝ᵥ S.C m
  have cm : S.C m = e • m := by
    have x : n ⬝ᵥ S.C m = 0 := by rw [S.symm,cn,smul_dotProduct,o.uw,smul_zero]
    have y : b ⬝ᵥ S.C m = 0 := by rw [S.symm,cb,smul_dotProduct,o.vw,smul_zero]
    simpa only [x,y,zero_smul,zero_add] using o.resolve (S.C m)
  have eq (z : V) : S.C z = d • z + ((e-d)*(m ⬝ᵥ z)) • m := by
    calc
      S.C z = S.C ((n ⬝ᵥ z) • n + (b ⬝ᵥ z) • b + (m ⬝ᵥ z) • m) := congrArg S.C (o.resolve z)
      _ = d • ((n ⬝ᵥ z) • n + (b ⬝ᵥ z) • b + (m ⬝ᵥ z) • m) +
          ((e-d)*(m ⬝ᵥ z)) • m := by
        rw [map_add,map_add,map_smul S.C _ n,map_smul S.C _ b,map_smul S.C _ m,cn,cb,cm]
        module
      _ = _ := by rw [← o.resolve z]
  by_cases hd : d = e
  · exact Or.inr (Or.inr ⟨d,fun z => by simpa [hd] using eq z⟩)
  exact Or.inr (Or.inl ⟨m,o.ww,d,e,hd,eq⟩)

/-- Theorem 6.6, intrinsic single-line statement. -/
theorem theorem6_6 (hp : Placement p c) (hu : UnitField p u) :
    UniversalPair p c u 0 ↔ Affine p c ∧ LineForm p (strainOp (F c p)) u := by
  rw [universal_ti hp (matches_physical hp) hu,line_form_iff hu]
  rfl

theorem ti_simple (hp : Placement p c) (hu : UnitField p u) (s : Simple (strainOp (F c p))) :
    UniversalPair p c u 0 ↔ Affine p c ∧ Uniform p u := by
  rw [universal_ti hp (matches_physical hp) hu,simple_line (S := physical hp) hu s]

theorem ti_axial {m} (hp : Placement p c) (hu : UnitField p u) (s : Axial (strainOp (F c p)) m) :
    UniversalPair p c u 0 ↔ Affine p c ∧ (Uniform p u ∨ Plane p m u) := by
  rw [universal_ti hp (matches_physical hp) hu,axial_line (S := physical hp) hu s]

theorem ti_spherical (hp : Placement p c) (hu : UnitField p u) (s : Spherical (strainOp (F c p))) :
    UniversalPair p c u 0 ↔ Affine p c ∧ ∀ᶠ x in 𝓝 p, Straight u x := by
  rw [universal_ti hp (matches_physical hp) hu,spherical_line (S := physical hp) hu s]

/-- Theorem 7.1. The third axis is computed from the two inputs. -/
theorem theorem7_1 (hp : Placement p c) (hu : UnitField p u) (hv : UnitField p v)
    (ho : ∀ᶠ x in 𝓝 p, u x ⬝ᵥ v x = 0) :
    UniversalPair p c u v ↔ Affine p c ∧
      OrthoForm p (strainOp (F c p)) u v (fun x => cross (u x) (v x)) :=
  universal_ortho hp (matches_physical hp) (frame_pair hu hv ho)

/-- Theorem 8.1. No fixed-opening hypothesis appears here. -/
theorem theorem8_1 (hp : Placement p c) (h : Oblique p u v) :
    UniversalPair p c u v ↔ Affine p c ∧ MonoForm p (strainOp (F c p)) u v :=
  universal_mono hp (matches_physical hp) h

end
end UC
