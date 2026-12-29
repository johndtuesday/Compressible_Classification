import UniversalCompressible.Classification

namespace UC
noncomputable section
open Set Filter Topology
open scoped ContDiff

/-! ## The unreduced equilibrium equations and the geometric lemmas -/
variable {p : V} {u n c : Field} {S : Strain}

/-- Equations (6.2), (7.1), (8.1) on the original placement. -/
def Equations (p : V) (b : Table) :=
  ∀ i, (∀ᶠ x in 𝓝 p, grad (b.val i) x = 0) ∧ Eqm p (b.T i)

theorem universal_equations (hp : Placement p c) (hu : Regular p u) (hn : Regular p n) :
    UniversalPair p c u n ↔ Equations p (material c u n) := by
  let S := physical hp
  have hc := matches_physical hp
  let b := material c u n
  let t := affineTable (F c p) S u n
  have transfer (a : Affine p c) (i) : b.val i =ᶠ[𝓝 p] t.val i :=
    (freeze hp a hc).mono fun _ e => (e i).1
  constructor
  · intro h i
    obtain ⟨a,r⟩ := (universal_reduction hp hc hu hn).mp h
    have e := transfer a i
    refine ⟨const_grad (const_value (c := t.val i p) ?_),Universal.atom h i⟩
    filter_upwards [e,r.scalar i] with x hx hy using hx.trans hy
  · intro h
    have a : Affine p c := by
      apply two_affine hp
      have hz : Eqm p (Columns (F c)) := (eqm_congr (atom_zero hp)).mp (h 0).2
      have hi : ConstantNear p (intensity c) := by
        apply flat (regI hp)
        have g := (h 0).1
        rw [show (material c u n).val 0 = intensity c from funext (atom_intensity _ _ _)] at g
        exact g.mono fun _ he => clm_basis_ext (congrFun he)
      refine ⟨(balance_columns (regF hp)).mp hz,?_⟩
      apply constant_balance_or_scale hp hz hi
    apply (universal_reduction hp hc hu hn).mpr
    refine ⟨a,?_,?_⟩
    · intro i
      apply flat (smooth_list _ _ hu hn i)
      have e := (transfer a i).fderiv (𝕜 := ℝ)
      filter_upwards [e,(h i).1] with x he hx
      exact he.symm.trans (clm_basis_ext (congrFun hx))
    · intro i
      apply (eqm_push (F_inj hp) (reg_list _ _ hu hn i)).mp
      have q : b.T i =ᶠ[𝓝 p] push (D c p) (t.T i) :=
        (freeze hp a hc).mono fun _ he => (he i).2
      exact (eqm_congr q).mp (h i).2
where
  constant_balance_or_scale (hp : Placement p c) (hz : Eqm p (Columns (F c)))
      (hi : ConstantNear p (intensity c)) : Balance p (fun x => intensity c x • F c x) := by
    apply (balance_columns (P := fun x => intensity c x • F c x)
      ((regF hp).scale (regI hp))).mp
    have eq : Columns (fun x => intensity c x • F c x) =ᶠ[𝓝 p]
        intensity c p • Columns (F c) := by
      filter_upwards [hi] with x hx
      rw [Pi.smul_apply]
      unfold Columns
      change (fun j i => (intensity c x • F c x) i j) = _
      rw [hx]; rfl
    apply (eqm_congr eq).mpr
    filter_upwards [hz,(regF hp).near] with x he hr
    rw [div_const hr,he,smul_zero]

/-- Lemma 6.1, including the explicit rank-one representation. When
there is no variation the other alternative gives the zero operator. -/
theorem rank_one (h : UnitField p u) (eq : ∀ᶠ x in 𝓝 p, dy u u x = 0) :
    D u p = 0 ∨ ∃ A B : V, A ≠ 0 ∧ B ≠ 0 ∧ A ⬝ᵥ B = 0 ∧
      u p ⬝ᵥ A = 0 ∧ u p ⬝ᵥ B = 0 ∧ ∀ z, D u p z = (B ⬝ᵥ z) • A := by
  have st := (straight_iff h).mp eq
  have dz := st.self_of_nhds.1
  by_cases q : D u p = 0
  · exact Or.inl q
  right
  have ex : ∃ z, D u p z ≠ 0 := by
    by_contra! e
    exact q (ContinuousLinearMap.ext e)
  obtain ⟨z,hz⟩ := ex
  let a := D u p z
  have ha : 0 < a ⬝ᵥ a := lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg (a i))
    (fun e => hz (dot_self_zero e.symm))
  let v := (Real.sqrt (a ⬝ᵥ a))⁻¹ • a
  have hv : v ⬝ᵥ v = 1 := by
    simp only [v,smul_dotProduct,dotProduct_smul,smul_eq_mul]
    have hs := Real.sqrt_pos_of_pos ha
    field_simp
  have dv : D u p v = 0 := by
    rw [show v = (Real.sqrt (a ⬝ᵥ a))⁻¹ • D u p z from rfl,map_smul,square_zero h.director st,smul_zero]
  have ov : u p ⬝ᵥ v = 0 := by simp [v,a,dotProduct_smul,h.perp]
  let B := cross (u p) v
  have o : ON (u p) v B := complete_pair h.unit hv ov
  have nz : D u p B ≠ 0 := fun e => q (o.axes dz dv e)
  have t := st.self_of_nhds.2
  rw [o.trace,dz,dv,dotProduct_zero,dotProduct_zero,zero_add,zero_add] at t
  refine ⟨D u p B,B,nz,fun he => ?_,(dotProduct_comm _ _).trans t,h.perp _,o.uw,?_⟩
  · have := o.ww; simp [he] at this
  · intro w
    conv_lhs => rw [o.resolve w,map_add,map_add,map_smul,map_smul,dv,map_smul,dz]
    simp

/-- Lemma 6.2 needs only the first squared stretch and the two
tensor equations. The second strain invariant need not be prescribed. -/
theorem principal_at_regular (h : UnitField p u)
    (force : ∀ᶠ x in 𝓝 p, dy u u x = 0)
    (weightedForce : ∀ᶠ x in 𝓝 p, weighted S.C u x = 0)
    (first : ConstantNear p (stretch S u)) (hn : D u p ≠ 0) :
    S.C (u p) = stretch S u p • u p := by
  have g : Gforce S u p = 0 := by
    simp [Gforce,weightedForce.self_of_nhds,(const_grad first).self_of_nhds]
  exact (coupled h.director ((straight_iff h).mp force) g).2.2 hn

end
end UC
