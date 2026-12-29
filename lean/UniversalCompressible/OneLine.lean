import UniversalCompressible.Planes

namespace UC
noncomputable section
open Set Filter Topology
open scoped ContDiff

/-! ## Theorem 6.6 in the affine reference body -/

def ConstantNear {E : Type} (p : V) (f : V → E) := ∀ᶠ x in 𝓝 p, f x = f p

lemma const_value {E : Type} {p : V} {f : V → E} {c : E} (h : ∀ᶠ x in 𝓝 p, f x = c) :
    ConstantNear p f := h.mono fun _ e => e.trans h.self_of_nhds.symm

lemma const_grad {p f} (h : ConstantNear p f) : ∀ᶠ x in 𝓝 p, grad f x = 0 := by
  filter_upwards [h.eventually_nhds] with x hx
  funext i
  change fderiv ℝ f x (basisVector i) = 0
  rw [(show f =ᶠ[𝓝 x] fun _ => f p from hx).fderiv_eq]
  simp

def stretch2 (S : Strain) (u : Field) (x : V) := S.C (u x) ⬝ᵥ S.C (u x)

/-- Equation (6.3). -/
structure LineEq (p : V) (S : Strain) (u : Field) : Prop where
  first : ConstantNear p (stretch S u)
  second : ConstantNear p (stretch2 S u)
  force : ∀ᶠ x in 𝓝 p, dy u u x = 0
  weightedForce : ∀ᶠ x in 𝓝 p, weighted S.C u x = 0

def LineTests (p : V) (S : Strain) (u : Field) :=
  (∀ᶠ x in 𝓝 p, dy u u x = 0) ∧ ∀ᶠ x in 𝓝 p, Gforce S u x = 0

def EigenField (p : V) (C : EndV) (u : Field) :=
  ∃ d : ℝ, ∀ᶠ x in 𝓝 p, C (u x) = d • u x

def LineForm (p : V) (C : EndV) (u : Field) :=
  (∀ᶠ x in 𝓝 p, Straight u x) ∧ (Uniform p u ∨ EigenField p C u)

variable {p m : V} {u : Field} {S : Strain}

lemma straight_iff (h : UnitField p u) :
    (∀ᶠ x in 𝓝 p, dy u u x = 0) ↔ ∀ᶠ x in 𝓝 p, Straight u x :=
  eventually_congr (h.eventually_nhds.mono fun _ hx => dyad_iff hx)

lemma LineEq.tests (h : LineEq p S u) : LineTests p S u := by
  refine ⟨h.force,?_⟩
  filter_upwards [const_grad h.first,h.weightedForce] with x he hw
  simp [Gforce,he,hw]

lemma eigen_D {C : EndV} {d : ℝ} (h : Sm u p)
    (he : ∀ᶠ y in 𝓝 p, C (u y) = d • u y) :
    C.comp (D u p) = d • D u p := by
  have e := (show (fun y => C (u y)) =ᶠ[𝓝 p] fun y => d • u y from he).fderiv_eq (𝕜 := ℝ)
  rw [← compD h]; unfold D; rw [e, fderiv_const_smul (diff h)]

lemma moving {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : V → E} (h : ∀ᶠ x in 𝓝 p, Sm f x) (hn : ¬ ConstantNear p f) :
    ∃ᶠ x in 𝓝 p, fderiv ℝ f x ≠ 0 :=
  not_eventually.mp fun he => hn (flat h he)

/-- Continue the strain equation across *all* stationary points.
The derivative of the residual vanishes there even when the regular set
does not approach a given point. -/
theorem tests_form (h : UnitField p u) (ht : LineTests p S u) : LineForm p S.C u := by
  have hs := (straight_iff h).mp ht.1
  refine ⟨hs,?_⟩
  by_cases hu : Uniform p u
  · exact Or.inl hu
  have reg := h.mono fun _ hx => hx.1
  have g := h.eventually_nhds.and (hs.eventually_nhds.and ht.2)
  have hg : ∀ᶠ x in 𝓝 p, grad (stretch S u) x = 0 :=
    g.mono fun _ hx => (coupled (UnitField.director hx.1) hx.2.1 hx.2.2).1
  let d := stretch S u p
  have st : ConstantNear p (stretch S u) := by
    apply flat (reg.mono fun _ hx => sm_dot hx (contDiffAt_const.clm_apply hx))
    filter_upwards [hg] with x hx
    exact clm_basis_ext (congrFun hx)
  have he : ∀ᶠ x in 𝓝 p, D u x ≠ 0 → S.C (u x) = d • u x := by
    filter_upwards [g,st] with x hx hx' hn
    exact ((coupled (UnitField.director hx.1) hx.2.1 hx.2.2).2.2 hn).trans
      (by rw [hx'])
  let R := fun x => S.C (u x) - d • u x
  have hr : ∀ᶠ x in 𝓝 p, R x = R p := by
    apply flat (reg.mono fun _ hx =>
      (contDiffAt_const.clm_apply hx).sub (contDiffAt_const.smul hx))
    filter_upwards [reg,he.eventually_nhds] with x hx hy
    by_cases z : D u x = 0
    · have a : Sm (fun y => S.C (u y)) x := contDiffAt_const.clm_apply hx
      have b : Sm (fun y => d • u y) x := contDiffAt_const.smul hx
      rw [fderiv_sub (diff a) (diff b), fderiv_const_smul (diff hx)]
      change D (fun y => S.C (u y)) x - d • D u x = 0
      rw [compD hx,z]
      simp
    · have e : R =ᶠ[𝓝 x] fun _ => 0 := by
        filter_upwards [hy,(smoothD hx).continuousAt.eventually_ne z] with y hy' hz
        exact sub_eq_zero.mpr (hy' hz)
      rw [e.fderiv_eq]; simp
  obtain ⟨x,hx,hf,hrx⟩ := ((moving reg hu).and_eventually (he.and hr)).exists
  have e : R p = 0 := hrx.symm.trans (sub_eq_zero.mpr (hf hx))
  exact Or.inr ⟨d,hr.mono fun _ hy => sub_eq_zero.mp (hy.trans e)⟩

lemma zero_tr : tr 0 = 0 := by simp [tr]
lemma tr_scale (a : ℝ) (A : EndV) : tr (a • A) = a * tr A := by
  simp [tr,Finset.mul_sum]

lemma uniform_straight (h : Uniform p u) : ∀ᶠ x in 𝓝 p, Straight u x :=
  (fixedD h).mono fun _ hx => by simp [Straight,hx,zero_tr]

lemma weight_zero {C : EndV} (h : UnitField p u) (hf : LineForm p C u) :
    ∀ᶠ x in 𝓝 p, weighted C u x = 0 := by
  have dy0 := (straight_iff h).mpr hf.1
  rcases hf.2 with e | ⟨d,e⟩
  · filter_upwards [dy0,fixedD e] with x ha hb
    simp [weighted,ha,hb,zero_tr]
  · filter_upwards [dy0,h,hf.1,e.eventually_nhds] with x ha hx hb hc
    simp [weighted,ha,eigen_D hx.1 hc,hc.self_of_nhds,hb.1,tr_scale,hb.2]

lemma form_eq (h : UnitField p u) (hf : LineForm p S.C u) : LineEq p S u := by
  have hi : ConstantNear p (stretch S u) ∧ ConstantNear p (stretch2 S u) := by
    rcases hf.2 with e | ⟨d,e⟩
    · exact ⟨e.mono fun _ he => by simp [stretch,he],e.mono fun _ he => by simp [stretch2,he]⟩
    · constructor
      · apply const_value (c := d)
        filter_upwards [e,h] with x he hx
        simp [stretch,he,dotProduct_smul,hx.2]
      · apply const_value (c := d*d)
        filter_upwards [e,h] with x he hx
        simp [stretch2,he,dotProduct_smul,smul_dotProduct,hx.2]
  exact ⟨hi.1,hi.2,(straight_iff h).mpr hf.1,weight_zero h hf⟩

theorem line_tests_iff (h : UnitField p u) : LineTests p S u ↔ LineEq p S u :=
  ⟨fun ht => form_eq h (tests_form h ht), LineEq.tests⟩

theorem line_form_iff (h : UnitField p u) : LineEq p S u ↔ LineForm p S.C u :=
  ⟨fun he => tests_form h he.tests, form_eq h⟩

/-- Intrinsic spectral descriptions. Simple means there is no independent
orthogonal pair of eigenvectors for a single eigenvalue. -/
def Simple (C : EndV) := ∀ (d : ℝ) (n a : V), n ⬝ᵥ n = 1 → n ⬝ᵥ a = 0 →
  C n = d • n → C a = d • a → a = 0

def Axial (C : EndV) (m : V) := m ⬝ᵥ m = 1 ∧ ∃ d e : ℝ, d ≠ e ∧
  ∀ z : V, C z = d • z + ((e-d)*(m ⬝ᵥ z)) • m

def Spherical (C : EndV) := ∃ d : ℝ, ∀ z : V, C z = d • z

theorem simple_line (h : UnitField p u) (s : Simple S.C) :
    LineEq p S u ↔ Uniform p u := by
  rw [line_form_iff h]
  refine ⟨fun hf => ?_,fun hu => ⟨uniform_straight hu,Or.inl hu⟩⟩
  rcases hf.2 with hu | ⟨d,e⟩
  · exact hu
  apply fixed_of_D h
  filter_upwards [h.eventually_nhds,e.eventually_nhds] with x hx he
  have ux : UnitField x u := hx
  apply ContinuousLinearMap.ext
  intro v
  exact s d _ _ ux.unit (ux.perp v) he.self_of_nhds (DFunLike.congr_fun (eigen_D ux.sm he) v)

lemma axial_eigen {C : EndV} (s : Axial C m) (h : ∀ᶠ x in 𝓝 p, m ⬝ᵥ u x = 0) :
    EigenField p C u := by
  obtain ⟨_,d,e,_,f⟩ := s
  refine ⟨d,?_⟩
  filter_upwards [h] with x hx
  simp [f,hx]

lemma axial_normal {C : EndV} (s : Axial C m) (h : UnitField p u)
    (he : EigenField p C u) (hn : ¬Uniform p u) : ∀ᶠ x in 𝓝 p, m ⬝ᵥ u x = 0 := by
  obtain ⟨hm,d,e,hde,f⟩ := s
  obtain ⟨l,g⟩ := he
  by_cases r : d = l
  · subst l
    filter_upwards [g] with x hx
    rw [f,add_eq_left] at hx
    exact (mul_eq_zero.mp ((smul_eq_zero.mp hx).resolve_right
      (by intro z; have := hm; simp [z] at this))).resolve_left (sub_ne_zero.mpr hde.symm)
  have par (v : V) (hv : C v = l • v) : ∃ t : ℝ, v = t • m := by
    refine ⟨(l-d)⁻¹ * ((e-d)*(m ⬝ᵥ v)),?_⟩
    have hh : (l-d) • v = ((e-d)*(m ⬝ᵥ v)) • m := by
      rw [sub_smul,← hv,f]; abel
    rw [mul_smul,← hh,inv_smul_smul₀ (sub_ne_zero.mpr (Ne.symm r))]
  apply False.elim
  apply hn
  apply fixed_of_D h
  filter_upwards [g.eventually_nhds,h.eventually_nhds] with x hx hu
  have ux : UnitField x u := hu
  obtain ⟨t,ht⟩ := par _ hx.self_of_nhds
  have ht0 : t ≠ 0 := by
    intro z
    have := ux.unit
    simp [ht,z] at this
  apply ContinuousLinearMap.ext
  intro v
  obtain ⟨k,hk⟩ := par (D u x v) (DFunLike.congr_fun (eigen_D ux.sm hx) v)
  have a := ux.perp v
  rw [hk,ht,smul_dotProduct,dotProduct_smul,hm] at a
  simp [ht0] at a
  simp [hk,a]

theorem axial_line (h : UnitField p u) (s : Axial S.C m) :
    LineEq p S u ↔ Uniform p u ∨ Plane p m u := by
  rw [line_form_iff h]
  constructor
  · intro hf
    by_cases q : Uniform p u
    · exact Or.inl q
    exact Or.inr (straight_planar h s.1 (axial_normal s h (hf.2.resolve_left q) q) hf.1)
  · rintro (q|q)
    · exact ⟨uniform_straight q,Or.inl q⟩
    exact ⟨(h.eventually_nhds.and (q.1.eventually_nhds.and q.2.eventually_nhds)).mono
      fun _ hx => planar_straight hx.1 s.1 hx.2, Or.inr (axial_eigen s q.2)⟩

theorem spherical_line (h : UnitField p u) (s : Spherical S.C) :
    LineEq p S u ↔ ∀ᶠ x in 𝓝 p, Straight u x := by
  obtain ⟨d,hd⟩ := s
  rw [line_form_iff h]
  exact ⟨And.left,fun hs => ⟨hs,Or.inr ⟨d,Eventually.of_forall fun _ => hd _⟩⟩⟩

end
end UC
