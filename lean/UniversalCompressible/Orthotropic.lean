import UniversalCompressible.Continuation

namespace UC
noncomputable section
open Set Filter Topology
open scoped ContDiff

/-! ## The layered frame and the five tests (Theorem 7.1) -/
variable {p m : V} {u v w : Field} {S : Strain} {C : EndV}

def Compatible (C : EndV) (m : V) := ∃ d : ℝ, ∀ z : V, m ⬝ᵥ z = 0 → C z = d • z
def About (p : V) (C : EndV) (u v w : Field) :=
  Uniform p u ∧ Plane p (u p) v ∧ Plane p (u p) w ∧ Compatible C (u p)
def Rigid (p : V) (u v w : Field) := Uniform p u ∧ Uniform p v ∧ Uniform p w
def OrthoForm (p : V) (C : EndV) (u v w : Field) :=
  Rigid p u v w ∨ About p C u v w ∨ About p C v w u ∨ About p C w u v
def OrthoEq (p : V) (S : Strain) (u v : Field) := LineEq p S u ∧ LineEq p S v

lemma compatible_of_turn (h : UnitField p u) (hm : m ⬝ᵥ m = 1) (q : Plane p m u)
    (hn : ¬Uniform p u) (he : EigenField p C u) : Compatible C m := by
  obtain ⟨d,hd⟩ := he
  obtain ⟨x,hx,hu,hq,hy⟩ := ((moving (h.mono fun _ a => a.1) hn).and_eventually
    (h.eventually_nhds.and (q.2.eventually_nhds.and hd.eventually_nhds))).exists
  have ux : UnitField x u := hu
  have o := complete_pair hm ux.unit hq.self_of_nhds
  have ex : ∃ t, D u x t ≠ 0 := by
    by_contra! e
    exact hx (ContinuousLinearMap.ext e)
  obtain ⟨t,ht⟩ := ex
  have a : m ⬝ᵥ D u x t = 0 := by
    simpa [D] using orthD (u := fun _ => m) contDiffAt_const ux.sm hq t
  let k := cross m (u x) ⬝ᵥ D u x t
  have hk : D u x t = k • cross m (u x) := by
    simpa only [a,ux.perp,zero_smul,zero_add] using o.resolve (D u x t)
  have y : C (D u x t) = d • D u x t := DFunLike.congr_fun (eigen_D ux.sm hy) t
  have kn : k ≠ 0 := fun z => ht (by rw [hk,z,zero_smul])
  have e : C (cross m (u x)) = d • cross m (u x) := by
    rw [hk,map_smul,smul_comm d k] at y
    exact sub_eq_zero.mp ((smul_eq_zero.mp (by rw [smul_sub,y,sub_self] : k • (C (cross m (u x)) - d • cross m (u x)) = 0)).resolve_left kn)
  refine ⟨d,fun z hz => ?_⟩
  rw [o.resolve z,hz,zero_smul,zero_add,map_add,map_smul,map_smul,hy.self_of_nhds,e]
  module

lemma compatible_line (h : UnitField p u) (hm : m ⬝ᵥ m = 1) (q : Plane p m u)
    (hc : Compatible S.C m) : LineEq p S u := by
  obtain ⟨d,hd⟩ := hc
  apply form_eq h
  refine ⟨?_, Or.inr ⟨d,q.2.mono fun _ hx => hd _ hx⟩⟩
  exact (h.eventually_nhds.and (q.1.eventually_nhds.and q.2.eventually_nhds)).mono
    fun _ hx => planar_straight hx.1 hm hx.2

lemma uniform_line (h : UnitField p u) (a : Uniform p u) : LineEq p S u :=
  form_eq h ⟨uniform_straight a,Or.inl a⟩

lemma Frame.rigid (f : Frame p u v w) (a : Uniform p u) (b : Uniform p v) : Uniform p w := by
  apply fixed_of_D f.rot.rot.first
  filter_upwards [f.near,fixedD a,fixedD b] with x hx ha hb
  apply ContinuousLinearMap.ext
  intro t
  have i : u x ⬝ᵥ D w x t = 0 := by simpa [ha] using hx.rot.rot.skew t
  have j : v x ⬝ᵥ D w x t = 0 := by simpa [hb] using hx.rot.skew t
  simpa only [i,j,hx.rot.rot.first.perp,zero_smul,zero_add] using hx.atP.resolve (D w x t)

lemma turn_or_fixed (f : Flow p u v w) (hu : Uniform p u) (ev : LineEq p S v) :
    Rigid p u v w ∨ About p S.C u v w := by
  by_cases hv : Uniform p v
  · exact Or.inl ⟨hu,hv,f.toFrame.rigid hu hv⟩
  obtain ⟨q,r⟩ := f.planes hu
  exact Or.inr ⟨hu,q,r,compatible_of_turn f.rot.first f.atP.uu q hv
    (((line_form_iff f.rot.first).mp ev).2.resolve_left hv)⟩

lemma about_eq (f : Frame p u v w) (h : About p S.C u v w) :
    LineEq p S u ∧ LineEq p S v ∧ LineEq p S w :=
  ⟨uniform_line f.first h.1,compatible_line f.rot.first f.atP.uu h.2.1 h.2.2.2,
    compatible_line f.rot.rot.first f.atP.uu h.2.2.1 h.2.2.2⟩

theorem orthotropic (f : Frame p u v w) : OrthoEq p S u v ↔ OrthoForm p S.C u v w := by
  constructor
  · rintro ⟨a,b⟩
    have g := makeFlow f ((straight_iff f.first).mp a.force) ((straight_iff f.rot.first).mp b.force)
    rcases fixed_axis g with hu | hv | hw
    · exact (turn_or_fixed g hu b).imp_right Or.inl
    · rcases turn_or_fixed g.swap hv a with h|h
      · exact Or.inl ⟨h.2.1,h.1,h.2.2⟩
      exact Or.inr (Or.inr (Or.inl ⟨h.1,h.2.2.1,h.2.1,h.2.2.2⟩))
    · rcases turn_or_fixed g.rot.rot hw a with h|h
      · exact Or.inl ⟨h.2.1,h.2.2,h.1⟩
      exact Or.inr (Or.inr (Or.inr h))
  · rintro (h|h|h|h)
    · exact ⟨uniform_line f.first h.1,uniform_line f.rot.first h.2.1⟩
    · exact ⟨(about_eq f h).1,(about_eq f h).2.1⟩
    · exact ⟨(about_eq f.rot h).2.2,(about_eq f.rot h).1⟩
    · exact (about_eq f.rot.rot h).2

lemma simple_excludes (h : Simple C) (hm : m ⬝ᵥ m = 1) (hc : Compatible C m) : False := by
  obtain ⟨a,b,o⟩ := unit_complete hm
  obtain ⟨d,hd⟩ := hc
  have e := h d a b o.vv o.vw (hd _ o.uv) (hd _ o.uw)
  have := o.ww
  simp [e] at this

/-- With one simple stretch the profile normal must span the simple axis. -/
theorem compatible_axial {n : V} (h : Axial C m) (hn : n ⬝ᵥ n = 1) :
    Compatible C n ↔ ∃ t : ℝ, m = t • n := by
  obtain ⟨hm,d,e,hde,H⟩ := h
  constructor
  · rintro ⟨l,hl⟩
    obtain ⟨a,b,o⟩ := unit_complete hn
    have par (z : V) (hz : n ⬝ᵥ z = 0) : (l-d) • z = ((e-d)*(m ⬝ᵥ z)) • m := by
      rw [sub_smul,← hl z hz,H]; abel
    have eq : l-d = 0 := by
      by_contra q
      have aa : a = ((l-d)⁻¹ * ((e-d)*(m ⬝ᵥ a))) • m := by
        rw [mul_smul,← par _ o.uv,inv_smul_smul₀ q]
      have bb : b = ((l-d)⁻¹ * ((e-d)*(m ⬝ᵥ b))) • m := by
        rw [mul_smul,← par _ o.uw,inv_smul_smul₀ q]
      have x := o.vw
      rw [aa,bb,smul_dotProduct,dotProduct_smul,hm,smul_eq_mul,smul_eq_mul,mul_one] at x
      rcases mul_eq_zero.mp x with hx|hx
      · have := o.vv; rw [aa,hx,zero_smul,zero_dotProduct] at this; norm_num at this
      · have := o.ww; rw [bb,hx,zero_smul,zero_dotProduct] at this; norm_num at this
    have z (v : V) (hv : n ⬝ᵥ v = 0) : v ⬝ᵥ m = 0 := by
      have t := par v hv
      rw [eq,zero_smul] at t
      rw [dotProduct_comm]
      exact (mul_eq_zero.mp ((smul_eq_zero.mp t.symm).resolve_right
        (fun e => by simp [e] at hm))).resolve_left (sub_ne_zero.mpr hde.symm)
    exact ⟨_,by simpa only [z _ o.uv,z _ o.uw,zero_smul,add_zero] using o.resolve m⟩
  · rintro ⟨t,rfl⟩
    exact ⟨d,fun z hz => by simp [H,smul_dotProduct,hz]⟩

lemma compatible_spherical (h : Spherical C) (n : V) : Compatible C n := by
  obtain ⟨d,hd⟩ := h
  exact ⟨d,fun z _ => hd z⟩

/-! The remaining calculation is pointwise. When the third axis is
stationary, the first derivatives of the other dyads cancel. -/

lemma G_stationary (h : D u p = 0) (hu : Sm u p) (S : Strain) : Gforce S u p = 0 := by
  have g : grad (stretch S u) p = 0 := by
    apply dot_ext
    intro t
    simp [stretch_dir hu,h]
  simp [Gforce,weighted,dy,h,g,zero_tr]

lemma G_cancel (f : Flow p u v w) (h : D w p = 0) (S : Strain) :
    Gforce S u p + Gforce S v p = 0 := by
  let k := fun z => v p ⬝ᵥ D u p z
  have A (t) : D u p t = k t • v p := by
    have a : w p ⬝ᵥ D u p t = 0 := by simpa [h] using f.rot.rot.skew t
    simpa only [a,f.first.perp,zero_smul,zero_add,add_zero] using f.atP.resolve (D u p t)
  have B (t) : D v p t = (-k t) • u p := by
    have a : w p ⬝ᵥ D v p t = 0 := by simpa [h] using f.rot.skew t
    have b : u p ⬝ᵥ D v p t = -k t := eq_neg_of_add_eq_zero_left (f.skew t)
    simpa only [a,b,f.rot.first.perp,zero_smul,add_zero] using f.atP.resolve (D v p t)
  have g : grad (stretch S u) p + grad (stretch S v) p = 0 := by
    apply dot_ext
    intro t
    rw [dotProduct_add,stretch_dir f.first.sm,stretch_dir f.rot.first.sm,A,B,
      dotProduct_smul,dotProduct_smul,smul_eq_mul,smul_eq_mul,← S.symm,dotProduct_comm (u p),
      dotProduct_zero]
    ring
  have l (t) : ∑ i, t i * k (basisVector i) = k t := by
    unfold k
    conv_rhs => rw [← expand (D u p) t]
    simp only [Fin.sum_univ_three,dotProduct_add,dotProduct_smul,smul_eq_mul]
  have ta : tr (S.C.comp (D u p)) = k (S.C (v p)) := by
    rw [← l]
    unfold tr
    apply Finset.sum_congr rfl
    intro i _
    simp [A,mul_comm]
  have tb : tr (S.C.comp (D v p)) = -k (S.C (u p)) := by
    rw [← l,← Finset.sum_neg_distrib]
    unfold tr
    apply Finset.sum_congr rfl
    intro i _
    simp [B,mul_comm]
  have du := (dyad_iff f.first).mpr f.a.self_of_nhds
  have dv := (dyad_iff f.rot.first).mpr f.b.self_of_nhds
  unfold Gforce weighted
  rw [add_add_add_comm, ← map_add, g,du,dv,ta,tb,A,B,map_zero,map_zero]
  module

def OrthoTests (p : V) (S : Strain) (u v : Field) :=
  (∀ᶠ x in 𝓝 p, dy u u x = 0) ∧ (∀ᶠ x in 𝓝 p, dy v v x = 0) ∧
  ∀ᶠ x in 𝓝 p, Gforce S u x + (2 : ℝ) • Gforce S v x = 0

theorem ortho_tests (f : Frame p u v w) : OrthoTests p S u v ↔ OrthoEq p S u v := by
  constructor
  · rintro ⟨a,b,e⟩
    have g := makeFlow f ((straight_iff f.first).mp a) ((straight_iff f.rot.first).mp b)
    have pair : ∀ᶠ x in 𝓝 p, Gforce S u x = 0 ∧ Gforce S v x = 0 := by
      filter_upwards [g.near,e] with x hx he
      have z : Gforce S v x = 0 := by
        rcases hx.stationary with q|q|q
        · rw [G_stationary q hx.first.sm,zero_add] at he
          exact (smul_eq_zero.mp he).resolve_left (by norm_num)
        · exact G_stationary q hx.rot.first.sm S
        · have t := G_cancel hx q S
          rw [two_smul,← add_assoc,t,zero_add] at he
          exact he
      exact ⟨by simpa [z] using he,z⟩
    exact ⟨(line_tests_iff f.first).mp ⟨a,pair.mono fun _ h => h.1⟩,
      (line_tests_iff f.rot.first).mp ⟨b,pair.mono fun _ h => h.2⟩⟩
  · rintro ⟨a,b⟩
    refine ⟨a.force,b.force,?_⟩
    filter_upwards [a.tests.2,b.tests.2] with x hx hy
    simp [hx,hy]

end
end UC
