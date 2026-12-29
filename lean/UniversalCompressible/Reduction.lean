import UniversalCompressible.Material

namespace UC
noncomputable section
open Set Filter Topology
open scoped ContDiff

/-! ## Applying the volume tests to all nine entries -/
variable {p : V} {c u n : Field} {S : Strain} {A : Mat} {L : EndV}
abbrev Regular (p : V) (u : Field) := ∀ᶠ x in 𝓝 p, Sm u x
lemma UnitField.reg (h : UnitField p u) : Regular p u := h.mono fun _ a => a.1
lemma regular_zero (p : V) : Regular p 0 := Eventually.of_forall fun _ => contDiffAt_const

lemma reg_list (A : Mat) (S : Strain) (hu : Regular p u) (hn : Regular p n) :
    ∀ i, Reg p ((affineTable A S u n).T i) := by
  have U : Regular p (fun x => S.C (u x)) := hu.mono fun _ h => contDiffAt_const.clm_apply h
  have N : Regular p (fun x => S.C (n x)) := hn.mono fun _ h => contDiffAt_const.clm_apply h
  intro i
  fin_cases i
  · exact reg_tensor _
  · exact reg_tensor _
  · exact reg_tensor _
  · exact reg_outer hu hu
  · exact (reg_outer U hu).add (reg_outer hu U)
  · exact reg_outer hn hn
  · exact (reg_outer N hn).add (reg_outer hn N)
  · exact ((reg_outer hu hn).add (reg_outer hn hu)).scale
      (a := fun x => cosine u n x / 2) ((hu.and hn).mono fun _ h => (sm_dot h.1 h.2).div_const _)
  · exact (show Reg p (0 : Stress) from Eventually.of_forall fun _ _ => contDiffAt_const)

lemma smooth_list (A : Mat) (S : Strain) (hu : Regular p u) (hn : Regular p n) :
    ∀ i, ∀ᶠ x in 𝓝 p, Sm ((affineTable A S u n).val i) x := by
  intro i
  filter_upwards [hu,hn] with x a b
  have U : Sm (fun y => S.C (u y)) x := contDiffAt_const.clm_apply a
  have N : Sm (fun y => S.C (n y)) x := contDiffAt_const.clm_apply b
  fin_cases i
  · exact contDiffAt_const
  · exact contDiffAt_const
  · exact contDiffAt_const
  · exact sm_dot a U
  · exact sm_dot U U
  · exact sm_dot b N
  · exact sm_dot N N
  · exact (sm_dot a b).mul (sm_dot a N)
  · exact (sm_dot a b).pow 2

lemma reg_push {P : Stress} (L : EndV) (r : Reg p P) : Reg p (push L P) :=
  r.mono fun _ h i => contDiffAt_const.clm_apply (h i)

lemma piola_reduce (hi : Function.Injective L) (hu : Regular p u) (hn : Regular p n) :
    Universal p (Piola L (affineTable A S u n)) ↔ Reduced p (affineTable A S u n) := by
  have r := reg_list A S hu hn
  have e : (Piola L (affineTable A S u n)).T 2 =ᶠ[𝓝 p] tensor (L.comp S.J) := EventuallyEq.rfl
  rw [volume_reduction (b := Piola L (affineTable A S u n)) (fun i => reg_push L (r i)) (smooth_list A S hu hn)
    (Eventually.of_forall fun _ => rfl) (show Function.Injective (L.comp S.J) from
      hi.comp (J_inj S)) e]
  exact ⟨fun h => ⟨h.scalar,fun i => (eqm_push hi (r i)).mp (h.atom i)⟩,
    fun h => ⟨h.scalar,fun i => (eqm_push hi (r i)).mpr (h.atom i)⟩⟩

theorem universal_reduction (hp : Placement p c) (hc : Matches p c S)
    (hu : Regular p u) (hn : Regular p n) :
    UniversalPair p c u n ↔ Affine p c ∧ Reduced p (affineTable (F c p) S u n) := by
  constructor
  · intro h
    have a := placement_of_universal hp h
    exact ⟨a,(piola_reduce (F_inj hp) hu hn).mp ((universal_freeze hp a hc).mp h)⟩
  · rintro ⟨a,b⟩
    exact (universal_freeze hp a hc).mpr ((piola_reduce (F_inj hp) hu hn).mpr b)

lemma eqm_outer (hu : Regular p u) : Eqm p (outer u u) ↔ ∀ᶠ x in 𝓝 p, dy u u x = 0 :=
  eventually_congr (hu.mono fun _ h => by rw [div_outer h h])

lemma eqm_wt (C : EndV) (hu : UnitField p u) :
    Eqm p (wt C u) ↔ ∀ᶠ x in 𝓝 p, weighted C u x = 0 :=
  eventually_congr (hu.eventually_nhds.mono fun _ h => by rw [div_wt C h])

def obliqueAtom (u n : Field) := scaleP (fun x => cosine u n x / 2) (duo u n)

lemma eqm_mixed (h : Oblique p u n) (a : ConstantNear p (cosine u n)) :
    Eqm p (obliqueAtom u n) ↔ ∀ᶠ x in 𝓝 p, mixed u n x = 0 := by
  have e : obliqueAtom u n =ᶠ[𝓝 p] (cosine u n p / 2) • duo u n := by
    filter_upwards [a] with x hx
    simp only [obliqueAtom,scaleP,Pi.smul_apply,hx]
  rw [eqm_congr e,eqm_scale (reg_duo h.first h.second) (div_ne_zero h.nonzero (by norm_num))]
  apply eventually_congr
  filter_upwards [h.first.eventually_nhds,h.second.eventually_nhds] with x hu hn
  rw [div_duo hu hn]

lemma Reduced.line1 (hu : UnitField p u) (r : Reduced p (affineTable A S u n)) :
    LineEq p S u :=
  ⟨r.scalar 3,r.scalar 4,(eqm_outer hu.reg).mp (r.atom 3),(eqm_wt _ hu).mp (r.atom 4)⟩

lemma Reduced.line2 (hn : UnitField p n) (r : Reduced p (affineTable A S u n)) :
    LineEq p S n :=
  ⟨r.scalar 5,r.scalar 6,(eqm_outer hn.reg).mp (r.atom 5),(eqm_wt _ hn).mp (r.atom 6)⟩

lemma eqm_tensor (L : EndV) : Eqm p (tensor L) := (constant_stress (P := tensor L)
  (A := fun i => L (basisVector i)) EventuallyEq.rfl).2

lemma assemble (hu : UnitField p u) (a : LineEq p S u)
    (b : ConstantNear p (stretch S n)) (d : ConstantNear p (stretch2 S n))
    (e : Eqm p (outer n n)) (g : Eqm p (wt S.C n)) (z : ConstantNear p (crossStretch S u n))
    (q : ConstantNear p (angle u n)) (m : Eqm p (obliqueAtom u n)) :
    Reduced p (affineTable A S u n) := by
  constructor
  · intro i
    fin_cases i
    · exact Eventually.of_forall fun _ => rfl
    · exact Eventually.of_forall fun _ => rfl
    · exact Eventually.of_forall fun _ => rfl
    · exact a.first
    · exact a.second
    · exact b
    · exact d
    · exact z
    · exact q
  · intro i
    fin_cases i
    · exact eqm_tensor _
    · exact eqm_tensor _
    · exact eqm_tensor _
    · exact (eqm_outer hu.reg).mpr a.force
    · exact (eqm_wt _ hu).mpr a.weightedForce
    · exact e
    · exact g
    · exact m
    · exact (constant_stress (A := 0) EventuallyEq.rfl).2

lemma inactive_mixed (a : ∀ᶠ x in 𝓝 p, u x ⬝ᵥ n x = 0) :
    ConstantNear p (crossStretch S u n) ∧ ConstantNear p (angle u n) ∧ Eqm p (obliqueAtom u n) := by
  refine ⟨const_value (c := 0) ?_,const_value (c := 0) ?_,(constant_stress (A := 0) ?_).2⟩
  · filter_upwards [a] with x hx; simp [crossStretch,cosine,hx]
  · filter_upwards [a] with x hx; simp [angle,cosine,hx]
  · filter_upwards [a] with x hx; simp [obliqueAtom,scaleP,cosine,hx]

theorem ti_reduce (hu : UnitField p u) : Reduced p (affineTable A S u 0) ↔ LineEq p S u := by
  refine ⟨fun h => h.line1 hu,fun h => ?_⟩
  have e := inactive_mixed (p := p) (S := S) (u := u) (n := 0)
    (Eventually.of_forall fun _ => dotProduct_zero _)
  apply assemble hu h _ _ _ _ e.1 e.2.1 e.2.2
  · exact Eventually.of_forall fun _ => rfl
  · exact Eventually.of_forall fun _ => rfl
  · exact (constant_stress (A := 0) (Eventually.of_forall fun _ => by funext i; simp [outer])).2
  · exact (constant_stress (A := 0) (Eventually.of_forall fun _ => by
      ext; simp [wt,outer])).2

theorem ortho_reduce {w} (f : Frame p u n w) :
    Reduced p (affineTable A S u n) ↔ OrthoEq p S u n := by
  refine ⟨fun h => ⟨h.line1 f.first,h.line2 f.rot.first⟩,?_⟩
  rintro ⟨a,b⟩
  have e := inactive_mixed (S := S) (u := u) (n := n) (f.on.mono fun _ hx => hx.uv)
  exact assemble f.first a b.first b.second ((eqm_outer f.rot.first.reg).mpr b.force)
    ((eqm_wt _ f.rot.first).mpr b.weightedForce) e.1 e.2.1 e.2.2

theorem mono_reduce (h : Oblique p u n) :
    Reduced p (affineTable A S u n) ↔ MonoEq p S u n := by
  constructor
  · intro r
    exact ⟨r.line1 h.first,r.line2 h.second,r.scalar 8,r.scalar 7,
      (eqm_mixed h ((opening_iff h).mp (r.scalar 8))).mp (r.atom 7)⟩
  · intro r
    exact assemble h.first r.first r.second.first r.second.second
      ((eqm_outer h.second.reg).mpr r.second.force) ((eqm_wt _ h.second).mpr r.second.weightedForce)
      r.coupling r.opening ((eqm_mixed h ((opening_iff h).mp r.opening)).mpr r.mix)

theorem universal_ti (hp : Placement p c) (hc : Matches p c S) (hu : UnitField p u) :
    UniversalPair p c u 0 ↔ Affine p c ∧ LineEq p S u := by
  rw [universal_reduction hp hc hu.reg (regular_zero p),ti_reduce hu]

theorem universal_ortho {w} (hp : Placement p c) (hc : Matches p c S) (f : Frame p u n w) :
    UniversalPair p c u n ↔ Affine p c ∧ OrthoForm p S.C u n w := by
  rw [universal_reduction hp hc f.first.reg f.rot.first.reg,ortho_reduce f,orthotropic f]

theorem universal_mono (hp : Placement p c) (hc : Matches p c S) (h : Oblique p u n) :
    UniversalPair p c u n ↔ Affine p c ∧ MonoForm p S.C u n := by
  rw [universal_reduction hp hc h.first.reg h.second.reg,mono_reduce h,monoclinic h]

end
end UC
