import UniversalCompressible.Orthotropic

namespace UC
noncomputable section
open Set Filter Topology
open scoped ContDiff

/-! ## The opening and the mixed equation (§8)
The second oblique field is called n. It is an input independent of u.
The auxiliary fields v,w are constructed after detecting the opening.
-/
variable {p m : V} {u v w n : Field} {S : Strain}

def cosine (u n : Field) := fun x => u x ⬝ᵥ n x
def angle (u n : Field) := fun x => (cosine u n x)^2
def mixed (u n : Field) (x : V) := dy u n x + dy n u x
def crossStretch (S : Strain) (u n : Field) (x : V) :=
  cosine u n x * (u x ⬝ᵥ S.C (n x))

structure Oblique (p : V) (u n : Field) : Prop where
  first : UnitField p u
  second : UnitField p n
  lower : 0 < angle u n p
  upper : angle u n p < 1

lemma Oblique.nonzero (h : Oblique p u n) : cosine u n p ≠ 0 := by
  intro he
  have := h.lower
  simp [angle,he] at this

theorem opening_iff (h : Oblique p u n) :
    ConstantNear p (angle u n) ↔ ConstantNear p (cosine u n) := by
  constructor
  · intro ha
    have c : ContinuousAt (cosine u n) p := (sm_dot h.first.sm h.second.sm).continuousAt
    have e : cosine u n p ≠ -cosine u n p := fun z => h.nonzero (by linarith)
    filter_upwards [ha,c.eventually_ne e] with x hx he
    exact (sq_eq_sq_iff_eq_or_eq_neg.mp hx).resolve_right he
  · intro he
    exact he.mono fun _ hx => by simp [angle,hx]

lemma cross_sm {x} (a : Sm u x) (b : Sm v x) : Sm (fun y => cross (u y) (v y)) x := by
  have U := contDiffAt_pi.mp a
  have V' := contDiffAt_pi.mp b
  apply contDiffAt_pi.mpr
  intro i
  fin_cases i
  · exact ((U 1).mul (V' 2)).sub ((U 2).mul (V' 1))
  · exact ((U 2).mul (V' 0)).sub ((U 0).mul (V' 2))
  · exact ((U 0).mul (V' 1)).sub ((U 1).mul (V' 0))

lemma frame_pair (a : UnitField p u) (b : UnitField p v)
    (e : ∀ᶠ x in 𝓝 p, u x ⬝ᵥ v x = 0) : Frame p u v (fun y => cross (u y) (v y)) :=
  ⟨(a.and b).mono fun _ h => ⟨h.1.1,h.2.1,cross_sm h.1.1 h.2.1⟩,
    (a.and (b.and e)).mono fun _ h => complete_pair h.1.2 h.2.1.2 h.2.2⟩

theorem gram_schmidt (h : Oblique p u n) (a : ConstantNear p (cosine u n)) :
    ∃ (v w : Field) (q s : ℝ), Frame p u v w ∧ q = cosine u n p ∧
      s = Real.sqrt (1-q^2) ∧ 0 < s ∧ ∀ᶠ x in 𝓝 p, n x = q • u x + s • v x := by
  let q := cosine u n p
  let s := Real.sqrt (1-q^2)
  have hs : 0 < 1-q^2 := sub_pos.mpr h.upper
  have hp : 0 < s := Real.sqrt_pos_of_pos hs
  have hs2 : s^2 = 1-q^2 := Real.sq_sqrt hs.le
  let v := fun x => s⁻¹ • (n x - q • u x)
  have pair : ∀ᶠ x in 𝓝 p, (Sm v x ∧ v x ⬝ᵥ v x = 1) ∧ u x ⬝ᵥ v x = 0 := by
    filter_upwards [a,h.first,h.second] with x hx hu hn
    change u x ⬝ᵥ n x = q at hx
    refine ⟨⟨contDiffAt_const.smul (hn.1.sub (contDiffAt_const.smul hu.1)),?_⟩,?_⟩
    · simp only [v,smul_dotProduct,dotProduct_smul,sub_dotProduct,dotProduct_sub,
        smul_eq_mul,dotProduct_comm (n x) (u x),hx,hu.2,hn.2]
      field_simp
      nlinarith
    · simp [v,dotProduct_smul,dotProduct_sub,hx,hu.2]
  refine ⟨v,_,q,s,frame_pair h.first (pair.mono fun _ e => e.1)
    (pair.mono fun _ e => e.2),rfl,rfl,hp,Eventually.of_forall fun x => ?_⟩
  unfold v
  rw [smul_inv_smul₀ hp.ne']
  abel

def MixData (p : V) (u n : Field) :=
  (∀ᶠ x in 𝓝 p, Straight u x) ∧ (∀ᶠ x in 𝓝 p, Straight n x) ∧ ∀ᶠ x in 𝓝 p, mixed u n x = 0

lemma tr_add (A B : EndV) : tr (A+B) = tr A + tr B := by
  simp [tr,Finset.sum_add_distrib]

lemma orthogonalize {q s : ℝ} (f : Frame p u v w) (hs : 0 < s)
    (rep : ∀ᶠ x in 𝓝 p, n x = q • u x + s • v x) (a : MixData p u n) :
    Flow p u v w ∧ Uniform p w := by
  have red : ∀ᶠ x in 𝓝 p, Straight v x ∧ D u x (v x) + D v x (u x) = 0 := by
    filter_upwards [f.near,rep.eventually_nhds,a.1,a.2.1,a.2.2] with x hx he hu hn hm
    have e : D n x = q • D u x + s • D v x := by
      have eq : n =ᶠ[𝓝 x] fun y => q • u y + s • v y := he
      have U := diff hx.first.sm
      have V' := diff hx.rot.first.sm
      unfold D
      rw [eq.fderiv_eq,fderiv_add (U.const_smul q) (V'.const_smul s),
        fderiv_const_smul U, fderiv_const_smul V']
    have tv := hn.2
    rw [e,tr_add,tr_scale,tr_scale,hu.2,mul_zero,zero_add] at tv
    have z := (mul_eq_zero.mp tv).resolve_left hs.ne'
    simp only [mixed,dy,hn.2,hu.2,zero_smul,add_zero,he.self_of_nhds,e,
      map_add,map_smul,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
      hu.1,tr_add,tr_scale,z,mul_zero,smul_zero,zero_add,← smul_add] at hm
    have r : D u x (v x) + D v x (u x) = 0 := (smul_eq_zero.mp hm).resolve_left hs.ne'
    refine ⟨⟨?_,z⟩,r⟩
    have az := hn.1
    rw [e,he.self_of_nhds,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.smul_apply,map_add,map_add,map_smul,map_smul,map_smul,map_smul,hu.1,
      eq_neg_of_add_eq_zero_left r] at az
    have y : s • (s • D v x (v x)) = 0 := by
      rw [← az]
      module
    exact (smul_eq_zero.mp ((smul_eq_zero.mp y).resolve_left hs.ne')).resolve_left hs.ne'
  have g := makeFlow f a.1 (red.mono fun _ hx => hx.1)
  exact ⟨g,fixed_of_D f.rot.rot.first ((g.near.and red).mono fun _ hx =>
    hx.1.mixed_locks hx.2.2)⟩

structure MonoEq (p : V) (S : Strain) (u n : Field) : Prop where
  first : LineEq p S u
  second : LineEq p S n
  opening : ConstantNear p (angle u n)
  coupling : ConstantNear p (crossStretch S u n)
  mix : ∀ᶠ x in 𝓝 p, mixed u n x = 0

/-- The fixed-opening six-test condition after the two placement tests.
The extra test for an unknown opening has force J ∇I₉. -/
def SixRest (p : V) (S : Strain) (u n : Field) :=
  LineTests p S u ∧ (∀ᶠ x in 𝓝 p, dy n n x = 0) ∧ ∀ᶠ x in 𝓝 p, mixed u n x = 0
def SevenRest (p : V) (S : Strain) (u n : Field) :=
  (∀ᶠ x in 𝓝 p, S.J (grad (angle u n) x) = 0) ∧ SixRest p S u n

def MonoForm (p : V) (C : EndV) (u n : Field) :=
  ConstantNear p (cosine u n) ∧ ((Uniform p u ∧ Uniform p n) ∨
  ∃ m : V, m ⬝ᵥ m = 1 ∧ Compatible C m ∧ Plane p m u ∧ Plane p m n)

lemma angle_test (h : Oblique p u n) :
    (∀ᶠ x in 𝓝 p, S.J (grad (angle u n) x) = 0) ↔ ConstantNear p (angle u n) := by
  constructor
  · intro e
    apply flat
    · filter_upwards [h.first,h.second] with x a b
      exact (sm_dot a.1 b.1).pow 2
    filter_upwards [e] with x hx
    have z : grad (angle u n) x = 0 := by
      by_contra he
      have := S.pos _ he
      rw [hx,dotProduct_zero] at this
      exact lt_irrefl _ this
    exact clm_basis_ext (congrFun z)
  · intro e
    filter_upwards [const_grad e] with x hx
    simp [hx]

lemma mono_necessity (h : Oblique p u n) (e : SevenRest p S u n) : MonoForm p S.C u n := by
  have a := (opening_iff h).mp ((angle_test h).mp e.1)
  obtain ⟨v,w,q,s,f,_,_,hs,rep⟩ := gram_schmidt h a
  obtain ⟨g,hw⟩ := orthogonalize f hs rep
    ⟨(straight_iff h.first).mp e.2.1.1,(straight_iff h.second).mp e.2.2.1,e.2.2.2⟩
  refine ⟨a,?_⟩
  rcases turn_or_fixed g.rot.rot hw ((line_tests_iff h.first).mp e.2.1) with r|r
  · refine Or.inl ⟨r.2.1,?_⟩
    apply const_value (c := q • u p + s • v p)
    filter_upwards [r.2.1,r.2.2,rep] with x hu hv he
    rw [he,hu,hv]
  · have a' : ∀ᶠ x in 𝓝 p, w p ⬝ᵥ n x = 0 := by
      filter_upwards [r.2.1.2,r.2.2.1.2,rep] with x hu hv he
      simp [he,dotProduct_add,dotProduct_smul,hu,hv]
    exact Or.inr ⟨w p,f.atP.ww,r.2.2.2,r.2.1,
      straight_planar h.second f.atP.ww a' ((straight_iff h.second).mp e.2.2.1)⟩

lemma mono_sufficiency (h : Oblique p u n) (e : MonoForm p S.C u n) : MonoEq p S u n := by
  have op := (opening_iff h).mpr e.1
  rcases e with ⟨a,⟨b,c⟩|⟨m,hm,hc,b,c⟩⟩
  · refine ⟨uniform_line h.first b,uniform_line h.second c,op,?_,?_⟩
    · filter_upwards [b,c] with x hx hy
      simp [crossStretch,cosine,hx,hy]
    · filter_upwards [fixedD b,fixedD c] with x hx hy
      simp [mixed,dy,hx,hy,zero_tr]
  · have l := compatible_line (S := S) h.first hm b hc
    have r := compatible_line (S := S) h.second hm c hc
    refine ⟨l,r,op,?_,?_⟩
    · obtain ⟨d,hd⟩ := hc
      apply const_value (c := cosine u n p * (d * cosine u n p))
      filter_upwards [a,c.2] with x hx hy
      unfold crossStretch
      rw [hd _ hy,dotProduct_smul,smul_eq_mul]
      change cosine u n x * (d * cosine u n x) = _
      rw [hx]
    · filter_upwards [b.1,c.1,b.2,c.2,(straight_iff h.first).mp l.force,
        (straight_iff h.second).mp r.force] with x hb hc' hu hn h1 h2
      simp [mixed,dy,hb _ hn,hc' _ hu,h1.2,h2.2]

theorem mono_tests (h : Oblique p u n) : SevenRest p S u n ↔ MonoEq p S u n :=
  ⟨fun e => mono_sufficiency h (mono_necessity h e),fun e =>
    ⟨(angle_test h).mpr e.opening,e.first.tests,e.second.force,e.mix⟩⟩

theorem mono_six (h : Oblique p u n) (a : ConstantNear p (angle u n)) :
    SixRest p S u n ↔ MonoEq p S u n :=
  ⟨fun e => (mono_tests h).mp ⟨(angle_test h).mpr a,e⟩,fun e => ((mono_tests h).mpr e).2⟩

theorem monoclinic (h : Oblique p u n) : MonoEq p S u n ↔ MonoForm p S.C u n :=
  ⟨fun e => mono_necessity h ((mono_tests h).mpr e),mono_sufficiency h⟩

end
end UC
