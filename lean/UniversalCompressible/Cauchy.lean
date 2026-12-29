import UniversalCompressible.Trials

namespace UC
noncomputable section
open Set Filter Topology
open scoped ContDiff

/-! # §9.1. Common response functions in the Cauchy representation
Use I, I₁I−C and adj C as the first three generators. This change of
basis is triangular, with diagonal 1, −1, 1. The last two tensors use
the second power of the right strain.
-/
open Matrix

lemma adj_polynomial (B : Mat) :
    B.adjugate = B*B - B.trace • B + ((B.trace^2 - (B*B).trace)/2) • (1 : Mat) := by
  rw [adjugate_fin_three]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.trace,Matrix.mul_apply,Fin.sum_univ_three,Matrix.one_apply] <;> ring

def extra (c u : Field) : Stress := fun x =>
  let C := strainOp (F c x)
  push (D c x) (wt (C.comp C) u) x

abbrev Response := State → State
def responseP (b : Table) (a : Response) : Stress :=
  fun x => ∑ i, a (b.state x) i • b.T i x

def Cauchy (p : V) (c u n : Field) :=
  let b := material c u n
  ∀ (a : Response) (r s : Law), ContDiffAt ℝ ∞ a (b.state p) →
    ContDiffAt ℝ ∞ r (b.state p) → ContDiffAt ℝ ∞ s (b.state p) →
    Eqm p (responseP b a + scaleP (fun x => r (b.state x)) (extra c u) +
      scaleP (fun x => s (b.state x)) (extra c n))

variable {p : V} {c u n w : Field} {S : Strain}

theorem hyper_of_cauchy (h : Cauchy p c u n) : UniversalPair p c u n := by
  intro W hw
  have a : ContDiffAt ℝ ∞ (part W) ((material c u n).state p) :=
    contDiffAt_pi.mpr fun i => (hw.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
  have t := h (part W) (fun _ => 0) (fun _ => 0) a contDiffAt_const contDiffAt_const
  have z (P : Stress) : scaleP (fun _ => 0) P = 0 := by ext; simp [scaleP]
  rw [z,z,add_zero,add_zero] at t
  exact t

def Safe (p : V) (P : Stress) := Reg p P ∧ Eqm p P

lemma extra_ok (hp : Placement p c) (a : Affine p c) (hc : Matches p c S)
    (hu : UnitField p u) (e : LineEq p S u) : Safe p (extra c u) := by
  let K := S.C.comp S.C
  have g : extra c u =ᶠ[𝓝 p] push (D c p) (wt K u) := by
    filter_upwards [hp,affine_F hp a] with x hx he
    have d : D c x = D c p := by rw [strain_match c x hx.1,strain_match c p hp.self_of_nhds.1,he]
    simp only [extra,he,hc.1,d,K]
  have z := (line_form_iff hu).mp e
  have r : LineForm p K u := by
    refine ⟨z.1,z.2.imp_right ?_⟩
    rintro ⟨d,hd⟩
    refine ⟨d*d,?_⟩
    filter_upwards [hd] with x hx
    simp only [K,ContinuousLinearMap.comp_apply,hx,map_smul,MulAction.mul_smul]
  exact ⟨(reg_push _ (reg_wt K hu)).congr g,(eqm_congr g).mpr
    ((eqm_push (F_inj hp) (reg_wt K hu)).mpr ((eqm_wt K hu).mpr (weight_zero hu r)))⟩

lemma Safe.add {P Q : Stress} (a : Safe p P) (b : Safe p Q) : Safe p (P+Q) :=
  ⟨a.1.add b.1,a.2.add b.2 a.1 b.1⟩

lemma Safe.scale {P : Stress} {f : V → ℝ} (a : Safe p P) (h : ConstantNear p f) :
    Safe p (scaleP f P) := by
  have e : scaleP f P =ᶠ[𝓝 p] f p • P := h.mono fun _ hx => by simp only [scaleP,hx,Pi.smul_apply]
  refine ⟨(reg_scale a.1 _).congr e,(eqm_congr e).mpr ?_⟩
  filter_upwards [a.1.near,a.2] with x hr hz
  rw [div_const hr,hz,smul_zero]

lemma cauchy_of_reduced (hp : Placement p c) (a : Affine p c) (hc : Matches p c S)
    (hu : Regular p u) (hn : Regular p n) (e : Reduced p (affineTable (F c p) S u n))
    (x : Safe p (extra c u)) (y : Safe p (extra c n)) : Cauchy p c u n := by
  let b := material c u n
  have g := freeze (u := u) (n := n) hp a hc
  have z : ConstantNear p b.state := by
    filter_upwards [g,e.state] with t ht hs
    exact (funext fun i => (ht i).1).trans (hs.trans
      (funext fun i => (g.self_of_nhds i).1.symm))
  have atom (i) : Safe p (b.T i) := by
    have hz : b.T i =ᶠ[𝓝 p] push (D c p) ((affineTable (F c p) S u n).T i) :=
      g.mono fun _ h => (h i).2
    have r := reg_list (F c p) S hu hn i
    exact ⟨(reg_push _ r).congr hz,(eqm_congr hz).mpr ((eqm_push (F_inj hp) r).mpr (e.atom i))⟩
  intro f r s _ _ _
  have base : Safe p (responseP b f) := by
    have eq : responseP b f = ∑ i, scaleP (fun x => f (b.state x) i) (b.T i) := by
      funext t
      simp [Finset.sum_apply,responseP,scaleP]
    have sf (i) := (atom i).scale (f := fun t => f (b.state t) i)
      (z.mono fun t ht => by simp only [ht])
    rw [eq]
    exact ⟨reg_sum _ _ (fun i => (sf i).1),eqm_sum _ _ (fun i => (sf i).1) (fun i => (sf i).2)⟩
  exact ((base.add (x.scale (f := fun t => r (b.state t)) (z.mono fun _ e => congrArg r e))).add
    (y.scale (f := fun t => s (b.state t)) (z.mono fun _ e => congrArg s e))).2

theorem cauchy_pair (hp : Placement p c) (hu : UnitField p u) (hn : UnitField p n) :
    Cauchy p c u n ↔ UniversalPair p c u n := by
  refine ⟨hyper_of_cauchy,fun h => ?_⟩
  have hc := matches_physical hp
  obtain ⟨a,e⟩ := (universal_reduction hp hc hu.reg hn.reg).mp h
  exact cauchy_of_reduced hp a hc hu.reg hn.reg e
    (extra_ok hp a hc hu (e.line1 hu)) (extra_ok hp a hc hn (e.line2 hn))

theorem cauchy_ti (hp : Placement p c) (hu : UnitField p u) :
    Cauchy p c u 0 ↔ UniversalPair p c u 0 := by
  refine ⟨hyper_of_cauchy,fun h => ?_⟩
  have hc := matches_physical hp
  obtain ⟨a,e⟩ := (universal_reduction hp hc hu.reg (regular_zero p)).mp h
  refine cauchy_of_reduced hp a hc hu.reg (regular_zero p) e (extra_ok hp a hc hu (e.line1 hu)) ?_
  apply constant_stress (A := 0)
  filter_upwards with x
  ext
  simp [extra,push,wt,outer]

end
end UC
