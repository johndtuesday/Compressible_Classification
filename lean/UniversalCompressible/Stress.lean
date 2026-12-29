import UniversalCompressible.Monoclinic

namespace UC
noncomputable section
open Set Filter Topology
open scoped ContDiff

/-! # Column-wise reference equilibrium
Stress is stored by columns. D is the actual Fréchet derivative. The
divergence below is the contraction with the Cartesian basis, not an
unspecified force functional. A common overall factor of two is omitted.
-/
abbrev Stress := V → I → V
def divP (P : Stress) (x : V) : V := ∑ i, D (fun y => P y i) x (basisVector i)
def Eqm (p : V) (P : Stress) := ∀ᶠ x in 𝓝 p, divP P x = 0
def Reg (p : V) (P : Stress) := ∀ᶠ x in 𝓝 p, ∀ i, Sm (fun y => P y i) x
def scaleP (a : V → ℝ) (P : Stress) : Stress := fun x => a x • P x
def tensor (A : EndV) : Stress := fun _ i => A (basisVector i)
def outer (u v : Field) : Stress := fun x i => v x i • u x
def wt (C : EndV) (u : Field) : Stress :=
  outer (fun x => C (u x)) u + outer u (fun x => C (u x))
def duo (u v : Field) : Stress := outer u v + outer v u

variable {p x : V} {P Q : Stress} {u v : Field} {a : V → ℝ}

lemma div_congr (h : P =ᶠ[𝓝 x] Q) : divP P x = divP Q x := by
  apply Finset.sum_congr rfl
  intro i _
  have e : (fun y => P y i) =ᶠ[𝓝 x] fun y => Q y i := h.mono fun _ hy => congrFun hy i
  exact DFunLike.congr_fun e.fderiv_eq _

lemma eqm_congr (h : P =ᶠ[𝓝 p] Q) : Eqm p P ↔ Eqm p Q :=
  eventually_congr (h.eventually_nhds.mono fun _ he => by rw [div_congr he])

lemma Reg.add (a : Reg p P) (b : Reg p Q) : Reg p (P+Q) :=
  (a.and b).mono fun _ h i => (h.1 i).add (h.2 i)

lemma Reg.scale (h : Reg p P) (ha : ∀ᶠ x in 𝓝 p, Sm a x) : Reg p (scaleP a P) :=
  (h.and ha).mono fun _ t i => t.2.smul (t.1 i)

lemma Reg.congr (h : Reg p P) (e : Q =ᶠ[𝓝 p] P) : Reg p Q := by
  filter_upwards [h,e.eventually_nhds] with x hx he i
  exact (hx i).congr_of_eventuallyEq (he.mono fun _ hy => congrFun hy i)

lemma div_add (a : Reg p P) (b : Reg p Q) :
    divP (P+Q) p = divP P p + divP Q p := by
  unfold divP
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  exact DFunLike.congr_fun (fderiv_add (diff (a.self_of_nhds i)) (diff (b.self_of_nhds i))) _

lemma Reg.near (h : Reg p P) : ∀ᶠ x in 𝓝 p, Reg x P := h.eventually_nhds

lemma div_scale (h : Reg p P) (ha : Sm a p) :
    divP (scaleP a P) p = a p • divP P p + ∑ i, grad a p i • P p i := by
  unfold divP
  rw [Finset.smul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  exact DFunLike.congr_fun (fderiv_smul (diff ha) (diff (h.self_of_nhds i))) _

lemma div_const (h : Reg p P) (r : ℝ) : divP (r • P) p = r • divP P p := by
  change divP (scaleP (fun _ => r) P) p = _
  rw [div_scale h contDiffAt_const]
  simp [grad,partialD]

lemma Eqm.add (a : Eqm p P) (b : Eqm p Q) (c : Reg p P) (d : Reg p Q) : Eqm p (P+Q) := by
  filter_upwards [a,b,c.near,d.near] with x hx hy hc hd
  rw [div_add hc hd,hx,hy,add_zero]

lemma constant_stress {A : I → V} (h : P =ᶠ[𝓝 p] fun _ => A) : Reg p P ∧ Eqm p P := by
  refine ⟨Reg.congr (P := fun _ => A) (Eventually.of_forall fun _ _ => contDiffAt_const) h,?_⟩
  apply (eqm_congr h).mpr
  exact Eventually.of_forall fun x => by simp [divP,D]

lemma reg_tensor (A : EndV) : Reg p (tensor A) := Eventually.of_forall fun _ _ => contDiffAt_const

lemma div_tensor (A : EndV) (ha : Sm a p) :
    divP (scaleP a (tensor A)) p = A (grad a p) := by
  rw [div_scale (reg_tensor A) ha]
  have h : divP (tensor A) p = 0 := by simp [divP,tensor,D]
  rw [h,smul_zero,zero_add]
  exact expand A _

lemma reg_outer (hu : ∀ᶠ x in 𝓝 p, Sm u x) (hv : ∀ᶠ x in 𝓝 p, Sm v x) :
    Reg p (outer u v) :=
  (hu.and hv).mono fun _ h i => (contDiffAt_pi.mp h.2 i).smul h.1

theorem div_outer (hu : Sm u p) (hv : Sm v p) : divP (outer u v) p = dy u v p := by
  unfold divP dy tr
  rw [← expand (D u p) (v p), Finset.sum_smul, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  change fderiv ℝ (fun x => v x i • u x) p _ = _
  rw [fderiv_smul (diff (contDiffAt_pi.mp hv i)) (diff hu)]
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smulRight_apply,dcoord hv]

lemma reg_wt (C : EndV) (hu : UnitField p u) : Reg p (wt C u) := by
  have h := hu.mono fun _ a => a.1
  have e : ∀ᶠ x in 𝓝 p, Sm (fun y => C (u y)) x :=
    h.mono fun _ hx => contDiffAt_const.clm_apply hx
  exact (reg_outer e h).add (reg_outer h e)

theorem div_wt (C : EndV) (hu : UnitField p u) : divP (wt C u) p = weighted C u p := by
  have h := hu.mono fun _ a => a.1
  have e : ∀ᶠ x in 𝓝 p, Sm (fun y => C (u y)) x :=
    h.mono fun _ hx => contDiffAt_const.clm_apply hx
  unfold wt
  rw [div_add (reg_outer e h) (reg_outer h e),div_outer e.self_of_nhds hu.sm,
    div_outer hu.sm e.self_of_nhds]
  simp [dy,weighted,compD hu.sm]

lemma reg_duo (hu : UnitField p u) (hv : UnitField p v) : Reg p (duo u v) := by
  have h := hu.mono fun _ a => a.1
  have e := hv.mono fun _ a => a.1
  exact (reg_outer h e).add (reg_outer e h)

theorem div_duo (hu : UnitField p u) (hv : UnitField p v) :
    divP (duo u v) p = mixed u v p := by
  have h := hu.mono fun _ a => a.1
  have e := hv.mono fun _ a => a.1
  unfold duo
  rw [div_add (reg_outer h e) (reg_outer e h),div_outer hu.sm hv.sm,div_outer hv.sm hu.sm]
  rfl

def push (L : EndV) (P : Stress) : Stress := fun x i => L (P x i)

lemma div_push (L : EndV) (h : Reg p P) : divP (push L P) p = L (divP P p) := by
  unfold divP
  rw [map_sum]
  apply Finset.sum_congr rfl
  exact fun i _ => DFunLike.congr_fun (compD (h.self_of_nhds i) L) _

lemma eqm_push {L : EndV} (hi : Function.Injective L) (h : Reg p P) :
    Eqm p (push L P) ↔ Eqm p P := by
  apply eventually_congr
  filter_upwards [h.near] with x hx
  rw [div_push L hx,← map_zero L,hi.eq_iff,map_zero]

end
end UC
