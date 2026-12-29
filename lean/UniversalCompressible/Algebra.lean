import UniversalCompressible.Geometry

namespace UC
noncomputable section
open Set Filter Topology
open scoped ContDiff

/-! ## The normal plane and the coupled test (Lemmas 6.1, 6.2 and §6.7) -/

structure Transverse (n : V) (L : EndV) : Prop where
  axial : L n = 0
  normal : ∀ z, n ⬝ᵥ L z = 0
  free : tr L = 0

namespace Transverse
variable {n a b : V} {L : EndV} (h : Transverse n L) (o : ON n a b)
include h o

lemma block (t : V) : L t = (a ⬝ᵥ L t) • a + (b ⬝ᵥ L t) • b := by
  simpa only [h.normal,zero_smul,zero_add] using o.resolve (L t)

lemma left : b ⬝ᵥ L b = -(a ⬝ᵥ L a) := by
  have e := h.free
  rw [o.trace,h.axial,dotProduct_zero] at e
  linarith

lemma square (ht : tr (L.comp L) = 0) (t : V) : L (L t) = 0 := by
  let r := a ⬝ᵥ L a
  let s := b ⬝ᵥ L a
  let q := a ⬝ᵥ L b
  have A : L a = r • a + s • b := h.block o a
  have B : L b = q • a + (-r) • b := by
    simpa only [h.left o] using h.block o b
  have sa : L (L a) = (r^2 + s*q) • a := by
    rw [A,map_add,map_smul,map_smul,A,B]
    module
  have sb : L (L b) = (r^2 + s*q) • b := by
    rw [B,map_add,map_smul,map_smul,A,B]
    module
  rw [o.trace] at ht
  simp only [ContinuousLinearMap.comp_apply,h.axial,map_zero,sa,sb,dotProduct_zero,
    dotProduct_smul,smul_eq_mul,o.vv,o.ww] at ht
  have e : r^2+s*q=0 := by linarith
  have hz : L.comp L = 0 := o.axes (by simp [h.axial])
    (by simpa [e] using sa) (by simpa [e] using sb)
  exact DFunLike.congr_fun hz t

/-- A common left and right null vector is axial unless L vanishes. -/
lemma kernel (hne : L ≠ 0) {z : V} (hz : L z = 0) (hl : ∀ t, z ⬝ᵥ L t = 0) :
    z = (n ⬝ᵥ z) • n := by
  let x := a ⬝ᵥ z
  let y := b ⬝ᵥ z
  let r := a ⬝ᵥ L a
  let s := b ⬝ᵥ L a
  let q := a ⬝ᵥ L b
  have A : L a = r • a + s • b := h.block o a
  have B : L b = q • a + (-r) • b := by simpa only [h.left o] using h.block o b
  have la := hl a
  have lb := hl b
  rw [A,dotProduct_add,dotProduct_smul,dotProduct_smul,dotProduct_comm z a,dotProduct_comm z b] at la
  rw [B,dotProduct_add,dotProduct_smul,dotProduct_smul,dotProduct_comm z a,dotProduct_comm z b] at lb
  change r*x+s*y=0 at la
  change q*x+ -r*y=0 at lb
  rw [o.resolve z,map_add,map_add,map_smul,map_smul,map_smul,h.axial] at hz
  have ra := congrArg (fun v => a ⬝ᵥ v) hz
  have rb := congrArg (fun v => b ⬝ᵥ v) hz
  simp only [smul_zero,zero_add,dotProduct_add,dotProduct_smul,smul_eq_mul,dotProduct_zero,
    h.left o] at ra rb
  change x*r+y*q=0 at ra
  change x*s+y* -r=0 at rb
  by_cases e : x^2+y^2=0
  · have hx : x = 0 := by nlinarith [sq_nonneg y]
    have hy : y = 0 := by nlinarith [sq_nonneg x]
    simpa only [show a ⬝ᵥ z = 0 from hx, show b ⬝ᵥ z = 0 from hy,zero_smul,add_zero]
      using o.resolve z
  exfalso
  have er : r = 0 := (mul_eq_zero.mp (show (x^2+y^2)*r=0 by
    linear_combination x * ra - y * lb)).resolve_left e
  have es : s = 0 := (mul_eq_zero.mp (show (x^2+y^2)*s=0 by
    linear_combination y * la + x * rb)).resolve_left e
  have eq : q = 0 := (mul_eq_zero.mp (show (x^2+y^2)*q=0 by
    linear_combination y * ra + x * lb)).resolve_left e
  exact hne (o.axes h.axial (by simp [A,er,es]) (by simp [B,eq,er]))
end Transverse

def Complete (u : V) := ∃ a b, ON u a b
def Director (p : V) (u : Field) := UnitField p u ∧ ∀ᶠ x in 𝓝 p, Complete (u x)

lemma transverse {x u} (h : UnitField x u) (hs : Straight u x) :
    Transverse (u x) (D u x) := ⟨hs.1,h.perp,hs.2⟩

theorem square_zero {p u} (h : Director p u) (hs : ∀ᶠ x in 𝓝 p, Straight u x) (t : V) :
    D u p (D u p t) = 0 := by
  obtain ⟨a,b,o⟩ := h.2.self_of_nhds
  exact (transverse h.1 hs.self_of_nhds).square o (trace_square h.1 hs) t

/-- C is the right strain tensor and J represents I₃ C⁻¹.
Only symmetry and positivity of these operators enter the directional argument. -/
structure Strain where
  C : EndV
  J : EndV
  symm : ∀ v w, v ⬝ᵥ C w = C v ⬝ᵥ w
  pos : ∀ v : V, v ≠ 0 → 0 < v ⬝ᵥ J v

def stretch (S : Strain) (u : Field) (x : V) := u x ⬝ᵥ S.C (u x)
def weighted (C : EndV) (u : Field) (x : V) :=
  C (dy u u x) + (D u x (C (u x)) + tr (C.comp (D u x)) • u x)
def Gforce (S : Strain) (u : Field) (x : V) :=
  weighted S.C u x + S.J (grad (stretch S u) x)

lemma compD {u : Field} {x} (h : Sm u x) (C : EndV) :
    D (fun y => C (u y)) x = C.comp (D u x) :=
  (C.hasFDerivAt.comp x (diff h).hasFDerivAt).fderiv

lemma stretch_dir {x u} (h : Sm u x) (S : Strain) (t : V) :
    t ⬝ᵥ grad (stretch S u) x = 2 * (S.C (u x) ⬝ᵥ D u x t) := by
  rw [grad_dir]
  unfold stretch
  have he : Sm (fun y => S.C (u y)) x := (contDiffAt_const (c := S.C)).clm_apply h
  rw [d_dot h he, compD h, ContinuousLinearMap.comp_apply, S.symm]
  ring

/-- Test H₁ after subtracting the multiple of the balanced dyad.
Pair the equation with ∇s rather than choosing a rank-one factorization. -/
theorem coupled {p u} {S : Strain} (h : Director p u)
    (hs : ∀ᶠ x in 𝓝 p, Straight u x) (he : Gforce S u p = 0) :
    grad (stretch S u) p = 0 ∧ weighted S.C u p = 0 ∧
    (D u p ≠ 0 → S.C (u p) = stretch S u p • u p) := by
  have t := transverse h.1 hs.self_of_nhds
  have d := (dyad_iff h.1).mpr hs.self_of_nhds
  let g := grad (stretch S u) p
  have hg : g = 0 := by
    by_contra hn
    have e := congrArg (fun v => v ⬝ᵥ g) he
    simp only [Gforce,weighted,d,map_zero,zero_add,add_dotProduct,smul_dotProduct,
      zero_dotProduct,smul_eq_mul] at e
    have e1 : D u p (S.C (u p)) ⬝ᵥ g = 0 := by
      unfold g
      rw [stretch_dir h.1.sm, square_zero h hs, dotProduct_zero,mul_zero]
    have e2 : u p ⬝ᵥ g = 0 := by
      unfold g
      rw [stretch_dir h.1.sm,t.axial,dotProduct_zero,mul_zero]
    rw [e1,e2,mul_zero,zero_add,zero_add,dotProduct_comm] at e
    exact (S.pos g hn).ne' e
  have hw : weighted S.C u p = 0 := by
    unfold Gforce at he
    change weighted S.C u p + S.J g = 0 at he
    simpa [hg] using he
  refine ⟨hg,hw,fun hne => ?_⟩
  obtain ⟨a,b,o⟩ := h.2.self_of_nhds
  apply t.kernel o hne
  · unfold weighted at hw
    rw [d,map_zero,zero_add] at hw
    have e := congrArg (fun v => u p ⬝ᵥ v) hw
    simp only [dotProduct_add,t.normal,dotProduct_smul,h.1.unit,smul_eq_mul,
      mul_one,zero_add,dotProduct_zero] at e
    simpa [e] using hw
  · intro v
    have e := stretch_dir h.1.sm S v
    rw [show grad (stretch S u) p = 0 from hg,dotProduct_zero] at e
    linarith

end
end UC
