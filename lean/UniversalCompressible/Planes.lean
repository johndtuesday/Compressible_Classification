import UniversalCompressible.Algebra
import Mathlib.Tactic.FinCases

namespace UC
noncomputable section
open Set Filter Topology
open scoped ContDiff

/-! ## Frames, plane slices, and profiles
A profile is specified without choosing an angle branch. Its values are
unit vectors in a fixed plane and the only argument is height.
-/

lemma orthonormal {u v w : V} (hu : u ⬝ᵥ u = 1) (hv : v ⬝ᵥ v = 1)
    (hw : w ⬝ᵥ w = 1) (a : u ⬝ᵥ v = 0) (b : u ⬝ᵥ w = 0) (c : v ⬝ᵥ w = 0) :
    ON u v w := by
  refine ⟨hu,hv,hw,a,b,c,?_⟩
  let A : Mat := ![u,v,w]
  have e : A * A.transpose = 1 := by
    ext i j
    change (A i) ⬝ᵥ (A j) = _
    fin_cases i <;> fin_cases j <;>
      simp [A,Matrix.one_apply,hu,hv,hw,a,b,c,(dotProduct_comm v u).trans a,
        (dotProduct_comm w u).trans b,(dotProduct_comm w v).trans c]
  intro z
  have h := Matrix.mulVec_mulVec z A.transpose A
  rw [Matrix.mul_eq_one_comm.mp e,Matrix.one_mulVec] at h
  refine h.symm.trans ?_
  funext i
  change (∑ j, A j i * (A j ⬝ᵥ z)) = _
  simp [Fin.sum_univ_three,A,mul_comm]

def cross (v w : V) : V :=
  ![v 1*w 2-v 2*w 1, v 2*w 0-v 0*w 2, v 0*w 1-v 1*w 0]

lemma complete_pair {u v : V} (hu : u ⬝ᵥ u = 1) (hv : v ⬝ᵥ v = 1)
    (a : u ⬝ᵥ v = 0) : ON u v (cross u v) := by
  have e : cross u v ⬝ᵥ cross u v = (u ⬝ᵥ u)*(v ⬝ᵥ v) - (u ⬝ᵥ v)^2 := by
    simp [cross,dotProduct,Fin.sum_univ_three]
    ring
  apply orthonormal hu hv _ a
  · simp [cross,dotProduct,Fin.sum_univ_three]; ring
  · simp [cross,dotProduct,Fin.sum_univ_three]; ring
  · simp [e,hu,hv,a]

lemma unit_complete {u : V} (hu : u ⬝ᵥ u = 1) : Complete u := by
  have ex : ∃ v : V, u ⬝ᵥ v = 0 ∧ v ≠ 0 := by
    by_cases e : u 0 = 0
    · refine ⟨basisVector 0,by simp [basisVector,dotProduct_single,e],?_⟩
      intro h
      simpa [basisVector] using congrFun h 0
    · refine ⟨![u 1,-u 0,0],?_,?_⟩
      · simp [dotProduct,Fin.sum_univ_three]; ring
      · intro h
        exact e (by simpa using congrFun h 1)
  obtain ⟨v, h, hn⟩ := ex
  have hv : 0 < v ⬝ᵥ v := lt_of_le_of_ne
    (Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)) (Ne.symm (mt dot_self_zero hn))
  let t := (Real.sqrt (v ⬝ᵥ v))⁻¹ • v
  have ht : t ⬝ᵥ t = 1 := by
    simp only [t,smul_dotProduct,dotProduct_smul,smul_eq_mul]
    have hs := Real.sqrt_pos_of_pos hv
    field_simp
  exact ⟨t,_,complete_pair hu ht (by simp [t,dotProduct_smul,h])⟩

lemma UnitField.director {p u} (h : UnitField p u) : Director p u :=
  ⟨h,h.mono fun _ hy => unit_complete hy.2⟩

def Uniform (p : V) (u : Field) := ∀ᶠ x in 𝓝 p, u x = u p
def Tangential (m : V) (A : EndV) := ∀ t : V, m ⬝ᵥ t = 0 → A t = 0
def Layer (p m : V) (u : Field) := ∀ᶠ x in 𝓝 p, Tangential m (D u x)
def Plane (p m : V) (u : Field) := Layer p m u ∧ ∀ᶠ x in 𝓝 p, m ⬝ᵥ u x = 0

lemma fixedD {p u} (h : Uniform p u) : ∀ᶠ x in 𝓝 p, D u x = 0 := by
  filter_upwards [h.eventually_nhds] with x hx
  exact (EventuallyEq.fderiv_eq (𝕜 := ℝ) (show u =ᶠ[𝓝 x] fun _ => u p from hx)).trans
    (fderiv_const_apply _)

lemma fixed_of_D {p u} (h : UnitField p u) (e : ∀ᶠ x in 𝓝 p, D u x = 0) : Uniform p u :=
  flat (h.mono fun _ hy => hy.1) e

lemma along {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : V → E} {s : Set V}
    (ho : IsOpen s) (hc : Convex ℝ s) (hf : ∀ x ∈ s, Sm f x)
    {x y : V} (hx : x ∈ s) (hy : y ∈ s) (hz : ∀ z ∈ s, fderiv ℝ f z (y-x) = 0) :
    f x = f y := by
  let γ := fun t : ℝ => x + t • (y-x)
  have hg (t : ℝ) : HasDerivAt γ (y-x) t := by
    simpa [γ] using ((hasDerivAt_id' t).smul_const (y-x)).const_add x
  have hop : IsOpen (γ ⁻¹' s) := ho.preimage (continuous_iff_continuousAt.mpr
    fun t => (hg t).continuousAt)
  have cv : Convex ℝ (γ ⁻¹' s) := by
    intro a ha b hb r t _ _ h
    change γ (r*a+t*b) ∈ s
    have eq : γ (r*a+t*b) = r • γ a + t • γ b := by
      unfold γ
      nth_rw 1 [show x = (r+t) • x from by rw [h,one_smul]]
      module
    rw [eq]
    exact hc ha hb (by assumption) (by assumption) h
  have d (t) (ht : t ∈ γ ⁻¹' s) : HasDerivAt (f ∘ γ) 0 t := by
    simpa only [hz _ ht] using (diff (hf _ ht)).hasFDerivAt.comp_hasDerivAt t (hg t)
  have a : (0 : ℝ) ∈ γ ⁻¹' s := by simpa [γ] using hx
  have b : (1 : ℝ) ∈ γ ⁻¹' s := by simpa [γ,add_comm] using hy
  simpa [γ,add_comm] using hop.is_const_of_deriv_eq_zero cv.isPreconnected
    (f := f ∘ γ) (fun _ ht => (d _ ht).differentiableAt.differentiableWithinAt)
    (fun _ ht => (d _ ht).deriv) a b

lemma by_height {p m : V} {u : Field} (hu : UnitField p u) (h : Layer p m u)
    (hm : m ⬝ᵥ m = 1) :
    ∃ f : ℝ → V, ContDiffAt ℝ ∞ f (m ⬝ᵥ p) ∧ ∀ᶠ x in 𝓝 p, u x = f (m ⬝ᵥ x) := by
  let g := fun t : ℝ => p + (t - m ⬝ᵥ p) • m
  have gp : g (m ⬝ᵥ p) = p := by simp [g]
  have sg : ContDiff ℝ ∞ g := contDiff_const.add
    ((contDiff_id.sub contDiff_const).smul contDiff_const)
  refine ⟨u ∘ g, ContDiffAt.comp _ (by rw [gp]; exact hu.sm) sg.contDiffAt, ?_⟩
  obtain ⟨r,hr,H⟩ := Metric.mem_nhds_iff.mp (hu.and h)
  have co : ContinuousAt (fun x => g (m ⬝ᵥ x)) p := sg.continuous.continuousAt.comp
    (sm_dot (u := fun _ => m) (v := id) contDiffAt_const contDiffAt_id).continuousAt
  have nb : ∀ᶠ x in 𝓝 p, g (m ⬝ᵥ x) ∈ Metric.ball p r :=
    co.preimage_mem_nhds (by simp only [gp]; exact Metric.ball_mem_nhds p hr)
  filter_upwards [Metric.ball_mem_nhds p hr,nb] with x hx hg
  apply along Metric.isOpen_ball (convex_ball p r) (fun _ hy => (H hy).1.1) hx hg
  intro z hz
  apply (H hz).2
  simp [g,dotProduct_sub,dotProduct_add,dotProduct_smul,hm]

lemma planar_straight {p m u} (hu : UnitField p u) (hm : m ⬝ᵥ m = 1)
    (h : Plane p m u) : Straight u p := by
  have o := complete_pair hm hu.unit h.2.self_of_nhds
  have a := h.1.self_of_nhds
  have e := orthD (u := fun _ => m) contDiffAt_const hu.sm h.2 m
  simp [D] at e
  refine ⟨a _ o.uv,?_⟩
  rw [o.trace, a _ o.uv,a _ o.uw]
  simpa using e

lemma straight_planar {p m u} (hu : UnitField p u) (hm : m ⬝ᵥ m = 1)
    (h : ∀ᶠ x in 𝓝 p, m ⬝ᵥ u x = 0) (hs : ∀ᶠ x in 𝓝 p, Straight u x) :
    Plane p m u := by
  refine ⟨?_,h⟩
  filter_upwards [hu.eventually_nhds,h.eventually_nhds,hs] with x hx he hg
  have ux : UnitField x u := hx
  have o := complete_pair hm ux.unit he.self_of_nhds
  have e (t : V) : m ⬝ᵥ D u x t = 0 := by
    simpa [D] using orthD (u := fun _ => m) contDiffAt_const ux.sm he t
  have ht := hg.2
  rw [o.trace, e, hg.1,dotProduct_zero,zero_add,zero_add] at ht
  have z : D u x (cross m (u x)) = 0 := by
    simpa only [e,ux.perp,ht,zero_smul,zero_add] using o.resolve (D u x (cross m (u x)))
  intro t ht'
  rw [o.resolve t,ht']
  simp [hg.1,z]

end
end UC
