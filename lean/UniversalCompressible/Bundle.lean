import UniversalCompressible.FullRows

namespace UC
noncomputable section
open Set Filter Topology
open scoped ContDiff

namespace Rows
open scoped NNReal
variable {x y : Pt} {u v : Fn} {r : ℝ}
/-- Regular points have smooth data after possibly interchanging axes. -/
def SmoothRows (u v : Fn) := ∃ (f g : ℝ → ℝ), Assembly u v f g ∧
  ContDiffAt ℝ ∞ f 0 ∧ ∀ᶠ t in 𝓝 (0:ℝ), g t ≠ 0

theorem regular_origin (h : Patch u v) (a : ¬ Stationary u v 0) :
    SmoothRows u v ∨ SmoothRows (flip v) (flip u) := by
  rcases select_axes h with b | ⟨p,b⟩
  · exact Or.inl (theorem6_4 h (b.self_of_nhds.resolve_left a).1 b)
  · have ne : ¬Stationary (flip v) (flip u) 0 := by
      intro q
      have d := h.self_of_nhds
      apply a
      exact ⟨(swapD u d.su (0,1)).symm.trans q.2.2.2,
        (swapD u d.su (1,0)).symm.trans q.2.2.1,
        (swapD v d.sv (0,1)).symm.trans q.2.1,(swapD v d.sv (1,0)).symm.trans q.1⟩
    exact Or.inr (theorem6_4 p (b.self_of_nhds.resolve_left ne).1 b)

/-! ## Identify the planar problem with the actual cut of the bundle -/
def base (p : V) (q : Pt) : V := p + q.1 • basisVector 0 + q.2 • basisVector 1
def coords (p y : V) : Pt := (y 0-p 0,y 1-p 1)
def slope (p : V) (W : Field) (i : I) (q : Pt) := W (base p q) i

lemma baseC (p : V) : ContDiff ℝ ∞ (base p) :=
  (contDiff_const.add (contDiff_fst.smul contDiff_const)).add (contDiff_snd.smul contDiff_const)

lemma base_zero (p : V) : base p 0 = p := by simp [base]
lemma base_level (p : V) (z : Pt) : base p z 2 = p 2 := by
  simp [base,basisVector,Pi.single_apply]
lemma base_coords {p y : V} (h : y 2 = p 2) : base p (coords p y) = y := by
  funext i
  fin_cases i <;> simp [base,coords,basisVector,Pi.single_apply,h]

variable {p : V} {W N : Field}
lemma base_der (p : V) (z t : Pt) :
    fderiv ℝ (base p) z t = t.1 • basisVector 0 + t.2 • basisVector 1 := by
  have x := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x := z)
  have y := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x := z)
  exact DFunLike.congr_fun (((x.smul_const (basisVector 0)).const_add p).add
    (y.smul_const (basisVector 1))).fderiv t

lemma at_cut {q : Pt} (h : Sm W (base p q)) (i : I) :
    X (slope p W i) q = D W (base p q) (basisVector 0) i ∧
    Y (slope p W i) q = D W (base p q) (basisVector 1) i := by
  have e (t : Pt) : fderiv ℝ (slope p W i) q t =
      D W (base p q) (t.1 • basisVector 0 + t.2 • basisVector 1) i := by
    change fderiv ℝ ((fun x => W x i) ∘ base p) q _ = _
    rw [fderiv_comp q (diff (contDiffAt_pi.mp h i)) ((baseC p).differentiable (by simp) q)]
    simp only [ContinuousLinearMap.comp_apply,base_der,dcoord h]
  exact ⟨by simpa [X] using e (1,0),by simpa [Y] using e (0,1)⟩

lemma slope_sm {q : Pt} (h : Sm W (base p q)) (i : I) : SmoothAt (slope p W i) q :=
  ContDiffAt.comp (f := base p) (g := fun x => W x i) q
    (contDiffAt_pi.mp h i) (baseC p).contDiffAt

lemma pde_cut {q : Pt} (h : Sm W (base p q)) :
    PDE (slope p W 0) (slope p W 1) q ↔
      cutTr (D W (base p q)) = 0 ∧ cutDet (D W (base p q)) = 0 := by
  have x := at_cut h 0
  have y := at_cut h 1
  unfold cutTr cutDet
  rw [← x.1,← x.2,← y.1,← y.2]
  exact ⟨fun e => ⟨e.trace,e.det⟩,fun e => ⟨slope_sm h 0,slope_sm h 1,e.1,e.2⟩⟩

lemma cut_patch (h : Regular p W) :
    CutLaw p W ↔ Patch (slope p W 0) (slope p W 1) := by
  constructor
  · intro a
    have t := (baseC p).continuous.tendsto' 0 p (base_zero p)
    filter_upwards [t.eventually (h.and a)] with q hx
    exact (pde_cut hx.1).mpr (hx.2 (base_level p q))
  · intro a
    have cc : Continuous (coords p) :=
      ((continuous_apply _).sub continuous_const).prodMk ((continuous_apply _).sub continuous_const)
    have t := cc.tendsto' p 0 (by ext <;> simp [coords])
    filter_upwards [t.eventually a,h] with y hy hs he
    have b : Sm W (base p (coords p y)) := by rwa [base_coords he]
    simpa only [base_coords he] using (pde_cut b).mp hy

/-- The whole implication chain from equilibrium to row data and back. -/
theorem universal_rows {c} (hp : Placement p c) (ha : Affine p c) (h : Transversal p N)
    (s : Spherical (strainOp (F c p))) :
    let U := slope p (rise N) 0
    let V' := slope p (rise N) 1
    UniversalPair p c N 0 ↔ Charted p (rise N) ∧
      (Constructed U V' ∨ Constructed (flip V') (flip U)) := by
  have hr : Regular p (rise N) := h.near.mono fun _ hx => hx.sm
  have t := (baseC p).continuous.tendsto' 0 p (base_zero p)
  have sm : AssembledSmooth (slope p (rise N) 0) (slope p (rise N) 1) :=
    (t.eventually hr).mono fun _ e => ⟨slope_sm e 0,slope_sm e 1⟩
  dsimp only
  rw [theorem6_3 hp ha h s,cut_patch hr,theorem6_5 sm]
end Rows

end
end UC
