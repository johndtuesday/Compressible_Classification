import UniversalCompressible.Chords

namespace UC
noncomputable section
open Set Filter Topology
open scoped ContDiff

namespace Rows
open scoped NNReal
variable {x y : Pt} {u v : Fn} {r : ℝ}

/-! ## Choice of axes at a possible stationary accumulation point
Work around the origin of the cut. Exchanging the two axes suffices to
obtain a slope bound of 2, avoiding a limiting choice of angle.
-/
def flip (g : Fn) : Fn := fun z => g z.swap
lemma swapD (g : Fn) (h : SmoothAt g x) (a : Pt) :
    fderiv ℝ (flip g) x.swap a = fderiv ℝ g x a.swap := by
  let e := ContinuousLinearEquiv.prodComm ℝ ℝ ℝ
  exact DFunLike.congr_fun ((dx h).hasFDerivAt.comp x.swap e.hasFDerivAt).fderiv a
lemma PDE.flip (h : PDE u v x) : PDE (Rows.flip v) (Rows.flip u) x.swap := by
  refine ⟨h.sv.comp _ (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ).contDiff.contDiffAt,h.su.comp _ (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ).contDiff.contDiffAt,?_,?_⟩
  · change fderiv ℝ (Rows.flip v) x.swap _ + fderiv ℝ (Rows.flip u) x.swap _ = 0
    rw [swapD v h.sv,swapD u h.su,add_comm]
    exact h.trace
  · unfold X Y
    rw [swapD v h.sv,swapD u h.su,swapD v h.sv,swapD u h.su,mul_comm,mul_comm (fderiv ℝ v _ _) (fderiv ℝ u _ _)]
    exact h.det

def Narrow (u v : Fn) (x : Pt) := X v x ≠ 0 ∧ |ratio u v x| ≤ 1
def Bounded (u v : Fn) (x : Pt) := Stationary u v x ∨ X v x ≠ 0 ∧ |ratio u v x| ≤ 2
def Patch (u v : Fn) := ∀ᶠ x in 𝓝 (0:Pt), PDE u v x
def Adapted (u v : Fn) := ∀ᶠ x in 𝓝 (0:Pt), Bounded u v x

lemma swap_ball : x.swap ∈ Metric.ball (0:Pt) r ↔ x ∈ Metric.ball (0:Pt) r := by
  simp [Metric.mem_ball,Prod.norm_def,Prod.dist_eq,max_comm]
lemma ball_iff : x ∈ Metric.ball (0:Pt) r ↔ |x.1| < r ∧ |x.2| < r := by
  simp [Metric.mem_ball,Prod.norm_def,Prod.dist_eq,Real.dist_eq,max_lt_iff]

lemma ratio_pair (h : PDE u v x) (e : ¬Stationary u v x) (b : ¬Narrow u v x) :
    Narrow (flip v) (flip u) x.swap := by
  have tr := h.trace
  have det := h.det
  have a : X (flip u) x.swap = Y u x := swapD u h.su _
  have c : X (flip v) x.swap = Y v x := swapD v h.sv _
  have d : X u x ^ 2 = -Y u x * X v x := by linear_combination X u x * tr - det
  have nz : Y u x ≠ 0 := by
    intro z
    rw [z] at d
    have q : X u x = 0 := by nlinarith
    have t : Y v x = 0 := by linarith
    by_cases k : X v x = 0
    · exact e ⟨q,z,k,t⟩
    exact b ⟨k,by simp [ratio,q]⟩
  unfold Narrow ratio
  rw [a,c,abs_div,div_le_iff₀ (abs_pos.mpr nz),one_mul]
  refine ⟨nz,?_⟩
  by_contra! gt
  have l : Y v x = -(X u x) := by linarith
  rw [l,abs_neg] at gt
  have eq : |X u x| * |X u x| = |Y u x| * |X v x| := by
    simpa [sq,abs_mul] using congrArg abs d
  have y : 0 < |X u x| := (abs_nonneg _).trans_lt gt
  have le : |X u x| ≤ |X v x| := by
    by_contra! f
    nlinarith [mul_lt_mul_of_pos_right gt y,mul_le_mul_of_nonneg_left f.le (abs_nonneg (Y u x))]
  have q := abs_pos.mp (y.trans_le le)
  exact b ⟨q,by rw [ratio,abs_div,div_le_iff₀ (abs_pos.mpr q),one_mul]; exact le⟩

lemma steep (h : PDE u v x) (e : ¬Bounded u v x) :
    X (flip u) x.swap ≠ 0 ∧ |ratio (flip v) (flip u) x.swap| ≤ 1/2 := by
  have a : X (flip u) x.swap = Y u x := swapD u h.su _
  have c : X (flip v) x.swap = Y v x := swapD v h.sv _
  have t := ratio_pair h (fun z => e (Or.inl z))
    (fun z => e (Or.inr ⟨z.1,z.2.trans (by norm_num)⟩))
  refine ⟨t.1,?_⟩
  by_cases k : X v x = 0
  · have d := h.det
    have tr := h.trace
    have l : Y v x = 0 := by rw [k] at d; nlinarith [congrArg (fun y => y * Y v x) tr]
    simp [ratio,c,l]
  have q : 2 < |ratio u v x| := lt_of_not_ge fun z => e (Or.inr ⟨k,z⟩)
  have prod : ratio u v x * ratio (flip v) (flip u) x.swap = 1 := by
    have nz := t.1
    rw [a] at nz
    unfold ratio
    rw [a,c]
    field_simp
    linear_combination h.det
  have j := congrArg abs prod
  rw [abs_mul,abs_one] at j
  nlinarith

lemma intersect_bound {s : ℝ} (hr : 0 < r)
    (a : x ∈ Metric.ball (0:Pt) (r/32)) (b : y ∈ Metric.ball (0:Pt) (r/32))
    {f : ℝ} (hf : |f| ≤ 1) (hs : |s| ≤ 1/2) :
    ∃ z ∈ Metric.ball (0:Pt) r, z.1 = x.1 + (z.2-x.2)*f ∧ z.2 = y.2 + (z.1-y.1)*s := by
  let A := x.1-x.2*f
  let B := y.2-y.1*s
  have ax := ball_iff.mp a
  have by' := ball_iff.mp b
  have l : |A| < r/16 := by
    refine (abs_sub _ _).trans_lt ?_
    rw [abs_mul]
    linarith [mul_le_of_le_one_right (abs_nonneg x.2) hf,ax.1,ax.2]
  have j : |B| < r/16 := by
    refine (abs_sub _ _).trans_lt ?_
    rw [abs_mul]
    linarith [mul_le_of_le_one_right (abs_nonneg y.1) (show |s| ≤ 1 by linarith),by'.1,by'.2]
  have den : 1/2 ≤ 1-f*s := by
    have q := le_abs_self (f*s)
    rw [abs_mul] at q
    linarith [mul_le_of_le_one_left (abs_nonneg s) hf]
  have nd : 0 < 1-f*s := by linarith
  refine ⟨((A+f*B)/(1-f*s),(B+s*A)/(1-f*s)),ball_iff.mpr ?_,?_,?_⟩
  · simp only [abs_div,abs_of_pos nd,div_lt_iff₀ nd]
    have low := mul_le_mul_of_nonneg_left den hr.le
    constructor
    · refine (abs_add_le _ _).trans_lt ?_
      rw [abs_mul]
      linarith [mul_le_of_le_one_left (abs_nonneg B) hf]
    · refine (abs_add_le _ _).trans_lt ?_
      rw [abs_mul]
      linarith [mul_le_of_le_one_left (abs_nonneg A) (show |s| ≤ 1 by linarith)]

  · change (A+f*B)/(1-f*s) = x.1 + ((B+s*A)/(1-f*s)-x.2)*f
    unfold A B; field_simp; ring
  · change (B+s*A)/(1-f*s) = y.2 + ((A+f*B)/(1-f*s)-y.1)*s
    unfold A B; field_simp; ring

lemma select_axes (h : Patch u v) :
    Adapted u v ∨ (Patch (flip v) (flip u) ∧ Adapted (flip v) (flip u)) := by
  obtain ⟨R,hr,H⟩ := Metric.mem_nhds_iff.mp h
  let B := Metric.ball (0:Pt) R
  have sw (z : Pt) (hz : z ∈ B) : PDE (flip v) (flip u) z :=
    (H (swap_ball.mpr hz)).flip
  by_cases e : ∃ᶠ x in 𝓝 (0:Pt), Narrow u v x
  · left
    have hp : 0 < R/32 := by positivity
    obtain ⟨x,hx,nx⟩ := frequently_iff.mp e (Metric.ball_mem_nhds _ hp)
    have sub := Metric.ball_subset_ball (x := (0:Pt)) (show R/32 ≤ R by linarith)
    filter_upwards [Metric.ball_mem_nhds (0:Pt) hp] with y hy
    by_contra he
    have sy := steep (H (sub hy)) he
    obtain ⟨z,hz,zx,zy⟩ := intersect_bound hr hx hy nx.2 sy.2
    have l := regular_chord Metric.isOpen_ball (convex_ball _ _) (fun _ t => H t)
      (sub hx) nx.1 hz zx
    have k := regular_chord Metric.isOpen_ball (convex_ball _ _) sw
      (swap_ball.mpr (sub hy)) sy.1 (swap_ball.mpr hz) zy
    have j := l.2
    have i := k.2
    simp only [data,Prod.mk.injEq] at j i
    have p := H hz
    have a : X (flip u) z.swap = Y u z := swapD u p.su _
    have b : X (flip v) z.swap = Y v z := swapD v p.sv _
    have q : ratio u v z * ratio (flip v) (flip u) z.swap = 1 := by
      have nz := k.1; rw [a] at nz
      have ne := l.1
      unfold ratio; rw [a,b]; field_simp
      linear_combination p.det
    rw [j.2.2.1,i.2.2.1] at q
    have g := congrArg abs q
    rw [abs_mul,abs_one] at g
    linarith [mul_le_of_le_one_left (abs_nonneg (ratio (flip v) (flip u) y.swap)) nx.2,sy.2]
  · right
    have hh : Patch (flip v) (flip u) := by
      filter_upwards [Metric.ball_mem_nhds (0:Pt) hr] with z hz using sw z hz
    refine ⟨hh,?_⟩
    have ct : ContinuousAt Prod.swap (0:Pt) := continuous_swap.continuousAt
    filter_upwards [ct.eventually (h.and (not_frequently.mp e))] with z hz
    by_cases q : Stationary u v z.swap
    · left
      have a := hz.1
      exact ⟨(swapD v a.sv _).trans q.2.2.2,(swapD v a.sv _).trans q.2.2.1,
        (swapD u a.su _).trans q.2.1,(swapD u a.su _).trans q.1⟩
    have w := ratio_pair hz.1 q hz.2
    exact Or.inr ⟨w.1,w.2.trans (by norm_num)⟩
end Rows

end
end UC
