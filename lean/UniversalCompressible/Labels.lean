import UniversalCompressible.Noncrossing

namespace UC
noncomputable section
open Set Filter Topology
open scoped ContDiff

namespace Rows
open scoped NNReal
variable {x y : Pt} {u v : Fn} {r : ℝ}
/-! ## Lipschitz labels, including stationary chords -/
def labelSet (v : Fn) (R : ℝ) := {t : ℝ | |t| < R/8 ∧ X v (t,0) ≠ 0}
def atAxis (u v : Fn) (t : ℝ) := ratio u v (t,0)
def row (f : ℝ → ℝ) (t h : ℝ) : Pt := (t+h*f t,h)

theorem extend_labels {R : ℝ} (hr : 0 < R)
    (h : ∀ x ∈ Metric.ball (0:Pt) R, PDE u v x ∧ Bounded u v x) :
    ∃ (K : ℝ≥0) (f : ℝ → ℝ), LipschitzWith K f ∧ EqOn (atAxis u v) f (labelSet v R) := by
  let K : ℝ≥0 := ⟨8/R,by positivity⟩
  have e : LipschitzOnWith K (atAxis u v) (labelSet v R) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro a ha b hb
    have P (t) (ht : t ∈ labelSet v R) : (t,0) ∈ Metric.ball (0:Pt) R := by
      exact ball_iff.mpr ⟨by dsimp; linarith [ht.1],by simpa using hr⟩
    have bound : |atAxis u v a| ≤ 2 :=
      ((h _ (P a ha)).2.resolve_left (fun g => ha.2 g.2.2.1)).2
    rw [Real.dist_eq,Real.dist_eq]
    by_contra! q
    let f := atAxis u v a
    let g := atAxis u v b
    have nz : 0 < |f-g| := lt_of_le_of_lt (mul_nonneg K.coe_nonneg (abs_nonneg _)) q
    let s := (b-a)/(f-g)
    have hs : |s| < R/8 := by
      unfold s
      rw [abs_div,abs_sub_comm b a,div_lt_iff₀ nz]
      change 8/R * |a-b| < |f-g| at q
      rw [div_mul_eq_mul_div,div_lt_iff₀ hr] at q
      linarith
    let z := (a+s*f,s)
    have hz : z ∈ Metric.ball (0:Pt) R := by
      have w : |s*f| ≤ |s| *2 := by rw [abs_mul]; exact mul_le_mul_of_nonneg_left bound (abs_nonneg _)
      exact ball_iff.mpr ⟨(abs_add_le _ _).trans_lt (by linarith [ha.1]),by change |s| < R; linarith⟩
    have ax := regular_chord Metric.isOpen_ball (convex_ball _ _) (fun _ ht => (h _ ht).1)
      (P a ha) ha.2 hz (by simp [z,f,atAxis])
    have bx := regular_chord Metric.isOpen_ball (convex_ball _ _) (fun _ ht => (h _ ht).1)
      (P b hb) hb.2 hz (by
        change a+s*f=b+(s-0)*g
        have w : s*(f-g)=b-a := div_mul_cancel₀ _ (abs_pos.mp nz)
        linear_combination w)
    have j := ax.2.symm.trans bx.2
    simp only [data,Prod.mk.injEq] at j
    exact (abs_pos.mp nz) (sub_eq_zero.mpr j.2.2.1)
  obtain ⟨f,hf,he⟩ := e.extend_real
  exact ⟨K,f,hf,he⟩

variable {K : ℝ≥0} {f : ℝ → ℝ}
def Thin (K : ℝ≥0) (s : ℝ) := |s| * (K:ℝ) < 1/2
lemma thin_near (K : ℝ≥0) : ∀ᶠ s in 𝓝 (0:ℝ), Thin K s :=
  (continuousAt_id.abs.mul (continuousAt_const (y := (K:ℝ)))).eventually
    (gt_mem_nhds (by simp))
lemma lower_bound (hf : LipschitzWith K f) {s : ℝ} (hs : Thin K s) (a b : ℝ) :
    |a-b| ≤ 2 * |(a+s*f a)-(b+s*f b)| := by
  have d := hf.dist_le_mul a b
  rw [Real.dist_eq, Real.dist_eq] at d
  have w := mul_le_mul_of_nonneg_left d (abs_nonneg s)
  unfold Thin at hs
  have h := abs_sub ((a+s*f a)-(b+s*f b)) (s*(f a-f b))
  rw [show a+s*f a-(b+s*f b)-s*(f a-f b) = a-b by ring,abs_mul] at h
  linarith [mul_le_mul_of_nonneg_right hs.le (abs_nonneg (a-b))]

lemma row_unique (hf : LipschitzWith K f) {s a b : ℝ} (hs : Thin K s)
    (e : a+s*f a = b+s*f b) : a = b := by
  have h := lower_bound hf hs a b
  rw [e,sub_self,abs_zero,mul_zero] at h
  exact sub_eq_zero.mp (abs_nonpos_iff.mp h)

lemma row_deriv {t s : ℝ} (f : ℝ → ℝ) : HasDerivAt (row f t) (f t,1) s := by
  rw [show row f t = line (t,0) (f t) by funext y; simp [line,row]]
  exact lineD _ _ _

def InRow (u v : Fn) (f : ℝ → ℝ) (z : Pt) :=
  let q := row f z.1 z.2
  SmoothAt u q ∧ SmoothAt v q ∧ fderiv ℝ u q (f z.1,1) = 0 ∧ fderiv ℝ v q (f z.1,1) = 0

lemma row_transport {R : ℝ} (hr : 0 < R)
    (h : ∀ x ∈ Metric.ball (0:Pt) R, PDE u v x ∧ Bounded u v x)
    (hf : LipschitzWith K f) (agree : EqOn (atAxis u v) f (labelSet v R)) :
    ∀ᶠ z in 𝓝 (0:Pt), InRow u v f z := by
  have cr : Continuous (fun z : Pt => row f z.1 z.2) :=
    (continuous_fst.add (continuous_snd.mul (hf.continuous.comp continuous_fst))).prodMk continuous_snd
  have co : Tendsto (fun z : Pt => row f z.1 z.2) (𝓝 0) (𝓝 0) :=
    by simpa [row] using cr.continuousAt.tendsto (x := (0:Pt))
  have b := Metric.ball_mem_nhds (0:Pt) (show 0 < R/32 by positivity)
  have sh : ∀ᶠ z : Pt in 𝓝 0, Thin K z.2 :=
    (show ContinuousAt Prod.snd (0:Pt) from continuousAt_snd).eventually (thin_near K)
  filter_upwards [co b,sh] with z hz hs
  let q := row f z.1 z.2
  have hq : q ∈ Metric.ball (0:Pt) R := Metric.ball_subset_ball (by linarith : R/32 ≤ R) hz
  have e := h _ hq
  refine ⟨e.1.su,e.1.sv,?_⟩
  rcases e.2 with st | ⟨nz,bd⟩
  · exact ⟨by rw [dir,st.1,st.2.1]; ring,by rw [dir,st.2.2.1,st.2.2.2]; ring⟩
  let t := q.1 - q.2 * ratio u v q
  have ht : |t| < R/8 := by
    refine (abs_sub _ _).trans_lt ?_
    have l := ball_iff.mp (show q ∈ Metric.ball (0:Pt) (R/32) from hz)
    rw [abs_mul]
    linarith [l.1,l.2,mul_le_mul_of_nonneg_left bd (abs_nonneg q.2)]
  have m : (t,0) ∈ Metric.ball (0:Pt) R := ball_iff.mpr
    ⟨by dsimp; linarith,by simpa using hr⟩
  have y := regular_chord Metric.isOpen_ball (convex_ball _ _) (fun _ a => (h _ a).1)
    hq nz m (by simp [t,sub_eq_add_neg])
  have k := y.2
  simp only [data,Prod.mk.injEq] at k
  have d : f t = ratio u v q := (agree (show t ∈ labelSet v R from ⟨ht,y.1⟩)).symm.trans k.2.2.1
  have eq : z.1 = t := by
    apply row_unique hf hs
    rw [d]
    change q.1 = t+q.2*ratio u v q
    unfold t; ring
  have g : f z.1 = ratio u v q := (congrArg f eq).trans d
  rw [g]
  exact Good.ann ⟨e.1,nz⟩

def Copied (u v : Fn) (f : ℝ → ℝ) (z : Pt) :=
  u (row f z.1 z.2) = u (z.1,0) ∧ v (row f z.1 z.2) = v (z.1,0)

lemma copy_row (a : ∀ᶠ z in 𝓝 (0:Pt), InRow u v f z) :
    ∀ᶠ z in 𝓝 (0:Pt), Copied u v f z := by
  obtain ⟨R,hr,H⟩ := Metric.mem_nhds_iff.mp a
  filter_upwards [Metric.ball_mem_nhds (0:Pt) hr] with z hz
  have b := ball_iff.mp hz
  have h (s) (hs : s ∈ Metric.ball (0:ℝ) R) : InRow u v f (z.1,s) :=
    H (ball_iff.mpr ⟨b.1,by simpa [Metric.mem_ball,Real.norm_eq_abs] using hs⟩)
  have aux (g : Fn) (hd : ∀ s ∈ Metric.ball (0:ℝ) R,
      HasDerivAt (g ∘ row f z.1) 0 s) : g (row f z.1 z.2) = g (z.1,0) := by
    have eq := Metric.isOpen_ball.is_const_of_deriv_eq_zero (convex_ball (0:ℝ) R).isPreconnected
      (f := g ∘ row f z.1) (fun _ hs => (hd _ hs).differentiableAt.differentiableWithinAt)
      (fun _ hs => (hd _ hs).deriv)
      (show z.2 ∈ Metric.ball (0:ℝ) R by simpa [Metric.mem_ball] using b.2)
      (Metric.mem_ball_self hr)
    simpa [row] using eq
  constructor
  · apply aux
    intro s hs
    rw [← (h s hs).2.2.1]
    exact (dx (h s hs).1).hasFDerivAt.comp_hasDerivAt s (row_deriv f)
  · apply aux
    intro s hs
    rw [← (h s hs).2.2.2]
    exact (dx (h s hs).2.1).hasFDerivAt.comp_hasDerivAt s (row_deriv f)
end Rows

end
end UC
