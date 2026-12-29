import UniversalCompressible.Rows

namespace UC
noncomputable section
open Set Filter Topology
open scoped ContDiff

namespace Rows
/-! ## Regular chords (Proposition 6.4)
Use height as a parameter. On a regular chord the two quantities
k = fₓ/a and b = 1/a − ηk are constant. The identity a(b+ηk)=1
survives limits, so no such chord can acquire a stationary endpoint.
-/
variable {x y : Pt} {u v f : Fn} {t r : ℝ}

def line (x : Pt) (r t : ℝ) : Pt := (x.1 + (t-x.2)*r,t)
lemma lineD (x : Pt) (r t : ℝ) : HasDerivAt (line x r) (r,1) t := by
  simpa only [line,one_mul] using
    ((((hasDerivAt_id' t).sub_const x.2).mul_const r).const_add x.1).prodMk (hasDerivAt_id' t)
lemma lineC (x : Pt) (r : ℝ) : Continuous (line x r) :=
  continuous_iff_continuousAt.mpr fun t => (lineD x r t).continuousAt

lemma local_zero {g b : ℝ → ℝ} (e : g t = 0)
    (h : ∀ᶠ s in 𝓝 t, HasDerivAt g (b s * g s) s) (hb : ContinuousAt b t) :
    ∀ᶠ s in 𝓝 t, g s = 0 := by
  let K := ‖b t‖+1
  have he : ∀ᶠ s in 𝓝 t, ‖b s‖ < K := hb.norm.eventually (gt_mem_nhds (by unfold K; linarith))
  obtain ⟨d,hd,H⟩ := Metric.mem_nhds_iff.mp (h.and he)
  filter_upwards [Metric.ball_mem_nhds t hd] with s hs
  let a := fun z : ℝ => t + z * (s-t)
  have inside (z) (hz : z ∈ Icc (0:ℝ) 1) : a z ∈ Metric.ball t d := by
    rw [Metric.mem_ball,Real.dist_eq,show a z-t = z*(s-t) from by unfold a; ring,abs_mul,
      abs_of_nonneg hz.1]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (abs_nonneg _) hz.2)
      (by simpa [Metric.mem_ball,Real.dist_eq] using hs)
  have G (z) (hz : z ∈ Icc (0:ℝ) 1) :
      HasDerivAt (g ∘ a) (b (a z)*g (a z)*(s-t)) z := by
    have da : HasDerivAt a (s-t) z := by
      simpa [a] using ((hasDerivAt_id' z).mul_const (s-t)).const_add t
    exact (H (inside z hz)).1.comp z da
  have bound (z) (hz : z ∈ Ico (0:ℝ) 1) :
      ‖b (a z)*g (a z)*(s-t)‖ ≤ (K*‖s-t‖) * ‖(g ∘ a) z‖ + 0 := by
    simp only [norm_mul,Function.comp_apply,add_zero]
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (H (inside z (Ico_subset_Icc_self hz))).2.le (norm_nonneg _)) (norm_nonneg _)
  have z := norm_le_gronwallBound_of_norm_deriv_right_le
    (f := g ∘ a) (f' := fun z => b (a z)*g (a z)*(s-t)) (δ := 0)
    (fun y hy => (G y hy).continuousAt.continuousWithinAt)
    (fun y hy => (G y (Ico_subset_Icc_self hy)).hasDerivWithinAt)
    (by simp [a,e]) bound 1 (right_mem_Icc.mpr zero_le_one)
  rw [gronwallBound_ε0_δ0] at z
  simpa [a,add_comm] using norm_le_zero_iff.mp z

lemma local_direction (e : f (line x r t) = r)
    (h : ∀ᶠ z in 𝓝 (line x r t), SmoothAt f z ∧ T f f z = 0) :
    ∀ᶠ s in 𝓝 t, f (line x r s) = r := by
  let g := fun s => f (line x r s) - r
  let b := fun s => -X f (line x r s)
  have he : ∀ᶠ s in 𝓝 t, HasDerivAt g (b s * g s) s := by
    filter_upwards [(lineC x r).continuousAt.eventually h] with s hs
    have d := ((dx hs.1).hasFDerivAt.comp_hasDerivAt s (lineD x r s)).sub_const r
    have z := hs.2
    rw [T_eq] at z
    have eq : fderiv ℝ f (line x r s) (r,1) = b s * g s := by
      rw [dir]; unfold g b; dsimp
      linear_combination z
    rw [← eq]; exact d
  have c : ContinuousAt b t := ((sx h.self_of_nhds.1).continuousAt.comp
    (lineC x r).continuousAt).neg
  exact (local_zero (g := g) (b := b) (t := t) (sub_eq_zero.mpr e) he c).mono fun _ h => sub_eq_zero.mp h

lemma transport {g : Fn} (e : ∀ᶠ s in 𝓝 t, f (line x r s) = r)
    (h : ∀ᶠ z in 𝓝 (line x r t), SmoothAt g z ∧ T f g z = 0) :
    ∀ᶠ s in 𝓝 t, g (line x r s) = g (line x r t) := by
  have hd : ∀ᶠ s in 𝓝 t, HasDerivAt (g ∘ line x r) 0 s := by
    filter_upwards [e,(lineC x r).continuousAt.eventually h] with s hs hz
    have d := (dx hz.1).hasFDerivAt.comp_hasDerivAt s (lineD x r s)
    have z := hz.2
    unfold T at z
    rw [hs] at z
    rwa [z] at d
  obtain ⟨d,hr,H⟩ := Metric.mem_nhds_iff.mp hd
  filter_upwards [Metric.ball_mem_nhds t hr] with y hy
  exact Metric.isOpen_ball.is_const_of_deriv_eq_zero (convex_ball t d).isPreconnected
    (f := g ∘ line x r) (fun _ hx => (H hx).differentiableAt.differentiableWithinAt)
    (fun _ hx => (H hx).deriv) hy (Metric.mem_ball_self hr)

def data (u v : Fn) (z : Pt) := (u z,v z,ratio u v z,rate u v z,intercept u v z)
lemma Good.cont (h : Good u v x) : ContinuousAt (data u v) x :=
  h.1.su.continuousAt.prodMk (h.1.sv.continuousAt.prodMk
    (h.sr.continuousAt.prodMk (h.sk.continuousAt.prodMk h.si.continuousAt)))

lemma Good.ident (h : Good u v x) : X v x * (intercept u v x + x.2 * rate u v x) = 1 := by
  unfold intercept
  rw [sub_add_cancel,mul_inv_cancel₀ h.2]

theorem regular_chord {B : Set Pt} (ho : IsOpen B) (cv : Convex ℝ B)
    (h : ∀ z ∈ B, PDE u v z) (hx : x ∈ B) (ha : X v x ≠ 0)
    (hy : y ∈ B) (e : y.1 = x.1 + (y.2-x.2)*ratio u v x) :
    X v y ≠ 0 ∧ data u v y = data u v x := by
  let r := ratio u v x
  let l := line x r
  let s := l ⁻¹' B
  have c : Convex ℝ s := by
    intro a ha' b hb m n hm hn eq
    have E : l (m*a+n*b) = m • l a + n • l b := by
      ext <;> simp [l,line]
      linear_combination (x.2*r-x.1)*eq
    change l (m*a+n*b) ∈ B
    rw [E]; exact cv ha' hb hm hn eq
  let P := fun t => X v (l t) ≠ 0 ∧ data u v (l t) = data u v x
  let Z := fun t => X v (l t) * (intercept u v x + t * rate u v x)
  have ident (t) (ht : t ∈ s) (b : P t) : Z t = 1 := by
    have g : Good u v (l t) := ⟨h _ ht,b.1⟩
    have eq := b.2
    simp only [data,Prod.mk.injEq] at eq
    have j := g.ident
    rw [eq.2.2.2.1,eq.2.2.2.2] at j
    exact j
  have loc (t) (ht : t ∈ s) : ∀ᶠ a in 𝓝[s] t, P t ↔ P a := by
    have pt := h (l t) ht
    have ct := (lineC x r).continuousAt (x := t)
    by_cases z : X v (l t) = 0
    · have cz : ContinuousAt Z t := ((sx pt.sv).continuousAt.comp ct).mul
        (continuousAt_const.add (continuousAt_id.mul continuousAt_const))
      have nz : Z t ≠ 1 := by simp [Z,z]
      filter_upwards [self_mem_nhdsWithin,(cz.eventually_ne nz).filter_mono nhdsWithin_le_nhds]
        with a ha' ne
      exact iff_of_false (fun ht => ht.1 z) (fun q => ne (ident a ha' q))
    have g : Good u v (l t) := ⟨pt,z⟩
    have reg : ∀ᶠ a in 𝓝 (l t), Good u v a :=
      by
        filter_upwards [ho.mem_nhds ht,(sx pt.sv).continuousAt.eventually_ne z] with a ha₁ ha₂
        exact ⟨h a ha₁,ha₂⟩
    by_cases q : P t
    · have f : ratio u v (l t) = r := by
        have E := q.2
        simp only [data,Prod.mk.injEq] at E
        exact E.2.2.1
      have ld := local_direction (x := x) (r := r) (t := t) f (reg.eventually_nhds.mono
        fun _ b => ⟨b.self_of_nhds.sr,ratio_transport b⟩)
      have U := transport (g := u) ld (reg.mono fun _ b => ⟨b.1.su,b.ann.1⟩)
      have V' := transport (g := v) ld (reg.mono fun _ b => ⟨b.1.sv,b.ann.2⟩)
      have k := transport (g := rate u v) ld
        (reg.eventually_nhds.mono fun _ b => ⟨b.self_of_nhds.sk,(conserved b).1⟩)
      have i := transport (g := intercept u v) ld
        (reg.eventually_nhds.mono fun _ b => ⟨b.self_of_nhds.si,(conserved b).2⟩)
      apply Filter.Eventually.filter_mono nhdsWithin_le_nhds
      filter_upwards [ct.eventually reg,U,V',ld,k,i] with a ga ua va fa ka ia
      apply iff_of_true q
      refine ⟨ga.2,Eq.trans ?_ q.2⟩
      change data u v (line x r a) = data u v (line x r t)
      unfold data
      rw [ua,va,fa,ka,ia,show ratio u v (line x r t) = r from f]
    · have ne : data u v (l t) ≠ data u v x := fun a => q ⟨z,a⟩
      exact (((g.cont.comp ct).eventually_ne ne).filter_mono nhdsWithin_le_nhds).mono
        fun _ b => iff_of_false q (fun a => b a.2)
  have ex : l x.2 = x := by ext <;> simp [l,line]
  have ey : l y.2 = y := Prod.ext e.symm rfl
  have a : P x.2 := by unfold P; rw [ex]; exact ⟨ha,rfl⟩
  have eq := c.isPreconnected.induction₂ (fun z t => P z ↔ P t) loc
    (fun _ _ _ _ _ _ => Iff.trans) (fun _ _ _ _ => Iff.symm)
    (show x.2 ∈ s from show l x.2 ∈ B by rwa [ex])
    (show y.2 ∈ s from show l y.2 ∈ B by rwa [ey])
  have b := eq.mp a
  unfold P at b
  rwa [ey] at b
end Rows

end
end UC
