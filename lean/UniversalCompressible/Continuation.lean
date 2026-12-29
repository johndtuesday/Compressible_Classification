import UniversalCompressible.Frame

namespace UC
noncomputable section
open Set Filter Topology
open scoped ContDiff

/-! ## Continuation through stationary particles (§7.6.1) -/
variable {p : V} {u v w : Field}

lemma slice_local {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : V → E} {m : V} (hf : ∀ᶠ x in 𝓝 p, Sm f x)
    (ht : ∀ᶠ x in 𝓝 p, ∀ t : V, m ⬝ᵥ t = 0 → fderiv ℝ f x t = 0) :
    ∀ᶠ y in 𝓝 p, m ⬝ᵥ y = m ⬝ᵥ p → f y = f p := by
  obtain ⟨r,hr,h⟩ := Metric.mem_nhds_iff.mp (hf.and ht)
  filter_upwards [Metric.ball_mem_nhds p hr] with y hy he
  apply along Metric.isOpen_ball (convex_ball p r) (fun _ hx => (h hx).1)
    hy (Metric.mem_ball_self hr)
  exact fun _ hx => (h hx).2 _ (by rw [dotProduct_sub,he,sub_self])

lemma slice_D {m : V} (hv : UnitField p v) (h : Layer p m v) :
    ∀ᶠ y in 𝓝 p, m ⬝ᵥ y = m ⬝ᵥ p → D v y = D v p := by
  apply slice_local (hv.mono fun _ hy => smoothD hy.1)
  filter_upwards [hv,h.eventually_nhds] with x hx he t ht
  apply ContinuousLinearMap.ext
  intro z
  have sym := hx.1.isSymmSndFDerivAt (by
    simp only [minSmoothness_of_isRCLikeNormedField]
    exact WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ from le_top))
  have eq : (fun y => D v y t) =ᶠ[𝓝 x] fun _ => 0 := he.mono fun _ hy => hy t ht
  have dz := eq.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_clm_apply (diff (smoothD hx.1)) (differentiableAt_const _)] at dz
  change fderiv ℝ (D v) x t z = 0
  rw [sym t z]
  simpa using DFunLike.congr_fun dz z

/-- A regular slice cannot end at an interior point. The pair of values
(u,Dv) is locally constant in that slice where active, and equality to the
initial pair is relatively closed by continuity. -/
theorem fill_slice {B : Set V} (cv : Convex ℝ B) (hf : ∀ x ∈ B, Flow x u v w)
    {x y : V} (hx : x ∈ B) (hy : y ∈ B) (a : Active u v x)
    (e : u x ⬝ᵥ y = u x ⬝ᵥ x) : Active u v y := by
  let s := B ∩ {z | u x ⬝ᵥ z = u x ⬝ᵥ x}
  have lin : IsLinearMap ℝ (fun z => u x ⬝ᵥ z) :=
    ⟨dotProduct_add _,fun t z => dotProduct_smul t _ z⟩
  have con : IsPreconnected s := (cv.inter (convex_hyperplane lin _)).isPreconnected
  let P := fun z => (u z,D v z) = (u x,D v x)
  have loc (z) (hz : z ∈ s) : ∀ᶠ t in 𝓝[s] z, P z ↔ P t := by
    have flow := hf z hz.1
    have hv := flow.rot.first
    by_cases q : P z
    · have ez := congrArg Prod.fst q
      have dz := congrArg Prod.snd q
      change u z = u x at ez
      change D v z = D v x at dz
      have az : Active u v z := by unfold Active; rw [ez,dz]; exact a
      have hu := fixed_of_D flow.first
        ((flow.near.and (flow.active_open az)).mono fun _ h => h.1.fixed h.2)
      have hd := slice_D hv (flow.planes hu).1.1
      filter_upwards [self_mem_nhdsWithin,hu.filter_mono nhdsWithin_le_nhds,
        hd.filter_mono nhdsWithin_le_nhds] with t ht hut hdt
      have he : u z ⬝ᵥ t = u z ⬝ᵥ z := by rw [ez,ht.2,hz.2]
      exact iff_of_true q (Prod.ext (hut.trans ez) ((hdt he).trans dz))
    · have hco : ContinuousAt (fun t => (u t,D v t)) z :=
        flow.first.sm.continuousAt.prodMk (smoothD hv.sm).continuousAt
      exact ((hco.eventually_ne q).filter_mono nhdsWithin_le_nhds).mono
        fun _ h => iff_of_false q h
  have eq : P x ↔ P y := con.induction₂ (fun z t => P z ↔ P t) loc
    (fun _ _ _ _ _ _ => Iff.trans) (fun _ _ _ _ => Iff.symm) ⟨hx,rfl⟩ ⟨hy,e⟩
  have r : (u y,D v y) = (u x,D v x) := eq.mp rfl
  obtain ⟨r1,r2⟩ := Prod.mk.inj r
  unfold Active
  rw [r1,r2]
  exact a

def meet (m n : V) (a b : ℝ) : V :=
  ((a-(m ⬝ᵥ n)*b)/(1-(m ⬝ᵥ n)^2)) • m +
  ((b-(m ⬝ᵥ n)*a)/(1-(m ⬝ᵥ n)^2)) • n

lemma meet_eq {m n : V} (hm : m ⬝ᵥ m = 1) (hn : n ⬝ᵥ n = 1)
    (he : 1-(m ⬝ᵥ n)^2 ≠ 0) (a b : ℝ) :
    m ⬝ᵥ meet m n a b = a ∧ n ⬝ᵥ meet m n a b = b := by
  simp only [meet,dotProduct_add,dotProduct_smul,hm,hn,smul_eq_mul,dotProduct_comm n m]
  constructor <;> field_simp <;> ring

lemma dot_cont {X : Type} [TopologicalSpace X] {f g : X → V} {x : X}
    (a : ContinuousAt f x) (b : ContinuousAt g x) :
    ContinuousAt (fun t => f t ⬝ᵥ g t) x :=
  by
    have h (i : I) : ContinuousAt (fun t => f t i * g t i) x :=
      ((continuous_apply i).continuousAt.comp a).mul ((continuous_apply i).continuousAt.comp b)
    simp only [dotProduct,Fin.sum_univ_three]
    exact ((h 0).add (h 1)).add (h 2)

theorem separate (f : Flow p u v w) (a : ∃ᶠ x in 𝓝 p, Active u v x) :
    ∀ᶠ y in 𝓝 p, ¬Active v w y := by
  obtain ⟨r,hr,H⟩ := Metric.mem_nhds_iff.mp f.near
  let B := Metric.ball p r
  let M := fun z : V × V => u z.1
  let N := fun z : V × V => v z.2
  let A := fun z : V × V => M z ⬝ᵥ (z.1-p)
  let G := fun z : V × V => N z ⬝ᵥ (z.2-p)
  let Q := fun z => p + meet (M z) (N z) (A z) (G z)
  let o := (p,p)
  have cm : ContinuousAt M o := f.first.sm.continuousAt.comp continuousAt_fst
  have cn : ContinuousAt N o := f.rot.first.sm.continuousAt.comp continuousAt_snd
  have ca : ContinuousAt A o := dot_cont cm (continuousAt_fst.sub continuousAt_const)
  have cb : ContinuousAt G o := dot_cont cn (continuousAt_snd.sub continuousAt_const)
  have ct := dot_cont cm cn
  have de : 1-(M o ⬝ᵥ N o)^2 ≠ 0 := by simp [M,N,o,f.atP.uv]
  have cd : ContinuousAt (fun z => 1-(M z ⬝ᵥ N z)^2) o := continuousAt_const.sub (ct.pow 2)
  have cq : ContinuousAt Q o := continuousAt_const.add
    ((((ca.sub (ct.mul cb)).div cd de).smul cm).add (((cb.sub (ct.mul ca)).div cd de).smul cn))
  have qo : Q o = p := by simp [Q,meet,A,G,o]
  have nb : ∀ᶠ z in 𝓝 (p,p), Q z ∈ B ∧ 1-(M z ⬝ᵥ N z)^2 ≠ 0 :=
    (cq.eventually (Metric.isOpen_ball.eventually_mem (by rw [qo]; exact Metric.mem_ball_self hr))).and
      (cd.eventually_ne de)
  rw [nhds_prod_eq] at nb
  obtain ⟨s,hs,t,ht,hst⟩ := mem_prod_iff.mp nb
  obtain ⟨x,⟨hx,hxs⟩,ha⟩ := frequently_iff.mp a (inter_mem (Metric.ball_mem_nhds p hr) hs)
  filter_upwards [Metric.ball_mem_nhds p hr,ht] with y hy hyt hb
  have hq : Q (x,y) ∈ B ∧ 1-(u x ⬝ᵥ v y)^2 ≠ 0 := hst (a := (x,y)) ⟨hxs,hyt⟩
  have ex := meet_eq (H hx).atP.uu (H hy).atP.vv hq.2 (A (x,y)) (G (x,y))
  have e1 : u x ⬝ᵥ Q (x,y) = u x ⬝ᵥ x := by
    unfold Q M N
    rw [dotProduct_add,ex.1]
    simp [A,M,dotProduct_sub]
  have e2 : v y ⬝ᵥ Q (x,y) = v y ⬝ᵥ y := by
    unfold Q M N
    rw [dotProduct_add,ex.2]
    simp [G,N,dotProduct_sub]
  exact (H hq.1).unique
    (fill_slice (convex_ball p r) (fun _ h => H h) hx hq.1 ha e1)
    (fill_slice (convex_ball p r) (fun _ h => (H h).rot) hy hq.1 hb e2)

/-- The same axis works around the original particle, including a particle
where all three rates vanish. -/
theorem fixed_axis (f : Flow p u v w) : Uniform p u ∨ Uniform p v ∨ Uniform p w := by
  have lock {a b c : Field} (g : Flow p a b c)
      (h : ∀ᶠ x in 𝓝 p, ¬Active b c x) (k : ∀ᶠ x in 𝓝 p, ¬Active c a x) :
      Uniform p a := fixed_of_D g.first
    ((g.near.and (h.and k)).mono fun _ q => q.1.locked q.2.1 q.2.2)
  by_cases a : ∃ᶠ x in 𝓝 p, Active u v x
  · have k : ∀ᶠ x in 𝓝 p, ¬Active w u x :=
      not_frequently.mp fun b => (a.and_eventually (separate f.rot.rot b)).exists.elim
        fun _ h => h.2 h.1
    exact Or.inl (lock f (separate f a) k)
  by_cases b : ∃ᶠ x in 𝓝 p, Active v w x
  · exact Or.inr (Or.inl (lock f.rot (separate f.rot b) (not_frequently.mp a)))
  exact Or.inr (Or.inr (lock f.rot.rot (not_frequently.mp a) (not_frequently.mp b)))

end
end UC
