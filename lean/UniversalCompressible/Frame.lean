import UniversalCompressible.OneLine

namespace UC
noncomputable section
open Set Filter Topology
open scoped ContDiff

/-! ## The moving frame (§7.6)
A rate is represented by the actual derivative of a field along another
axis. This avoids fixing signs for scalar connection coefficients.
-/
structure Frame (p : V) (u v w : Field) : Prop where
  smooth : ∀ᶠ x in 𝓝 p, Sm u x ∧ Sm v x ∧ Sm w x
  on : ∀ᶠ x in 𝓝 p, ON (u x) (v x) (w x)

variable {p : V} {u v w : Field}

namespace Frame
variable (f : Frame p u v w)
include f
lemma rot : Frame p v w u :=
  ⟨f.smooth.mono fun _ h => ⟨h.2.1,h.2.2,h.1⟩, f.on.mono fun _ h => h.rot⟩
lemma swap : Frame p v u w :=
  ⟨f.smooth.mono fun _ h => ⟨h.2.1,h.1,h.2.2⟩, f.on.mono fun _ h => h.swap⟩
lemma first : UnitField p u := (f.smooth.and f.on).mono fun _ h => ⟨h.1.1,h.2.uu⟩
lemma atP : ON (u p) (v p) (w p) := f.on.self_of_nhds
lemma near : ∀ᶠ x in 𝓝 p, Frame x u v w :=
  (f.smooth.eventually_nhds.and f.on.eventually_nhds).mono fun _ h => ⟨h.1,h.2⟩
lemma skew (t : V) : u p ⬝ᵥ D v p t + v p ⬝ᵥ D u p t = 0 :=
  orthD f.first.sm f.rot.first.sm (a := 0) (f.on.mono fun _ o => o.uv) t

lemma off (hu : D u p (u p) = 0) : ∃ a : ℝ, D v p (u p) = a • w p := by
  have e := f.skew (u p)
  rw [hu,dotProduct_zero,add_zero] at e
  exact ⟨_,by simpa only [e,f.rot.first.perp,zero_smul,zero_add] using
    f.atP.resolve (D v p (u p))⟩

lemma third (hu : Straight u p) (hv : Straight v p) : Straight w p := by
  have a : v p ⬝ᵥ D u p (v p) = 0 := by
    have h := f.skew (v p)
    simpa [hv.1] using h
  have b : u p ⬝ᵥ D v p (u p) = 0 := by simpa [hu.1] using f.skew (u p)
  have c := hu.2
  have d := hv.2
  rw [f.atP.trace,hu.1,a,dotProduct_zero,zero_add,zero_add] at c
  rw [f.atP.trace,hv.1,b,dotProduct_zero,zero_add,zero_add] at d
  have e : u p ⬝ᵥ D w p (w p) = 0 := by simpa [c] using f.rot.rot.skew (w p)
  have g : v p ⬝ᵥ D w p (w p) = 0 := by simpa [d] using f.rot.skew (w p)
  have i : u p ⬝ᵥ D w p (u p) = 0 := by simpa [hu.1] using f.rot.rot.skew (u p)
  have j : v p ⬝ᵥ D w p (v p) = 0 := by simpa [hv.1] using f.rot.skew (v p)
  constructor
  · simpa only [e,g,f.rot.rot.first.perp,zero_smul,zero_add] using f.atP.resolve (D w p (w p))
  · rw [f.atP.trace,i,j,f.rot.rot.first.perp,zero_add,zero_add]

lemma tangent (A : EndV) (hv : A (v p) = 0) (hw : A (w p) = 0) : Tangential (u p) A := by
  intro t ht
  rw [f.atP.resolve t,ht]
  simp [hv,hw]
end Frame

structure Flow (p : V) (u v w : Field) : Prop extends Frame p u v w where
  a : ∀ᶠ x in 𝓝 p, Straight u x
  b : ∀ᶠ x in 𝓝 p, Straight v x
  c : ∀ᶠ x in 𝓝 p, Straight w x

lemma makeFlow (f : Frame p u v w) (a : ∀ᶠ x in 𝓝 p, Straight u x)
    (b : ∀ᶠ x in 𝓝 p, Straight v x) : Flow p u v w :=
  ⟨f,a,b,(f.near.and (a.and b)).mono fun _ h => h.1.third h.2.1 h.2.2⟩

def Active (u v : Field) (x : V) := D v x (u x) ≠ 0

namespace Flow
variable (f : Flow p u v w)
include f
lemma rot : Flow p v w u := ⟨f.toFrame.rot,f.b,f.c,f.a⟩
lemma swap : Flow p v u w := ⟨f.toFrame.swap,f.b,f.a,f.c⟩
lemma near : ∀ᶠ x in 𝓝 p, Flow x u v w :=
  (f.toFrame.near.and (f.a.eventually_nhds.and (f.b.eventually_nhds.and
    f.c.eventually_nhds))).mono fun _ h => ⟨h.1,h.2.1,h.2.2.1,h.2.2.2⟩
lemma self : D u p (u p) = 0 := f.a.self_of_nhds.1

lemma other (h : Active u v p) : Active u w p := by
  obtain ⟨a,ha⟩ := f.off f.self
  intro he
  have e := f.rot.skew (u p)
  rw [he,ha,dotProduct_zero,zero_add,dotProduct_smul,f.atP.ww,smul_eq_mul,mul_one] at e
  exact h (by rw [ha,e,zero_smul])


lemma stop (h : Active u v p) : D v p (w p) = 0 := by
  obtain ⟨a,ha⟩ := f.off f.self
  have e := square_zero f.rot.first.director f.b (u p)
  rw [ha,map_smul] at e
  exact (smul_eq_zero.mp e).resolve_left fun z => h (by rw [ha,z,zero_smul])

lemma stopOther (h : Active u v p) : D w p (v p) = 0 :=
  f.swap.rot.stop (f.other h)

lemma fixed (h : Active u v p) : D u p = 0 := by
  apply f.atP.axes f.self
  · by_contra he
    exact f.other h (f.swap.stopOther he)
  · by_contra he
    exact h (f.rot.rot.stopOther he)

lemma unique (h : Active u v p) : ¬ Active v w p := fun he => he (f.stopOther h)

lemma locked (h : ¬ Active v w p) (k : ¬ Active w u p) : D u p = 0 := by
  apply f.atP.axes f.self
  · by_contra e
    exact h (f.swap.other e)
  · exact not_ne_iff.mp k

lemma firstLayer (h : D u p = 0) : Tangential (u p) (D v p) := by
  apply f.tangent _ f.rot.self
  by_contra he
  have e : Active w u p := f.rot.swap.other he
  exact e (by rw [h]; rfl)

lemma secondLayer (h : D u p = 0) : Tangential (u p) (D w p) :=
  f.swap.rot.firstLayer h

lemma stationary : D u p = 0 ∨ D v p = 0 ∨ D w p = 0 := by
  by_cases a : Active v w p
  · exact Or.inr (Or.inl (f.rot.fixed a))
  by_cases b : Active w u p
  · exact Or.inr (Or.inr (f.rot.rot.fixed b))
  exact Or.inl (f.locked a b)

lemma active_open (h : Active u v p) : ∀ᶠ x in 𝓝 p, Active u v x :=
  ((smoothD f.rot.first.sm).clm_apply f.first.sm).continuousAt.eventually_ne h

lemma planes (h : Uniform p u) : Plane p (u p) v ∧ Plane p (u p) w := by
  have a : ∀ᶠ x in 𝓝 p, Tangential (u p) (D v x) ∧ Tangential (u p) (D w x) ∧
      u p ⬝ᵥ v x = 0 ∧ u p ⬝ᵥ w x = 0 := by
    filter_upwards [f.near,h,fixedD h] with x fx hx hd
    rw [← hx]
    exact ⟨fx.firstLayer hd,fx.secondLayer hd,fx.atP.uv,fx.atP.uw⟩
  exact ⟨⟨a.mono fun _ hx => hx.1,a.mono fun _ hx => hx.2.2.1⟩,
    ⟨a.mono fun _ hx => hx.2.1,a.mono fun _ hx => hx.2.2.2⟩⟩

lemma mixed_locks (h : D u p (v p) + D v p (u p) = 0) : D w p = 0 := by
  have a : ¬ Active u v p := by
    intro he
    have z := f.fixed he
    exact he (by simpa [z] using h)
  have b : ¬ Active v w p := by
    intro he
    have z := not_ne_iff.mp a
    have y : Active v u p := f.rot.other he
    exact y (by simpa [z] using h)
  exact f.rot.rot.locked a b
end Flow

end
end UC
