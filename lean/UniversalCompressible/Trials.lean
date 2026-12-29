import UniversalCompressible.Classification

namespace UC
noncomputable section
open Set Filter Topology
open scoped ContDiff

/-! # Table 4. The actual polynomial energies
Here `Pass` uses precisely the same first Piola stress as `UniversalPair`.
-/
def halfTrace : Law := fun s => (1/2 : ℝ) • coord 0 s
def quarterSquare : Law := fun s => (1/4 : ℝ) • product 0 0 s
def H₁ : Law := fun s => coord 4 s + product 2 3 s
def H₂ : Law := fun s => coord 6 s + product 2 5 s
def combined : Law := fun s => H₁ s + (2 : ℝ) • H₂ s
def volumeAngle := product 2 8

def Pass (p : V) (c u n : Field) (W : Law) := Eqm p (stress (material c u n) W)
def FirstTwo (p : V) (c u n : Field) := Pass p c u n halfTrace ∧ Pass p c u n quarterSquare
def Four (p : V) (c u : Field) :=
  FirstTwo p c u 0 ∧ Pass p c u 0 (coord 3) ∧ Pass p c u 0 H₁
def Five (p : V) (c u n : Field) :=
  FirstTwo p c u n ∧ Pass p c u n (coord 3) ∧ Pass p c u n (coord 5) ∧ Pass p c u n combined
def Six (p : V) (c u n : Field) :=
  FirstTwo p c u n ∧ Pass p c u n (coord 3) ∧ Pass p c u n (coord 5) ∧
    Pass p c u n (coord 7) ∧ Pass p c u n H₁
def Seven (p : V) (c u n : Field) := Six p c u n ∧ Pass p c u n volumeAngle

variable {p : V} {c u n w : Field} {S : Strain} {A : Mat}

lemma smH₁ : ContDiff ℝ ∞ H₁ := (coord_sm _).add (product_sm _ _)
lemma smH₂ : ContDiff ℝ ∞ H₂ := (coord_sm _).add (product_sm _ _)
lemma smCombined : ContDiff ℝ ∞ combined :=
  smH₁.add ((contDiff_const (c := (2 : ℝ))).smul smH₂)

lemma first_two (hp : Placement p c) : FirstTwo p c u n ↔ Two p c := by
  let b := material c u n
  have r : Reg p (b.T 0) := (regF hp).congr (atom_zero hp)
  have a : Reg p (stress b (coord 0)) := by rw [stress_coord]; exact r
  have e : ∀ᶠ x in 𝓝 p, Sm (b.val 0) x := by
    rw [show b.val 0 = intensity c from funext (atom_intensity c u n)]
    exact regI hp
  have d : Reg p (stress b (product 0 0)) := by
    rw [stress_product]
    exact (r.scale e).add (r.scale e)
  unfold FirstTwo Pass halfTrace quarterSquare
  rw [stress_scale _ (coord_sm _),stress_scale _ (product_sm _ _),
      eqm_scale a (by norm_num),eqm_scale d (by norm_num),tests_Piola hp]

lemma UniversalPair.two (h : UniversalPair p c u n) (hp : Placement p c) : FirstTwo p c u n :=
  (first_two hp).mpr (affine_two hp (placement_of_universal hp h))

lemma UniversalPair.six (h : UniversalPair p c u n) (hp : Placement p c) : Six p c u n :=
  ⟨h.two hp,h _ (coord_sm _).contDiffAt,h _ (coord_sm _).contDiffAt,
    h _ (coord_sm _).contDiffAt,h _ smH₁.contDiffAt⟩

lemma pass_affine {W : Law} {P : Stress} (hp : Placement p c) (a : Affine p c)
    (hc : Matches p c S) (e : stress (affineTable (F c p) S u n) W = P) (r : Reg p P) :
    Pass p c u n W ↔ Eqm p P := by
  unfold Pass
  rw [eqm_congr (stress_freeze hp a hc W),e,eqm_push (F_inj hp) r]

lemma test4 (hp : Placement p c) (a : Affine p c) (hu : UnitField p u) :
    Pass p c u n (coord 3) ↔ ∀ᶠ x in 𝓝 p, dy u u x = 0 :=
  (pass_affine hp a (matches_physical hp) (stress_coord _ 3) (reg_outer hu.reg hu.reg)).trans
    (eqm_outer hu.reg)

lemma test6 (hp : Placement p c) (a : Affine p c) (hn : UnitField p n) :
    Pass p c u n (coord 5) ↔ ∀ᶠ x in 𝓝 p, dy n n x = 0 :=
  (pass_affine hp a (matches_physical hp) (stress_coord _ 5) (reg_outer hn.reg hn.reg)).trans
    (eqm_outer hn.reg)

lemma test8 (hp : Placement p c) (a : Affine p c) (h : Oblique p u n)
    (q : ConstantNear p (cosine u n)) :
    Pass p c u n (coord 7) ↔ ∀ᶠ x in 𝓝 p, mixed u n x = 0 :=
  (pass_affine hp a (matches_physical hp) (stress_coord _ 7)
    (reg_list (F c p) (physical hp) h.first.reg h.second.reg 7)).trans (eqm_mixed h q)

def Hstress (A : Mat) (S : Strain) (u : Field) :=
  wt S.C u + ((gram A).det • outer u u + scaleP (stretch S u) (tensor S.J))

lemma stressH₁ (A : Mat) (S : Strain) (u n : Field) :
    stress (affineTable A S u n) H₁ = Hstress A S u := by
  unfold H₁
  rw [stress_add _ (coord_sm _) (product_sm _ _),stress_coord,stress_product]
  rfl
lemma stressH₂ (A : Mat) (S : Strain) (u n : Field) :
    stress (affineTable A S u n) H₂ = Hstress A S n := by
  unfold H₂
  rw [stress_add _ (coord_sm _) (product_sm _ _),stress_coord,stress_product]
  rfl

lemma regH (A : Mat) (S : Strain) (hu : UnitField p u) : Reg p (Hstress A S u) :=
  (reg_wt _ hu).add ((reg_scale (reg_outer hu.reg hu.reg) _).add
    ((reg_tensor _).scale (smooth_list A S hu.reg hu.reg 3)))

lemma divH (hu : UnitField p u) (h : dy u u p = 0) (A : Mat) (S : Strain) :
    divP (Hstress A S u) p = Gforce S u p := by
  have r := reg_outer hu.reg hu.reg
  have t : ∀ᶠ x in 𝓝 p, Sm (stretch S u) x := smooth_list A S hu.reg hu.reg 3
  have y := (reg_tensor S.J).scale t
  unfold Hstress
  rw [div_add (reg_wt _ hu) ((reg_scale r _).add y),div_add (reg_scale r _) y,div_const r,
      div_outer hu.sm hu.sm,h,smul_zero,zero_add,div_wt S.C hu,div_tensor _ t.self_of_nhds]
  rfl

lemma testH (hp : Placement p c) (a : Affine p c) (hc : Matches p c S) (hu : UnitField p u)
    (d : ∀ᶠ x in 𝓝 p, dy u u x = 0) :
    Pass p c u n H₁ ↔ ∀ᶠ x in 𝓝 p, Gforce S u x = 0 := by
  rw [pass_affine hp a hc (stressH₁ _ _ _ _) (regH _ _ hu)]
  apply eventually_congr
  filter_upwards [hu.eventually_nhds,d] with x hx he
  rw [divH hx he]

lemma testBoth (hp : Placement p c) (a : Affine p c) (hc : Matches p c S)
    (hu : UnitField p u) (hn : UnitField p n)
    (d : ∀ᶠ x in 𝓝 p, dy u u x = 0) (e : ∀ᶠ x in 𝓝 p, dy n n x = 0) :
    Pass p c u n combined ↔ ∀ᶠ x in 𝓝 p, Gforce S u x + (2 : ℝ) • Gforce S n x = 0 := by
  have z : stress (affineTable (F c p) S u n) combined =
      Hstress (F c p) S u + (2 : ℝ) • Hstress (F c p) S n := by
    unfold combined
    rw [stress_add _ smH₁ (contDiff_const.smul smH₂),stress_scale _ smH₂,stressH₁,stressH₂]
  have r := regH (F c p) S hu
  have t := regH (F c p) S hn
  rw [pass_affine hp a hc z (r.add (reg_scale t _))]
  apply eventually_congr
  filter_upwards [hu.eventually_nhds,hn.eventually_nhds,d,e,r.near,t.near] with x hx hy hd he hr ht
  rw [div_add hr (reg_scale ht _),div_const ht,divH hx hd,divH hy he]

lemma testAngle (hp : Placement p c) (a : Affine p c) (hc : Matches p c S) (h : Oblique p u n) :
    Pass p c u n volumeAngle ↔ ConstantNear p (angle u n) := by
  have z : stress (affineTable (F c p) S u n) volumeAngle = scaleP (angle u n) (tensor S.J) := by
    unfold volumeAngle
    rw [stress_product]
    change (gram (F c p)).det • (0 : Stress) + _ = _
    rw [smul_zero,zero_add]
    rfl
  have t : ∀ᶠ x in 𝓝 p, Sm (angle u n) x := smooth_list (F c p) S h.first.reg h.second.reg 8
  rw [pass_affine hp a hc z ((reg_tensor _).scale t),← angle_test (S := S) h]
  apply eventually_congr
  filter_upwards [t] with x hx
  rw [div_tensor _ hx]

theorem four_tests (hp : Placement p c) (hu : UnitField p u) :
    UniversalPair p c u 0 ↔ Four p c u := by
  refine ⟨fun h => ⟨h.two hp,h _ (coord_sm _).contDiffAt,h _ smH₁.contDiffAt⟩,?_⟩
  rintro ⟨t,a,b⟩
  have f := two_affine hp ((first_two hp).mp t)
  have d := (test4 hp f hu).mp a
  have k := matches_physical hp
  exact (universal_ti hp k hu).mpr ⟨f,(line_tests_iff hu).mp ⟨d,(testH hp f k hu d).mp b⟩⟩

theorem five_tests (hp : Placement p c) (h : Frame p u n w) :
    UniversalPair p c u n ↔ Five p c u n := by
  refine ⟨fun e => ⟨e.two hp,e _ (coord_sm _).contDiffAt,e _ (coord_sm _).contDiffAt,
    e _ smCombined.contDiffAt⟩,?_⟩
  rintro ⟨t,a,b,m⟩
  have f := two_affine hp ((first_two hp).mp t)
  have d := (test4 hp f h.first).mp a
  have e := (test6 hp f h.rot.first).mp b
  have k := matches_physical hp
  exact (universal_ortho hp k h).mpr ⟨f,(orthotropic h).mp ((ortho_tests h).mp
    ⟨d,e,(testBoth hp f k h.first h.rot.first d e).mp m⟩)⟩

theorem six_tests (hp : Placement p c) (h : Oblique p u n) (q : ConstantNear p (angle u n)) :
    UniversalPair p c u n ↔ Six p c u n := by
  refine ⟨fun e => e.six hp,?_⟩
  rintro ⟨t,a,b,m,g⟩
  have f := two_affine hp ((first_two hp).mp t)
  have d := (test4 hp f h.first).mp a
  have e := (test6 hp f h.second).mp b
  have k := matches_physical hp
  exact (universal_mono hp k h).mpr ⟨f,(monoclinic h).mp ((mono_six h q).mp
    ⟨⟨d,(testH hp f k h.first d).mp g⟩,e,(test8 hp f h ((opening_iff h).mp q)).mp m⟩)⟩

theorem seven_tests (hp : Placement p c) (h : Oblique p u n) :
    UniversalPair p c u n ↔ Seven p c u n := by
  refine ⟨fun e => ⟨e.six hp,e _ (product_sm _ _).contDiffAt⟩,?_⟩
  rintro ⟨a,b⟩
  have f := two_affine hp ((first_two hp).mp a.1)
  exact (six_tests hp h ((testAngle hp f (matches_physical hp) h).mp b)).mpr a

end
end UC
