import UniversalCompressible.Fibres

namespace UC
noncomputable section
open Set Filter Topology
open scoped ContDiff

/-! # The cut equations and infinitesimal area (Theorem 6.3)
We work with the restriction of the actual slope to the horizontal cut.
Only the 2 × 2 horizontal block of its derivative enters the area law.
-/

def cutTr (L : EndV) := L (basisVector 0) 0 + L (basisVector 1) 1
def cutDet (L : EndV) :=
  L (basisVector 0) 0 * L (basisVector 1) 1 - L (basisVector 1) 0 * L (basisVector 0) 1
def area (L : EndV) (z : ℝ) :=
  (1+z*L (basisVector 0) 0)*(1+z*L (basisVector 1) 1) -
    z*L (basisVector 1) 0*(z*L (basisVector 0) 1)

theorem area_poly (L : EndV) (z : ℝ) :
    area L z = 1 + z * cutTr L + z^2 * cutDet L := by
  unfold area cutTr cutDet
  ring
theorem area_iff (L : EndV) :
    (∀ᶠ z in 𝓝 (0:ℝ), area L z = 1) ↔ cutTr L = 0 ∧ cutDet L = 0 := by
  constructor
  · intro h
    obtain ⟨r,hr,H⟩ := Metric.mem_nhds_iff.mp h
    have a : area L (r/2) = 1 := H (by
      rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_lt]; constructor <;> linarith)
    have b : area L (-r/2) = 1 := H (by
      rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_lt]; constructor <;> linarith)
    rw [area_poly] at a b
    exact ⟨(mul_eq_zero.mp (show r * cutTr L = 0 by linear_combination a-b)).resolve_left hr.ne',
      (mul_eq_zero.mp (show r^2 * cutDet L = 0 by linear_combination 2*a+2*b)).resolve_left
        (pow_ne_zero _ hr.ne')⟩
  · rintro ⟨a,b⟩
    exact Eventually.of_forall fun z => by simp [area_poly,a,b]

lemma hor_apply (L : EndV) {t : V} (h : t 2 = 0) :
    L t = t 0 • L (basisVector 0) + t 1 • L (basisVector 1) := by
  simpa only [Fin.sum_univ_three,h,zero_smul,add_zero] using (expand L t).symm

lemma cut_nil (L : EndV) (hz : ∀ t, L t 2 = 0) (a : cutTr L = 0) (b : cutDet L = 0)
    {t : V} (ht : t 2 = 0) : L (L t) = 0 := by
  unfold cutTr at a
  unfold cutDet at b
  have i : L (L (basisVector 0)) = 0 := by
    rw [hor_apply L (hz _)]
    funext j
    fin_cases j <;> simp [hz]
    · linear_combination L (basisVector 0) 0 * a - b
    · linear_combination L (basisVector 0) 1 * a
  have k : L (L (basisVector 1)) = 0 := by
    rw [hor_apply L (hz _)]
    funext j
    fin_cases j <;> simp [hz]
    · linear_combination L (basisVector 1) 0 * a
    · linear_combination L (basisVector 1) 1 * a - b
  rw [hor_apply L ht,map_add,map_smul,map_smul,i,k,smul_zero,smul_zero,add_zero]

variable {p x : V} {u W : Field}
def site (p : V) (W : Field) (x : V) := x - (x 2-p 2) • W x
def Charted (p : V) (W : Field) := ∀ᶠ x in 𝓝 p, W (site p W x) = W x
def CutLaw (p : V) (W : Field) :=
  ∀ᶠ x in 𝓝 p, x 2 = p 2 → cutTr (D W x) = 0 ∧ cutDet (D W x) = 0

lemma site_smooth (p : V) (h : Sm W x) : Sm (site p W) x :=
  contDiffAt_id.sub (((ContinuousLinearMap.proj 2 : V →L[ℝ] ℝ).contDiff.contDiffAt.sub
    contDiffAt_const).smul h)

lemma site_near (h : Sm W p) : Tendsto (site p W) (𝓝 p) (𝓝 p) := by
  have a : Tendsto (site p W) (𝓝 p) (𝓝 (site p W p)) := (site_smooth p h).continuousAt
  simpa [site] using a

lemma site_der (h : Sm W x) (p t : V) :
    D (site p W) x t = t - ((x 2-p 2) • D W x t + t 2 • W x) := by
  have d := (ContinuousLinearMap.proj 2 : V →L[ℝ] ℝ).hasFDerivAt (x := x)
  exact DFunLike.congr_fun (((hasFDerivAt_id (𝕜 := ℝ) x).sub
    ((d.sub_const (p 2)).smul (diff h).hasFDerivAt)).fderiv) t

lemma charted (h : Regular p W) (a : ∀ᶠ x in 𝓝 p, D W x (W x) = 0) : Charted p W := by
  obtain ⟨r,hr,H⟩ := Metric.mem_nhds_iff.mp (h.and a)
  have nb := Metric.ball_mem_nhds p hr
  filter_upwards [nb,(site_near h.self_of_nhds) nb] with x hx hy
  rw [site,sub_eq_add_neg,← neg_smul]
  exact chord (convex_ball p r) (fun _ hz => (H hz).1) (fun _ hz => (H hz).2) hx
    (by simpa only [site,sub_eq_add_neg,neg_smul] using hy)

lemma cut_necessary (h : Transversal p u) (s : ∀ᶠ x in 𝓝 p, Straight u x) :
    CutLaw p (rise u) := by
  filter_upwards [h.near,s.eventually_nhds] with x hx hs _
  let L := D (rise u) x
  have z : ∀ t, L t 2 = 0 := horizontal hx.sm (hx.near.mono fun _ ht => ht.up)
  have tr0 := (hx.equiv.mp hs.self_of_nhds).2
  change tr L = 0 at tr0
  rw [tr,Fin.sum_univ_three,z,add_zero] at tr0
  refine ⟨tr0,?_⟩
  have sq : L (L (basisVector 0)) = 0 := rise_square hx hs _
  rw [hor_apply L (z _)] at sq
  have e := congrFun sq 0
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at e
  change cutDet L = 0
  unfold cutDet
  linear_combination L (basisVector 0) 0 * tr0 - e

lemma cut_sufficient (h : Transversal p u) (q : Charted p (rise u)) (c : CutLaw p (rise u)) :
    ∀ᶠ x in 𝓝 p, Straight u x := by
  let W := rise u
  have a := site_near h.sm
  filter_upwards [h.near,q.eventually_nhds,a.eventually (h.near.and c)] with x hx he hy
  apply hx.equiv.mpr
  let y := site p W x
  let L := D W x
  let B := D W y
  have hz : y 2 = p 2 := by simp [y,site,W,hx.up]
  have b := hy.2 hz
  have zL : ∀ t, L t 2 = 0 := horizontal hx.sm (hx.near.mono fun _ hr => hr.up)
  have zB : ∀ t, B t 2 = 0 := horizontal hy.1.sm (hy.1.near.mono fun _ hr => hr.up)
  have eq (t) : L t = B (t - ((x 2-p 2) • L t + t 2 • W x)) := by
    have d := (show W ∘ site p W =ᶠ[𝓝 x] W from he).fderiv_eq (𝕜 := ℝ)
    rw [fderiv_comp x (diff hy.1.sm) (diff (site_smooth p hx.sm))] at d
    have dd : L t = B (D (site p W) x t) := DFunLike.congr_fun d.symm t
    rw [site_der hx.sm] at dd
    exact dd
  have bl (t) : B (L t) = 0 := by
    rw [eq]
    apply cut_nil B zB b.1 b.2
    simp [zL,show W x 2 = 1 from hx.up]
  have flat' (t) : L t = B t - t 2 • B (W x) := by
    conv_lhs => rw [eq]
    rw [map_sub,map_add,map_smul,map_smul,bl,smul_zero,zero_add]
  constructor
  · change L (W x) = 0
    rw [flat',show W x 2 = 1 from hx.up,one_smul,sub_self]
  · change tr L = 0
    rw [tr,Fin.sum_univ_three,zL,add_zero,flat',flat' (basisVector 1)]
    simp [basisVector,Pi.single_apply]; exact b.1

theorem slope_iff (h : Transversal p u) :
    (∀ᶠ x in 𝓝 p, Straight u x) ↔ Charted p (rise u) ∧ CutLaw p (rise u) := by
  refine ⟨fun e => ⟨?_,cut_necessary h e⟩,fun e => cut_sufficient h e.1 e.2⟩
  exact charted (h.near.mono fun _ hx => hx.sm)
    ((h.near.and e).mono fun _ hx => (hx.1.equiv.mp hx.2).1)

theorem theorem6_3 {c} (hp : Placement p c) (ha : Affine p c) (h : Transversal p u)
    (s : Spherical (strainOp (F c p))) :
    UniversalPair p c u 0 ↔ Charted p (rise u) ∧ CutLaw p (rise u) := by
  rw [ti_spherical hp h.1 s,and_iff_right ha,slope_iff h]

end
end UC
