module

public import CoreLean.CentralBond
public import CoreLean.CurrentRemainder
public import CoreLean.HolderNorm
public import CoreLean.HolderTelescope
public import CoreLean.SA2d
public import CoreLean.WilsonLoop.Core.AverageCurvature
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Complex.CauchyConvex
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Complex.SchwarzLipschitz
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Normed.Ring.UnitsConj
public import CoreLean.WilsonLoop.Lattice.PlaqIn

/-!
# The curvature increment of a moved gauge field

## Main statements

* `MovedCurvature.exists_bound` controls the four-exponential product at two points.
* `exists_moved_curvature_split` splits the curvature into real Lie algebra valued forms
  and estimates them and the moved plaquettes.

## Implementation notes

The regular matrix `defect` vanishes on each of the first two axes. Schwarz in the other
three variables supplies the extra power of the spacing in its Lipschitz estimate.
For the pointwise bounds the gradient is read on squares in the set. For the path bound
we specify the two components of the gradient read along the path. These are available
from the square bounds if both transverse translates of the path lie in the set.

## References

Supplement `lem:moved-curvature`, `eq:moved-curvature`. Core `lem:product-plaquette`,
`eq:product-exponents`, `def:current`.
-/

@[expose] public section

open Matrix NormedSpace Metric
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open LatticePaths Transports

variable {N n : ℕ} {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Quad" => Mat × Mat × Mat × Mat

/-- The projection of the imaginary part takes values in the real Lie algebra even for
nonunitary matrices (Supplement, `lem:moved-curvature`). -/
theorem piIm_mem_lie (hG : G.LieInput) (Z : Mat) : piIm hG Z ∈ G.lie := by
  apply proj_mem_lie
  rw [conjTranspose_smul, conjTranspose_sub, conjTranspose_conjTranspose]
  have e : star (1 / (2 * Complex.I) : ℂ) = -(1 / (2 * Complex.I)) := by
    simp only [one_div, star_inv₀, star_mul', Complex.star_def, Complex.conj_I, map_ofNat]
    field_simp
  rw [e, neg_smul, ← smul_neg, neg_sub]

namespace MovedCurvature

/-- The two positive exponentials in Supplement `lem:moved-curvature`. -/
def left (z : Quad) : Mat :=
  exp (Complex.I • z.1) * exp (Complex.I • (z.2.1 + z.2.2.1))

/-- The two negative exponentials, in boundary order (Supplement `lem:moved-curvature`). -/
def right (z : Quad) : Mat :=
  exp (Complex.I • -(z.1 + z.2.2.2)) * exp (Complex.I • -z.2.1)

/-- The regular matrix `f(u,u',w,w')` of Supplement `lem:moved-curvature`. -/
def defect (z : Quad) : Mat := left z * right z - 1

private theorem differentiable_defect :
    Differentiable ℂ (defect (N := N)) := by
  have he : Differentiable ℂ (exp : Mat → Mat) := fun x ↦ (exp_analytic x).differentiableAt
  unfold defect left right
  refine Differentiable.sub (Differentiable.mul (Differentiable.mul
    (he.comp ?_) (he.comp ?_)) (Differentiable.mul (he.comp ?_) (he.comp ?_))) ?_ <;>
    fun_prop

@[simp] theorem defect_first (u : Mat) : defect (u, 0, 0, 0) = 0 := by
  simp only [defect, left, right, add_zero, smul_zero, exp_zero, mul_one, neg_zero, smul_neg]
  rw [BakerCampbellHausdorff.exp_mul_exp_neg ℂ, sub_self]

@[simp] theorem defect_second (v : Mat) : defect (0, v, 0, 0) = 0 := by
  simp only [defect, left, right, add_zero, smul_zero, exp_zero, one_mul, neg_zero, smul_neg]
  rw [BakerCampbellHausdorff.exp_mul_exp_neg ℂ, sub_self]

/-- Schwarz and Cauchy on the product of balls in Supplement `lem:moved-curvature`.
The other three arguments remain bounded by `m` even after changing the first one. -/
private theorem axis_bound {f : Quad → Mat} {B m : ℝ} (hB : 0 < B)
    (hf : Differentiable ℂ f) (hb : ∀ z, ‖z‖ ≤ 3 → ‖f z‖ ≤ B)
    (hzero : ∀ x, f (x, 0, 0, 0) = 0)
    {x x' : Mat} {y : Mat × Mat × Mat} (hx : ‖x‖ ≤ 2) (hx' : ‖x'‖ ≤ 2)
    (hy : ‖y‖ ≤ m) (hm : m ≤ 2) :
    ‖f (x, y) - f (x', y)‖ ≤ B * m * ‖x - x'‖ := by
  have h := Complex.norm_sub_le_of_eq_zero_snd (R := 2) (r := 1) (s := 3)
    (a := 0) (b := 0) one_pos hf.differentiableOn (B := B)
    (fun z hz ↦ hb z (by
      rw [Prod.norm_def]
      simpa [max_le_iff, show (2 : ℝ) + 1 = 3 by norm_num] using
        And.intro (mem_ball.mp hz.1).le (mem_ball.mp hz.2).le))
    (fun x _ ↦ hzero x) (x := x') (x' := x) (y := y)
    (by simpa using hx') (by simpa using hx)
    (by simpa using (hy.trans hm).trans_lt (by norm_num : (2 : ℝ) < 3))
  rw [sub_zero] at h
  have : 0 ≤ m := (norm_nonneg _).trans hy
  refine h.trans ?_
  gcongr
  linarith

/-- The two-point inequality of Supplement `lem:moved-curvature`. The product norm makes
the maximum exactly the largest of the eight input norms. -/
theorem exists_bound :
    ∃ C > (0 : ℝ), ∀ z z' : Quad, ‖z‖ ≤ 2 → ‖z'‖ ≤ 2 →
      ‖defect z - defect z'‖ ≤ C * (‖z.2.2.1 - z'.2.2.1‖ + ‖z.2.2.2 - z'.2.2.2‖ +
        max ‖z‖ ‖z'‖ * (‖z.1 - z'.1‖ + ‖z.2.1 - z'.2.1‖)) := by
  have hd := differentiable_defect (N := N)
  obtain ⟨K, hK⟩ := (isCompact_closedBall (0 : Quad) 3).exists_bound_of_continuousOn
    hd.continuous.continuousOn
  let B := max K 1
  have hB : 0 < B := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hb (z : Quad) (hz : ‖z‖ ≤ 3) := (hK z (by simpa using hz)).trans (le_max_left K 1)
  have hL {z t : Quad} (hz : ‖z‖ ≤ 2) (ht : ‖t‖ ≤ 2) :
      ‖defect z - defect t‖ ≤ B * ‖z - t‖ := by
    rw [← div_one B]
    refine (convex_closedBall (0 : Quad) 2).norm_image_sub_le_of_forall_ball_subset one_pos
      hd.differentiableOn (D := closedBall 0 3)
      (fun z hz ↦ hb z (by simpa using hz)) ?_ (by simpa using ht) (by simpa using hz)
    intro w hw
    exact (ball_subset_ball' (by rw [mem_closedBall] at hw; linarith)).trans ball_subset_closedBall
  refine ⟨B, hB, ?_⟩
  rintro ⟨u, v, w, t⟩ ⟨u', v', w', t'⟩ hz hz'
  let m := max ‖(u, v, w, t)‖ ‖(u', v', w', t')‖
  have hm : m ≤ 2 := max_le hz hz'
  have h : ‖(u, v, w, t)‖ ≤ m ∧ ‖(u', v', w', t')‖ ≤ m :=
    ⟨le_max_left _ _, le_max_right _ _⟩
  simp only [Prod.norm_def, max_le_iff] at h
  obtain ⟨⟨hu, hv, hw, ht⟩, hu', hv', hw', ht'⟩ := h
  have h₁ := axis_bound hB hd hb defect_first (hu.trans hm) (hu'.trans hm)
    (y := (v, w, t)) (by simp only [Prod.norm_def, max_le_iff]; exact ⟨hv, hw, ht⟩) hm
  have h₂ := axis_bound (f := fun z : Quad ↦ defect (z.2.1, z.1, z.2.2)) hB
    (hd.comp (f := fun z : Quad ↦ (z.2.1, z.1, z.2.2)) (by fun_prop))
    (fun z hz ↦ hb _ (by
      simp only [Prod.norm_def, max_le_iff] at hz ⊢
      exact ⟨hz.2.1, hz.1, hz.2.2⟩)) (fun v ↦ defect_second v)
    (hv.trans hm) (hv'.trans hm) (y := (u', w, t))
    (by simp only [Prod.norm_def, max_le_iff]; exact ⟨hu', hw, ht⟩) hm
  have hmid : ‖(u', v', w', t)‖ ≤ 2 :=
    le_trans (b := m) (by simp only [Prod.norm_def, max_le_iff]; exact ⟨hu', hv', hw', ht⟩) hm
  have h₃ := hL (z := (u', v', w, t)) (t := (u', v', w', t))
    (le_trans (b := m) (by simp only [Prod.norm_def, max_le_iff]; exact ⟨hu', hv', hw, ht⟩) hm)
    hmid
  have h₄ := hL hmid hz'
  simp only [Prod.mk_sub_mk, sub_self, Prod.norm_def, norm_zero, norm_nonneg,
    sup_of_le_left, sup_of_le_right] at h₃ h₄
  refine (norm_sub_le_norm_sub_add_norm_sub _ (defect (u', v, w, t)) _).trans ?_
  refine (add_le_add h₁ ((norm_sub_le_norm_sub_add_norm_sub _ (defect (u', v', w, t)) _).trans
    (add_le_add h₂ ((norm_sub_le_norm_sub_add_norm_sub _ (defect (u', v', w', t)) _).trans
      (add_le_add h₃ h₄))))).trans_eq ?_
  dsimp [m]
  ring

variable [NeZero n]

private def inputs (a : ℝ) (V : Config N n) (H : Form1 N n) (μ ν : Fin 4) (x : Site n) :
    Quad :=
  (a • H μ x, a • H ν x, a ^ 2 • gradU a V H (μ, ν) x, a ^ 2 • gradU a V H (ν, μ) x)

private def errorTerm (z : Quad) (P : Mat) :=
  (left z - 1) * (P - 1) * right z + (P - 1) * (right z - 1)

private def project (a : ℝ) (hG : G.LieInput) : Mat →ₗ[ℝ] Mat :=
  (a ^ 2)⁻¹ • piIm hG

variable {a r ρ t : ℝ} {S : Set (Site n)} {V : Config N n} {H : Form1 N n}
  {μ ν : Fin 4} {x y : Site n}

private theorem project_mem (a : ℝ) (hG : G.LieInput) (X : Mat) :
    project a hG X ∈ G.lie := by
  simpa only [project, LinearMap.smul_apply, Complex.coe_smul] using
    G.smul_mem_lie (piIm_mem_lie hG X) ((a ^ 2)⁻¹)

private theorem project_bound [NeZero N] (ha : 0 < a) (hr : 0 < r)
    (hG : G.LieInput) {X : Mat} (hX : ‖X‖ ≤ t * (a / r) ^ 2) :
    r ^ 2 * ‖project a hG X‖ ≤ Real.sqrt N * t := by
  rw [project, LinearMap.smul_apply, norm_smul, Real.norm_of_nonneg (by positivity)]
  refine le_trans (b := r ^ 2 * ((a ^ 2)⁻¹ * (Real.sqrt N * (t * (a / r) ^ 2)))) ?_
    (by field_simp; exact le_rfl)
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    ((norm_piIm_le hG _).trans (mul_le_mul_of_nonneg_left hX (by positivity)))
    (by positivity)) (by positivity)

/-- Core `eq:product-exponents` followed by the splitting of Supplement `lem:moved-curvature`. -/
private theorem plaq_sub_eq (ha : 0 < a) (V : Config N n) (H : Form1 N n)
    (μ ν : Fin 4) (x : Site n) :
    (plaq (expMul a H V) μ ν x : Mat) - (plaq V μ ν x : Mat) =
      defect (inputs a V H μ ν x) + errorTerm (inputs a V H μ ν x) (plaq V μ ν x) := by
  have he := (plaq_expMul_smul a H V μ ν x 1).1
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  simp only [one_smul, productExponent_two _ ha', productExponent_three _ ha'] at he
  rw [he]
  simp only [defect, errorTerm, inputs, gradU, left, right, mul_smul,
    smul_neg, smul_add, Complex.coe_smul, sq, neg_add, sub_eq_add_neg]
  noncomm_ring

/-- Core `def:current` only needs unitarity on the four edges here. -/
private theorem curv_eq_project (a : ℝ) (hG : G.LieInput)
    (hV : ∀ i z, z ∈ S → z + unit n i ∈ S → V i z ∈ G.carrier)
    (hx : PlaqIn S μ ν x) :
    curv a hG V μ ν x = project a hG ((plaq V μ ν x : Mat) - 1) := by
  have hp : plaq V μ ν x ∈ G.carrier := by
    rw [plaq_eq]
    exact G.carrier.mul_mem (G.carrier.mul_mem
      (G.carrier.mul_mem (hV _ _ hx.1 hx.2.1) (hV _ _ hx.2.1 hx.2.2.2))
      (G.carrier.inv_mem (hV _ _ hx.swap.2.1 hx.swap.2.2.2)))
      (G.carrier.inv_mem (hV _ _ hx.1 hx.2.2.1))
  rw [curv, project, LinearMap.smul_apply, piIm_sub_one hG (G.unitary _ hp),
    ← Complex.coe_smul, Complex.ofReal_inv, Complex.ofReal_pow]

private theorem scaled_norm {X : Mat} (ha : 0 < a) (hr : 0 < r)
    (h : r * ‖X‖ ≤ ρ) : ‖a • X‖ ≤ ρ * (a / r) := by
  rw [norm_smul, Real.norm_of_nonneg ha.le]
  exact le_trans (b := (r * ‖X‖) * (a / r)) (by field_simp; exact le_rfl)
    (mul_le_mul_of_nonneg_right h (by positivity))

private theorem pair_bound [NeZero N] {X Y : Mat} (hx : X ∈ G.lie) (hy : Y ∈ G.lie)
    (hX : ‖X‖ ≤ t) (hY : ‖Y‖ ≤ t) :
    ‖exp (Complex.I • X) * exp (Complex.I • Y)‖ ≤ 1 ∧
    ‖exp (Complex.I • X) * exp (Complex.I • Y) - 1‖ ≤ 2 * t := by
  have hu {Z : Mat} (hz : Z ∈ G.lie) : ‖exp (Complex.I • Z)‖ = 1 := by
    simpa using CentralBond.norm_exp_isX Z hz.1 1
  have hd {Z : Mat} (hz : Z ∈ G.lie) : ‖exp (Complex.I • Z) - 1‖ ≤ ‖Z‖ := by
    simpa using CentralBond.norm_exp_sub_exp_le Z 0 hz.1 (IsSelfAdjoint.zero _)
  constructor
  · exact (norm_mul_le _ _).trans_eq (by rw [hu hx, hu hy, one_mul])
  · rw [two_mul]
    exact (norm_mul_sub_one_le_of_norm_le_one (hu hx).le).trans
      (add_le_add ((hd hx).trans hX) ((hd hy).trans hY))

/-- Supplement `lem:moved-curvature`, small term before projection. The field supremum
at the two far edges bounds the transported exponents directly, giving `2ρa/r` per pair. -/
private theorem error_bound [NeZero N] (ha : 0 < a) (hr : 0 < r)
    (hV : ∀ i z, z ∈ S → z + unit n i ∈ S → V i z ∈ G.carrier)
    (hH : ∀ i z, z ∈ S → z + unit n i ∈ S → H i z ∈ G.lie ∧ r * ‖H i z‖ ≤ ρ)
    (hx : PlaqIn S μ ν x) {P : Mat} (hP : hs (P - 1) ≤ t * (a / r) ^ 2) :
    ‖errorTerm (inputs a V H μ ν x) P‖ ≤
      4 * Real.sqrt N * t * ρ * (a / r) * (a / r) ^ 2 := by
  have base {i j} (hp : PlaqIn S i j x) :
      a • H i x ∈ G.lie ∧ ‖a • H i x‖ ≤ ρ * (a / r) := by
    obtain ⟨hl, hb⟩ := hH _ _ hp.1 hp.2.1
    exact ⟨by simpa only [Complex.coe_smul] using G.smul_mem_lie hl a, scaled_norm ha hr hb⟩
  have side {i j} (hp : PlaqIn S i j x) :
      a • H j x + a ^ 2 • gradU a V H (i, j) x ∈ G.lie ∧
      ‖a • H j x + a ^ 2 • gradU a V H (i, j) x‖ ≤ ρ * (a / r) := by
    have e := congrArg (a • ·) (productExponent_two a (by exact_mod_cast ha.ne') H V i j x)
    rw [Complex.coe_smul, smul_add, smul_smul, ← sq] at e
    rw [gradU, ← e]
    obtain ⟨hl, hb⟩ := hH _ _ hp.2.1 hp.2.2.2
    have hv := hV i x hp.1 hp.2.1
    refine ⟨?_, scaled_norm ha hr (by rwa [G.opNorm_Ad hv])⟩
    simpa only [Complex.coe_smul] using G.smul_mem_lie (GaugeGroup.Ad_mem_lie hv hl) a
  have h₁ := (pair_bound (base hx).1 (side hx).1 (base hx).2 (side hx).2).2
  have h₂ := pair_bound (G.neg_mem_lie (side hx.swap).1) (G.neg_mem_lie (base hx.swap).1)
    (t := ρ * (a / r)) (by rw [norm_neg]; exact (side hx.swap).2)
    (by rw [norm_neg]; exact (base hx.swap).2)
  have h := (opNorm_le_sqrt_mul_hs _).trans (mul_le_mul_of_nonneg_left hP (Real.sqrt_nonneg _))
  let z := inputs a V H μ ν x
  have hl : ‖left z - 1‖ ≤ 2 * (ρ * (a / r)) := h₁
  have hr' : ‖right z - 1‖ ≤ 2 * (ρ * (a / r)) := h₂.2
  have hq : ‖right z‖ ≤ 1 := h₂.1
  unfold errorTerm
  refine (norm_add_le _ _).trans ((add_le_add (norm_mul_le _ _) (norm_mul_le _ _)).trans ?_)
  refine le_trans (b := 2 * (ρ * (a / r)) * (Real.sqrt N * (t * (a / r) ^ 2)) * 1 +
    Real.sqrt N * (t * (a / r) ^ 2) * (2 * (ρ * (a / r)))) ?_ (by ring_nf; exact le_rfl)
  have ht := (norm_nonneg _).trans h
  have hm := (norm_nonneg _).trans hl
  exact add_le_add (mul_le_mul ((norm_mul_le _ _).trans
    (mul_le_mul hl h (norm_nonneg _) hm)) hq (norm_nonneg _) (mul_nonneg hm ht))
    (mul_le_mul h hr' (norm_nonneg _) ht)

private def Sized (t ρ : ℝ) (z : Quad) : Prop :=
  ‖z.1‖ ≤ ρ * t ∧ ‖z.2.1‖ ≤ ρ * t ∧ ‖z.2.2.1‖ ≤ ρ * t ^ 2 ∧ ‖z.2.2.2‖ ≤ ρ * t ^ 2

private theorem Sized.norm_le {z : Quad} (hz : Sized t ρ z) (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (hρ : ρ ≤ 1) : ‖z‖ ≤ t := by
  have h₁ := mul_le_of_le_one_left ht.1 hρ
  have h₂ := (mul_le_of_le_one_left (sq_nonneg t) hρ).trans (sq_le ht.1 ht.2)
  simp only [Prod.norm_def, max_le_iff]
  exact ⟨hz.1.trans h₁, hz.2.1.trans h₁, hz.2.2.1.trans h₂, hz.2.2.2.trans h₂⟩

/-- The two-point inequality with inputs of orders `t` and `t²`, for both the pointwise
and the transported bounds in Supplement `eq:moved-curvature`. -/
private theorem exists_scaled_bound :
    ∃ B > (0 : ℝ), ∀ {t ρ : ℝ}, t ∈ Set.Icc (0 : ℝ) 1 → ∀ {z z' : Quad},
      ‖z‖ ≤ t → ‖z'‖ ≤ t → Sized t ρ (z - z') →
      ‖defect z - defect z'‖ ≤ B * ρ * t ^ 2 := by
  obtain ⟨C, hC, h⟩ := exists_bound (N := N)
  refine ⟨4 * C, by positivity, fun {t ρ} ht {z z'} hz hz' hd ↦ ?_⟩
  have ht₂ := ht.2.trans (by norm_num : (1 : ℝ) ≤ 2)
  refine (h z z' (hz.trans ht₂) (hz'.trans ht₂)).trans ?_
  refine le_trans (b := C * (ρ * t ^ 2 + ρ * t ^ 2 + t * (ρ * t + ρ * t))) ?_
    (by ring_nf; exact le_rfl)
  exact mul_le_mul_of_nonneg_left (add_le_add (add_le_add hd.2.2.1 hd.2.2.2)
    (mul_le_mul (max_le hz hz') (add_le_add hd.1 hd.2.1) (by positivity) ht.1)) hC.le

omit [NeZero n] in
private theorem sized_inputs (ha : 0 < a) (hr : 0 < r)
    (hH : ∀ i z, z ∈ S → z + unit n i ∈ S → r * ‖H i z‖ ≤ ρ)
    (hD : ∀ i j z, PlaqIn S i j z → r ^ 2 * ‖gradU a V H (i, j) z‖ ≤ ρ)
    (hx : PlaqIn S μ ν x) : Sized (a / r) ρ (inputs a V H μ ν x) := by
  refine ⟨scaled_norm ha hr (hH _ _ hx.1 hx.2.1),
    scaled_norm ha hr (hH _ _ hx.1 hx.2.2.1), ?_, ?_⟩ <;>
    rw [div_pow] <;> exact scaled_norm (by positivity) (by positivity)
      (hD _ _ _ (by first | exact hx | exact hx.swap))

/-! ### Transport of the regular term -/

private def act (g : Matˣ) (z : Quad) : Quad :=
  (Ad g z.1, Ad g z.2.1, Ad g z.2.2.1, Ad g z.2.2.2)

private theorem norm_act {g : Matˣ} (hg : g ∈ G.carrier) (z : Quad) :
    ‖act g z‖ = ‖z‖ := by
  simp only [act, Prod.norm_def, G.opNorm_Ad hg]

/-- Equivariance of the regular contribution in Supplement `lem:moved-curvature`. -/
private theorem project_defect_act (a : ℝ) (hG : G.LieInput) {g : Matˣ}
    (hg : g ∈ G.carrier) (z : Quad) :
    Ad g (project a hG (defect z)) = project a hG (defect (act g z)) := by
  have he (X : Mat) : Ad g (exp X) = exp (Ad g X) := (Matrix.exp_units_conj g X).symm
  have ho : Ad g 1 = 1 := by simpa using Ad_smul_one g 1
  rw [project, LinearMap.smul_apply, ← Complex.coe_smul, Ad_smul, ← piIm_Ad hG hg,
    Complex.coe_smul, LinearMap.smul_apply]
  simp only [defect, left, right, act, Ad_sub, ho, Ad_mul_mul, he, Ad_smul, Ad_neg, Ad_add]

/-- In the path argument of Supplement `lem:moved-curvature`, read the difference at the
positive representative of the bond, also when traversing it backwards. -/
private theorem along_path (ha : 0 < a) (hr : 0 < r)
    (hV : ∀ i z, z ∈ S → z + unit n i ∈ S → V i z ∈ G.carrier)
    {γ : List (Bond n)} (hγ : IsShortest x y γ)
    (hs : ∀ b ∈ γ, b.site ∈ S ∧ b.plus ∈ S)
    (hD : ∀ b ∈ γ, r ^ 2 * ‖gradU a V H (b.dir, μ) b.posCoord.2‖ ≤ ρ) :
    V.hol γ ∈ G.carrier ∧
    r * ‖Ad (V.hol γ) (H μ y) - H μ x‖ ≤ ρ * (a * Blocks.d1 x y / r) := by
  have hv {π : List (Bond n)} (hp : π ⊆ γ) : V.hol π ∈ G.carrier := by
    apply WalkFamilies.hol_mem_G
    rintro ⟨z, i, p⟩ hb
    obtain ⟨h₁, h₂⟩ := hs _ (hp hb)
    cases p
    · exact G.carrier.inv_mem (hV i _ h₂ (by simpa [Bond.plus] using h₁))
    · exact hV i _ h₁ h₂
  have hf {i z} (hp : r ^ 2 * ‖gradU a V H (i, μ) z‖ ≤ ρ) :
      ‖Ad (V i z) (H μ (z + unit n i)) - H μ z‖ ≤ a * (ρ / r ^ 2) := by
    rw [productExponent_two a (by exact_mod_cast ha.ne'), add_sub_cancel_left,
      Complex.coe_smul, norm_smul, Real.norm_of_nonneg ha.le]
    exact mul_le_mul_of_nonneg_left ((le_div_iff₀' (by positivity)).2 hp) ha.le
  have ht := telescope_le V (H μ) (C := 1) γ x 1 hγ.1 fun π hp Z ↦ by
    rw [Ad_one, G.opNorm_Ad (hv hp.subset), one_mul]
  rw [Ad_one, hγ.2.1, one_mul] at ht
  have hsum := List.sum_le_length_nsmul (γ.map fun b ↦ ‖bondDiff V (H μ) b‖)
    (a * (ρ / r ^ 2)) fun u hu ↦ by
      obtain ⟨⟨z, i, p⟩, hb, rfl⟩ := List.mem_map.1 hu
      have hp := hD _ hb
      obtain ⟨hz, hplus⟩ := hs _ hb
      cases p
      · have h := hV i (z - unit n i) hplus (by simpa using hz)
        have e : bondDiff V (H μ) ⟨z, i, false⟩ = -Ad (V i (z - unit n i))⁻¹
            (Ad (V i (z - unit n i)) (H μ (z - unit n i + unit n i)) - H μ (z - unit n i)) := by
          simp [bondDiff, Config.val, Bond.plus, Ad_sub, ← Ad_mul]
        rw [e, norm_neg, G.opNorm_Ad (G.carrier.inv_mem h)]
        exact hf hp
      · exact hf hp
  rw [List.length_map, hγ.2.2, nsmul_eq_mul] at hsum
  exact ⟨hv (by rfl), (mul_le_mul_of_nonneg_left (ht.trans hsum) hr.le).trans_eq
    (by field_simp)⟩

/-- Apply the two different powers of the spacing to the transported differences in
Supplement `eq:moved-curvature`. -/
private theorem sized_transport (ha : 0 < a) (hr : 0 < r) (hρ : 0 ≤ ρ)
    (hV : ∀ i z, z ∈ S → z + unit n i ∈ S → V i z ∈ G.carrier)
    {γ : List (Bond n)} (hγ : IsShortest x y γ)
    (hs : ∀ b ∈ γ, b.site ∈ S ∧ b.plus ∈ S)
    (hD : ∀ b ∈ γ, ∀ i ∈ ({μ, ν} : Set (Fin 4)),
      r ^ 2 * ‖gradU a V H (b.dir, i) b.posCoord.2‖ ≤ ρ)
    {β : ℝ} (hβ : β ≤ 1) (hd : a * Blocks.d1 x y ≤ r)
    (hΔ : ∀ i ∈ ({(μ, ν), (ν, μ)} : Set (Fin 4 × Fin 4)),
      r ^ 2 * ‖Ad (V.hol γ) (gradU a V H i y) - gradU a V H i x‖ ≤
        ρ * (a * Blocks.d1 x y / r) ^ β) :
    V.hol γ ∈ G.carrier ∧ Sized (a / r) (ρ * (a * Blocks.d1 x y / r) ^ β)
      (act (V.hol γ) (inputs a V H μ ν y) - inputs a V H μ ν x) := by
  have hq := Real.self_le_rpow_of_le_one (by positivity)
    ((div_le_one hr).2 hd) hβ
  have hμ := along_path ha hr hV hγ hs (μ := μ) fun b hb ↦ hD b hb μ (by simp)
  have hν := along_path ha hr hV hγ hs (μ := ν) fun b hb ↦ hD b hb ν (by simp)
  have e (s : ℝ) (Z : Mat) : Ad (V.hol γ) (s • Z) = s • Ad (V.hol γ) Z := by
    rw [← Complex.coe_smul, Ad_smul, Complex.coe_smul]
  refine ⟨hμ.1, ?_⟩
  simp only [Sized, act, inputs, Prod.mk_sub_mk, e, ← smul_sub, div_pow]
  have h := mul_le_mul_of_nonneg_left hq hρ
  exact ⟨scaled_norm ha hr (hμ.2.trans h), scaled_norm ha hr (hν.2.trans h),
    scaled_norm (by positivity) (by positivity) (hΔ (μ, ν) (by simp)),
    scaled_norm (by positivity) (by positivity) (hΔ (ν, μ) (by simp))⟩

/-- Recombine the two bounds before projection for the last assertion of
Supplement `lem:moved-curvature`. -/
private theorem moved_hs_bound [NeZero N] {P W X Y : Mat} {B C s u v : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) (hu : 0 ≤ u) (hv : v ∈ Set.Icc (0 : ℝ) 1)
    (hB : 0 ≤ B) (hs₀ : 0 ≤ s) (hC : B + s + 1 ≤ C)
    (he : W - P = X + Y) (hp : hs (P - 1) ≤ u * t ^ 2)
    (hx : ‖X‖ ≤ B * v * t ^ 2) (hy : ‖Y‖ ≤ s * u * v * t * t ^ 2) :
    hs (W - 1) ≤ C * (u + v) * t ^ 2 := by
  have hv₀ := hv.1
  have h₁ := mul_le_of_le_one_right (mul_nonneg hs₀ hu) hv.2
  have h₂ := (mul_le_of_le_one_right (by positivity : 0 ≤ s * u * v) ht.2).trans h₁
  have h₃ := hy.trans (mul_le_mul_of_nonneg_right h₂ (sq_nonneg _))
  rw [← sub_add_sub_cancel W P 1, he]
  refine (hs_add_le _ _).trans (add_le_add
    ((hs_le_opNorm (NeZero.pos N) _).trans ((norm_add_le _ _).trans (add_le_add hx h₃)))
    hp |>.trans ?_)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hC (by positivity : 0 ≤ u + v)) (sq_nonneg t))
  rw [← add_mul, ← add_mul]
  gcongr
  nlinarith [mul_nonneg hB hu, mul_nonneg hs₀ hv₀]

end MovedCurvature

open MovedCurvature

/-- Supplement `lem:moved-curvature`, `eq:moved-curvature`. The two suprema are bounded
separately. For every shortest path in `S` we use the transported gradient bound for
the two components at its endpoints and the gradient supremum along each bond, for
the two directions of the plaquettes. If gradients are given only on squares in `S`,
the latter bound follows when both transverse strips lie in `S`. For arbitrary `S`
membership of the path alone does not guarantee this. -/
theorem exists_moved_curvature_split [NeZero N] (hG : G.LieInput) :
    ∃ C > (0 : ℝ), ∀ {n : ℕ} [NeZero n] {a r ρ₀ ρ₁ : ℝ}, 0 < a → a ≤ r →
      ρ₀ ∈ Set.Icc (0 : ℝ) 1 → ρ₁ ∈ Set.Icc (0 : ℝ) 1 →
      ∀ (S : Set (Site n)) (V : Config N n) (H : Form1 N n),
      (∀ μ x, x ∈ S → x + unit n μ ∈ S → V μ x ∈ G.carrier) →
      (∀ μ x, x ∈ S → x + unit n μ ∈ S → H μ x ∈ G.lie ∧ r * ‖H μ x‖ ≤ ρ₁) →
      (∀ μ ν x, PlaqIn S μ ν x → r ^ 2 * ‖gradU a V H (μ, ν) x‖ ≤ ρ₁) →
      (∀ μ ν x, μ ≠ ν → PlaqIn S μ ν x →
        hs ((plaq V μ ν x : Mat) - 1) ≤ ρ₀ * (a / r) ^ 2) →
      ∃ kr ks : Form2 N n,
        (∀ μ ν x, kr μ ν x ∈ G.lie ∧ ks μ ν x ∈ G.lie) ∧
        (∀ μ ν x, μ ≠ ν → PlaqIn S μ ν x →
          curv a hG (expMul a H V) μ ν x - curv a hG V μ ν x = kr μ ν x + ks μ ν x ∧
          r ^ 2 * ‖kr μ ν x‖ ≤ C * ρ₁ ∧
          r ^ 2 * ‖ks μ ν x‖ ≤ C * ρ₀ * ρ₁ * (a / r) ∧
          (plaq V μ ν x = 1 → ks μ ν x = 0) ∧
          hs ((plaq (expMul a H V) μ ν x : Mat) - 1) ≤ C * (ρ₀ + ρ₁) * (a / r) ^ 2) ∧
        ∀ μ ν x y, PlaqIn S μ ν x → PlaqIn S μ ν y →
          ∀ γ : List (Bond n), IsShortest x y γ →
          (∀ b ∈ γ, b.site ∈ S ∧ b.plus ∈ S) →
          (∀ b ∈ γ, ∀ i ∈ ({μ, ν} : Set (Fin 4)),
            r ^ 2 * ‖gradU a V H (b.dir, i) b.posCoord.2‖ ≤ ρ₁) →
          ∀ β : ℝ, β ≤ 1 → a * Blocks.d1 x y ≤ r →
          (∀ i ∈ ({(μ, ν), (ν, μ)} : Set (Fin 4 × Fin 4)),
            r ^ 2 * ‖Ad (V.hol γ) (gradU a V H i y) - gradU a V H i x‖ ≤
              ρ₁ * (a * Blocks.d1 x y / r) ^ β) →
          r ^ 2 * ‖Ad (V.hol γ) (kr μ ν y) - kr μ ν x‖ ≤
            C * ρ₁ * (a * Blocks.d1 x y / r) ^ β := by
  obtain ⟨B, hB, hb⟩ := exists_scaled_bound (N := N)
  let s := Real.sqrt N
  let C := max (s * B) (max (s * (4 * s)) (B + 4 * s + 1))
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have hreg : s * B ≤ C := le_max_left _ _
  have hsmall : s * (4 * s) ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hsum : B + 4 * s + 1 ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨C, lt_of_lt_of_le (by positivity) hsum, ?_⟩
  intro n _ a r ρ₀ ρ₁ ha har h₀ h₁ S V H hV hH hD hP
  have hr := ha.trans_le har
  have ht : a / r ∈ Set.Icc (0 : ℝ) 1 := ⟨by positivity, (div_le_one hr).2 har⟩
  have hρ := h₁.1
  have hW (i z) (hz : z ∈ S) (hi : z + unit n i ∈ S) : expMul a H V i z ∈ G.carrier :=
    G.carrier.mul_mem ((hH i z hz hi).1.2 a) (hV i z hz hi)
  have size {μ ν x} (hx : PlaqIn S μ ν x) :=
    sized_inputs ha hr (fun i z hz hi ↦ (hH i z hz hi).2) hD hx
  have bound {μ ν x} (hx : PlaqIn S μ ν x) := (size hx).norm_le ht h₁.2
  refine ⟨fun μ ν x ↦ project a hG (defect (inputs a V H μ ν x)),
    fun μ ν x ↦ project a hG (errorTerm (inputs a V H μ ν x) (plaq V μ ν x)),
    fun _ _ _ ↦ ⟨project_mem _ _ _, project_mem _ _ _⟩, ?_, ?_⟩
  · intro μ ν x hne hx
    have hp := hP μ ν x hne hx
    have he := plaq_sub_eq ha V H μ ν x
    have herr := error_bound ha hr hV hH hx hp
    have hz : defect (0 : Quad) = 0 := defect_first 0
    have hf := hb (ρ := ρ₁) (z' := 0) ht (bound hx) (by rw [norm_zero]; exact ht.1)
      (by rw [sub_zero]; exact size hx)
    rw [hz, sub_zero] at hf
    refine ⟨?_, ?_, ?_, ?_, moved_hs_bound ht h₀.1 h₁ hB.le (by positivity) hsum he hp hf herr⟩
    · rw [curv_eq_project a hG hW hx, curv_eq_project a hG hV hx, ← map_sub,
        sub_sub_sub_cancel_right, he, map_add]
    · refine (project_bound ha hr hG hf).trans ?_
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hreg hρ
    · refine (project_bound ha hr hG herr).trans ?_
      rw [← mul_assoc, ← mul_assoc, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hsmall h₀.1) hρ) ht.1
    · intro h
      simp [h, errorTerm]
  · intro μ ν x y hx hy γ hγ hS hpath β hβ hd hΔ
    obtain ⟨hg, hdiff⟩ := sized_transport ha hr hρ hV hγ hS hpath hβ hd hΔ
    have hf := hb ht (by rw [norm_act hg]; exact bound hy) (bound hx) hdiff
    rw [project_defect_act a hG hg, ← map_sub]
    refine (project_bound ha hr hG hf).trans ?_
    simp only [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hreg hρ) (by positivity)

end CoreLean.WilsonLoop
