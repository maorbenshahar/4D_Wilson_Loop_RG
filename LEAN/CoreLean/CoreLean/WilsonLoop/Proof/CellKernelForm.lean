module

public import CoreLean.WilsonLoop.Core.TwoPointMoments
public import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# The form of the kernel of a cell at an affine field — Core `lem:cell-energy`

The second derivative at `0` of the sum of a cell (Core `lem:cell-energy`,
`Continuum Limit Drafts/BALABAN_CORE.tex`) is a form `∑ ⟨B₁(b), B₂(b')⟩ K(b, b')` in the unit
fields, with a kernel `K` of a cell (`IsCellKernel`).  The step "The data of the affine field" of
the proof evaluates it at a field which is affine, `B_ν(x) = g_ν + ∑_κ G_{κν} n_κ(x)`, on a cube
about the centre: the terms with `g` are zeroth moments of `K`, the terms with `G` twice are the
moments `T_{μκ,νλ}` (`pairMoment`), and the bonds outside the cube carry the decay of `K`.  So the
form is at most the moments, up to exponentially small errors.  This file proves this for a kernel
with values in a real normed space and fields with values in a real inner product space.

## Main definitions

* `cellKernelForm K`: the bilinear form `(B₁, B₂) ↦ ∑_{μ,ν,x,y} ⟨B₁ μ x, B₂ ν y⟩ K_{μν}(x, y)`.
* `affineField g G`: the field `x ↦ g_ν + ∑_κ n_κ(x) G_{κν}`, `n(x) ∈ (−n/2, n/2]⁴`.

## Main statements

* `IsCellKernel.norm_sum_le`: the zeroth moments of a kernel of a cell are seam errors.
* `IsCellKernel.norm_cellKernelForm_affineField_le`: the form at an affine field.
* `IsCellKernel.norm_cellKernelForm_le`: **the form at a field which is affine on a cube about
  the centre**, Core `lem:cell-energy`, the proof, "The data of the affine field".

## Implementation notes

* The Core writes the form as `∑ tr(G̃ G̃) T + ε` and concludes from `T = ε`; here the moments
  enter through a bound `τ` on them, which `IsCellKernel.norm_pairMoment_le` supplies.
* The zeroth moments remove the terms with `g`; the first moments are not needed separately.

## References

* Core `lem:cell-energy` and its proof, "The data of the affine field".
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean

namespace WilsonLoop

open Polarisation

variable {n : ℕ} [NeZero n] {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **The form of a two-point kernel** on the fields of the positive bonds of `(ℤ/n)⁴` (Core
`lem:cell-energy`, the proof): `(B₁, B₂) ↦ ∑_{μ,ν,x,y} ⟨B₁ μ x, B₂ ν y⟩ K_{μν}(x, y)`. -/
def cellKernelForm (K : Fin 4 → Fin 4 → (Fin 4 → ZMod n) → (Fin 4 → ZMod n) → V) :
    (Fin 4 → (Fin 4 → ZMod n) → E) →ₗ[ℝ] (Fin 4 → (Fin 4 → ZMod n) → E) →ₗ[ℝ] V :=
  LinearMap.mk₂ ℝ (fun B₁ B₂ ↦ ∑ μ, ∑ ν, ∑ x, ∑ y, inner ℝ (B₁ μ x) (B₂ ν y) • K μ ν x y)
    (fun _ _ _ ↦ by simp only [Pi.add_apply, inner_add_left, add_smul, sum_add_distrib])
    (fun _ _ _ ↦ by simp only [Pi.smul_apply, real_inner_smul_left, mul_smul, smul_sum])
    (fun _ _ _ ↦ by simp only [Pi.add_apply, inner_add_right, add_smul, sum_add_distrib])
    (fun _ _ _ ↦ by simp only [Pi.smul_apply, real_inner_smul_right, mul_smul, smul_sum])

theorem cellKernelForm_apply (K : Fin 4 → Fin 4 → (Fin 4 → ZMod n) → (Fin 4 → ZMod n) → V)
    (B₁ B₂ : Fin 4 → (Fin 4 → ZMod n) → E) :
    cellKernelForm K B₁ B₂ = ∑ μ, ∑ ν, ∑ x, ∑ y, inner ℝ (B₁ μ x) (B₂ ν y) • K μ ν x y :=
  rfl

/-- **The affine field** `B_ν(x) = g_ν + ∑_κ n_κ(x) G_{κν}` (Core `lem:cell-energy`, the proof,
"The data of the affine field"), `n(x) ∈ (−n/2, n/2]⁴` the representative of `x`. -/
def affineField (g : Fin 4 → E) (G : Fin 4 → Fin 4 → E) : Fin 4 → (Fin 4 → ZMod n) → E :=
  fun ν x ↦ g ν + ∑ κ, (nc x κ : ℝ) • G κ ν

omit [NeZero n] in
theorem affineField_apply (g : Fin 4 → E) (G : Fin 4 → Fin 4 → E) (ν : Fin 4)
    (x : Fin 4 → ZMod n) : affineField g G ν x = g ν + ∑ κ, (nc x κ : ℝ) • G κ ν :=
  rfl

omit [NeZero n] in
/-- The affine field is the sum of a constant field and of the coordinates times constant fields. -/
theorem affineField_eq_add_sum (g : Fin 4 → E) (G : Fin 4 → Fin 4 → E) :
    (affineField g G : Fin 4 → (Fin 4 → ZMod n) → E) =
      (fun ν (_ : Fin 4 → ZMod n) ↦ (1 : ℝ) • g ν) +
        ∑ κ, fun ν (x : Fin 4 → ZMod n) ↦ (nc x κ : ℝ) • G κ ν := by
  funext ν x
  simp [affineField_apply, Finset.sum_apply]

/-- The affine field is at most `γ + 2 n θ` if `‖g_ν‖ ≤ γ` and `‖G_{κν}‖ ≤ θ`. -/
theorem norm_affineField_le {g : Fin 4 → E} {G : Fin 4 → Fin 4 → E} {γ θ : ℝ}
    (hg : ∀ ν, ‖g ν‖ ≤ γ) (hG : ∀ κ ν, ‖G κ ν‖ ≤ θ) (ν : Fin 4) (x : Fin 4 → ZMod n) :
    ‖affineField g G ν x‖ ≤ γ + 2 * n * θ := by
  have hθ : 0 ≤ θ := (norm_nonneg _).trans (hG 0 0)
  have h : ∀ κ, ‖(nc x κ : ℝ) • G κ ν‖ ≤ n / 2 * θ := fun κ ↦ by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul (abs_nc_le x κ) (hG κ ν) (norm_nonneg _) (by positivity)
  refine (norm_add_le _ _).trans (add_le_add (hg ν) ((norm_sum_le _ _).trans ?_))
  refine (sum_le_sum fun κ _ ↦ h κ).trans_eq ?_
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- **The form at two fields of products**: for `B₁ μ x = a(x) u_μ` and `B₂ ν y = b(y) v_ν`, the
form is `∑_{μ,ν} ⟨u_μ, v_ν⟩ ∑_{x,y} a(x) b(y) K_{μν}(x, y)`. -/
theorem cellKernelForm_smul_smul (K : Fin 4 → Fin 4 → (Fin 4 → ZMod n) → (Fin 4 → ZMod n) → V)
    (a b : (Fin 4 → ZMod n) → ℝ) (u v : Fin 4 → E) :
    cellKernelForm K (fun μ x ↦ a x • u μ) (fun ν y ↦ b y • v ν) =
      ∑ μ, ∑ ν, inner ℝ (u μ) (v ν) • ∑ x, ∑ y, (a x * b y) • K μ ν x y := by
  simp only [cellKernelForm_apply, real_inner_smul_left, real_inner_smul_right, smul_sum,
    smul_smul]
  refine sum_congr rfl fun μ _ ↦ sum_congr rfl fun ν _ ↦ sum_congr rfl fun x _ ↦
    sum_congr rfl fun y _ ↦ by ring_nf

/-- The form at two fields of products is at most `16 α β m` if the vectors are at most `α`, `β`
and the moments `∑_{x,y} a(x) b(y) K_{μν}(x, y)` at most `m`. -/
theorem norm_cellKernelForm_smul_smul_le
    (K : Fin 4 → Fin 4 → (Fin 4 → ZMod n) → (Fin 4 → ZMod n) → V)
    (a b : (Fin 4 → ZMod n) → ℝ) {u v : Fin 4 → E} {α β m : ℝ} (hu : ∀ μ, ‖u μ‖ ≤ α)
    (hv : ∀ ν, ‖v ν‖ ≤ β) (hm : ∀ μ ν, ‖∑ x, ∑ y, (a x * b y) • K μ ν x y‖ ≤ m) :
    ‖cellKernelForm K (fun μ x ↦ a x • u μ) (fun ν y ↦ b y • v ν)‖ ≤ 16 * (α * β * m) := by
  have hα : 0 ≤ α := (norm_nonneg _).trans (hu 0)
  have hβ : 0 ≤ β := (norm_nonneg _).trans (hv 0)
  have hterm : ∀ μ ν, ‖inner ℝ (u μ) (v ν) • ∑ x, ∑ y, (a x * b y) • K μ ν x y‖ ≤ α * β * m :=
    fun μ ν ↦ by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul ((abs_real_inner_le_norm _ _).trans
      (mul_le_mul (hu μ) (hv ν) (norm_nonneg _) hα)) (hm μ ν) (norm_nonneg _) (by positivity)
  rw [cellKernelForm_smul_smul]
  refine (norm_sum_le _ _).trans ((sum_le_sum fun μ _ ↦ (norm_sum_le _ _).trans
    (sum_le_sum fun ν _ ↦ hterm μ ν)).trans_eq ?_)
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- A sum over the sites of multiples of size at most `A` of vectors of size at most `Z`. -/
private theorem norm_sum_smul_le {c : (Fin 4 → ZMod n) → ℝ} {w : (Fin 4 → ZMod n) → V} {A Z : ℝ}
    (hA : 0 ≤ A) (hc : ∀ y, |c y| ≤ A) (hw : ∀ y, ‖w y‖ ≤ Z) :
    ‖∑ y, c y • w y‖ ≤ (n : ℝ) ^ 4 * (A * Z) := by
  refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ (A * Z) fun y _ ↦ ?_).trans
    (le_of_eq ?_))
  · rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul (hc y) (hw y) (norm_nonneg _) hA
  · simp [ZMod.card]

namespace IsCellKernel

variable {K : Fin 4 → Fin 4 → (Fin 4 → ZMod n) → (Fin 4 → ZMod n) → V} {C δ : ℝ}

/-- **The zeroth moments of the kernel of a cell are seam errors** (Core `lem:cell-energy`: (W)
with `λ = n_μ`), for a kernel with values in a normed space. -/
theorem norm_sum_le (h : IsCellKernel K C δ) (hn : Even n) (hδ : 0 ≤ δ) (μ ν : Fin 4)
    (y : Fin 4 → ZMod n) : ‖∑ x, K μ ν x y‖ ≤
      8 * (((n : ℝ) + 2) ^ 3 * (n : ℝ) ^ 4 * (C * Real.exp (-δ * ((n : ℝ) / 2 - 2)))) := by
  obtain ⟨φ, hφ, hφK⟩ := exists_dual_vector'' ℝ (∑ x, K μ ν x y)
  have h₀ := (h.comp hφ).abs_sum_le hn hδ μ ν y
  rw [← map_sum, hφK] at h₀
  simpa using h₀

/-- **The form of the kernel of a cell at an affine field** (Core `lem:cell-energy`, the proof,
"The data of the affine field"): if `‖g_ν‖ ≤ γ`, `‖G_{κν}‖ ≤ θ` and the moments `T_{μκ,νλ}` are at
most `τ`, the form at `x ↦ g_ν + ∑_κ n_κ(x) G_{κν}` is at most
`256 θ² τ + 16 (γ + 2nθ)² n⁴ Z`, with the bound `Z` of the zeroth moments (`norm_sum_le`). -/
theorem norm_cellKernelForm_affineField_le (h : IsCellKernel K C δ) (hn : Even n) (hδ : 0 ≤ δ)
    {τ γ θ : ℝ} (hτ : ∀ μ κ ν l, ‖pairMoment K μ κ ν l‖ ≤ τ) {g : Fin 4 → E}
    {G : Fin 4 → Fin 4 → E} (hg : ∀ ν, ‖g ν‖ ≤ γ) (hG : ∀ κ ν, ‖G κ ν‖ ≤ θ) :
    ‖cellKernelForm K (affineField g G) (affineField g G)‖ ≤ 256 * θ ^ 2 * τ +
      16 * (γ + 2 * n * θ) ^ 2 * ((n : ℝ) ^ 4 *
        (8 * (((n : ℝ) + 2) ^ 3 * (n : ℝ) ^ 4 * (C * Real.exp (-δ * ((n : ℝ) / 2 - 2)))))) := by
  set Z := 8 * (((n : ℝ) + 2) ^ 3 * (n : ℝ) ^ 4 * (C * Real.exp (-δ * ((n : ℝ) / 2 - 2))))
  have hγ : 0 ≤ γ := (norm_nonneg _).trans (hg 0)
  have hθ : 0 ≤ θ := (norm_nonneg _).trans (hG 0 0)
  have hZ : 0 ≤ Z := (norm_nonneg _).trans (h.norm_sum_le hn hδ 0 0 0)
  have hn₀ : (0 : ℝ) ≤ n / 2 := by positivity
  -- the zeroth moments, and the zeroth moments times a coordinate
  have m₀ : ∀ μ ν, ‖∑ x, ∑ y, ((1 : ℝ) * 1) • K μ ν x y‖ ≤ (n : ℝ) ^ 4 * (1 * Z) := fun μ ν ↦ by
    simp only [mul_one, one_smul]
    rw [sum_comm]
    simpa only [one_smul] using norm_sum_smul_le (c := fun _ ↦ (1 : ℝ)) zero_le_one
      (fun _ ↦ by rw [abs_one]) fun y ↦ h.norm_sum_le hn hδ μ ν y
  have m₁ : ∀ l μ ν, ‖∑ x, ∑ y, ((1 : ℝ) * (nc y l : ℝ)) • K μ ν x y‖ ≤
      (n : ℝ) ^ 4 * (n / 2 * Z) := fun l μ ν ↦ by
    simp only [one_mul]
    rw [sum_comm]
    simp only [← smul_sum]
    exact norm_sum_smul_le hn₀ (fun y ↦ abs_nc_le y l) fun y ↦ h.norm_sum_le hn hδ μ ν y
  have m₂ : ∀ k μ ν, ‖∑ x, ∑ y, ((nc x k : ℝ) * 1) • K μ ν x y‖ ≤
      (n : ℝ) ^ 4 * (n / 2 * Z) := fun k μ ν ↦ by
    simp only [mul_one, ← smul_sum, h.symm μ ν]
    exact norm_sum_smul_le hn₀ (fun x ↦ abs_nc_le x k) fun x ↦ h.norm_sum_le hn hδ ν μ x
  -- the four parts of the form
  rw [affineField_eq_add_sum]
  simp only [map_add, map_sum, LinearMap.add_apply, LinearMap.sum_apply]
  have e₀ := norm_cellKernelForm_smul_smul_le K (fun _ ↦ 1) (fun _ ↦ 1) hg hg (m₀ · ·)
  have e₁ := fun l ↦ norm_cellKernelForm_smul_smul_le K (fun _ ↦ 1) _ hg (hG l) (m₁ l)
  have e₂ := fun k ↦ norm_cellKernelForm_smul_smul_le K _ (fun _ ↦ 1) (hG k) hg (m₂ k)
  have e₃ := fun k l ↦ norm_cellKernelForm_smul_smul_le K _ _ (hG k) (hG l) (hτ · k · l)
  refine (norm_add_le _ _).trans <| (add_le_add ((norm_add_le _ _).trans
    (add_le_add e₀ (norm_sum_le_of_le _ fun k _ ↦ e₂ k)))
    (norm_sum_le_of_le _ fun l _ ↦ (norm_add_le _ _).trans
      (add_le_add (e₁ l) (norm_sum_le_of_le _ fun k _ ↦ e₃ k l)))).trans ?_
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
  have hZn : 0 ≤ (n : ℝ) ^ 4 * Z := by positivity
  nlinarith [mul_nonneg (sq_nonneg ((n : ℝ) * θ)) hZn]

/-- **The form of the kernel of a cell at a field which is affine on a cube about the centre**
(Core `lem:cell-energy`, the proof, "The data of the affine field"): let the moments `T_{μκ,νλ}` of
the kernel be at most `τ`, and let the field `B` be at most `b` and equal to the affine field
`x ↦ g_ν + ∑_κ n_κ(x) G_{κν}` at the sites `x` with `|n(x)|_∞ ≤ R`, with `‖g_ν‖ ≤ γ`,
`‖G_{κν}‖ ≤ θ` and `γ + 2nθ ≤ b`.  Then the form of the kernel at `B` is at most

`256 θ² τ + 16 b² n⁴ Z + 32 b² n⁸ C e^{−δR}`,

with the bound `Z = 8 (n + 2)³ n⁴ C e^{−δ(n/2 − 2)}` of the zeroth moments: the bonds outside the
cube carry the decay (Dec) of the kernel. -/
theorem norm_cellKernelForm_le (h : IsCellKernel K C δ) (hn : Even n) (hδ : 0 ≤ δ)
    {τ γ θ b R : ℝ} (hτ : ∀ μ κ ν l, ‖pairMoment K μ κ ν l‖ ≤ τ) {g : Fin 4 → E}
    {G : Fin 4 → Fin 4 → E} (hg : ∀ ν, ‖g ν‖ ≤ γ) (hG : ∀ κ ν, ‖G κ ν‖ ≤ θ)
    {B : Fin 4 → (Fin 4 → ZMod n) → E}
    (hB : ∀ ν x, (∀ i, |(nc x i : ℝ)| ≤ R) → B ν x = affineField g G ν x)
    (hBb : ∀ ν x, ‖B ν x‖ ≤ b) (hb : γ + 2 * n * θ ≤ b) :
    ‖cellKernelForm K B B‖ ≤ 256 * θ ^ 2 * τ +
      16 * b ^ 2 * ((n : ℝ) ^ 4 *
        (8 * (((n : ℝ) + 2) ^ 3 * (n : ℝ) ^ 4 * (C * Real.exp (-δ * ((n : ℝ) / 2 - 2)))))) +
      32 * b ^ 2 * (n : ℝ) ^ 8 * (C * Real.exp (-δ * R)) := by
  have hC := h.nonneg
  have hb₀ : 0 ≤ b := (norm_nonneg _).trans (hBb 0 0)
  have hθ : 0 ≤ θ := (norm_nonneg _).trans (hG 0 0)
  have hγθ : 0 ≤ γ + 2 * n * θ := add_nonneg ((norm_nonneg _).trans (hg 0)) (by positivity)
  have hA : ∀ ν x, ‖affineField g G ν x‖ ≤ b := fun ν x ↦ (norm_affineField_le hg hG ν x).trans hb
  -- the bonds outside the cube
  have hout : ∀ μ ν x y, ‖(inner ℝ (B μ x) (B ν y) - inner ℝ (affineField g G μ x)
      (affineField g G ν y)) • K μ ν x y‖ ≤ 2 * b ^ 2 * (C * Real.exp (-δ * R)) := by
    intro μ ν x y
    by_cases hxy : (∀ i, |(nc x i : ℝ)| ≤ R) ∧ ∀ i, |(nc y i : ℝ)| ≤ R
    · rw [hB μ x hxy.1, hB ν y hxy.2, sub_self, zero_smul, norm_zero]
      positivity
    have hK : ‖K μ ν x y‖ ≤ C * Real.exp (-δ * R) := by
      rw [not_and_or] at hxy
      rcases hxy with hx | hy
      · push Not at hx
        obtain ⟨i, hi⟩ := hx
        refine (h.norm_le μ ν x y i 0).trans (mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.2 ?_) hC)
        nlinarith [abs_nonneg (nc y 0 : ℝ)]
      · push Not at hy
        obtain ⟨i, hi⟩ := hy
        refine (h.norm_le μ ν x y 0 i).trans (mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.2 ?_) hC)
        nlinarith [abs_nonneg (nc x 0 : ℝ)]
    have hinner : |inner ℝ (B μ x) (B ν y) - inner ℝ (affineField g G μ x)
        (affineField g G ν y)| ≤ 2 * b ^ 2 := by
      refine (abs_sub _ _).trans ?_
      have h₁ := (abs_real_inner_le_norm (B μ x) (B ν y)).trans
        (mul_le_mul (hBb μ x) (hBb ν y) (norm_nonneg _) hb₀)
      have h₂ := (abs_real_inner_le_norm (affineField g G μ x) (affineField g G ν y)).trans
        (mul_le_mul (hA μ x) (hA ν y) (norm_nonneg _) hb₀)
      nlinarith
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul hinner hK (norm_nonneg _) (by positivity)
  have hsplit : cellKernelForm K B B = cellKernelForm K (affineField g G) (affineField g G) +
      ∑ μ, ∑ ν, ∑ x, ∑ y, (inner ℝ (B μ x) (B ν y) - inner ℝ (affineField g G μ x)
        (affineField g G ν y)) • K μ ν x y := by
    simp only [cellKernelForm_apply, sub_smul, sum_sub_distrib, add_sub_cancel]
  have hrest : ‖∑ μ, ∑ ν, ∑ x, ∑ y, (inner ℝ (B μ x) (B ν y) - inner ℝ (affineField g G μ x)
      (affineField g G ν y)) • K μ ν x y‖ ≤ 32 * b ^ 2 * (n : ℝ) ^ 8 * (C * Real.exp (-δ * R)) := by
    refine (norm_sum_le_of_le _ fun μ _ ↦ norm_sum_le_of_le _ fun ν _ ↦ norm_sum_le_of_le _
      fun x _ ↦ norm_sum_le_of_le _ fun y _ ↦ hout μ ν x y).trans_eq ?_
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Fintype.card_pi,
      ZMod.card, prod_const]
    push_cast
    ring
  have haff := h.norm_cellKernelForm_affineField_le hn hδ hτ hg hG
  have hsq : (γ + 2 * n * θ) ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ hγθ hb 2
  have hZ : 0 ≤ (n : ℝ) ^ 4 *
      (8 * (((n : ℝ) + 2) ^ 3 * (n : ℝ) ^ 4 * (C * Real.exp (-δ * ((n : ℝ) / 2 - 2))))) := by
    positivity
  rw [hsplit]
  refine (norm_add_le _ _).trans (add_le_add (haff.trans ?_) hrest)
  gcongr

end IsCellKernel

end WilsonLoop

end CoreLean
