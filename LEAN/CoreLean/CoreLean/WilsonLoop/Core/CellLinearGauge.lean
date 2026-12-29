module

public import CoreLean.WilsonLoop.Core.CellEnergy
public import CoreLean.WilsonLoop.Core.FinerGeometry
public import CoreLean.WilsonLoop.Core.FinerSecondOrder
public import CoreLean.WilsonLoop.Core.SmoothPair
public import CoreLean.WilsonLoop.Proof.PlaquetteTest

/-!
# The linear gauge of a cell and the curvature `F̂` — Core `lem:cell-smooth`

In the proof of Core `lem:cell-smooth` the form `𝐀` of a smooth pair is brought, about a site `x₀`
of the cell, into the linear gauge: with `C_ν = 𝐀(b_ν)` its values at the positive bonds of `x₀`
and the gauge transformation `g = e^{iμ}`, `μ(x) = ∑_ν C_ν (x - x₀)_ν`, of Core `lem:linear-gauge`,
the form `𝐁 = 𝐀^g` of `e^{i a₀ 𝐁(b)} = g(b₋) e^{i a₀ 𝐀(b)} g(b₊)⁻¹` ("The linear gauge").  Its
first differences at `x₀`, `G_{κν} = ∇_κ 𝐁_ν(x₀)`, give the curvature `F̂ = G - Gᵀ` of the affine
field whose energy is the main part of the near sum ("The affine part").

## Main definitions

* `linearGaugeForm a x₀ 𝐀`: the form `𝐁` of `𝐀` in the linear gauge about `x₀`
  (`gaugedForm` with the coefficients `C_ν = 𝐀_ν(x₀)` and the coordinates `crdAt x₀`).
* `linearGaugeCurvature a x₀ 𝐀`: the curvature `F̂ = G - Gᵀ`, `G_{κν} = ∇_κ 𝐁_ν(x₀)`.
* `affineForm a x₀ G`, `affineGaugeFunction a x₀ G`: the affine form `L_ν(x) = ∑_κ G_{κν}(x - x₀)_κ`
  and the quadratic function `λ` of "The affine part".

## Main statements

* `expU_linearGaugeForm`: `e^{i a 𝐁(b)} = g(b₋) e^{i a 𝐀(b)} g(b₊)⁻¹` on the bonds of a chart.
* `linearGaugeForm_self`, `Dfw_linearGaugeForm`: `𝐁(b_ν) = 0` (the numbers `c_ν` of the Core
  vanish), and `G_{κν} = a⁻² Υ(a C_κ, a C_ν, a (𝐀_ν(x₀ + e_κ) - 𝐀_ν(x₀)))`.
* `norm_Dfw_linearGaugeForm_le`: `‖G_{κν}‖ ≤ 2¹² ‖C_κ‖ ‖C_ν‖ + 2⁵ ‖∇_κ 𝐀_ν(x₀)‖`.
* `IsSmoothPairRep.linearGaugeCurvature_mem_lieC`,
  `IsSmoothPairRep.spacing_sq_mul_norm_linearGaugeCurvature_le`: at a smooth pair `F̂` has its
  values in `𝔤^c` and `a_j² |F̂| ≤ 2¹⁴ h² t` (the last bound of "The affine part").
* `affineForm_eq_Dfw_add_constCurvatureForm`: `L = ∂λ + L^{F̂}` with `F̂ = G - Gᵀ`, at the bonds on
  which the coordinates step by one.

## Implementation notes

The coordinates `(x - x₀)_ν` are the representatives in `(-n/2, n/2]` (`crdAt`), as in the affine
field `constCurvatureForm` of Core `lem:cell-energy`.  `F̂` is read at the plaquettes of `x₀` only,
so it is defined for every form; the gauge identity needs a chart (`LinChart`) of the set.

## References

Core `lem:cell-smooth` ("The linear gauge", "The affine part"), `lem:linear-gauge`,
`eq:linear-gauge`, `def:smooth-pair`.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open SequenceOperators

variable {N n : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- `‖Υ(y, c, β)‖ ≤ 2¹² ‖y‖ ‖c‖ + 2⁵ ‖β‖` for small arguments: `Υ` vanishes to the second order
at `y = 0` or `c = 0` when `β = 0`, and is Lipschitz in `β`. -/
theorem norm_upsilon_le_add {y c β : Mat} (hy : ‖y‖ < 1 / 64) (hc : ‖c‖ < 1 / 64)
    (hβ : ‖β‖ ≤ 1 / 128) : ‖upsilon y c β‖ ≤ 2 ^ 12 * ‖y‖ * ‖c‖ + 2 ^ 5 * ‖β‖ := by
  have h₁ := norm_upsilon_zero_le hy hc
  have h₂ := norm_upsilon_sub_le hy hc hβ (β' := 0) (by rw [norm_zero]; norm_num)
  rw [sub_zero] at h₂
  calc ‖upsilon y c β‖ = ‖upsilon y c 0 + (upsilon y c β - upsilon y c 0)‖ := by
        rw [add_sub_cancel]
    _ ≤ _ := (norm_add_le _ _).trans (add_le_add h₁ h₂)

omit [NeZero N] in
/-- The coordinates about `x₀` of the neighbour `x₀ + e_κ` are the unit vector. -/
theorem crdAt_add_unit [NeZero n] (hn : 2 ≤ n) (x₀ : Site n) (κ : Fin 4) :
    crdAt x₀ (x₀ + unit n κ) = Pi.single κ 1 := by
  funext ν
  rw [crdAt, Pi.add_apply, add_sub_cancel_left, unit]
  by_cases hν : ν = κ
  · subst hν
    rw [Pi.single_eq_same, Pi.single_eq_same, ← Nat.cast_one,
      ZMod.valMinAbs_natCast_of_le_half (by omega), Nat.cast_one]
  · rw [Pi.single_eq_of_ne hν, Pi.single_eq_of_ne hν, ZMod.valMinAbs_zero]

/-! ### The form in the linear gauge -/

variable [NeZero n]

/-- **The form `𝐁` in the linear gauge** about `x₀` (Core `lem:cell-smooth`, "The linear gauge"):
the form `𝐁^g` of Core `lem:linear-gauge`(ii) for `𝐀 = C + b'`, with the coefficients
`C_ν = 𝐀_ν(x₀)`, the values at the positive bonds `b_ν` of `x₀`, and `b' = 𝐀 - C`, so that
`e^{i a 𝐁(b)} = g(b₋) e^{i a 𝐀(b)} g(b₊)⁻¹` (`expU_linearGaugeForm`). -/
def linearGaugeForm (a : ℝ) (x₀ : Site n) (A : Form1 N n) : Form1 N n :=
  gaugedForm a (fun ν ↦ A ν x₀) (crdAt x₀) fun ν x ↦ A ν x - A ν x₀

variable {a : ℝ} {x₀ : Site n} {A : Form1 N n}

/-- **The linear gauge** (Core `lem:cell-smooth`, "The linear gauge"): on the bonds of a set with
the coordinates `crdAt x₀` as a chart, `e^{i a 𝐁(b)} = g(b₋) e^{i a 𝐀(b)} g(b₊)⁻¹` with
`g = e^{iμ}`, `μ(x) = ∑_ν 𝐀_ν(x₀) (x - x₀)_ν`. -/
theorem expU_linearGaugeForm (ha : 0 < a) {W : Set (Site n)} {D : ℝ}
    (hW : LinChart W x₀ (crdAt x₀) D) {ρ : Fin 4} {x : Site n} (hx : x ∈ bondsOf W ρ)
    (h₁ : ‖linExp a (fun ν ↦ A ν x₀) (crdAt x₀) x‖ ≤ 1 / 64) (h₂ : a * ‖A ρ x₀‖ ≤ 1 / 64)
    (h₃ : a * ‖A ρ x - A ρ x₀‖ ≤ 1 / 64) :
    expU ((Complex.I * (a : ℂ)) • linearGaugeForm a x₀ A ρ x) =
      linGauge a (fun ν ↦ A ν x₀) (crdAt x₀) x * expU ((Complex.I * (a : ℂ)) • A ρ x) *
        (linGauge a (fun ν ↦ A ν x₀) (crdAt x₀) (x + unit n ρ))⁻¹ := by
  have h := expU_gaugedForm (C := fun ν ↦ A ν x₀) (b' := fun ν x ↦ A ν x - A ν x₀)
    ha hW hx h₁ h₂ h₃
  rwa [add_sub_cancel] at h

omit [NeZero n] in
/-- The numbers `c_ν = 𝐁(b_ν)` of Core `lem:cell-smooth`, "The affine part", vanish. -/
@[simp]
theorem linearGaugeForm_self (ν : Fin 4) : linearGaugeForm a x₀ A ν x₀ = 0 := by
  have h : linExp a (fun ν ↦ A ν x₀) (crdAt x₀) x₀ = 0 := by
    simp [linExp, crdAt]
  simp [linearGaugeForm, gaugedForm, h, upsilon_zero_left]

/-- The value of `𝐁` at the bond of the direction `ν` from `x₀ + e_κ`:
`a⁻¹ Υ(a C_κ, a C_ν, a (𝐀_ν(x₀ + e_κ) - 𝐀_ν(x₀)))`. -/
theorem linearGaugeForm_add_unit (hn : 2 ≤ n) (κ ν : Fin 4) :
    linearGaugeForm a x₀ A ν (x₀ + unit n κ) =
      (a : ℂ)⁻¹ • upsilon ((a : ℂ) • A κ x₀) ((a : ℂ) • A ν x₀)
        ((a : ℂ) • (A ν (x₀ + unit n κ) - A ν x₀)) := by
  have h : linExp a (fun ν ↦ A ν x₀) (crdAt x₀) (x₀ + unit n κ) = (a : ℂ) • A κ x₀ := by
    rw [linExp, crdAt_add_unit hn, Finset.sum_eq_single κ (fun μ _ hμ ↦ by
      simp [Pi.single_eq_of_ne hμ]) (by simp)]
    simp
  rw [linearGaugeForm, gaugedForm, h]

/-- **The first differences of `𝐁` at `x₀`**, `G_{κν} = ∇_κ 𝐁_ν(x₀)`
`= a⁻² Υ(a C_κ, a C_ν, a (𝐀_ν(x₀ + e_κ) - 𝐀_ν(x₀)))`. -/
theorem Dfw_linearGaugeForm (hn : 2 ≤ n) (κ ν : Fin 4) :
    Dfw (a : ℂ) 1 κ (linearGaugeForm a x₀ A ν) x₀ =
      (a : ℂ)⁻¹ • (a : ℂ)⁻¹ • upsilon ((a : ℂ) • A κ x₀) ((a : ℂ) • A ν x₀)
        ((a : ℂ) • (A ν (x₀ + unit n κ) - A ν x₀)) := by
  simp [Dfw, linearGaugeForm_add_unit hn]

/-- **The bound of the first differences of `𝐁` at `x₀`**:
`‖∇_κ 𝐁_ν(x₀)‖ ≤ 2¹² ‖C_κ‖ ‖C_ν‖ + 2⁵ ‖∇_κ 𝐀_ν(x₀)‖`, for `a ‖C‖ < 1/64` and
`a² ‖∇_κ 𝐀_ν(x₀)‖ ≤ 1/128`. -/
theorem norm_Dfw_linearGaugeForm_le (hn : 2 ≤ n) (ha : 0 < a) {κ ν : Fin 4}
    (hκ : a * ‖A κ x₀‖ < 1 / 64) (hν : a * ‖A ν x₀‖ < 1 / 64)
    (hd : a ^ 2 * ‖Dfw (a : ℂ) 1 κ (A ν) x₀‖ ≤ 1 / 128) :
    ‖Dfw (a : ℂ) 1 κ (linearGaugeForm a x₀ A ν) x₀‖ ≤
      2 ^ 12 * ‖A κ x₀‖ * ‖A ν x₀‖ + 2 ^ 5 * ‖Dfw (a : ℂ) 1 κ (A ν) x₀‖ := by
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have hnorm (Z : Mat) : ‖(a : ℂ) • Z‖ = a * ‖Z‖ := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg ha.le]
  have hβ : (a : ℂ) • (A ν (x₀ + unit n κ) - A ν x₀) =
      ((a : ℂ) * a) • Dfw (a : ℂ) 1 κ (A ν) x₀ := by
    simp [Dfw, smul_smul, mul_assoc, mul_inv_cancel₀ ha']
  have hβn : ‖(a : ℂ) • (A ν (x₀ + unit n κ) - A ν x₀)‖ =
      a ^ 2 * ‖Dfw (a : ℂ) 1 κ (A ν) x₀‖ := by
    rw [hβ, ← smul_smul, hnorm, hnorm, sq, mul_assoc]
  have h := norm_upsilon_le_add (y := (a : ℂ) • A κ x₀) (c := (a : ℂ) • A ν x₀)
    (by rwa [hnorm]) (by rwa [hnorm]) (by rwa [hβn])
  rw [hnorm, hnorm, hβn] at h
  rw [Dfw_linearGaugeForm hn, norm_smul, norm_smul, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg ha.le]
  calc a⁻¹ * (a⁻¹ * ‖upsilon ((a : ℂ) • A κ x₀) ((a : ℂ) • A ν x₀)
        ((a : ℂ) • (A ν (x₀ + unit n κ) - A ν x₀))‖) ≤
        (a ^ 2)⁻¹ * (2 ^ 12 * (a * ‖A κ x₀‖) * (a * ‖A ν x₀‖) +
          2 ^ 5 * (a ^ 2 * ‖Dfw (a : ℂ) 1 κ (A ν) x₀‖)) := by
        rw [← mul_assoc, ← mul_inv, ← sq]
        gcongr
    _ = _ := by field_simp

/-- `G_{κν} = ∇_κ 𝐁_ν(x₀)` has its values in `𝔤^c` when the three values of `𝐀` which it reads
do and are small. -/
theorem Dfw_linearGaugeForm_mem_lieC {G : GaugeGroup N} (hG : G.LieInput) (hn : 2 ≤ n)
    (ha : 0 < a) {κ ν : Fin 4} (hκ : A κ x₀ ∈ G.lieC) (hν : A ν x₀ ∈ G.lieC)
    (hν' : A ν (x₀ + unit n κ) ∈ G.lieC) (hκs : a * ‖A κ x₀‖ ≤ 1 / 128)
    (hνs : a * ‖A ν x₀‖ ≤ 1 / 128) (hd : a ^ 2 * ‖Dfw (a : ℂ) 1 κ (A ν) x₀‖ ≤ 1 / 128) :
    Dfw (a : ℂ) 1 κ (linearGaugeForm a x₀ A ν) x₀ ∈ G.lieC := by
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have hnorm (Z : Mat) : ‖(a : ℂ) • Z‖ = a * ‖Z‖ := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg ha.le]
  have hβn : ‖(a : ℂ) • (A ν (x₀ + unit n κ) - A ν x₀)‖ =
      a ^ 2 * ‖Dfw (a : ℂ) 1 κ (A ν) x₀‖ := by
    rw [show (a : ℂ) • (A ν (x₀ + unit n κ) - A ν x₀) =
        (a : ℂ) • (a : ℂ) • Dfw (a : ℂ) 1 κ (A ν) x₀ by
      simp [Dfw, smul_smul, mul_inv_cancel₀ ha'], hnorm, hnorm, sq, mul_assoc]
  have sm {Z : Mat} (c : ℂ) (hZ : Z ∈ G.lieC) : c • Z ∈ G.lieC :=
    (G.lieCSubmodule hG).smul_mem c hZ
  rw [Dfw_linearGaugeForm hn]
  exact sm _ (sm _ (upsilon_mem hG (sm _ hκ) (sm _ hν) (sm _ ((G.lieCSubmodule hG).sub_mem hν' hν))
    (by rwa [hnorm]) (by rwa [hnorm]) (by rwa [hβn])))

/-! ### The curvature -/

/-- **The curvature `F̂ = G - Gᵀ`** of Core `lem:cell-smooth`, "The affine part", with
`G_{κν} = ∇_κ 𝐁_ν(x₀)` the first differences at `x₀` of the form `𝐁` of `𝐀` in the linear gauge
about `x₀` (`linearGaugeForm`). -/
def linearGaugeCurvature (a : ℝ) (x₀ : Site n) (A : Form1 N n) : Fin 4 → Fin 4 → Mat :=
  fun κ ν ↦ Dfw (a : ℂ) 1 κ (linearGaugeForm a x₀ A ν) x₀ -
    Dfw (a : ℂ) 1 ν (linearGaugeForm a x₀ A κ) x₀

omit [NeZero N] [NeZero n] in
/-- `F̂` is antisymmetric. -/
theorem linearGaugeCurvature_swap (κ ν : Fin 4) :
    linearGaugeCurvature a x₀ A ν κ = -linearGaugeCurvature a x₀ A κ ν :=
  (neg_sub _ _).symm

omit [NeZero N] [NeZero n] in
@[simp]
theorem linearGaugeCurvature_self (κ : Fin 4) : linearGaugeCurvature a x₀ A κ κ = 0 :=
  sub_self _

/-! ### The affine part -/

section Affine

omit [NeZero N] [NeZero n]

/-- **The affine form** `L_ν(x) = ∑_κ G_{κν} (x - x₀)_κ` of Core `lem:cell-smooth`, "The affine
part", for a family `G`, on the lattice of spacing `a`, with the coordinates `crdAt x₀`.  The Core
has the further constant `c_ν = 𝐁(b_ν)`, which vanishes (`linearGaugeForm_self`). -/
def affineForm (a : ℝ) (x₀ : Site n) (G : Fin 4 → Fin 4 → Mat) : Form1 N n :=
  fun ν x ↦ ∑ κ, ((a * crdAt x₀ x κ : ℝ) : ℂ) • G κ ν

/-- The quadratic polynomial of the gauge function of the affine part, in the integer
coordinates `w`: with `S = ½ (G + Gᵀ)` and `X_κ = a w_κ`,
`½ ∑_{κ,μ} S_{κμ} X_κ X_μ - ½ a ∑_μ S_{μμ} X_μ`. -/
def affineGaugePoly (a : ℝ) (G : Fin 4 → Fin 4 → Mat) (w : Fin 4 → ℤ) : Mat :=
  (2 : ℂ)⁻¹ • ∑ κ, ∑ μ, ((a * w κ * (a * w μ) : ℝ) : ℂ) • ((2 : ℂ)⁻¹ • (G κ μ + G μ κ)) -
    (2 : ℂ)⁻¹ • ∑ μ, ((a * (a * w μ) : ℝ) : ℂ) • G μ μ

/-- The increment of `affineGaugePoly` along a unit step of the coordinates is `a` times the
affine form less half the affine field of `G - Gᵀ`. -/
theorem affineGaugePoly_add_single (a : ℝ) (G : Fin 4 → Fin 4 → Mat) (v : Fin 4 → ℤ)
    (ν : Fin 4) :
    affineGaugePoly a G (v + Pi.single ν 1) - affineGaugePoly a G v =
      (a : ℂ) • (∑ κ, ((a * v κ : ℝ) : ℂ) • G κ ν -
        (2 : ℂ)⁻¹ • ∑ κ, ((a * v κ : ℝ) : ℂ) • (G κ ν - G ν κ)) := by
  fin_cases ν <;>
  · simp only [affineGaugePoly, Fin.sum_univ_four, Pi.add_apply, Pi.single_apply]
    simp
    module

/-- **The gauge function of the affine part** (Core `lem:cell-smooth`, "The affine part"):
`λ(x) = ½ ∑_{κ,μ} S_{κμ} X_κ(x) X_μ(x) - ½ a ∑_μ S_{μμ} X_μ(x)` with `S = ½ (G + Gᵀ)` and
`X_κ(x) = a (x - x₀)_κ` (`affineGaugePoly` at the coordinates `crdAt x₀`). -/
def affineGaugeFunction (a : ℝ) (x₀ : Site n) (G : Fin 4 → Fin 4 → Mat) : Form0 N n :=
  fun x ↦ affineGaugePoly a G (crdAt x₀ x)

/-- **The affine form is a gradient plus the affine field of `F̂ = G - Gᵀ`** (Core
`lem:cell-smooth`, "The affine part": `L = ∂λ + L^{F̂}`), at every site `x` at which the bond of
the direction `ν` steps the coordinates by the unit vector. -/
theorem affineForm_eq_Dfw_add_constCurvatureForm (ha : a ≠ 0) (G : Fin 4 → Fin 4 → Mat)
    {ν : Fin 4} {x : Site n} (hx : crdAt x₀ (x + unit n ν) = crdAt x₀ x + Pi.single ν 1) :
    affineForm a x₀ G ν x = Dfw (a : ℂ) 1 ν (affineGaugeFunction a x₀ G) x +
      constCurvatureForm a x₀ (fun κ μ ↦ G κ μ - G μ κ) ν x := by
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha
  have h := affineGaugePoly_add_single a G (crdAt x₀ x) ν
  have hd : Dfw (a : ℂ) 1 ν (affineGaugeFunction a x₀ G) x = (a : ℂ)⁻¹ •
      (affineGaugeFunction a x₀ G (x + unit n ν) - affineGaugeFunction a x₀ G x) := by
    simp [Dfw]
  rw [hd, affineGaugeFunction, affineGaugeFunction, hx, h, smul_smul,
    inv_mul_cancel₀ ha', one_smul, affineForm, constCurvatureForm_apply]
  simp only [crdAt]
  abel

end Affine

/-! ### At a smooth pair -/

namespace IsSmoothPairRep

variable {S : Scales} {Q : Finset (Site S.size)} {G : GaugeGroup N} {j : ℕ} {βd h t β' : ℝ}
  {q : PairOn N Q} {u : Site S.size → G.carrier} {A : Form1 N S.size}
  {F : SecondEntryForms N S.size} {x₀ : Site S.size}

/-- At a smooth pair, with `h ≤ 1` and `t ≤ 1/128`, the first difference `G_{κν}` of the form in
the linear gauge at a site `x₀` whose plaquette `p_{κν}(x₀)` lies in `Q` has its values in `𝔤^c`
and `a_j² ‖G_{κν}‖ ≤ 2¹³ h² t`. -/
theorem Dfw_linearGaugeForm_mem_lieC_and_le (H : IsSmoothPairRep j βd h t β' q u A F)
    (hG : G.LieInput) {κ ν : Fin 4} (hx : plaqCorners x₀ κ ν ⊆ Q) (hh : 0 ≤ h) (hh₁ : h ≤ 1)
    (ht : 0 ≤ t) (ht₁ : t ≤ 1 / 128) :
    Dfw (S.spacing 0 : ℂ) 1 κ (linearGaugeForm (S.spacing 0) x₀ A ν) x₀ ∈ G.lieC ∧
      S.spacing j ^ 2 *
        ‖Dfw (S.spacing 0 : ℂ) 1 κ (linearGaugeForm (S.spacing 0) x₀ A ν) x₀‖ ≤
        2 ^ 13 * h ^ 2 * t := by
  have hn : 2 ≤ S.size := by
    have := S.four_mul_pow_lt_size (j := 0) (Nat.zero_le _)
    rw [pow_zero] at this
    omega
  have hb (μ : Fin 4) (y : Site S.size) (hy : y ∈ plaqCorners x₀ κ ν)
      (hy' : y + unit S.size μ ∈ plaqCorners x₀ κ ν) : (μ, y) ∈ bondsIn Q :=
    mem_bondsIn.2 ⟨hx hy, hx hy'⟩
  have bκ := hb κ x₀ (by simp [plaqCorners]) (by simp [plaqCorners])
  have bν := hb ν x₀ (by simp [plaqCorners]) (by simp [plaqCorners])
  have bν' := hb ν (x₀ + unit _ κ) (by simp [plaqCorners]) (by simp [plaqCorners])
  have ha := S.spacing_pos 0
  have hle := S.spacing_monotone (Nat.zero_le j)
  have hht : h * t ≤ t := mul_le_of_le_one_left ht hh₁
  have hh2 : h ^ 2 ≤ 1 := pow_le_one₀ hh hh₁
  have hAκ := H.norm_A_le _ bκ
  have hAν := H.norm_A_le _ bν
  have hd := H.norm_grad_le x₀ κ ν hx
  have hs (z : ℝ) (hz : 0 ≤ z) : S.spacing 0 * z ≤ S.spacing j * z :=
    mul_le_mul_of_nonneg_right hle hz
  have hs2 (z : ℝ) (hz : 0 ≤ z) : S.spacing 0 ^ 2 * z ≤ S.spacing j ^ 2 * z :=
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha.le hle 2) hz
  have h₁ := (hs _ (norm_nonneg _)).trans (hAκ.trans hht)
  have h₂ := (hs _ (norm_nonneg _)).trans (hAν.trans hht)
  have h₃ := (hs2 _ (norm_nonneg _)).trans (hd.trans (mul_le_of_le_one_left ht hh2))
  refine ⟨Dfw_linearGaugeForm_mem_lieC hG hn ha (H.A_mem _ bκ) (H.A_mem _ bν) (H.A_mem _ bν')
    (h₁.trans ht₁) (h₂.trans ht₁) (h₃.trans ht₁), ?_⟩
  have hG' := norm_Dfw_linearGaugeForm_le hn ha (A := A) (x₀ := x₀) (κ := κ) (ν := ν)
    (by linarith) (by linarith) (by linarith)
  have hκ0 := mul_nonneg (S.spacing_pos j).le (norm_nonneg (A κ x₀))
  have hν0 := mul_nonneg (S.spacing_pos j).le (norm_nonneg (A ν x₀))
  calc S.spacing j ^ 2 * ‖Dfw (S.spacing 0 : ℂ) 1 κ (linearGaugeForm (S.spacing 0) x₀ A ν) x₀‖
      ≤ 2 ^ 12 * (S.spacing j * ‖A κ x₀‖) * (S.spacing j * ‖A ν x₀‖) +
        2 ^ 5 * (S.spacing j ^ 2 * ‖Dfw (S.spacing 0 : ℂ) 1 κ (A ν) x₀‖) := by
        refine (mul_le_mul_of_nonneg_left hG' (by positivity)).trans_eq ?_
        ring
    _ ≤ 2 ^ 12 * (h * t) * (h * t) + 2 ^ 5 * (h ^ 2 * t) := by gcongr
    _ ≤ 2 ^ 13 * h ^ 2 * t := by
        have : t * t ≤ t := mul_le_of_le_one_left ht (by linarith)
        nlinarith [sq_nonneg h]

/-- **The curvature at a smooth pair** (Core `lem:cell-smooth`, "The affine part"): with `h ≤ 1`
and `t ≤ 1/128`, at a site `x₀` whose plaquettes lie in `Q`, `F̂` has its values in `𝔤^c`. -/
theorem linearGaugeCurvature_mem_lieC (H : IsSmoothPairRep j βd h t β' q u A F)
    (hG : G.LieInput) (hx : ∀ κ ν, κ ≠ ν → plaqCorners x₀ κ ν ⊆ Q) (hh : 0 ≤ h) (hh₁ : h ≤ 1)
    (ht : 0 ≤ t) (ht₁ : t ≤ 1 / 128) (κ ν : Fin 4) :
    linearGaugeCurvature (S.spacing 0) x₀ A κ ν ∈ G.lieC := by
  obtain rfl | hκν := eq_or_ne κ ν
  · rw [linearGaugeCurvature_self]
    exact (G.lieCSubmodule hG).zero_mem
  have hx' := plaqCorners_comm x₀ κ ν ▸ hx κ ν hκν
  exact (G.lieCSubmodule hG).sub_mem
    (H.Dfw_linearGaugeForm_mem_lieC_and_le hG (hx κ ν hκν) hh hh₁ ht ht₁).1
    (H.Dfw_linearGaugeForm_mem_lieC_and_le hG hx' hh hh₁ ht ht₁).1

/-- **The bound of the curvature at a smooth pair** (Core `lem:cell-smooth`, "The affine part",
`a_j² |F̂| ≤ C h² t`): with `h ≤ 1` and `t ≤ 1/128`, at a site `x₀` whose plaquettes lie in `Q`,
`a_j² ‖F̂_{κν}‖ ≤ 2¹⁴ h² t`. -/
theorem spacing_sq_mul_norm_linearGaugeCurvature_le (H : IsSmoothPairRep j βd h t β' q u A F)
    (hG : G.LieInput) (hx : ∀ κ ν, κ ≠ ν → plaqCorners x₀ κ ν ⊆ Q) (hh : 0 ≤ h) (hh₁ : h ≤ 1)
    (ht : 0 ≤ t) (ht₁ : t ≤ 1 / 128) (κ ν : Fin 4) :
    S.spacing j ^ 2 * ‖linearGaugeCurvature (S.spacing 0) x₀ A κ ν‖ ≤ 2 ^ 14 * h ^ 2 * t := by
  obtain rfl | hκν := eq_or_ne κ ν
  · rw [linearGaugeCurvature_self, norm_zero, mul_zero]
    positivity
  have hx' := plaqCorners_comm x₀ κ ν ▸ hx κ ν hκν
  have h₁ := (H.Dfw_linearGaugeForm_mem_lieC_and_le hG (hx κ ν hκν) hh hh₁ ht ht₁).2
  have h₂ := (H.Dfw_linearGaugeForm_mem_lieC_and_le hG hx' hh hh₁ ht ht₁).2
  calc S.spacing j ^ 2 * ‖linearGaugeCurvature (S.spacing 0) x₀ A κ ν‖
      ≤ S.spacing j ^ 2 *
          ‖Dfw (S.spacing 0 : ℂ) 1 κ (linearGaugeForm (S.spacing 0) x₀ A ν) x₀‖ +
        S.spacing j ^ 2 *
          ‖Dfw (S.spacing 0 : ℂ) 1 ν (linearGaugeForm (S.spacing 0) x₀ A κ) x₀‖ := by
        rw [← mul_add]
        exact mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by positivity)
    _ ≤ _ := by linarith

end IsSmoothPairRep

end CoreLean.WilsonLoop
