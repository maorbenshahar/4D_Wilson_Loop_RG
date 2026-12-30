module

public import CoreLean.WilsonLoop.Core.BaseSmoothField
public import CoreLean.WilsonLoop.Core.CellEnergy
public import CoreLean.WilsonLoop.Core.FinerGeometry
public import CoreLean.WilsonLoop.Core.FinerSecondOrder
public import CoreLean.WilsonLoop.Core.GaugedFormBounds
public import CoreLean.WilsonLoop.Core.SmoothPair
public import CoreLean.WilsonLoop.ForMathlib.Algebra.Module.AffineOneForm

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
  (the linear function `linExp`) and the quadratic function `λ` of "The affine part" (`a` times
  `AffineOneForm.potential`).

## Main statements

* `expU_linearGaugeForm`: `e^{i a 𝐁(b)} = g(b₋) e^{i a 𝐀(b)} g(b₊)⁻¹` on the bonds of a chart.
* `linearGaugeForm_self`, `Dfw_linearGaugeForm`: `𝐁(b_ν) = 0` (the numbers `c_ν` of the Core
  vanish), and `G_{κν} = a⁻² Υ(a C_κ, a C_ν, a (𝐀_ν(x₀ + e_κ) - 𝐀_ν(x₀)))`.
* `norm_Dfw_linearGaugeForm_le`: `‖G_{κν}‖ ≤ 2¹² ‖C_κ‖ ‖C_ν‖ + 2⁵ ‖∇_κ 𝐀_ν(x₀)‖`.
* `IsSmoothPairRep.linearGaugeCurvature_mem_lieC`,
  `IsSmoothPairRep.spacing_sq_mul_norm_linearGaugeCurvature_le`: at a smooth pair `F̂` has its
  values in `𝔤^c` and `a_j² |F̂| ≤ 2¹⁴ h² t` (the last bound of "The affine part").
* `affineForm_eq_Dfw_add_constCurvatureForm`: `L = ∂λ + L^{F̂}` with `F̂ = G - Gᵀ`, at the bonds on
  which the coordinates step by one (`AffineOneForm.eval_eq_potential_add_linearOfCurvature`).
* `IsSmoothPairRep.spacing_mul_norm_linearGaugeForm_le`,
  `IsSmoothPairRep.spacing_sq_mul_norm_Dfw_linearGaugeForm_le`: at a smooth pair, on a cube `W`
  within `D` bonds of `x₀`, `a₀ D ≤ ρ a_j`, `a_j ‖𝐁‖ ≤ 2⁶ ρ h² t` and `a_j² ‖∇𝐁‖ ≤ 2⁶ h² t`
  ("The linear gauge", by `eq:linear-gauge`).

## Implementation notes

The coordinates `(x - x₀)_ν` are the representatives in `(-n/2, n/2]` (`crdAt`), as in the affine
field `constCurvatureForm` of Core `lem:cell-energy`.  `F̂` is read at the plaquettes of `x₀` only,
so it is defined for every form; the gauge identity needs a chart (`LinChart`) of the set.  The
bounds on a cube take the cube `W` (the Core's `Q_X`) inside the cube `Q` of the smooth pair (the
Core's `Q_*`), which must contain the shortest paths from `x₀`, for the form `b' = 𝐀 - C` is
bounded by summing (S1) along them.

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
  have hnorm := norm_real_smul (N := N) ha.le
  have hβn := norm_smul_sub_eq_sq_mul_norm_Dfw ha (A ν) κ x₀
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
  have hnorm := norm_real_smul (N := N) ha.le
  have hβn := norm_smul_sub_eq_sq_mul_norm_Dfw ha (A ν) κ x₀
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
part", for a family `G`, on the lattice of spacing `a`, with the coordinates `crdAt x₀`: the linear
function `linExp` of `lem:linear-gauge` with the coefficients `G_{·ν}`.  The Core has the further
constant `c_ν = 𝐁(b_ν)`, which vanishes (`linearGaugeForm_self`). -/
def affineForm (a : ℝ) (x₀ : Site n) (G : Fin 4 → Fin 4 → Mat) : Form1 N n :=
  fun ν ↦ linExp a (fun κ ↦ G κ ν) (crdAt x₀)

theorem affineForm_apply (a : ℝ) (x₀ : Site n) (G : Fin 4 → Fin 4 → Mat) (ν : Fin 4)
    (x : Site n) : affineForm a x₀ G ν x = linExp a (fun κ ↦ G κ ν) (crdAt x₀) x :=
  rfl

/-- The affine field of constant curvature is half the linear function of its coefficients. -/
theorem constCurvatureForm_apply_eq_linExp (a : ℝ) (x₀ : Site n) (F : Fin 4 → Fin 4 → Mat)
    (ν : Fin 4) (x : Site n) :
    constCurvatureForm a x₀ F ν x = (2 : ℂ)⁻¹ • linExp a (fun κ ↦ F κ ν) (crdAt x₀) x :=
  rfl

/-- The linear function of `lem:linear-gauge` with the coefficients `G_{·ν}` is the affine one-form
`AffineOneForm.eval` of `a G` at the coordinates, without constant term. -/
theorem linExp_eq_eval (a : ℝ) (G : Fin 4 → Fin 4 → Mat) (ν : Fin 4)
    (crd : Site n → Fin 4 → ℤ) (x : Site n) :
    linExp a (fun κ ↦ G κ ν) crd x =
      AffineOneForm.eval 0 ((a : ℂ) • G) ν fun κ ↦ (crd x κ : ℂ) := by
  simp only [linExp, AffineOneForm.eval, Pi.zero_apply, zero_add, Pi.smul_apply, smul_smul]
  refine sum_congr rfl fun κ _ ↦ ?_
  push_cast
  rw [mul_comm]

/-- **The gauge function of the affine part** (Core `lem:cell-smooth`, "The affine part"):
`λ(x) = ½ ∑_{κ,μ} S_{κμ} X_κ(x) X_μ(x) - ½ a ∑_μ S_{μμ} X_μ(x)` with `S = ½ (G + Gᵀ)` and
`X_κ(x) = a (x - x₀)_κ`, that is `a` times the potential `AffineOneForm.potential` of `a G` at the
coordinates `crdAt x₀`. -/
def affineGaugeFunction (a : ℝ) (x₀ : Site n) (G : Fin 4 → Fin 4 → Mat) : Form0 N n :=
  fun x ↦ (a : ℂ) • AffineOneForm.potential 0 ((a : ℂ) • G) fun κ ↦ (crdAt x₀ x κ : ℂ)

/-- **The affine form is a gradient plus the affine field of `F̂ = G - Gᵀ`** (Core
`lem:cell-smooth`, "The affine part": `L = ∂λ + L^{F̂}`), at every site `x` at which the bond of
the direction `ν` steps the coordinates by the unit vector; the decomposition
`AffineOneForm.eval_eq_potential_add_linearOfCurvature` of `a G` in the integer coordinates. -/
theorem affineForm_eq_Dfw_add_constCurvatureForm (ha : a ≠ 0) (G : Fin 4 → Fin 4 → Mat)
    {ν : Fin 4} {x : Site n} (hx : crdAt x₀ (x + unit n ν) = crdAt x₀ x + Pi.single ν 1) :
    affineForm a x₀ G ν x = Dfw (a : ℂ) 1 ν (affineGaugeFunction a x₀ G) x +
      constCurvatureForm a x₀ (fun κ μ ↦ G κ μ - G μ κ) ν x := by
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha
  set w : Fin 4 → ℂ := fun κ ↦ (crdAt x₀ x κ : ℂ)
  have hw : (fun κ ↦ (crdAt x₀ (x + unit n ν) κ : ℂ)) = w + Pi.single ν 1 := by
    funext κ
    rw [hx]
    by_cases hκ : κ = ν
    · subst hκ; simp [w]
    · simp [w, Pi.single_eq_of_ne hκ]
  have hd : Dfw (a : ℂ) 1 ν (affineGaugeFunction a x₀ G) x =
      AffineOneForm.potential 0 ((a : ℂ) • G) (w + Pi.single ν 1) -
        AffineOneForm.potential 0 ((a : ℂ) • G) w := by
    simp only [Dfw, Pi.one_apply, Ad_one, affineGaugeFunction, hw, ← smul_sub, smul_smul,
      inv_mul_cancel₀ ha', one_smul, w]
  rw [affineForm_apply, linExp_eq_eval, AffineOneForm.eval_eq_potential_add_linearOfCurvature, hd,
    constCurvatureForm_apply_eq_linExp, linExp_eq_eval a fun κ μ ↦ G κ μ - G μ κ]
  simp only [AffineOneForm.linearOfCurvature, AffineOneForm.eval, invOf_eq_inv, Pi.zero_apply,
    zero_add, Pi.smul_apply, smul_sub, w]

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

/-! ### The linear gauge on a cube -/

section Cube

variable {W : Finset (Site S.size)} {D : ℕ} {ρ : ℝ}

omit [NeZero N] in
/-- **The linear function on a cube** (Core `lem:cell-smooth`, "The linear gauge",
`‖μ‖_∞ ≤ 4 m_C (d + 2) M`): at a smooth pair, on a set `W` of sites within `D` bonds of `x₀`, with
`a₀ D ≤ ρ a_j`, `‖μ‖ ≤ ρ h t` for `μ(x) = ∑_ν 𝐀_ν(x₀) (x - x₀)_ν`. -/
theorem norm_linExp_le (H : IsSmoothPairRep j βd h t β' q u A F)
    (hx₀ : ∀ μ, (μ, x₀) ∈ bondsIn Q) (hD : 2 * (D + 1) < S.size)
    (hWD : ∀ x ∈ W, Blocks.d1 x₀ x ≤ D) (hρ : S.spacing 0 * D ≤ ρ * S.spacing j)
    {x : Site S.size} (hx : x ∈ W) :
    ‖linExp (S.spacing 0) (fun μ ↦ A μ x₀) (crdAt x₀) x‖ ≤ ρ * h * t := by
  have haj := S.spacing_pos j
  have h₁ := WilsonLoop.norm_linExp_le (S.spacing_pos 0).le
    (linChart_crdAt (W := (W : Set (Site S.size))) hD hWD) (M := h * t / S.spacing j)
    (fun μ ↦ (le_div_iff₀' haj).2 (H.norm_A_le _ (hx₀ μ))) (Finset.mem_coe.2 hx)
  have h₂ : 0 ≤ h * t / S.spacing j :=
    (div_nonneg (mul_nonneg (S.spacing_pos j).le (norm_nonneg _)) haj.le).trans
      ((div_le_div_iff_of_pos_right haj).2 (H.norm_A_le _ (hx₀ 0)))
  calc _ ≤ S.spacing 0 * (h * t / S.spacing j) * D := h₁
    _ = S.spacing 0 * D * (h * t / S.spacing j) := by ring
    _ ≤ ρ * S.spacing j * (h * t / S.spacing j) := by gcongr
    _ = ρ * h * t := by field_simp

omit [NeZero N] in
/-- **The field less its values at `x₀`** (Core `lem:cell-smooth`, "The linear gauge", the form
`b' = 𝐀 - C`): at a smooth pair, at a bond of `Q` of the direction `ν` whose site is within `D`
bonds of `x₀`, with `a₀ D ≤ ρ a_j` and `Q` containing the shortest paths of this length,
`a_j ‖𝐀_ν(x) - 𝐀_ν(x₀)‖ ≤ ρ h² t`, by (S1) summed along a shortest path. -/
theorem spacing_mul_norm_sub_le (H : IsSmoothPairRep j βd h t β' q u A F)
    (hQ : IsGeodesicallyConvexAt Q (S.spacing 0 * D)) (ht : 0 ≤ t)
    (hρ : S.spacing 0 * D ≤ ρ * S.spacing j) {ν : Fin 4} (hx₀ : (ν, x₀) ∈ bondsIn Q)
    {x : Site S.size} (hx : (ν, x) ∈ bondsIn Q) (hd : Blocks.d1 x₀ x ≤ D) :
    S.spacing j * ‖A ν x - A ν x₀‖ ≤ ρ * h ^ 2 * t := by
  have haj := S.spacing_pos j
  have h₀ := S.spacing_pos 0
  have hd' : S.spacing 0 * Blocks.d1 x₀ x ≤ S.spacing 0 * D := by gcongr
  have h₁ := norm_sub_le_of_norm_Dfw_le G (g := h ^ 2 * t / S.spacing j ^ 2)
    (fun y μ ν hy ↦ (le_div_iff₀' (by positivity)).2 (H.norm_grad_le y μ ν hy)) hQ hx₀ hx hd'
  calc _ ≤ S.spacing j * (Blocks.d1 x₀ x * (S.spacing 0 * (h ^ 2 * t / S.spacing j ^ 2))) := by
        gcongr
    _ = S.spacing 0 * Blocks.d1 x₀ x * (h ^ 2 * t) / S.spacing j := by field_simp
    _ ≤ ρ * S.spacing j * (h ^ 2 * t) / S.spacing j :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (hd'.trans hρ) (by positivity))
          haj.le
    _ = ρ * h ^ 2 * t := by field_simp

/-- **The form in the linear gauge on a cube** (Core `lem:cell-smooth`, "The linear gauge",
`a_j ‖𝐁‖ ≤ C (d + 2) M h² t`, from the first line of `eq:linear-gauge`): at a smooth pair, on a set
`W ⊆ Q` of sites within `D` bonds of `x₀`, with `a₀ D ≤ ρ a_j`, `Q` containing the shortest paths
of length `D`, `h ≤ 1`, `t ≤ 1/256` and `ρ h t ≤ 1/256`, `a_j ‖𝐁(b)‖ ≤ 2⁶ ρ h² t` at the bonds of
`W`. -/
theorem spacing_mul_norm_linearGaugeForm_le (H : IsSmoothPairRep j βd h t β' q u A F)
    (hWQ : W ⊆ Q) (hx₀ : ∀ μ, (μ, x₀) ∈ bondsIn Q) (hD : 2 * (D + 1) < S.size)
    (hWD : ∀ x ∈ W, Blocks.d1 x₀ x ≤ D) (hQ : IsGeodesicallyConvexAt Q (S.spacing 0 * D))
    (hρ : S.spacing 0 * D ≤ ρ * S.spacing j) (hh₁ : h ≤ 1) (ht : 0 ≤ t)
    (ht₁ : t ≤ 1 / 256) (hρt : ρ * h * t ≤ 1 / 256) {ν : Fin 4} {x : Site S.size}
    (hx : (ν, x) ∈ bondsIn W) :
    S.spacing j * ‖linearGaugeForm (S.spacing 0) x₀ A ν x‖ ≤ 2 ^ 6 * ρ * h ^ 2 * t := by
  have h₀ := S.spacing_pos 0
  have hle := S.spacing_monotone (Nat.zero_le j)
  have hx' := mem_bondsIn.1 hx
  have hμ := H.norm_linExp_le hx₀ hD hWD hρ hx'.1
  have hC := H.norm_A_le _ (hx₀ ν)
  have hb := H.spacing_mul_norm_sub_le hQ ht hρ (hx₀ ν) (bondsIn_mono hWQ hx) (hWD x hx'.1)
  have hρ₀ : 0 ≤ ρ * h * t := (norm_nonneg _).trans hμ
  have hht : h * t ≤ t := mul_le_of_le_one_left ht hh₁
  have hs : ρ * h ^ 2 * t ≤ ρ * h * t := by linarith [mul_le_of_le_one_left hρ₀ hh₁]
  have hsm (Z : Mat) : S.spacing 0 * ‖Z‖ ≤ S.spacing j * ‖Z‖ :=
    mul_le_mul_of_nonneg_right hle (norm_nonneg Z)
  have key := mul_norm_gaugedForm_le (A := S.spacing j) (ν := ν) (x := x)
    (C := fun μ ↦ A μ x₀) (crd := crdAt x₀) (b' := fun ν x ↦ A ν x - A ν x₀) h₀
    (S.spacing_pos j).le (by linarith) (by linarith [hsm (A ν x₀)])
    (by linarith [hsm (A ν x - A ν x₀)])
  rw [← linearGaugeForm] at key
  refine key.trans ?_
  have hCn := mul_nonneg (S.spacing_pos j).le (norm_nonneg (A ν x₀))
  have hρ₂ : 0 ≤ ρ * h ^ 2 * t := (mul_nonneg (S.spacing_pos j).le (norm_nonneg _)).trans hb
  calc _ ≤ 2 ^ 12 * (ρ * h * t) * (h * t) + 2 ^ 5 * (ρ * h ^ 2 * t) := by gcongr
    _ ≤ _ := by linarith [mul_le_mul_of_nonneg_left ht₁ hρ₂]

/-- **The first differences of the form in the linear gauge on a cube** (Core `lem:cell-smooth`,
"The linear gauge", `a_j² ‖∇𝐁‖ ≤ C h² t`, from the second line of `eq:linear-gauge`): under the
hypotheses of `spacing_mul_norm_linearGaugeForm_le`, `a_j² ‖∇_κ 𝐁_ν(x)‖ ≤ 2⁶ h² t` at the
plaquettes `p_{κν}(x)` of `W`. -/
theorem spacing_sq_mul_norm_Dfw_linearGaugeForm_le (H : IsSmoothPairRep j βd h t β' q u A F)
    (hWQ : W ⊆ Q) (hx₀ : ∀ μ, (μ, x₀) ∈ bondsIn Q) (hD : 2 * (D + 1) < S.size)
    (hWD : ∀ x ∈ W, Blocks.d1 x₀ x ≤ D) (hQ : IsGeodesicallyConvexAt Q (S.spacing 0 * D))
    (hρ : S.spacing 0 * D ≤ ρ * S.spacing j) (hh : 0 ≤ h) (hh₁ : h ≤ 1) (ht : 0 ≤ t)
    (ht₁ : t ≤ 1 / 256) (hρt : ρ * h * t ≤ 1 / 256) {κ ν : Fin 4} {x : Site S.size}
    (hx : plaqCorners x κ ν ⊆ W) :
    S.spacing j ^ 2 * ‖Dfw (S.spacing 0 : ℂ) 1 κ (linearGaugeForm (S.spacing 0) x₀ A ν) x‖ ≤
      2 ^ 6 * h ^ 2 * t := by
  have h₀ := S.spacing_pos 0
  have hle := S.spacing_monotone (Nat.zero_le j)
  obtain ⟨p₀, pκ, pν, pκν⟩ := plaqCorners_subset_iff.1 hx
  have hb (y : Site S.size) (hy : y ∈ W) (hy' : y + unit _ ν ∈ W) :=
    H.spacing_mul_norm_sub_le hQ ht hρ (hx₀ ν) (bondsIn_mono hWQ (mem_bondsIn.2 ⟨hy, hy'⟩))
      (hWD y hy)
  have hb₀ := hb x p₀ pν
  have hb₁ := hb _ pκ pκν
  have hμ := H.norm_linExp_le hx₀ hD hWD hρ p₀
  have hCκ := H.norm_A_le _ (hx₀ κ)
  have hCν := H.norm_A_le _ (hx₀ ν)
  have hd := H.norm_grad_le x κ ν (hx.trans hWQ)
  have hρ₀ : 0 ≤ ρ * h * t := (norm_nonneg _).trans hμ
  have hht : h * t ≤ t := mul_le_of_le_one_left ht hh₁
  have hs : ρ * h ^ 2 * t ≤ ρ * h * t := by linarith [mul_le_of_le_one_left hρ₀ hh₁]
  have hsm (Z : Mat) : S.spacing 0 * ‖Z‖ ≤ S.spacing j * ‖Z‖ :=
    mul_le_mul_of_nonneg_right hle (norm_nonneg Z)
  have key := sq_mul_norm_Dfw_gaugedForm_le (A := S.spacing j) (C := fun μ ↦ A μ x₀)
    (b' := fun ν x ↦ A ν x - A ν x₀) (linChart_crdAt (W := (W : Set (Site S.size))) hD hWD)
    (x := x) (κ := κ) (ν := ν) ⟨p₀, pκ⟩ h₀ (S.spacing_pos j).le (by linarith)
    (by linarith [hsm (A κ x₀)]) (by linarith [hsm (A ν x₀)])
    (by linarith [hsm (A ν x - A ν x₀)]) (by linarith [hsm (A ν (x + unit _ κ) - A ν x₀)])
  have hDfw : Dfw (S.spacing 0 : ℂ) 1 κ (fun y ↦ A ν y - A ν x₀) x =
      Dfw (S.spacing 0 : ℂ) 1 κ (A ν) x := by
    simp [Dfw]
  rw [← linearGaugeForm, hDfw] at key
  refine key.trans ?_
  have hmax : max (S.spacing j * ‖A ν x₀‖) (S.spacing j * ‖A ν (x + unit _ κ) - A ν x₀‖) ≤
      h * (1 / 256) := by
    exact max_le (hCν.trans (mul_le_mul_of_nonneg_left ht₁ hh))
      (hb₁.trans (by linarith [mul_le_mul_of_nonneg_left hρt hh]))
  calc _ ≤ 2 ^ 5 * (h ^ 2 * t) + 2 ^ 13 * (h * t) * (h * (1 / 256)) := by
        gcongr
        exact (mul_nonneg (S.spacing_pos j).le (norm_nonneg _)).trans (le_max_left _ _)
    _ = _ := by ring

end Cube

end IsSmoothPairRep

end CoreLean.WilsonLoop
