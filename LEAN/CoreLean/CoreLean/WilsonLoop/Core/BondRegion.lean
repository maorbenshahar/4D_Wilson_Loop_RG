import CoreLean.WilsonLoop.Core.ArcIndex
import CoreLean.WilsonLoop.Core.MinimalSequence
import CoreLean.WilsonLoop.Core.MultiscaleBridge
import CoreLean.WilsonLoop.Core.RegionBounds
import CoreLean.WilsonLoop.Lattice.ConfigCastGroup
import CoreLean.WilsonLoop.Proof.PlaquetteTest

/-!
# The region of a bond in integer coordinates

The Core (`Continuum Limit Drafts/BALABAN_CORE.tex`) states the local estimates of the averages of
the order `n` at a bond `c = (μ, y)` of `T^{(n)}` with hypotheses on the blocks
`B^n(c) = B^n(c₋) ∪ B^n(c₊)` (`def:bonds`).  On the lattices of a run this is the set of fine sites
`Scales.bondCells`.  Upstream states the same estimates in integer coordinates: the points
`x ∈ ℤ⁴` of the region `RelativeAverage.Rg h n μ 0`, `|x_σ| ≤ (L^n - 1)/2` for `σ ≠ μ` and
`-(L^n - 1)/2 ≤ x_μ ≤ L^n + (L^n - 1)/2`, are mapped to the torus by `img h (baseOf …) 0`.  This
file proves that the image of the region is `bondCells` exactly, and passes the hypotheses on
`bondCells` to the form in which upstream's regional theorems ask for them.

The point `x` of `ℤ⁴` is read on the fine lattice as the site `Scales.offsetSite y x` at the
offset `x` from the centre of the cell of `y`.  Its cell is `y` plus the indices of the arcs of the
coordinates of `x` (`arcIdx`), and the region of the bond is the set of the points whose indices
are `0` or `e_μ`.

## Main definitions

* `CoreLean.WilsonLoop.Scales.offsetSite S hn y x`: the fine site at the offset `x ∈ ℤ⁴` from the
  centre of the cell of the point `y` of `T^{(n)}`.
* `CoreLean.WilsonLoop.Scales.PlaqLeOnBlocks`, `CoreLean.WilsonLoop.Scales.NormLeOnBlocks`: the
  hypotheses of the Core's local estimates on the plaquettes and on a form, on the blocks of a bond.

## Main statements

* `CoreLean.RelativeAverage.rg_iff_arcIdx`: upstream's region of a bond by the indices of the arcs,
  for any half-width `h` and order `n`.
* `Scales.cubeOf_offsetSite`: the cell of `offsetSite y x`.
* `Scales.img_baseOf_eq_cast_offsetSite`: upstream's image of a point is its offset site.
* `Scales.mem_bondCells_iff_exists_offsetSite`: **the image of upstream's region of a bond is
  `bondCells`**; `Scales.offsetSite_mem_bondCells` is the inclusion which passes hypotheses on
  `bondCells` to upstream.
* `Scales.centre_add_unit_mem_bondCells`: the blocks of a bond contain a bond of the fine lattice.
* `Scales.plaqCorners_offsetSite_subset`: a plaquette with its corners in the region has its
  corners in `bondCells`.
* `Scales.PlaqLeOnBlocks.plaqLeOnRegion`, `Scales.NormLeOnBlocks.normLeOnRegion`: the bounds on the
  blocks give the hypotheses of upstream's regional theorems (`PlaqLeOnRegion`, `NormLeOnRegion`).
* `Scales.plaqLeOnBlocks_iff`, `Scales.plaqLeOnBlocks_iff_forall_mem_plaquettesIn`,
  `Scales.normLeOnBlocks_spacing_smul_iff`: the bounds on the blocks in the units of the Core,
  `|U(∂p) - 1| ≤ α (a₀/a_n)²` for the plaquettes of the blocks and `a_n ‖A‖ ≤ t` for the exponent
  `a₀ A` of a move.

## Implementation notes

For the lattices of a sequence of domains upstream has the inclusion of the region in the blocks:
`RetainedUnit.img_mem_of_blocks` for the blocks `blockN` of the ends of the bond, closed balls of
the continuous torus, and `SFBounds.region_Xc'` for the boxes `X_c`.  Here the lattices are
those of `Scales` and the blocks are the cells of its grids, and the image is the set of the blocks,
not only contained in it.

## References

* Core, `def:lattices`, `def:bonds`, `prop:regular-averages`, `prop:relative-average-order`.
-/

noncomputable section

namespace CoreLean

/-! ### The region of a bond by the indices of the arcs -/

namespace RelativeAverage

open AxialStraightLattice RegularAverages WilsonLoop

variable {h n : ℕ}

/-- **Upstream's region of a bond by the indices of the arcs**: the point `x ∈ ℤ⁴` lies in the
region `Rg h n μ 0` of a bond in the direction `μ` iff its coordinates lie in the arcs `0`, or in
the arcs `e_μ`, of side `(2h + 1)^n`. -/
theorem rg_iff_arcIdx {μ : Fin 4} {x : Fin 4 → ℤ} : Rg h n μ 0 x ↔
    (∀ σ, arcIdx ((2 * h + 1) ^ n) (x σ) = 0) ∨
      ∀ σ, arcIdx ((2 * h + 1) ^ n) (x σ) = (Pi.single μ 1 : Fin 4 → ℤ) σ := by
  have hodd : Odd ((2 * h + 1) ^ n) := (odd_two_mul_add_one h).pow
  have hL : Lz h ^ n = (((2 * h + 1) ^ n : ℕ) : ℤ) := by rw [Lz_nat, Nat.cast_pow]
  have hM : (0 : ℤ) < Lz h ^ n := hL ▸ by exact_mod_cast hodd.pos
  have h2 : 2 * Hw h n 0 = Lz h ^ n - 1 := by simpa using two_Hw h n 0
  have hH : (Lz h ^ n - 1) / 2 = Hw h n 0 := by omega
  simp only [Rg, RegularAverages.InR, or_self, arcIdx_eq_iff hodd, ← hL, hH]
  constructor
  · intro hx
    have hσ : ∀ σ, σ ≠ μ → |x σ| ≤ Hw h n 0 := fun σ hσ ↦ abs_le.2 (by simpa [hσ] using hx σ)
    have hμ := hx μ
    rw [ite_eq_left rfl] at hμ
    rcases le_or_gt (x μ) (Hw h n 0) with h0 | h0
    · refine Or.inl fun σ ↦ ?_
      rw [mul_zero, sub_zero]
      rcases eq_or_ne σ μ with rfl | hne
      · exact abs_le.2 ⟨hμ.1, h0⟩
      · exact hσ σ hne
    · refine Or.inr fun σ ↦ ?_
      rcases eq_or_ne σ μ with rfl | hne
      · rw [Pi.single_eq_same, mul_one]
        exact abs_le.2 ⟨by linarith, by linarith⟩
      · rw [Pi.single_eq_of_ne hne, mul_zero, sub_zero]
        exact hσ σ hne
  · rintro (hx | hx) σ <;> have hσ := abs_le.1 (hx σ) <;> rcases eq_or_ne σ μ with rfl | hne
    · rw [ite_eq_left rfl]
      constructor <;> linarith
    · rw [ite_eq_right hne]
      constructor <;> linarith
    · rw [Pi.single_eq_same] at hσ
      rw [ite_eq_left rfl]
      constructor <;> linarith
    · rw [Pi.single_eq_of_ne hne] at hσ
      rw [ite_eq_right hne]
      constructor <;> linarith

/-- The point `e_μ` lies in the region of a bond in the direction `μ`. -/
theorem rg_single (μ : Fin 4) : Rg h n μ 0 (Pi.single μ 1) := by
  intro σ
  have hL : (1 : ℤ) ≤ Lz h ^ n := one_le_pow₀ (Lz_one _)
  have hH : 0 ≤ Hw h n 0 := Hw_nonneg n.zero_le
  rcases eq_or_ne σ μ with rfl | hne
  · simp only [Pi.single_eq_same, or_self, ite_true]
    constructor <;> linarith
  · simp only [Pi.single_eq_of_ne hne, or_self, ite_eq_right hne]
    constructor <;> linarith

end RelativeAverage

namespace WilsonLoop

open MultiscaleAverages LevelsBridge AxialStraightLattice RegularAverages RelativeAverage Blocks

namespace Scales

variable (S : Scales) {n : ℕ}

/-- Upstream's integer `Lz h = 2h + 1` is `L` for the half-width `h` of the blocks. -/
theorem Lz_blockRadius : Lz S.blockRadius = (S.L : ℤ) := by
  rw [Lz_nat, ← S.L_eq_two_mul_blockRadius_add_one]

/-! ### The sites at an offset from the centre of a cell -/

/-- **The fine site at the offset `x ∈ ℤ⁴` from the centre of the cell of a point `y` of
`T^{(n)}`** (Core, `def:lattices`, `def:bonds`): the site `L^n y + x` of the periodic fine lattice
(`offsetSite_apply`), upstream's `LatticePaths.ofs` at the centre of the cell.  The offset is not
bounded, so that the sites of the cells near `y` are read in the coordinates of the cell of `y`. -/
def offsetSite (hn : n ≤ S.k) (y : Site (S.cellNum n)) (x : Fin 4 → ℤ) : Site S.size :=
  LatticePaths.ofs ((S.cells n hn).centre y) x

variable (hn : n ≤ S.k)

/-- The coordinates of the site at the offset `x` are those of `L^n y + x`. -/
theorem offsetSite_apply (y : Site (S.cellNum n)) (x : Fin 4 → ℤ) (σ : Fin 4) :
    S.offsetSite hn y x σ =
      (((S.L ^ n : ℕ) * ((y σ).val : ℤ) + x σ : ℤ) : ZMod S.size) := by
  simp [offsetSite, LatticePaths.ofs, CubeGrid.centre, blockCtr, cells_side]

/-- The site at the offset `0` is the centre of the cell. -/
@[simp]
theorem offsetSite_zero (y : Site (S.cellNum n)) :
    S.offsetSite hn y 0 = (S.cells n hn).centre y :=
  LatticePaths.ofs_zero _

/-- The offsets add. -/
theorem offsetSite_add (y : Site (S.cellNum n)) (x v : Fin 4 → ℤ) :
    S.offsetSite hn y (x + v) = LatticePaths.ofs (S.offsetSite hn y x) v :=
  (LatticePaths.ofs_ofs _ _ _).symm

/-- The step `e_μ` of the offset is the step `e_μ` of the fine lattice. -/
@[simp]
theorem offsetSite_add_single (y : Site (S.cellNum n)) (x : Fin 4 → ℤ) (μ : Fin 4) :
    S.offsetSite hn y (x + Pi.single μ 1) = S.offsetSite hn y x + unit _ μ :=
  ofs1 _ _ _

/-- **The cell of the site at the offset `x` from the centre of the cell of `y`** is `y` plus the
indices of the arcs of side `L^n` of the coordinates of `x` (`CubeGrid.cubeOf_ofs_centre`). -/
theorem cubeOf_offsetSite (y : Site (S.cellNum n)) (x : Fin 4 → ℤ) :
    (S.cells n hn).cubeOf (S.offsetSite hn y x) =
      fun σ ↦ y σ + (arcIdx (S.L ^ n) (x σ) : ZMod (S.cellNum n)) :=
  (S.cells n hn).cubeOf_ofs_centre y x

/-- **Upstream's image of a point of the region is its offset site**: with the base points
`baseOf` of the levels below the point `y` of `T^{(n)}`, the image of `x ∈ ℤ⁴` on the fine lattice
is the site at the offset `x` from the centre of the cell of `y`, along `size = nn 0`. -/
theorem img_baseOf_eq_cast_offsetSite (y : Site (S.cellNum n)) (x : Fin 4 → ℤ) :
    img S.blockRadius (baseOf S.blockRadius S.mT S.k (fun σ ↦ ((y σ).val : ℤ)) n 0) 0 x =
      (S.offsetSite hn y x).cast S.size_eq_nn := by
  rw [show S.offsetSite hn y x = _ from funext (S.offsetSite_apply hn y x), Site.cast_intCast]
  funext σ
  simp [img, LatticePaths.ofs, qt, baseOf, S.Lz_blockRadius]

/-! ### The region of a bond -/

/-- **Upstream's region of a bond by the indices of the arcs**: `RelativeAverage.rg_iff_arcIdx` for
the arcs of side `L^n`. -/
theorem rg_iff_arcIdx {μ : Fin 4} {x : Fin 4 → ℤ} : Rg S.blockRadius n μ 0 x ↔
    (∀ σ, arcIdx (S.L ^ n) (x σ) = 0) ∨
      ∀ σ, arcIdx (S.L ^ n) (x σ) = (Pi.single μ 1 : Fin 4 → ℤ) σ := by
  rw [RelativeAverage.rg_iff_arcIdx, ← S.L_eq_two_mul_blockRadius_add_one]

/-- **The image of upstream's region of a bond is the set of the blocks of the bond** (Core,
`def:bonds`, `B^n(c)`): a fine site lies in `bondCells` of the bond `(μ, y)` of `T^{(n)}` iff it is
at an offset `x` from the centre of the cell of `y` with `x` in the region `Rg h n μ 0`. -/
theorem mem_bondCells_iff_exists_offsetSite {μ : Fin 4} {y : Site (S.cellNum n)}
    {z : Site S.size} : z ∈ S.bondCells hn (μ, y) ↔
      ∃ x, Rg S.blockRadius n μ 0 x ∧ S.offsetSite hn y x = z := by
  have hunit : ∀ σ, (unit (S.cellNum n) μ) σ =
      (((Pi.single μ 1 : Fin 4 → ℤ) σ : ℤ) : ZMod (S.cellNum n)) := fun σ ↦ by
    simp only [unit, Pi.single_apply]
    split_ifs <;> simp
  rw [mem_bondCells]
  constructor
  · rintro (h | h)
    · obtain ⟨x, hx, rfl⟩ := (S.cells n hn).exists_ofs_centre_eq (y := y) (z := z) (δ := 0)
        (h.trans (funext fun _ ↦
          (add_zero _).symm.trans (congrArg _ Int.cast_zero.symm)))
      exact ⟨x, S.rg_iff_arcIdx.2 (Or.inl hx), rfl⟩
    · obtain ⟨x, hx, rfl⟩ := (S.cells n hn).exists_ofs_centre_eq (y := y) (z := z)
        (δ := Pi.single μ 1)
        (h.trans (funext fun σ ↦ congrArg (y σ + ·) (hunit σ)))
      exact ⟨x, S.rg_iff_arcIdx.2 (Or.inr hx), rfl⟩
  · rintro ⟨x, hx, rfl⟩
    rw [cubeOf_offsetSite]
    refine (S.rg_iff_arcIdx.1 hx).imp (fun h ↦ ?_) fun h ↦ ?_
    · exact funext fun σ ↦ by simp [h]
    · exact funext fun σ ↦ by rw [h, Pi.add_apply, hunit]

variable {hn} {μ : Fin 4} {y : Site (S.cellNum n)}

/-- The points of upstream's region of a bond are offsets of sites of the blocks of the bond. -/
theorem offsetSite_mem_bondCells {x : Fin 4 → ℤ} (hx : Rg S.blockRadius n μ 0 x) :
    S.offsetSite hn y x ∈ S.bondCells hn (μ, y) :=
  (S.mem_bondCells_iff_exists_offsetSite hn).2 ⟨x, hx, rfl⟩

/-- The blocks of a bond contain a bond of the fine lattice: the bond from the centre of the first
end in the direction of the bond. -/
theorem centre_add_unit_mem_bondCells :
    (S.cells n hn).centre y + unit _ μ ∈ S.bondCells hn (μ, y) := by
  rw [← S.offsetSite_zero hn y, ← offsetSite_add_single, zero_add]
  exact S.offsetSite_mem_bondCells (rg_single μ)

/-- **A plaquette with its corners in upstream's region of a bond has its corners in the blocks of
the bond.** -/
theorem plaqCorners_offsetSite_subset {ν κ : Fin 4} {x : Fin 4 → ℤ}
    (h₀ : Rg S.blockRadius n μ 0 x) (h₁ : Rg S.blockRadius n μ 0 (x + Pi.single ν 1))
    (h₂ : Rg S.blockRadius n μ 0 (x + Pi.single κ 1))
    (h₃ : Rg S.blockRadius n μ 0 (x + Pi.single ν 1 + Pi.single κ 1)) :
    plaqCorners (S.offsetSite hn y x) ν κ ⊆ S.bondCells hn (μ, y) := by
  simp only [plaqCorners, Finset.insert_subset_iff, Finset.singleton_subset_iff,
    ← offsetSite_add_single]
  exact ⟨S.offsetSite_mem_bondCells h₀, S.offsetSite_mem_bondCells h₁,
    S.offsetSite_mem_bondCells h₂, S.offsetSite_mem_bondCells h₃⟩

/-! ### The hypotheses on the blocks of a bond in upstream's coordinates -/

section Hypotheses

open scoped Matrix.Norms.L2Operator

variable {N : ℕ}

variable (hn) in
/-- **The plaquettes on the blocks of a bond are at most `α L^{-2n}`** (Core,
`prop:regular-averages`, `prop:relative-average-order`: `|U(∂p) - 1| ≤ α (a_i/a_j)²` for the
plaquettes with their corners in `B^n(b)`), for a gauge field `U` of the fine lattice and a bond `b`
of `T^{(n)}`. -/
def PlaqLeOnBlocks {G : GaugeGroup N} (b : Fin 4 × Site (S.cellNum n)) (U : GField G S.size)
    (α : ℝ) : Prop :=
  ∀ x ν κ, plaqCorners x ν κ ⊆ S.bondCells hn b →
    (plaqDev U (x, ν, κ) : ℝ) * ((S.L : ℝ) ^ 2) ^ n ≤ α

variable (hn) in
/-- **A form is at most `t L^{-n}` on the bonds `𝖡^n_b` with both ends in the blocks of a bond**
(Core, `prop:relative-average-order`, `‖a_j A‖_{∞,𝖡^n_b} ≤ t` for the exponent `X = a_i A` of the
move). -/
def NormLeOnBlocks (b : Fin 4 × Site (S.cellNum n)) (X : Form1 N S.size) (t : ℝ) : Prop :=
  ∀ ν x, x ∈ S.bondCells hn b → x + unit _ ν ∈ S.bondCells hn b → (S.L : ℝ) ^ n * ‖X ν x‖ ≤ t

variable {S}

/-- **The bound of the plaquettes in the units of the Core** (`prop:regular-averages`,
`prop:relative-average-order`): `PlaqLeOnBlocks` says that the plaquettes with their corners in the
blocks of the bond deviate from `1` by at most `α (a₀/a_n)²`. -/
theorem plaqLeOnBlocks_iff {G : GaugeGroup N} {U : GField G S.size} {α : ℝ}
    {b : Fin 4 × Site (S.cellNum n)} :
    S.PlaqLeOnBlocks hn b U α ↔ ∀ x ν κ, plaqCorners x ν κ ⊆ S.bondCells hn b →
      (plaqDev U (x, ν, κ) : ℝ) ≤ α * (S.spacing 0 / S.spacing n) ^ 2 := by
  have hL : (0 : ℝ) < ((S.L : ℝ) ^ 2) ^ n := by
    have : (0 : ℝ) < S.L := by exact_mod_cast S.L_pos
    positivity
  simp only [PlaqLeOnBlocks, eq_inv_of_mul_eq_one_left (S.spacing_zero_div_sq_mul_pow n),
    ← div_eq_mul_inv, le_div_iff₀ hL]

/-- The bound of the plaquettes on the blocks as a bound on `plaquettesIn`, which has the plaquettes
`(x, ν, κ)` with `ν < κ`.  `PlaqLeOnBlocks` is on all the pairs `ν`, `κ`, among them the degenerate
ones `ν = κ`, for which `α ≥ 0` is used. -/
theorem plaqLeOnBlocks_iff_forall_mem_plaquettesIn {G : GaugeGroup N} {U : GField G S.size}
    {α : ℝ} {b : Fin 4 × Site (S.cellNum n)} (hα : 0 ≤ α) :
    S.PlaqLeOnBlocks hn b U α ↔ ∀ p ∈ plaquettesIn (S.bondCells hn b),
      (plaqDev U p : ℝ) ≤ α * (S.spacing 0 / S.spacing n) ^ 2 :=
  plaqLeOnBlocks_iff.trans ⟨fun h p hp ↦ h p.1 p.2.1 p.2.2 (mem_plaquettesIn.1 hp).2,
    fun h _ _ _ hx ↦ plaqDev_le_of_forall_mem_plaquettesIn (by positivity) h hx⟩

/-- **The bound of a form in the units of the Core** (`prop:relative-average-order`): for the
exponent `a₀ A` of the move `e^{ia₀A}`, `NormLeOnBlocks` says that `a_n ‖A‖ ≤ t` on the bonds with
both ends in the blocks of the bond. -/
theorem normLeOnBlocks_spacing_smul_iff {A : Form1 N S.size} {t : ℝ}
    {b : Fin 4 × Site (S.cellNum n)} :
    S.NormLeOnBlocks hn b ((S.spacing 0 : ℂ) • A) t ↔ ∀ ν x, x ∈ S.bondCells hn b →
      x + unit _ ν ∈ S.bondCells hn b → S.spacing n * ‖A ν x‖ ≤ t := by
  have h : (S.L : ℝ) ^ n * S.spacing 0 = S.spacing n := by
    simpa using ((div_eq_iff (S.spacing_pos 0).ne').1 (S.spacing_div_spacing n 0)).symm
  simp only [NormLeOnBlocks, Pi.smul_apply, norm_smul, Complex.norm_real,
    Real.norm_of_nonneg (S.spacing_pos 0).le, ← mul_assoc, h]

/-- A bound of the plaquettes on the blocks gives every larger one. -/
theorem PlaqLeOnBlocks.mono {G : GaugeGroup N} {U : GField G S.size} {α α' : ℝ}
    {b : Fin 4 × Site (S.cellNum n)} (hU : S.PlaqLeOnBlocks hn b U α) (hα : α ≤ α') :
    S.PlaqLeOnBlocks hn b U α' :=
  fun x ν κ hx ↦ (hU x ν κ hx).trans hα

/-- A bound of a form on the blocks gives every larger one. -/
theorem NormLeOnBlocks.mono {X : Form1 N S.size} {t t' : ℝ} {b : Fin 4 × Site (S.cellNum n)}
    (hX : S.NormLeOnBlocks hn b X t) (ht : t ≤ t') : S.NormLeOnBlocks hn b X t' :=
  fun ν x hx hx' ↦ (hX ν x hx hx').trans ht

/-- The form `0` is at most `t L^{-n}` for `t ≥ 0`. -/
theorem NormLeOnBlocks.zero {t : ℝ} (ht : 0 ≤ t) (b : Fin 4 × Site (S.cellNum n)) :
    S.NormLeOnBlocks hn b (0 : Form1 N S.size) t :=
  fun _ _ _ _ ↦ by simpa using ht

/-- A bound of a form on the blocks of a bond is nonnegative, as the blocks contain a bond of the
fine lattice. -/
theorem NormLeOnBlocks.nonneg {X : Form1 N S.size} {t : ℝ} {b : Fin 4 × Site (S.cellNum n)}
    (hX : S.NormLeOnBlocks hn b X t) : 0 ≤ t :=
  (by positivity : (0 : ℝ) ≤ _).trans
    (hX _ _ (S.centre_mem_bondCells_left hn b) S.centre_add_unit_mem_bondCells)

/-- The bound of the plaquettes of the order `n` holds at the bonds of the orders `l ≤ n` whose
blocks lie in those of the bond. -/
theorem PlaqLeOnBlocks.of_subset {G : GaugeGroup N} {U : GField G S.size} {α : ℝ}
    {b : Fin 4 × Site (S.cellNum n)} (hU : S.PlaqLeOnBlocks hn b U α) {l : ℕ} (hl : l ≤ n)
    {b' : Fin 4 × Site (S.cellNum l)}
    (hb : S.bondCells (hl.trans hn) b' ⊆ S.bondCells hn b) :
    S.PlaqLeOnBlocks (hl.trans hn) b' U α := fun x ν κ hx ↦
  (mul_le_mul_of_nonneg_left (pow_le_pow_right₀
    (one_le_pow₀ (by exact_mod_cast S.L_pos)) hl) (NNReal.coe_nonneg _)).trans
    (hU x ν κ (hx.trans hb))

/-- The bound of a form of the order `n` holds at the bonds of the orders `l ≤ n` whose blocks lie
in those of the bond. -/
theorem NormLeOnBlocks.of_subset {X : Form1 N S.size} {t : ℝ}
    {b : Fin 4 × Site (S.cellNum n)} (hX : S.NormLeOnBlocks hn b X t) {l : ℕ} (hl : l ≤ n)
    {b' : Fin 4 × Site (S.cellNum l)}
    (hb : S.bondCells (hl.trans hn) b' ⊆ S.bondCells hn b) :
    S.NormLeOnBlocks (hl.trans hn) b' X t := fun ν x hx hx' ↦
  (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by exact_mod_cast S.L_pos) hl)
    (norm_nonneg _)).trans (hX ν x (hb hx) (hb hx'))

/-- **The plaquettes on the blocks of a bond, in upstream's form**: the bound on the blocks is the
bound of the plaquettes of the configuration on upstream's lattice on the region of the bond (the
hypothesis of `prop:regular-averages` and `prop:relative-average-order` in upstream's regional
theorems). -/
theorem PlaqLeOnBlocks.plaqLeOnRegion {G : GaugeGroup N} {U : GField G S.size} {α : ℝ}
    (hU : S.PlaqLeOnBlocks hn (μ, y) U α) :
    PlaqLeOnRegion S.blockRadius S.mT S.k (fun σ ↦ ((y σ).val : ℤ)) n μ
      (U.cast S.size_eq_nn).toConfig (α * ((((2 * S.blockRadius + 1 : ℕ) : ℝ) ^ 2)⁻¹) ^ n) := by
  intro ν κ x h₀ h₁ h₂ h₃
  have hL : (0 : ℝ) < S.L := by exact_mod_cast S.L_pos
  rw [S.img_baseOf_eq_cast_offsetSite hn, GField.toConfig_cast, plaq_cast,
    ← S.L_eq_two_mul_blockRadius_add_one, inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  exact hU _ _ _ (S.plaqCorners_offsetSite_subset h₀ h₁ h₂ h₃)

/-- **A form on the blocks of a bond, in upstream's form**: the bound on the bonds of the blocks is
the bound of the form read on upstream's lattice on the region of the bond. -/
theorem NormLeOnBlocks.normLeOnRegion {X : Form1 N S.size} {t : ℝ}
    (hX : S.NormLeOnBlocks hn (μ, y) X t) :
    NormLeOnRegion S.blockRadius S.mT S.k (fun σ ↦ ((y σ).val : ℤ)) n μ
      (Form1.cast S.size_eq_nn X) (t * (((2 * S.blockRadius + 1 : ℕ) : ℝ) ^ n)⁻¹) := by
  intro ν x h₀ h₁
  have hL : (0 : ℝ) < S.L := by exact_mod_cast S.L_pos
  rw [S.img_baseOf_eq_cast_offsetSite hn, Form1.cast_apply_cast,
    ← S.L_eq_two_mul_blockRadius_add_one, ← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm]
  exact hX _ _ (S.offsetSite_mem_bondCells h₀)
    (by rw [← offsetSite_add_single]; exact S.offsetSite_mem_bondCells h₁)

end Hypotheses

end Scales

end WilsonLoop

end CoreLean
