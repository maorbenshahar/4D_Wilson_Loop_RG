import CoreLean.MomentumTorus
import CoreLean.WilsonLoop.Core.MinimalSequence
import CoreLean.WilsonLoop.Core.PolarisationFourier

/-!
# The average `Q_i = Q_i(id)` of the `1`-forms at the trivial background

Supplement `S-lem:level-lift`(iii) reads the derivative of the lift `B_i` of a field of `T^{(k)}` to
the level `i` as `a_i Q_i H_k` up to a gradient, with the linear average `Q_i = Q_i(id)` of the
`1`-forms of the fine lattice `T^{(0)}` at the trivial background (Core `def:operators`(i),
`prop:momentum-space`(i)): the mean over the block `B^i(y)` of the means along the straight paths
of `L^i` bonds.  Upstream defines it on the tori `(ℤ/nK)^4 → (ℤ/K)^4`, `n = 2r + 1`, for one
complex component (`MomentumTorus.Qop`), with its symbols (`MomentumTorus.average_symbols`,
Core `eq:average-symbols`).  This file puts it on the lattices `T^{(i)}` of the scales of a torus,
with values in any real vector space, and connects it to upstream's.

## Main definitions

* `CoreLean.WilsonLoop.Scales.levelAverage E S i`: `Q_i` from the `1`-forms of `T^{(0)}` with
  values in `E` to those of `T^{(i)}`, a real linear map.

## Main statements

* `Scales.levelAverage_complex_apply`: for `E = ℂ` it is upstream's `MomentumTorus.Qop` with
  `2r + 1 = L^i` and `K = |T^{(i)}|^{1/4}`, read through the identification of `(ℤ/(2r + 1)K)^4`
  with the fine lattice.
* `Scales.comp_levelAverage`: `Q_i` acts on each component alike, `φ ∘ Q_i A = Q_i (φ ∘ A)` for a
  real linear `φ`.
* `Scales.bondTransform_levelAverage`: **`eq:average-symbols`** for `Q_i`, read on the transforms
  `bondTransform`: `(Q_i A)ˇ_μ(q) = Σ_m u_i v_{i,μ} n⁻⁴ Â_μ(q̃ + Km)` over the aliases.

## Implementation notes

* **The block.**  The block of `y ∈ T^{(i)}` is the cube of side `L^i` centred at `L^i y` in the
  fine lattice, as upstream's `MomentumTorus.emb` and `MomentumTorus.castw` describe it; its size
  `2r + 1` with `r = Blocks.half L i` is `L^i` (`Blocks.two_half_add_one`).
* **The units.**  The definition is upstream's, which takes the averages of the forms with the
  spacing of the fine lattice; the factor `a_i` of `S-lem:level-lift`(iii) is applied by its
  users.
* **The closed form.**  In the source, `Q_i(U)` is the linear part of the average `M^i` at the
  background `U` (Core `def:relative-average-order`, `eq:composite-linear-part`), and the block
  and path mean above is a result about it at `U = 1` (Core `prop:momentum-space`(i)).  Here
  `Q_i = Q_i(id)` is defined by that closed form, upstream's `MomentumTorus.Qop`.  Its
  identification with the linear part of `M^i` (`fieldAverage`) at the trivial field, the
  derivative of `fieldAverage` at `1`, is not proved yet.

## References

* Supplement `S-lem:level-lift`(iii).
* Core `def:operators`(i), `prop:momentum-space`(i), `eq:average-symbols`.
-/

open Finset

noncomputable section

namespace CoreLean.WilsonLoop

namespace Scales

variable (S : Scales) {i : ℕ}

/-- The fine lattice is upstream's `(ℤ/(2r + 1)K)^4` for `2r + 1 = L^i`, `K = |T^{(i)}|^{1/4}`. -/
theorem nn_half_cellNum (hi : i ≤ S.mT + S.k) :
    MomentumTorus.NN (Blocks.half S.L i) (S.cellNum i) = S.size := by
  rw [MomentumTorus.NN, Blocks.two_half_add_one S.odd_L, S.L_pow_mul_cellNum hi]

variable (E : Type*) [AddCommGroup E] [Module ℝ E]

/-- **The average `Q_i = Q_i(id)` of the `1`-forms**, by its closed form (Core
`prop:momentum-space`(i); Core `def:operators`(i); Supplement `S-lem:level-lift`(iii)): for a
`1`-form `A` of the fine lattice with values in `E`, `(Q_i A)(μ, y)` is the mean over the block
`B^i(y)` of side `n = 2r + 1 = L^i` of the means `n⁻¹ Σ_{t < n} A(μ, x + t e_μ)` along the
straight paths of `n` bonds in the direction `μ` (upstream's `MomentumTorus.Qop`, for every `E`).
The source defines `Q_i(id)` as the linear part of `M^i` at the trivial field (Core
`def:relative-average-order`); that this closed form is it is not proved yet (see the module
notes). -/
def levelAverage (i : ℕ) (hi : i ≤ S.mT + S.k) :
    (Fin 4 × Site S.size → E) →ₗ[ℝ] (Fin 4 × Site (S.cellNum i) → E) where
  toFun A b := ((((2 * Blocks.half S.L i + 1 : ℕ) : ℝ) ^ 4)⁻¹ : ℝ) •
    ∑ w ∈ MomentumSymbols.box (Blocks.half S.L i), (((2 * Blocks.half S.L i + 1 : ℕ) : ℝ)⁻¹ : ℝ) •
      ∑ t ∈ range (2 * Blocks.half S.L i + 1),
        A (b.1, Site.cast (S.nn_half_cellNum hi)
          (MomentumTorus.emb (Blocks.half S.L i) (S.cellNum i) b.2 +
            MomentumTorus.castw (Blocks.half S.L i) (S.cellNum i) w + Pi.single b.1 (t : ZMod _)))
  map_add' A A' := by
    funext b
    simp only [Pi.add_apply, sum_add_distrib, smul_add]
  map_smul' c A := by
    funext b
    simp only [Pi.smul_apply, smul_sum, RingHom.id_apply]
    simp only [smul_comm c]

variable {S E}

/-- `Q_i` at a bond `(μ, y)` of `T^{(i)}`. -/
theorem levelAverage_apply (hi : i ≤ S.mT + S.k) (A : Fin 4 × Site S.size → E)
    (b : Fin 4 × Site (S.cellNum i)) :
    S.levelAverage E i hi A b = ((((2 * Blocks.half S.L i + 1 : ℕ) : ℝ) ^ 4)⁻¹ : ℝ) •
      ∑ w ∈ MomentumSymbols.box (Blocks.half S.L i), (((2 * Blocks.half S.L i + 1 : ℕ) : ℝ)⁻¹ : ℝ) •
        ∑ t ∈ range (2 * Blocks.half S.L i + 1),
          A (b.1, Site.cast (S.nn_half_cellNum hi)
            (MomentumTorus.emb (Blocks.half S.L i) (S.cellNum i) b.2 +
              MomentumTorus.castw (Blocks.half S.L i) (S.cellNum i) w +
                Pi.single b.1 (t : ZMod _))) :=
  rfl

/-- **`Q_i` acts on each component alike**: `φ ∘ Q_i A = Q_i (φ ∘ A)` for a real linear map `φ`
(Supplement, before `S-lem:alias-summability`: "they act on each component of a form in a basis
of `𝔤` alike"). -/
theorem comp_levelAverage {F : Type*} [AddCommGroup F] [Module ℝ F] (φ : E →ₗ[ℝ] F)
    (hi : i ≤ S.mT + S.k) (A : Fin 4 × Site S.size → E) :
    φ ∘ S.levelAverage E i hi A = S.levelAverage F i hi (φ ∘ A) := by
  funext b
  simp only [Function.comp_apply, levelAverage_apply, map_smul, map_sum]

/-- **For one complex component `Q_i` is upstream's `MomentumTorus.Qop`**, with `2r + 1 = L^i`
and `K = |T^{(i)}|^{1/4}`, on the `1`-form `A` read on `(ℤ/(2r + 1)K)^4`. -/
theorem levelAverage_complex_apply (hi : i ≤ S.mT + S.k) (A : Fin 4 × Site S.size → ℂ)
    (b : Fin 4 × Site (S.cellNum i)) :
    S.levelAverage ℂ i hi A b = MomentumTorus.Qop (Blocks.half S.L i) (S.cellNum i)
      (fun ν z ↦ A (ν, Site.cast (S.nn_half_cellNum hi) z)) b.1 b.2 := by
  simp only [levelAverage_apply, MomentumTorus.Qop, Complex.real_smul, smul_sum]
  push_cast
  simp only [mul_sum]

/-- **`eq:average-symbols` for `Q_i`** (Core `prop:momentum-space`(i), upstream's
`MomentumTorus.average_symbols`), read on the transforms of the fields of `T^{(i)}`
(`bondTransform`): with `n = 2r + 1 = L^i` and `K = |T^{(i)}|^{1/4}`,
`(Q_i A)ˇ_μ(q) = Σ_{m ∈ box r} u_i(p + 2πm) v_{i,μ}(p + 2πm) n⁻⁴ Â_μ(q̃ + Km)`, `p = 2πq̃/K`, with
the transform `Â_μ` of `A_μ` on `(ℤ/nK)^4`. -/
theorem bondTransform_levelAverage (hi : i ≤ S.mT + S.k) (A : Fin 4 × Site S.size → ℂ)
    (q : Site (S.cellNum i)) (μ : Fin 4) :
    bondTransform (S.levelAverage ℂ i hi A) q μ =
      ∑ m : MomentumSymbols.box (Blocks.half S.L i),
        (MomentumSymbols.uk (2 * Blocks.half S.L i + 1)
            (MomentumSymbols.shift (MomentumTorus.pk (S.cellNum i) q) m) : ℂ) *
          MomentumSymbols.vs (2 * Blocks.half S.L i + 1)
            (MomentumSymbols.shift (MomentumTorus.pk (S.cellNum i) q) m μ) *
          ((((2 * Blocks.half S.L i + 1 : ℕ) : ℂ) ^ 4)⁻¹ *
            TorusFourier.hat (fun z ↦ A (μ, Site.cast (S.nn_half_cellNum hi) z))
              (MomentumTorus.Phi (Blocks.half S.L i) (S.cellNum i) q m)) := by
  rw [← (MomentumTorus.average_symbols _ _ 0 (fun ν z ↦ A (ν, Site.cast (S.nn_half_cellNum hi) z))
    q μ).2, bondTransform]
  congr 1
  funext y
  exact S.levelAverage_complex_apply hi A (μ, y)

end Scales

end CoreLean.WilsonLoop
