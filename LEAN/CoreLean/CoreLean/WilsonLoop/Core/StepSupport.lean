import CoreLean.WilsonLoop.Core.Density
import CoreLean.WilsonLoop.Core.SupportEnlarge

/-!
# The support `W⁺` of a label and of a step — `def:density`(i), `lem:step-term`

The Core (`Continuum Limit Drafts/BALABAN_CORE.tex`) applies `thm:step-identity` to a term of `ϱ_n`
with a support `W(Ω_{n+1})` of the sequence of each region `Ω_{n+1}` of the step.  In the proof of
`lem:step-term` it is the support `W⁺ = Ω₁^{∼2}` of the label (`def:density`(i)), on which the data
are regular by `prop:history-regular`(i) and "which contains `Ω^∼_{n+1}` and `Λ_n`".

## Main definitions

* `Label.supportOfLayers`: `Ω₁^{∼k}`, `k ≥ 1`, as a support of the sequence of the label.

## Main statements

* `Label.Λ_subset_supportPlus`, `Label.unionSites_enlarge_subset_supportPlus`: `Λ_n ⊆ W⁺` and
  `Ω^∼_{n+1} ⊆ W⁺` for every label.
* `Label.exists_support_toDomainSeq_eq_supportPlus`, `Label.exists_support_stepSeq_eq_supportPlus`:
  `W⁺` is a support of the sequence of the label and of the sequence of a step.

## References

* Core, `lem:step-term` and its proof, `thm:step-identity`, `def:support`, `def:density`(i),
  `def:label`, `eq:layer-condition`, `eq:block-size`.
-/

open Finset

noncomputable section

namespace CoreLean

namespace WilsonLoop

open Cubes CubeGrid

variable {N : ℕ} {C : CubeSystem} {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N]

/-! ### The numbers of a density -/

namespace DensityConstants

variable (c : DensityConstants C G)

/-- `M₁ ≤ M_c` for the numbers of a density, as powers of `L` (Core, `eq:layer-condition`): the
exponent form of `DensityConstants.M₁_le`. -/
theorem eM₁_le_eMc : c.minimiser.eM₁ ≤ c.eMc :=
  (Nat.pow_le_pow_iff_right c.minimiser.one_lt_L).1 c.M₁_le

variable {c} in
/-- `M₁ ≤ L^{m_𝕋 + k}` for the numbers of a density: `M₁ ≤ M_c ≤ L^{m_𝕋}`. -/
theorem eM₁_le : c.minimiser.eM₁ ≤ C.mT + C.k :=
  c.eM₁_le_eMc.trans (c.heMc.trans (Nat.le_add_right _ _))

/-- `R₂ M₁ a₁ ≤ M a₁` for the numbers of a density, in units of `a₀`: the width of the collar of a
support (Core, `def:support`) is at most the side of a cube of `π₁`, since
`R₂ M₁ a₁ = L R₂ M₁ a₀ ≤ M_c a₀` and `M_c ≤ L^{-2} M` (Core, `eq:layer-condition`,
`eq:block-size`). -/
theorem R₂_mul_pow_eM₁_mul_L_le :
    c.minimiser.R₂ * C.L ^ c.minimiser.eM₁ * C.L ≤ C.L ^ (C.eM + 1) :=
  calc c.minimiser.R₂ * C.L ^ c.minimiser.eM₁ * C.L
      = C.L * c.minimiser.R₂ * c.minimiser.M₁ := by rw [MinimiserConstants.M₁_def]; ring
    _ ≤ C.L ^ c.eMc := c.L_mul_R₂_mul_M₁_le
    _ ≤ C.L ^ (C.eM + 1) :=
        Nat.pow_le_pow_right C.L_pos (by have := c.eMc_add_two_le; omega)

end DensityConstants

namespace Label

variable {n : ℕ}

/-! ### The support `W⁺` and the regions of a label -/

/-- **`Λ_n ⊆ W⁺`** (Core, the proof of `lem:step-term`: "the support `W⁺`, which contains
`Ω^∼_{n+1}` and `Λ_n`"): `Λ_n ⊆ Ω_n ⊆ Ω₁ ⊆ W ⊆ W⁺` at the orders `n ≥ 1`, and `W⁺ = 𝕋` at the
order `0`. -/
theorem Λ_subset_supportPlus (ℓ : Label C n) : ℓ.Λ n ⊆ ℓ.supportPlus := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [ℓ.supportPlus_of_ord_eq_zero rfl]
    exact subset_univ _
  exact (ℓ.Λ_subset_Ω_one hn).trans <|
    (ℓ.Ω_one_subset_support (by omega)).trans ℓ.support_subset_supportPlus

/-- **`Ω^∼_{n+1} ⊆ W⁺`** for every region `Ω_{n+1}` of a step (Core, the proof of
`lem:step-term`): `Ω^∼_{n+1} ⊆ Λ_n` (`unionSites_enlarge_newΩ_subset_Λ`) and
`Λ_subset_supportPlus`. -/
theorem unionSites_enlarge_subset_supportPlus (ℓ : Label C n) {hk : n < C.k}
    (Ω : ℓ.newRegions hk) :
    (C.r (n + 1) hk).unionSites (Cubes.enlarge (Ω : Finset (C.r (n + 1) hk).Idx)) ⊆
      ℓ.supportPlus := by
  obtain ⟨P, -, Q, -, hPQ⟩ := mem_newRegions.1 Ω.2
  rw [← hPQ]
  exact (ℓ.unionSites_enlarge_newΩ_subset_Λ hk).trans ℓ.Λ_subset_supportPlus

/-! ### The supports of the sequences of a label and of a step -/

variable (c : DensityConstants C G) {hk : n < C.k}

/-- **`Ω₁^{∼k}`, `k ≥ 1`, is a support of the sequence of a label** of an order `n ≥ 1`, for the
numbers of a density (Core, `def:support`, by the argument of `def:label` for `W = Ω₁^∼`):
`DomainSeq.Support.ofEnlargeIter` for the grid `π₁`.  A union of cubes of `π₁` is one of cubes of
`π^{M₁}_0` (`DensityConstants.eM₁_le_eMc`, `DensityConstants.eMc_add_two_le`), and one layer is as
wide as the collar (`DensityConstants.R₂_mul_pow_eM₁_mul_L_le`).  `W` is the case `k = 1` and `W⁺`
the case `k = 2`.  For a sequence whose first domain lies in `Ω₁`, such as that of a step, use
`DomainSeq.Support.ofΩOneSubset`. -/
def supportOfLayers (ℓ : Label C n) (hn : 1 ≤ n) {k : ℕ} (hk : 1 ≤ k) :
    ℓ.toDomainSeq.Support c.minimiser.eM₁ c.eM₁_le c.minimiser.R₂ :=
  .ofEnlargeIter (C.pi 1 (hn.trans ℓ.ord_le))
    (Scales.grid_side_dvd _ _ (by have := c.eM₁_le_eMc; have := c.eMc_add_two_le; omega))
    (ℓ.isUnion_Ω 1 hn).unionSites_inner.superset k
    (c.R₂_mul_pow_eM₁_mul_L_le.trans (Nat.le_mul_of_pos_right _ hk))

@[simp]
theorem supportOfLayers_sites (ℓ : Label C n) (hn : 1 ≤ n) {k : ℕ} (hk : 1 ≤ k) :
    (ℓ.supportOfLayers c hn hk).sites = (C.pi 1 (hn.trans ℓ.ord_le)).unionSites
      (Cubes.enlargeIter k ((C.pi 1 (hn.trans ℓ.ord_le)).inner (ℓ.Ω 1))) :=
  rfl

/-- **`W⁺` is a support of the sequence of the label** (Core, `def:density`(i), "which is a support
of the sequence of the label as well"), for the numbers of a density: at the order `0`, `W⁺ = 𝕋`;
at the orders `n ≥ 1`, `W⁺ = Ω₁^{∼2}` (`Label.supportOfLayers`).  The Core takes on it the minimal
configuration on `W⁺` of `def:density`(i); here the supports of the sequences of a step at the
orders `n ≥ 1` come from it (`Label.exists_support_stepSeq_eq_supportPlus_of_one_le`). -/
theorem exists_support_toDomainSeq_eq_supportPlus (ℓ : Label C n) :
    ∃ W : ℓ.toDomainSeq.Support c.minimiser.eM₁ c.eM₁_le c.minimiser.R₂,
      W.sites = ℓ.supportPlus := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨DomainSeq.Support.univ _ _ _ _, (ℓ.supportPlus_of_ord_eq_zero rfl).symm⟩
  · exact ⟨ℓ.supportOfLayers c hn one_le_two, (ℓ.supportPlus_of_one_le hn).symm⟩

/-- **`W⁺` is a support of the sequence of a step at the orders `n ≥ 1`** (Core, `def:support`,
`def:density`(i); the proof of `lem:step-term` takes the backgrounds and the regularity "on the
support `W⁺`"), for the numbers of a density: `W⁺` is a support of the sequence of the label
(`Label.exists_support_toDomainSeq_eq_supportPlus`), and the step keeps the domain `Ω₁` of the label
(`Label.stepSeq_Ω_of_ne`). -/
theorem exists_support_stepSeq_eq_supportPlus_of_one_le (ℓ : Label C n) (hn : 1 ≤ n)
    (hLR : 27 < 8 * C.L * C.R (n + 1)) (Ω : ℓ.newRegions hk) :
    ∃ W : (ℓ.stepSeq hLR Ω).Support c.minimiser.eM₁ c.eM₁_le c.minimiser.R₂,
      W.sites = ℓ.supportPlus :=
  let ⟨W, hW⟩ := ℓ.exists_support_toDomainSeq_eq_supportPlus c
  ⟨W.ofΩOneSubset (Label.stepSeq_Ω_of_ne Ω (by omega)).subset, hW⟩

/-- **`W⁺` is a support of the sequence of a step**, for the numbers of a density: at the order
`0`, `W⁺ = 𝕋` (`DomainSeq.Support.univ`); at the orders `n ≥ 1`,
`Label.exists_support_stepSeq_eq_supportPlus_of_one_le`. -/
theorem exists_support_stepSeq_eq_supportPlus (ℓ : Label C n)
    (hLR : 27 < 8 * C.L * C.R (n + 1)) (Ω : ℓ.newRegions hk) :
    ∃ W : (ℓ.stepSeq hLR Ω).Support c.minimiser.eM₁ c.eM₁_le c.minimiser.R₂,
      W.sites = ℓ.supportPlus := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨DomainSeq.Support.univ _ _ _ _, (ℓ.supportPlus_of_ord_eq_zero rfl).symm⟩
  · exact ℓ.exists_support_stepSeq_eq_supportPlus_of_one_le c hn hLR Ω

end Label

end WilsonLoop

end CoreLean
