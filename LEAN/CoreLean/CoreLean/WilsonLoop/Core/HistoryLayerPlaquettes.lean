module

public import CoreLean.WilsonLoop.Core.HistoryRegular
public import CoreLean.WilsonLoop.Core.LabelBackground

/-!
# The plaquettes of the background of data with a history — `prop:history-regular`(ii)

The Core (`Continuum Limit Drafts/BALABAN_CORE.tex`, `prop:history-regular`(ii)) bounds the minimal
configuration `U` for data with a history layer by layer.  For a gauge field `U` on the bonds of
`W⁺` it takes the supremum `A_j(U)` of `(a_j/a_0)² |U(∂p) - 1|` over the plaquettes `p` of `W⁺` for
which `j` is the lowest index of a layer of the label which contains one of their corners.  This
file states a bound of `A_j(U)`, `j ≤ m`, as a named property of the tests, as
`HistoryNumbers.HistoryRegular` does for the part (i).

## Main definitions

* `CoreLean.WilsonLoop.HistoryNumbers.HistoryLayerPlaquettes`: `A_j(U) ≤ β_j` for `j ≤ m`, for the
  background `U` of every label of an order `m ≥ 1` at data with a history at which the test
  function of the label does not vanish; `HistoryLayerPlaquettes.mono`: with larger numbers.

## Implementation notes

* The background is `Label.backgroundField`: at the orders `m ≥ 1` the axial minimiser on `W⁺`,
  under the hypotheses of `thm:minimiser` (`Label.background_eq_axialMinimiser`).  Its values off
  `W⁺` are not read, the corners of `p` lying in `W⁺`.
* The index of the layer which contains a site `z` is `DomSeq.sc z`
  (`DomainSeq.cubeOf_mem_layer_iff`), and `a_j/a_0 = L^j`.
* The bound is asked at each plaquette, which says the same as for the supremum of a finite set.

## References

* Core, `prop:history-regular`(ii), `eq:layer-plaquettes-all`, `eq:background-layers`.
-/

@[expose] public section

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem}

/-- **The plaquettes of the background of data with a history in the layers** (Core,
`prop:history-regular`(ii)), with numbers `β_j`: for every label `ℓ` of an order `m ≥ 1` and all
its data `V` with a history at which `χ_m(Ω_m)` does not vanish
(`HistoryNumbers.ForallHistories`), the minimal configuration `U` for
`V` on `W⁺` in the axial gauge (`Label.backgroundField`) satisfies `A_j(U) ≤ β_j` for `j ≤ m`:
`(a_j/a_0)² |U(∂p) - 1| ≤ β_j` for every plaquette `p` of `W⁺` for which `j` is the lowest index of
a layer of the label which contains one of its corners.

The last sentence of the proposition (a label whose last formation is an operation, with only some
factors of `χ_m` nonvanishing) is not included, as in `HistoryRegular`. -/
def HistoryNumbers.HistoryLayerPlaquettes (H : HistoryNumbers C G) (β : ℕ → ℝ) : Prop :=
  H.ForallHistories fun m ℓ V ↦
    ∀ j ≤ m, ∀ (x : Site C.size) (μ ν : Fin 4), μ ≠ ν → plaqCorners x μ ν ⊆ ℓ.supportPlus →
      (∀ z ∈ plaqCorners x μ ν, j ≤ ℓ.toDomainSeq.toDomSeq.sc z) →
      (∃ z ∈ plaqCorners x μ ν, ℓ.toDomainSeq.toDomSeq.sc z = j) →
        ((C.L : ℝ) ^ j) ^ 2 * plaqDev (ℓ.backgroundField H.cubeTest H.𝔱 V) (x, μ, ν) ≤ β j

/-- The bound of the plaquettes of the background holds with larger numbers, asked at the layers
`j ≤ k` only. -/
theorem HistoryNumbers.HistoryLayerPlaquettes.mono {H : HistoryNumbers C G} {β β' : ℕ → ℝ}
    (h : H.HistoryLayerPlaquettes β) (hβ : ∀ j ≤ C.k, β j ≤ β' j) :
    H.HistoryLayerPlaquettes β' :=
  fun _ ℓ F V hm hV hχ j hj x μ ν hμν hW hj' hj'' ↦
    (h ℓ F V hm hV hχ j hj x μ ν hμν hW hj' hj'').trans (hβ j (hj.trans ℓ.ord_le))

end WilsonLoop

end CoreLean
