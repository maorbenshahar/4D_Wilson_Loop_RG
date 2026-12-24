module

public import CoreLean.WilsonLoop.Core.FieldAverageLinear
public import CoreLean.WilsonLoop.Core.RegularDataPerturbation
public import CoreLean.WilsonLoop.Core.StraightAverages

/-!
# The data of a cube at a field moved in the top layer

The minimisers of the cubes and of the free data take the data `M^i(Q^{s*}_n V)` of a field `V` of
`T^{(n)}` (`cubeData`).  If a form `A` with values in `𝔤` vanishes at the bonds of `T^{(n)}` with
no end in the last domain `Ω_n`, the data of the moved field `e^{iA} V` are the moved data
`e^{iA} V₀` of `thm:background-field`, with `V₀` the data of `V` and `A` on the layer `n`
(`Data.expMul`), at the bonds of the layers.  The minimiser for the field `e^{iA} V` is then the
one of that theorem.

## Main statements

* `CoreLean.WilsonLoop.DomainSeq.eqOnLayers_cubeData_expField`: the data of `e^{iA} V` agree on
  the layers with the moved data.
* `CoreLean.WilsonLoop.Data.EqOnLayers.axialMinimiser_eq`: data which agree on the layers in a set
  containing the collar of `Ω₁` have the same minimiser in the axial gauge.
* `CoreLean.WilsonLoop.CubeTestParams.freeMinimiser_expField`: the minimiser with free data at
  `e^{iA} V` is the minimiser for the moved data.

## Implementation notes

The data themselves differ also below the order `n`, near the ends of the moved bonds.  These
bonds of the finer lattices have an end in `Ω_n`, so they are in no layer: the complement of `Ω_n`
is a union of cells of `T^{(n)}` in which the two fields agree
(`EqOnBondsIn.eqOnBondsUpTo_cubeData`).

## References

* Core, `thm:background-field`, `def:sequence`, `def:regular-fields`(ii), `def:cube-minimiser`(ii),
  `sec:free-data`, `prop:box-denominator`.
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean.WilsonLoop

open GaugeGroup

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ}

section Data

variable {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} {D : DomainSeq S e he R}
  {W : Finset (Site S.size)} {V V' : Data G S}

/-- **The minimiser reads the data on the bonds of the layers only** (Core, `thm:minimiser`,
`def:regular-fields`(ii), `def:axial-gauge`): on a set `W` which contains the fine sites within the
distance `2 a₁` of `Ω₁`, data which agree at the bonds of the layers with both ends in `W` have the
same minimiser in the axial gauge.  No uniqueness of the minimiser is used. -/
theorem Data.EqOnLayers.axialMinimiser_eq (h : V.EqOnLayers D W V')
    (hRM : 2 * S.L ≤ R * S.L ^ e)
    (hW : ∀ x y, y ∈ D.Ω 1 → Blocks.dinf x y ≤ 2 * S.L → x ∈ W) (hr : G.IsLogRadius r)
    (hG : G.LieInput) (𝔱 : TransportRule G S) (a₀v a₁v : ℝ) :
    axialMinimiser hr D W hG 𝔱 a₀v a₁v V = axialMinimiser hr D W hG 𝔱 a₀v a₁v V' :=
  h.axialMinimiser_eq_of_containsLayerBlocks (h.isRegularData_iff hRM hW)
    (DomainSeq.HasCollar.containsLayerBlocks (D := D) hW hRM)
    fun x hx ↦ hW x x hx (by rw [Blocks.dinf_self]; exact Nat.zero_le _)

end Data

variable {C : CubeSystem} {n : ℕ} {hn : n ≤ C.k} {hG : G.LieInput}
  {A : Fin 4 × Site (C.cellNum n) → LieSpace hG}

/-- **The data of a field moved in the top layer are the moved data** (Core,
`prop:box-denominator`, "The exponent": the data "differ by `e^{iB}`" on these bonds "and agree
elsewhere"; `thm:background-field`): for a sequence of domains with `Ω_{n+1} = ∅`, and a form `A`
on `T^{(n)}` which vanishes at the bonds with no end in `Ω_n`, the data `M^i(Q^{s*}_n(e^{iA} V))`
agree at the bonds of the layers with `e^{iA} V₀`, `V₀` the data of `V`. -/
theorem DomainSeq.eqOnLayers_cubeData_expField {e : ℕ} {he : e ≤ C.mT} {R : ℕ}
    (D : DomainSeq C.toScales e he R) (hr : G.IsLogRadius r) (hD : D.Ω (n + 1) = ∅)
    (hA : ∀ b ∉ C.bondsMeeting n hn (D.Ω n), A b = 0) (V : GField G (C.cellNum n))
    (W : Finset (Site C.size)) :
    (cubeData C hr n hn (expField hG V A)).EqOnLayers D W
      ((cubeData C hr n hn V).expMul hG (Pi.single n A)) where
  layer j hj b hb _ _ := by
    obtain hjn | rfl | hnj := lt_trichotomy j n
    · rw [Data.expMul_apply, Pi.single_eq_of_ne hjn.ne, Pi.zero_apply, LieSpace.expChart_zero,
        one_mul]
      have hV : EqOnBondsIn (n := C.cellNum n) ((C.cells n hn).pointsIn (D.Ω n)ᶜ)
          (expField hG V A) V := fun c hc ↦ by
        obtain ⟨h₁, h₂⟩ := mem_bondsIn.1 hc
        rw [expField_apply, hA _ fun h ↦ (Scales.mem_bondsMeeting.1 h).elim
          (mem_compl.1 (CubeGrid.mem_pointsIn.1 h₁)) (mem_compl.1 (CubeGrid.mem_pointsIn.1 h₂)),
          LieSpace.expChart_zero, one_mul]
      obtain ⟨-, h₁, h₂⟩ := D.mem_layerBonds.1 hb
      have hsub := D.Ω_anti (show j + 1 ≤ n from hjn)
      exact (hV.eqOnBondsUpTo_cubeData hr (D.isUnion_cells hn).compl).eqOnBondsIn hj hjn.le b
        (mem_bondsIn.2 ⟨CubeGrid.mem_pointsIn.2 (mem_compl.2 fun h ↦ h₁ (hsub h)),
          CubeGrid.mem_pointsIn.2 (mem_compl.2 fun h ↦ h₂ (hsub h))⟩)
    · rw [Data.expMul_apply, Pi.single_eq_same, cubeData_self, cubeData_self, expField_apply]
    · exact absurd hb (D.notMem_layerBonds_of_lt hD hj hnj b)

/-- **The minimiser with free data at a field moved in the top layer** (Core,
`prop:box-denominator`, "The exponent", `sec:free-data`): for a form `A` which vanishes at the
bonds of `T^{(n)}` with no end in the last domain of the minimal sequence of `Z`, the minimiser
`U_{n,Z}(e^{iA} V)` is the minimiser for the moved data `e^{iA} V₀` of `thm:background-field`, `V₀`
the data of `V`. -/
theorem CubeTestParams.freeMinimiser_expField (P : CubeTestParams C G)
    (𝔱 : TransportRule G C.toScales) {Z : Finset (Site C.size)}
    (hRM : 2 * C.L ≤ 27 * C.L ^ P.eMc)
    (hZ : ∀ x y, y ∈ (P.freeSeq n hn Z).Ω 1 → Blocks.dinf x y ≤ 2 * C.L → x ∈ Z)
    (hA : ∀ b ∉ C.bondsMeeting n hn ((P.freeSeq n hn Z).Ω n), A b = 0)
    (V : GField G (C.cellNum n)) :
    P.freeMinimiser 𝔱 n hn Z (expField hG V A) =
      axialMinimiser P.hr (P.freeSeq n hn Z) Z P.hG 𝔱 P.a₀v P.a₁v
        ((cubeData C P.hr n hn V).expMul hG (Pi.single n A)) :=
  ((P.freeSeq n hn Z).eqOnLayers_cubeData_expField P.hr (P.freeSeq_Ω_succ n hn Z) hA V
    Z).axialMinimiser_eq hRM hZ P.hr P.hG 𝔱 P.a₀v P.a₁v

end CoreLean.WilsonLoop
