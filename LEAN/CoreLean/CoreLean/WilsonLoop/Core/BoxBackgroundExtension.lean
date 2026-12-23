import CoreLean.WilsonLoop.Core.BoxBackground
import CoreLean.WilsonLoop.Core.BoxTests
import CoreLean.WilsonLoop.Core.CubeTestPlaquettes

/-!
# The box test and the extension on the top layer

The first case of the proof of the Core's `prop:box-background`(i) uses the box test alone.
It controls the plaquettes of an extension in `X ∖ Ω_n`.

## Main statements

* `CubeTestParams.exists_extension_of_boxTestFactor_ne_zero` extracts a defined extension
  below the cut-off, without assuming the infimum is attained.
* `plaqDev_le_two_mul_of_mem_constraintSet` bounds the top data over a tested union of cells.
* `Label.IsSmallOld.sdiff_Ω_subset_minimalSeq_Ω` places `X ∖ Ω_n` in the top domain of `X`.
* `Label.IsSmallOld.plaqSmallOn_sdiff_of_plaqTestValue_le` gives the bound `5 ε_n` there.
* `box_background` states `prop:box-background`(i). The case of a corner in `Ω_n` and the
  application of `box_general` remain open.

## Implementation notes

The Core uses `c₁₀ ≤ c₂ / 3` from the proof of `prop:box-general`. Here we apply
`prop:regular-averages`(ii) with the smaller of the test bound and the regularity constant
`a₀v ≤ c₂` of the constraint set. Both bounds apply on the top domain.

## References

Core, `def:box-background`(i), `prop:box-background`(i), `eq:old-component`,
`def:minimal-sequence`, `def:regular-fields` and `prop:regular-averages`(ii).
-/

open Finset
open scoped ENNReal

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ}

/-! ### The test of the box -/

namespace CubeTestParams

variable {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} {P : CubeTestParams C G}
  {𝔱 : TransportRule G C.toScales} {n : ℕ} {hn : n ≤ C.k} {Z Λ T : Finset (Site C.size)}

/-- **An extension passing the box test** (Core, `prop:box-background`(i)). Nonvanishing puts
the infimum strictly below `2(1 + κ) ε`, so some extension lies strictly below it too. -/
theorem exists_extension_of_boxTestFactor_ne_zero {κ ε : ℝ} (hκ : 0 < κ) (hε : 0 < ε)
    {V : GField G (C.cellNum n)} (h : P.boxTestFactor 𝔱 n hn Z Λ κ ε T V ≠ 0) :
    ∃ W ∈ GField.extensions (C.bondsMeeting n hn Λ) V, P.IsFreeDefined 𝔱 n hn Z W ∧
      C.plaqTestValue n T (P.freeMinimiser 𝔱 n hn Z W) < ENNReal.ofReal (2 * (1 + κ) * ε) := by
  have ht : ENNReal.ofReal (2 * ε) ≠ 0 := by positivity
  have hf := (softChi_div_pos_iff hκ ht ENNReal.ofReal_ne_top).1
    ((softChi_nonneg _ _).lt_of_ne' h)
  rw [show 2 * (1 + κ) * ε = (1 + κ) * (2 * ε) by ring,
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add zero_le_one hκ.le, ENNReal.ofReal_one]
  simpa only [boxTest, iInf_lt_iff, exists_prop] using hf

end CubeTestParams

/-! ### The two bounds on the fine plaquettes -/

variable {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N] {r : ℝ} {hr : G.IsLogRadius r}
  {C : CubeSystem} {n : ℕ}

/-- **The test bounds the data of the top layer** (Core, `prop:box-background`(i),
`prop:regular-averages`(ii)). For any field in the constraint set with data from a straight
extension, the fine plaquettes on `T` also satisfy the bound of `def:regular-fields`(i).
Thus the test bound `α` itself need not be smaller than `c₂`. -/
theorem plaqDev_le_two_mul_of_mem_constraintSet {e R : ℕ} {he : e ≤ C.mT}
    {D : DomainSeq C.toScales e he R} {Z T : Finset (Site C.size)} {hn : n ≤ C.k}
    {V : GField G (C.cellNum n)} {U : SupportField G Z} {hG : G.LieInput} {a α : ℝ}
    (htop : D.Ω (n + 1) = ∅) (hU : U ∈ constraintSet hr D Z hG a (cubeData C hr n hn V))
    (hT : (C.cells n hn).IsUnion T) (hΩ : T ⊆ Z ∩ D.Ω n)
    (ha : 0 ≤ a) (hc : a ≤ regAvgSmallConst G r C.L) (hα : 0 ≤ α)
    (ht : C.plaqTestValue n T U ≤ ENNReal.ofReal α)
    {p : Site (C.cellNum n) × Fin 4 × Fin 4} (hp : DomainSeq.plaqCornerSites n hn p ⊆ T) :
    (plaqDev V p : ℝ) ≤ 2 * α := by
  refine le_trans (plaqDev_le_two_mul_of_mem_fieldsWithData htop hU.2 hT hΩ
    (le_min hα ha) ((min_le_right _ _).trans hc) ?_ hp) (by gcongr; exact min_le_left _ _)
  intro x ν ρ hx
  rw [min_mul_of_nonneg _ _ (sq_nonneg _)]
  exact le_min (C.plaqDev_extend_le_of_plaqTestValue_le n (hΩ.trans inter_subset_left) hα ht _ hx)
    (plaqDev_extend_le_of_mem_regularFields D hG ha hU.1 _ hn (hx.trans hΩ))

namespace Label.IsSmallOld

variable {ℓ : Label C n} {Q : OperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}
  (hX : ℓ.IsSmallOld Q X)
include hX

/-- **The part tested by the box lies in the top domain of the minimal sequence of `X`**
(Core, `prop:box-background`(i)). By `eq:old-component` two layers of `𝗋_n` separate
`W_{n-1}^{∼8}` from the complement of `W_{n-1}^{∼10}`. Their width exceeds the depth
`20 M_c a_n` since `M ≥ L² M_c` and `R_n ≥ L ≥ 3`. -/
theorem sdiff_Ω_subset_minimalSeq_Ω {eMc M₁ : ℕ} {heMc : eMc ≤ C.mT}
    (hM₁ : M₁ ≤ C.L ^ eMc) (hM₂ : eMc ≤ C.eM₂) (hR : C.L ≤ C.R n) :
    (C.pi n ℓ.ord_le).unionSites X \ ℓ.Ω n ⊆
      (minimalSeq C.toScales eMc M₁ ((C.pi n ℓ.ord_le).unionSites X) heMc n ℓ.ord_le).Ω n := by
  have hd := distGE_oldNbhd (ℓ := ℓ) (X := X) (j := n - 1) (by have := hX.one_le; omega) 8 2
  rw [Nat.sub_add_cancel hX.one_le, ← hX.unionSites_sdiff_Ω_eq_oldNbhd,
    ← hX.unionSites_eq_oldNbhd] at hd
  refine subset_minimalSeq_Ω_of_distGE le_rfl (hd.symm.mono ?_ Subset.rfl Subset.rfl)
  have hL := C.three_le_L
  have hM : C.L ^ eMc * 3 ^ 2 ≤ C.M := by
    calc C.L ^ eMc * 3 ^ 2 ≤ C.L ^ eMc * C.L ^ 2 := by gcongr
      _ ≤ C.M := by
        rw [← pow_add]
        exact Nat.pow_le_pow_right C.L_pos (by have := C.eM₂_add_two_le; omega)
  calc minimalDepth C.toScales eMc M₁ n ≤ 20 * C.L ^ eMc * C.L ^ n :=
        minimalDepth_le_twenty_mul hM₁ n
    _ ≤ 2 * (C.L ^ eMc * 3 ^ 2 * 3 * C.L ^ n) := by
      rw [← mul_assoc, ← mul_assoc, ← mul_assoc]
      exact Nat.mul_le_mul_right _ (by omega)
    _ ≤ 2 * (C.M * C.R n * C.L ^ n) := by gcongr; omega

/-- **The extension has plaquettes at most `5 ε_n` in `X ∖ Ω_n`** (Core,
`prop:box-background`(i), first case). The box test gives `2(1 + κ) ε_n ≤ (5/2) ε_n`
on the fine plaquettes, and `prop:regular-averages`(ii) costs a factor of two. -/
theorem plaqSmallOn_sdiff_of_plaqTestValue_le {P : CubeTestParams C G}
    (hM₁ : P.M₁ ≤ C.L ^ P.eMc) (hM₂ : P.eMc ≤ C.eM₂) (hR : C.L ≤ C.R n)
    (ha : 0 ≤ P.a₀v) (hc : P.a₀v ≤ regAvgSmallConst G P.r C.L)
    {κ ε : ℝ} (hκ : κ ≤ 1 / 4) (hε : 0 ≤ ε) {𝔱 : TransportRule G C.toScales}
    {V : GField G (C.cellNum n)}
    (hV : P.IsFreeDefined 𝔱 n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X) V)
    (ht : C.plaqTestValue n ((C.pi n ℓ.ord_le).unionSites X \ ℓ.Ω n)
      (P.freeMinimiser 𝔱 n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X) V) ≤
        ENNReal.ofReal (2 * (1 + κ) * ε)) :
    C.PlaqSmallOn n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X \ ℓ.Ω n) (5 * ε) V := by
  have hT := (((C.pi n ℓ.ord_le).isUnion_unionSites X).sdiff
    (ℓ.isUnion_Ω n le_rfl)).of_dvd (C.cells_side_dvd_pi ℓ.ord_le)
  have hα : 2 * (1 + κ) * ε ≤ 5 / 2 * ε := mul_le_mul_of_nonneg_right (by linarith) hε
  refine Scales.plaqSmallOn_iff.2 fun p _ hp ↦ ?_
  rw [show 5 * ε = 2 * (5 / 2 * ε) by ring]
  exact plaqDev_le_two_mul_of_mem_constraintSet (P.freeSeq_Ω_succ ..)
    (CubeTestParams.freeMinimiser_spec hV).1.1 hT
    (subset_inter sdiff_subset (hX.sdiff_Ω_subset_minimalSeq_Ω hM₁ hM₂ hR)) ha hc
    (by positivity) (ht.trans (ENNReal.ofReal_le_ofReal hα)) hp

end Label.IsSmallOld

/-! ### The background at the fields of the operation -/

/-- **`prop:box-background`(i)** (Core, the background of the box).  Let `c₁₀` and `C₁₄` be the
numbers of `prop:box-general` (`IsBoxGeneralConstants`).  For every small and old component `X`
of a label of the order `n`, `κ_s ≤ 1/4`, `R_n ≥ L`, `ε_n > 0` with `M^{16} ε_n ≤ c₁₀` and
`M^5 R_n ε_n ≤ c₁₀`, at every field `V_n` at which `χ_{n,Λ}` and the test function `χ_n` of the
label on the cubes of `𝗌_n` in `X ∩ Ω_n^{∼4}` do not vanish: `V_n` has an extension `V^e` into `Λ_X`
with plaquettes in `X` of at most `5 ε_n`, at which `U_{n,X}` is defined with
`(a_n/a₀)² |U_{n,X}(V^e)(∂p) - 1| ≤ 2(1 + κ_s) ε_n` in `X \ Ω_n`; and the conclusion of
`prop:box-general`(i) holds with `ε = 5 ε_n`.

`Ω_n^{∼4}` is formed here with the operations of `𝗋_n`, the grid of `X`.  The parts (ii) (the
decay of the plaquettes of `U^r_0` away from `Λ_X`, with the numbers of `lem:two-minimisers`),
(iii) and (iv) are not stated here (see `box_general`). -/
theorem box_background {r : ℝ} [ConnectedSpace G.carrier]
    (hr : G.IsLogRadius r) (hG : G.LieInput) {L : ℕ}
    (K : MinimiserConstants G r L) (hK : K.IsMinimalOrbit hr hG) (eMc : ℕ)
    (hMc : K.R₂ * K.M₁ ≤ L ^ eMc) {c₉ B₈ c₁₀ C₁₄ : ℝ}
    (hc : K.IsFreeDataConstants hr hG eMc c₉ B₈)
    (hb : K.IsBoxGeneralConstants hr hG eMc c₉ B₈ c₁₀ C₁₄) :
    ∀ (C : CubeSystem), C.L = L → ∀ (heMc : eMc ≤ C.mT),
      eMc ≤ C.eM₂ → ∀ (𝔱 : TransportRule G C.toScales) (n : ℕ) (ℓ : Label C n)
      (Q : OperationParams) (X : Finset (C.pi n ℓ.ord_le).Idx), ℓ.IsSmallOld Q X →
      ∀ κ : ℝ, 0 < κ → κ ≤ 1 / 4 → C.L ≤ C.R n → ∀ εn : ℝ, 0 < εn →
      (C.M : ℝ) ^ 16 * εn ≤ c₁₀ → (C.M : ℝ) ^ 5 * C.R n * εn ≤ c₁₀ →
      ∀ V : GField G (C.cellNum n),
      let P := K.cubeTestParams hr hG C eMc heMc
      let XZ := (C.pi n ℓ.ord_le).unionSites X
      P.boxTestFactor 𝔱 n ℓ.ord_le XZ (ℓ.treatedBox Q X) κ εn (XZ \ ℓ.Ω n) V ≠ 0 →
      P.testProduct n ℓ.ord_le κ (ENNReal.ofReal εn) (XZ ∩ (C.r n ℓ.ord_le).unionSites
        (Cubes.enlargeIter 4 ((C.r n ℓ.ord_le).inner (ℓ.Ω n)))) V ≠ 0 →
      (∃ Ve ∈ GField.extensions (C.bondsMeeting n ℓ.ord_le (ℓ.treatedBox Q X)) V,
        C.PlaqSmallOn n ℓ.ord_le XZ (5 * εn) Ve ∧ P.IsFreeDefined 𝔱 n ℓ.ord_le XZ Ve ∧
        C.plaqTestValue n (XZ \ ℓ.Ω n) (P.freeMinimiser 𝔱 n ℓ.ord_le XZ Ve) ≤
          ENNReal.ofReal (2 * (1 + κ) * εn)) ∧
      P.BoxBackgroundProperty 𝔱 n ℓ.ord_le XZ (ℓ.treatedBox Q X) (c₉ * (C.M : ℝ)⁻¹ ^ 10) V
        (5 * B₈ * (C.M : ℝ) ^ 6 * εn) (C₁₄ * (C.M : ℝ) ^ 7 * εn)
        (5 * K.B₃ * B₈ * (C.M : ℝ) ^ 6 * εn) := by
  -- Choose the extension and bound its plaquettes away from Ω_n.
  have _ := @CubeTestParams.exists_extension_of_boxTestFactor_ne_zero
  have _ := @Label.IsSmallOld.plaqSmallOn_sdiff_of_plaqTestValue_le
  -- After the cube tests give the other plaquettes, transfer hb.property from Ve to V.
  have _ := @CubeTestParams.BoxBackgroundProperty.of_mem_extensions
  sorry

end CoreLean.WilsonLoop
