module

public import CoreLean.WilsonLoop.Core.BoxChartCritical
public import CoreLean.WilsonLoop.Core.BoxWeightLocality
public import CoreLean.WilsonLoop.Core.CubeDataExpField
public import CoreLean.WilsonLoop.Core.MinimalSequenceDepth

/-!
# The data of the minimiser of the box in its chart

In the chart of Core `prop:box-denominator` the field `e^{iB} V^r_Λ` differs from the background
`V^r_Λ` on bonds with an end in the box `Λ_X`, which lies in the last domain of the minimal
sequence of `X`.  The minimiser `U_{n,X}(e^{iB} V^r_Λ)` is therefore the minimiser of
`thm:background-field` for the data `e^{iB} V₀`, `V₀` the data of the background and `B` on the
last layer.

## Main statements

* `CoreLean.WilsonLoop.Label.IsSmallOld.treatedBoxBonds_subset_bondsWithin_Ω`: the bonds with an
  end in `Λ_X` have both ends in `Ω_n(X)`.
* `CoreLean.WilsonLoop.Label.eqOnLayers_cubeData_boxChartField`: the data of the field of the
  chart are `e^{iB} V₀` at the bonds of the layers.
* `CoreLean.WilsonLoop.Label.freeMinimiser_boxChartField`: the minimiser in the chart is the
  minimiser for the data `e^{iB} V₀`.

## Implementation notes

No condition on the numbers of `thm:minimiser` is needed beyond its setting: `Λ_X` is at the
distance `10 M R_n a_n` from the complement of `X`, and the depth of `Ω_n(X)` is at most
`20 M_c a_n` with `L² M_c ≤ M`.

## References

* Core, `prop:box-denominator` ("The exponent"), `thm:background-field`, `def:minimal-sequence`,
  `lem:reduced-regions`, `sec:free-data`.
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean.WilsonLoop.Label

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] {n : ℕ} {C : CubeSystem}
  {ℓ : Label C n}

omit [CompactSpace G.carrier] in
/-- **The free bonds have both ends in the last domain of the minimal sequence** (Core,
`prop:box-denominator`, "The exponent": these bonds "have both ends in the top layer of the minimal
sequence of `X` of the order `n`", since `Λ_X` is at the distance `10 M R_n a_n` from the
complement of `X`): both ends of a bond of `T^{(n)}` with an end in `Λ_X` lie in `Ω_n(X)`. -/
theorem IsSmallOld.treatedBoxBonds_subset_bondsWithin_Ω {P : ROperationParams}
    {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : ℓ.IsSmallOld P.toOperationParams X)
    (Q : CubeTestParams C G) (hMc : Q.eMc ≤ C.eM₂) (hM₁ : Q.M₁ ≤ C.L ^ Q.eMc) :
    ℓ.treatedBoxBonds P X ⊆ C.bondsWithin n ℓ.ord_le
      ((Q.freeSeq n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)).Ω n) := by
  have hdepth : minimalDepth C.toScales Q.eMc Q.M₁ n + C.L ^ n ≤
      10 * (C.M * C.R n * C.L ^ n) := by
    have h₁ : 9 * C.L ^ Q.eMc ≤ C.M := calc
      _ ≤ C.L ^ 2 * C.L ^ Q.eMc := Nat.mul_le_mul_right _ (by nlinarith [C.three_le_L])
      _ = C.L ^ (Q.eMc + 2) := by ring
      _ ≤ C.M := Nat.pow_le_pow_right C.L_pos ((Nat.add_le_add_right hMc 2).trans C.eM₂_add_two_le)
    have h₂ : C.M ≤ C.M * C.R n := Nat.le_mul_of_pos_right _ (pow_pos C.L_pos _)
    have h₃ := pow_pos C.L_pos Q.eMc
    refine (Nat.add_le_add_right (minimalDepth_le_twenty_mul hM₁ n) _).trans ?_
    rw [← Nat.succ_mul, ← mul_assoc]
    exact Nat.mul_le_mul_right _ (by omega)
  have hd := (hX.distGE_treatedBox_compl.mono hdepth Subset.rfl Subset.rfl).symm
  exact Scales.bondsMeeting_subset_bondsWithin ℓ.ord_le
    (subset_minimalSeq_Ω_of_distGE le_rfl (hd.mono (Nat.le_add_right _ _) Subset.rfl Subset.rfl))
    (DistGE.compl_of_forall_distGE_mem (fun w hw ↦
      subset_minimalSeq_Ω_of_distGE le_rfl hw (mem_singleton_self w)) hd).symm le_rfl

variable [NeZero N] {r : ℝ} {L : ℕ} {K : MinimiserConstants G r L} {hr : G.IsLogRadius r}
  {hG : G.LieInput} {eMc : ℕ} {P : ROperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}
  {𝔫 : StageNumbers C G} {R : SignedPerm (Fin 4)} {s : ℝ} {V : GField G (C.cellNum n)}
  (hS : 𝔫.toHistoryTests.MinimiserSetting K hr hG eMc) (hX : ℓ.IsSmallOld P.toOperationParams X)
  (hV : 𝔫.cubeTest.HasBoxBackground 𝔫.𝔱 n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
    (ℓ.treatedBox P.toOperationParams X) s (LatticeSymm.ofSignedPerm R) V)
include hS hX

/-- A form on the free bonds, continued by zero, vanishes at the bonds with no end in the last
domain of the minimal sequence of `X` (Core, `prop:box-denominator`, "The exponent"). -/
theorem extend_boxFreeBonds_eq_zero_of_notMem_bondsMeeting_Ω
    (B : ↥(ℓ.boxFreeBonds P X R) → GaugeGroup.LieSpace hG) {b : Fin 4 × Site (C.cellNum n)}
    (hb : b ∉ C.bondsMeeting n ℓ.ord_le
      ((𝔫.cubeTest.freeSeq n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)).Ω n)) :
    Function.extend Subtype.val B 0 b = 0 :=
  extend_boxFreeBonds_eq_zero B fun h ↦ hb <| Scales.bondsWithin_subset_bondsMeeting _ <|
    hX.treatedBoxBonds_subset_bondsWithin_Ω 𝔫.cubeTest
      (by rw [hS.cubeTest_eq]; exact hS.eMc_le_eM₂) hS.M₁_le h

include hV

/-- **The data of the field of the chart** (Core, `prop:box-denominator`, "The exponent"): at the
bonds of the layers of the minimal sequence of `X`, the data of `e^{iB} V^r_Λ` are `e^{iB} V₀`, for
the data `V₀` of the background `V^r_Λ` and `B` on the free bonds in the layer `n`; at the other
bonds of the layers they are those of the background. -/
theorem eqOnLayers_cubeData_boxChartField (B : ↥(ℓ.boxFreeBonds P X R) → GaugeGroup.LieSpace hG)
    (W : Finset (Site C.size)) :
    (cubeData C 𝔫.cubeTest.hr n ℓ.ord_le (ℓ.boxChartField P X 𝔫 R s hG V B)).EqOnLayers
      (𝔫.cubeTest.freeSeq n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)) W
      ((cubeData C 𝔫.cubeTest.hr n ℓ.ord_le (ℓ.boxBackgroundAt P X 𝔫 R s V)).expMul hG
        (Pi.single n (Function.extend Subtype.val B 0))) := by
  rw [boxChartField_eq_expField hV]
  exact DomainSeq.eqOnLayers_cubeData_expField _ _ (𝔫.cubeTest.freeSeq_Ω_succ _ _ _)
    (fun _ hb ↦ extend_boxFreeBonds_eq_zero_of_notMem_bondsMeeting_Ω hS hX B hb) _ W

/-- **The minimiser in the chart of the box is the one of `thm:background-field`** (Core,
`prop:box-denominator`, "The exponent"): `U_{n,X}(e^{iB} V^r_Λ)` is the minimiser on `X` for the
data `e^{iB} V₀`, `V₀` the data of the background `V^r_Λ` and `B` on the free bonds in the layer
`n`. -/
theorem freeMinimiser_boxChartField (B : ↥(ℓ.boxFreeBonds P X R) → GaugeGroup.LieSpace hG) :
    𝔫.cubeTest.freeMinimiser 𝔫.𝔱 n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
        (ℓ.boxChartField P X 𝔫 R s hG V B) =
      axialMinimiser 𝔫.cubeTest.hr
        (𝔫.cubeTest.freeSeq n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X))
        ((C.pi n ℓ.ord_le).unionSites X) 𝔫.cubeTest.hG 𝔫.𝔱 𝔫.cubeTest.a₀v 𝔫.cubeTest.a₁v
        ((cubeData C 𝔫.cubeTest.hr n ℓ.ord_le (ℓ.boxBackgroundAt P X 𝔫 R s V)).expMul hG
          (Pi.single n (Function.extend Subtype.val B 0))) := by
  have H := hS.minimiserHyp_freeSeq ℓ.ord_le ((C.pi n ℓ.ord_le).isUnion_unionSites X)
  rw [boxChartField_eq_expField hV]
  exact 𝔫.cubeTest.freeMinimiser_expField 𝔫.𝔱 H.two_mul_L_le H.mem_of_dinf_le_two_mul
    (fun _ hb ↦ extend_boxFreeBonds_eq_zero_of_notMem_bondsMeeting_Ω hS hX B hb) _

end CoreLean.WilsonLoop.Label
