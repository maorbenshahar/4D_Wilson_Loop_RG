import CoreLean.WilsonLoop.Core.ActivityProduct
import CoreLean.WilsonLoop.Core.VacuumBound

/-!
# The expectation of marked factors — `lem:marked-expansion`

The Core's `lem:marked-expansion` (`Continuum Limit Drafts/BALABAN_CORE.tex`): in the setting of
`lem:fluctuation-identity`, if the activities `𝖧_∅(Z)` of the data without marked factors on the
polymers `Z` which meet `Λ` satisfy `eq:vacuum-activity-bound`,
`|𝖧_∅(Z)| ≤ e^{-5κ} e^{-κ d(Z)}` with `κ ≥ κ_vac`, then the series `Ψ(M)`, `Ψ_≥(T)` of the
clusters of these polymers converge absolutely, the integral `𝖨_∅` without marked factors does not
vanish, and
`𝖨 / 𝖨_∅ = Σ_𝔐 Q(𝔐) Π_{M ∈ 𝔐} e^{-Ψ(M)} 𝖧(⋃ 𝔐)` (`eq:marked-expansion`),
the sum over the families `𝔐` of pairwise compatible marked polymers whose sets `𝔊(M)` form a
partition of the marks.

The proof is the Core's.  The polymer representation `𝖨 = Σ_𝔐 Ξ(𝔐) 𝖧(⋃ 𝔐)` and `𝖨_∅ = Ξ(∅)`
(`IsActivityTermConstants.integral_eq_sum_xim_smul`,
`IsActivityTermConstants.integral_vacuum_eq_xim_empty`) are combined with the ratio
`Ξ(𝔐) / Ξ(∅) = Q(𝔐) Π_M e^{-Ψ(M)}`, which upstream proves for the grid of cubes with its linear
size `CoreLean.size` (`CoreLean.PolymerGrid.marked_ratio`, `CoreLean.PolymerGrid.marked_expansion`,
from `lem:fluctuation-kp`); on the polymers, which are connected, that size is the linear size
`CubeGrid.linSize` of the Core (`CubeGrid.linSize_eq_size`).

## Main statements

* `IsActivityTermConstants.vacuumIntegral_ne_zero`: `𝖨_∅ ≠ 0`.
* `IsActivityTermConstants.inv_vacuumIntegral_smul_integral_eq_sum`: **`eq:marked-expansion`**.
* `IsActivityTermConstants.inv_vacuumIntegral_smul_integral_eq_sum_prod`: the same with the Core's
  product `Π_{M ∈ 𝔐} 𝖧_{𝔊(M)}(M)`, for marked factors with values in a commutative algebra.

The vacuum bound (`CubeGrid.IsVacuumBounded`), the absolute convergence of `Ψ(M)` and `Ψ_≥(T)`
over the individual clusters, their bounds `c #(M)` and the ratio `Ξ(𝔐) / Ξ(∅)` are in
`Core/VacuumBound.lean`.

## Implementation notes

* **The product over the marked polymers.**  The Core writes the term of `𝔐` as
  `Q(𝔐) ⊗_{M ∈ 𝔐} e^{-Ψ(M)} 𝖧_{𝔊(M)}(M)`, that is `Q(𝔐) Π_M e^{-Ψ(M)}` times
  `⊗_{M ∈ 𝔐} 𝖧_{𝔊(M)}(M)`.  The statements here take `𝖧(⋃ 𝔐)`, the activity of the data with
  all its marked factors, with values in the target `E'` of their product `m`, in the place of
  `⊗_{M ∈ 𝔐} 𝖧_{𝔊(M)}(M)`; they are equal by `lem:fluctuation-identity`(iii).  For marked factors
  with values in a commutative algebra and their product, the product form is
  `inv_vacuumIntegral_smul_integral_eq_sum_prod`, from
  `IsActivityTermConstants.activity_sup_eq_prod_of_isMarkedFamily` (`Core/ActivityProduct.lean`);
  the general multilinear `⊗_{M ∈ 𝔐}` is not yet formalised (ledger #775).
* **The rate of the vacuum bound** is a number `κ' ≥ κ_vac` independent of the constant `κ` of
  the data; the Core's reading `κ' = κ` is a special case.
* **The clusters.**  `Ψ(M)`, `Ψ_≥(T)` and `Q(𝔐)` are upstream's `CoreLean.PolymerGrid.Psi`,
  `CoreLean.PolymerGrid.PsiGe` and `CoreLean.PolymerGrid.Qm`: series over the number `k + 1` of
  the polymers of a cluster `𝒞 = (Z_1, …, Z_{k+1})` of the finite sums of
  `φ^T(𝒞) = (1/(k+1)!) ρ^T(𝒞) Π_j H(Z_j)` over the clusters with the property; the absolute
  convergence of the Core, over the individual clusters, is
  `CubeGrid.IsVacuumBounded.summable_norm_phiT`.
* **Marks.**  The statements on the fluctuation integral take `[Nonempty 𝔊]`, as those of
  `Core/MarkedPolymerSum.lean`; without marks, `𝖨 = 𝖨_∅`.

## References

* Core, `lem:marked-expansion` and its proof, `eq:marked-expansion`, `lem:fluctuation-kp`,
  `eq:vacuum-activity-bound`, `lem:fluctuation-identity`(iv); [WL]
  (`Continuum Limit Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex`), `prop:marked-polymers`
  (`|Ψ(M)| ≤ c #(M)`).
-/

open Finset

noncomputable section

namespace CoreLean.WilsonLoop

open _root_.CoreLean.PolymerGrid

/-! ### `eq:marked-expansion` -/

namespace IsActivityTermConstants

variable {F W : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F] [NormedAddCommGroup W] [NormedSpace ℂ W]
  {c : FibrePairing F W} {γf CB cA CA : ℝ}
  {T ι 𝔊 P : Type} {E : 𝔊 → Type} [Fintype T] [DecidableEq T] [Fintype ι] [Fintype 𝔊]
  [NormedAddCommGroup P] [NormedSpace ℂ P] [∀ G, NormedAddCommGroup (E G)]
  [∀ G, NormedSpace ℂ (E G)] [∀ G, FiniteDimensional ℂ (E G)] [∀ G, MeasurableSpace (E G)]
  [∀ G, BorelSpace (E G)] {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℂ E'] [CompleteSpace E']
  {n : ℕ} [NeZero n] {g G : CubeGrid n} {K : FluctuationGeometry T ι 𝔊 g.Idx}
  {D : FluctuationData T F P ι 𝔊 E} {m : ContinuousMultilinearMap ℂ E E'} {ν : Seminorm ℝ F}
  {𝓛 : Set P} {κ E₀ εV t κ₁ δI M Xsup κv : ℝ}
  {O : P → Finset g.Idx → (G.Idx → ℂ) → ConditioningOperators T W} {l : P}
  {Γ : QuadraticForm ℝ (T → F)} {Tr : PiLp 2 (fun _ : T ↦ F) →L[ℝ] (T → F)}

omit [CompleteSpace E'] in
/-- **`𝖨_∅ ≠ 0`** (Core, `lem:marked-expansion`): under the hypotheses of
`integral_vacuum_eq_xim_empty`, if the activities `𝖧_∅` of the data without marks on the
polymers which meet `Λ` satisfy `eq:vacuum-activity-bound` with a rate `κ' ≥ κ_vac`, the
fluctuation integral `𝖨_∅` of the data without marked factors does not vanish. -/
theorem vacuumIntegral_ne_zero (hc : IsActivityTermConstants.{0} c γf CB cA CA) (hγ : 0 < γf)
    (hS : IsActivitySetting K D m ν 𝓛 κ E₀ εV t κ₁ δI M Xsup cA CA) (hg : g.side ∣ G.side)
    (hK : K.IsProper) (hKc : K.IsConnected)
    (hO : IsBackgroundOperatorsAt c K O κ₁ 𝓛 γf (cA / M ^ 4) CB Γ Tr l) (hl : l ∈ 𝓛)
    (hΓ : Γ.PosDef) {Λ : Finset G.Idx}
    (hY : ∀ y, ¬Disjoint (CubeGrid.cover g G (K.domainCubes y)) Λ)
    (hB : ∀ b, ¬Disjoint (CubeGrid.cover g G (K.endCubes b)) Λ) (hκv : kappaVac ≤ κv)
    (hH : G.IsVacuumBounded κv
      fun Z : Cubes.polymersMeeting Λ ↦ activity g G (D.vacuumParamTerm K c O l 0) Z) :
    D.vacuumIntegral Γ l ≠ 0 := by
  rw [hc.integral_vacuum_eq_xim_empty hγ hS hg hK hKc hO hl hΓ hY hB]
  exact hH.xim_empty_ne_zero (fun _ ↦ Cubes.isConn_of_mem_polymersMeeting) hκv

open scoped Classical in
/-- **`eq:marked-expansion`** (Core, `lem:marked-expansion`): at the background, for data with
marked factors, under the hypotheses of `integral_eq_sum_markedPairs`, if the activities `𝖧_∅` of
the data without marks on the polymers which meet `Λ` satisfy `eq:vacuum-activity-bound` with a
rate `κ' ≥ κ_vac`, then
`𝖨 / 𝖨_∅ = Σ_𝔐 Q(𝔐) Π_{M ∈ 𝔐} e^{-Ψ(M)} 𝖧(⋃ 𝔐)`,
the sum over the families `𝔐` of pairwise compatible marked polymers whose sets `𝔊(M)` form a
partition of the marks (`Cubes.IsMarkedFamily`), with `Ψ(M)` and `Q(𝔐)` formed from the clusters
of the polymers which meet `Λ` with the activities `𝖧_∅` (`CoreLean.PolymerGrid.Psi`,
`CoreLean.PolymerGrid.Qm`).  `𝖨_∅ ≠ 0` is `vacuumIntegral_ne_zero`, and the absolute convergence
of the series `Ψ(M)`, `Ψ_≥(T)` over the individual clusters is
`CubeGrid.IsVacuumBounded.summable_norm_phiT` (with `tsum_clTerm_eq_tsum_phiT`).  The proof
divides `integral_eq_sum_xim_smul` by `integral_vacuum_eq_xim_empty` and applies
`CubeGrid.IsVacuumBounded.inv_xim_empty_smul_sum`.

The term of `𝔐` carries `𝖧(⋃ 𝔐)`, the activity of the union of the members of `𝔐` for the data
with all marks, in the place of the Core's `⊗_{M ∈ 𝔐} 𝖧_{𝔊(M)}(M)`, to which it is equal by
`lem:fluctuation-identity`(iii): for marked factors with values in a commutative algebra this is
`inv_vacuumIntegral_smul_integral_eq_sum_prod`; the general multilinear `⊗_{M ∈ 𝔐}` is not yet
formalised (ledger #775). -/
theorem inv_vacuumIntegral_smul_integral_eq_sum [Nonempty 𝔊]
    (hc : IsActivityTermConstants.{0} c γf CB cA CA) (hγ : 0 < γf)
    (hS : IsActivitySetting K D m ν 𝓛 κ E₀ εV t κ₁ δI M Xsup cA CA) (hg : g.side ∣ G.side)
    (hK : K.IsProper) (hKc : K.IsConnected)
    (hO : IsBackgroundOperatorsAt c K O κ₁ 𝓛 γf (cA / M ^ 4) CB Γ Tr l) (hl : l ∈ 𝓛)
    (hΓ : Γ.PosDef) {Λ : Finset G.Idx}
    (hY : ∀ y, ¬Disjoint (CubeGrid.cover g G (K.domainCubes y)) Λ)
    (hB : ∀ b, ¬Disjoint (CubeGrid.cover g G (K.endCubes b)) Λ) (hκv : kappaVac ≤ κv)
    (hH : G.IsVacuumBounded κv
      fun Z : Cubes.polymersMeeting Λ ↦ activity g G (D.vacuumParamTerm K c O l 0) Z) :
    (D.vacuumIntegral Γ l)⁻¹ • D.integral m Γ l =
      ∑ 𝔐 with Cubes.IsMarkedFamily (K.markedCover g G) 𝔐,
        (Qm (Cubes.polymersMeeting Λ)
              (fun Z ↦ activity g G (D.vacuumParamTerm K c O l 0) Z) 𝔐 *
            ∏ M ∈ 𝔐, Complex.exp (-Psi (Cubes.polymersMeeting Λ)
              (fun Z ↦ activity g G (D.vacuumParamTerm K c O l 0) Z) M)) •
          activity g G (D.paramTerm K m c O l 0) (𝔐.sup id) := by
  rw [hc.integral_vacuum_eq_xim_empty hγ hS hg hK hKc hO hl hΓ hY hB,
    hc.integral_eq_sum_xim_smul hγ hS hg hK hKc hO hl hΓ hY hB]
  exact hH.inv_xim_empty_smul_sum (fun _ ↦ Cubes.isConn_of_mem_polymersMeeting) hκv _ _

end IsActivityTermConstants

/-! ### `eq:marked-expansion` with the product over the marked polymers -/

namespace IsActivityTermConstants

variable {F W : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F] [NormedAddCommGroup W] [NormedSpace ℂ W]
  {c : FibrePairing F W} {γf CB cA CA : ℝ}
  {T ι 𝔊 P 𝔸 : Type} [Fintype T] [DecidableEq T] [Fintype ι] [Fintype 𝔊] [NormedAddCommGroup P]
  [NormedSpace ℂ P] [NormedCommRing 𝔸] [NormedAlgebra ℂ 𝔸] [CompleteSpace 𝔸]
  [FiniteDimensional ℂ 𝔸] [MeasurableSpace 𝔸] [BorelSpace 𝔸] {n : ℕ} [NeZero n]
  {g G : CubeGrid n} {K : FluctuationGeometry T ι 𝔊 g.Idx}
  {D : FluctuationData T F P ι 𝔊 fun _ ↦ 𝔸} {ν : Seminorm ℝ F} {𝓛 : Set P}
  {κ E₀ εV t κ₁ δI M Xsup κv : ℝ}
  {O : P → Finset g.Idx → (G.Idx → ℂ) → ConditioningOperators T W} {l : P}
  {Γ : QuadraticForm ℝ (T → F)} {Tr : PiLp 2 (fun _ : T ↦ F) →L[ℝ] (T → F)}

open scoped Classical in
/-- **`eq:marked-expansion` with the Core's product over the marked polymers** (Core,
`lem:marked-expansion`): for marked factors with values in a finite-dimensional complete normed
commutative `ℂ`-algebra `𝔸` and their product `m = Π_G`, under the hypotheses of
`inv_vacuumIntegral_smul_integral_eq_sum`,
`𝖨 / 𝖨_∅ = Σ_𝔐 (Q(𝔐) Π_{M ∈ 𝔐} e^{-Ψ(M)}) • Π_{M ∈ 𝔐} 𝖧_{𝔊(M)}(M)`, the Core's
`Σ_𝔐 Q(𝔐) ⊗_{M ∈ 𝔐} e^{-Ψ(M)} 𝖧_{𝔊(M)}(M)` with the tensor product the product of `𝔸`
(`activity_sup_eq_prod_of_isMarkedFamily`). -/
theorem inv_vacuumIntegral_smul_integral_eq_sum_prod [Nonempty 𝔊]
    (hc : IsActivityTermConstants.{0} c γf CB cA CA) (hγ : 0 < γf)
    (hS : IsActivitySetting K D (ContinuousMultilinearMap.mkPiAlgebra ℂ 𝔊 𝔸) ν 𝓛 κ E₀ εV t κ₁ δI M
      Xsup cA CA)
    (hg : g.side ∣ G.side) (hK : K.IsProper) (hKc : K.IsConnected)
    (hO : IsBackgroundOperatorsAt c K O κ₁ 𝓛 γf (cA / M ^ 4) CB Γ Tr l) (hl : l ∈ 𝓛)
    (hΓ : Γ.PosDef) {Λ : Finset G.Idx}
    (hY : ∀ y, ¬Disjoint (CubeGrid.cover g G (K.domainCubes y)) Λ)
    (hB : ∀ b, ¬Disjoint (CubeGrid.cover g G (K.endCubes b)) Λ) (hκv : kappaVac ≤ κv)
    (hH : G.IsVacuumBounded κv
      fun Z : Cubes.polymersMeeting Λ ↦ activity g G (D.vacuumParamTerm K c O l 0) Z) :
    (D.vacuumIntegral Γ l)⁻¹ • D.integral (ContinuousMultilinearMap.mkPiAlgebra ℂ 𝔊 𝔸) Γ l =
      ∑ 𝔐 with Cubes.IsMarkedFamily (K.markedCover g G) 𝔐,
        (Qm (Cubes.polymersMeeting Λ)
              (fun Z ↦ activity g G (D.vacuumParamTerm K c O l 0) Z) 𝔐 *
            ∏ M ∈ 𝔐, Complex.exp (-Psi (Cubes.polymersMeeting Λ)
              (fun Z ↦ activity g G (D.vacuumParamTerm K c O l 0) Z) M)) •
          ∏ M ∈ 𝔐, activity g G
            (D.restrictParamTerm K (Cubes.marksIn (K.markedCover g G) M)
              (ContinuousMultilinearMap.mkPiAlgebra ℂ (Cubes.marksIn (K.markedCover g G) M) 𝔸)
              c O l 0) M := by
  rw [hc.inv_vacuumIntegral_smul_integral_eq_sum hγ hS hg hK hKc hO hl hΓ hY hB hκv hH]
  refine sum_congr rfl fun 𝔐 h𝔐 ↦ ?_
  rw [hc.activity_sup_eq_prod_of_isMarkedFamily hγ hg hS hK hKc hO.isBackgroundActivityOperators
    hO.isClassLocal hl (mem_filter.1 h𝔐).2]

end IsActivityTermConstants

end CoreLean.WilsonLoop
