import CoreLean.WilsonLoop.Core.CubeTestLocality
import CoreLean.WilsonLoop.Core.StageLocality
import CoreLean.WilsonLoop.Core.StepIdentity
import CoreLean.WilsonLoop.Core.StepOuterFactors

/-!
# The field `eq:step-field` near a union `Λ`, and the factors of the step which do not see it

In `thm:step-identity` (Core, `Continuum Limit Drafts/BALABAN_CORE.tex`) the factors
`ζ(Ω^c_{n+1})` and `χ_n(Ω_n \ Ω^∼_{n+1})` stand before the integral over `A`; in
`def:step-operation` they stand under the integral over the outer variable `A'`, outside the inner
integral, as functions of the outer data.  They are functions of the field `V_n` of
`eq:step-field`, `exp(i[g_n C A - h D̃(g_n C A)]) V^{(n)}_W` on `𝖻(Ω_{n+1})`, which depends on `A`.
This file shows that they do not depend on the inner fluctuation `A^in`: it changes the field only
at the bonds which meet the union `Λ` of cubes of `𝗋_{n+1}`, and the factors read the field away
from them, for `Λ ⊆ Ω^{∼-1}_{n+1}`.

## Main statements

* `linearisedForm_apply_unitCentralBond_congr`: at the central bond `b_0(c)` of `c ∈ 𝖼'`, the
  coordinates `B'_W(B̃) = C B̃ - h D̃(C B̃)` read `B̃` on the two blocks of `c` only
  (`unitProj_apply_congr_of_mem_bondsIn`, `unitLinearising_apply_congr_of_mem_bondsIn`: `C` and
  the linearising transformation are local on the two blocks).
* `Scales.centralBondAt_mem_bondsMeeting_iff`: `b_0(c)` meets a union `Y` of cells of `T^{(n+1)}`
  iff `c` does; `Scales.mem_bondsMeeting_of_blockPair`: `c` meets `Y` if a point of its two
  blocks lies in `Y`.
* `HistoryTests.stepField_apply_congr`: fluctuations which agree off the bonds within a union `Y`
  of cells of `T^{(n+1)}` give fields `eq:step-field` which agree off the bonds meeting `Y`;
  `HistoryTests.stepField_innerOuterFluct_apply_of_notMem`: so `A^in + A^out` and `A^out` give
  fields which agree off the bonds meeting `Λ`, for every union `Λ`.
* `CubeTestParams.cubeReferenceField_apply_congr`, `CubeTestParams.deviationTest_congr`: the
  reference field and the deviation test `f'_{□'}(V_n)` of a cube `□'` of `𝗌_{n+1}` read the field
  within `□'^{∼4}` only.
* `HistoryTests.zetaTerm_congr`, `HistoryTests.stepZeta_congr`: `ζ(Ω^c_{n+1})` reads `V_n` off the
  bonds meeting `Ω^{∼-1}_{n+1}` only (`χ_n(X \ Ω^∼_{n+1})` reads it off the bonds meeting
  `Ω_{n+1}` only: `HistoryTests.regionTest_sdiff_unionSites_enlarge_congr`,
  `Core/CubeTestLocality.lean`).
* `HistoryTests.stepZeta_stepField_innerOuterFluct`: `ζ(Ω^c_{n+1})` at the field `eq:step-field`
  does not depend on `A^in`, for `Λ ⊆ Ω^{∼-1}_{n+1}`;
  `HistoryTests.regionTest_sdiff_unionSites_enlarge_stepField`: `χ_n(X \ Ω^∼_{n+1})` at the field
  is its value at `V^{out}_n`, for every `A`;
  `HistoryTests.stepFieldWeight_stepField_innerOuterFluct`: the weight `stepFieldWeight` of the step
  is the product of these two factors, which do not depend on `A^in`, and of the weight of the gauge
  fixing in `Γ_{n+1}`, which stays under the integral over `A^in`.

## Implementation notes

* **The hypothesis on `Λ`.**  The Core's `Λ_{n+1}` lies in the start `Ω^{∼-2}_{n+1} \ 𝖱'^∼` of the
  cascade (`CubeSystem.cascadeRegion_subset_cascadeStart`); the factor `ζ` needs only
  `Λ ⊆ Ω^{∼-1}_{n+1}`, and the field and `χ_n(Ω_n \ Ω^∼_{n+1})` need no hypothesis.
* **What `ζ` reads.**  `ζ(Ω^c_{n+1})` is not a function of `V^{out}_n` alone: the deviation tests
  of the cubes `□'` of `𝗌_{n+1}` outside `Ω_{n+1}` next to it read `V_n` on `(□'^{∼2})^*`, which
  reaches up to two cubes of `𝗆_{n+1}` into `Ω_{n+1} \ Ω^{∼-1}_{n+1}`, where
  `V_n = e^{i g_n A(b)} V^{(n)}_W(b)` depends on the outer fluctuation.  The average `M(V_n)` adds
  no dependence on `A`: at the field `eq:step-field` it is `W` on `𝖼(Ω_{n+1})`
  (`stepAverage_stepField`).  So `ζ` is a function of the outer data, as `def:step-operation` has
  it, and not of `(W, V^{out}_n)` alone, as the placement before the integral over `A` in
  `eq:step-identity` suggests.
* **Homes.**  `softTerm_congr`, the locality of `C` and of the linearising transformation, and the
  read sets of the deviation test belong next to their definitions
  (`Proof/SoftTestFunction.lean`, `Core/UnitAverage.lean`, `Core/CoordinateSetting.lean`,
  `Core/DeviationTest.lean`); they are here to spare the many dependents of those files a rebuild.

## References

* Core, `thm:step-identity`, `eq:step-field`, `def:step-operation`, `def:step-weights`(i),
  `def:step-regions`(iii), `eq:fluctuation-coordinates`, `def:unit-average`,
  `prop:unit-linearising`, `def:soft-test`.
-/

open Finset

open scoped ENNReal

noncomputable section

namespace CoreLean

namespace WilsonLoop

open Cubes CubeGrid GaugeGroup

variable {N : ℕ}

/-! ### The locality of the linearising transformation -/

section UnitLocality

variable {G : GaugeGroup N} {hG : G.LieInput} {m : ℕ} [NeZero m] {r : ℝ} {L : ℕ}
  [NeZero (L * m)] {V : Config N (L * m)} {cs : Finset (Fin 4 × Site m)} {c : Fin 4 × Site m}
  {B B' : Form1 N (L * m)}

/-- **`C` is local on the two blocks of a bond of `cs`** (Core, `def:unit-average`(iii)): on the
bonds of `B^1(c_-) ∪ B^1(c_+)`, `c ∈ cs`, the form `C B = B - h L Q̃ B` reads `B` on these bonds
only, since there `h μ` is `δ_c (L q_c)⁻¹ μ(c)` (`unitH_apply_of_mem_bondsIn`) and `(Q̃ B)(c)`
reads `B` on these bonds only (`unitQ_apply_congr`). -/
theorem unitProj_apply_congr_of_mem_bondsIn (hL : Odd L) (hm : 3 ≤ m) (hc : c ∈ cs)
    (h : ∀ b ∈ Form1.bondsIn (blockPair L c.1 c.2), B b.1 b.2 = B' b.1 b.2)
    {b : Fin 4 × Site (L * m)} (hb : b ∈ Form1.bondsIn (blockPair L c.1 c.2)) :
    unitProj r L V cs B b.1 b.2 = unitProj r L V cs B' b.1 b.2 := by
  have hQ : unitQ r L V B c.1 c.2 = unitQ r L V B' c.1 c.2 :=
    unitQ_apply_congr hL (by omega) fun σ w hw hw' ↦ h (σ, w) ⟨hw, hw'⟩
  simp only [unitProj_apply, Pi.sub_apply, unitH_apply_of_mem_bondsIn hL hm hc _ hb,
    Pi.smul_apply, hQ, h b hb]

/-- **The linearising transformation is local on the two blocks of a bond of `cs`** (Core,
`prop:unit-linearising`(ii)): on the bonds of `B^1(c_-) ∪ B^1(c_+)`, `c ∈ cs`, the form
`B - h D̃(B)` reads `B` on these bonds only, since there `h μ` is `δ_c (L q_c)⁻¹ μ(c)` and
`D̃(B)(c)` reads `B` on these bonds only (`unitD_apply_congr`). -/
theorem unitLinearising_apply_congr_of_mem_bondsIn (hL : Odd L) (hm : 3 ≤ m) (hc : c ∈ cs)
    (h : ∀ b ∈ Form1.bondsIn (blockPair L c.1 c.2), B b.1 b.2 = B' b.1 b.2)
    {b : Fin 4 × Site (L * m)} (hb : b ∈ Form1.bondsIn (blockPair L c.1 c.2)) :
    unitLinearising r L V cs B b.1 b.2 = unitLinearising r L V cs B' b.1 b.2 := by
  have hD : unitD r L V B c.1 c.2 = unitD r L V B' c.1 c.2 :=
    unitD_apply_congr hL (by omega) fun σ w hw hw' ↦ h (σ, w) ⟨hw, hw'⟩
  simp only [unitLinearising_apply, Pi.sub_apply, unitH_apply_of_mem_bondsIn hL hm hc _ hb, hD,
    h b hb]

variable {S : CoordinateSets L m}

variable (hG r) in
/-- **The coordinates at a central bond read `B̃` on the two blocks of its bond only** (Core,
`eq:fluctuation-coordinates`, `def:unit-average`(iii), `prop:unit-linearising`(ii)): at the
central bond `b_0(c)` of `c ∈ 𝖼'`, `B'_W(B̃) = C B̃ - h D̃(C B̃)` reads `B̃` on the bonds of
`𝖻'^*` of the two blocks `B^1(c_-) ∪ B^1(c_+)` only.  Off the central bonds `B'_W(B̃)` is `B̃`
(`linearisedForm_apply_of_mem_starBonds`) or `0` (`linearisedForm_apply_of_notMem_fine`). -/
theorem linearisedForm_apply_unitCentralBond_congr (hL : Odd L) (hm : 3 ≤ m)
    (V : Config N (L * m)) (hc : c ∈ S.coarse) {B B' : S.starBonds → LieSpace hG}
    (h : ∀ b (hb : b ∈ S.starBonds), b ∈ Form1.bondsIn (blockPair L c.1 c.2) →
      B ⟨b, hb⟩ = B' ⟨b, hb⟩) :
    linearisedForm hG r L S V B (unitCentralBond L c).1 (unitCentralBond L c).2 =
      linearisedForm hG r L S V B' (unitCentralBond L c).1 (unitCentralBond L c).2 := by
  refine unitLinearising_apply_congr_of_mem_bondsIn hL hm hc (fun b hb ↦ ?_)
    (unitCentralBond_mem_bondsIn hL (by omega) c)
  refine unitProj_apply_congr_of_mem_bondsIn hL hm hc (fun b' hb' ↦ ?_) hb
  by_cases hs : b' ∈ S.starBonds
  · rw [lieForm_apply_of_mem B hs, lieForm_apply_of_mem B' hs, h b' hs hb']
  · rw [lieForm_apply_of_notMem B hs, lieForm_apply_of_notMem B' hs]

end UnitLocality

namespace Scales

variable {S : Scales}

/-! ### The central bond of a pair of blocks which meets a union of cells -/

section CentralBond

variable {n : ℕ} {hn : n + 1 ≤ S.k}

/-- **A bond of `T^{(n+1)}` meets a union `Y` of cells of `T^{(n+1)}` if a point of `T^{(n)}` of
its two blocks `B^1(c_-) ∪ B^1(c_+)` lies in `Y`**: the cell of that point is that of `c_-` or of
`c_+` (`blockIdx_of_blockPair`). -/
theorem mem_bondsMeeting_of_blockPair {Y : Finset (Site S.size)}
    (hY : (S.cells (n + 1) hn).IsUnion Y) {c : Fin 4 × Site (S.cellNum (n + 1))}
    {x : Site (S.cellNum n)}
    (hx : blockPair S.L c.1 c.2 (x.cast (S.L_mul_cellNum_succ (by omega)).symm))
    (hxY : (S.cells n (by omega)).centre x ∈ Y) :
    c ∈ S.bondsMeeting (n + 1) hn Y := by
  have hdvd := S.cells_side_dvd_cells (m := n) (n := n + 1) (by omega) hn n.le_succ
  have hp := (hY.centre_mem_iff_centre_parent_mem hdvd x).1 hxY
  have e := S.L_mul_cellNum_succ (j := n) (by omega)
  have hpx (σ : Fin 4) : parent (S.cells n (by omega)) (S.cells (n + 1) hn) x σ =
      blockIdx S.L (S.cellNum (n + 1)) (x.cast e.symm σ) := by
    rw [parent_cells_apply, ← blockIdx_cast_apply e (x.cast e.symm), Site.cast_symm_cast]
  rw [mem_bondsMeeting]
  rcases blockIdx_of_blockPair S.odd_L hx with h | h
  · left
    convert hp using 2
    exact congrArg _ (funext fun σ ↦ (hpx σ).trans (h σ)).symm
  · right
    convert hp using 2
    exact (funext fun σ ↦ (hpx σ).trans (h σ)).symm

/-- **The central bond `b_0(c)` meets a union `Y` of cells of `T^{(n+1)}` iff `c` does** (Core,
`def:step-setting`(ii): `b_0(c)` joins `B^1(c_-)` to `B^1(c_+)`): its ends lie in the blocks of
order one of the ends of `c` (`parent_centralBondAt`, `parent_centralBondAt_add_unit`). -/
theorem centralBondAt_mem_bondsMeeting_iff {Y : Finset (Site S.size)}
    (hY : (S.cells (n + 1) hn).IsUnion Y) {c : Fin 4 × Site (S.cellNum (n + 1))} :
    S.centralBondAt n hn c ∈ S.bondsMeeting n (by omega) Y ↔ c ∈ S.bondsMeeting (n + 1) hn Y := by
  refine ⟨mem_bondsMeeting_of_centralBondAt_mem hY, fun hc ↦ ?_⟩
  have hdvd := S.cells_side_dvd_cells (m := n) (n := n + 1) (by omega) hn n.le_succ
  rw [mem_bondsMeeting] at hc ⊢
  rcases hc with h | h
  · left
    refine (hY.centre_mem_iff_centre_parent_mem hdvd _).2 ?_
    erw [parent_centralBondAt]
    exact h
  · right
    refine (hY.centre_mem_iff_centre_parent_mem hdvd _).2 ?_
    erw [parent_centralBondAt_add_unit]
    exact h

end CentralBond

/-! ### Agreement on bonds away from a set -/

/-- **Fields which agree off the bonds meeting a union `Y` of cells of `T^{(n+1)}` agree on the
block of a point of `T^{(n)}` whose point of `T^{(n+1)}` lies outside `Y`** (`Scales.EqOnBlock`):
the block of a point outside `Y` is a cell outside `Y`. -/
theorem eqOnBlock_of_forall_notMem_bondsMeeting {n : ℕ} {hn : n + 1 ≤ S.k}
    {Y : Finset (Site S.size)} (hY : (S.cells (n + 1) hn).IsUnion Y) {z : Site (S.cellNum n)}
    (hz : (S.cells (n + 1) hn).centre (parent (S.cells n (by omega)) (S.cells (n + 1) hn) z) ∉ Y)
    {α : Type*} {U U' : Fin 4 → Site (S.cellNum n) → α}
    (h : ∀ b ∉ S.bondsMeeting n (by omega) Y, U b.1 b.2 = U' b.1 b.2) :
    S.EqOnBlock hn z U U' := fun b hb ↦ by
  have hdvd := S.cells_side_dvd_cells (m := n) (n := n + 1) (by omega) hn n.le_succ
  obtain ⟨h₁, h₂⟩ := mem_bondsIn.1 hb
  refine h b (mem_bondsMeeting.not.2 (not_or.2 ⟨fun h' ↦ hz ?_, fun h' ↦ hz ?_⟩))
  · convert (hY.centre_mem_iff_centre_parent_mem hdvd _).1 h' using 2
    exact (mem_children.1 h₁).symm
  · convert (hY.centre_mem_iff_centre_parent_mem hdvd _).1 h' using 2
    exact (mem_children.1 h₂).symm

end Scales

/-! ### The deviation test of a cube reads the field on `□'^{∼4}` only -/

/-- **The bonds `(□'^{∼2})^*` of the deviation test of a cube `□'` of `𝗌_{n+1}` lie within
`□'^{∼4}`**: a bond of `T^{(n)}` with an end in `□'^{∼2}` has its other end within `a_n` of it, and
`□'^{∼2}` is two cubes of `𝗆_{n+1}` away from the complement of `□'^{∼4}`
(`distGE_unionSites_enlargeIter`). -/
theorem deviationBonds_subset_bondsWithin {C : CubeSystem} {n : ℕ} {hk : n < C.k}
    (c : (C.s (n + 1) hk).Idx) :
    deviationBonds n hk c ⊆ C.bondsWithin n hk.le (cubeSupport C (n + 1) hk c 4) := by
  refine (C.stepStarBonds_subset _ _ _).trans (Scales.bondsMeeting_subset_bondsWithin hk.le
    (cubeSupport_mono C (n + 1) hk c (by norm_num))
    (distGE_unionSites_enlargeIter (C.m (n + 1) hk) _ 2 2) ?_)
  rw [C.m_side]
  have : 0 < C.M₂ * C.R (n + 1) := Nat.mul_pos (pow_pos C.L_pos _) (pow_pos C.L_pos _)
  calc C.L ^ n ≤ C.L ^ (n + 1) := Nat.pow_le_pow_right C.L_pos n.le_succ
    _ ≤ C.M₂ * C.R (n + 1) * C.L ^ (n + 1) := Nat.le_mul_of_pos_left _ this
    _ ≤ 2 * (C.M₂ * C.R (n + 1) * C.L ^ (n + 1)) := Nat.le_mul_of_pos_left _ two_pos

namespace CubeTestParams

variable {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} (P : CubeTestParams C G)
  (𝔱 : TransportRule G C.toScales) {n : ℕ} {hk : n < C.k} {c : (C.s (n + 1) hk).Idx}

/-- **The reference field `V^{(n)}_{□'}` of a cube `□'` of `𝗌_{n+1}` reads the field `V_{n+1}` on
the bonds of `T^{(n+1)}` within `□'^{∼4}` only, at the bonds of `T^{(n)}` within `□'^{∼4}`** (Core,
`def:step-regions`(iii), `def:cube-minimiser`(ii)): the minimiser of the cube reads the data on
its support only (`Data.EqOnBondsUpTo.axialMinimiser_eq`), the data read `V_{n+1}` there only
(`EqOnBondsIn.eqOnBondsUpTo_cubeData`), and the average `M^n` of the minimiser continued by the
datum does not see the continuation within the support
(`SupportField.fieldAverage_extend_apply_eq`). -/
theorem cubeReferenceField_apply_congr {V V' : GField G (C.cellNum (n + 1))}
    (h : EqOnBondsIn (n := C.cellNum (n + 1))
      ((C.cells (n + 1) hk).pointsIn (cubeSupport C (n + 1) hk c 4)) V V')
    {b : Fin 4 × Site (C.cellNum n)}
    (hb : b ∈ C.bondsWithin n hk.le (cubeSupport C (n + 1) hk c 4)) :
    P.cubeReferenceField 𝔱 n hk c V b.1 b.2 = P.cubeReferenceField 𝔱 n hk c V' b.1 b.2 := by
  have hZ := isUnion_cubeSupport C (n + 1) hk c 4
  obtain ⟨hb₁, hb₂⟩ := Scales.mem_bondsWithin.1 hb
  rw [cubeReferenceField_eq_fieldAverage, cubeReferenceField_eq_fieldAverage,
    Data.EqOnBondsUpTo.axialMinimiser_eq (D := cubeSeq C P.eMc P.M₁ P.heMc (n + 1) hk c)
      (h.eqOnBondsUpTo_cubeData P.hr hZ) hk hZ minimalSeq_Ω_one_subset
      (cubeSeq_Ω_succ C _ _ _ _ _ c)]
  exact SupportField.fieldAverage_extend_apply_eq P.hr hk hZ _ _ _ n.le_succ b.1 b.2 hb₁ hb₂

/-- **The deviation test `f'_{□'}(V_n)` of a cube `□'` of `𝗌_{n+1}` reads the field `V_n` on the
bonds of `T^{(n)}` within `□'^{∼4}` only** (Core, `def:step-regions`(iii), `eq:deviation-test`): it
reads `V_n` on `(□'^{∼2})^*` (`deviationBonds_subset_bondsWithin`), and the average `M(V_n)` on the
bonds of `T^{(n+1)}` within `□'^{∼4}` (`stepAverage_apply_congr`) through the plaquette test of the
cube (`CubeTestParams.test_congr`) and the reference field (`cubeReferenceField_apply_congr`). -/
theorem deviationTest_congr {V V' : GField G (C.cellNum n)}
    (h : EqOnBondsIn (n := C.cellNum n)
      ((C.cells n hk.le).pointsIn (cubeSupport C (n + 1) hk c 4)) V V') :
    P.deviationTest 𝔱 n hk c V = P.deviationTest 𝔱 n hk c V' := by
  have hZ := isUnion_cubeSupport C (n + 1) hk c 4
  have hM : EqOnBondsIn (n := C.cellNum (n + 1))
      ((C.cells (n + 1) hk).pointsIn (cubeSupport C (n + 1) hk c 4))
      (stepAverage C.toScales P.hr n hk V) (stepAverage C.toScales P.hr n hk V') := fun b hb ↦ by
    obtain ⟨h₁, h₂⟩ := mem_bondsIn.1 hb
    exact stepAverage_apply_congr P.hr hk hZ le_rfl (mem_pointsIn.1 h₁) (mem_pointsIn.1 h₂)
      (eqOnBondsIn_toConfig_iff.2 h)
  have hdev := deviationBonds_subset_bondsWithin (hk := hk) c
  unfold deviationTest
  rw [P.test_congr hM]
  split_ifs
  · rfl
  refine bondsDeviation_congr (fun b hb ↦ h b ?_) fun b hb ↦
    P.cubeReferenceField_apply_congr 𝔱 hM (hdev hb)
  obtain ⟨h₁, h₂⟩ := Scales.mem_bondsWithin.1 (hdev hb)
  exact mem_bondsIn.2 ⟨mem_pointsIn.2 h₁, mem_pointsIn.2 h₂⟩

end CubeTestParams

/-! ### The soft terms -/

/-- **A soft term reads the tests of the cubes of `s ∪ P` only.**  Belongs next to `softTerm`
(`Proof/SoftTestFunction.lean`). -/
theorem softTerm_congr {ι : Type*} [DecidableEq ι] {κ : ℝ} {t : ℝ≥0∞} {f f' : ι → ℝ≥0∞}
    {s P : Finset ι} (h : ∀ i ∈ s ∪ P, f i = f' i) : softTerm κ t f s P = softTerm κ t f' s P := by
  unfold softTerm
  congr 1
  · exact prod_congr rfl fun i hi ↦ by rw [h i (mem_union_left _ (mem_sdiff.1 hi).1)]
  · exact prod_congr rfl fun i hi ↦ by rw [h i (mem_union_right _ hi)]

/-! ### The factors `ζ(Ω^c_{n+1})` and `χ_n(Ω_n \ Ω^∼_{n+1})` -/

namespace HistoryTests

variable {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} (H : HistoryTests C G)
  {n : ℕ} (ℓ : Label C n) (hk : n < C.k) (g : ℝ) (Ω : Finset (C.r (n + 1) hk).Idx)

/-- **A term of `ζ(Ω^c_{n+1})` reads `V_n` off the bonds meeting `Ω^{∼-1}_{n+1}` only** (Core,
`def:step-weights`(i)): its deviation tests are those of the cubes `□'` of `𝗌_{n+1}` outside
`Ω_{n+1}`, whose sets `□'^{∼4}` lie in the cubes of `𝗋_{n+1}` touching that of `□'`, none in
`Ω^{∼-1}_{n+1}` (`CubeTestParams.deviationTest_congr`); its gauge fixing is that of the points of
`T^{(n+1)}` outside `Ω_{n+1}`, whose blocks lie outside `Ω_{n+1}`
(`TransportRule.axialCutoff_congr`, `TransportRule.gaugeFixingFunction_congr`). -/
theorem zetaTerm_congr (P Q : Finset (C.s (n + 1) hk).Idx) {V V' : GField G (C.cellNum n)}
    (h : ∀ b ∉ C.bondsMeeting n hk.le ((C.r (n + 1) hk).unionSites (shrink 1 Ω)),
      V b.1 b.2 = V' b.1 b.2) (W : GField G (C.cellNum (n + 1))) :
    H.zetaTerm ℓ hk g Ω P Q V W = H.zetaTerm ℓ hk g Ω P Q V' W := by
  have hdev (c) (hc : c ∉ refine (C.s (n + 1) hk) (C.r (n + 1) hk) Ω) :
      H.deviation n hk c V = H.deviation n hk c V' := by
    refine H.cubeTest.deviationTest_congr H.𝔱 (Scales.eqOnBondsIn_pointsIn_of_disjoint
      (CubeSystem.disjoint_cubeSupport_unionSites le_rfl hk c ?_ ?_) h)
    · rw [cubeOf_centre_eq_parent (C.s_side_dvd_r hk)]
      exact fun h' ↦ hc (mem_refine.2 ((enlargeIter_subset_iff (k := 1)).2 subset_rfl h'))
    · have := C.three_le_L
      nlinarith
  have htr (z) (hz : z ∈ C.offCentrePoints n hk (ℓ.gaugePointsOff hk P Ω)) :
      H.𝔱.transport n hk V z = H.𝔱.transport n hk V' z := by
    refine H.𝔱.transport_congr n hk V V' z
      (Scales.eqOnBlock_of_forall_notMem_bondsMeeting
        ((isUnion_unionSites _).of_dvd (C.cells_side_dvd_r hk)) (fun h' ↦ ?_) h)
    have hy := (mem_filter.1 (Scales.mem_offCentrePoints.1 hz).1).2
    exact hy (unionSites_mono (shrink_subset _ _) h')
  simp only [zetaTerm]
  rw [softTerm_congr (f' := fun c ↦ H.deviation n hk c V') fun c hc ↦ hdev c ?_,
    H.𝔱.axialCutoff_congr _ _ htr, H.𝔱.gaugeFixingFunction_congr _ htr]
  rcases mem_union.1 hc with hc | hc <;> exact (mem_sdiff.1 hc).2

/-- **`ζ(Ω^c_{n+1})` reads `V_n` off the bonds meeting `Ω^{∼-1}_{n+1}` only** (Core,
`def:step-weights`(i); `zetaTerm_congr`): two fields of `T^{(n)}` which agree at the bonds with no
end in `Ω^{∼-1}_{n+1}` have the same weight, at every field of `T^{(n+1)}`. -/
theorem stepZeta_congr {V V' : GField G (C.cellNum n)}
    (h : ∀ b ∉ C.bondsMeeting n hk.le ((C.r (n + 1) hk).unionSites (shrink 1 Ω)),
      V b.1 b.2 = V' b.1 b.2) (W : GField G (C.cellNum (n + 1))) :
    H.stepZeta ℓ hk g Ω V W = H.stepZeta ℓ hk g Ω V' W :=
  sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ H.zetaTerm_congr ℓ hk g Ω _ _ h W

end HistoryTests

/-! ### The locality of the field `eq:step-field` -/

namespace HistoryTests

variable {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} (H : HistoryTests C G)
  {n : ℕ} {ℓ : Label C n} {hk : n < C.k} {hLR : 27 < 8 * C.L * C.R (n + 1)}
  {W : Finset (Site C.size)} {V : Data G C.toScales} {g : ℝ} {Vo : GField G (C.cellNum n)}

section Region

variable {Ω : ℓ.newRegions hk} {w : (ℓ.stepCoordinateSets hLR Ω).coarse → G.carrier}

/-- **The field `eq:step-field` near a union of cells** (Core, `eq:step-field`,
`eq:fluctuation-coordinates`): if two fluctuations `A`, `A'` on `𝖻^*(Ω_{n+1})` agree at the bonds
which do not have both ends in a union `Y` of cells of `T^{(n+1)}`, the fields
`exp(i[g_n C A - h D̃(g_n C A)]) V^{(n)}_W` and the same at `A'` agree at every bond with no end in
`Y`.  Off `𝖻(Ω_{n+1})` both are `V^{out}_n`; at a bond of `𝖻^*(Ω_{n+1})` they are
`e^{i g_n A(b)} V^{(n)}_W(b)`; at the central bond `b_0(c)` of a bond `c` of `𝖼(Ω_{n+1})` they read
the fluctuation on the bonds of the two blocks of `c` only
(`linearisedForm_apply_unitCentralBond_congr`), and a bond there with both ends in `Y` would put an
end of `b_0(c)` in `Y` (`Scales.mem_bondsMeeting_of_blockPair`,
`Scales.centralBondAt_mem_bondsMeeting_iff`). -/
theorem stepField_apply_congr {Y : Finset (Site C.size)} (hY : (C.cells (n + 1) hk).IsUnion Y)
    {A A' : ℓ.regionUnitBonds Ω → LieSpace H.cubeTest.hG}
    (h : ∀ b (hb : b ∈ ℓ.regionUnitBonds Ω), (C.unitBond n hk).symm b ∉ C.bondsWithin n hk.le Y →
      A ⟨b, hb⟩ = A' ⟨b, hb⟩)
    {b : Fin 4 × Site (C.cellNum n)} (hb : b ∉ C.bondsMeeting n hk.le Y) :
    H.stepField ℓ hLR Ω W V g A w Vo b.1 b.2 = H.stepField ℓ hLR Ω W V g A' w Vo b.1 b.2 := by
  by_cases hbΩ : b ∈ C.bondsMeeting n hk.le ((C.r (n + 1) hk).unionSites Ω)
  swap
  · rw [H.stepField_apply_of_notMem hbΩ, H.stepField_apply_of_notMem hbΩ]
  have hfine := (ℓ.unitBond_mem_fine_stepCoordinateSets_iff hLR Ω).2 hbΩ
  have hstar := ℓ.starBonds_stepCoordinateSets hLR Ω
  -- the fluctuations scaled by `g` agree where `A` and `A'` do
  have hA : ∀ b' (hb' : b' ∈ (ℓ.stepCoordinateSets hLR Ω).starBonds),
      (C.unitBond n hk).symm b' ∉ C.bondsWithin n hk.le Y →
        H.stepScaledFluct ℓ hLR Ω g A ⟨b', hb'⟩ = H.stepScaledFluct ℓ hLR Ω g A' ⟨b', hb'⟩ :=
    fun b' hb' hY' ↦ by rw [stepScaledFluct, stepScaledFluct, h b' _ hY']
  rw [C.unitBond_apply] at hfine
  suffices key : linearisedForm H.cubeTest.hG H.cubeTest.r C.L (ℓ.stepCoordinateSets hLR Ω)
      (H.stepReference ℓ hLR Ω W V w Vo).toConfig (H.stepScaledFluct ℓ hLR Ω g A) b.1
        (b.2.cast (C.L_mul_cellNum_succ (j := n) (by omega)).symm) =
      linearisedForm H.cubeTest.hG H.cubeTest.r C.L (ℓ.stepCoordinateSets hLR Ω)
        (H.stepReference ℓ hLR Ω W V w Vo).toConfig (H.stepScaledFluct ℓ hLR Ω g A') b.1
          (b.2.cast (C.L_mul_cellNum_succ (j := n) (by omega)).symm) by
    rw [stepField, stepField, GField.cast_apply_eq, GField.cast_apply_eq, GField.glue_of_mem hfine,
      GField.glue_of_mem hfine, fluctCoord_apply, fluctCoord_apply, linearisedField,
      linearisedField]
    dsimp only
    rw [key]
  by_cases hs : (b.1, b.2.cast (C.L_mul_cellNum_succ (j := n) (by omega)).symm) ∈
      (ℓ.stepCoordinateSets hLR Ω).starBonds
  · rw [linearisedForm_apply_of_mem_starBonds _ _ hs, linearisedForm_apply_of_mem_starBonds _ _ hs,
      hA _ hs fun hw ↦ hb (C.bondsWithin_subset_bondsMeeting Y ?_)]
    have hsymm : (C.unitBond n hk).symm
        (b.1, b.2.cast (C.L_mul_cellNum_succ (j := n) (by omega)).symm) = b :=
      (C.unitBond n hk).symm_apply_apply b
    rwa [hsymm] at hw
  obtain ⟨c, hc, hcb⟩ : ∃ c ∈ (ℓ.stepCoordinateSets hLR Ω).coarse,
      unitCentralBond C.L c = (b.1, b.2.cast (C.L_mul_cellNum_succ (j := n) (by omega)).symm) := by
    by_contra hne
    push Not at hne
    exact hs (CoordinateSets.mem_starBonds.2 ⟨hfine, hne⟩)
  have hcb' : C.centralBondAt n hk c = b :=
    (C.unitBond n hk).injective ((C.unitBond_centralBondAt c).trans hcb)
  have key := linearisedForm_apply_unitCentralBond_congr H.cubeTest.hG H.cubeTest.r C.odd_L
    (C.three_le_cellNum_succ hk)
    (H.stepReference ℓ hLR Ω W V w Vo).toConfig hc (B := H.stepScaledFluct ℓ hLR Ω g A)
    (B' := H.stepScaledFluct ℓ hLR Ω g A') fun b' hb' hbc ↦ hA b' hb' fun hw ↦ hb ?_
  · rw [hcb] at key
    exact key
  rw [← hcb', Scales.centralBondAt_mem_bondsMeeting_iff hY]
  refine Scales.mem_bondsMeeting_of_blockPair hY (x := ((C.unitBond n hk).symm b').2) ?_
    (Scales.mem_bondsWithin.1 hw).1
  have : (C.unitBond n hk ((C.unitBond n hk).symm b')).2 = b'.2 := by rw [Equiv.apply_symm_apply]
  rw [C.unitBond_apply] at this
  dsimp only at this
  rw [this]
  exact hbc.1

/-- **`χ_n(X \ Ω^∼_{n+1})` at the field `eq:step-field` is its value at `V^{out}_n`** (Core,
`thm:step-identity`, where it stands before the integral over `A`): the field is `V^{out}_n` off
`𝖻(Ω_{n+1})` (`stepField_apply_of_notMem`), and the test reads it there only
(`regionTest_sdiff_unionSites_enlarge_congr`).  So it depends neither on `A` nor on `W`. -/
theorem regionTest_sdiff_unionSites_enlarge_stepField (X : Finset (Site C.size))
    (A : ℓ.regionUnitBonds Ω → LieSpace H.cubeTest.hG) :
    H.regionTest n hk.le (X \ (C.r (n + 1) hk).unionSites (enlarge Ω))
        (H.stepField ℓ hLR Ω W V g A w Vo) =
      H.regionTest n hk.le (X \ (C.r (n + 1) hk).unionSites (enlarge Ω)) Vo :=
  H.regionTest_sdiff_unionSites_enlarge_congr hk Ω X fun _ hb ↦ H.stepField_apply_of_notMem hb

end Region

/-! ### The inner fluctuation -/

section Inner

variable (σ : ℓ.StepChoice hk) {w : (ℓ.stepCoordinateSets hLR σ.region).coarse → G.carrier}
  {Λ : Finset (C.r (n + 1) hk).Idx} (Ain : σ.innerBonds Λ → LieSpace H.cubeTest.hG)
  (Aout : σ.outerBonds Λ → LieSpace H.cubeTest.hG)

/-- **The inner fluctuation changes the field `eq:step-field` near `Λ` only** (Core,
`def:step-operation`, `eq:step-field`): at `A = A^in + A^out` and at `A = A^out` the fields agree at
every bond with no end in the union `Λ` of cubes of `𝗋_{n+1}`; the two fluctuations differ at the
inner bonds `𝖻^*(Λ)` only (`stepField_apply_congr`).  No hypothesis on `Λ`. -/
theorem stepField_innerOuterFluct_apply_of_notMem {b : Fin 4 × Site (C.cellNum n)}
    (hb : b ∉ C.bondsMeeting n hk.le ((C.r (n + 1) hk).unionSites Λ)) :
    H.stepField ℓ hLR σ.region W V g (σ.innerOuterFluct H.cubeTest.hG Λ Ain Aout) w Vo b.1 b.2 =
      H.stepField ℓ hLR σ.region W V g (σ.innerOuterFluct H.cubeTest.hG Λ 0 Aout) w Vo b.1 b.2 := by
  refine H.stepField_apply_congr ((isUnion_unionSites _).of_dvd (C.cells_side_dvd_r hk))
    (fun b' hb' hΛ ↦ ?_) hb
  have hin : b' ∉ σ.innerBonds Λ := fun hin ↦ hΛ (Scales.mem_unitStarBondsIn.1
    (by rwa [Equiv.apply_symm_apply])).2
  rw [Label.StepChoice.innerOuterFluct_zero_left, Label.StepChoice.innerOuterFluct, Pi.add_apply,
    extendFluct_apply_of_notMem _ _ hin, zero_add]

/-- **`ζ(Ω^c_{n+1})` at the field `eq:step-field` does not depend on the inner fluctuation**
(Core, `def:step-operation`, where it stands under the integral over `A'`, outside the inner
integral), for a union `Λ ⊆ Ω^{∼-1}_{n+1}` of cubes of `𝗋_{n+1}`: the weight reads the field off
the bonds meeting `Ω^{∼-1}_{n+1}` only (`stepZeta_congr`), where the inner fluctuation does not
change it (`stepField_innerOuterFluct_apply_of_notMem`).  The Core's `Λ_{n+1}` lies in
`Ω^{∼-2}_{n+1}`. -/
theorem stepZeta_stepField_innerOuterFluct (hΛ : Λ ⊆ shrink 1 σ.region.1) (g' : ℝ)
    (W' : GField G (C.cellNum (n + 1))) :
    H.stepZeta ℓ hk g' σ.region
        (H.stepField ℓ hLR σ.region W V g (σ.innerOuterFluct H.cubeTest.hG Λ Ain Aout) w Vo) W' =
      H.stepZeta ℓ hk g' σ.region
        (H.stepField ℓ hLR σ.region W V g (σ.innerOuterFluct H.cubeTest.hG Λ 0 Aout) w Vo) W' :=
  H.stepZeta_congr ℓ hk g' _ (fun _ hb ↦ H.stepField_innerOuterFluct_apply_of_notMem σ Ain Aout
    fun hbΛ ↦ hb (C.bondsMeeting_mono (unionSites_mono hΛ) hbΛ)) W'

/-- **The weight `ζ(Ω^c_{n+1}) χ_n(Ω_n \ Ω^∼_{n+1}) e^{-g_n^{-2} 𝐆(Γ_{n+1}, V_n)}` at the field
`eq:step-field`** (Core, `thm:step-identity` for the weight, `def:step-operation`), for a union
`Λ ⊆ Ω^{∼-1}_{n+1}` of cubes of `𝗋_{n+1}`: the product of `ζ(Ω^c_{n+1})` at `A = A^out`, which
does not depend on the inner fluctuation (`stepZeta_stepField_innerOuterFluct`), of
`χ_n(Ω_n \ Ω^∼_{n+1})` at `V^{out}_n` (`regionTest_sdiff_unionSites_enlarge_stepField`), and of
the weight of the gauge fixing at the points `Γ_{n+1}` of `T^{(n+1)}` in `Ω_{n+1}`, which is read
in all of `Γ_{n+1}` and stays under the integral over `A^in`. -/
theorem stepFieldWeight_stepField_innerOuterFluct (hΛ : Λ ⊆ shrink 1 σ.region.1) (g' : ℝ)
    (W' : GField G (C.cellNum (n + 1))) :
    H.stepFieldWeight ℓ σ.region g'
        (H.stepField ℓ hLR σ.region W V g (σ.innerOuterFluct H.cubeTest.hG Λ Ain Aout) w Vo) W' =
      H.stepZeta ℓ hk g' σ.region
          (H.stepField ℓ hLR σ.region W V g (σ.innerOuterFluct H.cubeTest.hG Λ 0 Aout) w Vo) W' *
        H.regionTest n hk.le
          (ℓ.densityTestRegion \ (C.r (n + 1) hk).unionSites (enlarge σ.region.1)) Vo *
        Real.exp (-(1 / g' ^ 2) * H.𝔱.gaugeFixingFunction n hk
          ((C.cells (n + 1) hk).pointsIn ((C.r (n + 1) hk).unionSites σ.region))
          (H.stepField ℓ hLR σ.region W V g (σ.innerOuterFluct H.cubeTest.hG Λ Ain Aout) w
            Vo)) := by
  rw [stepFieldWeight, H.stepZeta_stepField_innerOuterFluct σ Ain Aout hΛ,
    regionTest_sdiff_unionSites_enlarge_stepField]

end Inner

end HistoryTests

end WilsonLoop

end CoreLean
