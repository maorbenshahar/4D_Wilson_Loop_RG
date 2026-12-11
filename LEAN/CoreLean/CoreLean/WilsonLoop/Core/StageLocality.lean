import CoreLean.WilsonLoop.Core.BoxWeightLocality
import CoreLean.WilsonLoop.Core.DataLocality
import CoreLean.WilsonLoop.Core.StageTests

/-!
# The groups of a stage move the data near their component only

The proof of `lem:r-decomposition` in the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`) lets the
groups `𝒢^X_j` of a small and old component `X` act on the functions of another component `Y`, and
concludes that they act trivially: "the groups of different components act on different bonds".
This file gives the two halves of that remark in the language of `Data.DependsOnBonds`
(`Core/DataBonds.lean`).

* **What `𝒢^X_j` moves.**  The transformation `ũ` of `u ∈ 𝒢^X_j` (`lem:stage-invariance`) is `1`
  off `W_j^{∼5}(X)`, hence off `X` for `h ≤ j < n`; it fixes the scales `> j`.  So it fixes the data
  on `B_Y = bondsUpTo n Y ∪ bondsFrom n`, the bonds of `Y` up to the scale `n` and all the bonds of
  the scales `≥ n` (`Label.readBonds`), for every other component `Y`: the bonds on which the
  functions of `Y` depend, as the locality of its factors shows.
* **What the stages of `Y` read.**  The bonds of a stage of `Y` (`def:preparatory-tests`) lie within
  `Y`, so the successive data `V^{(m)}` of `Y` (`def:successive-sequences`(ii)) carry agreement on
  `B_Y` to agreement on `B_Y`, by the locality of the averages (`lem:average`(ii)).

The separation of `X` and `Y` is only that distinct components are disjoint
(`Label.IsSmallOld.disjoint_unionSites`); the freeness `def:treated-components`(v) is not used.

## Main definitions

* `CoreLean.WilsonLoop.Label.readBonds`: the bonds `B_Y` on which the functions of a component `Y`
  depend, and on which the groups of the other components fix the data.

## Main statements

* `Scales.bondsMeeting_subset_bondsWithin`: the bonds of `T^{(i)}` with an end in `A` lie within a
  set `B ⊇ A` at the distance `≥ L^i` from the complement of `B`.
* `Label.bondsMeeting_oldNbhd_subset_bondsWithin` (for `i ≤ j + 1`, `W_j^{∼k}` in `W_j^{∼(k+1)}`),
  `Label.IsSmallOld.bondsMeeting_treatedBox_subset_bondsWithin` (for `i ≤ n`, `Λ_X` in `X`),
  `Label.IsSmallOld.bondsMeeting_stageDomain_subset_bondsWithin` (for `i ≤ j + 1`, `D_j` in `X`):
  the geometry of the bonds of the stages.
* `Label.stageBlockGauge_eq_one_of_notMem_oldNbhd`,
  `Label.IsSmallOld.stageBlockGauge_eq_one_of_notMem_unionSites`: the support of `ũ`.
* `Label.IsSmallOld.eqOn_stageGaugeTransform_readBonds`: `𝒢^X_j` fixes the data on `B_Y`, `Y ≠ X`.
* `Label.IsSmallOld.eqOn_stageNext`, `Label.IsSmallOld.eqOn_stageData`: the successive data of `Y`
  carry agreement on `B_Y` to agreement on `B_Y`.

## Implementation notes

* `Label.stageBlockGauge_eq_one_of_notMem_of_isUnion` is the common form of the support lemmas:
  `Label.IsSmallOld.stageBlockGauge_eq_one_of_notMem` (`Core/StageInvariance.lean`, the support in
  `Ω''_{j+1}`) is its case `Z = Ω''_{j+1}`, and belongs to be restated through it.
* `Scales.bondsMeeting_subset_bondsWithin` generalises the argument of
  `Label.IsSmallOld.treatedBoxBonds_subset_bondsWithin` (`Core/BoxWeightLocality.lean`), the case
  `i = n` of `Label.IsSmallOld.bondsMeeting_treatedBox_subset_bondsWithin`, which belongs to be
  restated through it.

## References

* Core, `def:treated-components`, `def:successive-sequences`, `def:preparatory-tests`,
  `lem:stage-invariance`, `lem:average`(ii), `lem:r-decomposition`.
-/

open Finset

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ}

/-! ### Bonds near a set -/

namespace Scales

variable {S : Scales}

/-- **The bonds of `T^{(i)}` with an end in `A` lie within `B`** if `A ⊆ B` and `A` is at the
distance `≥ L^i`, the side of the cells of `T^{(i)}`, from the complement of `B`. -/
theorem bondsMeeting_subset_bondsWithin {i : ℕ} (hi : i ≤ S.k) {A B : Finset (Site S.size)}
    {D : ℕ} (hAB : A ⊆ B) (hD : DistGE D A Bᶜ) (hside : S.L ^ i ≤ D) :
    S.bondsMeeting i hi A ⊆ S.bondsWithin i hi B := by
  have hd (b : Fin 4 × Site (S.cellNum i)) :
      Blocks.dinf ((S.cells i hi).centre b.2) ((S.cells i hi).centre (b.2 + unit _ b.1)) ≤
        S.L ^ i :=
    (S.cells i hi).dinf_centre_add_unit_le b.2 b.1
  have hin {x y : Site S.size} (hx : x ∈ A) (hxy : Blocks.dinf x y ≤ S.L ^ i) : y ∈ B := by
    by_contra hy
    have h1 := hD x hx y (mem_compl.2 hy)
    have h2 : 0 < S.L ^ i := (S.cells i hi).side_pos
    omega
  intro b hb
  rw [mem_bondsWithin]
  rcases mem_bondsMeeting.1 hb with h | h
  · exact ⟨hAB h, hin h (hd b)⟩
  · exact ⟨hin h (by rw [Blocks.dinf_comm]; exact hd b), hAB h⟩

end Scales

namespace Label

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : OperationParams}
  {X Y : Finset (C.pi n ℓ.ord_le).Idx}

/-- **The bonds of `T^{(i)}`, `i ≤ j + 1`, with an end in `W_j^{∼k}` lie within `W_j^{∼(k+1)}`**:
one layer of cubes of `𝗋_{j+1}`, of side `M R_{j+1} L^{j+1} ≥ L^i`, separates the two sets
(`distGE_oldNbhd`). -/
theorem bondsMeeting_oldNbhd_subset_bondsWithin {i j : ℕ} (hi : i ≤ C.k) (hij : i ≤ j + 1)
    (k : ℕ) :
    C.bondsMeeting i hi (ℓ.oldNbhd X j k) ⊆ C.bondsWithin i hi (ℓ.oldNbhd X j (k + 1)) := by
  by_cases hj : j < n
  · refine Scales.bondsMeeting_subset_bondsWithin hi (oldNbhd_mono k.le_succ)
      (distGE_oldNbhd hj k 1) ?_
    have := C.L_pos
    rw [one_mul]
    exact (Nat.pow_le_pow_right C.L_pos hij).trans
      (Nat.le_mul_of_pos_left _ (by simp only [CubeSystem.M, CubeSystem.R]; positivity))
  · simp [oldNbhd, hj]

/-- `D_j = ∅` for `j < h`: below the old order the reduced domains are those of the label. -/
theorem stageDomain_eq_empty_of_lt {j : ℕ} (hj : j < P.oldOrder n) : ℓ.stageDomain P X j = ∅ := by
  rw [stageDomain, reducedΩ_of_le_oldOrder hj, Finset.sdiff_self, inter_empty]

/-- `D_j = ∅` for `j ≥ n`: there is no reduced domain above the scale `n`. -/
theorem stageDomain_eq_empty_of_le {j : ℕ} (hj : n ≤ j) : ℓ.stageDomain P X j = ∅ := by
  rw [stageDomain, reducedΩ_of_gt (by omega), empty_sdiff, inter_empty]

namespace IsSmallOld

variable (hX : ℓ.IsSmallOld P X)
include hX

/-- **`D_j ⊂ W_j^{∼8}`** for every `j`: `D_j ⊂ X \ Ω_{j+1} = W_j^{∼8}` for `h ≤ j < n`
(`def:treated-components`(iii)), and `D_j = ∅` otherwise. -/
theorem stageDomain_subset_oldNbhd (j : ℕ) : ℓ.stageDomain P X j ⊆ ℓ.oldNbhd X j 8 := by
  rcases lt_or_ge j (P.oldOrder n) with hj | hj
  · simp [stageDomain_eq_empty_of_lt hj]
  rcases lt_or_ge j n with hjn | hjn
  · rw [← hX.sdiff_Ω j hj hjn]
    exact fun x hx ↦ mem_sdiff.2 ⟨(mem_inter.1 hx).1, (mem_sdiff.1 (mem_inter.1 hx).2).2⟩
  · simp [stageDomain_eq_empty_of_le hjn]

/-- **The bonds of `T^{(i)}`, `i ≤ j + 1`, with an end in `D_j` lie within `X`** (Core,
`def:preparatory-tests`): they lie within `W_j^{∼9} ⊂ X`. -/
theorem bondsMeeting_stageDomain_subset_bondsWithin {i j : ℕ} (hi : i ≤ C.k) (hij : i ≤ j + 1) :
    C.bondsMeeting i hi (ℓ.stageDomain P X j) ⊆
      C.bondsWithin i hi ((C.pi n ℓ.ord_le).unionSites X) := by
  rcases lt_or_ge j (P.oldOrder n) with hj | hj
  · simp [stageDomain_eq_empty_of_lt hj]
  rcases lt_or_ge j n with hjn | hjn
  · exact (Scales.bondsMeeting_mono (hX.stageDomain_subset_oldNbhd j)).trans
      ((bondsMeeting_oldNbhd_subset_bondsWithin hi hij 8).trans
        (Scales.bondsWithin_mono (hX.oldNbhd_subset_unionSites hj hjn (by norm_num))))
  · simp [stageDomain_eq_empty_of_le hjn]

/-- **The bonds `𝖼(D_j)` of `T^{(j+1)}` lie within `X`.** -/
theorem stageCoarseBonds_subset_bondsWithin (j : ℕ) (hj : j < n) :
    ℓ.stageCoarseBonds P X j hj ⊆
      C.bondsWithin (j + 1) (hj.trans_le ℓ.ord_le) ((C.pi n ℓ.ord_le).unionSites X) :=
  sdiff_subset.trans (hX.bondsMeeting_stageDomain_subset_bondsWithin _ le_rfl)

/-- **The bonds `𝖻(D_j)` of `T^{(j)}` lie within `X`.** -/
theorem stageFineBonds_subset_bondsWithin (j : ℕ) (hj : j < n) :
    ℓ.stageFineBonds P X j hj ⊆
      C.bondsWithin j (hj.trans_le ℓ.ord_le).le ((C.pi n ℓ.ord_le).unionSites X) :=
  sdiff_subset.trans (hX.bondsMeeting_stageDomain_subset_bondsWithin _ j.le_succ)

/-- **The bonds `D*_j` of `T^{(j)}` lie within `X`.** -/
theorem stageStarBonds_subset_bondsWithin (j : ℕ) (hj : j < n) :
    ℓ.stageStarBonds P X j hj ⊆
      C.bondsWithin j (hj.trans_le ℓ.ord_le).le ((C.pi n ℓ.ord_le).unionSites X) :=
  (stageStarBonds_subset j hj).trans (hX.stageFineBonds_subset_bondsWithin j hj)

/-- **The bonds of `T^{(i)}`, `i ≤ n`, with an end in `Λ_X` lie within `X`**: `Λ_X` is at the
distance `10 M R_n L^n ≥ L^i` from the complement of `X` (`distGE_treatedBox_compl`). -/
theorem bondsMeeting_treatedBox_subset_bondsWithin {i : ℕ} (hi : i ≤ C.k) (hin : i ≤ n) :
    C.bondsMeeting i hi (ℓ.treatedBox P X) ⊆
      C.bondsWithin i hi ((C.pi n ℓ.ord_le).unionSites X) := by
  refine Scales.bondsMeeting_subset_bondsWithin hi hX.treatedBox_subset_unionSites
    hX.distGE_treatedBox_compl ?_
  have := C.L_pos
  calc C.L ^ i ≤ C.L ^ n := Nat.pow_le_pow_right C.L_pos hin
    _ ≤ C.M * C.R n * C.L ^ n :=
      Nat.le_mul_of_pos_left _ (by simp only [CubeSystem.M, CubeSystem.R]; positivity)
    _ ≤ 10 * (C.M * C.R n * C.L ^ n) := Nat.le_mul_of_pos_left _ (by norm_num)

end IsSmallOld

/-! ### The bonds read by the functions of a component -/

variable (ℓ) in
/-- **The bonds `B_Y` on which the functions of a component `Y` depend**: the bonds of the scales
`≤ n` with both end-centres in `Y`, and all the bonds of the scales `≥ n`.  That the functions of
`Y` read them only is shown factor by factor (the stage factors, `𝗀_jψ_j`, `θ̄_j`, `φ_Λ`); the groups of
the other components fix the data on them (`Label.IsSmallOld.eqOn_stageGaugeTransform_readBonds`).
This formalises the "different bonds" of the Core in the proof of `lem:r-decomposition`.  Not to be
confused with `DensityTerm.componentBonds` (`Core/ComponentForm.lean`), the bonds of `T^{(n)}`
which meet a component of a term and are not Haar distributed (`def:density`(iv)). -/
def readBonds (Y : Finset (C.pi n ℓ.ord_le).Idx) : Set C.toScales.Bond :=
  C.bondsUpTo n ((C.pi n ℓ.ord_le).unionSites Y) ∪ C.bondsFrom n

theorem bondsUpTo_subset_readBonds {m : ℕ} (hm : m ≤ n) :
    C.bondsUpTo m ((C.pi n ℓ.ord_le).unionSites Y) ⊆ ℓ.readBonds Y :=
  (Scales.bondsUpTo_mono hm Subset.rfl).trans Set.subset_union_left

theorem bondsFrom_subset_readBonds : C.bondsFrom n ⊆ ℓ.readBonds Y :=
  Set.subset_union_right

/-! ### The support of `ũ` -/

variable {G : GaugeGroup N}

/-- **`ũ` is `1` off a union of cells of `T^{(j+1)}` containing `D_j ∩ W_j^{∼5}`**: it is `u` on the
blocks of order one of `T^{(j)}` of the points of `𝖯_j`, which lie in `D_j ∩ W_j^{∼5}`. -/
theorem stageBlockGauge_eq_one_of_notMem_of_isUnion {j : ℕ} {hj : j < n}
    {Z : Finset (Site C.size)} (hZ : (C.cells (j + 1) (hj.trans_le ℓ.ord_le)).IsUnion Z)
    (hDZ : ℓ.stageDomain P X j ∩ ℓ.oldNbhd X j 5 ⊆ Z)
    (u : ℓ.stageGaugeSites P X j hj → G.carrier) {x : Site C.size} (hx : x ∉ Z) :
    ℓ.stageBlockGauge P X j hj u x = 1 := by
  have hk : j + 1 ≤ C.k := hj.trans_le ℓ.ord_le
  by_contra h
  have hz : (C.cells j (by omega)).cubeOf x ∈ ℓ.stageGaugeSites P X j hj := by
    by_contra hz
    exact h (Function.extend_apply' _ _ _ fun ⟨a, ha⟩ ↦ hz (ha ▸ a.2))
  have hy := Finset.mem_filter.1 (Scales.mem_offCentrePoints.1 hz).1
  rw [CubeGrid.parent_cubeOf (Scales.cells_side_dvd_cells (by omega) hk j.le_succ)] at hy
  exact hx ((hZ.mem_iff_centre x).2 (hDZ hy.2))

/-- **`ũ` is `1` off `W_j^{∼5}`** (Core, `lem:stage-invariance`), for every `j < n`. -/
theorem stageBlockGauge_eq_one_of_notMem_oldNbhd {j : ℕ} {hj : j < n}
    (u : ℓ.stageGaugeSites P X j hj → G.carrier) {x : Site C.size}
    (hx : x ∉ ℓ.oldNbhd X j 5) : ℓ.stageBlockGauge P X j hj u x = 1 :=
  stageBlockGauge_eq_one_of_notMem_of_isUnion
    ((isUnion_oldNbhd hj 5).of_dvd (C.cells_side_dvd_r _)) inter_subset_right u hx

/-- **`ũ` is `1` off `X`** for `h ≤ j < n`, `n₀ < j` included: `W_j^{∼5} ⊂ X`. -/
theorem IsSmallOld.stageBlockGauge_eq_one_of_notMem_unionSites (hX : ℓ.IsSmallOld P X) {j : ℕ}
    {hj : j < n} (hhj : P.oldOrder n ≤ j) (u : ℓ.stageGaugeSites P X j hj → G.carrier)
    {x : Site C.size} (hx : x ∉ (C.pi n ℓ.ord_le).unionSites X) :
    ℓ.stageBlockGauge P X j hj u x = 1 :=
  stageBlockGauge_eq_one_of_notMem_oldNbhd u fun h ↦
    hx (hX.oldNbhd_subset_unionSites hhj hj (by norm_num) h)

/-! ### What `𝒢^X_j` moves -/

/-- **`𝒢^X_j` fixes the data on the bonds in a set disjoint from `W_j^{∼5}`**, at every scale. -/
theorem eqOn_stageGaugeTransform_bondsUpTo {j : ℕ} {hj : j < n}
    (u : ℓ.stageGaugeSites P X j hj → G.carrier) (W : Data G C.toScales) (m : ℕ)
    {Z : Finset (Site C.size)} (hZ : Disjoint Z (ℓ.oldNbhd X j 5)) :
    Set.EqOn (ℓ.stageGaugeTransform P X j hj u W).toBond W.toBond (C.bondsUpTo m Z) :=
  Data.eqOn_gauge_bondsUpTo W fun _ hx ↦
    stageBlockGauge_eq_one_of_notMem_oldNbhd u (disjoint_left.1 hZ hx)

/-- **`𝒢^X_j` fixes the data of the scales `> j`.** -/
theorem eqOn_stageGaugeTransform_bondsFrom {j : ℕ} {hj : j < n}
    (u : ℓ.stageGaugeSites P X j hj → G.carrier) (W : Data G C.toScales) :
    Set.EqOn (ℓ.stageGaugeTransform P X j hj u W).toBond W.toBond (C.bondsFrom (j + 1)) :=
  fun b hb ↦ by simp only [Data.toBond_apply, stageGaugeTransform_apply_of_lt u W hb]

/-- **`𝒢^X_j` fixes the data on the bonds `B_Y` of a second component `Y`** (Core, the proof of
`lem:r-decomposition`: "the groups of different components acting on different bonds"), for
`h ≤ j < n`, `n₀ < j` included.  The separation is that distinct components are disjoint
(`IsSmallOld.disjoint_unionSites`). -/
theorem IsSmallOld.eqOn_stageGaugeTransform_readBonds (hX : ℓ.IsSmallOld P X)
    (hY : ℓ.IsSmallOld P Y) (hXY : X ≠ Y) {j : ℕ} {hj : j < n} (hhj : P.oldOrder n ≤ j)
    (u : ℓ.stageGaugeSites P X j hj → G.carrier) (W : Data G C.toScales) :
    Set.EqOn (ℓ.stageGaugeTransform P X j hj u W).toBond W.toBond (ℓ.readBonds Y) := by
  refine Set.EqOn.union (eqOn_stageGaugeTransform_bondsUpTo u W n ?_)
    ((eqOn_stageGaugeTransform_bondsFrom u W).mono (Scales.bondsFrom_anti hj))
  exact (hX.disjoint_unionSites hY hXY).symm.mono_right
    (hX.oldNbhd_subset_unionSites hhj hj (by norm_num))

/-- **A function which reads `B_Y` only is invariant under `𝒢^X_j`, `X ≠ Y`** (Core, the proof of
`lem:r-decomposition`), for `h ≤ j < n`. -/
theorem IsSmallOld.apply_stageGaugeTransform_eq_of_dependsOnBonds {α : Type*}
    {F : Data G C.toScales → α} (hF : Data.DependsOnBonds F (ℓ.readBonds Y))
    (hX : ℓ.IsSmallOld P X) (hY : ℓ.IsSmallOld P Y) (hXY : X ≠ Y) {j : ℕ} {hj : j < n}
    (hhj : P.oldOrder n ≤ j) (u : ℓ.stageGaugeSites P X j hj → G.carrier)
    (W : Data G C.toScales) : F (ℓ.stageGaugeTransform P X j hj u W) = F W :=
  hF (hX.eqOn_stageGaugeTransform_readBonds hY hXY hhj u W)

/-! ### The successive data of a component read the bonds in it -/

variable [CompactSpace G.carrier] {r : ℝ} {hr : G.IsLogRadius r}

/-- **The passage to the next data of `X` carries agreement on every set `B` of bonds which contains
the bonds in `X` of the scales `≤ j` to agreement on `B`** (Core, `def:successive-sequences`(ii),
`lem:average`(ii)): it changes the data on the bonds of `𝖼(D_j)` only, which lie within `X`, to the
averages of `V_j`, which read `V_j` on the bonds in `X` only (`stepAverage_apply_congr`). -/
theorem IsSmallOld.eqOn_stageNext (hX : ℓ.IsSmallOld P X) {j : ℕ} {hj : j < n}
    {B : Set C.toScales.Bond} (hB : C.bondsUpTo j ((C.pi n ℓ.ord_le).unionSites X) ⊆ B)
    {W W' : Data G C.toScales} (h : Set.EqOn W.toBond W'.toBond B) :
    Set.EqOn (ℓ.stageNext P X hr j hj W).toBond (ℓ.stageNext P X hr j hj W').toBond B := by
  rintro ⟨i, μ, y⟩ hb
  simp only [Data.toBond_apply]
  by_cases hi : i = j + 1
  · subst hi
    by_cases hc : (μ, y) ∈ ℓ.stageCoarseBonds P X j hj
    · rw [stageNext_of_mem _ hc, stageNext_of_mem _ hc]
      obtain ⟨hy, hy'⟩ := Scales.mem_bondsWithin.1 (hX.stageCoarseBonds_subset_bondsWithin j hj hc)
      have hV : EqOnBondsIn ((C.cells j (hj.trans_le ℓ.ord_le).le).pointsIn
          ((C.pi n ℓ.ord_le).unionSites X)) (W j) (W' j) := fun b hb ↦
        h (hB (a := ⟨j, b⟩) ⟨(hj.trans_le ℓ.ord_le).le, le_rfl, hb⟩)
      exact stepAverage_apply_congr hr ℓ.ord_le (hX.isUnion_r.of_dvd (C.cells_side_dvd_r _))
        hj hy hy' (eqOnBondsIn_toConfig_iff.2 hV)
    · rw [stageNext_of_notMem _ hc, stageNext_of_notMem _ hc]
      exact h hb
  · rw [stageNext_of_ne _ hi, stageNext_of_ne _ hi]
    exact h hb

/-- **The successive data `V^{(m)}` of `X` carry agreement on every set `B` of bonds which contains
the bonds in `X` of the scales `≤ n` to agreement on `B`** (Core, `def:successive-sequences`(ii),
`lem:average`(ii)); for instance on `B_X` (`Label.readBonds`). -/
theorem IsSmallOld.eqOn_stageData (hX : ℓ.IsSmallOld P X) {B : Set C.toScales.Bond}
    (hB : C.bondsUpTo n ((C.pi n ℓ.ord_le).unionSites X) ⊆ B) {V V' : Data G C.toScales}
    (h : Set.EqOn V.toBond V'.toBond B) (m : ℕ) :
    Set.EqOn (ℓ.stageData P X hr V m).toBond (ℓ.stageData P X hr V' m).toBond B := by
  induction m with
  | zero => exact h
  | succ m ih =>
    by_cases hm : P.oldOrder n + m < n
    · rw [stageData_succ hm, stageData_succ hm]
      exact hX.eqOn_stageNext ((Scales.bondsUpTo_mono hm.le Subset.rfl).trans hB) ih
    · rw [stageData_succ_of_not_lt hm, stageData_succ_of_not_lt hm]
      exact ih

/-- **A function of the successive data `V^{(m)}` of `X` which reads a set `B` of bonds containing
the bonds in `X` of the scales `≤ n` only, as a function of `V`, reads `B` only.** -/
theorem IsSmallOld.dependsOnBonds_comp_stageData {α : Type*} (hX : ℓ.IsSmallOld P X)
    {B : Set C.toScales.Bond} (hB : C.bondsUpTo n ((C.pi n ℓ.ord_le).unionSites X) ⊆ B)
    {F : Data G C.toScales → α} (hF : Data.DependsOnBonds F B) (m : ℕ) :
    Data.DependsOnBonds (fun V ↦ F (ℓ.stageData P X hr V m)) B :=
  hF.comp_data fun _ _ h ↦ hX.eqOn_stageData hB h m

end Label

end WilsonLoop

end CoreLean
