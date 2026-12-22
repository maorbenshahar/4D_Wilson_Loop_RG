import CoreLean.WilsonLoop.Core.BoxFluctuation

/-!
# The ends of the bonds of `T^r_0` and `𝐁₀`, and `χ'` under the gauge of `u₀`

The bonds of the tree `T^r_0` and of `𝐁₀` of `def:box-fluctuation` (`Core/BoxFluctuation.lean`)
have their ends in `Λ_X` at points of the layers in `P_0 \ P_{N+1}`: a bond of the layer `n - q`
with an end in `P_{q+1}` has this end at a point of `T^{(n-q-1)}` in the shell
`P_{q+1} \ P_{q+2}`, and the ends of the bonds at the roots lie outside `Λ_X` or in the shell
before, by the margins of `lem:reduced-regions`.  Hence a gauge transformation trivial off `Λ_X`,
such as `u₀` of `prop:box-background`(iv), acts on `χ'` as one trivial off the points of the
layers, under which `χ'` does not change.

## Main results

* `CoreLean.WilsonLoop.Label.IsSmallOld.centre_mem_boxVertices_of_mem`: the ends in `Λ_X` of the
  bonds of `T^r_0` and `𝐁₀` are points of the layers.
* `CoreLean.WilsonLoop.Label.IsSmallOld.boxFluctuationTest_gauge_reference_of_treatedBox`,
  `CoreLean.WilsonLoop.Label.IsSmallOld.boxFluctuationTest_averages_gauge`: `χ'` does not change
  under the gauge transformations of the reference data, or of the field before its averages are
  taken, which are trivial off `Λ_X`.

## Implementation notes

The membership is local: it uses the rule of the trees (`shellTree`) and the margins of
`lem:reduced-regions` in the metric of the torus, and needs no hypothesis that `Λ_X` does not wrap
around the torus.

## References

* Core, `def:box-fluctuation`(i), (iii), (iv) and the remark after it, `prop:box-background`(iv),
  `lem:reduced-regions`.
-/

open MeasureTheory Finset

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ}

namespace Label

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {G : GaugeGroup N} [CompactSpace G.carrier]

/-! ### The ends of the bonds of `T^r_0` and `𝐁₀` -/

namespace IsSmallOld

variable {P : OperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : ℓ.IsSmallOld P X)
  (hL : 28 ≤ C.L)

private theorem mem_boxVertices_of_mem_boxShell (hX : ℓ.IsSmallOld P X) {i : ℕ} (hi : i ≤ C.k)
    (hh : P.oldOrder n ≤ i) (hin : i ≤ n) {z : Site (C.cellNum i)}
    (hx : (C.cells i hi).centre z ∈ ℓ.boxShell P X (n - i))
    (hxout : (C.cells i hi).centre z ∉ ℓ.boxShell P X (P.depth + 1)) :
    (C.cells i hi).centre z ∈ ℓ.boxVertices P X := by
  have hN : P.depth ≤ n := hX.isActive.depth_lt.le
  have hle : n - i ≤ P.depth := by unfold OperationParams.oldOrder at hh; omega
  have hstep : ∀ d, n - i ≤ d → (C.cells i hi).centre z ∉ ℓ.boxShell P X (d + 1) →
      ∃ q, n - i ≤ q ∧ q ≤ d ∧ (C.cells i hi).centre z ∈ ℓ.boxShell P X q ∧
        (C.cells i hi).centre z ∉ ℓ.boxShell P X (q + 1) := by
    intro d
    induction d with
    | zero =>
      intro h0 hout
      have hni : n - i = 0 := by omega
      exact ⟨0, h0, le_rfl, hni ▸ hx, hout⟩
    | succ d ih =>
      intro hd hout
      by_cases hmem : (C.cells i hi).centre z ∈ ℓ.boxShell P X (d + 1)
      · exact ⟨d + 1, hd, le_rfl, hmem, hout⟩
      · rcases hd.eq_or_lt with heq | hlt
        · exact (hmem (heq ▸ hx)).elim
        · obtain ⟨q, hq1, hq2, hq3, hq4⟩ := ih (by omega) hmem
          exact ⟨q, hq1, by omega, hq3, hq4⟩
  obtain ⟨q, hq1, hq2, hqin, hqout⟩ := hstep P.depth hle hxout
  set j := n - q
  have hjh : P.oldOrder n ≤ j := by unfold OperationParams.oldOrder; omega
  have hji : j ≤ i := by omega
  have hjn : j ≤ n := hji.trans hin
  have hj : j ≤ C.k := hji.trans hi
  have hnj : n - j = q := by omega
  have hmul : ∀ μ, Blocks.IsMul (C.cells j hj).side ((C.cells i hi).centre z μ) := fun μ ↦ by
    have hside : (C.cells i hi).side = (C.cells j hj).side * C.L ^ (i - j) := by
      simp only [Scales.cells_side, ← pow_add, Nat.add_sub_of_le hji]
    exact Blocks.IsMul.of_mul (l := C.L ^ (i - j)) (hside ▸ (C.cells i hi).isMul_centre z μ)
  obtain ⟨y, hy⟩ := CubeGrid.mem_range_centre_iff.2 hmul
  rw [← hy]
  exact ℓ.centre_mem_boxVertices P X hj hjh hjn (by rw [hy, hnj]; exact hqin)
    (by rw [hy, hnj]; exact hqout)

private theorem distGE_boxShell_succ (hX : ℓ.IsSmallOld P X) (hL : 28 ≤ C.L) {q : ℕ}
    (hq : q ≤ P.depth) :
    DistGE (C.L ^ (n - q) + 1) (ℓ.boxShell P X (q + 1)) (ℓ.boxShell P X q)ᶜ := by
  have hN : P.depth < n := hX.isActive.depth_lt
  have h1 : 1 ≤ P.depth := P.one_le_depth
  have h2 : P.baseOrder C n + 1 < n := hX.isActive.baseOrder_add_one_lt
  have hM : C.L ^ 2 ≤ C.M := by
    rw [CubeSystem.M]
    exact Nat.pow_le_pow_right C.L_pos (by have := C.eM₂_add_two_le; omega)
  have hLpos : 0 < C.L := C.L_pos
  rcases Nat.eq_zero_or_pos q with rfl | hqpos
  · rw [boxShell_of_pos_of_le ℓ X Nat.one_pos h1, boxShell_zero, Nat.sub_zero,
      Nat.sub_add_cancel (by omega), hX.reducedRegion_self, Label.treatedBox]
    have hd := distGE_oldNbhd (ℓ := ℓ) (X := X) (j := P.baseOrder C n) (by omega) 3 1
    rw [one_mul, hX.M_mul_R_mul_pow_baseOrder_succ_eq] at hd
    refine hd.mono ?_ Subset.rfl Subset.rfl
    have hp : 0 < C.L ^ n := pow_pos hLpos n
    have hM2 : 2 ≤ C.M := (by nlinarith : 2 ≤ C.L ^ 2).trans hM
    nlinarith
  rcases hq.lt_or_eq with hqlt | rfl
  · rw [boxShell_of_pos_of_le ℓ X (Nat.succ_pos q) hqlt, boxShell_of_pos_of_le ℓ X hqpos hqlt.le,
      show n - (q + 1) + 1 = n - q by omega]
    have hd := hX.distGE_reducedRegion_succ hL (j := n - q)
      (by unfold OperationParams.oldOrder; omega) (by omega)
    refine hd.mono ?_ Subset.rfl Subset.rfl
    have hp : 0 < C.L ^ (n - q) := pow_pos hLpos _
    have hM1 : 1 ≤ C.M := (Nat.one_le_pow _ _ hLpos).trans hM
    nlinarith
  · rw [boxShell_of_depth_lt ℓ X (Nat.lt_succ_self _), boxShell_of_pos_of_le ℓ X hqpos le_rfl]
    have hlt : P.oldOrder n < P.oldOrder n + 1 := Nat.lt_succ_self _
    have hle : P.oldOrder n + 1 ≤ P.baseOrder C n := hX.isActive.oldOrder_lt_baseOrder
    have heq : n - P.depth + 1 = P.oldOrder n + 1 := rfl
    rw [heq, reducedRegion_of_le_baseOrder hlt hle (by omega), Nat.add_sub_cancel]
    have hd := distGE_oldNbhd (ℓ := ℓ) (X := X) (j := P.oldOrder n) (by omega) 1 2
    refine hd.mono ?_ Subset.rfl Subset.rfl
    have hR : 1 ≤ C.R (P.oldOrder n + 1) := Nat.one_le_pow _ _ hLpos
    have hM1 : 1 ≤ C.M := (Nat.one_le_pow _ _ hLpos).trans hM
    have hpow : C.L ^ (n - P.depth) ≤ C.L ^ (P.oldOrder n + 1) :=
      Nat.pow_le_pow_right hLpos (by unfold OperationParams.oldOrder; omega)
    have hp : 0 < C.L ^ (P.oldOrder n + 1) := pow_pos hLpos _
    have h1' : C.L ^ (P.oldOrder n + 1) ≤
        C.M * C.R (P.oldOrder n + 1) * C.L ^ (P.oldOrder n + 1) := by
      have : 1 ≤ C.M * C.R (P.oldOrder n + 1) := Nat.mul_pos hM1 hR
      nlinarith
    omega

private theorem distGE_boxShell_succ_coarse (hX : ℓ.IsSmallOld P X) (hL : 28 ≤ C.L) {q : ℕ}
    (hq : q < P.depth) :
    DistGE (C.L ^ (n - q) + 1) (ℓ.boxShell P X (q + 2)) (ℓ.boxShell P X (q + 1))ᶜ := by
  have hN : P.depth < n := hX.isActive.depth_lt
  have h2 : P.baseOrder C n + 1 < n := hX.isActive.baseOrder_add_one_lt
  have hLpos : 0 < C.L := C.L_pos
  have hM : C.L ≤ C.M := by
    rw [CubeSystem.M]
    exact le_trans (by simp : C.L ≤ C.L ^ 1)
      (Nat.pow_le_pow_right hLpos (show 1 ≤ C.eM by have := C.eM₂_add_two_le; omega))
  rcases (show q + 1 ≤ P.depth by omega).lt_or_eq with hq1 | hq1
  · rw [boxShell_of_pos_of_le ℓ X (by omega) hq1, boxShell_of_pos_of_le ℓ X (by omega) hq1.le,
      show n - (q + 2) + 1 = n - (q + 1) by omega, show n - (q + 1) + 1 = n - q by omega]
    have hd := hX.distGE_reducedRegion_succ hL (j := n - (q + 1))
      (by unfold OperationParams.oldOrder; omega) (by omega)
    rw [show n - (q + 1) + 1 = n - q by omega] at hd
    refine hd.mono ?_ Subset.rfl Subset.rfl
    have hpow : C.L ^ (n - q) = C.L * C.L ^ (n - (q + 1)) := by
      rw [← pow_succ', show n - (q + 1) + 1 = n - q by omega]
    rw [hpow]
    have hp : 0 < C.L ^ (n - (q + 1)) := pow_pos hLpos _
    nlinarith
  · rw [show q + 2 = P.depth + 1 by omega, hq1,
      boxShell_of_depth_lt ℓ X (Nat.lt_succ_self _),
      boxShell_of_pos_of_le ℓ X P.one_le_depth le_rfl]
    have hlt : P.oldOrder n < P.oldOrder n + 1 := Nat.lt_succ_self _
    have hle : P.oldOrder n + 1 ≤ P.baseOrder C n := hX.isActive.oldOrder_lt_baseOrder
    have heq : n - P.depth + 1 = P.oldOrder n + 1 := rfl
    rw [heq, reducedRegion_of_le_baseOrder hlt hle (by omega), Nat.add_sub_cancel]
    have hd := distGE_oldNbhd (ℓ := ℓ) (X := X) (j := P.oldOrder n) (by omega) 1 2
    refine hd.mono ?_ Subset.rfl Subset.rfl
    have hR : 1 ≤ C.R (P.oldOrder n + 1) := Nat.one_le_pow _ _ hLpos
    have hM1 : 1 ≤ C.M := (by omega : 1 ≤ C.L).trans hM
    have heqn : n - q = P.oldOrder n + 1 := by unfold OperationParams.oldOrder; omega
    rw [heqn]
    have hp : 0 < C.L ^ (P.oldOrder n + 1) := pow_pos hLpos _
    have h1' : C.L ^ (P.oldOrder n + 1) ≤
        C.M * C.R (P.oldOrder n + 1) * C.L ^ (P.oldOrder n + 1) := by
      have : 1 ≤ C.M * C.R (P.oldOrder n + 1) := Nat.mul_pos hM1 hR
      nlinarith
    omega

/-- **The ends in `Λ_X` of the bonds of `T^r_0` and of `𝐁₀` are points of the layers** (Core,
`def:box-fluctuation`(i), (iii) and the remark after it): the centre of such an end lies in
`boxVertices`.  A bond of the layer `n - q` with an end in `P_{q+1}` has this end at a point of
`T^{(n-q)}`, which is a point of `T^{(n-q-1)}` in the shell `P_{q+1} \ P_{q+2}` (the centres of the
cells of `T^{(i)}` are centres of cells of `T^{(i-1)}`); the bonds of `𝐁₀` have no end in
`P_{N+1}`; the end of the bond at the root which is not in `P_1` lies outside `Λ_X`, and the end of
`e_q` outside `P_q` lies in `P_{q-1} \ P_q`, by the margins of `lem:reduced-regions`.  With it, the
gauge transformation `u₀` of `prop:box-background`(iv), which is trivial off `Λ_X`, acts on
`χ'` as one trivial off the points of the layers
(`IsSmallOld.boxFluctuationTest_gauge_reference_of_treatedBox`).  It does not need that `Λ_X`
does not wrap around the torus, unlike the proof of `existsUnique_isBoxTreeGauge`: it is local, a
membership which follows from the rule of the trees and the margins of `lem:reduced-regions` in
the metric of the torus. -/
theorem centre_mem_boxVertices_of_mem (R : SignedPerm (Fin 4)) {i : ℕ} (hi : i ≤ C.k)
    {b : Fin 4 × Site (C.cellNum i)} (hb : b ∈ ℓ.boxTree P X R i hi ∨ b ∈ hX.boxBonds hL i hi)
    {z : Site (C.cellNum i)} (hz : z = b.2 ∨ z = b.2 + unit _ b.1)
    (hzΛ : (C.cells i hi).centre z ∈ ℓ.treatedBox P X) :
    (C.cells i hi).centre z ∈ ℓ.boxVertices P X := by
  have hN : P.depth < n := hX.isActive.depth_lt
  have hzb : z ∈ bondEnds b := by rcases hz with rfl | rfl <;> simp [bondEnds]
  have hd_end : ∀ w ∈ bondEnds b,
      Blocks.dinf ((C.cells i hi).centre z) ((C.cells i hi).centre w) ≤ C.L ^ i := by
    intro w hw
    have hside : (C.cells i hi).side = C.L ^ i := by simp [Scales.cells_side]
    rw [← hside]
    have hw' : w = b.2 ∨ w = b.2 + unit _ b.1 := by simpa [bondEnds] using hw
    rcases hz with rfl | rfl <;> rcases hw' with rfl | rfl
    · simp
    · exact (C.cells i hi).dinf_centre_add_unit_le b.2 b.1
    · rw [Blocks.dinf_comm]; exact (C.cells i hi).dinf_centre_add_unit_le b.2 b.1
    · simp
  rcases hb with hT | hB
  · by_cases hih : P.oldOrder n ≤ i ∧ i ≤ n
    swap
    · simp [boxTree_eq_empty_of_not hih] at hT
    set h : LatticeSymm (C.cellNum i) := LatticeSymm.ofSignedPerm R
    have hzb' : h.site z ∈ bondEnds (h.imageBond b) := by
      rw [h.bondEnds_imageBond, Sym2.mem_map]
      exact ⟨z, hzb, rfl⟩
    rcases (mem_boxTree hih.1 hih.2).1 hT with hS | ⟨hin_eq, hR⟩ | ⟨hgt, hR⟩
    · have hmem : h.site z ∈ ℓ.boxPointsImage P X R i hi (n - i) \
          ℓ.boxPointsImage P X R i hi (n - i + 1) := by
        have hzeq : h.site z = (h.imageBond b).2 ∨
            h.site z = (h.imageBond b).2 + unit _ (h.imageBond b).1 := by
          simpa [bondEnds] using hzb'
        rcases hzeq with heq | heq
        · exact heq ▸ fst_mem_of_mem_shellTree hS
        · exact heq ▸ add_unit_mem_of_mem_shellTree hS
      obtain ⟨h1, h2⟩ := mem_sdiff.1 hmem
      rw [mem_boxPointsImage, h.invSite_site] at h1 h2
      exact ℓ.centre_mem_boxVertices P X hi hih.1 hih.2 h1 h2
    · obtain ⟨hb0, hyQ, hymin⟩ := mem_axialRoot.1 hR
      have hni0 : n - i = 0 := by omega
      have hout : (h.imageBond b).2 ∉ ℓ.boxPointsImage P X R i hi (n - i) := by
        simpa [hb0] using hymin 0
      have hzeq : h.site z = (h.imageBond b).2 ∨
          h.site z = (h.imageBond b).2 + unit _ 0 := by
        rw [bondEnds, Sym2.mem_iff, hb0] at hzb'
        exact hzb'
      rcases hzeq with heq | heq
      · exfalso
        apply hout
        rw [← heq, mem_boxPointsImage, h.invSite_site, hni0, boxShell_zero]
        exact hzΛ
      · have hwb' : (h.imageBond b).2 ∈ bondEnds (h.imageBond b) := Sym2.mem_mk_left _ _
        rw [h.bondEnds_imageBond, Sym2.mem_map] at hwb'
        obtain ⟨w, hwb, hweq⟩ := hwb'
        have hwout : (C.cells i hi).centre w ∉ ℓ.boxShell P X 0 := by
          intro hw0
          apply hout
          rw [← hweq, mem_boxPointsImage, h.invSite_site, hni0]
          exact hw0
        have hznot1 : (C.cells i hi).centre z ∉ ℓ.boxShell P X 1 := by
          intro hz1
          have hfar := hX.distGE_boxShell_succ hL (q := 0) (Nat.zero_le _)
            _ hz1 _ (mem_compl.2 hwout)
          have hnear := hd_end w hwb
          rw [Nat.sub_zero, ← hin_eq] at hfar
          omega
        exact ℓ.centre_mem_boxVertices P X hi hih.1 hih.2
          (by rw [hni0, boxShell_zero]; exact hzΛ)
          (by rw [hni0, zero_add]; exact hznot1)
    · obtain ⟨hb0, hyQ, hymin⟩ := mem_axialRoot.1 hR
      have hout : (h.imageBond b).2 ∉ ℓ.boxPointsImage P X R i hi (n - i + 1) := by
        simpa [hb0] using hymin 0
      have hqlt : n - i < P.depth := by unfold OperationParams.oldOrder at hgt; omega
      have hzeq : h.site z = (h.imageBond b).2 ∨
          h.site z = (h.imageBond b).2 + unit _ 0 := by
        rw [bondEnds, Sym2.mem_iff, hb0] at hzb'
        exact hzb'
      rcases hzeq with heq | heq
      · -- `z` is the outer end `∉ P_{n-i+1}`; the other end `w` lies in `P_{n-i+1}`.
        have hwb' : (h.imageBond b).2 + unit _ 0 ∈ bondEnds (h.imageBond b) := by
          rw [← hb0]; exact Sym2.mem_mk_right _ _
        rw [h.bondEnds_imageBond, Sym2.mem_map] at hwb'
        obtain ⟨w, hwb, hweq⟩ := hwb'
        have hwin : (C.cells i hi).centre w ∈ ℓ.boxShell P X (n - i + 1) := by
          have := hweq ▸ hyQ
          rwa [mem_boxPointsImage, h.invSite_site] at this
        have hzout : (C.cells i hi).centre z ∉ ℓ.boxShell P X (n - i + 1) := by
          intro hzin
          apply hout
          rw [← heq, mem_boxPointsImage, h.invSite_site]
          exact hzin
        have hzin : (C.cells i hi).centre z ∈ ℓ.boxShell P X (n - i) := by
          by_contra hnot
          have hfar := hX.distGE_boxShell_succ hL (q := n - i) hqlt.le
            _ hwin _ (mem_compl.2 hnot)
          have hnear := hd_end w hwb
          rw [Blocks.dinf_comm] at hfar
          rw [Nat.sub_sub_self hih.2] at hfar
          omega
        exact ℓ.centre_mem_boxVertices P X hi hih.1 hih.2 hzin hzout
      · -- `z` is the inner end `∈ P_{n-i+1}`; the other end `w` lies outside `P_{n-i+1}`.
        have hwb' : (h.imageBond b).2 ∈ bondEnds (h.imageBond b) := Sym2.mem_mk_left _ _
        rw [h.bondEnds_imageBond, Sym2.mem_map] at hwb'
        obtain ⟨w, hwb, hweq⟩ := hwb'
        have hwout : (C.cells i hi).centre w ∉ ℓ.boxShell P X (n - i + 1) := by
          intro hwin
          apply hout
          rw [← hweq, mem_boxPointsImage, h.invSite_site]
          exact hwin
        have hzin : (C.cells i hi).centre z ∈ ℓ.boxShell P X (n - i + 1) := by
          have := heq ▸ hyQ
          rwa [mem_boxPointsImage, h.invSite_site] at this
        have hznot2 : (C.cells i hi).centre z ∉ ℓ.boxShell P X (n - i + 2) := by
          intro hz2
          have hfar := hX.distGE_boxShell_succ_coarse hL (q := n - i) hqlt
            _ hz2 _ (mem_compl.2 hwout)
          have hnear := hd_end w hwb
          rw [Nat.sub_sub_self hih.2] at hfar
          omega
        -- `z` is a centre of `T^{(i)} ⊆ T^{(i-1)}`, lying in `P_{n-(i-1)} \ P_{n-(i-1)+1}`.
        have hmul : ∀ μ, Blocks.IsMul (C.cells (i - 1) (by omega)).side
            ((C.cells i hi).centre z μ) := fun μ ↦ by
          have hside : (C.cells i hi).side = (C.cells (i - 1) (by omega)).side * C.L := by
            simp only [Scales.cells_side, ← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ i)]
          exact Blocks.IsMul.of_mul (l := C.L) (hside ▸ (C.cells i hi).isMul_centre z μ)
        obtain ⟨y, hy⟩ := CubeGrid.mem_range_centre_iff.2 hmul
        rw [← hy]
        have hni1 : n - (i - 1) = n - i + 1 := by omega
        exact ℓ.centre_mem_boxVertices P X (by omega) (by omega) (by omega)
          (by rw [hy, hni1]; exact hzin) (by rw [hy, hni1]; exact hznot2)
  · obtain ⟨hL', -, hnotW⟩ := (hX.mem_boxBonds hL).1 hB
    rw [DomainSeq.mem_layerBonds, stageSeq_Ω, stageΩ_depth hN.le, stageΩ_depth hN.le] at hL'
    have hzx : (C.cells i hi).centre z ∈ (C.pi n ℓ.ord_le).unionSites X :=
      hX.treatedBox_subset_unionSites hzΛ
    have hznotW : (C.cells i hi).centre z ∉ ℓ.oldNbhd X (P.oldOrder n) 1 := fun hmem ↦ by
      rcases hz with rfl | rfl
      · exact hnotW (Scales.mem_bondsMeeting.2 (Or.inl hmem))
      · exact hnotW (Scales.mem_bondsMeeting.2 (Or.inr hmem))
    have hznotΩ : (C.cells i hi).centre z ∉ ℓ.reducedΩ P X (i + 1) := by
      rcases hz with rfl | rfl
      exacts [hL'.2.1, hL'.2.2]
    have hin : i ≤ n := by
      by_contra hgt
      push Not at hgt
      rw [reducedΩ_of_gt hgt] at hL'
      simpa using hL'.1
    have hhi : P.oldOrder n ≤ i := by
      by_contra hlt
      push Not at hlt
      have hi1 : i + 1 ≤ P.oldOrder n := by omega
      rw [reducedΩ_of_le_oldOrder hi1] at hznotΩ
      have hznotΩh : (C.cells i hi).centre z ∉ ℓ.Ω (P.oldOrder n) := fun hmem ↦
        hznotΩ (ℓ.toDomainSeq.Ω_anti hi1 hmem)
      have hzW0 : (C.cells i hi).centre z ∈ ℓ.oldNbhd X (P.oldOrder n) 0 :=
        hX.sdiff_Ω_oldOrder_subset (mem_sdiff.2 ⟨hzx, hznotΩh⟩)
      exact hznotW (oldNbhd_mono (Nat.zero_le 1) hzW0)
    have hzshell : (C.cells i hi).centre z ∈ ℓ.boxShell P X (n - i) := by
      rcases hin.eq_or_lt with rfl | hilt
      · simpa using hzΛ
      · have hqpos : 0 < n - i := by omega
        have hqle : n - i ≤ P.depth := by unfold OperationParams.oldOrder at hhi; omega
        rw [boxShell_of_pos_of_le ℓ X hqpos hqle, show n - (n - i) + 1 = i + 1 by omega]
        rw [reducedΩ_of_oldOrder_lt (by omega)] at hznotΩ
        by_contra hnotR
        exact hznotΩ (mem_union_right _ (mem_sdiff.2 ⟨hzx, hnotR⟩))
    exact hX.mem_boxVertices_of_mem_boxShell hi hhi hin hzshell
      (by rwa [boxShell_of_depth_lt ℓ X (Nat.lt_succ_self _)])

end IsSmallOld

/-! ### `χ'` under the gauge transformations trivial off `Λ_X` -/

namespace IsSmallOld

variable {P : ROperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}
  (hX : ℓ.IsSmallOld P.toOperationParams X) (hL : 28 ≤ C.L)

/-- **`χ'` does not depend on the gauge transformation `u₀` of `prop:box-background`(iv)** (Core,
`def:box-fluctuation`(i), (iv)): it does not change under a gauge transformation of the reference
data which is trivial off `Λ_X`.  On the bonds of `T^r_0`
and `𝐁₀` such a transformation agrees with one trivial off the points of the layers
(`centre_mem_boxVertices_of_mem`). -/
theorem boxFluctuationTest_gauge_reference_of_treatedBox
    (R : SignedPerm (Fin 4))
    (W₀ W : Data G C.toScales) {w : Site C.size → G.carrier}
    (hw : ∀ x ∉ ℓ.treatedBox P.toOperationParams X, w x = 1) :
    hX.boxFluctuationTest hL R (W₀.gauge w) W = hX.boxFluctuationTest hL R W₀ W := by
  classical
  set w' : Site C.size → G.carrier := fun x ↦ if x ∈ ℓ.boxVertices P.toOperationParams X then w x
    else 1 with hw'
  have hend : ∀ i (hi : i ≤ C.k) (b : Fin 4 × Site (C.cellNum i)),
      b ∈ ℓ.boxTree P.toOperationParams X R i hi ∨ b ∈ hX.boxBonds hL i hi →
      ∀ z, z = b.2 ∨ z = b.2 + unit _ b.1 → w ((C.cells i hi).centre z) =
        w' ((C.cells i hi).centre z) := fun i hi b hb z hz ↦ by
    by_cases hzΛ : (C.cells i hi).centre z ∈ ℓ.treatedBox P.toOperationParams X
    · simp [hw', hX.centre_mem_boxVertices_of_mem hL R hi hb hz hzΛ]
    · simp only [hw', hw _ hzΛ, ite_self]
  have hagree : ∀ i (hi : i ≤ C.k) (b : Fin 4 × Site (C.cellNum i)),
      b ∈ ℓ.boxTree P.toOperationParams X R i hi ∨ b ∈ hX.boxBonds hL i hi →
      W₀.gauge w i b.1 b.2 = W₀.gauge w' i b.1 b.2 := fun i hi b hb ↦ by
    rw [Data.gauge_apply_of_le _ _ hi, Data.gauge_apply_of_le _ _ hi]
    simp only [GField.gauge, hend i hi b hb b.2 (Or.inl rfl),
      hend i hi b hb (b.2 + unit _ b.1) (Or.inr rfl)]
  rw [hX.boxFluctuationTest_congr hL W (fun i hi b hb ↦ hagree i hi b (Or.inl hb))
    fun i hi b hb ↦ hagree i hi b (Or.inr hb)]
  exact hX.boxFluctuationTest_gauge_reference hL R W₀ W fun x hx ↦ by simp [hw', hx]

/-- **`χ'` at the averages of a field does not depend on a gauge transformation of the field which
is trivial off `Λ_X`** (Core, `def:box-fluctuation`(i)): with the field `U^r_0` continued by `1`,
`χ'` at the averages of `(U^r_0)^{u₀}`, for the gauge transformation `u₀` of the points of `Λ_X` of
`prop:box-background`(iv), is `χ'` at the averages of `U^r_0` (`Data.averages_gauge`). -/
theorem boxFluctuationTest_averages_gauge
    (R : SignedPerm (Fin 4))
    {r : ℝ} (hr : G.IsLogRadius r) (V : GField G C.size) (W : Data G C.toScales)
    {w : Site C.size → G.carrier} (hw : ∀ x ∉ ℓ.treatedBox P.toOperationParams X, w x = 1) :
    hX.boxFluctuationTest hL R (Data.averages hr (V.gauge w)) W =
      hX.boxFluctuationTest hL R (Data.averages hr V) W := by
  rw [Data.averages_gauge]
  exact hX.boxFluctuationTest_gauge_reference_of_treatedBox hL R _ W hw

end IsSmallOld

end Label

end WilsonLoop

end CoreLean
