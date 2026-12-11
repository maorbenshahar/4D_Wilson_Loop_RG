import CoreLean.WilsonLoop.Core.OperationFactors
import CoreLean.WilsonLoop.Core.StageLocality

/-!
# The factor of the box of a component reads the data in it only

The proof of `lem:r-decomposition` in the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`) lets
the groups `𝒢^X_j` of a small and old component `X` act on the product `P_Y` of a second component
`Y`, and concludes that they act trivially: "the groups of different components act on different
bonds".  `Core/StageLocality.lean` shows that `𝒢^X_j` fixes the data on the bonds `B_Y`
(`Label.readBonds`); this file shows that the factor `φ_Λ = χ_{n,Λ} χ' χ_{h,1/2}` of the box of `Y`
(`def:r-operation`(i), `def:box-fluctuation`) reads the data on `B_Y` only, in the language of
`Data.DependsOnBonds` (`Core/DataBonds.lean`).

* **The gauge of the tree.**  The gauge of `def:box-fluctuation`(iv) at the reference data `W₀` and
  the data `W` reads `W` on the bonds of `T^r_0` only, whether or not it is unique: the
  characterisation `IsBoxTreeGauge` reads `W` there only, and so do its unique solution and the
  measurable form.  No hypothesis that `Λ_Y` does not wrap around the torus is needed.
* **The tests.**  `χ'` reads the data in this gauge on `𝐁₀`, `χ_{h,1/2}` reads them at the scales
  `≤ h` within `W_h^{∼2}` (through the data `D_h`, the regularity and the minimiser on
  `Y_h = W_h^{∼3}`), and `χ_{n,Λ}` and the reference data read the field `V_n`.
* **The geometry.**  The bonds of `T^r_0` and `𝐁₀` have an end in `Λ_Y`, so those of the scales
  `≤ n` lie within `Y`; `W_h^{∼2}` lies in `Y`.

## Main statements

* `Label.IsSmallOld.bondSet_boxTree_subset_readBonds`,
  `Label.IsSmallOld.bondSet_boxBonds_subset_readBonds`: the bonds of `T^r_0` and `𝐁₀` lie in `B_X`.
* `Label.dependsOnBonds_boxTreeGauge`: the gauge of `def:box-fluctuation`(iv) reads the data on
  `T^r_0` only; `Label.eqOn_boxGaugedData`, `Data.DependsOnBonds.comp_boxGaugedData`: so the data
  in this gauge carry agreement on `B ∪ T^r_0` to agreement on `B`.
* `Label.IsSmallOld.dependsOnBonds_boxFluctuationTest`: `χ'` reads the data on `𝐁₀ ∪ T^r_0` only.
* `Label.dependsOnBonds_boxHalfTest`, `Label.dependsOnBonds_boxHalfFactor`: `f_{h,1/2}` reads the
  data in its gauge at the scales `≤ h` within `W_h^{∼2}` only, and `χ_{h,1/2}` reads the data there
  and on `T^r_0` only.
* `Label.IsSmallOld.dependsOnBonds_boxFactor`: `φ_Λ` reads the data on `B_X` only.

## Implementation notes

* The read sets of `χ'` and `χ_{h,1/2}` are the tightest the definitions give; the own-group
  invariance of `φ_Λ` (`Label.IsSmallOld.isStageInvariant_boxFluctuationFactor`) can reuse them.
* `Label.boxTreeGaugeOfUnique_eq_of_forall_iff` is the common form of
  `Label.boxTreeGaugeOfUnique_congr` (`Core/BoxFluctuation.lean`, the reference data) and
  `Label.dependsOnBonds_boxTreeGauge` (the data); `LatticeSymm.exists_mem_bondEnds_of_mem_image` and
  `Scales.mem_bondsMeeting_of_mem_bondEnds` are the common steps of
  `exists_mem_bondEnds_of_mem_gaugeTree` and `Scales.gaugeTree_pointsIn_subset_bondsMeeting`
  (`Core/BoxWeightLocality.lean`).  They belong next to `Label.boxTreeGaugeOfUnique`,
  `LatticeSymm.imageBond` and `Scales.bondsMeeting`.

## References

* Core, `def:box-fluctuation`(i)–(v), `def:r-operation`(i), `def:regular-data`, `thm:minimiser`,
  `lem:average`(ii), `lem:r-decomposition`.
-/

open Finset

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ}

/-! ### Ends of bonds -/

/-- **A bond whose image under a symmetry `h` of the lattice has an end in `h(Q)` has an end in
`Q`.**  Belongs next to `LatticeSymm.bondEnds_imageBond` (`Core/GaugeTree.lean`). -/
theorem LatticeSymm.exists_mem_bondEnds_of_mem_image {m : ℕ} [NeZero m] (h : LatticeSymm m)
    {Q : Finset (Site m)} {b : Fin 4 × Site m} {y' : Site m} (hy' : y' ∈ bondEnds (h.imageBond b))
    (hyQ : y' ∈ Q.image h.site) : ∃ y ∈ bondEnds b, y ∈ Q := by
  rw [h.bondEnds_imageBond, Sym2.mem_map] at hy'
  obtain ⟨y, hy, rfl⟩ := hy'
  exact ⟨y, hy, h.site_mem_image_site.1 hyQ⟩

/-- **A bond with an end whose centre lies in `Λ` meets `Λ`.**  Belongs next to
`Scales.bondsMeeting` (`Core/MinimalSequence.lean`). -/
theorem Scales.mem_bondsMeeting_of_mem_bondEnds {S : Scales} {i : ℕ} {hi : i ≤ S.k}
    {Λ : Finset (Site S.size)} {b : Fin 4 × Site (S.cellNum i)} {y : Site (S.cellNum i)}
    (hy : y ∈ bondEnds b) (hyΛ : (S.cells i hi).centre y ∈ Λ) : b ∈ S.bondsMeeting i hi Λ := by
  rw [bondEnds, Sym2.mem_iff] at hy
  rcases hy with rfl | rfl
  exacts [mem_bondsMeeting.2 (.inl hyΛ), mem_bondsMeeting.2 (.inr hyΛ)]

namespace Label

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n}

/-! ### The bonds of `T^r_0` and `𝐁₀` lie in the component -/

section Geometry

variable {P : OperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}

/-- **A bond of `T^r_0` of the scale `i` has an end in `P_{n-i}` or in `P_{n-i+1}`** (Core,
`def:box-fluctuation`(iii)): the bonds of the tree of `(P_q, P_{q+1})` have their ends in `P_q`, the
bond at the root of the tree of `(P_0, P_1)` has an end in `P_0`, and the bond `e_{q+1}` an end in
`P_{q+1}`. -/
theorem exists_mem_bondEnds_of_mem_boxTree {R : SignedPerm (Fin 4)} {i : ℕ} {hi : i ≤ C.k}
    {b : Fin 4 × Site (C.cellNum i)} (hb : b ∈ ℓ.boxTree P X R i hi) :
    ∃ y ∈ bondEnds b, (C.cells i hi).centre y ∈ ℓ.boxShell P X (n - i) ∨
      (C.cells i hi).centre y ∈ ℓ.boxShell P X (n - i + 1) := by
  by_cases hih : P.oldOrder n ≤ i ∧ i ≤ n
  swap
  · simp [boxTree_eq_empty_of_not hih] at hb
  set h := (LatticeSymm.ofSignedPerm R : LatticeSymm (C.cellNum i))
  have key : ∀ q, (∃ y' ∈ bondEnds (h.imageBond b), y' ∈ ℓ.boxPointsImage P X R i hi q) →
      ∃ y ∈ bondEnds b, (C.cells i hi).centre y ∈ ℓ.boxShell P X q := fun q ⟨y', hy', hyQ⟩ ↦
    let ⟨y, hy, hyP⟩ := h.exists_mem_bondEnds_of_mem_image hy' hyQ
    ⟨y, hy, mem_boxPoints.1 hyP⟩
  have root : ∀ {Q : Finset (Site (C.cellNum i))}, h.imageBond b ∈ axialRoot Q →
      ∃ y' ∈ bondEnds (h.imageBond b), y' ∈ Q := fun hR ↦
    let ⟨h0, hQ, _⟩ := mem_axialRoot.1 hR
    ⟨_, h0 ▸ Sym2.mem_mk_right _ _, hQ⟩
  rcases (mem_boxTree hih.1 hih.2).1 hb with hT | ⟨-, hR⟩ | ⟨-, hR⟩
  · obtain ⟨y, hy, hyP⟩ := key _ ⟨_, Sym2.mem_mk_left _ _,
      (mem_sdiff.1 (fst_mem_of_mem_shellTree hT)).1⟩
    exact ⟨y, hy, .inl hyP⟩
  · obtain ⟨y, hy, hyP⟩ := key _ (root hR)
    exact ⟨y, hy, .inl hyP⟩
  · obtain ⟨y, hy, hyP⟩ := key _ (root hR)
    exact ⟨y, hy, .inr hyP⟩

namespace IsSmallOld

variable (hX : ℓ.IsSmallOld P X)
include hX

/-- **The bonds of `T^r_0` have an end in `Λ_X`** (Core, `def:box-fluctuation`(iii)): the sets `P_q`
decrease from `P_0 = Λ_X`. -/
theorem boxTree_subset_bondsMeeting (R : SignedPerm (Fin 4)) (i : ℕ) (hi : i ≤ C.k) :
    ℓ.boxTree P X R i hi ⊆ C.bondsMeeting i hi (ℓ.treatedBox P X) := fun _ hb ↦ by
  obtain ⟨y, hy, hyP⟩ := exists_mem_bondEnds_of_mem_boxTree hb
  refine Scales.mem_bondsMeeting_of_mem_bondEnds hy ?_
  rw [← boxShell_zero ℓ P X]
  rcases hyP with hyP | hyP <;> exact hX.boxShell_subset_of_le (Nat.zero_le _) hyP

/-- **The bonds of the scales `≤ n` with an end in `Λ_X`, and all the bonds of the scales `≥ n`, lie
in `B_X`** (`IsSmallOld.bondsMeeting_treatedBox_subset_bondsWithin`). -/
theorem bondSet_bondsMeeting_treatedBox_subset_readBonds :
    C.bondSet (fun i hi ↦ C.bondsMeeting i hi (ℓ.treatedBox P X)) ⊆ ℓ.readBonds X := by
  rintro ⟨i, b⟩ ⟨hi, hb⟩
  rcases le_or_gt n i with hin | hin
  · exact bondsFrom_subset_readBonds hin
  · exact Set.subset_union_left (Scales.mem_bondsUpTo_iff_mem_bondsWithin.2
      ⟨hi, hin.le, hX.bondsMeeting_treatedBox_subset_bondsWithin hi hin.le hb⟩)

/-- **The bonds of `T^r_0` lie in `B_X`.** -/
theorem bondSet_boxTree_subset_readBonds (R : SignedPerm (Fin 4)) :
    C.bondSet (ℓ.boxTree P X R) ⊆ ℓ.readBonds X :=
  (Scales.bondSet_mono (hX.boxTree_subset_bondsMeeting R)).trans
    hX.bondSet_bondsMeeting_treatedBox_subset_readBonds

/-- **The bonds of `𝐁₀` lie in `B_X`**: they have an end in `Λ°_X ⊂ Λ_X`. -/
theorem bondSet_boxBonds_subset_readBonds (hL : 28 ≤ C.L) :
    C.bondSet (hX.boxBonds hL) ⊆ ℓ.readBonds X :=
  (Scales.bondSet_mono fun _ _ _ hb ↦ Scales.bondsMeeting_mono
      (fun _ hx ↦ (mem_sdiff.1 hx).1) ((hX.mem_boxBonds hL).1 hb).2.1).trans
    hX.bondSet_bondsMeeting_treatedBox_subset_readBonds

/-- **The bonds of the scales `≤ m` within `W_j^{∼k}` lie in `B_X`**, for `m ≤ n`, `h ≤ j < n` and
`k ≤ 10`: `W_j^{∼k} ⊂ X` (`IsSmallOld.oldNbhd_subset_unionSites`). -/
theorem bondsUpTo_oldNbhd_subset_readBonds {m j k : ℕ} (hm : m ≤ n) (hj : P.oldOrder n ≤ j)
    (hjn : j < n) (hk : k ≤ 10) : C.bondsUpTo m (ℓ.oldNbhd X j k) ⊆ ℓ.readBonds X :=
  (Scales.bondsUpTo_mono le_rfl (hX.oldNbhd_subset_unionSites hj hjn hk)).trans
    (bondsUpTo_subset_readBonds hm)

end IsSmallOld

end Geometry

/-! ### The gauge of `def:box-fluctuation`(iv) reads the data on `T^r_0` only -/

section TreeGauge

variable {G : GaugeGroup N} {P : OperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}
  {R : SignedPerm (Fin 4)}

/-- **The transformations in the gauge of `def:box-fluctuation`(iv) read the data on `T^r_0`
only.** -/
theorem isBoxTreeGauge_congr_right {W₀ W W' : Data G C.toScales} {u : Site C.size → G.carrier}
    (h : Set.EqOn W.toBond W'.toBond (C.bondSet (ℓ.boxTree P X R))) :
    ℓ.IsBoxTreeGauge P X R W₀ W u ↔ ℓ.IsBoxTreeGauge P X R W₀ W' u :=
  and_congr Iff.rfl <| forall₂_congr fun i hi ↦ forall₂_congr fun b hb ↦ by
    rw [show W.gauge u i b.1 b.2 = W'.gauge u i b.1 b.2 from
      Data.eqOn_gauge_iff.2 h (x := ⟨i, b⟩) ⟨hi, hb⟩]

/-- **The unique gauge of `def:box-fluctuation`(iv) is the same at two pairs of reference data and
data which have the same transformations in this gauge.** -/
theorem boxTreeGaugeOfUnique_eq_of_forall_iff {p p' : Data G C.toScales × Data G C.toScales}
    (h : ∀ u, ℓ.IsBoxTreeGauge P X R p.1 p.2 u ↔ ℓ.IsBoxTreeGauge P X R p'.1 p'.2 u) :
    ℓ.boxTreeGaugeOfUnique P X R p = ℓ.boxTreeGaugeOfUnique P X R p' := by
  classical
  unfold boxTreeGaugeOfUnique
  exact congrArg (fun Q : (Site C.size → G.carrier) → Prop ↦
    if h : ∃! u, Q u then h.exists.choose else (1 : Site C.size → G.carrier))
    (funext fun u ↦ propext (h u))

/-- **The gauge of `def:box-fluctuation`(iv) reads the data on `T^r_0` only**, whether or not it is
unique (no hypothesis that `Λ_X` does not wrap around the torus): so do its characterisation, its
unique solution where there is one, and its measurable form. -/
theorem dependsOnBonds_boxTreeGauge (W₀ : Data G C.toScales) :
    Data.DependsOnBonds (fun W ↦ ℓ.boxTreeGauge P X R (W₀, W)) (C.bondSet (ℓ.boxTree P X R)) :=
  fun _ _ h ↦ measurableOrConst_apply_congr <|
    boxTreeGaugeOfUnique_eq_of_forall_iff fun _ ↦ isBoxTreeGauge_congr_right h

/-- **The data in the gauge of `def:box-fluctuation`(iv) carry agreement on `B ∪ T^r_0` to agreement
on `B`**: the gauge is the same (`dependsOnBonds_boxTreeGauge`), and agreement survives a common
gauge transformation. -/
theorem eqOn_boxGaugedData {B : Set C.Bond} {W₀ W W' : Data G C.toScales}
    (h : Set.EqOn W.toBond W'.toBond (B ∪ C.bondSet (ℓ.boxTree P X R))) :
    Set.EqOn (ℓ.boxGaugedData P X R W₀ W).toBond (ℓ.boxGaugedData P X R W₀ W').toBond B := by
  rw [boxGaugedData_def, boxGaugedData_def, show ℓ.boxTreeGauge P X R (W₀, W) =
    ℓ.boxTreeGauge P X R (W₀, W') from
      dependsOnBonds_boxTreeGauge W₀ (h.mono Set.subset_union_right)]
  exact Data.eqOn_gauge_iff.2 (h.mono Set.subset_union_left)

end TreeGauge

end Label

/-- **A function which reads `B` only, of the data in the gauge of `def:box-fluctuation`(iv), reads
`B ∪ T^r_0` only.** -/
theorem Data.DependsOnBonds.comp_boxGaugedData {C : CubeSystem} {n : ℕ} {ℓ : Label C n}
    {G : GaugeGroup N} {P : OperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx} {α : Type*}
    {F : Data G C.toScales → α} {B : Set C.Bond}
    (hF : DependsOnBonds F B) (R : SignedPerm (Fin 4)) (W₀ : Data G C.toScales) :
    DependsOnBonds (fun W ↦ F (ℓ.boxGaugedData P X R W₀ W)) (B ∪ C.bondSet (ℓ.boxTree P X R)) :=
  hF.comp_data fun _ _ h ↦ Label.eqOn_boxGaugedData h

namespace Label

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {G : GaugeGroup N} [CompactSpace G.carrier]

/-! ### The tests `χ'` and `χ_{h,1/2}` -/

section Tests

variable {P : ROperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}

omit [CompactSpace G.carrier] in
/-- **`χ'` reads the data on `𝐁₀` and `T^r_0` only** (Core, `def:box-fluctuation`(iv)), whether or
not the gauge of (iv) is unique: it reads the data in this gauge on `𝐁₀`. -/
theorem IsSmallOld.dependsOnBonds_boxFluctuationTest (hX : ℓ.IsSmallOld P.toOperationParams X)
    (hL : 28 ≤ C.L) (R : SignedPerm (Fin 4)) (W₀ : Data G C.toScales) :
    Data.DependsOnBonds (hX.boxFluctuationTest hL R W₀)
      (C.bondSet (hX.boxBonds hL) ∪ C.bondSet (ℓ.boxTree P.toOperationParams X R)) :=
  fun W W' h ↦ hX.boxFluctuationTest_eq_of_forall_iff hL fun i hi b hb ↦ by
    have e : ℓ.boxGaugedData P.toOperationParams X R W₀ W i b.1 b.2 =
        ℓ.boxGaugedData P.toOperationParams X R W₀ W' i b.1 b.2 :=
      eqOn_boxGaugedData h (x := ⟨i, b⟩) ⟨hi, hb⟩
    simp only [IsBoxBondSmall, boxFluctuation, bondDeviation, bondLog, e]

omit [CompactSpace G.carrier] in
/-- **The data `D_h` of the data `W'` at the scales `≤ h` within `W_h^{∼3}` read `W'` at the scales
`≤ h` within `W_h^{∼2}` only** (Core, `def:box-fluctuation`(v)): they are `W'` on the bonds with an
end in `W_h^{∼1}`, which lie within `W_h^{∼2}`, and `1` elsewhere. -/
theorem eqOn_boxHalfData {X : Finset (C.pi n ℓ.ord_le).Idx} {W W' : Data G C.toScales}
    (h : Set.EqOn W.toBond W'.toBond
      (C.bondsUpTo (P.oldOrder n) (ℓ.oldNbhd X (P.oldOrder n) 2))) :
    Set.EqOn (ℓ.boxHalfData P X W).toBond (ℓ.boxHalfData P X W').toBond
      (C.bondsUpTo (P.oldOrder n) (ℓ.oldNbhd X (P.oldOrder n) 3)) := by
  rintro ⟨i, μ, y⟩ hb
  obtain ⟨hi, hih, -⟩ := hb
  by_cases hm : (μ, y) ∈ C.bondsMeeting i hi (ℓ.oldNbhd X (P.oldOrder n) 1)
  · simp only [Data.toBond_apply, boxHalfData_of_mem hi hm]
    exact h (Scales.mem_bondsUpTo_iff_mem_bondsWithin.2
      ⟨hi, hih, bondsMeeting_oldNbhd_subset_bondsWithin hi (by omega) 1 hm⟩)
  · simp only [Data.toBond_apply, boxHalfData_of_notMem hi hm]

variable (P X) in
/-- **`f_{h,1/2}` reads the data `W'` at the scales `≤ h` within `W_h^{∼2}` only** (Core,
`def:box-fluctuation`(v)): the regularity of `D_h` on `Y_h = W_h^{∼3}` and the minimiser
`U_{h,1/2}` read `D_h` at the scales `≤ h` within `Y_h` only (`thm:minimiser` on a support,
`lem:average`(ii)), and these read `W'` within `W_h^{∼2}` only (`eqOn_boxHalfData`). -/
theorem dependsOnBonds_boxHalfTest (𝔫 : StageNumbers C G) :
    Data.DependsOnBonds (ℓ.boxHalfTest P X 𝔫)
      (C.bondsUpTo (P.oldOrder n) (ℓ.oldNbhd X (P.oldOrder n) 2)) := by
  classical
  have hn : P.oldOrder n ≤ C.k := (Nat.sub_le n _).trans ℓ.ord_le
  have hW : (C.cells (P.oldOrder n) hn).IsUnion (ℓ.oldNbhd X (P.oldOrder n) 3) := by
    by_cases hj : P.oldOrder n < n
    · exact (isUnion_oldNbhd hj 3).of_dvd ((Scales.cells_side_dvd_cells hn
        (hj.trans_le ℓ.ord_le) (Nat.le_succ _)).trans (C.cells_side_dvd_r _))
    · simpa [oldNbhd, hj] using CubeGrid.isUnion_empty
  have hΩ : (ℓ.boxHalfSeq P X 𝔫).Ω (P.oldOrder n + 1) = ∅ :=
    DomainSeq.localisedSeq_Ω_of_lt (Nat.lt_succ_self _)
  have hD {α : Type} {F : Data G C.toScales → α}
      (hF : Data.DependsOnBonds F (C.bondsUpTo (P.oldOrder n) (ℓ.oldNbhd X (P.oldOrder n) 3))) :
      Data.DependsOnBonds (fun W ↦ F (ℓ.boxHalfData P X W))
        (C.bondsUpTo (P.oldOrder n) (ℓ.oldNbhd X (P.oldOrder n) 2)) :=
    hF.comp_data fun _ _ ↦ eqOn_boxHalfData
  have hreg (ε₁ : ℝ) := hD (Data.dependsOnBonds_isRegularData (hr := 𝔫.cubeTest.hr)
    (D := ℓ.boxHalfSeq P X 𝔫) hn hW hΩ ε₁)
  have hR : Data.DependsOnBonds (ℓ.IsBoxHalfRegular P X 𝔫)
      (C.bondsUpTo (P.oldOrder n) (ℓ.oldNbhd X (P.oldOrder n) 2)) :=
    (hreg _).comp₂ (hreg _) And
  have hU : Data.DependsOnBonds (ℓ.boxHalfMinimiser P X 𝔫)
      (C.bondsUpTo (P.oldOrder n) (ℓ.oldNbhd X (P.oldOrder n) 2)) :=
    hD (Data.dependsOnBonds_measurableAxialMinimiser hn hW DomainSeq.localisedSeq_Ω_one_subset hΩ)
  exact hR.ite (hU.comp _) (Data.dependsOnBonds_const ⊤)

/-- **`χ_{h,1/2}` reads the data at the scales `≤ h` within `W_h^{∼2}` and on `T^r_0` only** (Core,
`def:box-fluctuation`(iv), (v)), whether or not the gauge of (iv) is unique. -/
theorem dependsOnBonds_boxHalfFactor (𝔫 : StageNumbers C G) (R : SignedPerm (Fin 4))
    (W₀ : Data G C.toScales) :
    Data.DependsOnBonds (ℓ.boxHalfFactor P X 𝔫 R W₀)
      (C.bondsUpTo (P.oldOrder n) (ℓ.oldNbhd X (P.oldOrder n) 2) ∪
        C.bondSet (ℓ.boxTree P.toOperationParams X R)) :=
  ((dependsOnBonds_boxHalfTest P X 𝔫).comp_boxGaugedData (ℓ := ℓ) (P := P.toOperationParams)
    (X := X) R W₀).comp fun t ↦ softChi 𝔫.κs (2 * t / 𝔫.ε (P.oldOrder n))

end Tests

/-! ### The factor of the box -/

omit [CompactSpace G.carrier] in
/-- **The field `V_n` reads `B_X` only.** -/
theorem dependsOnBonds_apply_readBonds (X : Finset (C.pi n ℓ.ord_le).Idx) :
    Data.DependsOnBonds (fun W : Data G C.toScales ↦ W n) (ℓ.readBonds X) :=
  (Data.dependsOnBonds_apply n).mono fun _ hb ↦ bondsFrom_subset_readBonds (le_of_eq hb.symm)

namespace IsSmallOld

variable {P : ROperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}
  (hX : ℓ.IsSmallOld P.toOperationParams X) (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G)

/-- **`χ' χ_{h,1/2}` at the averages of `U^r_0` reads the data on `B_X` only** (Core,
`def:box-fluctuation`, `def:r-operation`(i)): the reference data are a function of `V_n`, `χ'` reads
the data on `𝐁₀ ∪ T^r_0`, `χ_{h,1/2}` within `W_h^{∼2}` and on `T^r_0`, all of which lie in
`B_X`. -/
theorem dependsOnBonds_boxFluctuationTest_mul_boxHalfFactor (R : SignedPerm (Fin 4)) (s : ℝ) :
    Data.DependsOnBonds (fun W ↦
      hX.boxFluctuationTest hL R (ℓ.boxReferenceData P X 𝔫 R s (W n)) W *
        ℓ.boxHalfFactor P X 𝔫 R (ℓ.boxReferenceData P X 𝔫 R s (W n)) W) (ℓ.readBonds X) :=
  fun W W' h ↦ by
    dsimp only
    rw [show W n = W' n from dependsOnBonds_apply_readBonds X h]
    exact congrArg₂ (· * ·)
      ((hX.dependsOnBonds_boxFluctuationTest hL R _) (h.mono (Set.union_subset
        (hX.bondSet_boxBonds_subset_readBonds hL) (hX.bondSet_boxTree_subset_readBonds R))))
      ((dependsOnBonds_boxHalfFactor 𝔫 R _) (h.mono (Set.union_subset
        (hX.bondsUpTo_oldNbhd_subset_readBonds hX.oldOrder_lt.le le_rfl hX.oldOrder_lt
          (by norm_num))
        (hX.bondSet_boxTree_subset_readBonds R))))

/-- **`φ_Λ = χ_{n,Λ} χ' χ_{h,1/2}` reads the data on `B_X` only** (Core, `def:r-operation`(i), the
proof of `lem:r-decomposition`), whether or not `Λ_X` wraps around the torus: `χ_{n,Λ}`, whether
`U^r_0` is defined, and the reference data are functions of `V_n`. -/
theorem dependsOnBonds_boxFactor (R : SignedPerm (Fin 4)) (s : ℝ) :
    Data.DependsOnBonds (hX.boxFactor hL 𝔫 R s) (ℓ.readBonds X) := by
  classical
  have hn := dependsOnBonds_apply_readBonds (ℓ := ℓ) (G := G) X
  exact (hn.comp _).mul ((hn.comp _).ite
    (hX.dependsOnBonds_boxFluctuationTest_mul_boxHalfFactor hL 𝔫 R s)
    (Data.dependsOnBonds_const 0))

end IsSmallOld

end Label

end WilsonLoop

end CoreLean
