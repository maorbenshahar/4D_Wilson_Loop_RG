module

public import CoreLean.WilsonLoop.Core.BodyConfigRows
public import CoreLean.WilsonLoop.Core.OldRegionStages
public import CoreLean.WilsonLoop.Core.ThirdInsideComplex
public import CoreLean.WilsonLoop.Core.WilsonConfigurationsAtPair
public import CoreLean.WilsonLoop.Core.WilsonLocalComplexData
public import CoreLean.WilsonLoop.Core.WilsonLocalComplexReal
public import CoreLean.WilsonLoop.Core.WilsonTailAtData
public import CoreLean.WilsonLoop.Core.WilsonTailInnerBonds

/-!
# The data of the third configuration in a treated component

The third configuration `c_1` of the chain at a pair is the minimiser at the data
`𝖣_1 = e^{iB̂_1}𝖣_1^r`, `𝖣_1^r` the data at the centre.  This file finds `B̂_1` in a component `X`
in the domain `Y_1` (Core, the proof of `prop:third-inside`, "The data of the boxes").

* On the bonds with an end in `W_h^{∼1}` both data are the field `F` of the term, so `B̂_1 = 0`.
* On the other bonds of `T^{(h)}` in `W_h^{∼3}` they are the data `𝖵^{(0)}_X` of the label at the
  pair and at the centre.  The recursion which defines these leaves the data of the last stage
  there, and the last data are `e^{iB'}V_0[𝐔]` and `e^{iB'}V_0[U]` with the same field `B'` with
  values in `𝔤`.  So their quotient is a conjugate of `V_0[𝐔]V_0[U]^{-1}` by a unitary matrix, and
  by `prop:box-pair`(iv) both `V_0` are within `ϑ a_h/a_n` of `1`, `ϑ = C₂₄M⁷ε`.  This gives
  `‖B̂_1‖ ≤ 6ϑ a_h/a_n`.

## Main statements

* `Label.mem_layerBonds_of_labelSeqOn`: in `X^{∼-1}` the localisation of the sequence of the label
  to a set which contains `X` does not change the bonds of the layers.
* `Label.IsSmallOld.pairLabelData_apply_of_mem_bondsWithin`: on `W_h^{∼3}` the data of every stage
  are those of the last one.
* `Label.AreSmallOld.thirdLink_data_apply`: the data of the third link in a component.
* `Label.AreSmallOld.isInsideDatum_centredRows`: the rows of the data of the third link, from the
  data of the label at the pair and at the centre.
* `Label.AreSmallOld.pairArguments_labelData_apply`,
  `Label.AreSmallOld.IsLabelCentreAt.labelData_apply`: these data are `e^{iB'}V_0` between
  `W_h^{∼1}` and `W_h^{∼3}`.
* `MinimiserConstants.IsBoxPairConstants.isInsideDatum_centredRows`: these rows are `0` at the bonds
  with an end in `W_h^{∼1}`, and at most `6ϑ a_h/a_n` on `𝐁₀`.

## References

* Core, `prop:third-inside` (its last sentence, and "The data of the boxes" in its proof),
  `prop:box-pair`(iv), `def:chain-pair`(i), (v), `def:label-data`, `lem:logarithm`(i).
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-! ### Rows of data -/

/-- **The rows of two data which are near each other** (Core, `lem:logarithm`(i)): if `V V₀⁻¹` is
within `q ≤ 1/2` of `1` at a bond, then `(1/i) log(V V₀⁻¹)` has there the norm `2q` at most. -/
theorem norm_bondRows_le {m : ℕ} {V V₀ : Config N m} {b : Fin 4 × Site m} {q : ℝ} (hq : q ≤ 1 / 2)
    (h : ‖((V b.1 b.2 * (V₀ b.1 b.2)⁻¹ : GLN) : Mat) - 1‖ ≤ q) : ‖bondRows V V₀ b‖ ≤ 2 * q := by
  rw [bondRows, layerRows, norm_smul, norm_neg, Complex.norm_I, one_mul]
  exact (RegularAverages.norm_LogM_le (h.trans hq)).trans (by linarith)

namespace DomainSeq

variable {G : GaugeGroup N} {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R]
  {D : DomainSeq S e he R} {W : Finset (Site S.size)} {Z : MinimiserCentre G S}
  {V : ComplexData N S} {j : ℕ}

/-- **The rows about a centre at a bond in the support** are the logarithms of the quotients of the
data (Core, `def:chain-pair`(ii)). -/
theorem centredRows_toLBond_of_mem (hj : j ≤ S.k) {b : Fin 4 × Site (S.cellNum j)}
    (hb : b ∈ D.layerBonds j hj) (hbW : b ∈ S.bondsWithin j hj W) :
    D.centredRows W Z V (D.toLBond hj b hb) = bondRows (V j) (Z.data.toComplex j) b := by
  rw [centredRows, bondRows, WilsonLoop.layerRows, WilsonLoop.layerRows,
    ComplexData.toLayer_toLBond, Data.toLayer_toLBond,
    ComplexData.piecewise_apply_of_mem (B := fun i hi ↦ S.bondsWithin i hi W) hj hbW,
    Data.toComplex_apply]

/-- **The rows about a centre vanish off the support** (Core, `def:chain-pair`(ii)). -/
theorem centredRows_toLBond_of_notMem (hj : j ≤ S.k) {b : Fin 4 × Site (S.cellNum j)}
    (hb : b ∈ D.layerBonds j hj) (hbW : b ∉ S.bondsWithin j hj W) :
    D.centredRows W Z V (D.toLBond hj b hb) = 0 := by
  rw [centredRows, WilsonLoop.layerRows, ComplexData.toLayer_toLBond, Data.toLayer_toLBond,
    ComplexData.piecewise_apply_of_notMem (B := fun i hi ↦ S.bondsWithin i hi W) hj hbW,
    Data.toComplex_apply]
  simp

end DomainSeq

namespace Label

variable {G : GaugeGroup N} {C : CubeSystem} {n : ℕ} {ℓ : Label C n}

/-! ### The bonds of the localised sequence in a component -/

section Geometry

variable {P : OperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx} {𝔟 : BoundaryParams C G}
  {Y₁ : Finset (Site C.size)} {i : ℕ} {hi : i ≤ C.k} {b : Fin 4 × Site (C.cellNum i)}

/-- **In `X^{∼-1}` a bond of a layer of the sequence of the label localised to `Y₁ ⊇ X` is a bond of
the same layer of the sequence of the label** (Core, `def:chain-pair`(v), `def:localised-sequence`):
an inner bond. -/
theorem mem_layerBonds_of_labelSeqOn (hL : 28 ≤ C.L) (hY : (C.pi n ℓ.ord_le).unionSites X ⊆ Y₁)
    (hb : b ∈ (ℓ.labelSeqOn 𝔟 Y₁).layerBonds i hi)
    (hbX : b ∈ C.bondsWithin i hi (ℓ.componentInterior X)) : b ∈ ℓ.toDomainSeq.layerBonds i hi :=
  DomainSeq.mem_layerBonds_of_localisedSeq (ℓ.Ω_of_lt _ n.lt_succ_self) hb
    (Scales.bondsWithin_mono ((componentInterior_subset_minimalDomain hL 𝔟.M₁_le
      𝔟.eMc_add_two_le le_rfl).trans (minimalDomain_mono hY n)) hbX)

/-- A bond within `W_h^{∼3}` belongs to no set `𝖻(D_j)`, `j ≥ h` (Core, `def:label-data`(iii)): the
bonds of `𝖻(D_j)` have an end in `D_j`. -/
theorem IsSmallOld.notMem_stageFineBonds_of_mem_bondsWithin {P : ROperationParams}
    (hX : ℓ.IsSmallOld P.toOperationParams X) (hL : 28 ≤ C.L) {j : ℕ} (hhj : P.oldOrder n ≤ j)
    (hj : j < n) {b : Fin 4 × Site (C.cellNum j)}
    (hb : b ∈ C.bondsWithin j (hj.trans_le ℓ.ord_le).le (ℓ.oldNbhd X (P.oldOrder n) 3)) :
    b ∉ ℓ.stageFineBonds P.toOperationParams X j hj := fun h ↦ by
  obtain ⟨h₁, h₂⟩ := Scales.mem_bondsWithin.1 hb
  have hd := disjoint_left.1 (hX.disjoint_oldNbhd_stageDomain hL hhj)
  exact (Scales.mem_bondsMeeting.1 (mem_stageFineBonds.1 h).1).elim (hd h₁) (hd h₂)

end Geometry

/-! ### The data of the label at a pair near the old region -/

variable {P : ROperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx} [CompactSpace G.carrier]

/-- **At a pair the data of every stage are those of the last one within `W_h^{∼3}`** (Core,
`def:label-data`(iii)), as at data with values in `G` (`realLabelData_apply_of_mem_bondsWithin`). -/
theorem IsSmallOld.pairLabelData_apply_of_mem_bondsWithin [NeZero N]
    (hX : ℓ.IsSmallOld P.toOperationParams X) (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G)
    (Z : ℓ.RealCentre P.toOperationParams X 𝔫.cubeTest.hG) (W : ComplexData N C.toScales)
    (A : StageForms N C n P.toOperationParams) {m : ℕ} (hm : m ≤ P.depth) {i : ℕ} (hi : i ≤ C.k)
    {b : Fin 4 × Site (C.cellNum i)} (hb : b ∈ (hX.stageLocalSeq hL 𝔫 m).layerBonds i hi)
    (hbY : b ∈ C.bondsWithin i hi (ℓ.oldNbhd X (P.oldOrder n) 3)) :
    hX.pairLabelData hL 𝔫 Z W A m i b.1 b.2 = W i b.1 b.2 :=
  (hX.pairLabelData_apply_of_forall_notMem hL 𝔫 Z W A hm hi hb fun m' hm' e ↦ by
    subst e
    exact hX.notMem_stageFineBonds_of_mem_bondsWithin hL (Nat.le_add_right _ _) hm' hbY).2

namespace AreSmallOld

variable {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {𝔫 : StageNumbers C G}
  {Y₁ : Finset (Site C.size)}

/-- **The neighbourhood `𝒲_1` in a component** `X ⊆ Y₁` of `𝒳` is `W_h^{∼1}` (Core,
`def:chain-pair`(v)): the bonds in `X` with an end in the one are those with an end in the other. -/
theorem mem_bondsMeeting_chainNbhd_componentsIn_iff (h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳)
    (hX : X ∈ 𝒳) (hY : (C.pi n ℓ.ord_le).unionSites X ⊆ Y₁) {i : ℕ} {hi : i ≤ C.k}
    {b : Fin 4 × Site (C.cellNum i)}
    (hb : b ∈ C.bondsWithin i hi ((C.pi n ℓ.ord_le).unionSites X)) :
    b ∈ C.bondsMeeting i hi (ℓ.chainNbhd P.toOperationParams (ℓ.componentsIn 𝒳 Y₁) 1) ↔
      b ∈ C.bondsMeeting i hi (ℓ.oldNbhd X (P.oldOrder n) 1) := by
  have key {x} (hx : x ∈ (C.pi n ℓ.ord_le).unionSites X) :
      x ∈ ℓ.chainNbhd P.toOperationParams (ℓ.componentsIn 𝒳 Y₁) 1 ↔
        x ∈ ℓ.oldNbhd X (P.oldOrder n) 1 := by
    refine ⟨fun h ↦ ?_, fun h ↦ mem_chainNbhd.2 ⟨X, mem_componentsIn.2 ⟨hX, hY⟩, h⟩⟩
    obtain ⟨X', hX', hx'⟩ := mem_chainNbhd.1 h
    exact (h𝒳.mem_chainNbhd_iff_of_mem_unionSites hX (by norm_num) hx).1
      (mem_chainNbhd.2 ⟨X', (mem_componentsIn.1 hX').1, hx'⟩)
  obtain ⟨h₁, h₂⟩ := Scales.mem_bondsWithin.1 hb
  rw [Scales.mem_bondsMeeting, Scales.mem_bondsMeeting, key h₁, key h₂]

/-- **The data of the third link in a component** `X ⊆ Y₁` of `𝒳` (Core, `def:chain-pair`(v)), at
the bonds of the layers in `X^{∼-1}`: the field `F` of the label at the bonds with an end in
`W_h^{∼1}`, and the data `𝖵^{(0)}_X` of the label at the others. -/
theorem thirdLink_data_apply (h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳) (hX : X ∈ 𝒳)
    (hL : 28 ≤ C.L) (hY : (C.pi n ℓ.ord_le).unionSites X ⊆ Y₁) (Z : ℓ.ChainCentre G) {i : ℕ}
    {hi : i ≤ C.k} {b : Fin 4 × Site (C.cellNum i)}
    (hb : b ∈ (ℓ.labelSeqOn 𝔫.toBoundaryParams Y₁).layerBonds i hi)
    (hbX : b ∈ C.bondsWithin i hi (ℓ.componentInterior X)) :
    (b ∈ C.bondsMeeting i hi (ℓ.oldNbhd X (P.oldOrder n) 1) →
      (ℓ.thirdLink P.toOperationParams 𝒳 𝔫.toBoundaryParams Y₁ Z).data i b.1 b.2 =
        Z.oldField i b.1 b.2) ∧
    (b ∉ C.bondsMeeting i hi (ℓ.oldNbhd X (P.oldOrder n) 1) →
      (ℓ.thirdLink P.toOperationParams 𝒳 𝔫.toBoundaryParams Y₁ Z).data i b.1 b.2 =
        Z.labelData X i b.1 b.2) := by
  have hiff := h𝒳.mem_bondsMeeting_chainNbhd_componentsIn_iff hX hY
    (Scales.bondsWithin_mono (componentInterior_subset X) hbX)
  have e : (ℓ.thirdLink P.toOperationParams 𝒳 𝔫.toBoundaryParams Y₁ Z).data i b.1 b.2 =
      Z.realLabelData P.toOperationParams 𝒳 𝔫.cubeTest.hr Y₁ i b.1 b.2 :=
    Data.piecewise_apply_of_mem hi (mem_layerBonds_of_labelSeqOn hL hY hb hbX)
  rw [e, ChainCentre.realLabelData]
  exact ⟨fun h ↦ gluedLabelData_of_mem_chainNbhd (hiff.2 h), fun h ↦
    h𝒳.gluedLabelData_of_mem_componentInterior (mem_componentsIn.2 ⟨hX, hY⟩) (mt hiff.1 h) hbX⟩

/-- **The rows of the data of the third link in a component** (Core, the proof of
`prop:third-inside`, "The first identity"), for a component `X ⊆ Y₁` of `𝒳`: `B̂_1 = 0` at the bonds
with an end in `W_h^{∼1}`, where the data at the pair and those of the centre are the field `F` of
the label, and `‖B̂_1‖ ≤ 2q` on the bonds of `T^{(h)}` between `W_h^{∼1}` and `W_h^{∼3}`, if there
the quotient of the data of the label in `X` at the pair by those at the centre is within `q ≤ 1/2`
of `1`.  The form and the configuration of the outer bonds do not enter. -/
theorem isInsideDatum_centredRows (h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳) (hX : X ∈ 𝒳)
    (hL : 28 ≤ C.L) (hY : (C.pi n ℓ.ord_le).unionSites X ⊆ Y₁) {Z : ℓ.ChainCentre G}
    {A : ℓ.ChainArguments N} {q : ℝ} (hq₀ : 0 ≤ q) (hq : q ≤ 1 / 2)
    (h : ∀ (hh : P.oldOrder n ≤ C.k), ∀ b ∈ C.bondsWithin (P.oldOrder n) hh
      (ℓ.oldNbhd X (P.oldOrder n) 3 \ ℓ.oldNbhd X (P.oldOrder n) 1),
      ‖((A.labelData X (P.oldOrder n) b.1 b.2 *
        ((Z.labelData X (P.oldOrder n) b.1 b.2 : G.carrier) : GLN)⁻¹ : GLN) : Mat) - 1‖ ≤ q)
    (W₁ : Finset (Site C.size)) (H : Form1 N C.size) (U : Config N C.size) :
    ℓ.IsInsideDatum P X 𝔫 Y₁ ((ℓ.labelSeqOn 𝔫.toBoundaryParams Y₁).centredRows W₁
      (ℓ.thirdLink P.toOperationParams 𝒳 𝔫.toBoundaryParams Y₁ Z)
      (ℓ.toDomainSeq.linkData (Z.pairLabelData P.toOperationParams 𝒳 A Y₁) H U)) (2 * q) := by
  have hXY : X ∈ ℓ.componentsIn 𝒳 Y₁ := mem_componentsIn.2 ⟨hX, hY⟩
  have hin (i) (hi : i ≤ C.k) (b)
      (hb : b ∈ (ℓ.labelSeqOn 𝔫.toBoundaryParams Y₁).layerBonds i hi)
      (hbX : b ∈ C.bondsWithin i hi (ℓ.componentInterior X)) :
      ℓ.toDomainSeq.linkData (Z.pairLabelData P.toOperationParams 𝒳 A Y₁) H U i b.1 b.2 =
        Z.pairLabelData P.toOperationParams 𝒳 A Y₁ i b.1 b.2 :=
    DomainSeq.linkData_of_mem hi (mem_layerBonds_of_labelSeqOn hL hY hb hbX)
  refine ⟨fun j hj c hc hcW ↦ ?_, fun hj c hc hcY hcW ↦ ?_⟩
  · by_cases hcS : c ∈ C.bondsWithin j hj W₁
    swap
    · exact DomainSeq.centredRows_toLBond_of_notMem hj hc hcS
    have hcX := bondsMeeting_componentInterior_two_subset
      (DomainSeq.le_of_mem_layerBonds (DomainSeq.localisedSeq_Ω_of_lt n.lt_succ_self) hc)
      (Scales.bondsMeeting_mono (h𝒳 X hX).oldNbhd_one_subset_componentInterior_two hcW)
    have hcN := (h𝒳.mem_bondsMeeting_chainNbhd_componentsIn_iff hX hY
      (Scales.bondsWithin_mono (componentInterior_subset X) hcX)).2 hcW
    rw [DomainSeq.centredRows_toLBond_of_mem hj hc hcS]
    refine bondRows_eq_of_eq_expU_mul (by simpa using Real.log_pos one_lt_two) ?_
    rw [hin j hj c hc hcX, Data.toComplex_apply,
      (h𝒳.thirdLink_data_apply hX hL hY Z hc hcX).1 hcW, ChainCentre.pairLabelData,
      gluedLabelData_of_mem_chainNbhd hcN]
    simp
  · by_cases hcS : c ∈ C.bondsWithin _ hj W₁
    swap
    · rw [DomainSeq.centredRows_toLBond_of_notMem hj hc hcS, norm_zero]
      positivity
    have hcX :=
      Scales.bondsWithin_mono (h𝒳 X hX).oldNbhd_oldOrder_three_subset_componentInterior hcY
    obtain ⟨h₁, h₂⟩ := Scales.mem_bondsWithin.1 hcY
    have hcW' := not_or.1 (mt Scales.mem_bondsMeeting.2 hcW)
    have hcN := mt (h𝒳.mem_bondsMeeting_chainNbhd_componentsIn_iff hX hY
      (Scales.bondsWithin_mono (componentInterior_subset X) hcX)).1 hcW
    rw [DomainSeq.centredRows_toLBond_of_mem hj hc hcS]
    refine norm_bondRows_le hq ?_
    rw [hin _ hj c hc hcX, Data.toComplex_apply,
      (h𝒳.thirdLink_data_apply hX hL hY Z hc hcX).2 hcW, ChainCentre.pairLabelData,
      h𝒳.gluedLabelData_of_mem_componentInterior hXY hcN hcX]
    exact h hj c (Scales.mem_bondsWithin.2
      ⟨mem_sdiff.2 ⟨h₁, hcW'.1⟩, mem_sdiff.2 ⟨h₂, hcW'.2⟩⟩)

end AreSmallOld

end Label

/-! ### The estimate on `𝐁₀` -/

section Box

variable [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} {L : ℕ}
  {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput}
  {Kd : BackgroundFieldNumbers} {eMc : ℕ} {c₉ B₈ c₁₀ c₁₄ C₂₄ : ℝ}

section Values

variable {C : CubeSystem} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G} {n : ℕ} {ℓ : Label C n}
  {P : ROperationParams} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)}
  {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳} {X : Finset (C.pi n ℓ.ord_le).Idx} {hX : X ∈ 𝒳}
  {R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)}
  {f : Finset (C.pi n ℓ.ord_le).Idx → Label.ComponentFields C n P.toOperationParams G}
  {𝒵 : ℓ.BodyCentre P.toOperationParams G 𝔫.cubeTest.hG}

omit [NeZero N] [CompactSpace G.carrier] in
/-- **The data of the last stage between `W_h^{∼1}` and `W_h^{∼3}`** are `e^{iB'}V_0` (Core,
`def:label-data`(i)): these bonds belong to `𝐁₀`. -/
theorem Label.IsSmallOld.lastStageData_apply_of_mem_bondsWithin_sdiff
    (hX : ℓ.IsSmallOld P.toOperationParams X) (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G)
    (Vn : Config N (C.cellNum n)) (V₀ F : ComplexData N C.toScales)
    (B' : ∀ i, Fin 4 × Site (C.cellNum i) → Mat) {hh : P.oldOrder n ≤ C.k}
    {b : Fin 4 × Site (C.cellNum (P.oldOrder n))} (hb : b ∈ C.bondsWithin (P.oldOrder n) hh
      (ℓ.oldNbhd X (P.oldOrder n) 3 \ ℓ.oldNbhd X (P.oldOrder n) 1)) :
    hX.lastStageData hL 𝔫 Vn V₀ B' F (P.oldOrder n) b.1 b.2 =
      expU (Complex.I • B' (P.oldOrder n) b) * V₀ (P.oldOrder n) b.1 b.2 := by
  obtain ⟨hbl, hb₀⟩ := hX.mem_layerBonds_and_mem_boxBonds_of_mem_bondsWithin_sdiff hL 𝔫 hb
  have hbd : b ∈ hX.stageDataBonds hL 𝔫 P.depth (P.oldOrder n) hh :=
    mem_inter.2 ⟨hbl, Scales.bondsWithin_mono
      (sdiff_subset.trans hX.oldNbhd_oldOrder_three_subset_unionSites) hb⟩
  rw [Label.IsSmallOld.lastStageData, ComplexData.piecewise_apply_of_mem hh hbd,
    ComplexData.piecewise_apply_of_mem hh hb₀]

/-- **The data of the label at the pair are `e^{iB'}V_0[𝐔]`** between `W_h^{∼1}` and `W_h^{∼3}`
(Core, the proof of `prop:third-inside`, "The data of the boxes"; `def:label-data`). -/
theorem Label.AreSmallOld.pairArguments_labelData_apply (h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳)
    (hX : X ∈ 𝒳) (s : ℝ) (U : Config N C.size) (H₁ H₂ H₃ : Form1 N C.size)
    {hh : P.oldOrder n ≤ C.k} {b : Fin 4 × Site (C.cellNum (P.oldOrder n))}
    (hb : b ∈ C.bondsWithin (P.oldOrder n) hh
      (ℓ.oldNbhd X (P.oldOrder n) 3 \ ℓ.oldNbhd X (P.oldOrder n) 1)) :
    (h𝒳.pairArguments hL 𝔫 R s 𝒵 U f H₁ H₂ H₃).labelData X (P.oldOrder n) b.1 b.2 =
      expU (Complex.I • (f X).box (P.oldOrder n) b) *
        ℓ.boxPairReferenceAt P X 𝔫 (R X) s (𝒵.box X) (C.complexAverages U n) (P.oldOrder n)
          b.1 b.2 := by
  have hbY := Scales.bondsWithin_mono sdiff_subset hb
  have hbl := (((h𝒳 X hX).stageLocalSeq_agreeIn_depth hL 𝔫 0).mem_layerBonds_iff hbY).2
    ((h𝒳 X hX).mem_layerBonds_and_mem_boxBonds_of_mem_bondsWithin_sdiff hL 𝔫 hb).1
  simp only [Label.AreSmallOld.pairArguments, dite_eq_left hX]
  rw [(h𝒳 X hX).pairLabelData_apply_of_mem_bondsWithin hL 𝔫 _ _ _ (Nat.zero_le _) hh hbl hbY,
    (h𝒳 X hX).lastStageData_apply_of_mem_bondsWithin_sdiff hL 𝔫 _ _ _ _ hb]

/-- **The data of the label at the centre are `e^{iB'}V_0[U]`** between `W_h^{∼1}` and `W_h^{∼3}`
(Core, the proof of `prop:third-inside`, "The data of the boxes"; `def:label-data`), with the
averages `V` of `U`, for every centre `Z` of the chain with the data of `𝒵` in `X`. -/
theorem Label.AreSmallOld.IsLabelCentreAt.labelData_apply {ε : ℝ} {V : GField G (C.cellNum n)}
    (h𝒵 : h𝒳.IsLabelCentreAt hL 𝔫 R hX 𝒵 f K Kd c₉ B₈ ε V) {Z : ℓ.ChainCentre G}
    (hc : Z.labelData X =
      (h𝒳 X hX).realLabelData hL 𝔫 (𝒵.label X).data (𝒵.label X).coord 0)
    {hh : P.oldOrder n ≤ C.k} {b : Fin 4 × Site (C.cellNum (P.oldOrder n))}
    (hb : b ∈ C.bondsWithin (P.oldOrder n) hh
      (ℓ.oldNbhd X (P.oldOrder n) 3 \ ℓ.oldNbhd X (P.oldOrder n) 1)) :
    ((Z.labelData X (P.oldOrder n) b.1 b.2 : G.carrier) : GLN) =
      expU (Complex.I • (f X).box (P.oldOrder n) b) *
        ℓ.boxPairReferenceAt P X 𝔫 (R X) (c₉ * (C.M : ℝ)⁻¹ ^ 10) (𝒵.box X) V.toConfig
          (P.oldOrder n) b.1 b.2 := by
  rw [hc, (h𝒳 X hX).realLabelData_apply_of_mem_bondsWithin hL 𝔫 _ _ 0 hh
      (Scales.bondsWithin_mono sdiff_subset hb), ← Data.toComplex_apply, h𝒵.data_eq,
    Label.IsSmallOld.lastStageDataAt_eq, ← h𝒵.box_eq,
    (h𝒳 X hX).lastStageData_apply_of_mem_bondsWithin_sdiff hL 𝔫 _ _ _ _ hb]

end Values

/-- **`‖B̂_1‖ ≤ 6ϑ a_h/a_n` on `𝐁₀`, and `B̂_1 = 0` near the old region** (Core,
`prop:third-inside`, its last sentence, `ϑ = C₂₄M⁷ε`).  In the setting of `prop:box-pair` at `ε`,
with `ϑ ≤ 1/6`, let the plaquettes of `V` in `X` be at most `ε`, and let `M^n(𝐔) = e^{i𝔠}V` with
`‖𝔠‖ ≤ ε` on the bonds in `X` with no end in `Λ_X`.  Let the centres of the box and of the data of
the label in `X` be those at `V`, let `Z` be a centre of the chain with these data in `X`, and let
the field `B'` of the box have its values in `𝔤`.  Then
the rows of the data of the third link on a domain `Y₁ ⊇ X`, at the pair and about the centre, have
the properties `Label.IsInsideDatum` with `b₀ = 6ϑ a_h/a_n`.

By `prop:box-pair`(iv) at the pair and at `V`, the reference fields `V_0[𝐔]` and `V_0[U]` are within
`ϑ a_h/a_n` of `1`.  The field `B'` is the same in both data, and `e^{iB'}` is unitary. -/
theorem MinimiserConstants.IsBoxPairConstants.isInsideDatum_centredRows
    (hbox : K.IsBoxPairConstants hr hG Kd eMc c₉ B₈ c₁₀ c₁₄ C₂₄) {C : CubeSystem} {hL : 28 ≤ C.L}
    {𝔫 : StageNumbers C G} (h𝔫 : 𝔫.MinimiserSetting K hr hG eMc)
    (h𝔱 : 𝔫.UsesAxialOrMeanTransports) {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
    {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳}
    {X : Finset (C.pi n ℓ.ord_le).Idx} {hX : X ∈ 𝒳} {ε : ℝ} (hε : 0 < ε)
    (h16 : (C.M : ℝ) ^ 16 * ε ≤ 5 * c₁₀) (h5 : (C.M : ℝ) ^ 5 * C.R n * ε ≤ 5 * c₁₀)
    (h₁₄ : C₂₄ * (C.M : ℝ) ^ 7 * ε ≤ c₁₄) (hϑ₀ : 0 ≤ C₂₄ * (C.M : ℝ) ^ 7 * ε)
    (hϑ : C₂₄ * (C.M : ℝ) ^ 7 * ε ≤ 1 / 6) {V : GField G (C.cellNum n)}
    (hV : C.PlaqSmallOn n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X) ε V)
    {R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)}
    {f : Finset (C.pi n ℓ.ord_le).Idx → Label.ComponentFields C n P.toOperationParams G}
    {𝒵 : ℓ.BodyCentre P.toOperationParams G 𝔫.cubeTest.hG}
    (hB : ∀ hh, ∀ b ∈ (h𝒳 X hX).boxBonds hL (P.oldOrder n) hh,
      (f X).box (P.oldOrder n) b ∈ G.lie)
    (h𝒵 : h𝒳.IsLabelCentreAt hL 𝔫 R hX 𝒵 f K Kd c₉ B₈ ε V) {Z : ℓ.ChainCentre G}
    (hc : Z.labelData X =
      (h𝒳 X hX).realLabelData hL 𝔫 (𝒵.label X).data (𝒵.label X).coord 0)
    {U : Config N C.size} (hU : G.IsMoveOn (C.outerBonds n ℓ.ord_le
      ((C.pi n ℓ.ord_le).unionSites X) (ℓ.treatedBox P.toOperationParams X)) V.toConfig ε
        (C.complexAverages U n))
    {Y₁ : Finset (Site C.size)} (hY : (C.pi n ℓ.ord_le).unionSites X ⊆ Y₁)
    (W₁ : Finset (Site C.size)) (H₁ H₂ H₃ H : Form1 N C.size) (U₂ : Config N C.size) :
    ℓ.IsInsideDatum P X 𝔫 Y₁ ((ℓ.labelSeqOn 𝔫.toBoundaryParams Y₁).centredRows W₁
      (ℓ.thirdLink P.toOperationParams 𝒳 𝔫.toBoundaryParams Y₁ Z)
      (ℓ.toDomainSeq.linkData (Z.pairLabelData P.toOperationParams 𝒳
        (h𝒳.pairArguments hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) 𝒵 U f H₁ H₂ H₃) Y₁) H U₂))
      (6 * (C₂₄ * (C.M : ℝ) ^ 7 * ε) * (C.spacing (P.oldOrder n) / C.spacing n)) := by
  obtain ⟨t, ht⟩ := h𝔫.exists_ofRetained_eq h𝔱
  have hhn := (h𝒳 X hX).oldOrder_lt
  have hn₀ := C.spacing_pos n
  have hh₀ := C.spacing_pos (P.oldOrder n)
  set ϑ := C₂₄ * (C.M : ℝ) ^ 7 * ε with hϑdef
  set ρ := C.spacing (P.oldOrder n) / C.spacing n with hρ
  have hρ₀ : 0 ≤ ρ := (div_pos hh₀ hn₀).le
  have hρ₁ : ρ ≤ 1 := (div_le_one hn₀).2 (C.spacing_monotone hhn.le)
  have hϑρ : ϑ * ρ ≤ 1 / 6 := (mul_le_of_le_one_right hϑ₀ hρ₁).trans hϑ
  have hϑρ₀ : 0 ≤ ϑ * ρ := mul_nonneg hϑ₀ hρ₀
  have key (W) (hW : G.IsMoveOn _ _ ε W) := hbox C hL 𝔫 h𝔫.toUsesMinimiserConstants h𝔫.eMc_le_eM₂ t
    ht.symm n ℓ P X (h𝒳 X hX) ε hε h16 h5 h₁₄ V hV (R X) W hW
  rw [show 6 * ϑ * ρ = 2 * (3 * (ϑ * ρ)) by ring]
  refine h𝒳.isInsideDatum_centredRows hX hL hY (by positivity) (by linarith) (fun hh b hb ↦ ?_)
    W₁ H U₂
  have hb₀ := ((h𝒳 X hX).mem_layerBonds_and_mem_boxBonds_of_mem_bondsWithin_sdiff hL 𝔫 hb).2
  have e := h𝒵.labelData_apply hc hb
  rw [h𝒳.pairArguments_labelData_apply hX _ _ _ _ _ hb, e, mul_inv_rev, mul_assoc,
    ← mul_assoc _ _ (expU _)⁻¹, ← mul_assoc,
    LatticePaths.norm_conj_sub_one' (G.unitary _ (G.expU_I_smul_mem (hB hh b hb₀))), h𝒵.box_eq]
  -- `prop:box-pair`(iv) at the pair and at the centre
  refine (Units.norm_mul_inv_sub_one_le _ _
    ((key _ hU).norm_reference_sub_one_le_of_lt _ hh hhn b hb₀)
    ((key _ (.self hG hε.le)).norm_reference_sub_one_le_of_lt _ hh hhn b hb₀)
      (by linarith)).trans ?_
  rw [div_le_iff₀ (by linarith)]
  nlinarith

end Box

end CoreLean.WilsonLoop
