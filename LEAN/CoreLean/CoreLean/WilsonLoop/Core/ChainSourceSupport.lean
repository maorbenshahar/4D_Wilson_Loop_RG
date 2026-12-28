module

public import CoreLean.WilsonLoop.Core.ChainFrameAway
public import CoreLean.WilsonLoop.Core.ChainSourceSum
public import CoreLean.WilsonLoop.Core.CurrentMoveForms

/-!
# The supports of the inner sources of a chain — `lem:kept-anchors`(i)

Core (`Continuum Limit Drafts/BALABAN_CORE.tex`), the proof of `lem:kept-anchors`(i): the terms of
the sum `𝔑` of `eq:chain-sources` which contain the forms `𝒜°`, `𝒜°₁` or the functions `E°₃`,
`E°₂`, `E°₁` are weighted suprema of quantities which vanish outside the union `𝒵` of the treated
components: these forms and functions live in the boxes, near `𝒲₂`, and in the supports of the
functions `χ_X` of the stages, "all of which lie in `𝒵`".

The numbers `N(c; y) + [c]_β(y)` read the form `c` within the unit `a(y) + 1 ≤ a_n + 1` of `y`, so
that they vanish outside `𝒵` only if the support of `c` keeps this distance from the complement of
`𝒵`.  It does: `𝒲₂` is at a distance of `3Ma_n` from it, and the sets `D_j` of the stages lie in
the sets `X^{∼-2}`.

## Main definitions

* `Label.AreSmallOld.IsThirdSourceSupport`: the supports of `𝒜°₁` and `E°₁`, from
  `prop:third-configuration`(i), (ii).

## Main statements

* `LocalisedSetting.unitNorm_add_unitHolder_eq_zero`: the numbers of a form which vanishes near `y`.
* `Label.AreSmallOld.IsSecondSource.unit_inner_eq_zero`,
  `Label.AreSmallOld.IsThirdSourceSupport.unit_inner_eq_zero`: the forms `𝒜°` and `𝒜°₁`.
* `Label.AreSmallOld.centre_mem_treatedRegion_of_firstExponent_ne_zero`,
  `Label.AreSmallOld.IsSecondSource.centre_mem_treatedRegion`,
  `Label.AreSmallOld.IsThirdSourceSupport.centre_mem_treatedRegion`: the functions `E°_i`.

## References

* Core `lem:kept-anchors`(i), `eq:chain-sources`, `prop:first-configuration`,
  `prop:second-configuration`(i), (ii), `prop:third-configuration`(i), (ii).
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks CubeGrid SmallFieldBlocks Transports

variable {N : ℕ}

/-- The numbers `N(c; y)` and `[c]_β(y)` of a form which vanishes within `a(y) + 1` of `y` are zero
(Core, `eq:unit-norms`). -/
theorem LocalisedSetting.unitNorm_add_unitHolder_eq_zero {S : Scales} {e e' R R' : ℕ}
    {he : e ≤ S.mT} {he' : e' ≤ S.mT} (𝔖 : LocalisedSetting he R he' R') {β : ℝ}
    {U : Config N S.size} {c : Form1 N S.size} {y : Site S.size}
    (h : ∀ μ x, dinf y x ≤ S.L ^ 𝔖.D.toDomSeq.sc y + 1 → c μ x = 0) :
    unitNorm U c (𝔖.D.spacingAt y) y + 𝔖.unitHolder β U c y = 0 := by
  have h₀ (μ) : c μ y = 0 := h μ y ((dinf_self y).trans_le (Nat.zero_le _))
  have h₁ (μ ν) : c ν (y + unit _ μ) = 0 := h ν _ <| by
    rw [dinf_comm]
    exact (dinf_add_unit y μ).trans (Nat.le_add_left 1 _)
  rw [𝔖.unitHolder_congr_form (c' := 0) h, unitHolder_zero, add_zero]
  simp [unitNorm, gradU, Dfw, h₀, h₁, ← Pi.zero_def, Ad]

namespace Label

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
  {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)}

namespace AreSmallOld

/-! ### Distances from the complement of `𝒵` -/

/-- **The sites near `𝒲₂` keep a distance from the complement of `𝒵`** (Core, the proof of
`lem:kept-anchors`(i)): a site within `8M_c a_h` of `𝒲₂` is farther than `a_n + 2` from every site
outside `𝒵`. -/
theorem lt_dinf_of_mem_siteNbhd_chainNbhd (h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳) {eMc : ℕ}
    (heMc : eMc + 2 ≤ C.eM) {x y : Site C.size}
    (hx : x ∈ siteNbhd (ℓ.chainNbhd P.toOperationParams 𝒳 2)
      (8 * C.L ^ eMc * C.L ^ P.oldOrder n)) (hy : y ∉ ℓ.treatedRegion 𝒳) :
    C.L ^ n + 2 < dinf y x := by
  obtain ⟨w, hw, hxw⟩ := mem_siteNbhd.1 hx
  have h₁ := h𝒳.distGE_chainNbhd_two_compl_chainReducedRegion w hw y (mem_compl.2 fun h ↦ hy
    (h𝒳.treatedBoxRegion_subset_treatedRegion (h𝒳.chainReducedRegion_subset_treatedBoxRegion h)))
  have h₂ : 8 * C.L ^ eMc * C.L ^ P.oldOrder n ≤ C.M * C.L ^ n := by
    refine Nat.mul_le_mul ?_ (Nat.pow_le_pow_right C.L_pos (P.oldOrder_le n))
    calc 8 * C.L ^ eMc ≤ C.L ^ 2 * C.L ^ eMc :=
          Nat.mul_le_mul_right _ (by have := C.three_le_L; nlinarith)
      _ = C.L ^ (eMc + 2) := by ring
      _ ≤ C.M := Nat.pow_le_pow_right C.L_pos heMc
  have h₃ : 3 * C.L ^ n ≤ C.M * C.L ^ n := Nat.mul_le_mul_right _ <|
    C.three_le_L.trans (Nat.le_self_pow (by omega) _)
  have h₄ : 0 < C.L ^ n := pow_pos C.L_pos _
  have h₅ := dinf_triangle w x y
  rw [dinf_comm w x, dinf_comm x y] at h₅
  omega

/-- **A bond with an end in a box begins in `𝒵`** (Core, the proof of `lem:kept-anchors`(i)): the
boxes are at a distance of more than `a_n` from the complements of the components. -/
theorem centre_mem_treatedRegion_of_mem_bondsMeeting (h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳)
    {i : ℕ} {hi : i ≤ C.k} (hin : i ≤ n) {b : Fin 4 × Site (C.cellNum i)}
    (hb : b ∈ C.bondsMeeting i hi (ℓ.treatedBoxRegion P.toOperationParams 𝒳)) :
    (C.cells i hi).centre b.2 ∈ ℓ.treatedRegion 𝒳 := by
  rw [treatedBoxRegion, Scales.bondsMeeting_biUnion, mem_biUnion] at hb
  obtain ⟨X, hX, hb⟩ := hb
  exact unionSites_subset_treatedRegion hX (Scales.mem_bondsWithin.1
    (Scales.bondsMeeting_subset_bondsWithin hi (h𝒳 X hX).treatedBox_subset_unionSites
      ((h𝒳 X hX).distGE_treatedBox_compl.mono (Nat.le_mul_of_pos_left _ (by norm_num)) subset_rfl
        subset_rfl)
      ((Nat.pow_le_pow_right C.L_pos hin).trans (C.pow_le_M_mul_R_mul_pow n)) hb)).1

/-- The units of a sequence with smaller domains than the new sequence are at most `a_n`. -/
theorem sc_le_of_Ω_subset (h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳) (hL : 28 ≤ C.L) {e R : ℕ}
    {he : e ≤ C.mT} {D : DomainSeq C.toScales e he R}
    (hD : ∀ i, D.Ω i ⊆ (h𝒳.chainNewSeq hL).Ω i) (x : Site C.size) : D.toDomSeq.sc x ≤ n :=
  DomainSeq.sc_le_of_notMem fun h ↦
    notMem_empty x (chainNewSeq_Ω_succ (h𝒳 := h𝒳) (hL := hL) ▸ hD _ h)

/-! ### The first and the second link -/

/-- **The function `E°₃` lives in the boxes** (Core, `prop:first-configuration`), whose bonds begin
in `𝒵`. -/
theorem centre_mem_treatedRegion_of_firstExponent_ne_zero
    (h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳) {G : GaugeGroup N} [CompactSpace G.carrier]
    {𝔫 : StageNumbers C G} {R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)} {s : ℝ}
    {z : Finset (C.pi n ℓ.ord_le).Idx → BoxPairCentre C n G} {U : Config N C.size} {i : ℕ}
    {hi : i ≤ C.k} (hin : i ≤ n) {b : Fin 4 × Site (C.cellNum i)}
    (hb : ℓ.firstExponent P 𝒳 𝔫 R s z U i b.1 b.2 ≠ 0) :
    (C.cells i hi).centre b.2 ∈ ℓ.treatedRegion 𝒳 :=
  h𝒳.centre_mem_treatedRegion_of_mem_bondsMeeting hin
    (not_imp_comm.1 (firstExponent_of_notMem (hi := hi)) hb)

section Links

variable {G : GaugeGroup N} {ν : FlowNumbers}
  {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G}
  {Y Y₁ Y₂ : Finset (C.pi n ℓ.ord_le).Idx} {Z : ℓ.ChainCentre G} {K ς β : ℝ}
  {J : LinkArgument N C.toScales} {h h₀ : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
  {U : Config N C.size}

/-- The setting of the second link. -/
local notation "𝔖₂" =>
  secondSetting h𝒳 (StageNumbers.toBoundaryParams 𝔫) hL (CubeGrid.unionSites (C.pi n ℓ.ord_le) Y₂)

/-- The setting of the third link. -/
local notation "𝔖₁" =>
  thirdSetting h𝒳 (StageNumbers.toBoundaryParams 𝔫) hL (CubeGrid.unionSites (C.pi n ℓ.ord_le) Y₁)

/-- **The numbers of the form `𝒜°` vanish outside `𝒵`** (Core, the proof of `lem:kept-anchors`(i)),
by `prop:second-configuration`(i). -/
theorem IsSecondSource.unit_inner_eq_zero (H : h𝒳.IsSecondSource hL 𝔫 ν Y₂ Z K ς J h h₀)
    {y : Site C.size} (hy : y ∉ ℓ.treatedRegion 𝒳) :
    unitNorm U J.inner ((𝔖₂).D.spacingAt y) y + (𝔖₂).unitHolder β U J.inner y = 0 := by
  refine (𝔖₂).unitNorm_add_unitHolder_eq_zero fun μ x hx ↦ H.inner_eq_zero μ x fun hxW ↦ ?_
  have h₁ := h𝒳.lt_dinf_of_mem_siteNbhd_chainNbhd 𝔫.toBoundaryParams.eMc_add_two_le hxW hy
  have h₂ := Nat.pow_le_pow_right C.L_pos (h𝒳.sc_le_of_Ω_subset hL (D := (𝔖₂).D)
    (fun i ↦ chainOldΩ_subset_chainNewΩ i) y)
  omega

/-- **The function `E°₂` lives on bonds which begin in `𝒵`** (Core, the proof of
`lem:kept-anchors`(i)), by `prop:second-configuration`(ii). -/
theorem IsSecondSource.centre_mem_treatedRegion (H : h𝒳.IsSecondSource hL 𝔫 ν Y₂ Z K ς J h h₀)
    {i : ℕ} {hi : i ≤ C.k} {b : Fin 4 × Site (C.cellNum i)} (hb : b ∈ (𝔖₂).D'.layerBonds i hi)
    (hbY : b ∈ C.bondsWithin i hi (𝔖₂).Y) (hne : J.exponent i b.1 b.2 ≠ 0) :
    (C.cells i hi).centre b.2 ∈ ℓ.treatedRegion 𝒳 := by
  refine h𝒳.centre_mem_treatedRegion_of_mem_bondsMeeting
    (DomainSeq.le_of_mem_layerBonds (outerSetting_Ω_succ _) hb) ?_
  by_contra hbΛ
  exact hne (H.exponent_eq_zero i hi b hb hbY (.inr fun hb' ↦ hbΛ
    (Scales.bondsMeeting_mono h𝒳.chainReducedRegion_subset_treatedBoxRegion hb')))

/-! ### The third link -/

variable (h𝒳 hL 𝔫 Y₁) in
/-- **The supports of the data of the third link** (Core, `prop:third-configuration`(i), (ii)), for
the functions `χ_X` of the components:

* `𝒜°₁` vanishes on the bonds with both ends at a distance of more than `8M_c a_h` from `𝒲₂` and
  outside the supports of the functions `χ_X`; it is continued by zero to the bonds outside the
  domain of the link;
* `E°₁` vanishes on the bonds of the refinement with no end in a box and no site of the cells of
  their ends in the support of a function `χ_X`.  The bonds of `𝐁₀`, on which the Core has `E°₁`
  also, have an end in a box. -/
structure IsThirdSourceSupport (χ : Finset (C.pi n ℓ.ord_le).Idx → Site C.size → ℝ)
    (J : LinkArgument N C.toScales) : Prop where
  inner_eq_zero : ∀ μ x, (∀ z, z = x ∨ z = x + unit _ μ →
    z ∉ siteNbhd (ℓ.chainNbhd P.toOperationParams 𝒳 2)
      (8 * C.L ^ 𝔫.toBoundaryParams.eMc * C.L ^ P.oldOrder n) ∧ ∀ X ∈ 𝒳, χ X z = 0) →
        J.inner μ x = 0
  exponent_eq_zero : ∀ i hi, ∀ b ∈ (𝔖₁).D'.layerBonds i hi, b ∈ C.bondsWithin i hi (𝔖₁).Y →
    b ∉ C.bondsMeeting i hi (ℓ.treatedBoxRegion P.toOperationParams 𝒳) →
      (∀ X ∈ 𝒳, ∀ z ∈ C.bondCells hi b, χ X z = 0) → J.exponent i b.1 b.2 = 0

/-- A site within `2a_n` of a site of the support of a function `χ_X` lies in `𝒵` (Core, the proof
of `lem:kept-anchors`(i)). -/
private theorem mem_treatedRegion_of_dinf_le (h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳)
    {χ : Finset (C.pi n ℓ.ord_le).Idx → Site C.size → ℝ}
    (hχ : ∀ X ∈ 𝒳, ∀ x, χ X x ≠ 0 → ∃ z ∈ ℓ.stageCells P.toOperationParams X,
      dinf x z ≤ 2 * C.L ^ ℓ.toDomainSeq.toDomSeq.sc z)
    {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : X ∈ 𝒳) {x y : Site C.size} (hx : χ X x ≠ 0)
    (hxy : dinf y x ≤ 2 * C.L ^ n) : y ∈ ℓ.treatedRegion 𝒳 := by
  obtain ⟨z, hz, hxz⟩ := hχ X hX x hx
  have h₁ := Nat.pow_le_pow_right C.L_pos (sc_toDomainSeq_le (ℓ := ℓ) z)
  have h₂ := dinf_triangle y x z
  exact unionSites_subset_treatedRegion hX
    ((h𝒳 X hX).mem_unionSites_of_dinf_stageCells_le_four_mul hz (by omega))

namespace IsThirdSourceSupport

variable {χ : Finset (C.pi n ℓ.ord_le).Idx → Site C.size → ℝ}
  (H : h𝒳.IsThirdSourceSupport hL 𝔫 Y₁ χ J)
  (hχ : ∀ X ∈ 𝒳, ∀ x, χ X x ≠ 0 → ∃ z ∈ ℓ.stageCells P.toOperationParams X,
    dinf x z ≤ 2 * C.L ^ ℓ.toDomainSeq.toDomSeq.sc z)
include H hχ

/-- **The numbers of the form `𝒜°₁` vanish outside `𝒵`** (Core, the proof of
`lem:kept-anchors`(i)), by `prop:third-configuration`(i). -/
theorem unit_inner_eq_zero {y : Site C.size} (hy : y ∉ ℓ.treatedRegion 𝒳) :
    unitNorm U J.inner ((𝔖₁).D.spacingAt y) y + (𝔖₁).unitHolder β U J.inner y = 0 := by
  refine (𝔖₁).unitNorm_add_unitHolder_eq_zero fun μ x hx ↦ H.inner_eq_zero μ x fun z hz ↦ ?_
  have h₁ := Nat.pow_le_pow_right C.L_pos (sc_toDomainSeq_le (ℓ := ℓ) y)
  have hz' : dinf y z ≤ C.L ^ n + 2 := by
    have h₂ : dinf x z ≤ 1 := by
      rcases hz with rfl | rfl
      · simp
      · exact (dinf_comm _ _).trans_le (dinf_add_unit x μ)
    exact (dinf_triangle y x z).trans ((add_le_add hx h₂).trans (Nat.add_le_add_right h₁ 2))
  refine ⟨fun h ↦ (h𝒳.lt_dinf_of_mem_siteNbhd_chainNbhd 𝔫.toBoundaryParams.eMc_add_two_le h
    hy).not_ge hz', fun X hX ↦ by_contra fun h ↦ hy ?_⟩
  have h₃ := (h𝒳 X hX).isActive.baseOrder_add_one_lt
  have h₄ : C.L ≤ C.L ^ n := Nat.le_self_pow (by omega) _
  have h₅ := C.three_le_L
  exact mem_treatedRegion_of_dinf_le h𝒳 hχ hX h (by omega)

/-- **The function `E°₁` lives on bonds which begin in `𝒵`** (Core, the proof of
`lem:kept-anchors`(i)), by `prop:third-configuration`(ii). -/
theorem centre_mem_treatedRegion {i : ℕ} {hi : i ≤ C.k} {b : Fin 4 × Site (C.cellNum i)}
    (hb : b ∈ (𝔖₁).D'.layerBonds i hi) (hbY : b ∈ C.bondsWithin i hi (𝔖₁).Y)
    (hne : J.exponent i b.1 b.2 ≠ 0) : (C.cells i hi).centre b.2 ∈ ℓ.treatedRegion 𝒳 := by
  have hin := DomainSeq.le_of_mem_layerBonds (outerSetting_Ω_succ _) hb
  by_contra hc
  refine hne (H.exponent_eq_zero i hi b hb hbY
    (fun h ↦ hc (h𝒳.centre_mem_treatedRegion_of_mem_bondsMeeting hin h)) fun X hX z hz ↦
      by_contra fun hz₀ ↦ hc (mem_treatedRegion_of_dinf_le h𝒳 hχ hX hz₀ ?_))
  have h₁ := Nat.pow_le_pow_right C.L_pos hin
  have h₂ : dinf z ((C.cells i hi).centre ((C.cells i hi).cubeOf z)) ≤ _ :=
    dinf_centre_le (r := 0) fun μ ↦ by rw [sub_self, cd_zero]
  have h₃ : dinf ((C.cells i hi).centre b.2)
      ((C.cells i hi).centre (b.2 + unit (C.cellNum i) b.1)) ≤ C.L ^ i :=
    (C.cells i hi).dinf_centre_add_unit_le b.2 b.1
  rw [dinf_comm] at h₂
  have hs : (C.cells i hi).side = C.L ^ i := rfl
  rw [hs] at h₂
  rcases Scales.mem_bondCells.1 hz with h | h <;> rw [h] at h₂
  · omega
  · have := dinf_triangle ((C.cells i hi).centre b.2)
      ((C.cells i hi).centre (b.2 + unit (C.cellNum i) b.1)) z
    omega

end IsThirdSourceSupport

end Links

end AreSmallOld

end Label

end CoreLean.WilsonLoop

end
