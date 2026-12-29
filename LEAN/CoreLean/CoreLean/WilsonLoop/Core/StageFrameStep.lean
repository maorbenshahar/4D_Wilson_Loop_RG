module

public import CoreLean.WilsonLoop.Core.ChainFarLastLink
public import CoreLean.WilsonLoop.Core.ChainSecondTransform
public import CoreLean.WilsonLoop.Core.LabelDataStageResponse
public import CoreLean.WilsonLoop.Core.LinkDifference
public import CoreLean.WilsonLoop.Core.LinkSource
public import CoreLean.WilsonLoop.Core.ThirdLinkData

/-!
# One comparison of stages in the frame

Core, proof of `lem:stage-frame`, (b)–(d). The comparison of the layer data reads the preceding
frame only on the two cells of the bond. The comparison of the moves uses rows in a single
Landau chart, as in `thm:background-field`(iv). The application of `lem:chain-link` is separate:
it requires a base on the current setting and the identification of the minimiser there.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open AverageHolo Lattices RetainedVariational SequenceIndex SmallFieldBlocks

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {S : Scales}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

omit [NeZero N] in
/-- A left move of the average becomes the move by the inverse adjoint inside the frame
(Core, `lem:stage-frame` (b)). -/
theorem stageAverage_move {i : ℕ} {hi : i ≤ S.k} {b : Fin 4 × Site (S.cellNum i)}
    {V W : Config N S.size} {k : Site S.size → GLN}
    (h : EqOnBondsIn (S.bondCells hi b) V (W.gauge k)) (B : Mat) :
    expU (Complex.I • B) * S.complexAverage i hi V b.1 b.2 =
      k ((S.cells i hi).centre b.2) *
        (expU (Complex.I • Ad (k ((S.cells i hi).centre b.2))⁻¹ B) *
          S.complexAverage i hi W b.1 b.2) *
        (k ((S.cells i hi).centre (b.2 + unit _ b.1)))⁻¹ := by
  rw [Scales.complexAverage_congr h, Scales.complexAverage_gauge, Config.gauge,
    ← Ad_smul, ← expU_conj, inv_inv]
  group
  rfl

namespace Label.IsSmallOld

variable [CompactSpace G.carrier] {C : CubeSystem} {𝔫 : StageNumbers C G}
  {n : ℕ} {ℓ : Label C n} {P : OperationParams}
  {X : Finset (C.pi n ℓ.ord_le).Idx} {hX : ℓ.IsSmallOld P X} {hL : 28 ≤ C.L}
  {Z : ℓ.RealCentre P X 𝔫.cubeTest.hG} {W : ComplexData N C.toScales}
  {A : Label.StageForms N C n P} {m : ℕ}

/-- On a changed bond the left move acts directly on the preceding average. The datum of
the preceding stage need not be prescribed on this bond (`def:label-data`, `eq:label-data`). -/
theorem IsLabelDataDefined.stageFine_move (hd : hX.IsLabelDataDefined hL 𝔫 Z W A)
    (hm : P.oldOrder n + m < n) {b : Fin 4 × Site (C.cellNum (P.oldOrder n + m))}
    (hb : b ∈ ℓ.stageFineBonds P X (P.oldOrder n + m) hm) :
    ∃ B : Mat, ‖B‖ ≤ 2 * (1 + 2 * C.L ^ 3 * unitConst 𝔫.cubeTest.r C.L) * ‖A m hm‖ ∧
      hX.pairLabelData hL 𝔫 Z W A m (P.oldOrder n + m) b.1 b.2 =
        expU (Complex.I • B) * C.complexAverage (P.oldOrder n + m) (hm.trans_le ℓ.ord_le).le
          (hX.pairLabelConfig hL 𝔫 Z W A (m + 1)) b.1 b.2 := by
  have h3 := C.three_le_cellNum_succ (hm.trans_le ℓ.ord_le)
  have : NeZero (C.cellNum (P.oldOrder n + m + 1)) := ⟨by omega⟩
  have : NeZero (C.L * C.cellNum (P.oldOrder n + m + 1)) := ⟨by
    have := C.L_pos; positivity⟩
  have hs := hd.step m hm
  obtain ⟨B, hB, he⟩ := exists_linearisedMove_eq 𝔫.cubeTest.hr C.odd_L (by omega) hs.near
    hs.norm_unitProj_lt.le b.1 (b.2.cast (ℓ.cellNum_eq_of_lt hm))
  refine ⟨B, hB, ?_⟩
  rw [hX.pairLabelData_apply_of_mem hL 𝔫 Z hm hb, he, Config.cast_apply_cast]

/-- The changed and unchanged layer bonds of (b). The preceding minimiser must attain its
prescribed average on the unchanged bonds. The factorisation near the real group is needed
only at the initial centre of a changed bond. -/
theorem IsLabelDataDefined.stageFrame_move (hd : hX.IsLabelDataDefined hL 𝔫 Z W A)
    (hm : P.oldOrder n + m < n) {i : ℕ} {hi : i ≤ C.k} {b : Fin 4 × Site (C.cellNum i)}
    (hb : b ∈ (hX.stageLocalSeq hL 𝔫 m).layerBonds i hi)
    {V : Config N C.size} {k : Site C.size → GLN}
    (hf : EqOnBondsIn (C.bondCells hi b) (hX.pairLabelConfig hL 𝔫 Z W A (m + 1)) (V.gauge k))
    (ha : b ∈ (hX.stageLocalSeq hL 𝔫 (m + 1)).layerBonds i hi →
      hX.pairLabelData hL 𝔫 Z W A (m + 1) i b.1 b.2 =
        C.complexAverage i hi (hX.pairLabelConfig hL 𝔫 Z W A (m + 1)) b.1 b.2)
    (hk : ∀ e : i = P.oldOrder n + m, (b.1, b.2.cast (congrArg C.cellNum e)) ∈
      ℓ.stageFineBonds P X (P.oldOrder n + m) hm → ∃ w g : GLN,
        k ((C.cells i hi).centre b.2) = w * g ∧ ‖(w : Mat) - 1‖ ≤ 1 / 4 ∧ g ∈ G.carrier)
    {δ : ℝ} (hδ : ‖A m hm‖ ≤ δ) :
    ∃ E : Mat, ‖E‖ ≤ 4 * (1 + 2 * C.L ^ 3 * unitConst 𝔫.cubeTest.r C.L) * δ ∧
      ((∀ e : i = P.oldOrder n + m, (b.1, b.2.cast (congrArg C.cellNum e)) ∉
        ℓ.stageFineBonds P X (P.oldOrder n + m) hm) → E = 0) ∧
      hX.pairLabelData hL 𝔫 Z W A m i b.1 b.2 =
        k ((C.cells i hi).centre b.2) *
          (expU (Complex.I • E) * C.complexAverage i hi V b.1 b.2) *
          (k ((C.cells i hi).centre (b.2 + unit _ b.1)))⁻¹ := by
  have hK := unitConst_pos 𝔫.cubeTest.hr.pos C.L_pos
  by_cases h : ∀ e : i = P.oldOrder n + m, (b.1, b.2.cast (congrArg C.cellNum e)) ∉
      ℓ.stageFineBonds P X (P.oldOrder n + m) hm
  · obtain ⟨hb', he⟩ := hX.pairLabelData_apply_of_notMem hL Z W A hm hb h
    have := (norm_nonneg _).trans hδ
    refine ⟨0, by rw [norm_zero]; positivity, fun _ ↦ rfl, ?_⟩
    rw [he, ha hb', Scales.complexAverage_congr hf, Scales.complexAverage_gauge, Config.gauge]
    simp
    rfl
  · push Not at h
    obtain ⟨rfl, hbf⟩ := h
    obtain ⟨w, g, he, hw, hg⟩ := hk rfl hbf
    obtain ⟨B, hB, hdata⟩ := hd.stageFine_move hm hbf
    refine ⟨_, ?_, fun h ↦ absurd hbf (h rfl), hdata.trans (stageAverage_move hf B)⟩
    rw [he]
    refine (norm_Ad_mul_le_two hw hg B).2.trans ?_
    calc _ ≤ 2 * (2 * (1 + 2 * C.L ^ 3 * unitConst 𝔫.cubeTest.r C.L) * δ) := by
                exact mul_le_mul_of_nonneg_left (hB.trans
                  (mul_le_mul_of_nonneg_left hδ (by positivity))) (by norm_num)
         _ = _ := by ring

end Label.IsSmallOld

namespace DomainSeq

variable {e R : ℕ} {he : e ≤ S.mT} [NeZero R] {D : DomainSeq S e he R}
  {hG : G.LieInput} {W : Finset (Site S.size)} {V : Data G S} {U : GField G S.size}
  {r βb : ℝ} {Kd : BackgroundFieldNumbers} {B P : LBond D.toSeqDom → Matrix (Fin N) (Fin N) ℂ}

/-- Part (c) before changing gauge. Take `Z` to be the initial centres of the changed rows,
`A = 2 K_sc δ'_j` and `d` a lower bound on the distances from the site to those centres.
This also applies to the box and boundary rows of the last stage. -/
theorem stageMove_sub_le {F F₀} {r₀ a₅ : ℝ}
    (hc : IsInnerLandauChart hG a₅ D.toSeqDom (S.toTorus W)
      (U.toConfig.cast D.size_eq_N0) (V.toLayer D) F F₀ r₀)
    (hi : RetainedSupportedInnerBackgroundAt (S := D.toSeqDom) hG (S.toTorus W)
      (U.toConfig.cast D.size_eq_N0) (V.toLayer D) F F₀ r₀ Kd.δ₂ βb Kd.B₆ Kd.B₆')
    (hr : r < r₀) (hs : Kd.B₆ * r ≤ a₅)
    (hB : B ∈ rowPolydiscC G (LBond D.toSeqDom) r)
    (hP : P ∈ rowPolydiscC G (LBond D.toSeqDom) r)
    (hRM : S.L ≤ R * S.L ^ e)
    (hR : summationR1 S.L (1 / 2) Kd.δ₂ ≤ ((R * S.L ^ e : ℕ) : ℝ))
    {A d : ℝ} (hA : 0 ≤ A) {Z : Set (Site S.size)}
    (heq : ∀ c, D.lbondCentre c ∉ Z → B c = P c)
    (hb : ∀ c, D.lbondCentre c ∈ Z → ‖B c - P c‖ ≤ A)
    {x : Site S.size} (hd : ∀ z ∈ Z, d ≤ D.siteDist x z) :
    unitNorm U.toConfig
        (D.backgroundForm hG W V U r Kd.B₆ B - D.backgroundForm hG W V U r Kd.B₆ P)
        (D.spacingAt x) x ≤
      Kd.B₆ * (8 * summationC1 S.L (1 / 2) Kd.δ₂ * Real.exp Kd.δ₂) * A *
        Real.exp (-(Kd.δ₂ / 2) * d) := by
  obtain ⟨hu, hf, hder⟩ := hc.link_bounds hi hr Kd.B₆_nonneg hs
  have hnorm := unitNorm_backgroundForm_sub_le (D := D) (Kd := Kd) (W := W) (U := U)
    (V := V) hu hf hder hB hP x
  have ht := retainedComparisonMoment_le_of_supported (D := D) (b := B - P) Kd.δ₂_pos hA
    hRM hR (fun c hc ↦ sub_eq_zero.mpr (heq c hc)) hb hd
  exact hnorm.trans ((mul_le_mul_of_nonneg_left ht Kd.B₆_nonneg).trans_eq (by ring))

end DomainSeq

/-- The argument of a stage has no fluctuation. Its two fields come from the comparison
near the hole and near the outer boundary, respectively (Core, `lem:stage-frame` (d)). -/
def stageLinkArgument (B : FlowBase N S) (A H : Form1 N S.size) (E : LayerValues Mat S) :
    LinkArgument N S :=
  ⟨B, 0, A, H, E⟩

namespace LocalisedSetting

variable {e e' R R' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT}
  {𝔖 : LocalisedSetting he R he' R'} [NeZero R'] {hG : G.LieInput}
  {ν : FlowNumbers} {U : SupportField G 𝔖.X} {Z : MinimiserCentre G S} {n : ℕ}
  {Y : Finset (Site S.size)} {τ s : ℝ} {B : FlowBase N S} {A H : Form1 N S.size}
  {E : LayerValues (Matrix (Fin N) (Fin N) ℂ) S}

/-- Assemble the input to `lem:chain-link` with the two terms of `eq:link-smallness`
accounted for separately. -/
theorem isLinkArgument_stageLinkArgument {s₁ s₂ : ℝ}
    (hB : 𝔖.IsFlowBase hG ν U Z τ B) (hA : ∀ b ∈ bondsIn 𝔖.X, A b.1 b.2 ∈ G.lieC)
    (hH : ∀ b ∈ bondsIn 𝔖.X, H b.1 b.2 ∈ G.lieC)
    (hzero : ∀ b ∈ bondsIn 𝔖.X, (b.2 ∈ 𝔖.boundarySites n Y ∨
      b.2 + unit _ b.1 ∈ 𝔖.boundarySites n Y) → A b.1 b.2 = 0)
    (hE : 𝔖.IsLinkExponent G E s₂) (h₂ : 0 ≤ s₂)
    (h₁ : ∀ x ∈ 𝔖.Y, 𝔖.weightedUnitNorm ν.rate (U.extend 1).toConfig A x +
      𝔖.unitNormOn (𝔖.boundarySites n Y) ν.rate (U.extend 1).toConfig H x ≤ s₁)
    (hs : s₁ + s₂ ≤ s) (hsm : 𝔖.IsSmallLinkArgument n Y (stageLinkArgument B A H E)) :
    𝔖.IsLinkArgument n Y hG ν U Z τ s (stageLinkArgument B A H E) where
  isFlowBase := hB
  fluctuation_mem _ _ := (G.lieCSubmodule hG).zero_mem
  inner_mem := hA
  outer_mem := hH
  exponent_mem := hE.mem
  inner_eq_zero := hzero
  exponent_eq_zero := hE.eq_zero
  isSmall := hsm
  exists_le := by
    refine ⟨s₁, s₂, hs, fun x hx ↦ ?_, h₂, hE.norm_le⟩
    simpa only [stageLinkArgument, ← unitNormOn_plusSites, unitNormOn_zero, zero_add] using h₁ x hx

variable [NeZero R] [CompactSpace G.carrier] {r : ℝ} {hr : G.IsLogRadius r}
  {ϑcol ϑf ϑ Cl Cfl cg η : ℝ} {Cβ : ℝ → ℝ} {M : LinkMaps N S G} {J : LinkArgument N S}

omit [NeZero N] [NeZero R'] in
/-- Identify the required transformed datum on a nonboundary bond where the comparison
near the hole vanishes on both cells. This is the right hand side of
`Label.IsSmallOld.IsLabelDataDefined.stageFrame_move`. -/
theorem stageLinkData_eq {i : ℕ} {hi : i ≤ S.k} {b : Fin 4 × Site (S.cellNum i)}
    (hb : b ∉ 𝔖.boundaryBonds n Y i hi)
    (ha : ∀ c ∈ bondsIn (S.bondCells hi b), A c.1 c.2 = 0) (k : Site S.size → GLN) :
    (𝔖.linkData n Y (stageLinkArgument B A H E)).transform k i b.1 b.2 =
      k ((S.cells i hi).centre b.2) *
        (expU (Complex.I • E i b.1 b.2) * S.complexAverage i hi B.config b.1 b.2) *
        (k ((S.cells i hi).centre (b.2 + unit _ b.1)))⁻¹ := by
  have heq : EqOnBondsIn (S.bondCells hi b) (expMul (S.spacing 0 : ℂ) A B.config) B.config :=
    fun c hc ↦ by rw [expMul, ha c hc, smul_zero, expU_zero, one_mul]
  rw [ComplexData.transform, dite_eq_left hi, linkData,
    ComplexData.piecewise_apply_of_notMem hi hb, Scales.complexAverages_of_le _ hi]
  simp only [stageLinkArgument, LinkArgument.before, expMul_zero_left,
    Scales.complexAverage_congr heq]

/-- The induction step (d), for a given restriction of the stage minimiser. The gauge
includes the real factor of the centre. No estimate on that factor is required. -/
theorem AreLinkMaps.stageFrame_link
    (h : 𝔖.AreLinkMaps n Y hr hG ν ϑcol ϑf ϑ Cl Cfl cg Cβ U M)
    (hτ : τ ≤ ϑ) (hη : 0 ≤ η) (hs : s + η ≤ ϑ)
    (hJ : 𝔖.IsLinkArgument n Y hG ν U M.centre τ s J)
    {h₀ w : Site S.size → GLN} (hc : 𝔖.IsLinkCentre hr hG ν ϑf U h₀ Z)
    (hw : ∀ x ∈ 𝔖.Y, w (bc 𝔖.D'.toDomSeq x) ∈ G.complexified ∧
      ‖(w (bc 𝔖.D'.toDomSeq x) : Mat) - 1‖ ≤ η)
    {V : ComplexData N S} (hV : ∀ i hi, ∀ b ∈ 𝔖.D'.layerBonds i hi, b ∈ S.bondsWithin i hi 𝔖.Y →
      V i b.1 b.2 = (𝔖.linkData n Y J).transform (fun y ↦ w y * h₀ y) i b.1 b.2)
    {c : Config N S.size} (hres : EqOnBondsIn 𝔖.Y c (𝔖.D'.minimiserAt hG 𝔖.Y Z V)) :
    𝔖.D'.IsMinimiserAtDefined hG 𝔖.Y ν.a₀v Z V ∧
      EqOnBondsIn 𝔖.Y c ((expMul (S.spacing 0 : ℂ) (M.eval τ s J).field J.config).gauge
        (𝔖.linkGauge M.move M.exponent M.factor M.gauge J (fun y ↦ w y * h₀ y))) ∧
      ∀ b ∈ bondsIn 𝔖.Y, (M.eval τ s J).field b.1 b.2 ∈ G.lieC := by
  obtain ⟨hl, hf⟩ := h.eval hτ ((le_add_of_nonneg_right hη).trans hs) hJ
  obtain ⟨hdef, heq⟩ := hl.link h₀ w Z V η hc hw hs hV
  exact ⟨hdef, hres.trans (heq _ _ hf.eq_expMul),
    fun b hb ↦ hf.form_mem b (bondsIn_mono 𝔖.Y_subset_X hb)⟩

/-- The pointwise bound of (i) with a majorant for the changed data. The majorant need
only bound the exponential terms at nonzero rows internal to the refined domain. -/
theorem AreLinkMaps.stageFrame_le
    (h : 𝔖.AreLinkMaps n Y hr hG ν ϑcol ϑf ϑ Cl Cfl cg Cβ U M)
    (hτ : τ ≤ ϑ) (hs : s ≤ ϑ) (hCfl : 0 ≤ Cfl)
    (hJ : 𝔖.IsLinkArgument n Y hG ν U M.centre τ s J) (hz : J.fluctuation = 0)
    {x : Site S.size} (hx : x ∈ 𝔖.Y) {p : ℝ} (hp : 0 ≤ p)
    (hE : ∀ i hi, ∀ b ∈ 𝔖.D'.layerBonds i hi, b ∈ S.bondsWithin i hi 𝔖.Y →
      J.exponent i b.1 b.2 ≠ 0 →
        Real.exp (-ν.rate * 𝔖.D'.siteDist x ((S.cells i hi).centre b.2)) *
          ‖J.exponent i b.1 b.2‖ ≤ p) :
    unitNorm (U.extend 1).toConfig (M.eval τ s J).field (𝔖.D.spacingAt x) x ≤
      2 * Cfl * (𝔖.weightedUnitNorm ν.rate (U.extend 1).toConfig J.inner x +
        Cl * 𝔖.unitNormOn (𝔖.boundarySites n Y) ν.rate (U.extend 1).toConfig J.outer x + p) := by
  obtain ⟨hl, hf⟩ := h.eval hτ hs hJ
  have hm := hl.unitNorm_le hCfl hf hx
  rw [hz, ← unitNormOn_plusSites, unitNormOn_zero, zero_add] at hm
  refine hm.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) (by positivity))
  refine (dataNorm_le_iff hp).2 fun i hi b hb hbY ↦ ?_
  by_cases he : J.exponent i b.1 b.2 = 0
  · simpa only [he, norm_zero, mul_zero] using hp
  · exact hE i hi b hb hbY he

/-- The modulus reads the flow sources at half rate on the one-unit ball, as in
`eq:flow-holder-sources`. Here the sources are those of the assembled flow argument. -/
theorem AreLinkMaps.stageFrame_holder_le
    (h : 𝔖.AreLinkMaps n Y hr hG ν ϑcol ϑf ϑ Cl Cfl cg Cβ U M)
    (hτ : τ ≤ ϑ) (hs : s ≤ ϑ) (hCfl : 0 ≤ Cfl)
    (hJ : 𝔖.IsLinkArgument n Y hG ν U M.centre τ s J)
    (hδ : 0 ≤ ν.rate) {β : ℝ} (hβ : 0 < β) (hβd : β ≤ ν.βd)
    {x : Site S.size} (hx : x ∈ 𝔖.Y) {p : ℝ}
    (hp : ∀ z ∈ 𝔖.Y, Blocks.d1 z x ≤ S.L ^ 𝔖.D.toDomSeq.sc x →
      𝔖.linkSource ν.rate β (U.extend 1).toConfig (M.move J) (M.exponent J) z ≤ p) :
    unitNorm (U.extend 1).toConfig (M.eval τ s J).field (𝔖.D.spacingAt x) x +
      𝔖.unitHolder β (U.extend 1).toConfig (M.eval τ s J).field x ≤ (Cfl + Cβ β) * p :=
  (h.eval hτ hs hJ).2.unitNorm_add_unitHolder_le hδ hCfl hβ hβd hx hp

end LocalisedSetting

end CoreLean.WilsonLoop
