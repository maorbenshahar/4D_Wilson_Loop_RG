module

public import CoreLean.WilsonLoop.Core.ChainSourceBoundsStage

/-!
# Global comparison for the third link

Core `prop:chain-excess`. The raw estimates of `prop:third-configuration`
are used after separating the box parts of `lem:stage-frame`(ii). In particular
the two suprema do not require a bound on a logarithm away from the active rows.
The surface and far box budgets are kept separate, since the printed
`𝔇₀` does not assign `δ'_n` to every far box row.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop.Label.AreSmallOld

open Blocks CubeGrid RetainedSmallField

variable {N : ℕ} {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
  {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {G : GaugeGroup N}
  {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G}
  {ν : FlowNumbers} {Y₁ Y₂ Y₃ : Finset (C.pi n ℓ.ord_le).Idx} {Z : ℓ.ChainCentre G}
  {Λ₁ Λ₂ Λ₃ : LinkObjects N C.toScales G} {T : ChainStageData ℓ} {p : MoveExcessParams}

local notation "πₙ" => CubeSystem.pi C n (Label.ord_le ℓ)
local notation "𝔖₃" =>
  firstSetting h𝒳 (StageNumbers.toBoundaryParams 𝔫) hL (CubeGrid.unionSites πₙ Y₃)
local notation "𝔖₁" =>
  thirdSetting h𝒳 (StageNumbers.toBoundaryParams 𝔫) hL (CubeGrid.unionSites πₙ Y₁)
local notation "Dₙ" => chainNewSeq h𝒳 hL
local notation "qₗ" => chainUnitRatio h𝒳 hL
local notation "U₁" => SupportField.restrict (LocalisedSetting.X 𝔖₁) (ChainCentre.base Z)
local notation "V₁" => GField.toConfig (SupportField.extend 1 U₁)
local notation "M₁" => LocalisedSetting.holderSize 𝔖₁ U₁ ν
local notation "J₁" => LinkObjects.argument Λ₁
local notation "outer" => scaleForm (fun z ↦ (LinkObjects.cutoff Λ₁ z : ℂ)) (LinkArgument.outer J₁)
local notation "S₁" => LocalisedSetting.linkSource 𝔖₁ (FlowNumbers.rate ν) (FlowNumbers.βd ν)
  V₁ (LinkObjects.move Λ₁) (LinkObjects.exponent Λ₁)
local notation "𝕊" => refinedSources h𝒳 hL 𝔫 ν Y₁ Y₂ Y₃ Z (LinkObjects.cutoff Λ₁)
  (LinkObjects.cutoff Λ₂) (LinkObjects.cutoff Λ₃) J₁
  (LinkObjects.argument Λ₂) (LinkObjects.argument Λ₃) T p
local notation "𝔑₂" => earlyChainSource h𝒳 hL 𝔫 ν Y₁ Y₂ Y₃ Z (LinkObjects.cutoff Λ₁)
  (LinkObjects.cutoff Λ₂) (LinkObjects.cutoff Λ₃) J₁
  (LinkObjects.argument Λ₂) (LinkObjects.argument Λ₃)
local notation "𝔅" => stageBoxSource h𝒳 hL 𝔫 ν Y₁ Y₃ T
local notation "𝔏" => lateChainSource h𝒳 hL 𝔫 ν Y₁ Y₃ Z (LinkObjects.cutoff Λ₁) J₁ T p
local notation "𝔇₀" => stageSourceAt h𝒳 hL 𝔫 ν Y₁ T p
local notation "𝔇" => DomainSeq.decaySup (LocalisedSetting.D' 𝔖₃) (FlowNumbers.rate ν / 2)
  (fun _ ↦ True) id 𝔇₀
local notation "hole" => Label.chainNbhd ℓ (ROperationParams.toOperationParams P) 𝒳 2
local notation "rad" => Scales.L (CubeSystem.toScales C) ^
  CubeTestParams.eMc (BoundaryParams.toCubeTestParams (StageNumbers.toBoundaryParams 𝔫)) *
  Scales.L (CubeSystem.toScales C) ^
    OperationParams.oldOrder (ROperationParams.toOperationParams P) n
local notation "Row" => (i : Fin (C.k + 1)) × (Fin 4 × Site (C.cellNum i))

variable {a K r ϑcol ϑf ϑ Cl Cfl cg : ℝ} {Cβ : ℝ → ℝ}

local notation "stages" => StageSourceData (P := P) 𝒳 ν Y₁ T p
local notation "lateA" => lateFormBound h𝒳 hL 𝔫 ν Y₁ T p
local notation "lateE" => lateExponentBound h𝒳 hL 𝔫 ν Y₁ T p
local notation "Q" => chainGlobalSource h𝒳 hL 𝔫 ν Y₁ Y₂ Y₃ Z (LinkObjects.cutoff Λ₁)
  (LinkObjects.cutoff Λ₂) (LinkObjects.cutoff Λ₃) J₁
  (LinkObjects.argument Λ₂) (LinkObjects.argument Λ₃) (ChainStageData.ς T)
local notation "globalTerm" => fun y ↦ qₗ y * Q + (MoveExcessParams.ω p + 𝔇 y)
local notation "localTerm" => fun y ↦ qₗ y * (𝔑₂ y + 𝔅 y) + 𝔏 y
local notation "coef" => a + 5 * MoveExcessParams.C₃₁ p * a

variable (h𝒳 hL 𝔫 ν Y₁ Y₃ Z Λ₁ T p a) in
/-- Pointwise inputs from `prop:third-configuration`(i),(ii) after separating
the box terms. The factor `a` includes the constants for reading the other
end of a bond. The form test includes the Hölder stencil on the enlargement,
which is stronger than the norm estimate in `IsSecondOutput.thirdInner_plus`. -/
structure ThirdSourceSplit : Prop where
  form : ∀ y ∈ (𝔖₁).plusSites, M₁ (J₁).inner y ≤ lateA y + a * (qₗ y * 𝔅 y)
  row : ∀ c : Row, (𝔖₁).exponentSource (J₁).exponent c ≤ lateE c +
    a * (qₗ ((C.cells c.1 c.1.is_le).centre c.2.2) * 𝔅 ((C.cells c.1 c.1.is_le).centre c.2.2))

local notation "rows" => ThirdSourceSplit h𝒳 hL 𝔫 ν Y₁ Y₃ Z Λ₁ T p a

variable (h𝒳 hL 𝔫 ν Y₁ Y₂ Y₃ Z Λ₁ Λ₂ Λ₃ T p a) in
/-- The comparisons still needed from the earlier links and the box data
in `prop:chain-excess`. The surface test uses `s_h` in `r'_h`. The far
test records the additional comparison for the term `δ'_n`. -/
structure ThirdGlobalInputs : Prop where
  cutoff : (𝔖₁).IsBoundaryCutoff 𝔫.toBoundaryParams.M₁ n ((πₙ).unionSites Y₁) Λ₁.cutoff
  previous : ∀ y ∈ (𝔖₁).plusSites, M₁ (J₁).fluctuation y ≤ a * (qₗ y * Q)
  surface : ∀ y ∈ (𝔖₁).plusSites, y ∈ siteNbhd hole (8 * (rad)) →
    T.r' ≤ a * (globalTerm) y
  box : ∀ i hi, ∀ b ∈ (𝔖₁).D'.layerBonds i hi, b ∈ C.bondsWithin i hi (𝔖₁).Y →
    h𝒳.IsThirdExponentBond hL T.χ i hi b → i < n →
    (∃ X, ∃ hX : X ∈ 𝒳, b ∈ (h𝒳 X hX).boxBonds hL i hi) →
    (if b ∈ C.bondsMeeting i hi (siteNbhd hole (9 * (rad))) then T.r'
      else T.ς * C.spacing i / C.spacing n + p.δ') ≤ a * (globalTerm) ((C.cells i hi).centre b.2)

local notation "inputs" => ThirdGlobalInputs h𝒳 hL 𝔫 ν Y₁ Y₂ Y₃ Z Λ₁ Λ₂ Λ₃ T p a

/-- The box envelope never exceeds its amplitude (`prop:chain-excess`). -/
theorem stageBoxSource_mem (hδ : 0 ≤ ν.rate) (hς : 0 ≤ T.ς) (x : Site C.size) :
    𝔅 x ∈ Set.Icc (0 : ℝ) T.ς := by
  refine ⟨DomainSeq.decaySup_nonneg fun _ ↦ supOn_nonneg fun _ ↦ supOn_nonneg fun _ ↦
    mul_nonneg (Real.exp_nonneg _) hς, (DomainSeq.decaySup_le_iff hς).2 fun y _ ↦ ?_⟩
  refine le_trans (mul_le_of_le_one_left (supOn_nonneg fun _ ↦ supOn_nonneg fun _ ↦
    mul_nonneg (Real.exp_nonneg _) hς) (Real.exp_le_one_iff.2
      (mul_nonpos_of_nonpos_of_nonneg (by linarith) ((𝔖₃).D'.siteDist_nonneg _ _)))) ?_
  exact (supOn_le_iff hς).2 fun _ _ ↦ (supOn_le_iff hς).2 fun _ _ ↦ mul_le_of_le_one_left hς
    (Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)))

/-- At a stage site the input to the envelope contains the full error
`q_E` (Core `prop:chain-excess`). -/
theorem StageSourceData.error_le (H : stages) {X y} (hX : X ∈ 𝒳) (hY : X ⊆ Y₁)
    (hχ : T.χ X y ≠ 0) : p.q ≤ 𝔇 y := by
  refine le_trans ?_ (DomainSeq.le_decaySup_self (f := 𝔇₀) (p := id) (i := y) trivial)
  unfold stageSourceAt
  refine le_trans ?_ (le_max_right _ _)
  refine le_trans ?_ (le_supOn (a := X) ⟨hX, hY, hχ⟩)
  refine le_add_of_nonneg_left (mul_nonneg H.stage (add_nonneg (sum_nonneg fun i _ ↦ ?_) H.datum))
  exact mul_nonneg (mul_nonneg (div_nonneg (ℓ.toDomainSeq.spacingAt_pos _).le
    (C.spacing_pos _).le) (Real.exp_nonneg _)) (H.data i).1

/-- A site at which the unit of the label is not the new unit lies in a component,
at a distance of more than `M a_n` from its complement (Core `prop:chain-excess`). -/
theorem exists_component_of_sc_ne {y : Site C.size}
    (h : ℓ.toDomainSeq.toDomSeq.sc y ≠ (Dₙ).toDomSeq.sc y) :
    ∃ X ∈ 𝒳, y ∈ (πₙ).unionSites X ∧
      ∀ z, dinf y z ≤ C.M * C.L ^ n → z ∈ (πₙ).unionSites X := by
  have ht : y ∈ ℓ.treatedRegion 𝒳 := by
    by_contra hn
    exact h (DomainSeq.sc_eq_of_mem_Ω_iff
      (h𝒳.mem_chainNewSeq_Ω_iff_of_notMem_treatedRegion hn)).symm
  obtain ⟨X, hX, hyX⟩ := mem_treatedRegion.1 ht
  have hx := h𝒳 X hX
  have ho := hx.oldOrder_lt
  have hn : n ≤ (Dₙ).toDomSeq.sc y :=
    ((Dₙ).toDomSeq.mem_iff y n).1 (h𝒳.unionSites_subset_chainNewSeq_Ω hL hX hyX)
  have hs := hx.sdiff_Ω (n - 1) (by omega) (by omega)
  rw [Nat.sub_add_cancel (by omega)] at hs
  have hy₈ : y ∈ ℓ.oldNbhd X (n - 1) 8 := by
    rw [← hs]
    refine mem_sdiff.2 ⟨hyX, fun hΩ ↦ h ?_⟩
    exact (le_antisymm (ℓ.sc_toDomainSeq_le y) (ℓ.le_sc_iff.2 hΩ)).trans
      (le_antisymm hn (h𝒳.sc_le_of_Ω_subset hL (fun _ ↦ subset_rfl) y))
  refine ⟨X, hX, hyX, fun z hz ↦ ?_⟩
  apply hx.oldNbhd_subset_unionSites (j := n - 1) (by omega) (by omega) (by decide : 9 ≤ 10)
  apply mem_oldNbhd_succ_of_dinf_le (by omega) hy₈
  rw [Nat.sub_add_cancel (by omega)]
  exact hz.trans (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (pow_pos C.L_pos _)))

/-- The ratio is one near the third boundary, including the one-site
enlargement (Core `prop:chain-excess`). -/
theorem chainUnitRatio_eq_one_of_boundary (hY : Cubes.IsUnionOfComponents 𝒳 Y₁)
    {y} (hy : y ∈ siteNbhd ((πₙ).unionSites Y₁) 1)
    (hb : y ∈ siteNbhd ((πₙ).unionSites Y₁)ᶜ (8 * C.L ^ 𝔫.toBoundaryParams.eMc * C.L ^ n)) :
    qₗ y = 1 := by
  have he : ℓ.toDomainSeq.toDomSeq.sc y = (Dₙ).toDomSeq.sc y := by
    by_contra h
    obtain ⟨X, hX, -, hfar⟩ := exists_component_of_sc_ne h
    obtain ⟨z, hz, hyz⟩ := mem_siteNbhd.1 hy
    obtain ⟨v, hv, hyv⟩ := mem_siteNbhd.1 hb
    have hXY := hY.subset_of_mem_unionSites hX (hfar z (hyz.trans
      (Nat.mul_pos (pow_pos C.L_pos _) (pow_pos C.L_pos _)))) hz
    refine mem_compl.1 hv ((πₙ).unionSites_mono hXY (hfar v (hyv.trans ?_)))
    have hside := 𝔫.toBoundaryParams.sq_mul_le_pi_side hL ℓ.ord_le
    rw [CubeSystem.pi_side] at hside
    exact le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by norm_num))) hside
  unfold chainUnitRatio DomainSeq.spacingAt
  rw [he, div_self (C.spacing_pos _).ne']

variable [NeZero N] [CompactSpace G.carrier] {hr : G.IsLogRadius r} {hG : G.LieInput}

local notation "links" => AreChainLinks h𝒳 hL 𝔫 hr hG ν ϑcol ϑf ϑ Cl Cfl cg Cβ
  Y₁ Y₂ Y₃ Z Λ₁ Λ₂ Λ₃
local notation "factor" => (6210 + linkSourceConst Cl 1) *
  ((coef) * Scales.L (CubeSystem.toScales C))

/-- If the input is `q F + G`, where both factors are half-rate envelopes
in the first metric, the same expression controls the link in the third
metric (Core `prop:chain-excess`). -/
theorem thirdLinkSource_le_of_pointwise (H : links) (hY : Cubes.IsUnionOfComponents 𝒳 Y₁)
    (hδ : 4 * Real.log C.L ≤ ν.rate * (27 * (C.L : ℝ) ^ C.eM))
    (hlog : (𝔖₁).IsLogMove Λ₁.cutoff J₁ Λ₁.move) (hβ : ν.βd ∈ Set.Icc (0 : ℝ) 1)
    {F R : Site C.size → ℝ} (hf : ∀ y, 0 ≤ F y) (hr₀ : ∀ y, 0 ≤ R y)
    (hf' : ∀ x y, Real.exp (-(ν.rate / 2) * (𝔖₃).D'.siteDist x y) * F y ≤ F x)
    (hr' : ∀ x y, Real.exp (-(ν.rate / 2) * (𝔖₃).D'.siteDist x y) * R y ≤ R x)
    (ha : 0 ≤ a)
    (h : (𝔖₁).HasPointwiseSources n ((πₙ).unionSites Y₁) U₁ Λ₁ ν
      (fun y ↦ a * (qₗ y * F y + R y))) {x} (hx : x ∈ (𝔖₁).Y) :
    S₁ x ≤ (6210 + linkSourceConst Cl 1) * (a * C.L) * (qₗ x * F x + R x) := by
  have hball (y) (hy : y ∈ (𝔖₁).plusSites) (z) (hz : dinf y z ≤
      2 * C.L ^ ℓ.toDomainSeq.toDomSeq.sc y + 1) : z ∈ (𝔖₁).X :=
    mem_outerSetting_X_of_dinf_le H.one_le hy (hz.trans (Nat.succ_le_succ
      (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right C.L_pos (ℓ.sc_toDomainSeq_le y)))))
  have hc := H.linkConst_nonneg
  have hrate := H.rate_nonneg
  refine (h.linkSource_le H.link₁ hlog hball hrate hc hβ x).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by unfold linkSourceConst; positivity)
  have hqx := (chainUnitRatio_mem (h𝒳 := h𝒳) (hL := hL) x).1.le
  have hn := add_nonneg (mul_nonneg hqx (hf x)) (hr₀ x)
  refine (DomainSeq.decaySup_le_iff (by positivity)).2 fun y _ ↦ ?_
  simp only [id]
  rw [mul_left_comm, mul_assoc a]
  refine mul_le_mul_of_nonneg_left ?_ ha
  rw [mul_add, mul_add]
  apply add_le_add
  · rw [← mul_assoc]
    refine (mul_le_mul_of_nonneg_right
      (exp_half_mul_chainUnitRatio_le hrate hδ hY H.enlarge₁_subset₃ hx y) (hf y)).trans ?_
    rw [mul_right_comm _ (Real.exp _) (qₗ x), mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hf' x y) hqx) (by positivity)
  · have hdist := DomainSeq.siteDist_le_of_Ω_subset (D := (𝔖₃).D') (D' := (𝔖₁).D')
      (thirdSetting_Ω_subset (H.subset₁₂.trans H.subset₂₃)) x y
    refine (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2
      (mul_le_mul_of_nonpos_left hdist (by linarith))) (hr₀ y)).trans ?_
    exact (hr' x y).trans (le_mul_of_one_le_left (hr₀ x) (by exact_mod_cast C.L_pos))

omit [NeZero N] [CompactSpace G.carrier] in
/-- A stage seen in either cell of a row contributes to the envelope at
the initial end, with a bounded shift (`prop:chain-excess`). -/
theorem StageSourceData.error_le_of_cell (D : stages)
    (h₁₃ : (πₙ).enlargeSites 1 ((πₙ).unionSites Y₁) ⊆ (πₙ).unionSites Y₃)
    {i} {hi : i ≤ C.k} {b} (hb : b ∈ (𝔖₁).D'.layerBonds i hi)
    {X z} (hX : X ∈ 𝒳) (hY : X ⊆ Y₁)
    (hz : z ∈ C.bondCells hi b) (hχ : T.χ X z ≠ 0) :
    p.q ≤ Real.exp (8 * C.L * ν.rate) * 𝔇 ((C.cells i hi).centre b.2) := by
  let y := (C.cells i hi).centre b.2
  have hdist : (𝔖₃).D'.siteDist y z ≤ 16 * C.L := by
    have hs := thirdSetting_Ω_subset (h𝒳 := h𝒳) (hL := hL) (𝔫 := 𝔫)
      (((πₙ).subset_enlargeSites 1 _).trans h₁₃)
    have hh := (DomainSeq.mem_layerBonds _).1 hb
    have key (v) (hv : v ∈ (𝔖₁).D'.Ω i) (hc : v ∈ C.bondCells hi b) :
        (𝔖₃).D'.siteDist y z ≤ 16 * C.L := by
      have hle := ((𝔖₃).D'.toDomSeq.mem_iff v i).1 (hs i hv)
      have hd (u) (hu : u ∈ C.bondCells hi b) : (𝔖₃).D'.siteDist v u ≤ 4 * 2 * C.L := by
        simpa using (𝔖₃).D'.siteDist_le_of_dinf_le (c := 2)
          (C.mul_L_le_mul_pow (by decide) 𝔫.one_le_eMc)
          ((Scales.dinf_le_two_mul_of_mem_bondCells hc hu).trans
            (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right C.L_pos hle)))
      refine ((𝔖₃).D'.siteDist_triangle y v z).trans ?_
      rw [DomainSeq.siteDist_comm _ y v]
      linarith only [hd z hz, hd y (C.centre_mem_bondCells_left hi b)]
    exact hh.1.elim (fun h ↦ key _ h (C.centre_mem_bondCells_left hi b))
      (fun h ↦ key _ h (C.centre_mem_bondCells_right hi b))
  have hrate := D.rate
  refine (D.error_le (h𝒳 := h𝒳) (hL := hL) (𝔫 := 𝔫) (Y₃ := Y₃) hX hY hχ).trans ?_
  rw [← div_le_iff₀' (Real.exp_pos _), div_eq_inv_mul, ← Real.exp_neg]
  refine (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_)
    (DomainSeq.decaySup_nonneg D.stage_nonneg)).trans
      (DomainSeq.exp_mul_decaySup_le (D := (𝔖₃).D') (δ := ν.rate / 2) (by positivity)
        D.stage_nonneg y z)
  linarith only [mul_le_mul_of_nonneg_left hdist hrate]

/-- The first pointwise estimate of `HasRefinedLinkSources`, at **every**
site of the third domain (Core `prop:chain-excess`). No comparison with
the unrefined source at the centre is needed. -/
theorem ThirdSourceSplit.global (B : rows) (D : stages) (I : inputs) (H : links)
    (hY : Cubes.IsUnionOfComponents 𝒳 Y₁)
    (hδ : 4 * Real.log C.L ≤ ν.rate * (27 * (C.L : ℝ) ^ C.eM))
    (hlog : (𝔖₁).IsLogMove Λ₁.cutoff J₁ Λ₁.move) (hβ : ν.βd ∈ Set.Icc (0 : ℝ) 1)
    (ha : 1 ≤ a) (hK : factor ≤ K)
    (hs : ∀ y ∈ (𝔖₁).plusSites,
      M₁ outer y + M₁ (J₁).inner y + M₁ (J₁).fluctuation y ≤ 1 / 10240)
    (he : Real.exp (8 * C.L * ν.rate) ≤ a)
    {x} (hx : x ∈ (𝔖₁).Y) : S₁ x ≤ K * (globalTerm) x := by
  have hrate := D.rate
  have hω := D.tail
  have ha₀ := zero_le_one.trans ha
  have hc := D.coeff
  have hς := D.size
  have hQ : T.ς ≤ Q := by
    refine le_trans (le_mul_of_one_le_left hς (show (1 : ℝ) ≤ C.M by
      exact_mod_cast (pow_pos C.L_pos _ : 0 < C.M))) ?_
    exact le_add_of_nonneg_right (supOn_nonneg chainSource_nonneg)
  have hd (z) : 0 ≤ 𝔇 z := DomainSeq.decaySup_nonneg D.stage_nonneg
  have hq (z) := (chainUnitRatio_mem (h𝒳 := h𝒳) (hL := hL) z).1.le
  have hp (z) : qₗ z * Q ≤ (globalTerm) z :=
    le_add_of_nonneg_right (add_nonneg hω (hd z))
  have hn (z) := (mul_nonneg (hq z) (hς.trans hQ)).trans (hp z)
  have hD (z) : 𝔇 z ≤ (globalTerm) z :=
    (le_add_of_nonneg_left hω).trans (le_add_of_nonneg_left (mul_nonneg (hq z) (hς.trans hQ)))
  have hcoef : a ≤ coef := le_add_of_nonneg_right (by positivity)
  have hle (y) : (globalTerm) y ≤ a * (globalTerm) y := le_mul_of_one_le_left (hn y) ha
  have h₁ (y) := (hle y).trans (mul_le_mul_of_nonneg_right hcoef (hn y))
  have h₂ (y) {t} (ht : t ≤ p.C₃₁ * (5 * (a * (globalTerm) y))) :
      t + a * (qₗ y * 𝔅 y) ≤ (coef) * (globalTerm) y := by
    have h₃ := (mul_le_mul_of_nonneg_left
      ((stageBoxSource_mem (h𝒳 := h𝒳) (hL := hL) (𝔫 := 𝔫) (Y₁ := Y₁) (Y₃ := Y₃)
        hrate hς y).2.trans hQ) (hq y)).trans (hp y)
    linarith only [ht, mul_le_mul_of_nonneg_left h₃ ha₀]
  have h₄ (y) (hy : y ∈ (𝔖₁).X) (eq : qₗ y = 1) :
      chainSource h𝒳 hL 𝔫 ν Y₁ Y₂ Y₃ Z Λ₁.cutoff Λ₂.cutoff Λ₃.cutoff
        J₁ Λ₂.argument Λ₃.argument y ≤ (coef) * (globalTerm) y := by
    refine le_trans ?_ ((hp y).trans (h₁ y))
    rw [eq, one_mul]
    exact (le_supOn (H.enlarge₁_subset₃ hy)).trans
      (le_add_of_nonneg_left (by positivity))
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hK (hn x))
  refine thirdLinkSource_le_of_pointwise H hY hδ hlog hβ (F := fun _ ↦ Q)
    (R := fun z ↦ p.ω + 𝔇 z) (fun _ ↦ hς.trans hQ) (fun z ↦ add_nonneg hω (hd z))
    (fun y z ↦ mul_le_of_le_one_left (hς.trans hQ) (Real.exp_le_one_iff.2
      (mul_nonpos_of_nonpos_of_nonneg (by linarith) ((𝔖₃).D'.siteDist_nonneg y z))))
    (fun y z ↦ ?_) (ha₀.trans hcoef) ?_ hx
  · rw [mul_add]
    exact add_le_add (mul_le_of_le_one_left hω (Real.exp_le_one_iff.2
      (mul_nonpos_of_nonpos_of_nonneg (by linarith) ((𝔖₃).D'.siteDist_nonneg y z))))
      (DomainSeq.exp_mul_decaySup_le (by positivity) D.stage_nonneg y z)
  refine ⟨fun y ↦ (hn y).trans (h₁ y), hs, ?_, ?_, ?_, ?_, ?_⟩
  · intro y hy
    by_cases hz : M₁ outer y = 0
    · rw [hz]
      exact (hn y).trans (h₁ y)
    have heq : qₗ y = 1 := by
      apply chainUnitRatio_eq_one_of_boundary (𝔫 := 𝔫) hY
        (siteNbhd_mono sdiff_subset le_rfl (mem_inter.1 hy).2)
      by_contra hfar
      apply hz
      refine (𝔖₁).unitNorm_add_unitHolder_eq_zero fun μ z hz ↦ ?_
      have hz' := hz.trans (Nat.succ_le_succ
        (Nat.pow_le_pow_right C.L_pos (ℓ.sc_toDomainSeq_le y)))
      have hzX := mem_outerSetting_X_of_dinf_le H.one_le hy (hz'.trans (by omega))
      rw [scaleForm_apply, I.cutoff.eq_zero z hzX, Complex.ofReal_zero, zero_smul]
      intro hb
      rw [dinf_comm] at hz'
      refine hfar (mem_siteNbhd_of_dinf_le hb hz' ?_)
      have hm := Nat.le_mul_of_pos_left (C.L ^ n) (pow_pos C.L_pos 𝔫.toBoundaryParams.eMc)
      have := pow_pos C.L_pos n
      rw [mul_assoc, mul_assoc]
      omega
    refine le_trans ?_ (h₄ y (mem_inter.1 hy).1 heq)
    exact ((holder_le_chainSource y).2 hy).1
  · intro y hy
    refine (B.form y hy).trans (h₂ y ?_)
    refine (D.lateFormBound_le y (mul_nonneg ha₀ (hn y)) (I.surface y hy)
      (fun X hX hY hχ ↦ (D.error_le hX hY hχ).trans ((hD y).trans (hle y)))).trans ?_
    exact mul_le_mul_of_nonneg_left (by linarith only [mul_nonneg ha₀ (hn y)]) hc
  · intro y hy
    exact (I.previous y hy).trans (mul_le_mul hcoef (hp y)
      (mul_nonneg (hq y) (hς.trans hQ)) (ha₀.trans hcoef))
  · intro y hy
    refine le_trans ?_ (h₄ y (mem_inter.1 (mem_inter.1 hy).1).1 (chainUnitRatio_eq_one_of_boundary
      (𝔫 := 𝔫) hY (mem_inter.1 (mem_inter.1 hy).1).2
      (siteNbhd_mono Subset.rfl (by gcongr; norm_num) (mem_inter.1 hy).2)))
    rw [LocalisedSetting.unitNorm_eq_boundarySource hy]
    refine le_trans ?_ (suprema_le_chainSource y).2.2.2.2.1
    refine le_trans ?_ (DomainSeq.le_decaySup_self (p := id) (i := y) trivial)
    exact le_add_of_nonneg_left (add_nonneg (LocalisedSetting.boundarySource_nonneg _)
      (LocalisedSetting.boundarySource_nonneg _))
  · intro i hi b hb hbY
    let y := (C.cells i hi).centre b.2
    rw [LocalisedSetting.norm_eq_exponentSource hb hbY]
    refine (B.row _).trans (h₂ y (D.lateExponentBound_le _ (mul_nonneg ha₀ (hn y))
      (I.box i hi b hb hbY) ?_))
    intro X hX hXY z hz hχ
    exact (D.error_le_of_cell H.enlarge₁_subset₃ hb hX hXY hz hχ).trans
      (mul_le_mul he (hD y) (hd y) ha₀)

end CoreLean.WilsonLoop.Label.AreSmallOld
