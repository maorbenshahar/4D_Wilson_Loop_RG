module

public import CoreLean.WilsonLoop.Core.StageFrameInductionMove
public import CoreLean.WilsonLoop.Core.StageFrameInductionRun
public import CoreLean.WilsonLoop.Core.StageFrameLast

/-!
# Starting the frame at the box stage

## Main definitions

`LastStageOuterAt` compares two moves in a common chart at one boundary site.
`ThirdStageHole` is the separate comparison near the hole from the construction
in Core `prop:third-configuration` with the component in place of the domain.

## Main statements

`exists_lastStageState` takes the link at stage `N` with the box exponent,
two comparison fields and the restricted base of the second link.

## Implementation notes

The three sets of changed rows in the outer comparison can overlap. The real chart
used in this comparison need not be centred on the reference field of the frame.

## References

Core `lem:stage-frame` (i), step `N`, `eq:third-objects`, `prop:third-configuration`,
`prop:box-pair` (iv), `lem:chain-link`.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open GaugeGroup AverageHolo PairConcrete Blocks SupportField LocalisedSetting

variable {N : ℕ} {G : GaugeGroup N} {C : CubeSystem} {Kd : BackgroundFieldNumbers}
  {k a v : ℝ} {x : Site C.size}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

open RetainedVariational SequenceIndex

/-- Cost of the exterior field in step `N` of `lem:stage-frame`. The number `k`
includes the change of frame. The number `a` bounds the sum of the three row sizes. -/
def lastStageOuterCost (C : CubeSystem) (Kd : BackgroundFieldNumbers) (k a : ℝ) : ℝ :=
  k * (Kd.B₆ * (8 * summationC1 C.L (1 / 2) Kd.δ₂ * Real.exp Kd.δ₂) *
    (a * Real.exp (-(Kd.δ₂ * C.M) / 4)))

/-- Common chart and change of frame in the outer comparison of step `N`.
The three sets index the box, the hole and the outside boundary of the common
region. We retain the common lower bound `M/2` on the distances. -/
def LastStageOuterAt [NeZero N] (C : CubeSystem) (G : GaugeGroup N) (Kd : BackgroundFieldNumbers)
    (k a : ℝ) (x : Site C.size) (v : ℝ) : Prop :=
  ∃ (e R : ℕ) (he : e ≤ C.mT) (_ : NeZero R) (D : DomainSeq C.toScales e he R)
      (hG : G.LieInput) (W : Finset (Site C.size)) (V : Data G C.toScales)
      (U : GField G C.size) (r βb r₀ a₅ : ℝ) (B P : LBond D.toSeqDom → Mat)
      (A : Fin 3 → ℝ) (Z : Fin 3 → Set (Site C.size)), ∃ F F₀,
    IsInnerLandauChart hG a₅ D.toSeqDom (C.toTorus W)
      (U.toConfig.cast D.size_eq_N0) (V.toLayer D) F F₀ r₀ ∧
    RetainedSupportedInnerBackgroundAt (S := D.toSeqDom) hG (C.toTorus W)
      (U.toConfig.cast D.size_eq_N0) (V.toLayer D) F F₀ r₀ Kd.δ₂ βb Kd.B₆ Kd.B₆' ∧
    r < r₀ ∧ Kd.B₆ * r ≤ a₅ ∧ B ∈ rowPolydiscC G (LBond D.toSeqDom) r ∧
    P ∈ rowPolydiscC G (LBond D.toSeqDom) r ∧ C.L ≤ R * C.L ^ e ∧
    summationR1 C.L (1 / 2) Kd.δ₂ ≤ ((R * C.L ^ e : ℕ) : ℝ) ∧
    (∀ j, 0 ≤ A j) ∧ ∑ j, A j ≤ a ∧
    (∀ c, B c ≠ P c → ∃ j, D.lbondCentre c ∈ Z j ∧ ‖B c - P c‖ ≤ A j) ∧
    (∀ j, ∀ z ∈ Z j, (C.M : ℝ) / 2 ≤ D.siteDist x z) ∧
    v ≤ k * unitNorm U.toConfig
      (D.backgroundForm hG W V U r Kd.B₆ B - D.backgroundForm hG W V U r Kd.B₆ P)
      (D.spacingAt x) x

theorem lastStageOuterCost_nonneg (C : CubeSystem) (Kd : BackgroundFieldNumbers)
    (hk : 0 ≤ k) (ha : 0 ≤ a) : 0 ≤ lastStageOuterCost C Kd k a := by
  have := Kd.B₆_nonneg
  have := summationC1_nonneg C.L (1 / 2) Kd.δ₂
  unfold lastStageOuterCost
  positivity

/-- The decay `exp (-δ₂ M/4)` on the boundary sites of the last link. -/
theorem LastStageOuterAt.le [NeZero N] (h : LastStageOuterAt C G Kd k a x v) (hk : 0 ≤ k) :
    v ≤ lastStageOuterCost C Kd k a := by
  obtain ⟨e, R, he, hR, D, hG, W, V, U, r, βb, r₀, a₅, B, P, A, Z, F, F₀, hc, hi,
    hr, hs, hB, hP, hm, ht, hA, ha, hb, hd, hv⟩ := h
  have h₁ := DomainSeq.lastStageMove_sub_le (D := D) (Kd := Kd) (V := V) (W := W)
    (U := U) (t := univ) (A := A) (Z := Z) (d := fun _ ↦ (C.M : ℝ) / 2) (x := x)
    hc hi hr hs hB hP hm ht (fun j _ ↦ hA j)
    (fun c hn ↦ by obtain ⟨j, hj⟩ := hb c hn; exact ⟨j, mem_univ _, hj⟩) (fun j _ ↦ hd j)
  rw [← sum_mul, show -(Kd.δ₂ / 2) * ((C.M : ℝ) / 2) = -(Kd.δ₂ * C.M) / 4 by ring] at h₁
  have := Kd.B₆_nonneg
  have := summationC1_nonneg C.L (1 / 2) Kd.δ₂
  exact hv.trans (mul_le_mul_of_nonneg_left (h₁.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right ha (Real.exp_pos _).le) (by positivity))) hk)

section Cells

variable {S : Scales} {i : ℕ} {hi : i ≤ S.k} {b : Fin 4 × Site (S.cellNum i)}
  {c c' W : Config N S.size} {f A : Form1 N S.size}
  {w g u : Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}

/-- On an exterior boundary bond of `lem:stage-frame` (c), absorb the move gauge
into the transformation of the row. Only its two centre values have to match.
The identities of the configurations are needed on the two cells. -/
theorem stageFrame_boundary_average {e R : ℕ} {he : e ≤ S.mT} [NeZero R]
    (D : DomainSeq S e he R)
    (hc : EqOnBondsIn (S.bondCells hi b) c ((expMul (S.spacing 0 : ℂ) f c').gauge w))
    (hu : EqOnBondsIn (S.bondCells hi b) c' (W.gauge u))
    (hg : ∀ z ∈ ({(S.cells i hi).centre b.2, (S.cells i hi).centre (b.2 + unit _ b.1)} :
        Finset (Site S.size)), g z * D.moveGauge (AdF1 u⁻¹ f) W z = w z * u z) :
    S.complexAverage i hi c b.1 b.2 =
      S.complexAverage i hi ((D.gaugedMove (AdF1 u⁻¹ f) W).gauge g) b.1 b.2 := by
  rw [S.complexAverage_congr (stageFrame_relative_gauge hc hu), D.gaugedMove_eq_gauge,
    ← RetainedSmallField.SignedPerm.expMul_eq_moveC, Config.gauge_gauge,
    Scales.complexAverage_gauge, Scales.complexAverage_gauge, Config.gauge, Config.gauge]
  simp only [Pi.mul_apply, hg _ (mem_insert_self ..)]
  exact congrArg (fun t : GLN ↦ _ * t⁻¹) (hg _ (mem_insert_of_mem (mem_singleton_self _))).symm

/-- On a row next to the hole the cutoff field can be substituted if it agrees
on the two cells. The change of frame uses only the two centre values. -/
theorem stageFrame_hole_average
    (hc : EqOnBondsIn (S.bondCells hi b) c ((expMul (S.spacing 0 : ℂ) f c').gauge w))
    (hu : EqOnBondsIn (S.bondCells hi b) c' (W.gauge u))
    (hA : ∀ d ∈ bondsIn (S.bondCells hi b), A d.1 d.2 = AdF1 u⁻¹ f d.1 d.2)
    (hg : ∀ z ∈ ({(S.cells i hi).centre b.2, (S.cells i hi).centre (b.2 + unit _ b.1)} :
        Finset (Site S.size)), g z = w z * u z) :
    S.complexAverage i hi c b.1 b.2 =
      S.complexAverage i hi ((expMul (S.spacing 0 : ℂ) A W).gauge g) b.1 b.2 := by
  have he : EqOnBondsIn (S.bondCells hi b) (expMul (S.spacing 0 : ℂ) A W)
      (expMul (S.spacing 0 : ℂ) (AdF1 u⁻¹ f) W) := fun d hd ↦ by
    rw [expMul, expMul, hA d hd]
  rw [S.complexAverage_congr (stageFrame_relative_gauge hc hu),
    Scales.complexAverage_gauge, Scales.complexAverage_gauge, Config.gauge, Config.gauge,
    S.complexAverage_congr he, hg _ (mem_insert_self ..)]
  exact congrArg (fun t : GLN ↦ _ * t⁻¹) (hg _ (mem_insert_of_mem (mem_singleton_self _))).symm

end Cells

namespace Label.AreSmallOld

open SmallFieldBlocks

variable [NeZero N] [CompactSpace G.carrier] {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
  {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {X : Finset (C.pi n ℓ.ord_le).Idx}
  {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳} {hX : X ∈ 𝒳} {hL : 28 ≤ C.L}
  {𝔫 : StageNumbers C G} {U : GField G C.size}
  {ϑ : ℝ} {T : Config N C.size}
  {V : ComplexData N C.toScales} {base : FlowBase N C.toScales}
  {A H : Form1 N C.size} {g : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
  {C₃₁ rh : ℝ}

local notation "Vn" => C.complexAverage n ℓ.ord_le T
local notation "𝔖" => h𝒳.stageFrameSetting 𝔫.toBoundaryParams hL hX P.depth
local notation "Y" => ℓ.stageFrameDomain P.toOperationParams X P.depth
local notation "hole" => Label.chainNbhd ℓ (ROperationParams.toOperationParams P) 𝒳 2
local notation "r₈" => 8 * C.L ^ (CubeTestParams.eMc
  (BoundaryParams.toCubeTestParams (StageNumbers.toBoundaryParams 𝔫))) *
  C.L ^ (OperationParams.oldOrder (ROperationParams.toOperationParams P) n)
local notation "U₀" => GField.toConfig (SupportField.extend 1
  (SupportField.restrict (LocalisedSetting.X (𝔖)) U))

variable (h𝒳 hX hL 𝔫 U V base A g C₃₁ rh) in
/-- Comparison next to the hole used in step `N` of `lem:stage-frame`, from the
construction in `prop:third-configuration`. The norm is tested on the one-step
stencil of the support. The transformed averages are needed on the new rows
which are not exterior boundary rows. -/
structure ThirdStageHole : Prop where
  support : ∀ μ y, y ∉ siteNbhd hole r₈ → A μ y = 0
  estimate : ∀ y ∈ (𝔖).plusSites, (∃ z ∈ siteNbhd hole r₈, dinf y z ≤ 1) →
    unitNorm U₀ A ((𝔖).D.spacingAt y) y ≤ C₃₁ * (rh + P.δ' n)
  rows : ∀ i hi, ∀ b ∈ (𝔖).D'.layerBonds i hi, b ∈ C.bondsWithin i hi (𝔖).Y →
    b ∉ (𝔖).D.layerBonds i hi → b ∉ (𝔖).boundaryBonds n Y i hi →
    V i b.1 b.2 = C.complexAverage i hi
      ((expMul (C.spacing 0 : ℂ) A base.config).gauge g) b.1 b.2

omit [NeZero N] [CompactSpace G.carrier] in
/-- Remove the support test in the estimate from `prop:third-configuration`. -/
theorem ThirdStageHole.unitNorm_le (h : h𝒳.ThirdStageHole hX hL 𝔫 U V base A g C₃₁ rh)
    (hc : 0 ≤ C₃₁ * (rh + P.δ' n)) (y) (hy : y ∈ (𝔖).plusSites) :
    unitNorm U₀ A ((𝔖).D.spacingAt y) y ≤ C₃₁ * (rh + P.δ' n) := by
  by_cases hs : ∃ z ∈ siteNbhd hole r₈, dinf y z ≤ 1
  · exact h.estimate y hy hs
  have hz (μ z) (hd : dinf y z ≤ 1) : A μ z = 0 :=
    h.support μ z (fun h ↦ hs ⟨z, h, hd⟩)
  rw [unitNorm_congr_form (c' := 0) hz, unitNorm_zero]
  exact hc

variable (h𝒳 hX hL 𝔫 T V base A H g ϑ) in
/-- The common rows and the exterior rows of step `N`. The data on the common
rows use the component box reference in the frame of the second link. -/
structure LastStageComparison : Prop where
  box : ∃ (R : SignedPerm (Fin 4)) (s : ℝ) (z : BoxPairCentre C n G)
      (B : ∀ i, Fin 4 × Site (C.cellNum i) → Mat) (F : ComplexData N C.toScales),
    (h𝒳 X hX).BoxPairProperty hL 𝔫 R s z Vn ϑ ∧
    (∀ d ∈ C.outerBonds n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
      (ℓ.treatedBox P.toOperationParams X), Vn d.1 d.2 ∈ G.complexified ⊔ G.carrier) ∧
    (∀ i hi, ∀ b ∈ (h𝒳 X hX).boxBonds hL i hi, B i b ∈ G.lieC ∧ ‖B i b‖ ≤ P.δ' n) ∧
    (∀ i hi, ∀ b ∈ (h𝒳 X hX).boxBonds hL i hi, b ∈ C.bondsWithin i hi (𝔖).Y →
      ∃ w u : GLN, g ((C.cells i hi).centre b.2) = w * u ∧ w ∈ G.complexified ∧
        ‖(w : Mat) - 1‖ ≤ 1 / 16 ∧ u ∈ G.carrier) ∧
    ∀ i hi, ∀ b ∈ (𝔖).D'.layerBonds i hi, b ∈ C.bondsWithin i hi (𝔖).Y →
      b ∈ (𝔖).D.layerBonds i hi →
        V i b.1 b.2 = IsSmallOld.lastStageData (h𝒳 X hX) hL 𝔫 Vn
          (ℓ.boxPairReferenceAt P X 𝔫 R s z Vn) B F i b.1 b.2 ∧
        (∀ d ∈ bondsIn (C.bondCells hi b), A d.1 d.2 = 0) ∧
        ℓ.pairCutData P.toOperationParams 𝒳 (ℓ.boxPairReferenceAt P X 𝔫 R s z Vn) T i b.1 b.2 =
          g ((C.cells i hi).centre b.2) * C.complexAverage i hi base.config b.1 b.2 *
            (g ((C.cells i hi).centre (b.2 + unit _ b.1)))⁻¹
  boundary : ∀ i hi, ∀ b ∈ (𝔖).D'.layerBonds i hi, b ∈ C.bondsWithin i hi (𝔖).Y →
    b ∈ (𝔖).boundaryBonds n Y i hi → V i b.1 b.2 =
      C.complexAverage i hi (((𝔖).D.gaugedMove H base.config).gauge g) b.1 b.2

variable (h𝒳 hX hL 𝔫 V base A H g ϑ) in
/-- The layer function chosen in step `N`, including its local size and support
in the box and the data identity with both fields. -/
structure IsLastStageRows (E : LayerValues Mat C.toScales) : Prop where
  exponent : (𝔖).IsLinkExponent G E (2 * P.δ' n + 2 * ϑ)
  data : (𝔖).IsStageLinkData n Y (stageLinkArgument base A H E) g V
  box : ∀ i hi, ∀ b ∈ (𝔖).D'.layerBonds i hi, b ∈ C.bondsWithin i hi (𝔖).Y →
    (b ∉ (h𝒳 X hX).boxBonds hL i hi → E i b.1 b.2 = 0) ∧
    ‖E i b.1 b.2‖ ≤ 2 * P.δ' n + 2 * ϑ * (C.spacing i / C.spacing n)

/-- Combine the two comparisons with the logarithm of `prop:box-pair` (iv). -/
theorem LastStageComparison.exists_rows
    (h : h𝒳.LastStageComparison hX hL 𝔫 ϑ T V base A H g)
    (hh : h𝒳.ThirdStageHole hX hL 𝔫 U V base A g C₃₁ rh)
    (hϑ : 0 ≤ ϑ) (hc : ϑ ≤ (IsSmallOld.exists_boxPairReferenceAt_mem_sup G C.L).choose)
    (hs : P.δ' n + ϑ ≤ 1 / 32)
    (hlog : 9 / 8 * (P.δ' n + ϑ) ≤ (exists_bondRows_mem_lieC G).choose) :
    ∃ E, h𝒳.IsLastStageRows hX hL 𝔫 ϑ V base A H g E := by
  obtain ⟨R, s, z, B, F, hp, hu, hB, hk, hcom⟩ := h.box
  obtain ⟨E, hE, he⟩ := exists_lastStageFrame_exponent (H := H) (h𝒳 := h𝒳)
    (hX := hX) (k := g) (B := B) (F := F) hp hu hϑ hc hs hlog hB hk hcom (by
      intro i hi b hr hy hb
      rw [ComplexData.transform, dite_eq_left hi, linkData]
      by_cases hn : b ∈ (𝔖).boundaryBonds n Y i hi
      · rw [ComplexData.piecewise_apply_of_mem hi hn, Scales.complexAverages_of_le _ hi,
          h.boundary i hi b hr hy hn, Scales.complexAverage_gauge, Config.gauge]
        simp only [stageLinkArgument, LinkArgument.before, expMul_zero_left]
        rfl
      rw [ComplexData.piecewise_apply_of_notMem hi hn, Scales.complexAverages_of_le _ hi,
        hh.rows i hi b hr hy hb hn, Scales.complexAverage_gauge, Config.gauge]
      simp only [stageLinkArgument, LinkArgument.before, expMul_zero_left, Pi.zero_apply,
        smul_zero, expU_zero, one_mul]
      rfl)
  refine ⟨E, hE, ?_, fun i hi b hr hy ↦ ⟨(he i hi b hr hy).1, (he i hi b hr hy).2.1⟩⟩
  intro i hi b hr hy
  rw [(he i hi b hr hy).2.2, ComplexData.transform, dite_eq_left hi, linkData]
  split_ifs with hn
  · rw [ComplexData.piecewise_apply_of_mem hi hn, Scales.complexAverages_of_le _ hi]
    simp only [stageLinkArgument, LinkArgument.before, expMul_zero_left]
  rw [ComplexData.piecewise_apply_of_notMem hi hn, Scales.complexAverages_of_le _ hi]
  simp only [stageLinkArgument, LinkArgument.before, expMul_zero_left]

omit [CompactSpace G.carrier] in
/-- The two field terms of `eq:link-smallness` at every site of the last support.
The inner and outer fields use the old unit, including on the enlarged domain. -/
theorem ThirdStageHole.fields_le
    (h : h𝒳.ThirdStageHole hX hL 𝔫 U V base A g C₃₁ rh)
    (hc : 0 ≤ C₃₁ * (rh + P.δ' n)) (hk : 0 ≤ k) (ha : 0 ≤ a)
    (ho : ∀ y ∈ (𝔖).boundarySites n Y, LastStageOuterAt C G Kd k a y
      (unitNorm U₀ H ((𝔖).D.spacingAt y) y)) {δ : ℝ} (hδ : 0 ≤ δ) (x : Site C.size) :
    (𝔖).weightedUnitNorm δ U₀ A x + (𝔖).unitNormOn ((𝔖).boundarySites n Y) δ U₀ H x ≤
      C₃₁ * (rh + P.δ' n) + lastStageOuterCost C Kd k a := by
  refine add_le_add (weightedUnitNorm_le_of_unitNorm_le hδ hc (h.unitNorm_le hc) x)
    ((unitNormOn_le_iff (lastStageOuterCost_nonneg _ _ hk ha)).2 ?_)
  intro y hy
  refine (mul_le_of_le_one_left (unitNorm_nonneg (DomainSeq.spacingAt_pos _ _).le)
    (Real.exp_le_one_iff.2 ?_)).trans ((ho y hy).le hk)
  rw [neg_mul]
  exact neg_nonpos.2 (mul_nonneg hδ ((𝔖).D'.siteDist_nonneg _ _))

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {ν : FlowNumbers} {Cl Cfl cg : ℝ} {Cβ : ℝ → ℝ} {Q Qℝ : Set E}
  {D : StageFrameData G C.toScales E} {c W₂ : E → Config N C.size}
  {𝒱 : E → ComplexData N C.toScales} {ϑcol ϑf ϑl : ℝ}

variable (h𝒳 hX hL 𝔫 U ν D Q Qℝ c W₂ 𝒱 ϑf ϑl) in
/-- Base, analytic and restriction hypotheses before the choice of the box exponent.
The inner and outer fields have already been chosen. In the restriction the bound
on the complex gauge is added to the two budgets as in `eq:link-smallness`. -/
structure LastStageInputs : Prop extends HasRealPoints N Q Qℝ where
  last : ∀ p ∈ Q, (D.base p).config = W₂ p
  base : ∀ p ∈ Q, (𝔖).IsFlowBase 𝔫.cubeTest.hG ν (restrict (𝔖).X U) D.maps.centre D.τ (D.base p)
  plus : ∀ p ∈ Q, ∀ x ∈ (𝔖).plusSites,
    unitNorm U.toConfig (D.base p).form ((𝔖).D.spacingAt x) x ≤ D.τ
  gauge : ∀ p ∈ Q, ∀ x ∈ (𝔖).Y, ‖((D.base p).gauge x : Mat) - 1‖ ≤ D.γ
  inner : ∀ p ∈ Q, ∀ d ∈ bondsIn (𝔖).X, D.inner p d.1 d.2 ∈ G.lieC
  outer : ∀ p ∈ Q, ∀ d ∈ bondsIn (𝔖).X, D.outer p d.1 d.2 ∈ G.lieC
  cutoff : ∀ p ∈ Q, ∀ d ∈ bondsIn (𝔖).X, (d.2 ∈ (𝔖).boundarySites n Y ∨
    d.2 + unit _ d.1 ∈ (𝔖).boundarySites n Y) → D.inner p d.1 d.2 = 0
  /-- The forms are small on all bonds of the enlarged domain, as `lem:chain-link` needs. -/
  isSmall : ∀ p ∈ Q, (𝔖).IsSmallLinkArgument n Y
    (stageLinkArgument (D.base p) (D.inner p) (D.outer p) 0)
  analytic : ∀ p ∈ Q, (𝔖).IsHolomorphicLinkAt
    (fun q ↦ stageLinkArgument (D.base q) (D.inner q) (D.outer q) 0) p
  real_config : ∀ p ∈ Qℝ, ∀ d ∈ bondsIn (𝔖).X, (D.base p).config d.1 d.2 ∈ G.carrier
  real_gauge : ∀ p ∈ Qℝ, ∀ x ∈ (𝔖).Y, (D.base p).gauge x ∈ G.carrier
  real_fields : ∀ p ∈ Qℝ, ∀ d ∈ bondsIn (𝔖).X,
    D.inner p d.1 d.2 ∈ G.lie ∧ D.outer p d.1 d.2 ∈ G.lie
  restriction : ∀ p ∈ Q, ∃ (Z : MinimiserCentre G C.toScales)
      (h₀ w : Site C.size → GLN) (η : ℝ), D.transform p = (fun y ↦ w y * h₀ y) ∧
    (𝔖).IsLinkCentre 𝔫.cubeTest.hr 𝔫.cubeTest.hG ν ϑf (restrict (𝔖).X U) h₀ Z ∧
    (∀ x ∈ (𝔖).Y, w (bc (𝔖).D'.toDomSeq x) ∈ G.complexified ∧
      ‖(w (bc (𝔖).D'.toDomSeq x) : Mat) - 1‖ ≤ η) ∧
    0 ≤ η ∧ D.a + D.b + η ≤ ϑl ∧ EqOnBondsIn (𝔖).Y (c p)
      ((𝔖).D'.minimiserAt 𝔫.cubeTest.hG (𝔖).Y Z (𝒱 p))

/-- Initial link inputs for the downward induction of `lem:stage-frame`. The comparison
at the hole is supplied by the construction for `prop:third-configuration`. The
box exponent is chosen here. Its holomorphy and reality on the parameter family
are required only on the refined rows inside the punctured domain. -/
theorem exists_lastStageReady
    (h : h𝒳.LastStageInputs hX hL 𝔫 U ν Q Qℝ D c W₂ 𝒱 ϑf ϑl)
    (hh : ∀ p ∈ Q, h𝒳.ThirdStageHole hX hL 𝔫 U (𝒱 p) (D.base p) (D.inner p)
      (D.transform p) C₃₁ rh)
    (hb : ∀ p ∈ Q, ∃ T, h𝒳.LastStageComparison hX hL 𝔫 ϑ T (𝒱 p) (D.base p)
      (D.inner p) (D.outer p) (D.transform p))
    (ho : ∀ p ∈ Q, ∀ y ∈ (𝔖).boundarySites n Y, LastStageOuterAt C G Kd k a y
      (unitNorm U₀ (D.outer p) ((𝔖).D.spacingAt y) y))
    (hreg : ∀ f : E → LayerValues Mat C.toScales,
      (∀ p ∈ Q, h𝒳.IsLastStageRows hX hL 𝔫 ϑ (𝒱 p) (D.base p) (D.inner p) (D.outer p)
        (D.transform p) (f p)) →
      ∀ i hi, ∀ b ∈ (𝔖).D'.layerBonds i hi, b ∈ C.bondsWithin i hi (𝔖).Y →
        (∀ p ∈ Q, AnalyticAt ℂ (fun q ↦ f q i b.1 b.2) p) ∧
        ∀ p ∈ Qℝ, f p i b.1 b.2 ∈ G.lie)
    (hϑ : 0 ≤ ϑ) (hc : ϑ ≤ (IsSmallOld.exists_boxPairReferenceAt_mem_sup G C.L).choose)
    (hs : P.δ' n + ϑ ≤ 1 / 32)
    (hlog : 9 / 8 * (P.δ' n + ϑ) ≤ (exists_bondRows_mem_lieC G).choose)
    (h₃ : 0 ≤ C₃₁ * (rh + P.δ' n)) (hk : 0 ≤ k) (ha : 0 ≤ a)
    (hfields : C₃₁ * (rh + P.δ' n) + lastStageOuterCost C Kd k a ≤ D.a)
    (hrows : 2 * P.δ' n + 2 * ϑ ≤ D.b)
    (hlink : (𝔖).AreLinkMaps n Y 𝔫.cubeTest.hr 𝔫.cubeTest.hG ν ϑcol ϑf ϑl Cl Cfl cg Cβ
      (restrict (𝔖).X U) D.maps)
    (hτ : D.τ ≤ ϑl) (hsize : D.a + D.b ≤ ϑl) (hτ₀ : 0 ≤ D.τ) (hγ : D.γ ≤ 1)
    (hδ : 0 ≤ ν.rate) (hCl : 0 ≤ Cl) (hCfl : 0 ≤ Cfl) (hcol : (𝔖).D'.HasCollar (𝔖).Y)
    (hU : IsReferenceField (𝔖) 𝔫.cubeTest.hG D.maps.refConst (restrict (𝔖).X U))
    (ht : 0 ≤ D.maps.refConst) (hv : 0 ≤ ν.a₀v)
    (hv' : ν.a₀v ≤ stageLinkRadius 𝔫.cubeTest.hr 𝔫.cubeTest.hG C.L)
    (hz : 0 ≤ D.maps.centre.bound)
    (hr : D.maps.centre.radius ≤ stageLinkRadius 𝔫.cubeTest.hr 𝔫.cubeTest.hG C.L)
    (hr' : D.maps.centre.bound * D.maps.centre.radius ≤
      stageLinkRadius 𝔫.cubeTest.hr 𝔫.cubeTest.hG C.L)
    (hsmall : D.maps.refConst + 20 * (D.τ + Cfl * stageFlowSize Cl (D.a + D.b)) ≤
      stageLinkRadius 𝔫.cubeTest.hr 𝔫.cubeTest.hG C.L) :
    ∃ L : StageFrameData G C.toScales E,
      L.Ready (𝔖) 𝔫.cubeTest.hr 𝔫.cubeTest.hG ν U n Y Q Qℝ Cl Cfl cg Cβ c ∧
      (∀ p ∈ Q, (L.base p).config = W₂ p) ∧
      (∀ p ∈ Q, h𝒳.IsLastStageRows hX hL 𝔫 ϑ (𝒱 p) (L.base p) (L.inner p) (L.outer p)
        (L.transform p) (L.exponent p)) ∧ L = { D with exponent := L.exponent } := by
  have hrow (p) (hp : p ∈ Q) := (hb p hp).choose_spec.exists_rows (hh p hp) hϑ hc hs hlog
  choose! f hf using hrow
  have hδn := P.δ'_pos n
  have hb₀ : 0 ≤ D.b := le_trans (by positivity) hrows
  have ha₀ := (add_nonneg h₃ (lastStageOuterCost_nonneg C Kd hk ha)).trans hfields
  refine ⟨{ D with exponent := f }, ?_, h.last, hf, rfl⟩
  refine ⟨?_, ⟨ϑcol, ϑf, ϑl, hlink, hτ, hsize, ?_⟩, hτ₀, add_nonneg ha₀ hb₀, hγ, hδ,
    hCl, hCfl, C.two_le_mT, 𝔫.two_mul_L_le_mul_pow_eMc, hcol, hU, ht, hv, hv', hz, hr, hr',
    hsmall⟩
  · refine ⟨h.toHasRealPoints, h.base, h.plus, h.gauge, h.inner, h.outer, h.cutoff, ?_, hb₀,
      fun p hp x _ ↦ ((hh p hp).fields_le h₃ hk ha (ho p hp) hδ x).trans hfields,
      fun p hp ↦ { h.isSmall p hp with }, ?_, h.real_config, h.real_gauge, h.real_fields, ?_⟩
    · intro p hp
      have he := (hf p hp).exponent
      exact ⟨he.mem, he.eq_zero, fun i hi b hr hy ↦ (he.norm_le i hi b hr hy).trans hrows⟩
    · intro p hp
      have hj := h.analytic p hp
      exact ⟨hj.config, hj.fluctuation, hj.inner, hj.outer,
        fun i hi b hr hy ↦ (hreg f hf i hi b hr hy).1 p hp⟩
    · exact fun p hp i hi b hr hy ↦ (hreg f hf i hi b hr hy).2 p hp
  · intro p hp
    obtain ⟨Z, h₀, w, η, he, hZ, hw, hη, hη', hres⟩ := h.restriction p hp
    exact ⟨Z, h₀, w, 𝒱 p, η, he, hZ, hw, hη, hη', (hf p hp).data, hres⟩

/-- Initial state for the downward induction of `lem:stage-frame`. The comparison
at the hole is supplied by the construction for `prop:third-configuration`. The
box exponent is chosen here. Its holomorphy and reality on the parameter family
are required only on the refined rows inside the punctured domain. -/
theorem exists_lastStageState
    (h : h𝒳.LastStageInputs hX hL 𝔫 U ν Q Qℝ D c W₂ 𝒱 ϑf ϑl)
    (hh : ∀ p ∈ Q, h𝒳.ThirdStageHole hX hL 𝔫 U (𝒱 p) (D.base p) (D.inner p)
      (D.transform p) C₃₁ rh)
    (hb : ∀ p ∈ Q, ∃ T, h𝒳.LastStageComparison hX hL 𝔫 ϑ T (𝒱 p) (D.base p)
      (D.inner p) (D.outer p) (D.transform p))
    (ho : ∀ p ∈ Q, ∀ y ∈ (𝔖).boundarySites n Y, LastStageOuterAt C G Kd k a y
      (unitNorm U₀ (D.outer p) ((𝔖).D.spacingAt y) y))
    (hreg : ∀ f : E → LayerValues Mat C.toScales,
      (∀ p ∈ Q, h𝒳.IsLastStageRows hX hL 𝔫 ϑ (𝒱 p) (D.base p) (D.inner p) (D.outer p)
        (D.transform p) (f p)) →
      ∀ i hi, ∀ b ∈ (𝔖).D'.layerBonds i hi, b ∈ C.bondsWithin i hi (𝔖).Y →
        (∀ p ∈ Q, AnalyticAt ℂ (fun q ↦ f q i b.1 b.2) p) ∧
        ∀ p ∈ Qℝ, f p i b.1 b.2 ∈ G.lie)
    (hϑ : 0 ≤ ϑ) (hc : ϑ ≤ (IsSmallOld.exists_boxPairReferenceAt_mem_sup G C.L).choose)
    (hs : P.δ' n + ϑ ≤ 1 / 32)
    (hlog : 9 / 8 * (P.δ' n + ϑ) ≤ (exists_bondRows_mem_lieC G).choose)
    (h₃ : 0 ≤ C₃₁ * (rh + P.δ' n)) (hk : 0 ≤ k) (ha : 0 ≤ a)
    (hfields : C₃₁ * (rh + P.δ' n) + lastStageOuterCost C Kd k a ≤ D.a)
    (hrows : 2 * P.δ' n + 2 * ϑ ≤ D.b)
    (hlink : (𝔖).AreLinkMaps n Y 𝔫.cubeTest.hr 𝔫.cubeTest.hG ν ϑcol ϑf ϑl Cl Cfl cg Cβ
      (restrict (𝔖).X U) D.maps)
    (hτ : D.τ ≤ ϑl) (hsize : D.a + D.b ≤ ϑl) (hτ₀ : 0 ≤ D.τ) (hγ : D.γ ≤ 1)
    (hδ : 0 ≤ ν.rate) (hCl : 0 ≤ Cl) (hCfl : 0 ≤ Cfl) (hcol : (𝔖).D'.HasCollar (𝔖).Y)
    (hU : IsReferenceField (𝔖) 𝔫.cubeTest.hG D.maps.refConst (restrict (𝔖).X U))
    (ht : 0 ≤ D.maps.refConst) (hv : 0 ≤ ν.a₀v)
    (hv' : ν.a₀v ≤ stageLinkRadius 𝔫.cubeTest.hr 𝔫.cubeTest.hG C.L)
    (hz : 0 ≤ D.maps.centre.bound)
    (hr : D.maps.centre.radius ≤ stageLinkRadius 𝔫.cubeTest.hr 𝔫.cubeTest.hG C.L)
    (hr' : D.maps.centre.bound * D.maps.centre.radius ≤
      stageLinkRadius 𝔫.cubeTest.hr 𝔫.cubeTest.hG C.L)
    (hsmall : D.maps.refConst + 20 * (D.τ + Cfl * stageFlowSize Cl (D.a + D.b)) ≤
      stageLinkRadius 𝔫.cubeTest.hr 𝔫.cubeTest.hG C.L) :
    ∃ L : StageFrameData G C.toScales E,
      L.State (𝔖) 𝔫.cubeTest.hr 𝔫.cubeTest.hG ν U n Y Q Qℝ Cl Cfl cg Cβ c ∧
      (∀ p ∈ Q, (L.base p).config = W₂ p) ∧
      (∀ p ∈ Q, h𝒳.IsLastStageRows hX hL 𝔫 ϑ (𝒱 p) (L.base p) (L.inner p) (L.outer p)
        (L.transform p) (L.exponent p)) ∧ L = { D with exponent := L.exponent } := by
  obtain ⟨L, hready, he, hL, hD⟩ := exists_lastStageReady h hh hb ho hreg hϑ hc hs hlog h₃
    hk ha hfields hrows hlink hτ hsize hτ₀ hγ hδ hCl hCfl hcol hU ht hv hv' hz hr hr' hsmall
  exact ⟨L, hready.state, he, hL, hD⟩

end Label.AreSmallOld

end CoreLean.WilsonLoop
