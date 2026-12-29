module

public import CoreLean.WilsonLoop.Core.BoundaryFieldsAtPairSecond
public import CoreLean.WilsonLoop.Core.BoundaryFieldThird
public import CoreLean.WilsonLoop.Core.CutSourceDecay
public import CoreLean.WilsonLoop.Core.InnerRegular

/-!
# The third field at the glued pair — Core, `prop:boundary-fields`

* `StageFrameBounds` is the input from `lem:stage-frame`(ii). The comparison of the
  constraint rows with the stages is a separate input, `Label.IsStageComparison`.
* `BoundaryScale.outer_le` bounds the source sizes of `lem:second-pair-frame`.
* `Label.exists_third_boundary` applies `lem:cut-source-size` to the smooth pair source
  and `lem:boundary-field-third` to the resulting field, in an admissible frame.

The two index sets for the stages allow arbitrary sets of relevant bonds and determining
points. The argument only uses their pointwise estimates.
-/

@[expose] public section

open Finset Filter
open scoped Matrix.Norms.L2Operator NNReal

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks SequenceIndex Transports

variable {N L : ℕ} {W : LocalisationWalkConstants L} {B : BoundaryFieldNumbers}
  {ι ξ : Type}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- The two bounds from `lem:stage-frame`(ii) used in `prop:boundary-fields`, with
`r = K_E ς + q_E`. Here `A` is the form in the units of its bonds and `e` is the error in
the transformation at the determining points. -/
structure StageFrameBounds (A : ι → Mat) (e : ξ → GLN) (r : ℝ) : Prop where
  form : ∀ i, ‖A i‖ ≤ r
  gauge : ∀ j, ‖(e j : Mat) - 1‖ ≤ r

/-- The trivial stages satisfy the two estimates of `lem:stage-frame`(ii). -/
theorem stageFrameBounds_zero {r : ℝ} (hr : 0 ≤ r) :
    StageFrameBounds (0 : ι → Mat) (1 : ξ → GLN) r where
  form _ := by simpa
  gauge _ := by simpa

/-- The quotient `k_X k₂⁻¹` at a determining point in the proof of `prop:boundary-fields`.
The common block factor `u` conjugates `g₂(ȳ)⁻¹ e_X(y) g₂(y)`. -/
theorem StageFrameBounds.gauge_quotient_le {A : ι → Mat} {e : ξ → GLN} {r δ : ℝ}
    (h : StageFrameBounds A e r) (j : ξ) {u g g' : GLN} (hr : r ≤ δ) (hd : δ ≤ 1 / 32)
    (hu : ‖(u : Mat)‖ * ‖(↑u⁻¹ : Mat)‖ ≤ 16)
    (hg : ‖(g : Mat) - 1‖ ≤ δ) (hg' : ‖(g' : Mat) - 1‖ ≤ δ) :
    ‖((u * g'⁻¹ * e j * (u * g⁻¹)⁻¹ : GLN) : Mat) - 1‖ ≤ 256 * δ := by
  have he := (h.gauge j).trans hr
  have h₀ := (norm_nonneg _).trans he
  have h₁ := norm_mul_mul_inv_sub_one_le (v := e j) (by linarith : 2 * δ ≤ 1 / 16)
    (g'.norm_inv_sub_one_le_two_mul hg' (by linarith)) (by linarith)
    (g.norm_inv_sub_one_le_two_mul hg (by linarith))
  rw [show u * g'⁻¹ * e j * (u * g⁻¹)⁻¹ =
    u * (g'⁻¹ * e j * (g⁻¹)⁻¹) * u⁻¹ by group]
  exact (u.norm_conj_sub_one_le hu h₁).trans_eq (by ring)

namespace BoundaryScale

variable {M : ℝ} {n : ℕ} (S : BoundaryScale B W M n)

/-- `2r + γ_c` for the second pair, with the factor two of the smooth surface source in
`lem:cut-source-size`. The variable `l` is `a_h/a_n`. -/
theorem outer_le {s s₂ sh γ l : ℝ} (hs : s ≤ 2 * S.link) (hs₀ : 0 ≤ s)
    (h₂ : s₂ ≤ B.sources * (S.ρ n + M * s) + S.ρ n) (hh : sh ≤ s₂)
    (hγ : γ ≤ S.ρ n) (hl : l ≤ 1) :
    2 * (B.C₄₀ * (sh + s * l)) + B.C₄₀ * (γ + s₂) ≤ B.outer S.Cρ S.Kt * S.η := by
  have h := S.move.second_le hs h₂
  rw [mul_assoc] at h
  have h₂' := h.trans (mul_le_mul_of_nonneg_left S.move.pow_mul_le (by positivity))
  have h₃ := (le_mul_of_one_le_left (S.move.base.trans S.le_link.1)
    S.move.block).trans S.mul_link_le
  have h₄ := (mul_le_of_le_one_right hs₀ hl).trans
    (hs.trans (mul_le_mul_of_nonneg_left h₃ zero_le_two))
  calc
    _ ≤ 2 * (B.C₄₀ * (B.second S.Cρ S.Kt * S.η + 2 * (B.first S.Cρ S.Kt * S.η))) +
          B.C₄₀ * (S.η + B.second S.Cρ S.Kt * S.η) := by
      have hh' := hh.trans h₂'
      have hγ' := hγ.trans S.radius_le
      gcongr
    _ = _ := by unfold BoundaryFieldNumbers.outer; push_cast; ring

/-- The number `ϑ'` after bounding both suprema in `lem:boundary-field-third`. -/
def stageSize (KE s s₂ : ℝ) : ℝ :=
  s + S.q + 16 * (2 * (256 * (KE * (s + S.τ + S.q + s₂))) +
    B.C₃ * (KE * (s + S.τ + S.q + s₂)))

/-- The estimate of the stage term, at both scales in `prop:boundary-fields`. -/
theorem stageSize_le {KE s s₂ : ℝ} (hK : 1 ≤ KE)
    (hc : 1 + 16 * (2 * 256 + (B.C₃ : ℝ)) * KE ≤ B.stages)
    (hs : s ≤ 2 * S.link) (hs₀ : 0 ≤ s) (h₂ : s₂ ≤ B.sources * (S.ρ n + M * s) + S.ρ n)
    (h₂₀ : 0 ≤ s₂) :
    S.stageSize KE s s₂ ≤ B.third S.Cρ S.Kt * M ^ 8 * S.ρ n ∧
    S.stageSize KE s s₂ ≤ B.third S.Cρ S.Kt * S.η ∧
    KE * (s + S.τ + S.q + s₂) ≤ KE * (4 * S.d) := by
  have hτ := S.move.form
  have hq := S.move.error
  have h := S.move.second_le hs h₂
  have hu := S.move.third_le hs h (u := S.stageSize KE s s₂) (by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hc (by positivity))
    unfold stageSize
    linarith only [hτ, h₂₀])
  refine ⟨hu, ?_, ?_⟩
  · rw [mul_assoc] at hu
    exact hu.trans (mul_le_mul_of_nonneg_left S.move.pow_mul_le (by positivity))
  rw [mul_assoc] at h
  have h₂' := h.trans (mul_le_mul_of_nonneg_left S.move.pow_mul_le (by positivity))
  have hs' : S.link ≤ S.d := (S.move.first_small S.bounds).2.2
  have hx := mul_nonneg (pow_nonneg (zero_le_one.trans S.move.block) 8) S.move.radius
  have hy := mul_nonneg (sq_nonneg M) (add_nonneg S.move.base hτ)
  apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans hK)
  linarith only [hs, hs', h₂', S.bounds.sources, S.base_le, S.move.base, S.move.move,
    S.bounds.base, hx, hy]

/-- The three inequalities of `lem:glued-admissible`(iii) at the actual sizes of the
glued pair. The right side for the current allows the doubled surface term of Lean. -/
theorem glued_small {s s₂ sh γ l : ℝ} (hs : s ≤ 2 * S.link) (hs₀ : 0 ≤ s)
    (h₂ : s₂ ≤ B.sources * (S.ρ n + M * s) + S.ρ n) (hh : sh ≤ s₂)
    (hh₀ : 0 ≤ sh) (hγ : γ ≤ S.ρ n) (hl : l ≤ 1) (hl₀ : 0 ≤ l) :
    S.A.IsSmall L (200 * L) W.w (min W.cE (1 / 48)) (W.c₁₂ * Real.exp (-(112 * S.κ)))
      (max (B.C₄₀ * (S.t + s)) (B.Kα * S.a)) (B.C₄₀ * (S.τ + s + s₂))
      (B.C₄₁ * (B.Kα * S.a + B.C₄₀ * (sh + s * l) + B.C₄₀ * (γ + s₂))) := by
  have ho := S.outer_le hs hs₀ h₂ hh hγ hl
  have h := S.move.second_le hs h₂
  rw [mul_assoc] at h
  have h₂' := h.trans (mul_le_mul_of_nonneg_left S.move.pow_mul_le (by positivity))
  have h₃ := (le_mul_of_one_le_left (S.move.base.trans S.le_link.1)
    S.move.block).trans S.mul_link_le
  have hs' := hs.trans (mul_le_mul_of_nonneg_left h₃ zero_le_two)
  have hη := S.move.radius.trans S.radius_le
  have hsum : B.C₄₀ * (S.t + S.τ + s + s₂) ≤ B.outer S.Cρ S.Kt * S.η := by
    calc
      _ ≤ B.C₄₀ * (S.η + 2 * (B.first S.Cρ S.Kt * S.η) + B.second S.Cρ S.Kt * S.η) := by
        have ht := S.base_le
        gcongr
      _ ≤ _ := by
        unfold BoundaryFieldNumbers.outer
        push_cast
        rw [mul_assoc]
        apply mul_le_mul_of_nonneg_left _ B.C₄₀.coe_nonneg
        linarith only [show 0 ≤ B.first S.Cρ S.Kt * S.η by positivity,
          show 0 ≤ B.second S.Cρ S.Kt * S.η by positivity]
  apply S.bounds.glued
  · exact max_le_max ((mul_le_mul_of_nonneg_left (by linarith only [S.move.form, hh₀, hh])
      B.C₄₀.coe_nonneg).trans hsum) le_rfl
  · exact (mul_le_mul_of_nonneg_left (by linarith only [S.move.base]) B.C₄₀.coe_nonneg).trans hsum
  · have hr : 0 ≤ B.C₄₀ * (sh + s * l) := by positivity
    apply mul_le_mul_of_nonneg_left _ B.C₄₁.coe_nonneg
    linarith only [ho, hr]

end BoundaryScale

namespace Label

variable {G : GaugeGroup N} {C : CubeSystem} {n : ℕ} {ℓ : Label C n}
  {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {Y₂ : Finset (C.pi n ℓ.ord_le).Idx}
  {w : ℕ} {hw : w ≤ C.eM}

/-- The comparison in `eq:third-constraint` prior to estimating the stages. Here `k` is the
quotient of the two gauges. This is the remaining input from the constraint calculation in
`lem:boundary-field-third`, for the complex data. -/
def IsStageComparison (G : GaugeGroup N) (ℓ : Label C n)
    (𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)) (Y₂ : Finset (C.pi n ℓ.ord_le).Idx)
    {w : ℕ} (hw : w ≤ C.eM) (V : ComplexData N C.toScales) (U : Config N C.size)
    (A : ι → Mat) (k : ξ → GLN) (K𝔳 C₃ v : ℝ) : Prop :=
  ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → (∀ i, ‖A i‖ ≤ x) → (∀ j, ‖(k j : Mat) - 1‖ ≤ y) →
  ∀ c : LBond (ℓ.toDomainSeq.reblock w hw).toSeqDom,
    (C.cells c.scale c.2.1).centre ((ℓ.toDomainSeq.reblock w hw).lbondSite c) ∈
      (C.pi n ℓ.ord_le).unionSites Y₂ → ℓ.thirdFieldRows hw 𝒳 V U c ∈ G.lieC ∧
        c.ac * ‖ℓ.thirdFieldRows hw 𝒳 V U c‖ ≤ K𝔳 * (v + 16 * (2 * y + C₃ * x))

/-- The comparison holds for data equal to the averages, including the trivial pair
of `lem:boundary-field-third`. -/
theorem isStageComparison_averages (hG : G.LieInput) (ℓ : Label C n)
    (𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)) (Y₂ : Finset (C.pi n ℓ.ord_le).Idx)
    {w : ℕ} (hw : w ≤ C.eM) (U : Config N C.size) (A : ι → Mat) (k : ξ → GLN)
    {K𝔳 C₃ v : ℝ} (hK : 0 ≤ K𝔳) (hC : 0 ≤ C₃) (hv : 0 ≤ v) :
    ℓ.IsStageComparison G 𝒳 Y₂ hw (C.complexAverages U) U A k K𝔳 C₃ v := by
  intro x y hx hy _ _ c _
  simp only [thirdFieldRows, RetainedGauge.principalConstraintField_self', DomainSeq.cutRows,
    Pi.zero_apply, ite_self, norm_zero, mul_zero]
  exact ⟨(G.lieCSubmodule hG).zero_mem, by positivity⟩

/-- The two bounds of `lem:stage-frame`(ii) give the row estimate for the third field from
`eq:third-constraint`, with the blockwise constant part `u` and the two values of `g₂`. -/
theorem IsStageComparison.rows_le {V : ComplexData N C.toScales} {U : Config N C.size}
    (S : BoundaryScale B W C.M n) {A : ι → Mat} {e u g g' : ξ → GLN} {s s₂ KE : ℝ}
    (h : ℓ.IsStageComparison G 𝒳 Y₂ hw V U A
      (fun j ↦ u j * (g' j)⁻¹ * e j * (u j * (g j)⁻¹)⁻¹) B.K𝔳 B.C₃ (s + S.q))
    (hstage : StageFrameBounds A e (KE * s + S.q)) (hK : 1 ≤ KE) (hs : 0 ≤ s)
    (h₂ : 0 ≤ s₂) (hd : KE * (s + S.τ + S.q + s₂) ≤ 1 / 32)
    (hu : ∀ j, ‖(u j : Mat)‖ * ‖(↑(u j)⁻¹ : Mat)‖ ≤ 16)
    (hg : ∀ j, ‖(g j : Mat) - 1‖ ≤ KE * (S.τ + s₂))
    (hg' : ∀ j, ‖(g' j : Mat) - 1‖ ≤ KE * (S.τ + s₂)) :
    ∀ c : LBond (ℓ.toDomainSeq.reblock w hw).toSeqDom,
    (C.cells c.scale c.2.1).centre ((ℓ.toDomainSeq.reblock w hw).lbondSite c) ∈
      (C.pi n ℓ.ord_le).unionSites Y₂ → ℓ.thirdFieldRows hw 𝒳 V U c ∈ G.lieC ∧
        c.ac * ‖ℓ.thirdFieldRows hw 𝒳 V U c‖ ≤ B.K𝔳 * S.stageSize KE s s₂ := by
  have hτ := S.move.form
  have hq := S.move.error
  have hr : KE * s + S.q ≤ KE * (s + S.τ + S.q + s₂) := by
    linarith only [le_mul_of_one_le_left hq hK, show 0 ≤ KE * S.τ by positivity,
      show 0 ≤ KE * s₂ by positivity]
  have hδ : KE * (S.τ + s₂) ≤ KE * (s + S.τ + S.q + s₂) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  exact h _ _ (by positivity) (by positivity) (fun i ↦ (hstage.form i).trans hr)
    fun j ↦ hstage.gauge_quotient_le j hr hd (hu j) ((hg j).trans hδ) ((hg' j).trans hδ)

variable [NeZero N] [CompactSpace G.carrier] [ConnectedSpace G.carrier]

/-- The third conclusion of `prop:boundary-fields` for a pair satisfying (a) of
`lem:cut-source-size`, `lem:second-pair-frame`, the stage comparison and the frame hypotheses
of `lem:boundary-field-third`. We use the same `K_E` enlarged to cover the bound for `g₂`.

Hypothesis (a) of `lem:cut-source-size` covers every bond with an end in `𝒲₂`, as printed.
The regularity assumption on `𝖢₂` on the torus supplies that current bound. The conclusion of
`lem:inner-regular` only covers `W⁺`. The bound off `W⁺` is open (MathePhysics#87). -/
def SuppliesThirdBoundary (G : GaugeGroup N) [CompactSpace G.carrier] (hG : G.LieInput)
    (W : LocalisationWalkConstants L) (K𝔳 C₃₈ C₃₉ c : ℝ) (eMc : ℕ) : Prop :=
  ∀ {B : BoundaryFieldNumbers}, (B.K𝔳 : ℝ) = K𝔳 → (B.C₃₈ : ℝ) = C₃₈ → (B.C₃₉ : ℝ) = C₃₉ →
    ∀ {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
      {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)}
      {Y₁ Y₂ : Finset (C.pi n ℓ.ord_le).Idx} {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳}
      {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G} (_ : C.L = L) (_ : 𝔫.toBoundaryParams.eMc = eMc)
      (_ : 4 ≤ 𝔫.toBoundaryParams.M₁) (_ : 7 ≤ C.R n)
      (_ : Cubes.IsUnionOfComponents 𝒳 Y₁) (_ : Cubes.IsUnionOfComponents 𝒳 Y₂)
      (S : BoundaryScale B W C.M n) (_ : S.d ≤ c) (_ : 0 ≤ S.κ) (_ : 0 ≤ S.a)
      (_ : Real.exp (-(1 / 8 * (W.δ / 4 / 2) * (C.L * C.M * C.R (P.oldOrder n + 1)))) ≤ S.ρ n)
      {hw : W.w ≤ C.eM} (_ : W.w ≤ eMc)
      {E : ParameterFamilies (ℓ.toDomainSeq.reblock W.w hw).toSeqDom hG C.eM n S.κ}
      (_ : W.IsSupplied (W.c₁₂ * Real.exp (-(112 * S.κ))) E) (_ : E.ReadsCurrent)
      -- (a)
      {T : Data G C.toScales} (_ : SupportField.restrict univ
        (h𝒳.chainInnerField 𝔫.toBoundaryParams hL T) ∈
          regularFields (h𝒳.chainOldSeq hL) univ 𝔫.cubeTest.hG (B.Kα * S.a))
      {U₂ : GField G C.size} (_ : U₂ = h𝒳.chainInnerField 𝔫.toBoundaryParams hL T)
      -- (b), (c)
      {U : GField G C.size} {v k : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
      {A y : Form1 N C.size} {θ' : Site C.size → ℝ} {V : FlowBase N C.toScales}
      {ς s₂ sh : ℝ} (_ : h𝒳.IsSecondPairFrame hL 𝔫 Y₂ U v A θ' y V E.β B.C₄₀ S.t S.τ ς s₂ sh)
      {b : ℝ} {h₀ : Finset (C.pi n ℓ.ord_le).Idx → GaugeTransform G.carrier (C.cellNum n)}
      (_ : ℓ.IsSecondBoxes P 𝒳 Y₂ b S.tΛ U.toConfig h₀ v A)
      (_ : 0 ≤ ς) (_ : ς ≤ 2 * S.link) (_ : 0 ≤ sh) (_ : sh ≤ s₂)
      (_ : s₂ ≤ B.sources * (S.ρ n + C.M * ς) + S.ρ n)
      {F₀ : SecondEntryForms N C.size} {γ₀ : ℝ} (_ : 0 ≤ γ₀) (_ : γ₀ ≤ S.ρ n)
      (_ : F₀.IsFormOf G (C.spacing 0 : ℂ) U.toConfig
        (h𝒳.secondSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y₂)).Y
          fun b ↦ current (C.spacing 0 : ℂ) 𝔫.cubeTest.hG V.config b.1.1 b.1.2)
      (_ : F₀.IsOfUnitSizeOn (h𝒳.chainNewSeq hL) U.toConfig
        (h𝒳.secondSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y₂)).Y E.β γ₀)
      -- the second configuration `c₂` with its current, and its transformation `k₂`
      {c₂ : Config N C.size} {J₂ : Form1 N C.size}
      (_ : EqOnBondsIn
        (h𝒳.secondSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y₂)).Y c₂
          ((expMul (C.spacing 0 : ℂ) y V.config).gauge k))
      (_ : ∀ b ∈ innerBondsIn
        (h𝒳.secondSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y₂)).Y,
          J₂ b.1 b.2 = current (C.spacing 0 : ℂ) 𝔫.cubeTest.hG c₂ b.1 b.2)
      (_ : ∀ x ∈ (h𝒳.secondSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y₂)).Y,
        x ∈ siteNbhd (ℓ.chainNbhd P.toOperationParams 𝒳 2) 1 → k x = ℓ.secondFrameGauge P 𝒳 Y₂ v x)
      (_ : ∀ x ∈ (h𝒳.secondSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y₂)).Y,
        k x ∈ G.lieCStabilizer)
      (_ : ∀ x ∈ (h𝒳.secondSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y₂)).Y,
        ‖(k x : Matrix (Fin N) (Fin N) ℂ)‖ *
          ‖(((k x)⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ)‖ ≤ 16)
      -- (d), at a frame `F` of the pair `𝒫₂`
      {s : (C.pi n ℓ.ord_le).Idx → ℂ} {F : PairFrame N C.size}
      (_ : (ℓ.toDomainSeq.reblock W.w hw).IsCubeFieldDefined (hn := ℓ.ord_le) E
        (ℓ.labelFieldCentre 𝒳 Y₂) s F (Cubes.shrink 1 Y₂))
      (_ : EqOnBondsIn ((C.pi n ℓ.ord_le).unionSites Y₂) F.pairConfig
        (ℓ.cutPairConfig P.toOperationParams 𝒳 c₂ U₂.toConfig))
      (_ : ∀ b ∈ innerBondsIn ((C.pi n ℓ.ord_le).unionSites Y₂),
        F.pairEntry (C.spacing 0 : ℂ) b.1 b.2 =
          ℓ.cutPairEntry P.toOperationParams 𝒳 𝔫.cubeTest.hG
            (ℓ.chainCutoff P.toOperationParams 𝒳 𝔫.toBoundaryParams.eMc (11 / 2)) c₂ U₂.toConfig J₂
              b.1 b.2)
      (_ : ∀ x ∈ (C.pi n ℓ.ord_le).unionSites Y₂,
        (F.gauge x)⁻¹ * ℓ.surfaceGauge P 𝒳 Y₂ v k x ∈ G.carrier)
      (_ : F.IsBoundedOn G ((C.pi n ℓ.ord_le).unionSites Y₂))
      {ι ξ : Type} {KE : ℝ} (_ : 1 ≤ KE) (_ : KE * (4 * S.d) ≤ 1 / 32)
      (_ : 1 + 16 * (2 * 256 + (B.C₃ : ℝ)) * KE ≤ B.stages)
      {A₀ : ι → Mat} {e u g g' : ξ → GLN} (_ : StageFrameBounds A₀ e (KE * ς + S.q))
      (_ : ∀ j, ‖(u j : Mat)‖ * ‖(↑(u j)⁻¹ : Mat)‖ ≤ 16)
      (_ : ∀ j, ‖(g j : Mat) - 1‖ ≤ KE * (S.τ + s₂))
      (_ : ∀ j, ‖(g' j : Mat) - 1‖ ≤ KE * (S.τ + s₂))
      {V₀ : ComplexData N C.toScales}
      (_ : ℓ.IsStageComparison G 𝒳 Y₂ hw V₀ F.pairConfig A₀
        (fun j ↦ u j * (g' j)⁻¹ * e j * (u j * (g j)⁻¹)⁻¹) B.K𝔳 B.C₃ (ς + S.q)),
      (ℓ.toDomainSeq.reblock W.w hw).IsSmallCubeSource E (ℓ.labelFieldCentre 𝒳 Y₂) s F 16
        (h𝒳.smoothPairSource 𝔫.toBoundaryParams hL F.pairConfig (F.pairEntry (C.spacing 0 : ℂ)))
        (ℓ.thirdFieldRows hw 𝒳 V₀ F.pairConfig) ∧
      ∀ (α : ℝ) (A₂ : Form1 N C.size), α ≤ 1 →
      F.IsOverOn (ℓ.toDomainSeq.reblock W.w hw) U.toConfig α A₂
        (siteNbhd ((C.pi n ℓ.ord_le).unionSites Y₁) (9 * (C.L ^ eMc * C.L ^ n)) ∩
          siteNbhd ((C.pi n ℓ.ord_le).unionSites Y₁)ᶜ (9 * (C.L ^ eMc * C.L ^ n))) →
      ∀ (e' R' : ℕ) (he' : e' ≤ C.mT)
        (D : LocalisedSetting (hw.trans C.eM_le_mT) (27 * C.L ^ (C.eM - W.w)) he' R'),
      D.D = ℓ.toDomainSeq.reblock W.w hw →
      D.IsBoundarySmall E.β U.toConfig
        (AdF1 F.gauge⁻¹ (h𝒳.thirdField hL 𝔫.toBoundaryParams Y₂ s E V₀ F))
          ((C.pi n ℓ.ord_le).unionSites Y₁) (7 * (C.L ^ eMc * C.L ^ n)) n S.b S.ρ

/-- **The third field in an admissible frame** (Core, `prop:boundary-fields`). The
threshold on `eMc` is the one for the smooth cutoff in `lem:cut-source-size`.

Hypothesis (a) of `lem:cut-source-size` covers every bond with an end in `𝒲₂`, as printed.
The regularity assumption on `𝖢₂` on the torus supplies that current bound. The conclusion of
`lem:inner-regular` only covers `W⁺`. The bound off `W⁺` is open (MathePhysics#87). -/
theorem exists_third_boundary (hG : G.LieInput) (W : LocalisationWalkConstants L)
    {K𝔳 : ℝ} (hK𝔳 : 0 ≤ K𝔳) :
    ∃ C₃₈ ≥ (0 : ℝ), ∃ C₃₉ ≥ (0 : ℝ), ∃ c > (0 : ℝ),
      ∀ᶠ eMc in atTop, SuppliesThirdBoundary G hG W K𝔳 C₃₈ C₃₉ c eMc := by
  obtain ⟨C₃₈, h38, H⟩ := AreSmallOld.exists_unit_thirdField_le G hG L hK𝔳 W.C₁₉_nonneg (W.δ / 4)
  obtain ⟨C₃₉, h39, c, hc, Hs⟩ := exists_decaysFrom_cubeForce_smoothPairSource G
    (show 3 ≤ L by have := W.hL; omega) W.C₁₉_nonneg W.ccube
  refine ⟨C₃₈, h38, C₃₉, h39, c, hc, ?_⟩
  filter_upwards [Hs] with eMc Hs
  intro B hK hB38 hB39 C n ℓ P 𝒳 Y₁ Y₂ h𝒳 hL 𝔫 hCL he hM₁ hR hY₁ hY₂ S hd hκ ha hgap hw hw'
    E hE hread T hin U₂ heq U v k A y θ' V ς s₂ sh hpair b h₀ hboxes hs₀ hs hh₀ hh h₂ F₀ γ₀
    hγ₀ hγ hform hsize c₂ J₂ heqc hJ hk hk' hk16 s F hdef heqF hJF hF hbd ι ξ KE hKE hd' hst
    A₀ e u g g' hstage hu hg hg' V₀ hcomp
  subst eMc U₂
  have h₂₀ := hh₀.trans hh
  obtain ⟨hϑ, hϑ', hdKE⟩ := S.stageSize_le hKE hst hs hs₀ h₂ h₂₀
  have hrows := hcomp.rows_le S hstage hKE hs₀ h₂₀ (hdKE.trans hd') hu hg hg'
  rw [hK] at hrows
  have hq := S.move.error
  have hτ := S.move.form
  have hv : 0 ≤ S.stageSize KE ς s₂ := by unfold BoundaryScale.stageSize; positivity
  have hβ : E.β ≤ 1 := by rw [hE.β_eq]; norm_num
  have hα : 0 ≤ B.Kα * S.a := by positivity
  set r := (B.C₄₀ : ℝ) * (sh + ς * (C.spacing (P.oldOrder n) / C.spacing n))
  set γ := (B.C₄₀ : ℝ) * (γ₀ + s₂)
  have hr : 0 ≤ r := by
    have := C.spacing_pos n
    have := C.spacing_pos (P.oldOrder n)
    unfold r
    positivity
  have hγ' : 0 ≤ γ := by unfold γ; positivity
  have ho : 2 * r + γ ≤ B.outer S.Cρ S.Kt * S.η :=
    S.outer_le hs hs₀ h₂ hh hγ ((div_le_one (C.spacing_pos n)).2
      (C.spacing_monotone (P.oldOrder_le n)))
  have hr' := (le_add_of_nonneg_right hγ').trans (ho.trans (S.bounds.cut.trans hd))
  have hcut := Hs hCL rfl hM₁ hY₂ (Cubes.shrink_subset 1 Y₂) hw' hκ hread hE.C₁₉_eq.le
    hE.ccube_eq.le rfl hβ hα (fun _ hb ↦ h𝒳.chainInnerField_of_notMem hL hb)
    hin hpair hboxes hr hr' hγ' hform hsize heqc hJ hk hk' hk16 hdef heqF hJF hF
  rw [hE.θ_eq] at hcut
  set σ := C₃₉ * Real.exp (112 * S.κ) * (B.Kα * S.a + 2 * r + γ)
  have hσ : 0 ≤ σ := by unfold σ; positivity
  obtain ⟨hsmall, hσ'⟩ := S.bounds.third _ σ hv hϑ' (by
    unfold σ
    rw [hB39, add_assoc]
    gcongr)
  rw [hK] at hsmall
  have htest : 16 * Real.exp (112 * S.κ) * (16 * (K𝔳 * S.stageSize KE ς s₂) + σ) ≤ E.c₁₂ := by
    rw [hE.c₁₂_eq]
    linarith only [hsmall, mul_nonneg (Real.exp_pos (112 * S.κ)).le hσ]
  obtain ⟨hdata, hdec⟩ := H C hCL n ℓ P.toOperationParams 𝒳 h𝒳 hL 𝔫.toBoundaryParams hR
    Y₁ Y₂ hY₁ _ hw _ E hE.C₁₉_eq hE.θ_eq hβ S.rooms.distance F hbd s hdef V₀ _ σ hv hσ
    hrows hcut 16 (by norm_num) htest
  refine ⟨hdata, fun α A₂ hα' hover e' R' he' D hD ↦
    (hdec U α A₂ hα' hover e' R' he' D hD).isBoundarySmall ?_ S.growth S.nonneg S.hb.1 ?_⟩
  · rw [hD, DomainSeq.reblock_Ω]
    exact ℓ.Ω_of_lt (n + 1) n.lt_succ_self
  · rw [← hB38]
    exact S.rooms.third_le _ _ σ hϑ (Real.exp_pos _).le hgap hσ'

end Label

end CoreLean.WilsonLoop
