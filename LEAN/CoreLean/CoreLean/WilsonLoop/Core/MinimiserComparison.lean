module

public import CoreLean.RetainedMinimiserComparisonTheorem
public import CoreLean.WilsonLoop.Core.AveragesRegularData
public import CoreLean.WilsonLoop.Core.BlockNormParts
public import CoreLean.WilsonLoop.Core.CriticalFields
public import CoreLean.WilsonLoop.Core.FittingSequences
public import CoreLean.WilsonLoop.Core.LandauMoveFamily
public import CoreLean.WilsonLoop.Core.LayerBondBridge
public import CoreLean.WilsonLoop.Core.SupportBridge
public import CoreLean.WilsonLoop.Core.SupportedTheorems

/-!
# The comparison of two minimisers — `prop:comparison`, `lem:two-moves-comparison`

The Core (`Continuum Limit Drafts/BALABAN_CORE.tex`, `prop:comparison`) takes two sequences of
domains `Ω'_j ⊆ Ω_j`, the second with a support `W`, the first with a support `W₁ ⊇ W` or none,
and a field `U` on `W₁` which is critical for the first sequence and lies in `𝔘_{W₁}(a^v_0)`.  Let
`V'₀` be the averages of `U` on the layers of the second sequence, regular on `W`.  Then

* (i) `U|_W` is a minimal configuration of the second sequence for `V'₀`;
* (ii) for a small row `B` with values in `𝔤^c`, the configuration of the second sequence for the
  moved data `e^{iB}V'₀` is `(e^{ia₀𝓗'(B)}U)^{w(B)}`, with a form `𝓗'(B)` of the size
  `2B₆ Σ_{c'} e^{-δ₂d'(y, c'_-)}‖B(c')‖` at the sites of the block of `y` (`eq:comparison`);
* (iii) for real `B` it is the minimal configuration for `e^{iB}V'₀` in the axial gauge of `U`;

and `lem:two-moves-comparison` compares the configurations of (ii) at two rows.

Upstream proves the proposition and the lemma on its sequences `SeqDom`, with numbers which depend
on `L` and `G` only (`RetainedVariational.retained_minimiser_comparison_and_two_moves`,
`RetainedMinimiserComparisonTheorem.lean`), for forms given by their construction.  This file
states the properties of the pair `(𝓗', w)` without the construction, and reads the theorem at our
sequences of domains, for every block size of the second sequence.

## Main definitions

* `CoreLean.WilsonLoop.ComparisonConstants`: the numbers of the proposition and of
  `lem:two-moves-comparison`.
* `CoreLean.RetainedVariational.IsSupportedComparisonOn S hG W Ω V₀ U₀ Q φ w`: the pair `(φ, w)` has
  the properties of `(𝓗', w)` at the numbers `Q` on the polydisc `‖B‖_∞ ≤ ρ`, on the support `W`.
* `CoreLean.WilsonLoop.IsComparisonSetting hG hr D W₁ D' W V₁ U Q ε`: the hypotheses of the
  proposition on the two sequences, their supports, the critical field and its averages.
* `CoreLean.WilsonLoop.IsRestrictionComparison hG hr D W V Q ε`: the conclusions of the proposition
  for the restriction to `W` of the field `V`.
* `CoreLean.WilsonLoop.HasRestrictionComparison hG hr L m₁ R₂`: the proposition holds at the block
  size `M₁ = L^{m₁}` and the width `R₂`.

## Main statements

* `CoreLean.RetainedVariational.isSupportedComparisonOn_retainedSupportMovedForm`: upstream's
  conclusions give such a pair.
* `CoreLean.WilsonLoop.exists_hasRestrictionComparison`: **`prop:comparison`** with
  `lem:two-moves-comparison`, for our sequences of domains, at some block size and width, and at
  all larger ones by `CoreLean.WilsonLoop.HasRestrictionComparison.mono`.

## Implementation notes

* **The radius.**  The Core states (ii) for `‖B‖_∞ ≤ C_dε₁`.  Here the radius `ρ` is a positive
  number which depends on `L` and `G` only, so that this holds for every `C_d` and
  `ε₁ ≤ ρ / C_d`.
* **The class.**  The Core takes `U ∈ 𝔘_{W₁}(a^v_0)` with the number `a^v_0` of `thm:minimiser`.
  Here the class is `𝔘_{W₁}(a₀)` with a number `a₀` of the proposition itself
  (`ComparisonConstants.a₀`); its use in `lem:localised-background` needs
  `U_{n+1} ∈ 𝔘_W(B₃ε')` only, which is in the class for `B₃ε' ≤ a₀`.
* **The constant `B₆`.**  Upstream has `B₆ + 48e^{4δ₂}` in the place of the Core's `B₆`: the second
  term is the contribution of the diagonal band of the form (Core, the last remark of
  `prop:comparison`).  Here `B₆` is an existentially quantified number, which includes that term.
* **The rows of the sum.**  The sums run over all bonds of the layers; the bonds with `B(c') = 0`
  do not contribute, so this is the Core's sum over `S`.
* **The block size.**  The Core reads a sequence with the block size `M ≥ M₁` as one with the block
  size `M₁` (the first remark after `thm:minimiser`).  Accordingly the proposition is proved for
  the block size `M₁ = L^{m₁}` and passed to every sequence which fits the block
  (`DomainSeq.FitsBlock`) by `DomainSeq.reblock`: the separation becomes `R L^{e - m₁}` and
  `R M = R L^{e - m₁} M₁` does not change.
* **The orbit.**  `IsSupportedComparisonOn.minimalOrbit` is `thm:minimiser`(ii) on the support for
  the moved data (`thm:support`): the minimal configuration of (iii) is unique up to a gauge
  transformation which fixes the determining set, hence unique in the axial gauge.
* **The common part with the background field.**  The properties of `(𝓗', w)` which do not mention
  the support are those of a family of moves in the Landau gauge (`IsLandauMoveFamilyOn`), the
  common part of `lem:support-moved-minimiser` and `thm:background-field`.  The Landau gauge of
  `𝓗'(B)` is that of a wide domain `Ω`, the inner domain of upstream's construction.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

open Lattices SeqDom SequenceAverages SequenceIndex MultiscaleAverages RetainedGauge WalkLocal
  PairConcrete BlockFormDirichlet RelativeAverage SFBounds SmallFieldBlocks WalkFamilies
  RetainedAdmissiblePair

/-! ### The numbers of the proposition -/

/-- **The numbers of `prop:comparison`** and `lem:two-moves-comparison` (Core): the cutoff `a₀` of
the class of the critical field, the threshold `ε_max` of the regularity of its averages, the number
`B₃` of `thm:minimiser`(i), the radius `ρ` of the rows `B`, the constant `ε'` of the regularity of
the moved data `e^{iB}V'₀`, the numbers `B₆`, `δ₂` of `eq:comparison` and `C_tm` of
`lem:two-moves-comparison`, and the threshold `ϱ` of `R'M'`. -/
structure WilsonLoop.ComparisonConstants where
  /-- The cutoff `a₀` of the class `𝔘_{W₁}(a₀)` of the critical field. -/
  a₀ : ℝ
  /-- The threshold of the regularity of the averages of the critical field. -/
  εMax : ℝ
  /-- The number `B₃` of `thm:minimiser`(i). -/
  B₃ : ℝ
  /-- The radius of the rows `B` of (ii), (iii). -/
  ρ : ℝ
  /-- The constant of the regularity of the moved data, for real `B` with `‖B‖_∞ ≤ ρ`. -/
  ε' : ℝ
  /-- The number `B₆` of `eq:comparison`. -/
  B₆ : ℝ
  /-- The rate `δ₂` of `eq:comparison`. -/
  δ₂ : ℝ
  /-- The number `C_tm` of `lem:two-moves-comparison`. -/
  Ctm : ℝ
  /-- The threshold of `R'M'`. -/
  ϱ : ℝ
  a₀_pos : 0 < a₀
  εMax_pos : 0 < εMax
  one_le_B₃ : 1 ≤ B₃
  ρ_pos : 0 < ρ
  ε'_nonneg : 0 ≤ ε'
  B₆_nonneg : 0 ≤ B₆
  δ₂_pos : 0 < δ₂
  Ctm_pos : 0 < Ctm

/-- `B₃ ≥ 0`. -/
theorem WilsonLoop.ComparisonConstants.B₃_nonneg (Q : WilsonLoop.ComparisonConstants) :
    0 ≤ Q.B₃ :=
  zero_le_one.trans Q.one_le_B₃

open WilsonLoop (ComparisonConstants)

/-! ### The pair `(𝓗', w)` on a sequence of the torus -/

namespace RetainedVariational

/-- **The moved configurations of a support, compared with the base** (Core, `prop:comparison`(ii),
(iii), `eq:comparison`, `lem:support-moved-minimiser`, `lem:two-moves-comparison`), at the numbers
`Q`: a family `φ(B)` of forms (the Core's `𝓗'(B)`) and a family `w(B)` of complex gauge
transformations of the rows `B` on the bonds of the layers of `S`, which is a family of moves of
`U₀` in the Landau gauge on a wide domain `Ω` (`IsLandauMoveFamilyOn`) such that, with
`U(B) = (e^{ia₀φ(B)}U₀)^{w(B)}`,

* on the complex polydisc `‖B‖_∞ ≤ ρ` (`rowPolydiscC`): `φ(B)` has its values in `𝔤^c`, `U(B)` has
  the data `e^{iB}V₀` on the bonds of the layers in the support `W`, `φ(B)` satisfies
  `eq:comparison`, the differences `φ(B₂) - φ(B₁)` satisfy `eq:two-moves-comparison`, and `U(B₂)` is
  a small move of `U(B₁)` (`lem:two-moves-comparison`);
* on the real polydisc (`rowPolydisc`): `φ(B)` has its values in `𝔤`, the data `e^{iB}V₀` are
  regular on `W` with the constant `ε'`, `U(B)` is on `W` a minimal configuration for them in the
  class `𝔘_W(a₀)`, and the critical configurations of that class are its orbit and lie in
  `𝔘_W(B₃ε')`.

`IsBackgroundFieldOn` is the case without a support. -/
structure IsSupportedComparisonOn (S : SeqDom) (hG : G.LieInput)
    (W : Set (Site (SequenceAverages.N0 S))) (Ω : Set (Tor (ellT S.L S.mT))) (V₀ : LBond S → GLN)
    (U₀ : Config N (SequenceAverages.N0 S)) (Q : ComparisonConstants)
    (φ : (LBond S → Mat) → Form1 N (SequenceAverages.N0 S))
    (w : (LBond S → Mat) → Site (SequenceAverages.N0 S) → GLN) : Prop
    extends IsLandauMoveFamilyOn S hG Ω U₀ Q.ρ φ w where
  /-- The domain of the Landau gauge is wide. -/
  isWide : S.IsWide Ω
  /-- `𝓗'(B)` takes its values in `𝔤^c`. -/
  mem_lieC : ∀ B ∈ rowPolydiscC G (LBond S) Q.ρ, ∀ μ x, φ B μ x ∈ G.lieC
  /-- `U(B)` has the moved data at the bonds of the layers in the support. -/
  layerData_eq : ∀ B ∈ rowPolydiscC G (LBond S) Q.ρ, ∀ c ∈ retainedLayerBonds S (S.ef '' W),
    layerData S ((AverageHolo.moveC U₀ (aC S • φ B)).gauge (w B)) c =
      retainedBackgroundMovedData V₀ B c
  /-- The bound `eq:comparison` (ii). -/
  size_le : ∀ B ∈ rowPolydiscC G (LBond S) Q.ρ, ∀ x,
    sp S.L S.k (S.toDomSeq.sc x) * ‖fun i ↦ φ B i x‖ +
        sp S.L S.k (S.toDomSeq.sc x) ^ 2 * ‖fun i ↦ retainedBackgroundGradient U₀ (φ B) i x‖ +
        (sp S.L S.k (S.toDomSeq.sc x) ^ 3 * ‖fun i ↦ Ds2 (aC S) U₀ (D1 (aC S) U₀ (φ B)) i x‖ +
          sp S.L S.k (S.toDomSeq.sc x) ^ 3 * ‖fun i ↦ Lap (aC S) U₀ (φ B i) x‖) ≤
      2 * Q.B₆ * retainedComparisonMoment S Q.δ₂ Finset.univ B (blockPoint x)
  /-- The bound `eq:two-moves-comparison` of the difference of two forms. -/
  sub_size_le : ∀ B₁ ∈ rowPolydiscC G (LBond S) Q.ρ, ∀ B₂ ∈ rowPolydiscC G (LBond S) Q.ρ, ∀ x,
    sp S.L S.k (S.toDomSeq.sc x) * ‖fun i ↦ (φ B₂ - φ B₁) i x‖ +
        sp S.L S.k (S.toDomSeq.sc x) ^ 2 *
          ‖fun i ↦ retainedBackgroundGradient U₀ (φ B₂ - φ B₁) i x‖ ≤
      2 * Q.B₆ * retainedComparisonMoment S Q.δ₂ Finset.univ (B₂ - B₁) (blockPoint x)
  /-- `U(B₂)` is `(e^{ia₀A}U(B₁))^w`, `w = w_{B₂}w_{B₁}⁻¹`, with a small form `A` and `w` near `id`
  (`lem:two-moves-comparison`). -/
  exists_relative_move : ∀ B₁ ∈ rowPolydiscC G (LBond S) Q.ρ, ∀ B₂ ∈ rowPolydiscC G (LBond S) Q.ρ,
    ∃ A : Form1 N (SequenceAverages.N0 S),
      (AverageHolo.moveC U₀ (aC S • φ B₂)).gauge (w B₂) =
        (AverageHolo.moveC ((AverageHolo.moveC U₀ (aC S • φ B₁)).gauge (w B₁)) (aC S • A)).gauge
          (fun x ↦ w B₂ x * (w B₁ x)⁻¹) ∧
      ∀ x, sp S.L S.k (S.toDomSeq.sc x) * ‖fun i ↦ A i x‖ +
          ‖((w B₂ x * (w B₁ x)⁻¹ : GLN) : Mat) - 1‖ ≤
        Q.Ctm * (2 * Q.B₆ *
          retainedComparisonMoment S Q.δ₂ Finset.univ (B₂ - B₁) (blockPoint x))
  /-- At real `B`, `𝓗'(B)` takes its values in `𝔤`. -/
  mem_lie : ∀ B ∈ rowPolydisc G (LBond S) Q.ρ, ∀ μ x, φ B μ x ∈ G.lie
  /-- At real `B`, `U(B)` is on the support a minimal configuration for the moved data (iii). -/
  minimalField : ∀ B ∈ rowPolydisc G (LBond S) Q.ρ,
    SupportedMinimalField S hG W Q.a₀ (retainedBackgroundMovedData V₀ B)
      (restrictSupport S W ((AverageHolo.moveC U₀ (aC S • φ B)).gauge (w B)))
  /-- At real `B`, the moved data are regular on the support with the constant `ε'`. -/
  regularData : ∀ B ∈ rowPolydisc G (LBond S) Q.ρ,
    SupportedRegularData S W (retainedBackgroundMovedData V₀ B) Q.ε'
  /-- At real `B`, the critical configurations for the moved data in the class `𝔘_W(a₀)` are the
  orbit of a minimal one, which lies in `𝔘_W(B₃ε')` (`thm:minimiser`(i), (ii) on a support,
  `thm:support`). -/
  minimalOrbit : ∀ B ∈ rowPolydisc G (LBond S) Q.ρ, RetainedSupportedMinimalOrbitAt hG S W
    (retainedBackgroundMovedData V₀ B) Q.a₀ (Q.B₃ * Q.ε')

namespace IsSupportedComparisonOn

variable {S : SeqDom} {hG : G.LieInput} {W : Set (Site (SequenceAverages.N0 S))}
  {Ω : Set (Tor (ellT S.L S.mT))} {V₀ : LBond S → (Matrix (Fin N) (Fin N) ℂ)ˣ}
  {U₀ : Config N (SequenceAverages.N0 S)} {Q : ComparisonConstants}
  {φ : (LBond S → Matrix (Fin N) (Fin N) ℂ) → Form1 N (SequenceAverages.N0 S)}
  {w : (LBond S → Matrix (Fin N) (Fin N) ℂ) → Site (SequenceAverages.N0 S) →
    (Matrix (Fin N) (Fin N) ℂ)ˣ}

/-- **The moved configurations are regular** (Core, `prop:comparison`(iii) with
`thm:minimiser`(i)): at real `B`, `U(B)` lies on the support in `𝔘_W(B₃ε')`, for a group with
`G ⊆ G^c`. -/
theorem regularField (h : IsSupportedComparisonOn S hG W Ω V₀ U₀ Q φ w)
    (hGc : G.carrier ≤ G.complexified) {B : LBond S → Mat}
    (hB : B ∈ rowPolydisc G (LBond S) Q.ρ) :
    SupportedRegularField S hG W
      (restrictSupport S W ((AverageHolo.moveC U₀ (aC S • φ B)).gauge (w B))) (Q.B₃ * Q.ε') := by
  have hmin := h.minimalField B hB
  have horb := h.minimalOrbit B hB
  exact horb.regular_of_critical hGc _ hmin.1 hmin.2.1 (horb.choose_spec.2.2.2 _ hmin)

/-- **The transformations `w_B` are near `id`**: `‖w_B(x) - id‖` is at most `C_tm` times the right
side of `eq:comparison` (`lem:two-moves-comparison` with `B₁ = 0`). -/
theorem norm_gauge_sub_one_le (h : IsSupportedComparisonOn S hG W Ω V₀ U₀ Q φ w)
    {B : LBond S → Mat} (hB : B ∈ rowPolydiscC G (LBond S) Q.ρ)
    (x : Site (SequenceAverages.N0 S)) :
    ‖(w B x : Mat) - 1‖ ≤
      Q.Ctm * (2 * Q.B₆ * retainedComparisonMoment S Q.δ₂ Finset.univ B (blockPoint x)) := by
  obtain ⟨A, -, hA⟩ := h.exists_relative_move 0 (zero_mem_rowPolydiscC Q.ρ_pos.le) B hB
  have := hA x
  rw [h.gauge_zero, Pi.one_apply, _root_.inv_one, mul_one, sub_zero] at this
  have h2 : 0 ≤ sp S.L S.k (S.toDomSeq.sc x) * ‖fun i ↦ A i x‖ :=
    mul_nonneg (Lattices.sp_pos S.Lpos _).le (norm_nonneg _)
  linarith

/-- **Such a pair of a reblocked sequence is one of the sequence**: no property reads the block
size and the separation of the sequence (`IsLandauMoveFamilyOn.of_retainedBaseReblock`). -/
theorem of_retainedBaseReblock {m : ℕ} {hm : m ≤ S.mM} {hC : RetainedBaseCells S m}
    (h : IsSupportedComparisonOn (retainedBaseReblock S m hm hC) hG W Ω V₀ U₀ Q φ w) :
    IsSupportedComparisonOn S hG W Ω V₀ U₀ Q φ w where
  toIsLandauMoveFamilyOn := h.toIsLandauMoveFamilyOn.of_retainedBaseReblock
  isWide := h.isWide
  mem_lieC := h.mem_lieC
  layerData_eq := h.layerData_eq
  size_le := h.size_le
  sub_size_le := h.sub_size_le
  exists_relative_move := h.exists_relative_move
  mem_lie := h.mem_lie
  minimalField := h.minimalField
  regularData := h.regularData
  minimalOrbit := h.minimalOrbit

end IsSupportedComparisonOn

/-- **Upstream's conclusions give a pair `(𝓗', w)`** (Core, `prop:comparison`(ii), (iii),
`lem:two-moves-comparison`): if upstream's `RetainedSupportComparisonAt` and
`RetainedSupportTwoMovesAt` hold for the rows `‖B‖_∞ ≤ ρ`, its `RetainedSupportMovedMinimiserAt`
(`lem:support-moved-minimiser`) for the rows of norm less than `r' > ρ`, and `thm:minimiser`(ii)
for the moved data of the real rows, then upstream's form `retainedSupportMovedForm` and its
principal admissible transformation are such a pair, with the constant `B₆ + 48e^{4δ₂}`. -/
theorem isSupportedComparisonOn_retainedSupportMovedForm {S : SeqDom} {hG : G.LieInput}
    {W₀ Ω : Set (Tor (ellT S.L S.mT))} {W₁' : Set (Site (SequenceAverages.N0 S))} {m₁ R₁ : ℕ}
    {hΩ : S.IsWide Ω} {U' U₀ : Config N (SequenceAverages.N0 S)} {V₀ : LBond S → GLN}
    {D : Form1 N (SequenceAverages.N0 S) → retainedLayerBonds S Ω → Mat}
    {F₀ : lieForms (n := SequenceAverages.N0 S) hG → Form1 N (SequenceAverages.N0 S)}
    {Q : ComparisonConstants} {α r' B₆ Cmm : ℝ} (hr : Q.ρ < r')
    (hB₆ : Q.B₆ = B₆ + 48 * Real.exp (4 * Q.δ₂))
    (hcomp : RetainedSupportComparisonAt S hG W₀ W₁' m₁ R₁ Ω hΩ U' U₀ V₀ D F₀ Q.a₀ α Q.ρ Q.δ₂ B₆)
    (htwo : RetainedSupportTwoMovesAt hG (S.ef ⁻¹' W₀) Ω hΩ U₀ V₀ D F₀ Q.ρ Q.δ₂
      (B₆ + 48 * Real.exp (4 * Q.δ₂)) Q.Ctm)
    (hmove : RetainedSupportMovedMinimiserAt hG (S.ef ⁻¹' W₀) Ω hΩ U₀ V₀ D F₀ r' Q.a₀ Cmm)
    (horb : ∀ B : LBond S → Mat, ‖B‖ ≤ Q.ρ → (∀ c, B c ∈ G.lie) →
      SupportedRegularData S (S.ef ⁻¹' W₀) (retainedBackgroundMovedData V₀ B) Q.ε' ∧
        RetainedSupportedMinimalOrbitAt hG S (S.ef ⁻¹' W₀) (retainedBackgroundMovedData V₀ B) Q.a₀
          (Q.B₃ * Q.ε')) :
    IsSupportedComparisonOn S hG (S.ef ⁻¹' W₀) Ω V₀ U₀ Q
      (retainedSupportMovedForm hG (S.ef ⁻¹' W₀) Ω hΩ U₀ V₀ D F₀)
      (fun B ↦ principalAdmissibleTransformation S .mean U₀ (AverageHolo.moveC U₀
        (aC S • retainedSupportMovedForm hG (S.ef ⁻¹' W₀) Ω hΩ U₀ V₀ D F₀ B))) := by
  obtain ⟨-, -, rfl, hcomp⟩ := hcomp
  obtain ⟨h0, hw0, hmove⟩ := hmove
  have hlt : ∀ {B : LBond S → Mat}, B ∈ rowPolydiscC G (LBond S) Q.ρ → ‖B‖ < r' :=
    fun hB ↦ hB.2.trans_lt hr
  have hR : ∀ {B : LBond S → Mat}, B ∈ rowPolydisc G (LBond S) Q.ρ →
      B ∈ rowPolydiscC G (LBond S) Q.ρ := fun hB ↦ rowPolydisc_subset_rowPolydiscC hB
  refine
    { map_zero := h0
      gauge_zero := hw0
      analyticOnNhd := fun B hB ↦ (hmove B (hlt hB) hB.1).1
      analyticOnNhd_gauge := fun x B hB ↦ ((hmove B (hlt hB) hB.1).2.2.1 x).1
      inLandauGauge := fun B hB ↦ (hmove B (hlt hB) hB.1).2.2.2.2.1
      isWide := hΩ
      mem_lieC := fun B hB ↦ (hmove B (hlt hB) hB.1).2.1
      gauge_mem_complexified := fun B hB x ↦ ((hmove B (hlt hB) hB.1).2.2.1 x).2
      inAxialGauge := fun B hB ↦ (hmove B (hlt hB) hB.1).2.2.2.2.2.2.1
      layerData_eq := fun B hB ↦ (hmove B (hlt hB) hB.1).2.2.2.2.2.2.2.1
      size_le := fun B hB x ↦ ?_
      sub_size_le := fun B₁ hB₁ B₂ hB₂ x ↦ ?_
      exists_relative_move := fun B₁ hB₁ B₂ hB₂ ↦ ?_
      mem_lie := fun B hB ↦ ((hmove B (hlt (hR hB)) (hR hB).1).2.2.2.2.2.2.2.2.1 hB.1).1
      gauge_mem_carrier := fun B hB ↦
        ((hmove B (hlt (hR hB)) (hR hB).1).2.2.2.2.2.2.2.2.1 hB.1).2.1
      admissible := fun B hB ↦ ((hmove B (hlt (hR hB)) (hR hB).1).2.2.2.2.2.2.2.2.1 hB.1).2.2.1
      minimalField := fun B hB ↦
        ((hmove B (hlt (hR hB)) (hR hB).1).2.2.2.2.2.2.2.2.1 hB.1).2.2.2
      regularData := fun B hB ↦ (horb B hB.2 hB.1).1
      minimalOrbit := fun B hB ↦ (horb B hB.2 hB.1).2 }
  · have h := ((hcomp B hB.1 hB.2).2.2.1 (blockPoint x) x rfl).1
    rw [blockPoint_coe, sc_bc] at h
    rw [hB₆]
    refine h.trans_eq (congrArg _ (Finset.sum_subset (Finset.filter_subset _ _) fun c _ hc ↦ ?_))
    rw [Finset.mem_filter, not_and, not_not] at hc
    rw [hc (Finset.mem_univ c), norm_zero, mul_zero]
  · obtain ⟨p, hx, hp, hy⟩ := exists_mem_Δy_blockPoint x
    obtain ⟨y, hyp, -, -, -, h⟩ := htwo B₁ B₂ hB₁.1 hB₂.1 hB₁.2 hB₂.2 Finset.univ
      (fun c hc ↦ absurd (Finset.mem_univ c) hc) p
    obtain rfl := hy y hyp
    rw [← hp, hB₆]
    exact (h x hx).1
  · choose y hy _ hmoves _ hsize using htwo B₁ B₂ hB₁.1 hB₂.1 hB₁.2 hB₂.2 Finset.univ
      (fun c hc ↦ absurd (Finset.mem_univ c) hc)
    refine ⟨_, hmoves (determiningBlockOfFine S 0), fun x ↦ ?_⟩
    obtain ⟨p, hx, hp, hyx⟩ := exists_mem_Δy_blockPoint x
    rw [← hp, ← hyx _ (hy p), hB₆]
    exact (hsize p x hx).2

end RetainedVariational

/-! ### The proposition for our sequences of domains -/

namespace WilsonLoop

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ}

open RetainedVariational Lattices Finset
open BlockFormDirichlet (retainedLayerBonds)

variable {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} {D : DomainSeq S e he R}

variable (hG : G.LieInput)

/-- **The setting of the comparison of two minimisers** (Core, `prop:comparison`), at the numbers
`Q`: two sequences of domains `D` and `D'` with `Ω'_j ⊆ Ω_j` for all `j`, `2L ≤ RM` for the first; a
set `W` for the second (its support) and a set `W₁ ⊇ W` for the first which contains the sites
within the distance `2 a₁` of `Ω₁` (a support of `D`, or the torus); a field `U` on `W₁`, critical
for the first sequence in the class `𝔘_{W₁}(a₀)`, for any data `V₁`; and a number `ε ≤ ε_max`, the
constant of the regularity on `W` of the averages of `U` as data of the second sequence. -/
structure IsComparisonSetting (hr : G.IsLogRadius r) [NeZero R] (D : DomainSeq S e he R)
    (W₁ : Finset (Site S.size)) {e' : ℕ} {he' : e' ≤ S.mT} {R' : ℕ} (D' : DomainSeq S e' he' R')
    (W : Finset (Site S.size)) (V₁ : Data G S) (U : SupportField G W₁) (Q : ComparisonConstants)
    (ε : ℝ) : Prop where
  /-- `2L ≤ RM` for the first sequence. -/
  two_mul_L_le : 2 * S.L ≤ R * S.L ^ e
  /-- `Ω'_j ⊆ Ω_j` for all `j`. -/
  Ω_subset : ∀ j, D'.Ω j ⊆ D.Ω j
  /-- The set `W₁` contains the sites within the distance `2 a₁` of `Ω₁`. -/
  mem_of_dinf_le : ∀ x y, y ∈ D.Ω 1 → Blocks.dinf x y ≤ 2 * S.L → x ∈ W₁
  /-- `W ⊆ W₁`. -/
  subset : W ⊆ W₁
  /-- The field is critical for the first sequence, in the class `𝔘_{W₁}(a₀)`. -/
  isCritical : IsCritical hr D W₁ hG Q.a₀ V₁ U
  /-- The constant of the regularity is nonnegative. -/
  nonneg : 0 ≤ ε
  /-- The constant of the regularity is at most `ε_max`. -/
  le_εMax : ε ≤ Q.εMax
  /-- The averages of the field are regular data on `W` for the second sequence. -/
  isRegularData : IsRegularData hr D' W (Data.averages hr (U.extend 1)) ε

/-- **The conclusions of the comparison of two minimisers** (Core, `prop:comparison`(i)–(iii),
`lem:two-moves-comparison`), at the numbers `Q`, for a sequence `D` with the support `W` and the
restriction to `W` of a field `V`, whose data are the averages `V'₀ = M^j(V)`, regular with the
constant `ε`: the restriction is a minimal configuration for `V'₀` in the class `𝔘_W(a₀)`, it lies
in `𝔘_W(B₃ε)`, and there is a pair `(𝓗', w)` of moves to the configurations of the data
`e^{iB}V'₀`, `‖B‖_∞ ≤ ρ`. -/
structure IsRestrictionComparison (hr : G.IsLogRadius r) [NeZero R] (D : DomainSeq S e he R)
    (W : Finset (Site S.size)) (V : GField G S.size) (Q : ComparisonConstants) (ε : ℝ) : Prop where
  /-- The restriction is minimal for its averages (i). -/
  isMinimal : IsMinimal hr D W hG Q.a₀ (Data.averages hr V) (SupportField.restrict W V)
  /-- The restriction lies in `𝔘_W(B₃ε)` (`thm:minimiser`(i) with (i)). -/
  restrict_mem_regularFields : SupportField.restrict W V ∈ regularFields D W hG (Q.B₃ * ε)
  /-- The moved configurations (ii), (iii), with `lem:two-moves-comparison`. -/
  exists_isSupportedComparisonOn :
    ∃ (Ω : Set (Tor (ellT S.L S.mT)))
      (φ : (SequenceIndex.LBond D.toSeqDom → Matrix (Fin N) (Fin N) ℂ) →
        Form1 N (SequenceAverages.N0 D.toSeqDom))
      (w : (SequenceIndex.LBond D.toSeqDom → Matrix (Fin N) (Fin N) ℂ) →
        Site (SequenceAverages.N0 D.toSeqDom) → (Matrix (Fin N) (Fin N) ℂ)ˣ),
      IsSupportedComparisonOn D.toSeqDom hG
        (Site.cast D.size_eq_N0 '' (W : Set (Site S.size))) Ω
        ((Data.averages hr V).toLayer D) (V.toConfig.cast D.size_eq_N0) Q φ w

/-- **Upstream's comparison at our sequences**: upstream's conclusions at the configuration `U'` of
a field `V` whose averages at the layers are defined, for the support `S.toTorus W`, give
`IsRestrictionComparison`. -/
theorem isRestrictionComparison_of_retainedSupportComparisonAt (hr : G.IsLogRadius r) [NeZero R]
    (hRM : 2 * S.L ≤ R * S.L ^ e) {W : Finset (Site S.size)}
    (hW : SupportCollar D.toSeqDom (Site.cast D.size_eq_N0 '' (W : Set (Site S.size))))
    {V : GField G S.size} (hV : V ∈ layerAvgDomain hr D univ)
    {U' U₀ : Config N (SequenceAverages.N0 D.toSeqDom)} (hU' : U' = V.toConfig.cast D.size_eq_N0)
    {W₁' : Set (Site (SequenceAverages.N0 D.toSeqDom))} {m₁ R₁ : ℕ}
    {Ω : Set (Tor (ellT S.L S.mT))} {hΩ : D.toSeqDom.IsWide Ω}
    {F : Form1 N (SequenceAverages.N0 D.toSeqDom) → retainedLayerBonds D.toSeqDom Ω →
      Matrix (Fin N) (Fin N) ℂ}
    {F₀ : lieForms (n := SequenceAverages.N0 D.toSeqDom) hG →
      Form1 N (SequenceAverages.N0 D.toSeqDom)}
    {Q : ComparisonConstants} {ε ρ' B₆ Cmm : ℝ} (hc : Q.a₀ ≤ regAvgSmallConst G r S.L)
    (hε : 0 ≤ ε) (hρ : Q.ρ < ρ') (hB₆ : Q.B₆ = B₆ + 48 * Real.exp (4 * Q.δ₂))
    (hcomp : RetainedSupportComparisonAt D.toSeqDom hG (S.toTorus W) W₁' m₁ R₁ Ω hΩ U' U₀
      (RetainedGauge.layerData D.toSeqDom U') F F₀ Q.a₀ (Q.B₃ * ε) Q.ρ Q.δ₂ B₆)
    (htwo : RetainedSupportTwoMovesAt hG (D.toSeqDom.ef ⁻¹' S.toTorus W) Ω hΩ U₀
      (RetainedGauge.layerData D.toSeqDom U') F F₀ Q.ρ Q.δ₂ (B₆ + 48 * Real.exp (4 * Q.δ₂)) Q.Ctm)
    (hmove : RetainedSupportMovedMinimiserAt hG (D.toSeqDom.ef ⁻¹' S.toTorus W) Ω hΩ U₀
      (RetainedGauge.layerData D.toSeqDom U') F F₀ ρ' Q.a₀ Cmm)
    (horb : ∀ B : SequenceIndex.LBond D.toSeqDom → Matrix (Fin N) (Fin N) ℂ, ‖B‖ ≤ Q.ρ →
      (∀ c, B c ∈ G.lie) →
      SupportedRegularData D.toSeqDom (D.toSeqDom.ef ⁻¹' S.toTorus W)
        (retainedBackgroundMovedData (RetainedGauge.layerData D.toSeqDom U') B) Q.ε' ∧
      RetainedSupportedMinimalOrbitAt hG D.toSeqDom (D.toSeqDom.ef ⁻¹' S.toTorus W)
        (retainedBackgroundMovedData (RetainedGauge.layerData D.toSeqDom U') B) Q.a₀
        (Q.B₃ * Q.ε')) :
    IsRestrictionComparison hG hr D W V Q ε := by
  have h := isSupportedComparisonOn_retainedSupportMovedForm hρ hB₆ hcomp htwo hmove horb
  have hdata : RetainedGauge.layerData D.toSeqDom (V.toConfig.cast D.size_eq_N0) =
      (Data.averages hr V).toLayer D :=
    (congrArg _ (GField.toConfig_cast _ _)).symm.trans (D.layerData_eq_toLayer_averages hr hV)
  obtain ⟨hmin, hreg, hU₀, -⟩ := hcomp
  subst hU₀ hU'
  rw [D.ef_preimage_toTorus, hdata] at h
  rw [D.ef_preimage_toTorus, hdata, ← SupportField.toSupported_restrict] at hmin
  rw [D.ef_preimage_toTorus, ← SupportField.toSupported_restrict] at hreg
  exact ⟨(supportedMinimalField_toSupported_iff hr hRM hW hG Q.a₀_pos.le hc).1 hmin,
    (supportedRegularField_toSupported_iff hG _ _ (mul_nonneg Q.B₃_nonneg hε)).1 hreg,
    ⟨_, _, _, h⟩⟩

/-- `prop:comparison` (`exists_hasRestrictionComparison`) for a second sequence with the block size
exactly `M₁ = L^{m₁}`, from upstream's `retained_minimiser_comparison_and_two_moves`. -/
private theorem exists_isRestrictionComparison_of_eq [ConnectedSpace G.carrier]
    (hr : G.IsLogRadius r) {L : ℕ} (hodd : Odd L) (hL : 3 ≤ L) :
    ∃ (m₁ R₂ : ℕ) (Q : ComparisonConstants), 21 * L ≤ R₂ ∧ Q.a₀ ≤ regAvgSmallConst G r L ∧
      Q.εMax ≤ avgDomainConst N r L ∧
      ∀ ⦃S : Scales⦄ ⦃m₁' : m₁ ≤ S.mT⦄ ⦃R' : ℕ⦄ [NeZero R'] ⦃D' : DomainSeq S m₁ m₁' R'⦄
        ⦃heM₁ : m₁ ≤ S.mT + S.k⦄ (W : D'.Support m₁ heM₁ (R₂ + 1)), D'.FitsBlock L m₁ (R₂ + 1) →
        Q.ϱ ≤ ((R' * S.L ^ m₁ : ℕ) : ℝ) →
      ∀ ⦃e : ℕ⦄ ⦃he : e ≤ S.mT⦄ ⦃R : ℕ⦄ [NeZero R] ⦃D : DomainSeq S e he R⦄
        ⦃W₁ : Finset (Site S.size)⦄ ⦃V₁ : Data G S⦄ ⦃U : SupportField G W₁⦄ ⦃ε : ℝ⦄,
        IsComparisonSetting hG hr D W₁ D' W.sites V₁ U Q ε →
        IsRestrictionComparison hG hr D' W.sites (U.extend 1) Q ε := by
  obtain ⟨m₁, R₁, R₂, aV0, εMax, ε', B₃, ρ, δ, B₆, ϱ, Ctm, -, hm₂, hR₁, hR₂, haV0, haMax, hεMax,
    hε', hB₃, hρ, hδ, hB₆, hCtm, hup⟩ := retained_minimiser_comparison_and_two_moves
      (SeqDom.torus L hodd hL) hG G.isClosed_mats G.isConnected_carrier 0 (le_refl (1 : ℝ))
      (regAvgSmallConst_pos G hr.pos (by omega : 0 < L))
  have hR₂' : 21 * L ≤ R₂ := by
    have h1 : 21 * L ≤ R₁ := hR₁
    have h2 : L * (20 + 5 * R₁) + 6 ≤ R₂ := hR₂
    nlinarith
  refine ⟨m₁, R₂, ⟨aV0, min εMax (avgDomainConst N r L), B₃, ρ, ε', B₆ + 48 * Real.exp (4 * δ), δ,
    Ctm, ϱ, haV0, lt_min hεMax (avgDomainConst_pos hr.pos (by omega : 0 < L)), hB₃, hρ, hε',
    by positivity, hδ, hCtm⟩, hR₂', haMax, min_le_right _ _, ?_⟩
  clear hR₁ hR₂
  intro S m₁' R' _ D' heM₁ W hD' hϱ e he R _ D W₁ V₁ U ε h
  obtain rfl : S.L = L := hD'.L_eq
  have hRR' : R₂ + 1 ≤ R' := by simpa using hD'.le_reblock_R
  have hU : U ∈ regularFields D W₁ hG aV0 := h.isCritical.1.1
  have hRM' : 2 * S.L ≤ R' * S.L ^ m₁ :=
    (by omega : 2 * S.L ≤ R').trans (Nat.le_mul_of_pos_right _ (pow_pos S.L_pos _))
  have hM : 2 ≤ (R₂ + 1) * S.L ^ m₁ :=
    (by omega : 2 ≤ R₂ + 1).trans (Nat.le_mul_of_pos_right _ (pow_pos S.L_pos _))
  have hdom : U.extend 1 ∈ layerAvgDomain hr D' univ :=
    D'.mem_layerAvgDomain_univ_of_plaqDev_le hr hRM'
      (fun _ _ hy hxy ↦ W.mem_of_dinf_le_two_mul hM hy hxy) haV0.le haMax
      fun j hj x ν ρ hx ↦ plaqDev_extend_le_of_mem_regularFields D hG haV0.le hU 1 hj
        (hx.trans (inter_subset_inter h.subset (h.Ω_subset j)))
  have hdata : RetainedGauge.layerData D'.toSeqDom ((U.extend 1).toConfig.cast D'.size_eq_N0) =
      (Data.averages hr (U.extend 1)).toLayer D' :=
    (congrArg _ (GField.toConfig_cast _ _)).symm.trans (D'.layerData_eq_toLayer_averages hr hdom)
  have hreg := (W.isRegularData_iff hr (by omega) hRM'
    (h.le_εMax.trans (min_le_right _ _))).1 h.isRegularData
  have hval : supportedConfigValue D'.toSeqDom
      (Site.cast D.size_eq_N0 '' (W₁ : Set (Site S.size)))
      (U.toSupported D.toSeqDom D.size_eq_N0) = (U.extend 1).toConfig.cast D'.size_eq_N0 :=
    SupportField.supportedConfigValue_toSupported D.toSeqDom D.size_eq_N0 U
  have hgrid : ∃ C ⊆ Lattices.Lat (ellT D'.toSeqDom.L D'.toSeqDom.mT)
      (WalkLocal.sM D'.toSeqDom 0),
      S.toTorus W.sites = ⋃ x ∈ C, cell (WalkLocal.sM D'.toSeqDom 0) x := by
    have hsM : WalkLocal.sM D'.toSeqDom 0 = sp S.L S.k m₁ := by
      have := natCast_pow_mul_sp S.L S.k m₁ 0
      rwa [add_zero] at this
    rw [hsM]
    exact Scales.exists_toTorus_eq_biUnion_cell heM₁ W.isUnion
  have key := hup D.toSeqDom D'.toSeqDom rfl rfl rfl rfl rfl ((Nat.le_succ _).trans hRR')
    hD'.ten_mul_lt hϱ (Site.cast D.size_eq_N0 '' (W₁ : Set (Site S.size))) (S.toTorus W.sites)
    (W.retainedSupportWideCollar (Nat.lt_succ_self R₂))
    (DomainSeq.supportCollar_iff.2 h.mem_of_dinf_le) h.two_mul_L_le hgrid
    (U.toSupported D.toSeqDom D.size_eq_N0)
    ((supportedRegularField_toSupported_iff hG _ U haV0.le).2 hU) h.isCritical.2
  replace key := key (fun j x hx ↦ ?_) (fun x hx ↦ ?_) ε h.nonneg
    (h.le_εMax.trans (min_le_left _ _)) ?_
  · obtain ⟨Ω, Z, U₀, hΩ, F, F₀, -, -, hcomp, htwo, ⟨r', hr', hmove⟩, horb⟩ := key
    exact isRestrictionComparison_of_retainedSupportComparisonAt hG hr hRM'
      (W.supportCollar hM) hdom hval haMax h.nonneg hr' rfl hcomp htwo hmove horb
  · exact Scales.toTorus_mono (h.Ω_subset j) hx
  · replace hx := (D'.ef_preimage_toTorus W.sites).subset hx
    exact Set.image_mono (Finset.coe_subset.2 h.subset) hx
  · rw [D'.ef_preimage_toTorus]
    rw [← hdata] at hreg
    exact (congrArg (fun U' ↦ SupportedRegularData D'.toSeqDom _
      (RetainedGauge.layerData D'.toSeqDom U') ε) hval).mpr hreg

/-- **The comparison does not read the block size**: the conclusions for a reblocked sequence are
those for the sequence (Core, the first remark after `thm:minimiser`). -/
theorem IsRestrictionComparison.of_reblock {hr : G.IsLogRadius r} [NeZero R] {m : ℕ} {hm : m ≤ e}
    {W : Finset (Site S.size)} {V : GField G S.size} {Q : ComparisonConstants} {ε : ℝ}
    (h : IsRestrictionComparison hG hr (D.reblock m hm) W V Q ε) :
    IsRestrictionComparison hG hr D W V Q ε := by
  obtain ⟨hmin, hreg, Ω, φ, w, h⟩ := h
  exact ⟨hmin, hreg, Ω, φ, w,
    IsSupportedComparisonOn.of_retainedBaseReblock (S := D.toSeqDom) (hm := hm)
      (hC := WalkLocal.retained_base_cells hm) h⟩

/-- **`prop:comparison` holds at the block size `M₁ = L^{m₁}` and the width `R₂`** (Core,
`prop:comparison`, with `lem:two-moves-comparison`): there are numbers `Q` such that on every
support `W` for `M₁` and `R₂` of every sequence `D'` which fits them (`HoldsOnSupportsAt`), with
`R'M' ≥ ϱ`, in every setting of the proposition (`IsComparisonSetting`: a sequence `D` with
`Ω'_j ⊆ Ω_j`, a set `W₁ ⊇ W` with the collar `2 a₁`, and a field `U` on `W₁`, critical for `D` in
the class `𝔘_{W₁}(a₀)`, whose averages are regular data on `W` with a constant `ε ≤ ε_max`),
`U|_W` is a minimal configuration of `D'` for these averages, lies in `𝔘_W(B₃ε)`, and has the
moves `(𝓗', w)` to the minimal configurations of the data `e^{iB}V'₀`, `‖B‖_∞ ≤ ρ`
(`IsRestrictionComparison`).

The field `U` is continued by `1` off `W₁`; the blocks read by the averages at the layers of `D'`
lie in `W`, except those of the bonds of the order `0`.  The property is inherited by larger `m₁`,
`R₂` (`HasRestrictionComparison.mono`), and holds for some (`exists_hasRestrictionComparison`). -/
def HasRestrictionComparison (hr : G.IsLogRadius r) (L m₁ R₂ : ℕ) : Prop :=
  ∃ Q : ComparisonConstants, Q.a₀ ≤ regAvgSmallConst G r L ∧ Q.εMax ≤ avgDomainConst N r L ∧
    HoldsOnSupportsAt L m₁ R₂ fun {S e' _ R' _} D' W ↦ Q.ϱ ≤ ((R' * S.L ^ e' : ℕ) : ℝ) →
      ∀ ⦃e : ℕ⦄ ⦃he : e ≤ S.mT⦄ ⦃R : ℕ⦄ [NeZero R] ⦃D : DomainSeq S e he R⦄
        ⦃W₁ : Finset (Site S.size)⦄ ⦃V₁ : Data G S⦄ ⦃U : SupportField G W₁⦄ ⦃ε : ℝ⦄,
        IsComparisonSetting hG hr D W₁ D' W V₁ U Q ε →
        IsRestrictionComparison hG hr D' W (U.extend 1) Q ε

variable {hG} in
/-- **`prop:comparison` for larger numbers** (the first remark after `thm:minimiser`;
`HoldsOnSupportsAt.mono`). -/
theorem HasRestrictionComparison.mono {hr : G.IsLogRadius r} {L m₁ m₁' R₂ R₂' : ℕ}
    (h : HasRestrictionComparison hG hr L m₁ R₂) (hm : m₁ ≤ m₁') (hR : R₂ ≤ R₂') :
    HasRestrictionComparison hG hr L m₁' R₂' :=
  let ⟨Q, ha₀, hε, h⟩ := h
  ⟨Q, ha₀, hε, h.mono (fun _ _ h ↦ h) hm hR⟩

/-- **Comparison of two minimisers** (Core, `prop:comparison`, with `lem:two-moves-comparison`):
for `L` odd, `L ≥ 3`, the proposition holds at a block size `M₁ = L^{m₁}` and a width `R₂`, with
numbers which depend on `L` and `G` only (`HasRestrictionComparison`). -/
theorem exists_hasRestrictionComparison [ConnectedSpace G.carrier] (hr : G.IsLogRadius r) {L : ℕ}
    (hodd : Odd L) (hL : 3 ≤ L) : ∃ m₁ R₂ : ℕ, HasRestrictionComparison hG hr L m₁ R₂ := by
  obtain ⟨m₁, R₂, Q, -, ha₀, hε, h⟩ := exists_isRestrictionComparison_of_eq hG hr hodd hL
  refine ⟨m₁, R₂ + 1, Q, ha₀, hε, fun S e' he' R' _ D' hD' heM₁ W hϱ e he R _ D W₁ V₁ U ε hX ↦ ?_⟩
  exact .of_reblock hG (hm := hD'.eM₁_le) (h (W.reblock hD'.eM₁_le) hD'.reblock
    (by rwa [DomainSeq.reblock_mul_pow S hD'.eM₁_le])
    ⟨hX.1, hX.2, hX.3, hX.4, hX.5, hX.6, hX.7, hX.8⟩)

end WilsonLoop

end CoreLean
