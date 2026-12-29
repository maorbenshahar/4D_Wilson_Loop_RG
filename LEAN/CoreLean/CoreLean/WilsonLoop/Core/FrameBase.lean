module

public import CoreLean.WilsonLoop.Core.ReferenceBases
public import CoreLean.WilsonLoop.Core.StageFrameBase

/-!
# A base of a setting as a base of a finer setting

Core `lem:frame-base` reads the configuration `W = e^{ia₀𝐒}U` of a link, which is a base of a
setting, in a second setting on a smaller domain `Y♭`, whose sequence, units and spacings are
smaller, with the same reference field `U`.  This file has the relation of the two settings, the
part (i) of the lemma, and the second statement of its part (iii).

## Main definitions

* `LocalisedSetting.IsNested` allows the common hole of Core `lem:stage-frame` (a).
* `LocalisedSetting.IsFiner`: the hypotheses of `lem:frame-base` on the two sequences.
* `LocalisedSetting.IsBaseBoundAt`: the three conditions of `eq:base` at one site, each with a
  constant of its own, and with the unit and the spacing of a second site.

## Main statements

* `DomainSeq.isFiner_localisedSetting`: the relation holds for sequences localised to domains (the
  first remark after the lemma).
* `LocalisedSetting.IsFiner.isBaseBoundAt`: **`lem:frame-base`(i) at a site**: the constants
  `τ₁`, `τ₂`, `τ₃` improve to `(a♭/a)τ₁`, `(b♭/b)³τ₂` and `(a♭/a)(b♭/b)^{1+β_b}τ₃`.
* `IsBaseRep.of_isFiner`, `IsBase.of_isFiner`: a base of the first setting is a base of the second
  one over the restriction of the reference field.
* `LocalisedSetting.IsFiner.isBaseRep`: the same with the largest of three constants.
* `LocalisedSetting.IsCollarFlow.exists_isBaseBoundAt`: the configuration of `lem:collar-flow`
  satisfies the three conditions.
* `MinimiserConstants.IsMinimalOrbit.restrict_eq_axialMinimiser_of_isFiner`:
  **`lem:frame-base`(iii), the second statement**: if the reference field is the minimal
  configuration of the first setting for its averages, it is that of the second one.
* `MinimiserConstants.IsMinimalOrbit.isReferenceCentre_averages`: a field which is minimal in a
  setting for its averages is the centre there.
* `MinimiserConstants.IsMinimalOrbit.isReferenceCentre_of_isFiner`: hence it is the centre of the
  second setting.

## Implementation notes

* **The hypotheses on the sequences.**  The property (b) of a setting, `Ω'_i ⊆ Ω_i`, compares the
  two sequences of one setting.  It gives neither `Ω♭'_i ⊆ Ω'_i` nor `a♭ ≤ a`, so both are fields of
  `IsFiner`.  The third inequality of the Core, `b♭ ≤ b`, follows from the first
  (`IsFiner.spacing_le`).
* The two settings carry the block sizes, the separations, the supports and, for refinements, the
  predicate `LocalisedSetting.IsRefinement`, as in `lem:collar-flow`.  The part (i) uses none of
  them.
* The fields are configurations of the torus which are read on the bonds of the sets `X` of the
  settings, so that the restriction to `Y♭^∼` is the same configuration.

## References

* Core `lem:frame-base`(i), (iii), `eq:base`, `lem:collar-flow`, `prop:comparison`(i),
  `lem:two-minimisers`(i).
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open SupportField Blocks Transports LatticePaths RetainedVariational SequenceIndex

variable {N : ℕ}

/-! ### Two settings -/

namespace LocalisedSetting

variable {S : Scales} {e₁ e₁' e₂ e₂' R₁ R₁' R₂ R₂' : ℕ} {he₁ : e₁ ≤ S.mT} {he₁' : e₁' ≤ S.mT}
  {he₂ : e₂ ≤ S.mT} {he₂' : e₂' ≤ S.mT} {𝔖₂ : LocalisedSetting he₂ R₂ he₂' R₂'}
  {𝔖 : LocalisedSetting he₁ R₁ he₁' R₁'}

/-- **The setting `𝔖₂` is finer than `𝔖`** (Core, the hypotheses of `lem:frame-base` on the two
sequences): `Y♭^∼ ⊆ Y'`, `Ω♭'_i ⊆ Ω'_i` for all `i`, and `a♭(x) ≤ a(x)` at the sites of `Y♭`.  The
inequality `b♭(x) ≤ b(x)` follows (`IsFiner.spacing_le`). -/
structure IsFiner (𝔖₂ : LocalisedSetting he₂ R₂ he₂' R₂') (𝔖 : LocalisedSetting he₁ R₁ he₁' R₁') :
    Prop where
  /-- `Y♭^∼ ⊆ Y'`. -/
  X_subset : 𝔖₂.X ⊆ 𝔖.Y
  /-- `Ω♭'_i ⊆ Ω'_i`. -/
  Ω_subset : ∀ i, 𝔖₂.D'.Ω i ⊆ 𝔖.D'.Ω i
  /-- `a♭(x) ≤ a(x)`. -/
  unit_le : ∀ x ∈ 𝔖₂.Y, 𝔖₂.D.spacingAt x ≤ 𝔖.D.spacingAt x

namespace IsFiner

/-- `Y♭ ⊆ Y'`. -/
theorem Y_subset (h : 𝔖₂.IsFiner 𝔖) : 𝔖₂.Y ⊆ 𝔖.Y := 𝔖₂.Y_subset_X.trans h.X_subset

/-- `Y♭^∼ ⊆ Y'^∼`. -/
theorem X_subset_X (h : 𝔖₂.IsFiner 𝔖) : 𝔖₂.X ⊆ 𝔖.X := h.X_subset.trans 𝔖.Y_subset_X

/-- Core `lem:frame-base` implies the separate inclusions of `lem:stage-frame` (a). -/
theorem isNested (h : 𝔖₂.IsFiner 𝔖) : 𝔖₂.IsNested 𝔖 :=
  ⟨h.Y_subset, h.X_subset_X, h.Ω_subset, h.unit_le⟩

/-- `b♭(x) ≤ b(x)` (Core `lem:frame-base`, where it is a hypothesis). -/
theorem spacing_le (h : 𝔖₂.IsFiner 𝔖) (x : Site S.size) :
    𝔖₂.D'.spacingAt x ≤ 𝔖.D'.spacingAt x :=
  h.isNested.spacing_le x

/-- The layer of a site in the finer localised sequence is at most that in the other one. -/
theorem sc_le (h : 𝔖₂.IsFiner 𝔖) (x : Site S.size) :
    𝔖₂.D'.toDomSeq.sc x ≤ 𝔖.D'.toDomSeq.sc x :=
  h.isNested.sc_le x

/-- The relation is transitive: `lem:frame-base` can be applied again in a third setting (Core, the
remarks after the lemma). -/
theorem trans {e₃ e₃' R₃ R₃' : ℕ} {he₃ : e₃ ≤ S.mT} {he₃' : e₃' ≤ S.mT}
    {𝔖₃ : LocalisedSetting he₃ R₃ he₃' R₃'} (h : 𝔖₃.IsFiner 𝔖₂) (h' : 𝔖₂.IsFiner 𝔖) :
    𝔖₃.IsFiner 𝔖 where
  X_subset := h.X_subset.trans h'.Y_subset
  Ω_subset i := (h.Ω_subset i).trans (h'.Ω_subset i)
  unit_le x hx := (h.unit_le x hx).trans (h'.unit_le x (h.Y_subset hx))

/-- **Two sequences localised to domains** (Core, the first remark after `lem:frame-base`): the
setting localised to `Y♭` is finer than the one localised to `Y'`, with orders `n♭ ≤ n`, if
`Y♭^∼ ⊆ Y'` and `Ω♭_i ∩ Y♭ ⊆ Ω_i` for `1 ≤ i ≤ n♭`. -/
theorem _root_.CoreLean.WilsonLoop.DomainSeq.isFiner_localisedSetting
    {D : DomainSeq S e₁ he₁ R₁} {D₂ : DomainSeq S e₂ he₂ R₂} {eMc M₁ : ℕ}
    {Y Y₂ : Finset (Site S.size)} {heMc : eMc ≤ S.mT} {h₁ : eMc ≤ e₁} {h₂ : eMc ≤ e₂}
    {hR₁ : 27 ≤ R₁} {hR₂ : 27 ≤ R₂} {n n₂ : ℕ} {hn : n ≤ S.k} {hn₂ : n₂ ≤ S.k}
    {hD : D.Ω (n + 1) = ∅} {hD₂ : D₂.Ω (n₂ + 1) = ∅} {g g₂ : CubeGrid S.size}
    {hg : 2 * S.L ^ n ≤ g.side} {hg₂ : 2 * S.L ^ n₂ ≤ g₂.side} (hnn : n₂ ≤ n)
    (hY : g₂.enlargeSites 1 Y₂ ⊆ Y) (hΩ : ∀ i, 1 ≤ i → i ≤ n₂ → D₂.Ω i ∩ Y₂ ⊆ D.Ω i) :
    (D₂.localisedSetting eMc M₁ Y₂ heMc h₂ hR₂ n₂ hn₂ hD₂ g₂ hg₂).IsFiner
      (D.localisedSetting eMc M₁ Y heMc h₁ hR₁ n hn hD g hg) where
  X_subset := hY
  Ω_subset i := by
    simp only [DomainSeq.localisedSetting_D', DomainSeq.localisedSeq_Ω]
    rcases Nat.lt_or_ge n₂ i with hi | hi
    · rw [minimalΩ_of_lt hi, inter_empty]
      exact empty_subset _
    rw [minimalΩ_of_le hi, minimalΩ_of_le (hi.trans hnn)]
    have hYY : Y₂ ⊆ Y := (g₂.subset_enlargeSites 1 Y₂).trans hY
    refine subset_inter ?_ (inter_subset_right.trans (minimalDomain_mono hYY i))
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · rw [D.Ω_zero]
      exact subset_univ _
    · exact (inter_subset_inter subset_rfl (minimalDomain_subset hi0)).trans (hΩ i hi0 hi)
  unit_le x hx := by
    refine S.spacing_monotone ((D.toDomSeq.mem_iff x _).1 ?_)
    have hx₂ := D₂.toDomSeq.mem_sc x
    rcases Nat.eq_zero_or_pos (D₂.toDomSeq.sc x) with h0 | h0
    · change x ∈ D.toDomSeq.Ω (D₂.toDomSeq.sc x)
      rw [h0, DomainSeq.mem_toDomSeq_Ω, D.Ω_zero]
      exact mem_univ _
    · refine DomainSeq.mem_toDomSeq_Ω _ |>.2 (hΩ _ h0 (not_lt.1 fun hlt ↦ ?_)
        (mem_inter.2 ⟨DomainSeq.mem_toDomSeq_Ω _ |>.1 hx₂, hx⟩))
      have := D₂.Ω_anti hlt (DomainSeq.mem_toDomSeq_Ω _ |>.1 hx₂)
      simp [hD₂] at this

end IsFiner

/-! ### The conditions of a base at a site -/

/-- **The three conditions of `eq:base` at the site `x'`, with the unit and the spacing of `x`**
(Core, `eq:base`, `lem:frame-base`(i)), each with a constant of its own: `N(𝐒; x') ≤ τ₁`,
`b³‖J(W)(x')‖ ≤ τ₂`, and the Hölder condition with `τ₃`. -/
structure IsBaseBoundAt (𝔖 : LocalisedSetting he₁ R₁ he₁' R₁') {G : GaugeGroup N} (hG : G.LieInput)
    (βd : ℝ) (U : Config N S.size) (A : Form1 N S.size) (W : Config N S.size) (x x' : Site S.size)
    (τ₁ τ₂ τ₃ : ℝ) : Prop where
  /-- `N(𝐒; x') ≤ τ₁`. -/
  unitNorm_le : unitNorm U A (𝔖.D.spacingAt x) x' ≤ τ₁
  /-- `b³ ‖J(W)(x')‖ ≤ τ₂`. -/
  current_le : 𝔖.D'.spacingAt x ^ 3 * ‖fun μ ↦ current (S.spacing 0 : ℂ) hG W μ x'‖ ≤ τ₂
  /-- The Hölder condition on the first differences of `𝐒`, at the spacing. -/
  gradIncrement_le : ∀ z ∈ 𝔖.X, ∀ γ, IsShortest x' z γ → d1 x' z ≤ S.L ^ 𝔖.D'.toDomSeq.sc x →
    𝔖.D.spacingAt x * 𝔖.D'.spacingAt x * gradIncrement U A x' z γ ≤
      τ₃ * ((d1 x' z : ℝ) / S.L ^ 𝔖.D'.toDomSeq.sc x) ^ ((1 + βd) / 2)

variable {G : GaugeGroup N} {hG : G.LieInput} {βd : ℝ} {U W : Config N S.size}
  {A : Form1 N S.size}

/-- The conditions weaken with the three constants. -/
theorem IsBaseBoundAt.mono {x x' : Site S.size} {τ₁ τ₂ τ₃ τ₁' τ₂' τ₃' : ℝ}
    (h : 𝔖.IsBaseBoundAt hG βd U A W x x' τ₁ τ₂ τ₃) (h₁ : τ₁ ≤ τ₁') (h₂ : τ₂ ≤ τ₂')
    (h₃ : τ₃ ≤ τ₃') : 𝔖.IsBaseBoundAt hG βd U A W x x' τ₁' τ₂' τ₃' where
  unitNorm_le := h.unitNorm_le.trans h₁
  current_le := h.current_le.trans h₂
  gradIncrement_le z hz γ hγ hd := (h.gradIncrement_le z hz γ hγ hd).trans (by gcongr)

/-- The first and the third condition are those of `lem:collar-flow`(i). -/
theorem IsBaseBoundAt.isFormBoundAt [NeZero R₁'] {x x' : Site S.size} {τ₁ τ₂ τ₃ : ℝ}
    (h : 𝔖.IsBaseBoundAt hG βd U A W x x' τ₁ τ₂ τ₃) :
    𝔖.IsFormBoundAt βd U A x x' (max τ₁ τ₃) :=
  ⟨h.unitNorm_le.trans (le_max_left _ _), fun z hz γ hγ hd ↦
    (h.gradIncrement_le z hz γ hγ hd).trans (by gcongr; exact le_max_right _ _)⟩

/-- **A base with the constant `τ` is a configuration `e^{ia₀𝐒}U` which satisfies the three
conditions at every site of `Y'`** (Core, `eq:base`). -/
theorem _root_.CoreLean.WilsonLoop.isBaseRep_iff {τ : ℝ} : IsBaseRep 𝔖 hG βd τ U A W ↔
    EqOnBondsIn 𝔖.X W (expMul (S.spacing 0 : ℂ) A U) ∧ (∀ b ∈ bondsIn 𝔖.X, A b.1 b.2 ∈ G.lieC) ∧
      ∀ x ∈ 𝔖.Y, 𝔖.IsBaseBoundAt hG βd U A W x x τ τ τ :=
  ⟨fun h ↦ ⟨h.eq, h.form_mem, fun x hx ↦
      ⟨h.unitNorm_le x hx, h.current_le x hx, h.gradIncrement_le x hx⟩⟩,
    fun h ↦ ⟨h.1, h.2.1, fun x hx ↦ (h.2.2 x hx).unitNorm_le, fun x hx ↦ (h.2.2 x hx).current_le,
      fun x hx ↦ (h.2.2 x hx).gradIncrement_le⟩⟩

/-! ### `lem:frame-base`(i) -/

/-- The quotient of two spacings is that of the numbers of sites. -/
private theorem spacing_div_spacing_eq (i j : ℕ) :
    S.spacing i / S.spacing j = (S.L : ℝ) ^ i / (S.L : ℝ) ^ j := by
  rw [S.spacing_div_spacing, zpow_sub₀ (by exact_mod_cast S.L_pos.ne'), zpow_natCast, zpow_natCast]

/-- **The conditions of a base in a nested setting** (Core `lem:frame-base`(i)): if `W = e^{ia₀𝐒}U`
satisfies the conditions of `eq:base` of the first setting at `x'`, with the unit `a` and the
spacing `b` of a site `x ∈ Y♭` and the numbers `τ₁`, `τ₂`, `τ₃`, then it satisfies those of the
second setting with `(a♭/a)τ₁`, `(b♭/b)³τ₂` and `(a♭/a)(b♭/b)^{1+β_b}τ₃`.  For `x' = x` these are
the conditions at `x`; the sites `x'` within the distance `b(x)` of `x` give the second form of the
statement. -/
theorem IsNested.isBaseBoundAt (h : 𝔖₂.IsNested 𝔖) {x x' : Site S.size} (hx : x ∈ 𝔖₂.Y)
    {τ₁ τ₂ τ₃ : ℝ} (hB : 𝔖.IsBaseBoundAt hG βd U A W x x' τ₁ τ₂ τ₃) :
    𝔖₂.IsBaseBoundAt hG βd U A W x x' (𝔖₂.D.spacingAt x / 𝔖.D.spacingAt x * τ₁)
      ((𝔖₂.D'.spacingAt x / 𝔖.D'.spacingAt x) ^ 3 * τ₂)
      (𝔖₂.D.spacingAt x / 𝔖.D.spacingAt x *
        (𝔖₂.D'.spacingAt x / 𝔖.D'.spacingAt x) ^ (1 + (1 + βd) / 2) * τ₃) := by
  have ha := 𝔖.D.spacingAt_pos x
  have hb := 𝔖.D'.spacingAt_pos x
  have ha₂ := 𝔖₂.D.spacingAt_pos x
  have hb₂ := 𝔖₂.D'.spacingAt_pos x
  have hle := h.unit_le x hx
  refine ⟨?_, ?_, fun z hz γ hγ hd ↦ ?_⟩
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left hB.unitNorm_le (by positivity))
    rw [unitNorm, unitNorm, mul_add, ← mul_assoc, div_mul_cancel₀ _ ha.ne']
    refine add_le_add le_rfl ?_
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    calc 𝔖₂.D.spacingAt x ^ 2 = 𝔖₂.D.spacingAt x * 𝔖₂.D.spacingAt x := sq _
      _ ≤ 𝔖₂.D.spacingAt x * 𝔖.D.spacingAt x := by gcongr
      _ = _ := by field_simp
  · refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hB.current_le (by positivity))
    field_simp
  · have hd' := hB.gradIncrement_le z (h.X_subset_X hz) γ hγ
      (hd.trans (Nat.pow_le_pow_right S.L_pos (h.sc_le x)))
    have hL : (0 : ℝ) < S.L := Nat.cast_pos.2 S.L_pos
    set q := 𝔖₂.D'.spacingAt x / 𝔖.D'.spacingAt x with hq
    have hq0 : 0 < q := div_pos hb₂ hb
    have hq' : q = (S.L : ℝ) ^ 𝔖₂.D'.toDomSeq.sc x / (S.L : ℝ) ^ 𝔖.D'.toDomSeq.sc x :=
      spacing_div_spacing_eq _ _
    have e : (d1 x' z : ℝ) / S.L ^ 𝔖.D'.toDomSeq.sc x =
        q * ((d1 x' z : ℝ) / S.L ^ 𝔖₂.D'.toDomSeq.sc x) := by
      rw [hq']
      field_simp
    rw [e, Real.mul_rpow hq0.le (by positivity)] at hd'
    refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left hd'
      (by positivity : 0 ≤ 𝔖₂.D.spacingAt x / 𝔖.D.spacingAt x * q)).trans (le_of_eq ?_))
    · rw [hq]
      field_simp
    · rw [Real.rpow_add hq0, Real.rpow_one]
      ring

/-- The sitewise gains of Core `lem:frame-base` (i) under its original inclusion. -/
theorem IsFiner.isBaseBoundAt (h : 𝔖₂.IsFiner 𝔖) {x x' : Site S.size} (hx : x ∈ 𝔖₂.Y)
    {τ₁ τ₂ τ₃ : ℝ} (hB : 𝔖.IsBaseBoundAt hG βd U A W x x' τ₁ τ₂ τ₃) :
    𝔖₂.IsBaseBoundAt hG βd U A W x x' (𝔖₂.D.spacingAt x / 𝔖.D.spacingAt x * τ₁)
      ((𝔖₂.D'.spacingAt x / 𝔖.D'.spacingAt x) ^ 3 * τ₂)
      (𝔖₂.D.spacingAt x / 𝔖.D.spacingAt x *
        (𝔖₂.D'.spacingAt x / 𝔖.D'.spacingAt x) ^ (1 + (1 + βd) / 2) * τ₃) :=
  h.isNested.isBaseBoundAt hx hB

/-- **The conditions with the same constants**: the three factors of `isBaseBoundAt` are at most
one (Core, the proof of `lem:frame-base`(i)). -/
theorem IsNested.isBaseBoundAt_same (h : 𝔖₂.IsNested 𝔖) (hβ : 0 ≤ 1 + (1 + βd) / 2)
    {x x' : Site S.size} (hx : x ∈ 𝔖₂.Y) {τ₁ τ₂ τ₃ : ℝ} (hτ₃ : 0 ≤ τ₃)
    (hB : 𝔖.IsBaseBoundAt hG βd U A W x x' τ₁ τ₂ τ₃) :
    𝔖₂.IsBaseBoundAt hG βd U A W x x' τ₁ τ₂ τ₃ := by
  have ha := 𝔖.D.spacingAt_pos x
  have hb := 𝔖.D'.spacingAt_pos x
  have ha₂ := 𝔖₂.D.spacingAt_pos x
  have hb₂ := 𝔖₂.D'.spacingAt_pos x
  have hτ₁ : 0 ≤ τ₁ := (unitNorm_nonneg ha.le).trans hB.unitNorm_le
  have hτ₂ : 0 ≤ τ₂ := le_trans (by positivity) hB.current_le
  have h₁ : 𝔖₂.D.spacingAt x / 𝔖.D.spacingAt x ≤ 1 := (div_le_one ha).2 (h.unit_le x hx)
  have h₂ : 𝔖₂.D'.spacingAt x / 𝔖.D'.spacingAt x ≤ 1 := (div_le_one hb).2 (h.spacing_le x)
  have h₃ := Real.rpow_le_one (by positivity) h₂ hβ
  exact (h.isBaseBoundAt hx hB).mono (mul_le_of_le_one_left hτ₁ h₁)
    (mul_le_of_le_one_left hτ₂ (pow_le_one₀ (by positivity) h₂))
    (mul_le_of_le_one_left hτ₃ ((mul_le_of_le_one_left (by positivity) h₁).trans h₃))

/-- Core `lem:frame-base` (i) with unchanged constants for a finer setting. -/
theorem IsFiner.isBaseBoundAt_same (h : 𝔖₂.IsFiner 𝔖) (hβ : 0 ≤ 1 + (1 + βd) / 2)
    {x x' : Site S.size} (hx : x ∈ 𝔖₂.Y) {τ₁ τ₂ τ₃ : ℝ} (hτ₃ : 0 ≤ τ₃)
    (hB : 𝔖.IsBaseBoundAt hG βd U A W x x' τ₁ τ₂ τ₃) :
    𝔖₂.IsBaseBoundAt hG βd U A W x x' τ₁ τ₂ τ₃ :=
  h.isNested.isBaseBoundAt_same hβ hx hτ₃ hB

/-- **`lem:frame-base`(i)** (Core), with numbers `τ₁(x)`, `τ₂(x)`, `τ₃(x)`: a configuration
`W = e^{ia₀𝐒}U` with the three conditions of `eq:base` of the first setting is a base of the second
one with every constant `τ` which bounds the numbers. -/
theorem IsNested.isBaseRep (h : 𝔖₂.IsNested 𝔖) (hβ : 0 ≤ 1 + (1 + βd) / 2)
    (heq : EqOnBondsIn 𝔖.X W (expMul (S.spacing 0 : ℂ) A U))
    (hA : ∀ b ∈ bondsIn 𝔖.X, A b.1 b.2 ∈ G.lieC) {τ₁ τ₂ τ₃ : Site S.size → ℝ} {τ : ℝ}
    (hB : ∀ x ∈ 𝔖₂.Y, 𝔖.IsBaseBoundAt hG βd U A W x x (τ₁ x) (τ₂ x) (τ₃ x))
    (hτ : ∀ x ∈ 𝔖₂.Y, max (τ₁ x) (max (τ₂ x) (τ₃ x)) ≤ τ) : IsBaseRep 𝔖₂ hG βd τ U A W := by
  refine isBaseRep_iff.2 ⟨heq.mono h.X_subset_X, fun b hb ↦ hA b (bondsIn_mono h.X_subset_X hb),
    fun x hx ↦ ?_⟩
  obtain ⟨h₁, h₂₃⟩ := max_le_iff.1 (hτ x hx)
  obtain ⟨h₂, h₃⟩ := max_le_iff.1 h₂₃
  exact h.isBaseBoundAt_same hβ hx ((unitNorm_nonneg (𝔖.D.spacingAt_pos x).le).trans
    ((hB x hx).unitNorm_le.trans h₁)) ((hB x hx).mono h₁ h₂ h₃)

/-- Core `lem:frame-base` (i) with site-dependent bounds for a finer setting. -/
theorem IsFiner.isBaseRep (h : 𝔖₂.IsFiner 𝔖) (hβ : 0 ≤ 1 + (1 + βd) / 2)
    (heq : EqOnBondsIn 𝔖.X W (expMul (S.spacing 0 : ℂ) A U))
    (hA : ∀ b ∈ bondsIn 𝔖.X, A b.1 b.2 ∈ G.lieC) {τ₁ τ₂ τ₃ : Site S.size → ℝ} {τ : ℝ}
    (hB : ∀ x ∈ 𝔖₂.Y, 𝔖.IsBaseBoundAt hG βd U A W x x (τ₁ x) (τ₂ x) (τ₃ x))
    (hτ : ∀ x ∈ 𝔖₂.Y, max (τ₁ x) (max (τ₂ x) (τ₃ x)) ≤ τ) : IsBaseRep 𝔖₂ hG βd τ U A W :=
  h.isNested.isBaseRep hβ heq hA hB hτ

end LocalisedSetting

section Base

variable {S : Scales} {e₁ e₁' e₂ e₂' R₁ R₁' R₂ R₂' : ℕ} {he₁ : e₁ ≤ S.mT} {he₁' : e₁' ≤ S.mT}
  {he₂ : e₂ ≤ S.mT} {he₂' : e₂' ≤ S.mT} {𝔖₂ : LocalisedSetting he₂ R₂ he₂' R₂'}
  {𝔖 : LocalisedSetting he₁ R₁ he₁' R₁'} {G : GaugeGroup N} {hG : G.LieInput} {βd τ : ℝ}

/-- **A base of a setting is a base of every nested one, with the same form and constant** (Core
`lem:frame-base`(i)). -/
theorem IsBaseRep.of_isNested {U W : Config N S.size} {A : Form1 N S.size}
    (hB : IsBaseRep 𝔖 hG βd τ U A W) (h : 𝔖₂.IsNested 𝔖) (hβ : 0 ≤ 1 + (1 + βd) / 2) :
    IsBaseRep 𝔖₂ hG βd τ U A W :=
  h.isBaseRep hβ hB.eq hB.form_mem (τ₁ := fun _ ↦ τ) (τ₂ := fun _ ↦ τ) (τ₃ := fun _ ↦ τ)
    (fun x hx ↦ (isBaseRep_iff.1 hB).2.2 x (h.Y_subset hx)) fun _ _ ↦ by simp

/-- A base in a finer setting, under the original inclusion of Core `lem:frame-base`. -/
theorem IsBaseRep.of_isFiner {U W : Config N S.size} {A : Form1 N S.size}
    (hB : IsBaseRep 𝔖 hG βd τ U A W) (h : 𝔖₂.IsFiner 𝔖) (hβ : 0 ≤ 1 + (1 + βd) / 2) :
    IsBaseRep 𝔖₂ hG βd τ U A W :=
  hB.of_isNested h.isNested hβ

/-- **The restriction of a base to a finer setting** is a base over the restriction of the
reference field (Core `lem:frame-base`(i)). -/
theorem IsBase.of_isFiner {U : SupportField G 𝔖.X} {W : Config N S.size}
    (hB : IsBase 𝔖 hG βd τ U W) (h : 𝔖₂.IsFiner 𝔖) (hβ : 0 ≤ 1 + (1 + βd) / 2) :
    IsBase 𝔖₂ hG βd τ (SupportField.restrict 𝔖₂.X (U.extend 1)) W :=
  let ⟨A, hA⟩ := hB
  ⟨A, (hA.of_isFiner h hβ).congr
    (eqOnBondsIn_toConfig_extend_restrict 𝔖₂.X (U.extend 1) 1).symm (.refl _ _)⟩

end Base

/-! ### The configuration of a link -/

section Flow

variable [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {hG : G.LieInput}
  {S : Scales} {e₁ e₁' R₁ R₁' : ℕ} [NeZero R₁'] {he₁ : e₁ ≤ S.mT} {he₁' : e₁' ≤ S.mT}
  {𝔖 : LocalisedSetting he₁ R₁ he₁' R₁'} {ν : FlowNumbers} {Cfl cg t τ₀ s : ℝ} {Cβ : ℝ → ℝ}
  {U : SupportField G 𝔖.X} {Z : MinimiserCentre G S} {I : FlowArgument N S} {y : Form1 N S.size}
  {g : Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}

omit [CompactSpace G.carrier] in
/-- **The configuration `e^{ia₀𝔶}W₀ = e^{ia₀𝐒}U` of `lem:collar-flow` is a base** (Core
`lem:collar-flow`(i), the hypothesis of `lem:frame-base` on `W`), for `s ≥ n_𝒜 + e_E`: with the
constants `(1 + C_fl s)τ₀ + C_fl s` for the first and the third condition and `C_fl (t + τ₀ + s)`
for the second.  The first condition of the given base is asked at the sites of `Y'^+`, as
`def:chain-base`(iii) does (`hplus`; MathePhysics#84). -/
theorem LocalisedSetting.IsCollarFlow.exists_isBaseBoundAt
    (h : 𝔖.IsCollarFlow hG ν Cfl cg Cβ U Z t τ₀ I y g)
    (hplus : ∀ x ∈ 𝔖.plusSites,
      unitNorm (U.extend 1).toConfig I.form (𝔖.D.spacingAt x) x ≤ τ₀)
    (hs : ∀ x ∈ 𝔖.Y, 𝔖.weightedUnitNorm ν.rate (U.extend 1).toConfig I.move x +
      𝔖.dataNorm ν.rate I.exponent x ≤ s) :
    ∃ A : Form1 N S.size, (∀ b ∈ bondsIn 𝔖.X, A b.1 b.2 ∈ G.lieC) ∧
      EqOnBondsIn 𝔖.X (expMul (S.spacing 0 : ℂ) y I.config)
        (expMul (S.spacing 0 : ℂ) A (U.extend 1).toConfig) ∧
      ∀ x ∈ 𝔖.Y, 𝔖.IsBaseBoundAt hG ν.βd (U.extend 1).toConfig A
        (expMul (S.spacing 0 : ℂ) y I.config) x x ((1 + Cfl * s) * τ₀ + Cfl * s)
        (Cfl * (t + τ₀ + s)) ((1 + Cfl * s) * τ₀ + Cfl * s) := by
  obtain ⟨A, hA, he, hb, -⟩ := h.exists_form
  exact ⟨A, hA, he, fun x hx ↦ ⟨(hb s hs x hx).1,
    h.current_le s hs τ₀ le_rfl hplus x hx, (hb s hs x hx).2⟩⟩

end Flow

/-! ### `lem:frame-base`(iii): the minimal configuration of the second setting -/

section Minimiser

variable [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} {hr : G.IsLogRadius r}
  {hG : G.LieInput} {S : Scales} {e₁ e₁' e₂ e₂' R₁ R₁' R₂ R₂' : ℕ} [NeZero R₁'] [NeZero R₂']
  {he₁ : e₁ ≤ S.mT} {he₁' : e₁' ≤ S.mT} {he₂ : e₂ ≤ S.mT} {he₂' : e₂' ≤ S.mT}
  {𝔖₂ : LocalisedSetting he₂ R₂ he₂' R₂'} {𝔖 : LocalisedSetting he₁ R₁ he₁' R₁'} {t : ℝ}
  {U : GField G S.size}

omit [NeZero R₁'] in
/-- **The averages of a reference field are regular in every finer setting** (Core
`lem:two-minimisers`(i), the proof of `lem:frame-base`), with the constant `2L²t`, for a sequence
`D'` whose domains lie in those of the localised sequence and a set `Y ⊆ X` with its collar. -/
theorem IsReferenceField.isRegularData_averages
    (hU : IsReferenceField 𝔖 hG t (SupportField.restrict 𝔖.X U)) (ht : 0 ≤ t)
    (hc : (S.L : ℝ) ^ 2 * t ≤ regAvgSmallConst G r S.L) {e R : ℕ} {he : e ≤ S.mT}
    [NeZero R] {D' : DomainSeq S e he R} (hRM : 2 * S.L ≤ R * S.L ^ e)
    (hΩ : ∀ j, D'.Ω j ⊆ 𝔖.D'.Ω j) {Y : Finset (Site S.size)} (hYX : Y ⊆ 𝔖.X)
    (hY : D'.HasCollar Y) :
    IsRegularData hr D' Y (Data.averages hr U) (2 * ((S.L : ℝ) ^ 2 * t)) :=
  (DomainSeq.HasSmallPlaquettesOn.of_restrict_mem_regularFields ht
    hU.mem_regularFields).isRegularData_averages hr hRM
    (fun j ↦ (hΩ j).trans (𝔖.Ω_subset j)) hYX hY ht hc

/-- **The minimal configuration of the finer setting** (Core `lem:frame-base`(iii), the second
statement; `prop:comparison`(i)): if a reference field `U` is on `Y'` the minimal configuration
`eq:localised-minimiser` of the first setting, that for its averages in the axial gauge, it is on
`Y♭` that of the second one. -/
theorem LocalisedSetting.IsFiner.restrict_eq_axialMinimiser_averages (h : 𝔖₂.IsFiner 𝔖)
    {𝔱 : TransportRule G S} {a₀v a₁v B₃ : ℝ}
    (H : 𝔖.D'.MinimiserUniquenessHyp hr 𝔖.Y hG a₀v a₁v B₃) (hY : 𝔖.D'.HasCollar 𝔖.Y)
    (H₂ : 𝔖₂.D'.MinimiserUniquenessHyp hr 𝔖₂.Y hG a₀v a₁v B₃) (hY₂ : 𝔖₂.D'.HasCollar 𝔖₂.Y)
    (hU : IsReferenceField 𝔖 hG t (restrict 𝔖.X U)) (ht : 0 ≤ t)
    (hc : (S.L : ℝ) ^ 2 * t ≤ regAvgSmallConst G r S.L) (ha : 2 * ((S.L : ℝ) ^ 2 * t) ≤ a₁v)
    (hmin : restrict 𝔖.Y U =
      axialMinimiser hr 𝔖.D' 𝔖.Y hG 𝔱 a₀v a₁v (Data.averages hr U)) :
    restrict 𝔖₂.Y U = axialMinimiser hr 𝔖₂.D' 𝔖₂.Y hG 𝔱 a₀v a₁v (Data.averages hr U) :=
  H.restrict_eq_axialMinimiser_averages hY H₂ hY₂ h.Y_subset h.Ω_subset
    ((hU.isRegularData_averages ht hc H.two_mul_L_le (fun _ ↦ subset_rfl) 𝔖.Y_subset_X hY).mono ha)
    hmin ((hU.isRegularData_averages ht hc H₂.two_mul_L_le h.Ω_subset
      (h.Y_subset.trans 𝔖.Y_subset_X) hY₂).mono ha)

namespace MinimiserConstants

variable {L : ℕ} {K : MinimiserConstants G r L}

/-- The hypotheses of `thm:minimiser` hold for the localised sequence of a setting on its support,
for a block size `L^{e'} ≥ R₂M₁`. -/
theorem IsMinimalOrbit.minimiserHyp_setting (hK : K.IsMinimalOrbit hr hG) (hL : S.L = L)
    (hMc : K.R₂ * K.M₁ ≤ L ^ e₁') (hsupp : ∃ heM₁, 𝔖.IsSupport K.eM₁ heM₁ K.R₂) :
    𝔖.D'.MinimiserHyp hr 𝔖.Y hG K.a₀v K.a₁v K.B₃ := by
  obtain ⟨heM₁, W, hW⟩ := hsupp
  rw [← hW]
  exact hK.minimiserHyp (K.fits_of_mul_le_pow hL hMc le_rfl (NeZero.pos R₁') 𝔖.D') W

/-- **`lem:frame-base`(iii), the second statement** (Core), at the numbers of `thm:minimiser`: for
two settings on supports, with block sizes `≥ R₂M₁` and the second one finer, a reference field with
a small constant `t` which is the minimal configuration of the first setting for its averages is
that of the second one. -/
theorem IsMinimalOrbit.restrict_eq_axialMinimiser_of_isFiner (hK : K.IsMinimalOrbit hr hG)
    (hL : S.L = L) (hMc : K.R₂ * K.M₁ ≤ L ^ e₁') (hMc₂ : K.R₂ * K.M₁ ≤ L ^ e₂')
    (hsupp : ∃ heM₁, 𝔖.IsSupport K.eM₁ heM₁ K.R₂) (hsupp₂ : ∃ heM₁, 𝔖₂.IsSupport K.eM₁ heM₁ K.R₂)
    (h : 𝔖₂.IsFiner 𝔖) {𝔱 : TransportRule G S} (hU : IsReferenceField 𝔖 hG t (restrict 𝔖.X U))
    (ht : 0 ≤ t) (hc : (L : ℝ) ^ 2 * t ≤ regAvgSmallConst G r L)
    (ha : 2 * ((L : ℝ) ^ 2 * t) ≤ K.a₁v)
    (hmin : restrict 𝔖.Y U =
      axialMinimiser hr 𝔖.D' 𝔖.Y hG 𝔱 K.a₀v K.a₁v (Data.averages hr U)) :
    restrict 𝔖₂.Y U =
      axialMinimiser hr 𝔖₂.D' 𝔖₂.Y hG 𝔱 K.a₀v K.a₁v (Data.averages hr U) := by
  have H := hK.minimiserHyp_setting hL hMc hsupp
  have H₂ := hK.minimiserHyp_setting hL hMc₂ hsupp₂
  subst hL
  exact h.restrict_eq_axialMinimiser_averages H.toMinimiserUniquenessHyp H.hasCollar
    H₂.toMinimiserUniquenessHyp H₂.hasCollar hU ht hc ha hmin

/-- **A field which is minimal in a setting for its averages is the centre there** (Core, before
`eq:localised-minimiser`, with `thm:background-field` on the support `Y'`): if the averages of `U`
are regular on `Y'` with a constant `ε`, `C'_d ε ≤ a^v_1`, and `U` is there their minimal
configuration in the axial gauge, they form with `U` the centre of the reference field `U`, on the
polydisc of the radius `C_d ε`. -/
theorem IsMinimalOrbit.isReferenceCentre_averages (hK : K.IsMinimalOrbit hr hG)
    {Kd : BackgroundFieldNumbers} (hS : HasSupportMovedMinimiser K hr hG Kd) (hL : S.L = L)
    (hMc : L * K.R₂ * K.M₁ ≤ L ^ e₁') (hR : 27 ≤ R₁')
    (hsupp : ∃ heM₁, 𝔖.IsSupport K.eM₁ heM₁ K.R₂) {ε : ℝ} (hε : 0 ≤ ε)
    (hCd' : Kd.Cd' * ε ≤ K.a₁v) {ν : FlowNumbers} (hν₀ : ν.a₀v = K.a₀v) (hν₁ : ν.a₁v = K.a₁v)
    (hνr : ν.radius ≤ Kd.Cd * ε) (hνb : ν.bound = Kd.B₆)
    (hreg : IsRegularData hr 𝔖.D' 𝔖.Y (Data.averages hr U) ε)
    (hmin : restrict 𝔖.Y U = axialMinimiser hr 𝔖.D' 𝔖.Y hG (TransportRule.mean S hr hG) K.a₀v K.a₁v
      (Data.averages hr U)) :
    𝔖.IsReferenceCentre hr hG ν (restrict 𝔖.X U)
      ⟨Data.averages hr U, U, Kd.Cd * ε, Kd.B₆⟩ := by
  have hMc' : K.R₂ * K.M₁ ≤ L ^ e₁' :=
    (Nat.le_mul_of_pos_left _ K.L_pos).trans (by rwa [← mul_assoc])
  have H := hK.minimiserHyp_setting hL hMc' hsupp
  have hfit := K.fits_of_mul_le_pow hL hMc' le_rfl (NeZero.pos R₁') 𝔖.D'
  subst hL
  refine LocalisedSetting.isReferenceCentre_averages ?_ H.containsLayerBlocks hνr hνb.symm
  rw [hν₀, hν₁]
  obtain ⟨heM₁, W, hW⟩ := hsupp
  rw [← hW] at hreg hmin ⊢
  exact hS.isRegularCentre hK hfit hMc hR W hε hCd' hreg hmin rfl rfl

/-- **A reference field which is minimal in the first setting is the centre of the second one**
(Core `lem:frame-base`(iii), with `thm:background-field` on the support `Y♭`): its averages with the
field itself are a centre `U_{Y♭}(𝖵_U)`, on the polydisc of the radius `C_d ε` for the constant
`ε ≥ 2L²t`. -/
theorem IsMinimalOrbit.isReferenceCentre_of_isFiner (hK : K.IsMinimalOrbit hr hG)
    {Kd : BackgroundFieldNumbers} (hS : HasSupportMovedMinimiser K hr hG Kd) (hL : S.L = L)
    (hMc : K.R₂ * K.M₁ ≤ L ^ e₁') (hMc₂ : L * K.R₂ * K.M₁ ≤ L ^ e₂') (hR₂ : 27 ≤ R₂')
    (hsupp : ∃ heM₁, 𝔖.IsSupport K.eM₁ heM₁ K.R₂) (hsupp₂ : ∃ heM₁, 𝔖₂.IsSupport K.eM₁ heM₁ K.R₂)
    (h : 𝔖₂.IsFiner 𝔖) (hU : IsReferenceField 𝔖 hG t (restrict 𝔖.X U)) (ht : 0 ≤ t)
    (hc : (L : ℝ) ^ 2 * t ≤ regAvgSmallConst G r L) {ε : ℝ} (hε : 2 * ((L : ℝ) ^ 2 * t) ≤ ε)
    (hCd' : Kd.Cd' * ε ≤ K.a₁v) {ν : FlowNumbers} (hν₀ : ν.a₀v = K.a₀v) (hν₁ : ν.a₁v = K.a₁v)
    (hνr : ν.radius ≤ Kd.Cd * ε) (hνb : ν.bound = Kd.B₆)
    (hmin : restrict 𝔖.Y U = axialMinimiser hr 𝔖.D' 𝔖.Y hG (TransportRule.mean S hr hG) K.a₀v K.a₁v
      (Data.averages hr U)) :
    𝔖₂.IsReferenceCentre hr hG ν (restrict 𝔖₂.X U)
      ⟨Data.averages hr U, U, Kd.Cd * ε, Kd.B₆⟩ := by
  have hL0 : 0 < L := K.L_pos
  have hMc₂' : K.R₂ * K.M₁ ≤ L ^ e₂' :=
    (Nat.le_mul_of_pos_left _ hL0).trans (by rwa [← mul_assoc])
  have hε₀ : 0 ≤ ε := le_trans (by positivity) hε
  have hεa := Kd.le_of_Cd'_mul_le hε₀ hCd'
  have H₂ := hK.minimiserHyp_setting hL hMc₂' hsupp₂
  have hmin₂ := hK.restrict_eq_axialMinimiser_of_isFiner hL hMc hMc₂' hsupp hsupp₂ h hU ht hc
    (hε.trans hεa) hmin
  subst hL
  exact hK.isReferenceCentre_averages hS rfl hMc₂ hR₂ hsupp₂ hε₀ hCd' hν₀ hν₁ hνr hνb
    ((hU.isRegularData_averages (hr := hr) ht hc H₂.two_mul_L_le h.Ω_subset
      (h.Y_subset.trans 𝔖.Y_subset_X) H₂.hasCollar).mono hε) hmin₂

end MinimiserConstants

end Minimiser

end CoreLean.WilsonLoop
