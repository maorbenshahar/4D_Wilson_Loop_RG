module

public import CoreLean.WilsonLoop.Core.BackgroundGauge
public import CoreLean.WilsonLoop.Core.LocalisedFieldSize
public import CoreLean.WilsonLoop.Core.MovedFormDecay
public import CoreLean.WilsonLoop.Core.SupportBackgroundReblock
public import CoreLean.WilsonLoop.Core.SupportMovedBase

/-!
# The background field on a support decays away from the data

`thm:background-field`(iv) and `prop:comparison`(ii) of the Core (`Continuum Limit
Drafts/BALABAN_CORE.tex`) for the background field `𝓗(𝔟_B)` on a support, at a continuation of the
minimal configuration: at a site `x` of the layer `j` the field and its derivatives are bounded, in
the unit `a_j`, by `C ∑_{c'} e^{-δ d(y(x), c'_-)} ‖B(c')‖`.  The bound `eq:background-bounds` with
the supremum of `B` over all bonds does not suffice where `B` is small only on some layers
(`lem:layer-representative`).

## Main definitions

* `CoreLean.WilsonLoop.DomainSeq.HasBackgroundDecay`: every Landau family of the support has the
  bound, on a polydisc.
* `CoreLean.WilsonLoop.HasSupportFieldDecay`: the bound for the numbers and the bases of
  `HasSupportMovedMinimiser`.

* `HasBackgroundDifferenceDecay` and `HasSupportFieldDifferenceDecay` compare two moves
  at the same base, as required by `lem:stage-frame` (c).

## Main statements

* `CoreLean.WilsonLoop.DomainSeq.HasBackgroundDecay.of_isSupportLandauChart`: the bound at every
  continuation, from the decay of the moved form at the continuation by `1`.
* `CoreLean.WilsonLoop.DomainSeq.HasBackgroundDecay.comparisonFieldSize_backgroundForm_le`: the
  bound of `D.backgroundForm` by the weighted supremum `Σ_B(y)` of the rows ("the field in the
  layers" in the proof of `lem:layer-representative`).

## References

* Core, `thm:background-field`(ii), (iv), `prop:comparison`(ii), `eq:comparison`,
  `lem:support-moved-minimiser`, `lem:layer-representative`, `eq:weighted-data`.
-/

@[expose] public section

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.RetainedVariational

open Lattices SequenceIndex WalkLocal BlockFormDirichlet.LayerBump

/-- **The moment of `eq:comparison` seen from two points** (Core, `eq:comparison`): if the points
are at a weighted distance of at most `t`, the moments differ by a factor of at most `e^{δt}`. -/
theorem retainedComparisonMoment_le_exp_mul {N : ℕ} (S : SeqDom) {δ t : ℝ} (hδ : 0 ≤ δ)
    (s : Finset (LBond S)) (b : LBond S → Matrix (Fin N) (Fin N) ℂ) {y y' : Bp S}
    (h : S.dF y.val y'.val ≤ t) :
    retainedComparisonMoment S δ s b y' ≤
      Real.exp (δ * t) * retainedComparisonMoment S δ s b y := by
  rw [retainedComparisonMoment, retainedComparisonMoment, Finset.mul_sum]
  refine Finset.sum_le_sum fun c _ ↦ ?_
  rw [← mul_assoc, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (norm_nonneg _)
  nlinarith [S.dF_triangle y.val y'.val (initialFine S c)]

end CoreLean.RetainedVariational

namespace CoreLean.WilsonLoop

open RetainedVariational SequenceIndex PairConcrete WalkLocal WalkFamilies

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

namespace DomainSeq

variable {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R]

/-- **The background field on the support `W` decays away from the data** (Core,
`thm:background-field`(iv), `prop:comparison`(ii)) at the data `V₀` and the field `U₀`: every Landau
family on the polydisc `‖B‖_∞ ≤ ρ` with the constant `B₆`, so also the background field, has the
bound `HasRowDecay` with the rate `δ` and the constant `C`. -/
def HasBackgroundDecay (D : DomainSeq S e he R) (hG : G.LieInput) (W : Finset (Site S.size))
    (V₀ : Data G S) (U₀ : GField G S.size) (ρ B₆ δ C : ℝ) : Prop :=
  ∀ φ, IsLandauFamilyOn D.toSeqDom hG (S.toTorus W) (V₀.toLayer D)
    (U₀.toConfig.cast D.size_eq_N0) ρ B₆ φ →
      HasRowDecay G (U₀.toConfig.cast D.size_eq_N0) δ C ρ φ

/-- The two-endpoint estimate of Core `thm:background-field`(iv), `lem:stage-frame` (c),
for every Landau family at a given continuation on the full support. -/
def HasBackgroundDifferenceDecay (D : DomainSeq S e he R) (hG : G.LieInput)
    (W : Finset (Site S.size))
    (V₀ : Data G S) (U₀ : GField G S.size) (ρ B₆ δ C : ℝ) : Prop :=
  ∀ φ, IsLandauFamilyOn D.toSeqDom hG (S.toTorus W) (V₀.toLayer D)
    (U₀.toConfig.cast D.size_eq_N0) ρ B₆ φ →
      HasRowDifferenceDecay G (U₀.toConfig.cast D.size_eq_N0) δ C ρ φ

variable {D : DomainSeq S e he R} {hG : G.LieInput} {W : Finset (Site S.size)} {V₀ : Data G S}
  {U : GField G S.size} {ρ B₆ δ C : ℝ}

namespace HasBackgroundDecay

/-- The bound holds with a smaller rate and a larger constant. -/
theorem mono (h : D.HasBackgroundDecay hG W V₀ U ρ B₆ δ C) {δ' C' : ℝ} (hδ : δ' ≤ δ)
    (hC : C ≤ C') (hC' : 0 ≤ C') : D.HasBackgroundDecay hG W V₀ U ρ B₆ δ' C' := fun φ hφ B hB x ↦
  (h φ hφ B hB x).trans (mul_le_mul hC (antitone_retainedComparisonMoment D.toSeqDom Finset.univ B
    (blockPoint x) hδ) (retainedComparisonMoment_nonneg ..) hC')

/-- The bound does not depend on the block size (Core, `def:sequence`). -/
theorem of_reblock {e' : ℕ} {he' : e' ≤ e}
    (h : (D.reblock e' he').HasBackgroundDecay hG W V₀ U ρ B₆ δ C) :
    D.HasBackgroundDecay hG W V₀ U ρ B₆ δ C := fun φ hφ ↦
  h φ ((isLandauFamilyOn_retainedBaseReblock_iff he' (retained_base_cells he')).2 hφ)

/-- **The field in the layers** (Core, `lem:layer-representative`, the bounds of `𝐒 = 𝓗(𝔟_B)`):
where the rows have the weighted supremum `Σ_B(y) ≤ β` at the point `y` of the block of `x`, the
left side of `eq:comparison` for the background field at `x` is at most `8 C c₁(½, δ/2) β`. -/
theorem comparisonFieldSize_backgroundForm_le (h : D.HasBackgroundDecay hG W V₀ U ρ B₆ δ C)
    {a₀v : ℝ} (hb : D.IsSupportBackgroundBase hG W a₀v V₀ U ρ B₆) (hδ : 0 < δ) (hC : 0 ≤ C)
    (hRM : S.L ≤ R * S.L ^ e) (hr1 : summationR1 S.L (1 / 2) (δ / 2) ≤ ((R * S.L ^ e : ℕ) : ℝ))
    {B : LBond D.toSeqDom → Mat} (hB : B ∈ rowPolydiscC G (LBond D.toSeqDom) ρ) {x : Site S.size}
    {β : ℝ} (hβ : 0 ≤ β) (hx : D.RowGrowthLE B (δ / 2) β (SmallFieldBlocks.bc D.toDomSeq x)) :
    comparisonFieldSize U (D.backgroundForm hG W V₀ U ρ B₆ B)
      (S.spacing (D.toDomSeq.sc x)) x ≤ 8 * C * summationC1 S.L (1 / 2) (δ / 2) * β := by
  rw [backgroundForm, D.comparisonFieldSize_cast]
  exact (h _ hb.isLandauFamilyOn_supportBackgroundField B hB _).trans
    ((mul_le_mul_of_nonneg_left
      (retainedComparisonMoment_le_of_rowGrowthLE hδ hRM hr1 hβ hx) hC).trans_eq (by ring))

end HasBackgroundDecay

/-- The family at any continuation equals the moved form at the base of the support
chart throughout the common polydisc (Core `lem:continuation-independence`). -/
theorem eqOn_movedForm {V : GField G S.size}
    (hV : ∀ b ∈ bondsIn W, V b.1 b.2 = U b.1 b.2) {Ω : Set (Tor (Lattices.ellT S.L S.mT))} {hΩ}
    {F F₀} {r' a C a₅ : ℝ}
    (h : IsSupportLandauChart D.toSeqDom hG (S.toTorus W) Ω hΩ (V₀.toLayer D)
      (V.toConfig.cast D.size_eq_N0) F F₀ r' a C a₅)
    (hρ : ρ < r') (hB₆ : 50 * C ≤ B₆) (hs : (50 * B₆ + 2 * C) * ρ ≤ a₅)
    {φ} (hφ : IsLandauFamilyOn D.toSeqDom hG (S.toTorus W) (V₀.toLayer D)
      (U.toConfig.cast D.size_eq_N0) ρ B₆ φ) :
    EqOn φ (retainedSupportMovedForm (S := D.toSeqDom) hG (D.toSeqDom.ef ⁻¹' S.toTorus W)
      Ω hΩ (V.toConfig.cast D.size_eq_N0) (V₀.toLayer D) F F₀)
      (rowPolydiscC G (LBond D.toSeqDom) ρ) := by
  have hB₀ : 0 ≤ B₆ := (mul_nonneg (by norm_num) h.nonneg).trans hB₆
  have hU (i) (x) (hx : x ∈ SequenceOperators.bondsOf (D.toSeqDom.ef ⁻¹' S.toTorus W) i) :
      U.toConfig.cast D.size_eq_N0 i x = V.toConfig.cast D.size_eq_N0 i x := by
    obtain ⟨x, rfl⟩ : ∃ y : Site S.size, y.cast D.size_eq_N0 = x :=
      ⟨x.cast D.size_eq_N0.symm, by simp⟩
    rw [D.ef_preimage_toTorus, SequenceOperators.cast_mem_bondsOf_image_cast] at hx
    rw [Config.cast_apply_cast, Config.cast_apply_cast]
    exact congrArg Subtype.val (hV (i, x) (mem_bondsIn.2 hx)).symm
  have hUG : LatticeKappa.IsGField G (U.toConfig.cast D.size_eq_N0) := fun i x ↦ by
    rw [← GField.toConfig_cast]
    exact Subtype.prop _
  -- the family is the moved form
  have hf : IsLandauFamilyOn D.toSeqDom hG (S.toTorus W) (V₀.toLayer D)
      (U.toConfig.cast D.size_eq_N0) ρ B₆ _ :=
    (h.isLandauFamilyOn hU hUG hρ).mono le_rfl (fun B _ A hA ↦ ⟨hA.1, hA.2, hA.3.trans
      (mul_le_mul_of_nonneg_right hB₆ (norm_nonneg B))⟩) fun _ _ _ hA ↦ hA
  exact hφ.eqOn hG hf (h.isLandauUniqueOn hU hρ hB₀ hs)

omit [NeZero N] in
/-- Transport an estimate for a single form (possibly a difference) to another
continuation of the base in `lem:support-moved-minimiser`. -/
private theorem siteFieldSize_le_of_eqOn_bondsIn {V : GField G S.size}
    (hV : ∀ b ∈ bondsIn W, V b.1 b.2 = U b.1 b.2)
    (hW : D.HasCollar W) (hRM : 3 * S.L ≤ R * S.L ^ e) (hδ : 0 ≤ δ) {C₁ : ℝ} (hC₁ : 0 ≤ C₁)
    {A : Form1 N (SequenceAverages.N0 D.toSeqDom)} {B : LBond D.toSeqDom → Mat}
    (hd : ∀ x, siteFieldSize (V.toConfig.cast D.size_eq_N0) A x ≤
      C₁ * retainedComparisonMoment D.toSeqDom δ Finset.univ B (blockPoint x)) (x) :
    siteFieldSize (U.toConfig.cast D.size_eq_N0) A x ≤
      51 * (Real.exp (δ * 8) * C₁) *
        retainedComparisonMoment D.toSeqDom δ Finset.univ B (blockPoint x) := by
  obtain ⟨x, rfl⟩ : ∃ y : Site S.size, y.cast D.size_eq_N0 = x :=
    ⟨x.cast D.size_eq_N0.symm, by simp⟩
  rw [← D.comparisonFieldSize_cast, mul_assoc]
  have hd' (y : Site S.size) := D.comparisonFieldSize_cast V _ y ▸
    hd (y.cast D.size_eq_N0)
  have hm := retainedComparisonMoment_nonneg D.toSeqDom δ Finset.univ B
    (blockPoint (x.cast D.size_eq_N0))
  refine comparisonFieldSize_le_of_eqOn_bondsIn hW hV ((hd' x).trans ?_) fun hx y hxy hy ↦ ?_
  · rw [mul_assoc]
    exact le_mul_of_one_le_left (by positivity) (Real.one_le_exp (by positivity))
  · have h₁ := hd' y
    rw [hy] at h₁
    refine h₁.trans ((mul_le_mul_of_nonneg_left (retainedComparisonMoment_le_exp_mul D.toSeqDom hδ
      Finset.univ B (y := blockPoint (x.cast D.size_eq_N0)) (t := 8) ?_) hC₁).trans_eq (by ring))
    have h₂ := D.siteDist_bc_le_of_sc_eq_zero hRM hx hy hxy
    rwa [siteDist, ← D.bc_toSeqDom_cast, ← D.bc_toSeqDom_cast] at h₂

/-- **The decay at a continuation** (Core, `lem:support-moved-minimiser`): let `V` and `U` be equal
on the bonds of the support.  The decay of the moved form of a chart at `V` gives the decay of the
background field at `U`, with the constant `51 e^{8δ} C₁`. -/
theorem HasBackgroundDecay.of_isSupportLandauChart {V : GField G S.size}
    (hV : ∀ b ∈ bondsIn W, V b.1 b.2 = U b.1 b.2) {Ω : Set (Tor (Lattices.ellT S.L S.mT))} {hΩ}
    {F F₀} {r' a C a₅ C₁ : ℝ}
    (h : IsSupportLandauChart D.toSeqDom hG (S.toTorus W) Ω hΩ (V₀.toLayer D)
      (V.toConfig.cast D.size_eq_N0) F F₀ r' a C a₅)
    (hd : HasRowDecay G (V.toConfig.cast D.size_eq_N0) δ C₁ r'
      (retainedSupportMovedForm (S := D.toSeqDom) hG (D.toSeqDom.ef ⁻¹' S.toTorus W) Ω hΩ
        (V.toConfig.cast D.size_eq_N0) (V₀.toLayer D) F F₀))
    (hW : D.HasCollar W) (hRM : 3 * S.L ≤ R * S.L ^ e) (hδ : 0 ≤ δ) (hC₁ : 0 ≤ C₁)
    (hρ : ρ < r') (hB₆ : 50 * C ≤ B₆) (hs : (50 * B₆ + 2 * C) * ρ ≤ a₅) :
    D.HasBackgroundDecay hG W V₀ U ρ B₆ δ (51 * (Real.exp (δ * 8) * C₁)) := by
  intro φ hφ B hB
  rw [eqOn_movedForm hV h hρ hB₆ hs hφ hB]
  exact siteFieldSize_le_of_eqOn_bondsIn hV hW hRM hδ hC₁ (hd B (rowPolydiscC_mono hρ.le hB))

namespace HasBackgroundDifferenceDecay

/-- Comparison with the zero rows recovers `prop:comparison`(ii). -/
theorem hasBackgroundDecay (h : D.HasBackgroundDifferenceDecay hG W V₀ U ρ B₆ δ C) :
    D.HasBackgroundDecay hG W V₀ U ρ B₆ δ C :=
  fun φ hf ↦ (h φ hf).hasRowDecay hf.map_zero

/-- The bound holds with a smaller rate and a larger constant. -/
theorem mono (h : D.HasBackgroundDifferenceDecay hG W V₀ U ρ B₆ δ C) {δ' C' : ℝ} (hδ : δ' ≤ δ)
    (hC : C ≤ C') (hC' : 0 ≤ C') : D.HasBackgroundDifferenceDecay hG W V₀ U ρ B₆ δ' C' :=
  fun φ hφ B hB P hP x ↦
    (h φ hφ B hB P hP x).trans (mul_le_mul hC
      (antitone_retainedComparisonMoment D.toSeqDom Finset.univ (B - P) (blockPoint x) hδ)
      (retainedComparisonMoment_nonneg ..) hC')

/-- The bound does not depend on the block size (Core, `def:sequence`). -/
theorem of_reblock {e' : ℕ} {he' : e' ≤ e}
    (h : (D.reblock e' he').HasBackgroundDifferenceDecay hG W V₀ U ρ B₆ δ C) :
    D.HasBackgroundDifferenceDecay hG W V₀ U ρ B₆ δ C := fun φ hφ ↦
  h φ ((isLandauFamilyOn_retainedBaseReblock_iff he' (retained_base_cells he')).2 hφ)

/-- Both endpoints in Core `lem:stage-frame` (c) use the same continuation. Transport
the estimate once for their difference, preserving its dependence on the changed rows. -/
theorem of_isSupportLandauChart {V : GField G S.size}
    (hV : ∀ b ∈ bondsIn W, V b.1 b.2 = U b.1 b.2) {Ω : Set (Tor (Lattices.ellT S.L S.mT))} {hΩ}
    {F F₀} {r' a C a₅ C₁ : ℝ}
    (h : IsSupportLandauChart D.toSeqDom hG (S.toTorus W) Ω hΩ (V₀.toLayer D)
      (V.toConfig.cast D.size_eq_N0) F F₀ r' a C a₅)
    (hd : HasRowDifferenceDecay G (V.toConfig.cast D.size_eq_N0) δ C₁ r'
      (retainedSupportMovedForm (S := D.toSeqDom) hG (D.toSeqDom.ef ⁻¹' S.toTorus W) Ω hΩ
        (V.toConfig.cast D.size_eq_N0) (V₀.toLayer D) F F₀))
    (hW : D.HasCollar W) (hRM : 3 * S.L ≤ R * S.L ^ e) (hδ : 0 ≤ δ) (hC₁ : 0 ≤ C₁)
    (hρ : ρ < r') (hB₆ : 50 * C ≤ B₆) (hs : (50 * B₆ + 2 * C) * ρ ≤ a₅) :
    D.HasBackgroundDifferenceDecay hG W V₀ U ρ B₆ δ (51 * (Real.exp (δ * 8) * C₁)) := by
  intro φ hφ B hB P hP
  have he := eqOn_movedForm hV h hρ hB₆ hs hφ
  rw [he hB, he hP]
  exact siteFieldSize_le_of_eqOn_bondsIn hV hW hRM hδ hC₁
    (hd B (rowPolydiscC_mono hρ.le hB) P (rowPolydiscC_mono hρ.le hP))

end HasBackgroundDifferenceDecay

end DomainSeq

omit [NeZero N] in
/-- **The configuration `U` on a support, continued by `1`**, for upstream's sequences and as a
field on our lattice. -/
theorem supportedConfigValue_restrictSupport_cast {n : ℕ} [NeZero n] {S' : Lattices.SeqDom}
    {h : n = SequenceAverages.N0 S'} {X : Finset (Site n)}
    {W' : Set (Site (SequenceAverages.N0 S'))} (hW' : W' = Site.cast h '' (X : Set (Site n)))
    (U : GField G n) : supportedConfigValue S' W' (restrictSupport S' W' (U.toConfig.cast h)) =
      ((SupportField.restrict X U).extend 1).toConfig.cast h := by
  funext i x
  obtain ⟨x, rfl⟩ : ∃ y : Site n, y.cast h = x := ⟨x.cast h.symm, by simp⟩
  rw [supportedConfigValue_apply_cast hW', Config.cast_apply_cast]
  by_cases hb : (i, x) ∈ bondsIn X
  · rw [dite_eq_left hb, GField.toConfig_apply, SupportField.extend_of_mem _ _ hb]
    simp [SupportField.restrict, restrictSupport]
  · rw [dite_eq_right hb, GField.toConfig_apply, SupportField.extend_of_notMem _ _ hb]
    rfl

variable [CompactSpace G.carrier] {r : ℝ} {L : ℕ}

/-- **The decay of the background field on the supports** (Core, `thm:background-field`(iv),
`prop:comparison`(ii), `lem:support-moved-minimiser`), for the numbers and at the bases of
`HasSupportMovedMinimiser`: at every continuation of a minimal configuration of data regular with
`ε`, `C'_d ε ≤ a^v_1`, the background field on the polydisc of radius `C_d ε` satisfies the bound
with the rate `δ₂` and the constant `C`. -/
def HasSupportFieldDecay (K : MinimiserConstants G r L) (hr : G.IsLogRadius r) (hG : G.LieInput)
    (Kd : BackgroundFieldNumbers) (C : ℝ) : Prop :=
  HoldsOnSupportsAt L K.eM₁ K.R₂ fun {S} {e} {_} {R} _ D W ↦
    L * K.R₂ * K.M₁ ≤ S.L ^ e → 27 ≤ R →
    ∀ (V₀ : Data G S) (U₀ : SupportField G W) (ε : ℝ),
      0 ≤ ε → Kd.Cd' * ε ≤ K.a₁v → IsRegularData hr D W V₀ ε →
      IsMinimal hr D W hG K.a₀v V₀ U₀ →
      ∀ U : GField G S.size, SupportField.restrict W U = U₀ →
        D.HasBackgroundDecay hG W V₀ U (Kd.Cd * ε) Kd.B₆ Kd.δ₂ C

/-- Core `thm:background-field`(iv) integrated between any two moves on a support,
at the numbers and bases of `lem:support-moved-minimiser`. -/
def HasSupportFieldDifferenceDecay (K : MinimiserConstants G r L) (hr : G.IsLogRadius r)
    (hG : G.LieInput)
    (Kd : BackgroundFieldNumbers) (C : ℝ) : Prop :=
  HoldsOnSupportsAt L K.eM₁ K.R₂ fun {S} {e} {_} {R} _ D W ↦
    L * K.R₂ * K.M₁ ≤ S.L ^ e → 27 ≤ R →
    ∀ (V₀ : Data G S) (U₀ : SupportField G W) (ε : ℝ),
      0 ≤ ε → Kd.Cd' * ε ≤ K.a₁v → IsRegularData hr D W V₀ ε →
      IsMinimal hr D W hG K.a₀v V₀ U₀ →
      ∀ U : GField G S.size, SupportField.restrict W U = U₀ →
        D.HasBackgroundDifferenceDecay hG W V₀ U (Kd.Cd * ε) Kd.B₆ Kd.δ₂ C

end CoreLean.WilsonLoop
