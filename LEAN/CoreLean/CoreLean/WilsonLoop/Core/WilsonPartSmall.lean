module

public import CoreLean.WilsonLoop.Core.BoxPairNear
public import CoreLean.WilsonLoop.Core.LocalPartSmall
public import CoreLean.WilsonLoop.Core.WilsonPartUpperBound
public import CoreLean.WilsonLoop.Core.WilsonTailAtRealPair
public import CoreLean.WilsonLoop.Core.WilsonTailComplexBound

/-!
# The Wilson part at a real pair for small couplings — `prop:lumped-real`

## Main statements

* `eventually_exists_re_wilsonPart_le` bounds the Wilson part at a move of the averages with the
  hypotheses of `lem:wilson-tail` for a small discrepancy `b` and plaquette bound `t`.
* `eventually_exists_re_wilsonPart_le_of_isLayerPairOver` supplies these hypotheses at a real pair
  from the centres, the explicit layer bounds and the conditions on the data of the body.

## Implementation notes

The count in `ω_T` uses the layers of the label localised to the body.  Its bound has the same
factor `N(MR_{h+1})⁴` as the last summand of `η_W`.  The four errors `η_W(5ε), 3ω', ω₅, ω_T` can
therefore be absorbed into any `η > 0`.  The two coupling terms stay in the conclusion.

We use the radius `rc = ε = B₀ ε_n` at the centres.  The larger radius `√ĝ_n` of
`lem:wilson-configurations` bounds the size of this move, but would be too large as the argument
of `η_W`.  As in the local estimate, `0 ≤ q₁` is used in the limit of `η_W`.  We fix a bound
`Bβ` on the decrements of `g⁻²` before choosing `γ₀`, to ensure `ĝ_k ≤ exp (-9β)` in the inner
part of `lem:wilson-tail`.

## References

Core, `prop:lumped-real` (the proof, "The local part"), `lem:wilson-tail`,
`lem:component-hypotheses`(ii), `prop:wilson-terms`, `def:admissible`.
-/

@[expose] public section

open Filter Finset
open scoped Topology

noncomputable section

namespace CoreLean.WilsonLoop

open Label

/-- **The error `ω_T` against the fourth term of `η_W`** (Core, `lem:wilson-tail`,
`prop:wilson-terms`). The constant is uniform for discrepancies `0 ≤ b ≤ b₀`. -/
theorem Label.IsSmallOld.wilsonTailBound_le_wilsonTermsBound {N : ℕ} {G : GaugeGroup N}
    [CompactSpace G.carrier] {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
    {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : ℓ.IsSmallOld P.toOperationParams X)
    (hL : 28 ≤ C.L) (𝔟 : BoundaryParams C G) {A b b₀ ε : ℝ} (hA : 0 ≤ A) (hb : 0 ≤ b)
    (hb₀ : b ≤ b₀) (hε : 0 ≤ ε) (δ g : ℝ) :
    A * ((g ^ 2)⁻¹ * ℓ.wilsonCount P.toOperationParams X
        (ℓ.labelSeqOn 𝔟 (ℓ.bodyDomain X 0)).toDomSeq.sc +
      P.depth * (g ^ 2)⁻¹ * (C.L * C.M * C.R (P.oldOrder n + 1) : ℝ) ^ 4) *
      (P.aStar + b) ^ 2 * Real.exp (-(δ * C.M * C.R n / 8)) ≤
    wilsonTermsBound C P n
      (A * (3 * 100 ^ 4 + 1) * C.L ^ 4 * (P.aStar + b₀) ^ 2 / P.aStar) (δ / 8) g ε := by
  have ha := P.aStar_pos
  have hcount := hX.wilsonCount_bodyDomain_le hL 𝔟
  refine le_trans ?_ (mul_exp_le_wilsonTermsBound (by positivity) hε (δ / 8) g)
  calc _ ≤ A * ((g ^ 2)⁻¹ * (3 * P.depth *
          (100 * (C.L * C.M * C.R (P.oldOrder n + 1)) : ℝ) ^ 4) +
        P.depth * (g ^ 2)⁻¹ * (C.L * C.M * C.R (P.oldOrder n + 1) : ℝ) ^ 4) *
        (P.aStar + b₀) ^ 2 * Real.exp (-(δ * C.M * C.R n / 8)) := by gcongr
    _ = _ := by
      rw [show δ * C.M * C.R n / 8 = δ / 8 * (C.M * C.R n) by ring]
      field_simp

/-- **The smallness conditions for a move of size `B₀ ε_n`** (Core, `lem:component-hypotheses`,
`lem:label-data-complex`). For fixed `M`, the box, the data and the move are small uniformly in
the order. The last two conditions on the pair compare its layer bounds with this radius. -/
theorem AdmissibleConstants.exists_isWilsonMoveSmall_and_labelDataSize_le
    (a : AdmissibleConstants) {L : ℕ} (hL : 1 < L) (M : ℕ) {c₁₀ c Kc C₂₄ δ B₀ : ℝ}
    (h₁₀ : 0 < c₁₀) (hc : 0 < c) (hKc : 1 ≤ Kc) (hC₂₄ : 0 ≤ C₂₄) (hδ : 0 < δ)
    (hB₀ : 0 < B₀) (aStar : ℝ) :
    ∃ γ₀ > (0 : ℝ), ∀ ⦃S : ParameterSystem⦄ ⦃ĝ : ℕ → ℝ⦄, S.IsAdmissible a ĝ → S.L = L → S.M = M →
      ĝ S.k ≤ γ₀ → ∀ P : ROperationParams, P.aStar = aStar → ∀ n ≤ S.k,
      P.oldOrder n < n → P.depth = S.depth a ĝ n → (∀ i ≤ n, P.δ' i = a.opThreshold ĝ i) →
      labelDataSize S.toCubeSystem P n δ (B₀ * S.ε n) ≤ c ∧
      ∀ {Cτ α τ : ℝ}, 0 ≤ α → 2 * ((S.L : ℝ) ^ 2 * α) ≤ B₀ * S.ε n →
        0 ≤ τ → Cτ * τ ≤ B₀ * S.ε n →
        IsWilsonMoveSmall S.toCubeSystem n P.toOperationParams c₁₀ c Kc C₂₄ Cτ
          (B₀ * S.ε n) (B₀ * S.ε n) α τ := by
  obtain ⟨γ₁, hγ₁, Hd⟩ := a.exists_labelDataSize_le hL M hδ hc aStar B₀
  -- Use the form bound with factor one to compare the two radii.
  obtain ⟨γ₂, hγ₂, Hm⟩ := a.exists_isWilsonPartMoveSmall hL M h₁₀ hc hKc hC₂₄ hδ le_rfl
    0 1 0 0 (B₀ * a.A₀) a.p₀
  refine ⟨min γ₁ γ₂, lt_min hγ₁ hγ₂, ?_⟩
  intro S ĝ hS hSL hSM hg P hPa n hn hold hd hδ'
  obtain ⟨hg₁, hg₂⟩ := le_min_iff.1 hg
  refine ⟨(Hd hS hSL hSM hg₁ P hPa n hn hold hd hδ').2, ?_⟩
  intro Cτ α τ hα hαε hτ hτε
  have he := mul_pos hB₀ (S.ε_pos n hn)
  have hm := Hm hS hSL hSM hg₂ P.toOperationParams n hn hd le_rfl le_rfl le_rfl
    (by simp [couplingThreshold]) he.le (by
      rw [hS.ε_eq n hn]
      exact le_of_eq (by unfold couplingThreshold; ring))
  have hle := hm.form_le
  rw [one_mul] at hle
  exact {
    rc_pos := he
    rc_le := le_rfl
    pow_mul_le := le_trans (by gcongr) hm.pow_mul_le
    pow_mul_R_le := le_trans (by gcongr) hm.pow_mul_R_le
    box_le := le_trans (by gcongr) hm.box_le
    labelMoveSize_le := (labelMoveSize_mono (zero_le_one.trans hKc) le_rfl hC₂₄ he.le hle).trans
      hm.labelMoveSize_le
    plaq_nonneg := hα
    plaq_le := hαε
    form_nonneg := hτ
    form_le := hτε }

/-- **The four errors in the Wilson part have sum at most `η`** (Core, `prop:lumped-real`,
`lem:wilson-tail`). The two coupling terms are kept separate, as in the Core. -/
theorem AdmissibleConstants.exists_wilsonPartErrors_le (a : AdmissibleConstants) {L : ℕ}
    (hq : 0 ≤ a.q₁) (hL : 1 < L) (M : ℕ) {C₀ c Co Cω δ₁ A A' δ₂ aStar B₀ η : ℝ}
    (hC₀ : 0 ≤ C₀) (hc : 0 < c) (hCo : 0 ≤ Co) (hCω : 0 ≤ Cω) (hδ₁ : 0 < δ₁)
    (hA : 0 ≤ A) (hA' : 0 ≤ A') (hδ₂ : 0 < δ₂) (ha : 0 < aStar) (hB₀ : 0 ≤ B₀)
    (hη : 0 < η) (b₀ : ℝ) :
    ∃ γ₀ > (0 : ℝ), ∀ ⦃S : ParameterSystem⦄ ⦃ĝ : ℕ → ℝ⦄, S.IsAdmissible a ĝ → S.L = L → S.M = M →
      ĝ S.k ≤ γ₀ → ∀ {P : ROperationParams}, P.aStar = aStar →
      ∀ {n : ℕ} {ℓ : Label S.toCubeSystem n} {X : Finset (S.pi n ℓ.ord_le).Idx},
      ℓ.IsSmallOld P.toOperationParams X → P.depth = S.depth a ĝ n →
      P.δ' n = a.opThreshold ĝ n → 28 ≤ S.L →
      ∀ {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] (𝔟 : BoundaryParams S.toCubeSystem G)
        {b : ℝ}, 0 ≤ b → b ≤ b₀ →
      wilsonTermsBound S.toCubeSystem P n C₀ c (S.coupling n) (5 * (B₀ * S.ε n)) +
        3 * oldRegionActionBound S.toCubeSystem P n Co Cω δ₁ (S.coupling n) +
        A * (S.coupling n ^ 2)⁻¹ * (S.L * S.M * S.R n) ^ 4 * P.aStar ^ 2 *
          Real.exp (-(δ₂ * S.M * S.R n / 8)) +
        A' * ((S.coupling n ^ 2)⁻¹ * ℓ.wilsonCount P.toOperationParams X
            (ℓ.labelSeqOn 𝔟 (ℓ.bodyDomain X 0)).toDomSeq.sc +
          P.depth * (S.coupling n ^ 2)⁻¹ * (S.L * S.M * S.R (P.oldOrder n + 1) : ℝ) ^ 4) *
          (P.aStar + b) ^ 2 * Real.exp (-(δ₂ * S.M * S.R n / 8)) ≤ η := by
  have hη' : 0 < η / 6 := by positivity
  have hδ : 0 < δ₂ / 8 := by positivity
  obtain ⟨γ₁, hγ₁, H₁⟩ := a.exists_wilsonTermsBound_le hq hL M hC₀ hc
    (by positivity : 0 ≤ 5 * B₀) hη' aStar
  obtain ⟨γ₂, hγ₂, H₂⟩ := a.exists_wilsonTermsBound_le hq hL M
    (by positivity : 0 ≤ Co * Cω * (L : ℝ) ^ 4 * aStar) hδ₁ hB₀ hη' aStar
  obtain ⟨γ₃, hγ₃, H₃⟩ := a.exists_wilsonTermsBound_le hq hL M
    (by positivity : 0 ≤ A * (L : ℝ) ^ 4 * aStar) hδ hB₀ hη' aStar
  obtain ⟨γ₄, hγ₄, H₄⟩ := a.exists_wilsonTermsBound_le hq hL M
    (by positivity : 0 ≤ A' * (3 * 100 ^ 4 + 1) * (L : ℝ) ^ 4 * (aStar + b₀) ^ 2 / aStar)
    hδ hB₀ hη' aStar
  refine ⟨min γ₁ (min γ₂ (min γ₃ γ₄)), by positivity, ?_⟩
  intro S ĝ hS hSL hSM hg P hPa n ℓ X hX hd hδ' hL28 N G _ 𝔟 b hb hb₀
  subst hSL hSM hPa
  simp only [le_min_iff] at hg
  obtain ⟨hg₁, hg₂, hg₃, hg₄⟩ := hg
  have hn := ℓ.ord_le
  have hold := hX.oldOrder_lt
  have he := mul_nonneg hB₀ (S.ε_pos n hn).le
  have e₁ := H₁ hS rfl rfl hg₁ P rfl n hn hold hd hδ'
  rw [mul_assoc 5] at e₁
  have e₂ := (oldRegionActionBound_le_wilsonTermsBound hold hn hCo hCω hδ₁.le he
    (S.coupling n)).trans (H₂ hS rfl rfl hg₂ P rfl n hn hold hd hδ')
  have e₃ := (outerActionBound_le_wilsonTermsBound hold hn hA he δ₂ (S.coupling n)).trans
    (H₃ hS rfl rfl hg₃ P rfl n hn hold hd hδ')
  have e₄ := (hX.wilsonTailBound_le_wilsonTermsBound hL28 𝔟 hA' hb hb₀ he δ₂ (S.coupling n)).trans
    (H₄ hS rfl rfl hg₄ P rfl n hn hold hd hδ')
  linarith only [e₁, e₂, e₃, e₄]

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] [ConnectedSpace G.carrier]
  {r : ℝ} {L : ℕ}

/-- **The Wilson part at a move of the averages, for small couplings** (Core,
`prop:lumped-real`, the proof, "The local part", and `lem:wilson-tail`). For the numbers of
`thm:minimiser` and `M_c` beyond thresholds there are common numbers for the box and the comparison,
and bounds `a₀, b₀ > 0`. Choose `0 < a_⋆ ≤ a₀`, then the constants of `def:admissible`, `M`, the
plaquette multiplier `B₀`, the upper bound `Bβ` for the decrements and the tolerance `η`.

In every admissible system with small enough last coupling, let the centres be formed at `V`
with plaquettes at most `ε = B₀ ε_n` and at real fields of the sizes of `lem:label-data-real`.
Let the averages of the real pair on the outer bonds be a gauge field moved by at most `ε` from
`V`. For any tail with `b ≤ b₀` and plaquette bound `t`, the Wilson part is at most the negative
old action plus `η` and the two coupling terms with `t' = 2L²B₃a_⋆` and `t`. The theorem
`eventually_exists_re_wilsonPart_le_of_isLayerPairOver` supplies the move and `HasWilsonTailAt`
from the conditions of `lem:component-hypotheses`(ii). -/
theorem eventually_exists_re_wilsonPart_le (hr : G.IsLogRadius r) (hG : G.LieInput)
    (hL28 : 28 ≤ L) :
    ∀ᶠ K in MinimiserConstants.orbitRegime L hr hG, K.IsMinimalOrbit hr hG ∧
    ∃ Kd : BackgroundFieldNumbers, HasSupportMovedMinimiser K hr hG Kd ∧
    ∀ᶠ eMc in atTop, L * K.R₂ * K.M₁ ≤ L ^ eMc ∧
    ∃ (c₉ B₈ c₁₀ C₁₄ : ℝ) (Q : LocalisedBackgroundConstants),
      K.IsFreeDataConstants hr hG eMc c₉ B₈ ∧ K.IsBoxGeneralConstants hr hG eMc c₉ B₈ c₁₀ C₁₄ ∧
      K.TwoMinimisersComparison hr hG eMc Kd Q ∧
    ∃ a₀ b₀ : ℝ, 0 < a₀ ∧ 0 < b₀ ∧ ∀ aStar : ℝ, 0 < aStar → aStar ≤ a₀ →
    ∀ a : AdmissibleConstants, 0 ≤ a.q₁ → ∀ (M : ℕ) (B₀ Bβ η : ℝ), 0 < B₀ → 0 < η →
    ∃ γ₀ > (0 : ℝ), ∀ {S : ParameterSystem} {ĝ : ℕ → ℝ}, S.IsAdmissible a ĝ → S.M = M →
      ĝ S.k ≤ γ₀ → ∀ {hL : 28 ≤ S.L} {𝔫 : StageNumbers S.toCubeSystem G},
      𝔫.MinimiserSetting K hr hG eMc → 𝔫.UsesMeanTransports → 𝔫.g = S.coupling →
    ∀ {n : ℕ} {ℓ : Label S.toCubeSystem n} {P : ROperationParams}
      {𝒳 : Finset (Finset (S.pi n ℓ.ord_le).Idx)} {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳}
      {X : Finset (S.pi n ℓ.ord_le).Idx} {hX : X ∈ 𝒳},
      ℓ.Separated → P.aStar = aStar → P.depth = S.depth a ĝ n →
      (∀ i ≤ n, P.δ' i = a.opThreshold ĝ i) →
    ∀ {R : Finset (S.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)}
      {f : Finset (S.pi n ℓ.ord_le).Idx →
        Label.ComponentFields S.toCubeSystem n P.toOperationParams G}
      {𝒵 : ℓ.BodyCentre P.toOperationParams G 𝔫.cubeTest.hG} {V : GField G (S.cellNum n)},
      h𝒳.IsLabelCentreAt hL 𝔫 R hX 𝒵 f K Kd c₉ B₈ (B₀ * S.ε n) V →
      (h𝒳 X hX).IsRealFields hL 𝔫 (B₀ * S.ε n) V (f X).old (f X).box (𝒵.label X).coord →
    ∀ {U : GField G S.size} {V₁ : GField G (S.cellNum n)},
      (∀ b ∈ S.outerBonds n ℓ.ord_le ((S.pi n ℓ.ord_le).unionSites X)
        (ℓ.treatedBox P.toOperationParams X),
          S.complexAverages U.toConfig n b.1 b.2 = V₁ b.1 b.2) →
      G.IsMoveOn (S.outerBonds n ℓ.ord_le ((S.pi n ℓ.ord_le).unionSites X)
        (ℓ.treatedBox P.toOperationParams X)) V.toConfig (B₀ * S.ε n) V₁.toConfig →
    ∀ {H₁ H₂ H₃ : Form1 N S.size} {b t : ℝ}, b ≤ b₀ →
      h𝒳.HasWilsonTailAt hL 𝔫 R (c₉ * (S.M : ℝ)⁻¹ ^ 10) X 𝒵 U f H₁ H₂ H₃ b t →
    ∀ {β : ℝ} {φ : ℕ → Site S.size → ℝ}, ℓ.AreCutoffs φ → β ≤ Bβ →
      (∀ i, P.oldOrder n ≤ i → i ≤ n →
        |(S.coupling (i - 1) ^ 2)⁻¹ - (S.coupling i ^ 2)⁻¹| ≤ β) →
      (h𝒳.wilsonPart hL 𝔫 R (c₉ * (S.M : ℝ)⁻¹ ^ 10) X φ 𝒵 U.toConfig f H₁ H₂ H₃).re ≤
        -(weightedAction ((ℓ.oldNbhd X (P.oldOrder n) 0 : Set (Site S.size)).indicator
            (invCouplingSq S.coupling φ n))
            ((ℓ.boxHalfMinimiser P X 𝔫 (f X).old).extend
              (f X).old.background).toConfig).re + η +
          3 * (P.depth + 1) * β * ℓ.wilsonCount P.toOperationParams X
            (ℓ.labelSeqOn 𝔫.toBoundaryParams (ℓ.bodyDomain X 0)).toDomSeq.sc *
            ((2 * (L : ℝ) ^ 2 * K.B₃ * P.aStar) ^ 2 + t ^ 2) := by
  obtain ⟨Q', hQ'⟩ := exists_comparesAt_minimiserConstants L hr hG
  filter_upwards [MinimiserConstants.eventually_exists_wilsonTermsNumbers hr hG hL28]
    with K ⟨hK, Kd, hS, Hnum⟩
  obtain ⟨Cs, cs, Co, Cω, eMc₀, -, hcs, hCo, hCω, H⟩ := hS.exists_re_wilsonPart_le hL28 hK (hQ' K)
  refine ⟨hK, Kd, hS, ?_⟩
  filter_upwards [Hnum, eventually_ge_atTop eMc₀]
    with eMc ⟨hMc, c₉, B₈, c₁₀, C₁₄, Q, hc, hb, hQ, hsum⟩ heMc₀
  obtain ⟨c₁₀', c₁₄, C₂₄, hc₁₀', -, hc₁₄, hC₂₄, hbox⟩ := hS.exists_boxPairProperty hL28 hK hMc hc hb
  -- Increasing C_s preserves the rate in the summation condition.
  obtain ⟨b₀, hb₀, Hnum⟩ := K.exists_isWilsonTailNumbers hr (Q.withCs Cs) Kd eMc
    (le_max_right Q.Cs Cs) hcs
  obtain ⟨Kc, a₀, δ, C₀, c, A, A', hKc, ha₀, hδ, hC₀, hc₀, hA, hA', H⟩ :=
    H heMc₀ hMc hc hb hc₁₀' hc₁₄ hC₂₄ hbox (hQ.withCs Cs) hsum
  refine ⟨hMc, c₉, B₈, c₁₀, C₁₄, Q, hc, hb, hQ, min a₀ b₀, b₀, by positivity, hb₀,
    fun aStar ha haa a hq M B₀ Bβ η hB₀ hη ↦ ?_⟩
  obtain ⟨c₁₀'', cX, hc₁₀'', -, -, hcX, H⟩ := H aStar ha (haa.trans (min_le_left _ _))
  have hL₁ : 1 < L := by omega
  obtain ⟨γ₁, hγ₁, Hm⟩ := a.exists_isWilsonMoveSmall_and_labelDataSize_le hL₁ M hc₁₀'' hcX hKc
    (zero_le_one.trans hC₂₄) hδ hB₀ aStar
  obtain ⟨γ₂, hγ₂, He⟩ := a.exists_wilsonPartErrors_le hq hL₁ M hC₀ hc₀ hCo hCω (half_pos Q'.δ₂_pos)
    hA hA' Q.δ₂_pos ha hB₀.le hη b₀
  obtain ⟨γ₃, hγ₃, Hg⟩ :=
    (eventually_mem_nhdsWithin.and (a.eventually_wilsonTail_couplings hL₁ Bβ)).exists
  refine ⟨min γ₁ (min γ₂ γ₃), lt_min hγ₁ (lt_min hγ₂ hγ₃), ?_⟩
  intro S ĝ hSa hSM hg hL 𝔫 h𝔫 h𝔱 h𝔤 n ℓ P 𝒳 h𝒳 X hX hℓ hPa hd hδ' R f 𝒵 V h𝒵 hF U V₁ hU hV₁
    H₁ H₂ H₃ b t hb' htail β φ hφ hβB hβ
  obtain rfl := h𝔫.L_eq
  simp only [le_min_iff] at hg
  have hn := ℓ.ord_le
  have hXs := h𝒳 X hX
  have hε := mul_pos hB₀ (S.ε_pos n hn)
  obtain ⟨hsize, Hm⟩ := Hm hSa rfl hSM hg.1 P hPa n hn hXs.oldOrder_lt hd hδ'
  have hm := Hm (Cτ := 1) le_rfl (by simpa using hε.le) le_rfl (by simpa using hε.le)
  have hnum := Hnum rfl hL h𝔫.R₂_mul_M₁_le h𝔫.cubeTest_M₁_pos h𝔫.eMc_le_eM₂ hb₀.le le_rfl
  have hPa' := hPa.le.trans (haa.trans (min_le_right _ _))
  have hb₁ : 0 ≤ b := by
    obtain ⟨c₁, c₃, c₀, U₀, Uₙ, V₁, V₀, V, h, -⟩ := htail
    exact h.innerData.nonneg
  have he := He hSa rfl hSM hg.2.1 hPa hXs hd (hδ' n le_rfl) hL 𝔫.toBoundaryParams hb₁ hb'
  obtain ⟨hdep, hγ⟩ := Hg hSa hg.2.2 rfl n hn
  have hs := hSa.stepNumbers.of_ref_le (hSa.ref_pos le_rfl) fun i hi ↦ hSa.ref_mono hi le_rfl
  have key := H S.toCubeSystem hL 𝔫 h𝔫 h𝔱 n ℓ P 𝒳 h𝒳 X hX hPa _ _ hm.rc_pos hm.rc_le
    hm.pow_mul_le hm.pow_mul_R_le hm.box_le hsize hm.labelMoveSize_le R f 𝒵 V h𝒵 hF U V₁ hU hV₁
    H₁ H₂ H₃ b t (hnum.mono_aStar P.aStar_pos.le hPa' hb') htail _ _ β φ hℓ hφ hs h𝔤 hβ
    (hd ▸ hdep) (hγ.trans (Real.exp_le_exp.2 (by linarith only [hβB])))
  rw [h𝔤, LocalisedBackgroundConstants.withCs_δ₂] at key
  rw [mul_add]
  linarith only [key, he]

/-- **The Wilson part at a real pair, for small couplings** (Core, `prop:lumped-real`,
`lem:component-hypotheses`(ii)). Let the centres be formed at the gauge field of the base, with
`ε = B₀ ε_n`. For a real pair over this field satisfying the explicit layer bounds of
`def:evaluation-pairs` with `2L²α ≤ ε` and `C_τ τ ≤ ε`, the discrepancy is zero and both coupling
terms have `t = 2L²B₃a_⋆`. The factor `L²` accounts for a corner in the layer below the base point.
Each coupling term costs `3(N+1)β 𝒩_𝖻 t²`, half the bound in the Core at that value of `t`.

The centres and real fields are those of `lem:wilson-configurations` and `lem:label-data-real`.
The remaining conditions on the body are that `c₁` is defined (`prop:membership-operation`) and
its outer data are close to regular data (`IsBodyDataNear`, by `prop:second-configuration` and
`lem:argument-admissible` in the Core). These suffice without assuming `HasWilsonTailAt`. -/
theorem eventually_exists_re_wilsonPart_le_of_isLayerPairOver (hr : G.IsLogRadius r)
    (hG : G.LieInput) (hL28 : 28 ≤ L) :
    ∀ᶠ K in MinimiserConstants.orbitRegime L hr hG, ∃ Kd : BackgroundFieldNumbers,
      HasSupportMovedMinimiser K hr hG Kd ∧ ∀ᶠ eMc in atTop, ∃ c₉ B₈ : ℝ,
        K.IsFreeDataConstants hr hG eMc c₉ B₈ ∧
    ∃ Cτ a₀ : ℝ, 1 ≤ Cτ ∧ 0 < a₀ ∧ ∀ aStar : ℝ, 0 < aStar → aStar ≤ a₀ →
    ∃ c > (0 : ℝ), ∀ a : AdmissibleConstants, 0 ≤ a.q₁ → ∀ (M : ℕ) (B₀ Bβ η : ℝ), 0 < B₀ → 0 < η →
    ∃ γ₀ > (0 : ℝ), ∀ {S : ParameterSystem} {ĝ : ℕ → ℝ}, S.IsAdmissible a ĝ → S.M = M →
      ĝ S.k ≤ γ₀ → ∀ {hL : 28 ≤ S.L} {𝔫 : StageNumbers S.toCubeSystem G},
      𝔫.MinimiserSetting K hr hG eMc → 𝔫.UsesMeanTransports → 𝔫.g = S.coupling →
    ∀ {n : ℕ} {ℓ : Label S.toCubeSystem n} {P : ROperationParams}
      {𝒳 : Finset (Finset (S.pi n ℓ.ord_le).Idx)} {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳}
      {X : Finset (S.pi n ℓ.ord_le).Idx} {hX : X ∈ 𝒳},
      ℓ.Separated → P.aStar = aStar → P.depth = S.depth a ĝ n →
      (∀ i ≤ n, P.δ' i = a.opThreshold ĝ i) →
    ∀ {R : Finset (S.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)}
      {f : Finset (S.pi n ℓ.ord_le).Idx →
        Label.ComponentFields S.toCubeSystem n P.toOperationParams G}
      {𝒵 : ℓ.BodyCentre P.toOperationParams G 𝔫.cubeTest.hG} {U₀ : GField G S.size}
      {εs : ℝ}, 0 ≤ εs → Kd.Cd' * εs ≤ K.a₁v →
      h𝒳.IsWilsonPartCentreAt hL 𝔫 R hX 𝒵 f K Kd c₉ B₈ (B₀ * S.ε n) εs U₀ →
      (h𝒳 X hX).IsRealFields hL 𝔫 (B₀ * S.ε n) (Data.averages 𝔫.cubeTest.hr U₀ n)
        (f X).old (f X).box (𝒵.label X).coord →
    ∀ {Y : Finset (Site S.size)}, ℓ.bodyDomain X 2 ⊆ Y →
    ∀ {α τ : ℝ}, 0 ≤ α → 2 * ((S.L : ℝ) ^ 2 * α) ≤ B₀ * S.ε n →
      0 ≤ τ → Cτ * τ ≤ B₀ * S.ε n →
    ∀ {q : PairOn N Y} {U : GField G S.size},
      IsLayerPairOver S.toCubeSystem G (h𝒳.chainNewSeq hL).Ω n (fun _ ↦ α) (fun _ ↦ τ)
        (SupportField.restrict Y U₀) q → q.toConfig = U.toConfig →
    ∀ {H₁ H₂ H₃ : Form1 N S.size},
      h𝒳.IsBodyConfigDefined hL 𝔫 R (c₉ * (S.M : ℝ)⁻¹ ^ 10) X 𝒵 f U.toConfig H₁ H₂ H₃ →
    ∀ {ε₂ : ℝ}, 0 ≤ ε₂ → ε₂ ≤ c →
      h𝒳.IsBodyDataNear hL 𝔫 R (c₉ * (S.M : ℝ)⁻¹ ^ 10) X 𝒵 f U.toConfig H₁ H₂ H₃
        (Data.averages 𝔫.cubeTest.hr U) ε₂ →
    ∀ {β : ℝ} {φ : ℕ → Site S.size → ℝ}, ℓ.AreCutoffs φ → β ≤ Bβ →
      (∀ i, P.oldOrder n ≤ i → i ≤ n →
        |(S.coupling (i - 1) ^ 2)⁻¹ - (S.coupling i ^ 2)⁻¹| ≤ β) →
      (h𝒳.wilsonPart hL 𝔫 R (c₉ * (S.M : ℝ)⁻¹ ^ 10) X φ 𝒵 U.toConfig f H₁ H₂ H₃).re ≤
        -(weightedAction ((ℓ.oldNbhd X (P.oldOrder n) 0 : Set (Site S.size)).indicator
            (invCouplingSq S.coupling φ n))
            ((ℓ.boxHalfMinimiser P X 𝔫 (f X).old).extend
              (f X).old.background).toConfig).re + η +
          6 * (P.depth + 1) * β * ℓ.wilsonCount P.toOperationParams X
            (ℓ.labelSeqOn 𝔫.toBoundaryParams (ℓ.bodyDomain X 0)).toDomSeq.sc *
            (2 * (L : ℝ) ^ 2 * K.B₃ * P.aStar) ^ 2 := by
  obtain ⟨d, D, hd, -, HA⟩ := AreSmallOld.exists_averages_of_isLayerPairRep (N := N) hr hG L
  obtain ⟨d', hd', HB⟩ := DomainSeq.exists_complexAverages_eq_averages_of_mem_Ω (N := N) hr L
  filter_upwards [eventually_exists_re_wilsonPart_le hr hG hL28] with K ⟨hK, Kd, hS, H⟩
  refine ⟨Kd, hS, ?_⟩
  filter_upwards [H] with eMc ⟨hMc, c₉, B₈, c₁₀, C₁₄, Q, hc, hb, hQ, a₀, b₀, ha₀, hb₀, H⟩
  obtain ⟨c₁₀', c₁₄, C₂₄, hc₁₀', -, hc₁₄, hC₂₄, hbox⟩ := hS.exists_boxPairProperty hL28 hK hMc hc hb
  obtain ⟨Kc, Cτ, c₀, δ, hKc, hCτ, hc₀, hδ, HT⟩ :=
    hS.exists_hasWilsonTailAt hK hL28 hMc hc hb hc₁₀' hc₁₄ hC₂₄ hbox hQ
  refine ⟨c₉, B₈, hc, max Cτ D, min a₀ (c₀ / 2), hCτ.trans (le_max_left _ _), by positivity,
    fun aStar ha haa ↦ ?_⟩
  obtain ⟨haa₀, hac₀⟩ := le_min_iff.1 haa
  obtain ⟨c₁₀'', c, hc₁₀'', -, -, hc', HT⟩ := HT aStar ha (by linarith only [hac₀])
  refine ⟨c, hc', fun a hq M B₀ Bβ η hB₀ hη ↦ ?_⟩
  obtain ⟨γ₁, hγ₁, H⟩ := H aStar ha haa₀ a hq M B₀ Bβ η hB₀ hη
  obtain ⟨γ₂, hγ₂, Hm⟩ := a.exists_isWilsonMoveSmall_and_labelDataSize_le (by omega : 1 < L)
    M hc₁₀'' hc' hKc (zero_le_one.trans hC₂₄) hδ hB₀ aStar
  obtain ⟨γ₃, hγ₃, He⟩ := a.exists_mul_ε_le B₀ (lt_min hd hd')
  refine ⟨min γ₁ (min γ₂ γ₃), by positivity, ?_⟩
  intro S ĝ hSa hSM hg hL 𝔫 h𝔫 h𝔱 h𝔤 n ℓ P 𝒳 h𝒳 X hX hℓ hPa hdep hδ' R f 𝒵 U₀ εs hεs hs h𝒵 hF
    Y hY α τ hα hαε hτ hτε q U hqU hq H₁ H₂ H₃ hdef ε₂ hε₂ hε₂c hnear β φ hφ hβB hβ
  obtain rfl := h𝔫.L_eq
  obtain rfl := h𝔫.r_eq
  obtain rfl := h𝔫.eMc_eq
  simp only [le_min_iff] at hg
  have hn := ℓ.ord_le
  obtain ⟨βd, Br, bd, A', E, hrep, hbα, hbτ⟩ := hqU
  obtain ⟨hsize, Hm⟩ := Hm hSa rfl hSM hg.2.1 P hPa n hn (h𝒳 X hX).oldOrder_lt hdep hδ'
  have hm := Hm hα hαε hτ ((mul_le_mul_of_nonneg_right (le_max_left Cτ D) hτ).trans hτε)
  have ht := HT h𝔫 h𝔱 hPa hm hsize hεs hs hY rfl h𝒵 hF hrep hbα hbτ hq hdef hε₂ hε₂c hnear
  -- The complex averages on the bonds of X are real and are a move of the base averages.
  have h𝔟 : 𝔫.toBoundaryParams.IsOfMinimiser K := ⟨h𝔫.cubeTest_eq, hMc⟩
  obtain ⟨he, he'⟩ := le_min_iff.1 (He hSa hg.2.2 n hn)
  have hαL := le_mul_of_one_le_left hα (one_le_pow₀
    (by exact_mod_cast S.L_pos : (1 : ℝ) ≤ S.L) (n := 2))
  have hτD := (le_mul_of_one_le_left hτ hCτ).trans hm.form_le
  obtain ⟨-, -, htop, -, -⟩ :=
    HA rfl h𝔟 hK h𝒳 hL hX hY rfl hrep hα (by linarith only [hα, hαL, hαε, he]) hτ
      (hτD.trans he) hbα hbτ
  have hplaq (i) (hi : i ≤ n) :=
    hrep.plaqDev_pair_le_of_mem_Ω (D := h𝒳.chainNewSeq hL) hq hα hbα hi
  have havg (b) (hb : b ∈ S.bondsWithin n hn ((S.pi n hn).unionSites X)) :=
    HB rfl (h𝔟.minimiserHyp_chainNewSeq hK h𝒳 hL).two_mul_L_le (fun _ ↦ subset_rfl)
      h𝒳.chainNewSeq_Ω_succ hα (by linarith only [hα, hαL, hαε, he']) hplaq n hn b
      (h𝒳.mem_layerBonds_chainNewSeq hL hX hb)
      ((S.bondCells_subset hn (isUnion_cells_unionSites ℓ X) (Scales.mem_bondsWithin.1 hb).1
        (Scales.mem_bondsWithin.1 hb).2).trans (unionSites_subset_bodyDomain.trans hY))
  have key := H hSa hSM hg.1 h𝔫 h𝔱 h𝔤 hℓ hPa hdep hδ' h𝒵.label hF
    (V₁ := Data.averages 𝔫.cubeTest.hr U n) (fun b hb ↦ havg b (Scales.mem_outerBonds.1 hb).1)
    (by
      intro b hb
      obtain ⟨B, hB, hBn, e⟩ := htop b (Scales.mem_outerBonds.1 hb).1
      rw [hq, havg b (Scales.mem_outerBonds.1 hb).1] at e
      exact ⟨B, hB, hBn.trans ((mul_le_mul_of_nonneg_right (le_max_right Cτ D) hτ).trans hτε), e⟩)
    hb₀.le ht hφ hβB hβ
  rw [← hPa] at key
  linarith only [key]

end CoreLean.WilsonLoop
