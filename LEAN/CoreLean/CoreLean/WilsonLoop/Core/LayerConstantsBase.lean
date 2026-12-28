module

public import CoreLean.WilsonLoop.Core.LayerConstants
public import CoreLean.WilsonLoop.Core.LayerRepresentative

/-!
# The bases of the chain at one choice of the constants

Core `lem:root-base`, `lem:layer-base` and `lem:layer-representative` with the numbers of
`MinimiserConstants.IsLayerConstants`, which are chosen before the scales, the labels, the domains
and the data (`MinimiserConstants.eventually_exists_isLayerConstants`).  The hypotheses which remain
are those of the printed lemmas.

## Main statements

* `MinimiserConstants.IsLayerConstants.root_base`: `lem:root-base`.
* `MinimiserConstants.IsLayerConstants.layer_base`: `lem:layer-base`(i), (ii).
* `MinimiserConstants.IsLayerConstants.layer_base_of_history`: its last statement.
* `MinimiserConstants.IsLayerConstants.layer_representative`: `lem:layer-representative`, the first
  statement.

## Implementation notes

The theorems of `Label.AreSmallOld` with the same names take the inputs of the proofs one by one.
The hypothesis `𝔟.IsOfMinimiser K` says that the numbers of the domains and of the cube tests are
those of `thm:minimiser`, and `L ≤ R_n` is what the proofs use of `γ < e^{-1/2}`.  The bounds of
the constant of the data in `lem:layer-base` are one inequality,
`MinimiserConstants.layerBaseThreshold`.

## References

Core `lem:root-base`, `lem:layer-base`, `lem:layer-representative`, `def:chain-base`,
`prop:history-regular`(ii).
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open RetainedVariational SequenceIndex SupportField Label.AreSmallOld

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]
variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : OperationParams}
  {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {h𝒳 : ℓ.AreSmallOld P 𝒳}
  {𝔟 : BoundaryParams C G} {hL : 28 ≤ C.L} {ν : FlowNumbers}
  {Y₁ Y₂ Y₃ : Finset (C.pi n ℓ.ord_le).Idx} {Y : Finset (Site C.size)}
  {K : MinimiserConstants G 𝔟.r C.L} {Kd : BackgroundFieldNumbers}
  {e R : ℕ} [NeZero R] {he : e ≤ C.mT} {D : DomainSeq C.toScales e he R}
  {hM₁ : K.eM₁ ≤ C.mT + C.k} {W : D.Support K.eM₁ hM₁ K.R₂}
  {U : GField G C.size} {V : Data G C.toScales} {cQ CQ CQ' KΛ Klr : ℝ}

local notation "π" => C.pi n ℓ.ord_le
local notation "newSeq" => chainNewSeq h𝒳 hL

namespace MinimiserConstants.IsLayerConstants

variable (h : K.IsLayerConstants 𝔟.hr 𝔟.hG Kd ν 𝔟.eMc cQ CQ CQ' KΛ Klr)
include h

omit h in
/-- `C_R B₃ = C_Q`. -/
private theorem div_mul_eq : CQ / K.B₃ * K.B₃ = CQ :=
  div_mul_cancel₀ _ K.B₃_pos.ne'

private theorem one_le_div : 1 ≤ CQ / K.B₃ :=
  (one_le_div₀ K.B₃_pos).2 h.B₃_le

private theorem max_div_mul_le : max (CQ / K.B₃ * K.B₃) (2 * Kd.B₆ * Kd.Cd) ≤ CQ' := by
  rw [div_mul_eq]
  exact h.max_le

private theorem half_pos : 0 < (1 + ν.βd) / 2 := by
  linarith [h.βd_mem.1]

private theorem half_lt_one : (1 + ν.βd) / 2 < 1 := by
  linarith [h.βd_mem.2]

/-- A stationary field of `𝔘_W(a^v_0)` is stationary for the shorter sequence of
`lem:layer-base`(i). -/
private theorem isStationary_truncate (hO : 𝔟.IsOfMinimiser K) (hec : 𝔟.eMc ≤ e) (hsep : 27 ≤ R)
    (W : D.Support K.eM₁ hM₁ K.R₂) (hreg : restrict W.sites U ∈ regularFields D W.sites 𝔟.hG K.a₀v)
    (hcrit : IsStationary D W.sites 𝔟.hG (restrict W.sites U)) :
    IsStationary (D.truncate n) W.sites 𝔟.hG (restrict W.sites U) :=
  (h.isMinimalOrbit.minimiserHyp (K.fits_of_le rfl 𝔟.heMc hO.R₂_mul_M₁_le (by omega) hec D)
    W).isStationary_truncate
    (h.isMinimalOrbit.minimiserHyp (K.fits_of_le rfl 𝔟.heMc hO.R₂_mul_M₁_le (by omega) hec
      (D.truncate n)) (W.truncate n)) hreg hcrit

/-- **Core `lem:root-base`**, at the numbers of `IsLayerConstants`: for data regular with a constant
`ε ≤ min {c_Q, (8C'_Q)⁻¹, a^v_1 R₂ M₁/(54M)}`, `C'_d ε ≤ a^v_1`, the minimal configuration `U` in
the axial gauge and `e^{ia₀𝓗(𝔟_B)}U` form a base for the chain with the constants `C_Q ε` and
`C'_Q ε`, and the two bounds on the whole of `Y` hold. -/
theorem root_base {ε : ℝ} (hO : 𝔟.IsOfMinimiser K)
    (hR : C.L ≤ C.R n) (h1 : 1 ≤ P.oldOrder n) (hn : P.oldOrder n < n)
    (hY₁ : ℓ.IsConfigDomain 𝒳 Y₁) (hY₂ : ℓ.IsConfigDomain 𝒳 Y₂) (hY₃ : Cubes.IsConn Y₃)
    (hY : ℓ.HasChainCollars 𝔟 ((π).unionSites Y₁) ((π).unionSites Y₂) ((π).unionSites Y₃) Y)
    (hec : 𝔟.eMc ≤ e) (hsize : C.eM ≤ e ∨ V = 1 ∨ restrict W.sites U = 1) (hsep : 27 ≤ R)
    (hW : Y ⊆ W.sites) (hΩ : ∀ i, (newSeq).Ω i ∩ Y ⊆ D.Ω i)
    (hε : 0 ≤ ε) (hεq : ε ≤ cQ) (hεg : ε ≤ (8 * CQ')⁻¹)
    (hεM : ε ≤ K.a₁v * K.R₂ * K.M₁ / (54 * C.M)) (hεa : Kd.Cd' * ε ≤ K.a₁v)
    (hV : IsRegularData 𝔟.hr D W.sites V ε)
    (hU : restrict W.sites U = axialMinimiser 𝔟.hr D W.sites 𝔟.hG
      (TransportRule.mean C.toScales 𝔟.hr 𝔟.hG) K.a₀v K.a₁v V) :
    h𝒳.IsChainBase 𝔟 hL ν Y₁ Y₂ Y₃ Y (rowPolydiscC G _ (Kd.Cd * ε))
        (rowPolydisc G _ (Kd.Cd * ε)) U
        (D.backgroundForm 𝔟.hG W.sites V U (Kd.Cd * ε) Kd.B₆) KΛ (CQ * ε) (CQ' * ε) ∧
      restrict Y U ∈ regularFields (newSeq) Y 𝔟.hG (K.B₃ * ε) ∧
      ∀ B ∈ rowPolydiscC G _ (Kd.Cd * ε), ∀ x ∈ Y,
        unitNorm U.toConfig (D.backgroundForm 𝔟.hG W.sites V U (Kd.Cd * ε) Kd.B₆ B)
          ((newSeq).spacingAt x) x ≤ CQ' * ε := by
  obtain ⟨B₄, hB₄, hKΛ⟩ := h.hasRootBoxGauges
  have H := Label.AreSmallOld.root_base (h𝒳 := h𝒳) (hL := hL) hO h.isMinimalOrbit
    h.hasSupportMovedMinimiser h.isLocalReferenceConstants h.one_le_div h.hasReferenceBases le_rfl
    h.max_div_mul_le hB₄ h.half_pos h.half_lt_one hR h1 hn hY₁ hY₂ hY₃ hY hec hsize hsep hW hΩ hε
    hεq hεg hεM hεa hV hU
  rw [div_mul_eq] at H
  exact ⟨H.1.mono_boxes hKΛ (mul_nonneg h.CQ_pos.le hε), H.2⟩

local notation "cutData" => (Data.averages 𝔟.hr U)

/-- **Core `lem:layer-base`(i), (ii)**, at the numbers of `IsLayerConstants`.  Let `ε₁ = 2L²α` be at
most `min {2c₂, ε_⋆, c_Q, (8C'_Q)⁻¹, a^v_1 R₂ M₁/(54M)}`.  Then the averages of `Û`, here `U`, on
the layers of the shorter sequence are regular with `ε₁`, `U` is their minimal configuration in the
axial gauge, and `U` and `e^{ia₀𝓗(𝔟_B)}U` form a base for the chain with the constants `C_Q ε₁` and
`C'_Q ε₁`, and so do `U` and `U`. -/
theorem layer_base {α : ℝ} (hO : 𝔟.IsOfMinimiser K)
    (hR : C.L ≤ C.R n) (h1 : 1 ≤ P.oldOrder n) (hn : P.oldOrder n < n)
    (hY₁ : ℓ.IsConfigDomain 𝒳 Y₁) (hY₂ : ℓ.IsConfigDomain 𝒳 Y₂) (hY₃ : Cubes.IsConn Y₃)
    (hY : ℓ.HasChainCollars 𝔟 ((π).unionSites Y₁) ((π).unionSites Y₂) ((π).unionSites Y₃) Y)
    (hec : 𝔟.eMc ≤ e) (hsize : C.eM ≤ e ∨ restrict W.sites U = 1) (hsep : 27 ≤ R)
    (hW : Y ⊆ W.sites) (hΩ : ∀ i, (newSeq).Ω i ∩ Y ⊆ D.Ω i)
    (hreg : restrict W.sites U ∈ regularFields D W.sites 𝔟.hG K.a₀v)
    (hax : D.IsAxialGauge (TransportRule.mean C.toScales 𝔟.hr 𝔟.hG) 𝔟.hr U)
    (hcrit : IsStationary D W.sites 𝔟.hG (restrict W.sites U))
    (hp : (D.truncate n).HasSmallPlaquettesOn W.sites U α) (hα : 0 ≤ α)
    (hε : 2 * ((C.L : ℝ) ^ 2 * α) ≤ K.layerBaseThreshold Kd 𝔟.eMc cQ CQ' C.M) :
    IsRegularData 𝔟.hr (D.truncate n) W.sites cutData (2 * ((C.L : ℝ) ^ 2 * α)) ∧
      restrict W.sites U = axialMinimiser 𝔟.hr (D.truncate n) W.sites 𝔟.hG
        (TransportRule.mean C.toScales 𝔟.hr 𝔟.hG) K.a₀v K.a₁v cutData ∧
      h𝒳.IsChainBase 𝔟 hL ν Y₁ Y₂ Y₃ Y (rowPolydiscC G _ (Kd.Cd * (2 * ((C.L : ℝ) ^ 2 * α))))
        (rowPolydisc G _ (Kd.Cd * (2 * ((C.L : ℝ) ^ 2 * α)))) U
        ((D.truncate n).backgroundForm 𝔟.hG W.sites cutData U
          (Kd.Cd * (2 * ((C.L : ℝ) ^ 2 * α))) Kd.B₆) KΛ
        (CQ * (2 * ((C.L : ℝ) ^ 2 * α))) (CQ' * (2 * ((C.L : ℝ) ^ 2 * α))) ∧
      h𝒳.IsChainBase 𝔟 hL ν Y₁ Y₂ Y₃ Y
        (rowPolydiscC G (LBond (D.truncate n).toSeqDom) (Kd.Cd * (2 * ((C.L : ℝ) ^ 2 * α))))
        (rowPolydisc G _ (Kd.Cd * (2 * ((C.L : ℝ) ^ 2 * α)))) U 0 KΛ
        (CQ * (2 * ((C.L : ℝ) ^ 2 * α))) (CQ' * (2 * ((C.L : ℝ) ^ 2 * α))) := by
  obtain ⟨B₄, hB₄, hKΛ⟩ := h.hasRootBoxGauges
  obtain ⟨hc₂, hεstar, hεq, hεg, hεM⟩ := le_layerBaseThreshold_iff.1 hε
  have H := Label.AreSmallOld.layer_base (h𝒳 := h𝒳) (hL := hL) hO h.isMinimalOrbit
    h.hasSupportMovedMinimiser h.isLocalReferenceConstants h.one_le_div h.hasReferenceBases le_rfl
    h.max_div_mul_le hB₄ h.half_pos h.half_lt_one hR h1 hn hY₁ hY₂ hY₃ hY hec hsize hsep hW hΩ hreg
    hax (h.isStationary_truncate hO hec hsep W hreg hcrit) hp hα hc₂ hεstar hεq hεg hεM
  rw [div_mul_eq] at H
  have ht : 0 ≤ CQ * (2 * ((C.L : ℝ) ^ 2 * α)) := mul_nonneg h.CQ_pos.le (by positivity)
  exact ⟨H.1, H.2.1, H.2.2.1.mono_boxes hKΛ ht, H.2.2.2.mono_boxes hKΛ ht⟩

/-- **Core `lem:layer-base`, last statement**, at the numbers of `IsLayerConstants`: at the
background of a label of order `m ≥ n` for data which has a history, `eq:layer-base` holds with
`α = K_b ε̄_n`, and the constants of the base are `2L²K_b C_Q ε̄_n` and `2L²K_b C'_Q ε̄_n`. -/
theorem layer_base_of_history {m : ℕ} {ℓ' : Label C m} {H : HistoryNumbers C G}
    {V : Data G C.toScales} {Kb β₀ : ℝ} {εbar : ℕ → ℝ} (hO : 𝔟.IsOfMinimiser K)
    (hR : C.L ≤ C.R n) (h1 : 1 ≤ P.oldOrder n) (hn : P.oldOrder n < n)
    (hY₁ : ℓ.IsConfigDomain 𝒳 Y₁) (hY₂ : ℓ.IsConfigDomain 𝒳 Y₂) (hY₃ : Cubes.IsConn Y₃)
    (hY : ℓ.HasChainCollars 𝔟 ((π).unionSites Y₁) ((π).unionSites Y₂) ((π).unionSites Y₃) Y)
    (hm : n ≤ m) (hW : Y ⊆ ℓ'.supportPlus) (hΩ : ∀ i, (newSeq).Ω i ∩ Y ⊆ ℓ'.Ω i)
    (hreg : restrict ℓ'.supportPlus U ∈ regularFields ℓ'.toDomainSeq ℓ'.supportPlus 𝔟.hG K.a₀v)
    (hax : ℓ'.toDomainSeq.IsAxialGauge (TransportRule.mean C.toScales 𝔟.hr 𝔟.hG) 𝔟.hr U)
    (hcrit : IsStationary ℓ'.toDomainSeq ℓ'.supportPlus 𝔟.hG (restrict ℓ'.supportPlus U))
    (hU : U = ℓ'.backgroundField H.cubeTest H.𝔱 V)
    (hH : H.HistoryLayerPlaquettes fun j ↦ Kb * εbar j)
    (T : ℓ'.Formation) (hV : T.HasHistory H V) (hχ : H.labelTest ℓ' (V m) ≠ 0)
    (hb : 0 ≤ Kb) (ha : ∀ j ≤ m, 0 ≤ εbar j)
    (hg : ∀ i j, i < j → j ≤ C.k → εbar i ≤ εbar j ∧
      εbar j ≤ (1 + β₀) * Real.sqrt ((j : ℝ) - i) * εbar i)
    (hβ₀ : 1 + β₀ ≤ (C.L : ℝ) ^ 2)
    (hε : 2 * ((C.L : ℝ) ^ 2 * (Kb * εbar n)) ≤ K.layerBaseThreshold Kd 𝔟.eMc cQ CQ' C.M) :
    (ℓ'.toDomainSeq.truncate n).HasSmallPlaquettesOn ℓ'.supportPlus U (Kb * εbar n) ∧
      h𝒳.IsChainBase 𝔟 hL ν Y₁ Y₂ Y₃ Y
        (rowPolydiscC G _ (Kd.Cd * (2 * ((C.L : ℝ) ^ 2 * (Kb * εbar n)))))
        (rowPolydisc G _ (Kd.Cd * (2 * ((C.L : ℝ) ^ 2 * (Kb * εbar n))))) U
        ((ℓ'.toDomainSeq.truncate n).backgroundForm 𝔟.hG ℓ'.supportPlus cutData U
          (Kd.Cd * (2 * ((C.L : ℝ) ^ 2 * (Kb * εbar n)))) Kd.B₆) KΛ
        (2 * (C.L : ℝ) ^ 2 * Kb * CQ * εbar n) (2 * (C.L : ℝ) ^ 2 * Kb * CQ' * εbar n) := by
  obtain ⟨B₄, hB₄, hKΛ⟩ := h.hasRootBoxGauges
  obtain ⟨hc₂, hεstar, hεq, hεg, hεM⟩ := le_layerBaseThreshold_iff.1 hε
  obtain ⟨W, hsites⟩ := hO.exists_support_toDomainSeq_eq_supportPlus ℓ'
  have hcut := h.isStationary_truncate hO (n := n) 𝔟.eMc_le_eM le_rfl W (hsites ▸ hreg)
    (hsites ▸ hcrit)
  rw [hsites] at hcut
  have H := Label.AreSmallOld.layer_base_of_history (h𝒳 := h𝒳) (hL := hL) hO h.isMinimalOrbit
    h.hasSupportMovedMinimiser h.isLocalReferenceConstants h.one_le_div h.hasReferenceBases le_rfl
    h.max_div_mul_le hB₄ h.half_pos h.half_lt_one hR h1 hn hY₁ hY₂ hY₃ hY hm hW hΩ hreg hax
    hcut hU hH T hV hχ hb ha hg hβ₀ hc₂ hεstar hεq hεg hεM
  rw [div_mul_eq] at H
  have := h.CQ_pos
  have := ha n hm
  exact ⟨H.1, H.2.mono_boxes hKΛ (by positivity)⟩

/-- **Core `lem:layer-representative`, the first statement**, at the numbers of `IsLayerConstants`.
In the setting of `lem:layer-base`, let the averages of `Û`, here `U`, on the layers of the given
sequence `D` be regular with a constant `ε_B`, `C'_d ε_B ≤ a^v_1`, and let `σ ≥ 0` and
`0 ≤ β_0 ≤ … ≤ β_n` satisfy `K_lr(α + β_n + σ) ≤ 1`.  Then the restrictions to `Y` of `U` and
`e^{ia₀𝓗(𝔟_B)}U`, with the function `𝓗` of the given sequence, form a base for the chain with the
constants `2L²C_Q α` and `K_lr(α + β_n)`, for the rows `B` in `𝔤^c` with `‖B(c)‖ ≤ C_d ε_B` which
satisfy `eq:layer-weighted-data`.  The number `K_lr` is chosen with the other numbers, before the
scales, the domains and the data. -/
theorem layer_representative {α εB σ : ℝ} {β : ℕ → ℝ} (hO : 𝔟.IsOfMinimiser K)
    (hR : C.L ≤ C.R n) (h1 : 1 ≤ P.oldOrder n) (hn : P.oldOrder n < n)
    (hY₁ : ℓ.IsConfigDomain 𝒳 Y₁) (hY₂ : ℓ.IsConfigDomain 𝒳 Y₂) (hY₃ : Cubes.IsConn Y₃)
    (hY : ℓ.HasChainCollars 𝔟 ((π).unionSites Y₁) ((π).unionSites Y₂) ((π).unionSites Y₃) Y)
    (hec : 𝔟.eMc ≤ e) (hsize : C.eM ≤ e ∨ restrict W.sites U = 1) (hsep : 27 ≤ R)
    (hW : Y ⊆ W.sites) (hΩ : ∀ i, (newSeq).Ω i ∩ Y ⊆ D.Ω i)
    (hreg : restrict W.sites U ∈ regularFields D W.sites 𝔟.hG K.a₀v)
    (hax : D.IsAxialGauge (TransportRule.mean C.toScales 𝔟.hr 𝔟.hG) 𝔟.hr U)
    (hcrit : IsStationary D W.sites 𝔟.hG (restrict W.sites U))
    (hp : (D.truncate n).HasSmallPlaquettesOn W.sites U α) (hα : 0 ≤ α)
    (hε : 2 * ((C.L : ℝ) ^ 2 * α) ≤ K.layerBaseThreshold Kd 𝔟.eMc cQ CQ' C.M)
    (hεB : 0 ≤ εB) (hεBa : Kd.Cd' * εB ≤ K.a₁v)
    (hV : IsRegularData 𝔟.hr D W.sites cutData εB) (hσ : 0 ≤ σ) (hβ₀ : 0 ≤ β 0)
    (hβm : MonotoneOn β (Set.Iic n)) (hsmall : Klr * (α + β n + σ) ≤ 1) :
    h𝒳.IsChainBase 𝔟 hL ν Y₁ Y₂ Y₃ Y (D.layerPolydiscC G Y Kd.δ₂ n σ β (Kd.Cd * εB))
      (D.layerPolydisc G Y Kd.δ₂ n σ β (Kd.Cd * εB)) U
      (D.backgroundForm 𝔟.hG W.sites cutData U (Kd.Cd * εB) Kd.B₆) KΛ
      (2 * (C.L : ℝ) ^ 2 * CQ * α) (Klr * (α + β n)) := by
  obtain ⟨B₄, hB₄, hKΛ⟩ := h.hasRootBoxGauges
  obtain ⟨K₁, hK₁, hLR, hKlr⟩ := h.hasLayerBases
  obtain ⟨hc₂, hεstar, hεq, hεg, hεM⟩ := le_layerBaseThreshold_iff.1 hε
  rw [← div_mul_cancel₀ CQ K.B₃_pos.ne'] at hKlr
  have H := Label.AreSmallOld.layer_representative (h𝒳 := h𝒳) (hL := hL) hO h.isMinimalOrbit
    h.hasSupportMovedMinimiser h.isLocalReferenceConstants h.one_le_div h.hasReferenceBases le_rfl
    h.max_div_mul_le hB₄ h.half_pos h.half_lt_one hLR hK₁ hKlr hR h1 hn hY₁ hY₂ hY₃ hY hec hsize
    hsep hW hΩ hreg hax hcrit hp hα hc₂ hεstar hεq hεg hεM hεB hεBa hV hσ hβ₀ hβm hsmall
  rw [div_mul_eq] at H
  have := h.CQ_pos
  exact H.mono_boxes hKΛ (by positivity)

end MinimiserConstants.IsLayerConstants

end CoreLean.WilsonLoop
