module

public import CoreLean.WilsonLoop.Core.LayerBaseHistory

/-!
# `lem:layer-representative` at the backgrounds of data with a history

`MinimiserConstants.IsLayerConstants.layer_representative` (Core `lem:layer-representative`) asks
that the background `Û` satisfy the hypotheses of `lem:layer-base` and that its averages on the
layers of the given sequence be regular.  At the background of a label for data with a history
these are consequences of `prop:history-regular`: the averages of the background are the data.

## Main statements

* `IsRegularData.averages_extend_background`: the averages of a field with the data `V`, continued
  by its datum, are regular with the constants of `V`.
* `DomainSeq.mem_layerPolydiscC_of_layerwise`: the last statement of `lem:layer-representative`,
  with the condition on `RM` in the form of `eq:layer-condition`.
* `MinimiserConstants.IsLayerConstants.layer_representative_of_historyRegular`:
  `lem:layer-representative` with the two parts of `prop:history-regular` as its only hypotheses on
  the background.

## References

Core `lem:layer-representative`, `eq:layer-weighted-data`, `lem:layer-base`, `prop:history-regular`,
`eq:layer-condition`, `def:regular-data`.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open RetainedVariational SequenceIndex SupportField Label.AreSmallOld

variable {N : ℕ} {G : GaugeGroup N}

/-! ### The averages of a field with given data -/

/-- **The averages of a field with the data `V` are regular with the constants of `V`** (Core,
`def:regular-data`, `def:regular-fields`(ii)), for the field continued by its datum, on a set with
the collar of `def:support`: they agree with `V` on the bonds of the layers. -/
theorem IsRegularData.averages_extend_background [CompactSpace G.carrier] {r : ℝ}
    {hr : G.IsLogRadius r} {S : Scales} {e R : ℕ} {he : e ≤ S.mT} {D : DomainSeq S e he R}
    {W : Finset (Site S.size)} {V : Data G S} {ε : ℝ} (hV : IsRegularData hr D W V ε)
    {X : SupportField G W} (hX : X ∈ fieldsWithData hr D W V) (hRM : 2 * S.L ≤ R * S.L ^ e)
    (hW : D.HasCollar W) : IsRegularData hr D W (Data.averages hr (X.extend V.background)) ε :=
  (Data.EqOnLayers.isRegularData_iff (V := Data.averages hr (X.extend V.background)) (V' := V)
    ⟨fun j hj b hb h₁ h₂ ↦ (Data.averages_apply_of_le hr _ hj).symm ▸ hX j hj b hb h₁ h₂⟩ hRM
    hW).2 hV

/-! ### Rows bounded layer by layer -/

/-- **The last statement of `lem:layer-representative`** (Core): rows in `𝔤^c` with `‖B‖_∞ ≤ ρ` and
`‖B(c)‖ ≤ β'_l` on the bonds `c` of each layer `l`, for numbers `β'_0 ≤ β'_1 ≤ …` with
`β'_{l'} ≤ 2^{l' - l} β'_l` for `l ≤ l'`, satisfy `eq:layer-weighted-data` with `σ = ρ` and
`β_i = 2β'_i`.  The condition on the rate is that of `eq:layer-condition`,
`r₁(½, δ/2) ≤ RM` (`DomainSeq.layerWeightedLE_of_layerwise` has a weaker one). -/
theorem DomainSeq.mem_layerPolydiscC_of_layerwise {S : Scales} {e R : ℕ} {he : e ≤ S.mT} [NeZero R]
    {D : DomainSeq S e he R} {δ ρ : ℝ} (hδ : 0 < δ) (hRM : 8 * S.L ≤ R * S.L ^ e)
    (hr₁ : summationR1 S.L (1 / 2) (δ / 2) ≤ ((R * S.L ^ e : ℕ) : ℝ))
    {B : LBond D.toSeqDom → Matrix (Fin N) (Fin N) ℂ} (hB : B ∈ rowPolydiscC G _ ρ) {β' : ℕ → ℝ}
    (hb : ∀ c, ‖B c‖ ≤ β' c.scale) (hmono : Monotone β')
    (htwo : ∀ l l', l ≤ l' → β' l' ≤ 2 ^ (l' - l) * β' l) (Y : Finset (Site S.size)) (n : ℕ) :
    B ∈ D.layerPolydiscC G Y δ n ρ (fun i ↦ 2 * β' i) ρ := by
  refine ⟨hB, D.layerWeightedLE_of_layerwise hδ.le hRM ?_ hb hmono htwo hB.2 Y n⟩
  have h := (le_max_right _ _).trans hr₁
  rw [div_le_iff₀ (by positivity)] at h
  have hL : 0 ≤ Real.log S.L := Real.log_natCast_nonneg _
  have hP : 0 ≤ δ * ((R * S.L ^ e : ℕ) : ℝ) := by positivity
  linarith [Real.log_two_lt_d9]

/-! ### `lem:layer-representative` at data with a history -/

variable [NeZero N] [CompactSpace G.carrier] {C : CubeSystem}
  {n : ℕ} {ℓ : Label C n} {P : OperationParams}
  {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {h𝒳 : ℓ.AreSmallOld P 𝒳}
  {𝔟 : BoundaryParams C G} {hL : 28 ≤ C.L} {ν : FlowNumbers}
  {Y₁ Y₂ Y₃ : Finset (C.pi n ℓ.ord_le).Idx} {Y : Finset (Site C.size)}
  {K : MinimiserConstants G 𝔟.r C.L} {Kd : BackgroundFieldNumbers}
  {U : GField G C.size} {cQ CQ CQ' KΛ Klr : ℝ}

local notation "π" => C.pi n ℓ.ord_le
local notation "newSeq" => chainNewSeq h𝒳 hL
local notation "cutData" => (Data.averages 𝔟.hr U)

/-- **Core `lem:layer-representative`, the first statement, at the background of a label for data
with a history**, at the numbers of `IsLayerConstants`: let `U` be the background of a label of an
order `m ≥ n` at data which has a history and at which `χ_m(Ω_m)` does not vanish, and let
`ε_B ≥ δ̄_j` for `j ≤ m`, with `C'_d ε_B ≤ a^v_1`.  Let `σ ≥ 0` and `0 ≤ β_0 ≤ … ≤ β_n` satisfy
`K_lr(K_b ε̄_n + β_n + σ) ≤ 1`.  Then `U` and `e^{ia₀𝓗(𝔟_B)}U`, with the function `𝓗` of the
sequence of the label, form a base for the chain with the constants `2L²C_Q K_b ε̄_n` and
`K_lr(K_b ε̄_n + β_n)`, for the rows `B` in `𝔤^c` with `‖B(c)‖ ≤ C_d ε_B` which satisfy
`eq:layer-weighted-data`.  The hypotheses on the background are the two parts of
`prop:history-regular`, with `δ̄_j ≤ a^v_1`. -/
theorem MinimiserConstants.IsLayerConstants.layer_representative_of_historyRegular
    (h : K.IsLayerConstants 𝔟.hr 𝔟.hG Kd ν 𝔟.eMc cQ CQ CQ' KΛ Klr)
    {m : ℕ} {ℓ' : Label C m} {H : HistoryNumbers C G} {V : Data G C.toScales} {Kb β₀ εB σ : ℝ}
    {δ εbar β : ℕ → ℝ} (hO : 𝔟.IsOfMinimiser K)
    (hR : C.L ≤ C.R n) (h1 : 1 ≤ P.oldOrder n) (hn : P.oldOrder n < n)
    (hY₁ : ℓ.IsConfigDomain 𝒳 Y₁) (hY₂ : ℓ.IsConfigDomain 𝒳 Y₂) (hY₃ : Cubes.IsConn Y₃)
    (hY : ℓ.HasChainCollars 𝔟 ((π).unionSites Y₁) ((π).unionSites Y₂) ((π).unionSites Y₃) Y)
    (hm : n ≤ m) (hW : Y ⊆ ℓ'.supportPlus) (hΩ : ∀ i, (newSeq).Ω i ∩ Y ⊆ ℓ'.Ω i)
    (hU : U = ℓ'.backgroundField H.cubeTest H.𝔱 V) (hH𝔟 : H.cubeTest = 𝔟.toCubeTestParams)
    (h𝔱 : H.UsesMeanTransports) (hδ : H.HistoryRegular δ) (hδa : ∀ j ≤ m, δ j ≤ K.a₁v)
    (hH : H.HistoryLayerPlaquettes fun j ↦ Kb * εbar j)
    (T : ℓ'.Formation) (hV : T.HasHistory H V) (hχ : H.labelTest ℓ' (V m) ≠ 0)
    (hb : 0 ≤ Kb) (ha : ∀ j ≤ m, 0 ≤ εbar j)
    (hg : ∀ i j, i < j → j ≤ C.k → εbar i ≤ εbar j ∧
      εbar j ≤ (1 + β₀) * Real.sqrt ((j : ℝ) - i) * εbar i)
    (hβ₀ : 1 + β₀ ≤ (C.L : ℝ) ^ 2)
    (hε : 2 * ((C.L : ℝ) ^ 2 * (Kb * εbar n)) ≤ K.layerBaseThreshold Kd 𝔟.eMc cQ CQ' C.M)
    (hεB : 0 ≤ εB) (hδB : ∀ j ≤ m, δ j ≤ εB) (hεBa : Kd.Cd' * εB ≤ K.a₁v)
    (hσ : 0 ≤ σ) (hβ : 0 ≤ β 0) (hβm : MonotoneOn β (Set.Iic n))
    (hsmall : Klr * (Kb * εbar n + β n + σ) ≤ 1) :
    h𝒳.IsChainBase 𝔟 hL ν Y₁ Y₂ Y₃ Y
      (ℓ'.toDomainSeq.layerPolydiscC G Y Kd.δ₂ n σ β (Kd.Cd * εB))
      (ℓ'.toDomainSeq.layerPolydisc G Y Kd.δ₂ n σ β (Kd.Cd * εB)) U
      (ℓ'.toDomainSeq.backgroundForm 𝔟.hG ℓ'.supportPlus cutData U (Kd.Cd * εB) Kd.B₆) KΛ
      (2 * (C.L : ℝ) ^ 2 * CQ * (Kb * εbar n)) (Klr * (Kb * εbar n + β n)) := by
  have hm₁ : 1 ≤ m := by omega
  have hδ' : ∀ j ≤ m, δ j ≤ 𝔟.a₁v := fun j hj ↦ (hδa j hj).trans_eq hO.a₁v_eq.symm
  have hcrit := hδ.isCritical_backgroundField hO h.isMinimalOrbit hH𝔟 hm₁ hδ' T hV hχ
  have hax := hδ.isAxialGauge_backgroundField hO h.isMinimalOrbit hH𝔟 hm₁ hδ' T hV hχ
  have hVB : IsRegularData 𝔟.hr ℓ'.toDomainSeq ℓ'.supportPlus V εB := by
    have h := (hδ ℓ' T V hm₁ hV hχ).isRegularData (ε₁ := εB) fun j _ hΩ ↦
      hδB j <| not_lt.1 fun hjm ↦ hΩ.ne_empty (ℓ'.Ω_of_lt j hjm)
    simpa only [hH𝔟] using h
  have hp := (h.layer_base_of_historyRegular (h𝒳 := h𝒳) (hL := hL) hO hR h1 hn hY₁ hY₂ hY₃ hY hm hW
    hΩ hU hH𝔟 h𝔱 hδ hδa hH T hV hχ hb ha hg hβ₀ hε).1
  have Hm := hO.minimiserHyp_supportPlus h.isMinimalOrbit ℓ'
  have hcut : IsRegularData 𝔟.hr ℓ'.toDomainSeq ℓ'.supportPlus cutData εB := by
    have h := hVB.averages_extend_background hcrit.1.2 Hm.two_mul_L_le Hm.hasCollar
    rwa [Label.backgroundField_eq, restrict_extend, ← Label.backgroundField_eq, ← hU] at h
  rw [← hU] at hcrit hax
  have h𝔱' : H.𝔱 = TransportRule.mean C.toScales 𝔟.hr 𝔟.hG := by
    simpa only [hH𝔟] using h𝔱.transport_eq
  obtain ⟨W, hsites⟩ := hO.exists_support_toDomainSeq_eq_supportPlus ℓ'
  have hreg := hO.a₀v_eq ▸ hcrit.1.1
  have hst := hcrit.isStationary
  rw [← hsites] at hW hreg hst hp hcut ⊢
  exact h.layer_representative hO hR h1 hn hY₁ hY₂ hY₃ hY 𝔟.eMc_le_eM (.inl le_rfl) le_rfl hW hΩ
    hreg (h𝔱' ▸ hax) hst hp (mul_nonneg hb (ha n hm)) hε hεB hεBa hcut hσ hβ hβm hsmall

end CoreLean.WilsonLoop
