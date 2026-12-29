module

public import CoreLean.WilsonLoop.Core.LayerRepresentativeHistory
public import CoreLean.WilsonLoop.Proof.LayerBaseRuns

/-!
# The first representative over a background along the runs — `lem:layer-representative`

Core `lem:layer-representative` moves a background which is regular in the layers by a function `B`
on the bonds of the layers which is small layer by layer (`eq:layer-weighted-data`), and gives a
base for the chain with the constants `2L²C_Q α` and `K_lr(α + β_n)`.  Along a run of the
construction the constants of the lemma, its hypotheses on the background and those smallness
conditions which do not concern `B` hold for small `γ`.  Only conditions on `B` are left.

## Main definitions

* `ParameterConstants.TubeSetting.HasLayerRepresentativeNumbers`: the conditions of the lemma on the
  numbers of the run which `HasLayerConstants` does not contain.

## Main statements

* `PreCouplingConstants.eventually_hasLayerRepresentativeNumbers`: run data have them for small `γ`.
* `ParameterConstants.TubeSetting.HasLayerConstants.layer_representative`: the first statement of
  `lem:layer-representative` along a run.
* `ParameterConstants.TubeSetting.HasLayerConstants.layer_representative_of_history`: the same at
  the background of a label for data with a history, with no hypothesis on the background.
* `ParameterConstants.TubeSetting.HasLayerConstants.layer_representative_of_history_layerwise`: the
  same for the functions `B` of the last statement of the lemma, with `ε_B = δ̄_m` and
  `σ = C_d δ̄_m`.

## References

Core `lem:layer-representative`, `eq:layer-weighted-data`, `lem:layer-base`, `prop:history-regular`,
`eq:layer-condition`, `sec:constants`; [WL] `app:constants`.
-/

@[expose] public section

open Filter Finset

open scoped Topology Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open RetainedVariational SequenceIndex SupportField Label.AreSmallOld

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

namespace ParameterConstants.TubeSetting

variable {L : ℕ} {PC : ParameterConstants L}

/-- **The conditions of `lem:layer-representative` on the numbers of a run** (Core), for a factor
`K_b` of the plaquettes of the backgrounds: with `ε_B = δ̄_m`, `σ = C_d δ̄_m` and `α = K_b ε̄_n`
they leave of `K_lr(α + β_n + σ) ≤ 1` the condition `K_lr β_n ≤ ½` on the rows.  Run data of the
construction have them for small `γ`
(`PreCouplingConstants.eventually_hasLayerRepresentativeNumbers`). -/
structure HasLayerRepresentativeNumbers (S : PC.TubeSetting) (𝔇 : RunData S.cubeSystem G)
    (Kd : BackgroundFieldNumbers) (Klr Kb : ℝ) : Prop where
  /-- `C'_d δ̄_n ≤ a^v_1`. -/
  Cd'_mul_δ_le : ∀ n ≤ S.k, Kd.Cd' * 𝔇.δ n ≤ 𝔇.c.minimiser.a₁v
  /-- `K_lr K_b ε̄_n ≤ ¼`. -/
  Klr_mul_Kb_le : ∀ n ≤ S.k,
    Klr * (Kb * PC.admissibleConstants.cascadeBackgroundThreshold L S.ref n) ≤ 1 / 4
  /-- `K_lr C_d δ̄_n ≤ ¼`. -/
  Klr_mul_Cd_le : ∀ n ≤ S.k, Klr * (Kd.Cd * 𝔇.δ n) ≤ 1 / 4
  /-- `r₁(½, δ₂/2) ≤ M_c`, the condition `eq:layer-condition` at the block size `M_c`. -/
  summationR1_le : summationR1 L (1 / 2) (Kd.δ₂ / 2) ≤ (L : ℝ) ^ 𝔇.c.eMc

namespace HasLayerConstants

variable {S : PC.TubeSetting} {𝔇 : RunData S.cubeSystem G} {Kd : BackgroundFieldNumbers}
  {ν : FlowNumbers} {cQ CQ CQ' KΛ Klr : ℝ}
  {n : ℕ} {ℓ : Label S.cubeSystem n} {P : OperationParams}
  {𝒳 : Finset (Finset (S.cubeSystem.pi n ℓ.ord_le).Idx)} {h𝒳 : ℓ.AreSmallOld P 𝒳}
  {Y₁ Y₂ Y₃ : Finset (S.cubeSystem.pi n ℓ.ord_le).Idx} {Y : Finset (Site S.cubeSystem.size)}
  {U : GField G S.cubeSystem.size} {V : Data G S.cubeSystem.toScales}

local notation "π" => S.cubeSystem.pi n ℓ.ord_le
local notation "newSeq" => chainNewSeq h𝒳 𝔇.hL
local notation "ε̄" => PC.admissibleConstants.cascadeBackgroundThreshold L S.ref

/-- **Core `lem:layer-representative`, the first statement, along a run**: in the setting of
`HasLayerConstants.layer_base`, with `2L²α ≤ C_b ε̄_m`, `m ≤ k`, let the averages of `U` on the
layers of the given sequence `D` be regular with a constant `ε_B`, `C'_d ε_B ≤ a^v_1`, and let
`σ ≥ 0` and `0 ≤ β_0 ≤ … ≤ β_n` satisfy `K_lr(α + β_n + σ) ≤ 1`.  Then `U` and `e^{ia₀𝓗(𝔟_B)}U`,
with the function `𝓗` of the given sequence, form a base for the chain with the constants
`2L²C_Q α` and `K_lr(α + β_n)`, for the rows `B` in `𝔤^c` with `‖B(c)‖ ≤ C_d ε_B` which satisfy
`eq:layer-weighted-data`. -/
theorem layer_representative {Cb : ℝ} (h : S.HasLayerConstants 𝔇 Kd ν cQ CQ CQ' KΛ Klr Cb)
    {e R : ℕ} [NeZero R] {he : e ≤ S.cubeSystem.mT} {D : DomainSeq S.cubeSystem.toScales e he R}
    {hM₁ : 𝔇.c.minimiser.eM₁ ≤ S.cubeSystem.mT + S.cubeSystem.k}
    {W : D.Support 𝔇.c.minimiser.eM₁ hM₁ 𝔇.c.minimiser.R₂}
    {α εB σ : ℝ} {β : ℕ → ℝ} {m : ℕ} (hm : m ≤ S.k) (hαm : 2 * ((L : ℝ) ^ 2 * α) ≤ Cb * ε̄ m)
    (h1 : 1 ≤ P.oldOrder n) (hn : P.oldOrder n < n)
    (hY₁ : ℓ.IsConfigDomain 𝒳 Y₁) (hY₂ : ℓ.IsConfigDomain 𝒳 Y₂) (hY₃ : Cubes.IsConn Y₃)
    (hY : ℓ.HasChainCollars 𝔇.c.boundaryParams ((π).unionSites Y₁) ((π).unionSites Y₂)
      ((π).unionSites Y₃) Y)
    (hec : 𝔇.c.eMc ≤ e) (hsize : S.cubeSystem.eM ≤ e ∨ restrict W.sites U = 1) (hsep : 27 ≤ R)
    (hW : Y ⊆ W.sites) (hΩ : ∀ i, (newSeq).Ω i ∩ Y ⊆ D.Ω i)
    (hreg : restrict W.sites U ∈ regularFields D W.sites 𝔇.c.hG 𝔇.c.minimiser.a₀v)
    (hax : D.IsAxialGauge (TransportRule.mean S.cubeSystem.toScales 𝔇.c.hr 𝔇.c.hG) 𝔇.c.hr U)
    (hcrit : IsStationary D W.sites 𝔇.c.hG (restrict W.sites U))
    (hp : (D.truncate n).HasSmallPlaquettesOn W.sites U α) (hα : 0 ≤ α)
    (hεB : 0 ≤ εB) (hεBa : Kd.Cd' * εB ≤ 𝔇.c.minimiser.a₁v)
    (hV : IsRegularData 𝔇.c.hr D W.sites (Data.averages 𝔇.c.hr U) εB) (hσ : 0 ≤ σ) (hβ₀ : 0 ≤ β 0)
    (hβm : MonotoneOn β (Set.Iic n)) (hsmall : Klr * (α + β n + σ) ≤ 1) :
    h𝒳.IsChainBase 𝔇.c.boundaryParams 𝔇.hL ν Y₁ Y₂ Y₃ Y
      (D.layerPolydiscC G Y Kd.δ₂ n σ β (Kd.Cd * εB))
      (D.layerPolydisc G Y Kd.δ₂ n σ β (Kd.Cd * εB)) U
      (D.backgroundForm 𝔇.c.hG W.sites (Data.averages 𝔇.c.hr U) U (Kd.Cd * εB) Kd.B₆) KΛ
      (2 * (L : ℝ) ^ 2 * CQ * α) (Klr * (α + β n)) :=
  h.isLayerConstants.layer_representative (𝔟 := 𝔇.c.boundaryParams)
    𝔇.c.isOfMinimiser_boundaryParams (h.L_le_R n ℓ.ord_le) h1 hn hY₁ hY₂ hY₃ hY hec hsize hsep hW hΩ
    hreg hax hcrit hp hα (hαm.trans (h.le_threshold m hm)) hεB hεBa hV hσ hβ₀ hβm hsmall

/-- **Core `lem:layer-representative`, the first statement, at the backgrounds of a run**: let `U`
be the background of a label of an order `m ≥ n` for data which has a history and at which
`χ_m(Ω_m)` does not vanish, `ε_B ≥ δ̄_m` with `C'_d ε_B ≤ a^v_1`, and let `σ ≥ 0` and
`0 ≤ β_0 ≤ … ≤ β_n` satisfy `K_lr(K_b ε̄_n + β_n + σ) ≤ 1`.  Then `U` and `e^{ia₀𝓗(𝔟_B)}U`, with the
function `𝓗` of the sequence of the label, form a base for the chain with the constants
`2L²C_Q K_b ε̄_n` and `K_lr(K_b ε̄_n + β_n)`, for the rows `B` in `𝔤^c` with `‖B(c)‖ ≤ C_d ε_B`
which satisfy `eq:layer-weighted-data`.  Here `K_b ≥ 0` is a bound of the number of
`prop:history-regular`, whose two parts hold along the run and give all hypotheses on the
background. -/
theorem layer_representative_of_history {Kb εB σ : ℝ} {β : ℕ → ℝ}
    (h : S.HasLayerConstants 𝔇 Kd ν cQ CQ CQ' KΛ Klr (2 * ((L : ℝ) ^ 2 * Kb)))
    {Hc : HistoryPlaquetteConstants} (hR : S.IsRunData 𝔇) (hH : S.HasRegularHistories 𝔇)
    (hP : S.HasPlaquetteHistories 𝔇 Hc) (hb : 0 ≤ Kb) (hHb : Hc.Kb 𝔇.c.minimiser.B₃ ≤ Kb)
    {m : ℕ} {ℓ' : Label S.cubeSystem m} (h1 : 1 ≤ P.oldOrder n) (hn : P.oldOrder n < n)
    (hY₁ : ℓ.IsConfigDomain 𝒳 Y₁) (hY₂ : ℓ.IsConfigDomain 𝒳 Y₂) (hY₃ : Cubes.IsConn Y₃)
    (hY : ℓ.HasChainCollars 𝔇.c.boundaryParams ((π).unionSites Y₁) ((π).unionSites Y₂)
      ((π).unionSites Y₃) Y)
    (hm : n ≤ m) (hW : Y ⊆ ℓ'.supportPlus) (hΩ : ∀ i, (newSeq).Ω i ∩ Y ⊆ ℓ'.Ω i)
    (hU : U = ℓ'.backgroundField 𝔇.c.cubeTest 𝔇.c.𝔱 V) (T : ℓ'.Formation)
    (hV : T.HasHistory 𝔇.c.historyNumbers V) (hχ : 𝔇.c.historyTests.labelTest ℓ' (V m) ≠ 0)
    (hδB : 𝔇.δ m ≤ εB) (hεBa : Kd.Cd' * εB ≤ 𝔇.c.minimiser.a₁v) (hσ : 0 ≤ σ) (hβ₀ : 0 ≤ β 0)
    (hβm : MonotoneOn β (Set.Iic n)) (hsmall : Klr * (Kb * ε̄ n + β n + σ) ≤ 1) :
    h𝒳.IsChainBase 𝔇.c.boundaryParams 𝔇.hL ν Y₁ Y₂ Y₃ Y
      (ℓ'.toDomainSeq.layerPolydiscC G Y Kd.δ₂ n σ β (Kd.Cd * εB))
      (ℓ'.toDomainSeq.layerPolydisc G Y Kd.δ₂ n σ β (Kd.Cd * εB)) U
      (ℓ'.toDomainSeq.backgroundForm 𝔇.c.hG ℓ'.supportPlus (Data.averages 𝔇.c.hr U) U
        (Kd.Cd * εB) Kd.B₆) KΛ
      (2 * (L : ℝ) ^ 2 * CQ * (Kb * ε̄ n)) (Klr * (Kb * ε̄ n + β n)) := by
  have hpos (j : ℕ) : 0 ≤ ε̄ j := (AdmissibleConstants.cascadeBackgroundThreshold_pos
    PC.odd_L.pos (S.ref_pos j) (S.ref_lt_one j)).le
  have hL₂ : (2 : ℝ) ≤ L := by exact_mod_cast (by norm_num : 2 ≤ 28).trans 𝔇.hL
  refine h.isLayerConstants.layer_representative_of_historyRegular (𝔟 := 𝔇.c.boundaryParams)
    (β₀ := PC.β₀) (H := 𝔇.c.historyNumbers) 𝔇.c.isOfMinimiser_boundaryParams (h.L_le_R n ℓ.ord_le)
    h1 hn hY₁ hY₂ hY₃ hY hm hW hΩ hU rfl hP.2.usesMeanTransports (hH.historyRegular hR)
    (fun j hj ↦ h.δ_le j (hj.trans ℓ'.ord_le)) ?_ T hV hχ hb (fun j _ ↦ hpos j)
    (fun i j hij hj ↦ hP.2.cascadeBackgroundThreshold_growth hij hj) ?_ ?_
    ((hR.δ_pos m).le.trans hδB) (fun j hj ↦ (hH.δ_le hR hj).trans hδB) hεBa hσ hβ₀ hβm hsmall
  · exact (hP.historyLayerPlaquettes hR).mono fun j _ ↦ mul_le_mul_of_nonneg_right hHb (hpos j)
  · exact (by linarith [PC.toTubeClass.β₀_le_one] : 1 + PC.β₀ ≤ 2).trans
      (hL₂.trans (le_self_pow₀ (one_le_two.trans hL₂) two_ne_zero))
  · refine le_of_eq_of_le ?_ (h.le_threshold n ℓ.ord_le)
    change 2 * ((L : ℝ) ^ 2 * (Kb * ε̄ n)) = _
    ring

/-- **Core `lem:layer-representative` at the backgrounds of a run, for rows bounded layer by layer**
(the last statement of the lemma): let `U` be the background of a label of an order `m ≥ n` for
data which has a history and at which `χ_m(Ω_m)` does not vanish, and let `β'_0 ≤ β'_1 ≤ …` be
numbers with `β'_{l'} ≤ 2^{l' - l} β'_l` for `l ≤ l'` and `K_lr β'_n ≤ ¼`.  Then `U` and
`e^{ia₀𝓗(𝔟_B)}U` form a base for the chain with the constants `2L²C_Q K_b ε̄_n` and
`K_lr(K_b ε̄_n + 2β'_n)`, for the rows of `eq:layer-weighted-data` with `ε_B = δ̄_m`, `σ = C_d δ̄_m`
and `β_i = 2β'_i`; and all rows `B` in `𝔤^c` with `‖B‖_∞ ≤ C_d δ̄_m` and `‖B(c)‖ ≤ β'_l` on the
bonds `c` of each layer `l` are among them. -/
theorem layer_representative_of_history_layerwise {Kb : ℝ} {β' : ℕ → ℝ}
    (h : S.HasLayerConstants 𝔇 Kd ν cQ CQ CQ' KΛ Klr (2 * ((L : ℝ) ^ 2 * Kb)))
    (hN : S.HasLayerRepresentativeNumbers 𝔇 Kd Klr Kb)
    {Hc : HistoryPlaquetteConstants} (hR : S.IsRunData 𝔇) (hH : S.HasRegularHistories 𝔇)
    (hP : S.HasPlaquetteHistories 𝔇 Hc) (hb : 0 ≤ Kb) (hHb : Hc.Kb 𝔇.c.minimiser.B₃ ≤ Kb)
    {m : ℕ} {ℓ' : Label S.cubeSystem m} (h1 : 1 ≤ P.oldOrder n) (hn : P.oldOrder n < n)
    (hY₁ : ℓ.IsConfigDomain 𝒳 Y₁) (hY₂ : ℓ.IsConfigDomain 𝒳 Y₂) (hY₃ : Cubes.IsConn Y₃)
    (hY : ℓ.HasChainCollars 𝔇.c.boundaryParams ((π).unionSites Y₁) ((π).unionSites Y₂)
      ((π).unionSites Y₃) Y)
    (hm : n ≤ m) (hW : Y ⊆ ℓ'.supportPlus) (hΩ : ∀ i, (newSeq).Ω i ∩ Y ⊆ ℓ'.Ω i)
    (hU : U = ℓ'.backgroundField 𝔇.c.cubeTest 𝔇.c.𝔱 V) (T : ℓ'.Formation)
    (hV : T.HasHistory 𝔇.c.historyNumbers V) (hχ : 𝔇.c.historyTests.labelTest ℓ' (V m) ≠ 0)
    (hmono : Monotone β') (htwo : ∀ l l', l ≤ l' → β' l' ≤ 2 ^ (l' - l) * β' l)
    (hsmall : Klr * β' n ≤ 1 / 4) :
    h𝒳.IsChainBase 𝔇.c.boundaryParams 𝔇.hL ν Y₁ Y₂ Y₃ Y
        (ℓ'.toDomainSeq.layerPolydiscC G Y Kd.δ₂ n (Kd.Cd * 𝔇.δ m) (fun i ↦ 2 * β' i)
          (Kd.Cd * 𝔇.δ m))
        (ℓ'.toDomainSeq.layerPolydisc G Y Kd.δ₂ n (Kd.Cd * 𝔇.δ m) (fun i ↦ 2 * β' i)
          (Kd.Cd * 𝔇.δ m)) U
        (ℓ'.toDomainSeq.backgroundForm 𝔇.c.hG ℓ'.supportPlus (Data.averages 𝔇.c.hr U) U
          (Kd.Cd * 𝔇.δ m) Kd.B₆) KΛ
        (2 * (L : ℝ) ^ 2 * CQ * (Kb * ε̄ n)) (Klr * (Kb * ε̄ n + 2 * β' n)) ∧
      ∀ B ∈ rowPolydiscC G _ (Kd.Cd * 𝔇.δ m), (∀ c, ‖B c‖ ≤ β' c.scale) →
        B ∈ ℓ'.toDomainSeq.layerPolydiscC G Y Kd.δ₂ n (Kd.Cd * 𝔇.δ m) (fun i ↦ 2 * β' i)
          (Kd.Cd * 𝔇.δ m) := by
  have hβ₀ : 0 ≤ β' 0 := by
    have h₁ := hmono (Nat.zero_le 1)
    have h₂ := htwo 0 1 (Nat.zero_le 1)
    norm_num at h₂
    linarith
  refine ⟨h.layer_representative_of_history hR hH hP hb hHb h1 hn hY₁ hY₂ hY₃ hY hm hW hΩ hU T hV hχ
    le_rfl (hN.Cd'_mul_δ_le m ℓ'.ord_le) (mul_nonneg Kd.Cd_nonneg (hR.δ_pos m).le)
    (mul_nonneg zero_le_two hβ₀) (fun i _ j _ hij ↦ mul_le_mul_of_nonneg_left (hmono hij)
      zero_le_two) ?_, fun B hB hbd ↦ ?_⟩
  · linarith [hN.Klr_mul_Kb_le n ℓ.ord_le, hN.Klr_mul_Cd_le m ℓ'.ord_le]
  · have hle : 𝔇.c.eMc ≤ S.cubeSystem.eM := 𝔇.c.boundaryParams.eMc_le_eM
    refine DomainSeq.mem_layerPolydiscC_of_layerwise Kd.δ₂_pos ?_ ?_ hB hbd hmono htwo Y n
    · exact S.cubeSystem.mul_L_le_mul_pow (by norm_num)
        (by have := 𝔇.c.boundaryParams.eMc_add_two_le; omega)
    · refine hN.summationR1_le.trans ?_
      exact_mod_cast (Nat.pow_le_pow_right S.cubeSystem.L_pos hle).trans
        (Nat.le_mul_of_pos_left _ (by norm_num))

end HasLayerConstants

end ParameterConstants.TubeSetting

namespace PreCouplingConstants

variable {L : ℕ} {rG : ℝ} {K : MinimiserConstants G rG L} {eMc : ℕ}

open ParameterConstants.TubeSetting in
/-- **Run data have the numbers of `lem:layer-representative` for small `γ`** (Core
`lem:layer-representative`, `sec:constants`): for the numbers `K` of `thm:minimiser`, `Kd` of
`thm:background-field` and a block size `M_c` with `r₁(½, δ₂/2) ≤ M_c`, all `K_lr` and `K_b` and all
constants `C` before `γ`, for all small `γ` all run data of the tubes with these numbers have the
conditions `HasLayerRepresentativeNumbers`.  The condition on `M_c` holds for all large `M_c`
(`eventually_summationR1_le_mul_pow`), and at the numbers of the construction
(`ZeroCouplingSetting.exists_eventually_chainLayerRunConstants`). -/
theorem eventually_hasLayerRepresentativeNumbers {Kd : BackgroundFieldNumbers}
    (hr₁ : summationR1 L (1 / 2) (Kd.δ₂ / 2) ≤ (L : ℝ) ^ eMc) (C : PreCouplingConstants L)
    (O : OldTestsConstants) (Klr Kb : ℝ) :
    C.EventuallyForallTubeSettings fun _ S ↦ ∀ 𝔇 : RunData S.cubeSystem G,
      S.IsRunData 𝔇 → 𝔇.HasPreCouplingNumbers K eMc O →
        S.HasLayerRepresentativeNumbers 𝔇 Kd Klr Kb := by
  filter_upwards [C.eventually_cascadeBackgroundThreshold_ref
      (eventually_const_mul_le_nhds_zero (Klr * Kb) (by norm_num : (0 : ℝ) < 1 / 4)),
    C.eventually_cascadeThreshold_ref (eventually_const_mul_le_nhds_zero Kd.Cd' K.a₁v_pos),
    C.eventually_cascadeThreshold_ref
      (eventually_const_mul_le_nhds_zero (Klr * Kd.Cd) (by norm_num : (0 : ℝ) < 1 / 4))]
    with γ hε hδ hδ' hγ S 𝔇 h𝔇 hnum
  exact
    { Cd'_mul_δ_le := fun n _ ↦ by
        rw [h𝔇.δ_eq, hnum.a₁v_eq]
        exact hδ hγ S n
      Klr_mul_Kb_le := fun n _ ↦ by
        rw [← mul_assoc]
        exact hε hγ S n
      Klr_mul_Cd_le := fun n _ ↦ by
        rw [h𝔇.δ_eq, ← mul_assoc]
        exact hδ' hγ S n
      summationR1_le := by
        rw [hnum.eMc_eq]
        exact hr₁ }

end PreCouplingConstants

end CoreLean.WilsonLoop
