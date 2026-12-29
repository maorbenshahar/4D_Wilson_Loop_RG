module

public import CoreLean.WilsonLoop.Core.LayerBaseHistory
public import CoreLean.WilsonLoop.Proof.ChainLayerRunNumbers
public import CoreLean.WilsonLoop.Proof.HistoryBlockRun
public import CoreLean.WilsonLoop.Proof.PlaquetteHistories

/-!
# The bases of the chain along the runs — `lem:root-base`, `lem:layer-base`

Core `lem:root-base` and `lem:layer-base` ask that the constant of the data, or `ε₁ = 2L²α` for the
bound `α` of the plaquettes in the layers, be at most
`min {2c₂, ε_⋆, c_Q, (8C'_Q)⁻¹, a^v_1 R₂ M₁/(54M)}` (`MinimiserConstants.layerBaseThreshold`).
Along a run these constants are multiples of the numbers `ε̄_n` of `lem:cascade-factor`, which are
small with `γ`.  So for small `γ` the two lemmas hold along the runs of the construction, at the
numbers `Kd`, `ν` and `M_c` of the chain
(`ZeroCouplingSetting.exists_eventually_chainLayerRunConstants`).

## Main definitions

* `ParameterConstants.TubeSetting.HasLayerConstants`: the run data have the constants of the bases,
  and the multiples `C_b ε̄_n` satisfy the bound.

## Main statements

* `PreCouplingConstants.eventually_hasLayerConstants`: run data have the constants for small `γ`.
* `ParameterConstants.TubeSetting.HasLayerConstants.root_base`, `.layer_base`: `lem:root-base` and
  `lem:layer-base`(i), (ii) along a run.
* `ParameterConstants.TubeSetting.HasLayerConstants.layer_base_of_history`: the last statement of
  `lem:layer-base` along a run, with no hypothesis on the background.

## References

Core `lem:root-base`, `lem:layer-base`, `prop:history-regular`, `lem:cascade-factor`,
`sec:constants`; [WL] `app:constants`.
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

/-- **The run data have the constants of the bases of the chain** (Core `lem:root-base`,
`lem:layer-base`), for the numbers `Kd` of `thm:background-field`, `ν` of the flows, the constants
`c_Q`, `C_Q`, `C'_Q`, `K_Λ`, `K_lr` and a factor `C_b`, which stands for `2L²K_b` in the last
statement of `lem:layer-base`.  Run data of the construction have them for small `γ`
(`PreCouplingConstants.eventually_hasLayerConstants`). -/
structure HasLayerConstants (S : PC.TubeSetting) (𝔇 : RunData S.cubeSystem G)
    (Kd : BackgroundFieldNumbers) (ν : FlowNumbers) (cQ CQ CQ' KΛ Klr Cb : ℝ) : Prop where
  /-- The numbers are constants of the bases at the numbers of the run data. -/
  isLayerConstants :
    𝔇.c.minimiser.IsLayerConstants 𝔇.c.hr 𝔇.c.hG Kd ν 𝔇.c.eMc cQ CQ CQ' KΛ Klr
  /-- `C_b ε̄_n ≤ min {2c₂, ε_⋆, c_Q, (8C'_Q)⁻¹, a^v_1 R₂ M₁/(54M)}`. -/
  le_threshold : ∀ n ≤ S.k,
    Cb * PC.admissibleConstants.cascadeBackgroundThreshold L S.ref n ≤
      𝔇.c.minimiser.layerBaseThreshold Kd 𝔇.c.eMc cQ CQ' S.cubeSystem.M
  /-- `δ̄_n ≤ a^v_1`. -/
  δ_le : ∀ n ≤ S.k, 𝔇.δ n ≤ 𝔇.c.minimiser.a₁v
  /-- `R_n ≥ L`. -/
  L_le_R : ∀ n ≤ S.k, L ≤ S.cubeSystem.R n

/-- **`ε̄_i ≤ ε̄_j ≤ (1 + β₀)(j - i)^{1/2} ε̄_i` for `i < j ≤ k` along a run** (Core
`lem:cascade-factor`(i), for the family `ε̄`). -/
theorem IsHistoryRegularNumbers.cascadeBackgroundThreshold_growth {S : PC.TubeSetting}
    {𝔇 : RunData S.cubeSystem G} {Hc : HistoryRegularConstants}
    (h : S.IsHistoryRegularNumbers 𝔇 Hc) {i j : ℕ} (hij : i < j) (hj : j ≤ S.k) :
    PC.admissibleConstants.cascadeBackgroundThreshold L S.ref i ≤
        PC.admissibleConstants.cascadeBackgroundThreshold L S.ref j ∧
      PC.admissibleConstants.cascadeBackgroundThreshold L S.ref j ≤
        (1 + PC.β₀) * √((j : ℝ) - i) *
          PC.admissibleConstants.cascadeBackgroundThreshold L S.ref i := by
  refine ⟨h.cascadeBackgroundThreshold_le hij.le, ?_⟩
  rw [AdmissibleConstants.cascadeBackgroundThreshold_eq_couplingThreshold (S.ref_pos _)
      (S.ref_lt_one _), AdmissibleConstants.cascadeBackgroundThreshold_eq_couplingThreshold
      (S.ref_pos _) (S.ref_lt_one _), ← Nat.cast_sub hij.le]
  refine S.couplingThreshold_ref_le_mul_sqrt (mul_nonneg (zero_le_one.trans
    (AdmissibleConstants.one_le_cascadeCoeff PC.odd_L.pos)) PC.A₀_pos.le) ?_ hij hj
  exact add_nonneg (add_nonneg PC.p₀_nonneg (AdmissibleConstants.cascadeExponent_nonneg _))
    zero_le_one

namespace HasLayerConstants

variable {S : PC.TubeSetting} {𝔇 : RunData S.cubeSystem G} {Kd : BackgroundFieldNumbers}
  {ν : FlowNumbers} {cQ CQ CQ' KΛ Klr Cb : ℝ}
  (h : S.HasLayerConstants 𝔇 Kd ν cQ CQ CQ' KΛ Klr Cb)
  {n : ℕ} {ℓ : Label S.cubeSystem n} {P : OperationParams}
  {𝒳 : Finset (Finset (S.cubeSystem.pi n ℓ.ord_le).Idx)} {h𝒳 : ℓ.AreSmallOld P 𝒳}
  {Y₁ Y₂ Y₃ : Finset (S.cubeSystem.pi n ℓ.ord_le).Idx} {Y : Finset (Site S.cubeSystem.size)}
  {e R : ℕ} [NeZero R] {he : e ≤ S.cubeSystem.mT} {D : DomainSeq S.cubeSystem.toScales e he R}
  {hM₁ : 𝔇.c.minimiser.eM₁ ≤ S.cubeSystem.mT + S.cubeSystem.k}
  {W : D.Support 𝔇.c.minimiser.eM₁ hM₁ 𝔇.c.minimiser.R₂}
  {U : GField G S.cubeSystem.size} {V : Data G S.cubeSystem.toScales}
include h

local notation "π" => S.cubeSystem.pi n ℓ.ord_le
local notation "newSeq" => chainNewSeq h𝒳 𝔇.hL
local notation "ε̄" => PC.admissibleConstants.cascadeBackgroundThreshold L S.ref

/-- **Core `lem:root-base` along a run**: for data regular with a constant `ε ≤ C_b ε̄_m`, `m ≤ k`,
the minimal configuration `U` in the axial gauge and `e^{ia₀𝓗(𝔟_B)}U` form a base for the chain with
the constants `C_Q ε` and `C'_Q ε`, and the two bounds on the whole of `Y` hold. -/
theorem root_base {ε : ℝ} {m : ℕ} (hm : m ≤ S.k) (hεm : ε ≤ Cb * ε̄ m)
    (h1 : 1 ≤ P.oldOrder n) (hn : P.oldOrder n < n)
    (hY₁ : ℓ.IsConfigDomain 𝒳 Y₁) (hY₂ : ℓ.IsConfigDomain 𝒳 Y₂) (hY₃ : Cubes.IsConn Y₃)
    (hY : ℓ.HasChainCollars 𝔇.c.boundaryParams ((π).unionSites Y₁) ((π).unionSites Y₂)
      ((π).unionSites Y₃) Y)
    (hec : 𝔇.c.eMc ≤ e) (hsize : S.cubeSystem.eM ≤ e ∨ V = 1 ∨ restrict W.sites U = 1)
    (hsep : 27 ≤ R) (hW : Y ⊆ W.sites) (hΩ : ∀ i, (newSeq).Ω i ∩ Y ⊆ D.Ω i) (hε : 0 ≤ ε)
    (hV : IsRegularData 𝔇.c.hr D W.sites V ε)
    (hU : restrict W.sites U = axialMinimiser 𝔇.c.hr D W.sites 𝔇.c.hG
      (TransportRule.mean S.cubeSystem.toScales 𝔇.c.hr 𝔇.c.hG) 𝔇.c.minimiser.a₀v
      𝔇.c.minimiser.a₁v V) :
    h𝒳.IsChainBase 𝔇.c.boundaryParams 𝔇.hL ν Y₁ Y₂ Y₃ Y (rowPolydiscC G _ (Kd.Cd * ε))
        (rowPolydisc G _ (Kd.Cd * ε)) U
        (D.backgroundForm 𝔇.c.hG W.sites V U (Kd.Cd * ε) Kd.B₆) KΛ (CQ * ε) (CQ' * ε) ∧
      restrict Y U ∈ regularFields (newSeq) Y 𝔇.c.hG (𝔇.c.minimiser.B₃ * ε) ∧
      ∀ B ∈ rowPolydiscC G _ (Kd.Cd * ε), ∀ x ∈ Y,
        unitNorm U.toConfig (D.backgroundForm 𝔇.c.hG W.sites V U (Kd.Cd * ε) Kd.B₆ B)
          ((newSeq).spacingAt x) x ≤ CQ' * ε := by
  obtain ⟨-, hεs, hεq, hεg, hεM⟩ :=
    MinimiserConstants.le_layerBaseThreshold_iff.1 (hεm.trans (h.le_threshold m hm))
  exact h.isLayerConstants.root_base (𝔟 := 𝔇.c.boundaryParams) 𝔇.c.isOfMinimiser_boundaryParams
    (h.L_le_R n ℓ.ord_le) h1 hn hY₁ hY₂ hY₃ hY hec hsize hsep hW hΩ hε hεq hεg hεM
    (𝔇.c.isOfMinimiser_boundaryParams.Cd'_mul_le_of_le_εStar hεs) hV hU

/-- **Core `lem:layer-base`(i), (ii) along a run**: let `U ∈ 𝔘(a^v_0)` be stationary for the
sequence `D` and in its axial gauge, with the bound `eq:layer-base` for a number `α ≥ 0` with
`2L²α ≤ C_b ε̄_m`, `m ≤ k`.  Then `U` is the minimal configuration in the axial gauge of the shorter
sequence for its own averages, which are regular with `ε₁ = 2L²α`, and `U` and `e^{ia₀𝓗(𝔟_B)}U` form
a base for the chain with the constants `C_Q ε₁` and `C'_Q ε₁`, and so do `U` and `U`. -/
theorem layer_base {α : ℝ} {m : ℕ} (hm : m ≤ S.k) (hαm : 2 * ((L : ℝ) ^ 2 * α) ≤ Cb * ε̄ m)
    (h1 : 1 ≤ P.oldOrder n) (hn : P.oldOrder n < n)
    (hY₁ : ℓ.IsConfigDomain 𝒳 Y₁) (hY₂ : ℓ.IsConfigDomain 𝒳 Y₂) (hY₃ : Cubes.IsConn Y₃)
    (hY : ℓ.HasChainCollars 𝔇.c.boundaryParams ((π).unionSites Y₁) ((π).unionSites Y₂)
      ((π).unionSites Y₃) Y)
    (hec : 𝔇.c.eMc ≤ e) (hsize : S.cubeSystem.eM ≤ e ∨ restrict W.sites U = 1) (hsep : 27 ≤ R)
    (hW : Y ⊆ W.sites) (hΩ : ∀ i, (newSeq).Ω i ∩ Y ⊆ D.Ω i)
    (hreg : restrict W.sites U ∈ regularFields D W.sites 𝔇.c.hG 𝔇.c.minimiser.a₀v)
    (hax : D.IsAxialGauge (TransportRule.mean S.cubeSystem.toScales 𝔇.c.hr 𝔇.c.hG) 𝔇.c.hr U)
    (hcrit : IsStationary D W.sites 𝔇.c.hG (restrict W.sites U))
    (hp : (D.truncate n).HasSmallPlaquettesOn W.sites U α) (hα : 0 ≤ α) :
    IsRegularData 𝔇.c.hr (D.truncate n) W.sites (Data.averages 𝔇.c.hr U)
        (2 * ((L : ℝ) ^ 2 * α)) ∧
      restrict W.sites U = axialMinimiser 𝔇.c.hr (D.truncate n) W.sites 𝔇.c.hG
        (TransportRule.mean S.cubeSystem.toScales 𝔇.c.hr 𝔇.c.hG) 𝔇.c.minimiser.a₀v
        𝔇.c.minimiser.a₁v (Data.averages 𝔇.c.hr U) ∧
      h𝒳.IsChainBase 𝔇.c.boundaryParams 𝔇.hL ν Y₁ Y₂ Y₃ Y
        (rowPolydiscC G _ (Kd.Cd * (2 * ((L : ℝ) ^ 2 * α))))
        (rowPolydisc G _ (Kd.Cd * (2 * ((L : ℝ) ^ 2 * α)))) U
        ((D.truncate n).backgroundForm 𝔇.c.hG W.sites (Data.averages 𝔇.c.hr U) U
          (Kd.Cd * (2 * ((L : ℝ) ^ 2 * α))) Kd.B₆) KΛ
        (CQ * (2 * ((L : ℝ) ^ 2 * α))) (CQ' * (2 * ((L : ℝ) ^ 2 * α))) ∧
      h𝒳.IsChainBase 𝔇.c.boundaryParams 𝔇.hL ν Y₁ Y₂ Y₃ Y
        (rowPolydiscC G (LBond (D.truncate n).toSeqDom) (Kd.Cd * (2 * ((L : ℝ) ^ 2 * α))))
        (rowPolydisc G _ (Kd.Cd * (2 * ((L : ℝ) ^ 2 * α)))) U 0 KΛ
        (CQ * (2 * ((L : ℝ) ^ 2 * α))) (CQ' * (2 * ((L : ℝ) ^ 2 * α))) :=
  h.isLayerConstants.layer_base (𝔟 := 𝔇.c.boundaryParams) 𝔇.c.isOfMinimiser_boundaryParams
    (h.L_le_R n ℓ.ord_le) h1 hn hY₁ hY₂ hY₃ hY hec hsize hsep hW hΩ hreg hax hcrit hp hα
    (hαm.trans (h.le_threshold m hm))

omit h in
/-- **Core `lem:layer-base`, last statement, along a run**: at the background `U` of a label of an
order `m ≥ n` for data which has a history and at which `χ_m(Ω_m)` does not vanish, `eq:layer-base`
holds with `α = K_b ε̄_n`, and `U` and `e^{ia₀𝓗(𝔟_B)}U` form a base for the chain with the constants
`2L²K_b C_Q ε̄_n` and `2L²K_b C'_Q ε̄_n`.  Here `K_b ≥ 0` is a bound of the number of
`prop:history-regular`, whose two parts hold along the run (`TubeSetting.HasRegularHistories`,
`TubeSetting.HasPlaquetteHistories`).  The properties of the background which the lemma asks are
consequences of the part (i). -/
theorem layer_base_of_history {Kb : ℝ}
    (h : S.HasLayerConstants 𝔇 Kd ν cQ CQ CQ' KΛ Klr (2 * ((L : ℝ) ^ 2 * Kb)))
    {Hc : HistoryPlaquetteConstants} (hR : S.IsRunData 𝔇) (hH : S.HasRegularHistories 𝔇)
    (hP : S.HasPlaquetteHistories 𝔇 Hc) (hb : 0 ≤ Kb) (hHb : Hc.Kb 𝔇.c.minimiser.B₃ ≤ Kb)
    {m : ℕ} {ℓ' : Label S.cubeSystem m} (h1 : 1 ≤ P.oldOrder n) (hn : P.oldOrder n < n)
    (hY₁ : ℓ.IsConfigDomain 𝒳 Y₁) (hY₂ : ℓ.IsConfigDomain 𝒳 Y₂) (hY₃ : Cubes.IsConn Y₃)
    (hY : ℓ.HasChainCollars 𝔇.c.boundaryParams ((π).unionSites Y₁) ((π).unionSites Y₂)
      ((π).unionSites Y₃) Y)
    (hm : n ≤ m) (hW : Y ⊆ ℓ'.supportPlus) (hΩ : ∀ i, (newSeq).Ω i ∩ Y ⊆ ℓ'.Ω i)
    (hU : U = ℓ'.backgroundField 𝔇.c.cubeTest 𝔇.c.𝔱 V) (T : ℓ'.Formation)
    (hV : T.HasHistory 𝔇.c.historyNumbers V) (hχ : 𝔇.c.historyTests.labelTest ℓ' (V m) ≠ 0) :
    (ℓ'.toDomainSeq.truncate n).HasSmallPlaquettesOn ℓ'.supportPlus U (Kb * ε̄ n) ∧
      h𝒳.IsChainBase 𝔇.c.boundaryParams 𝔇.hL ν Y₁ Y₂ Y₃ Y
        (rowPolydiscC G _ (Kd.Cd * (2 * ((L : ℝ) ^ 2 * (Kb * ε̄ n)))))
        (rowPolydisc G _ (Kd.Cd * (2 * ((L : ℝ) ^ 2 * (Kb * ε̄ n))))) U
        ((ℓ'.toDomainSeq.truncate n).backgroundForm 𝔇.c.hG ℓ'.supportPlus
          (Data.averages 𝔇.c.hr U) U (Kd.Cd * (2 * ((L : ℝ) ^ 2 * (Kb * ε̄ n)))) Kd.B₆) KΛ
        (2 * (L : ℝ) ^ 2 * Kb * CQ * ε̄ n) (2 * (L : ℝ) ^ 2 * Kb * CQ' * ε̄ n) := by
  have hpos (j : ℕ) : 0 ≤ ε̄ j := (AdmissibleConstants.cascadeBackgroundThreshold_pos
    PC.odd_L.pos (S.ref_pos j) (S.ref_lt_one j)).le
  have hL₂ : (2 : ℝ) ≤ L := by exact_mod_cast (by norm_num : 2 ≤ 28).trans 𝔇.hL
  refine h.isLayerConstants.layer_base_of_historyRegular (𝔟 := 𝔇.c.boundaryParams) (β₀ := PC.β₀)
    (H := 𝔇.c.historyNumbers) 𝔇.c.isOfMinimiser_boundaryParams (h.L_le_R n ℓ.ord_le) h1 hn hY₁ hY₂
    hY₃ hY hm hW hΩ hU rfl hP.2.usesMeanTransports (hH.historyRegular hR)
    (fun j hj ↦ h.δ_le j (hj.trans ℓ'.ord_le)) ?_ T hV hχ hb (fun j _ ↦ hpos j)
    (fun i j hij hj ↦ hP.2.cascadeBackgroundThreshold_growth hij hj) ?_ ?_
  · exact (hP.historyLayerPlaquettes hR).mono fun j _ ↦ mul_le_mul_of_nonneg_right hHb (hpos j)
  · exact (by linarith [PC.toTubeClass.β₀_le_one] : 1 + PC.β₀ ≤ 2).trans
      (hL₂.trans (le_self_pow₀ (one_le_two.trans hL₂) two_ne_zero))
  · refine le_of_eq_of_le ?_ (h.le_threshold n ℓ.ord_le)
    change 2 * ((L : ℝ) ^ 2 * (Kb * ε̄ n)) = _
    ring

end HasLayerConstants

end ParameterConstants.TubeSetting

namespace PreCouplingConstants

variable {L : ℕ} {rG : ℝ} {K : MinimiserConstants G rG L} {hrG : G.IsLogRadius rG} {hG : G.LieInput}

open ParameterConstants.TubeSetting in
/-- **Run data have the constants of the bases for small `γ`** (Core `lem:root-base`,
`lem:layer-base`, `sec:constants`): for constants of the bases at numbers `K` of `thm:minimiser`,
`Kd`, `ν` and a block size `M_c`, for all constants `C` before `γ` and every factor `C_b`, for all
small `γ` all run data of the tubes with these numbers have `C_b ε̄_n` below the bound
`min {2c₂, ε_⋆, c_Q, (8C'_Q)⁻¹, a^v_1 R₂ M₁/(54M)}` at every order `n ≤ k`.  The bound is positive
and depends on numbers which are chosen before `γ`, the block size `M = L^m` among them. -/
theorem eventually_hasLayerConstants {Kd : BackgroundFieldNumbers} {ν : FlowNumbers} {eMc : ℕ}
    {cQ CQ CQ' KΛ Klr : ℝ} (h : K.IsLayerConstants hrG hG Kd ν eMc cQ CQ CQ' KΛ Klr)
    (C : PreCouplingConstants L) (O : OldTestsConstants) (Cb : ℝ) :
    C.EventuallyForallTubeSettings fun _ S ↦ ∀ 𝔇 : RunData S.cubeSystem G,
      S.IsRunData 𝔇 → 𝔇.HasPreCouplingNumbers K eMc O →
        S.HasLayerConstants 𝔇 Kd ν cQ CQ CQ' KΛ Klr Cb := by
  have hM : 0 < L ^ C.m := pow_pos C.odd_L.pos _
  filter_upwards [C.eventually_cascadeBackgroundThreshold_ref
      (eventually_const_mul_le_nhds_zero Cb (h.layerBaseThreshold_pos hM)),
    C.eventually_cascadeThreshold_ref (eventually_le_nhds K.a₁v_pos),
    (eventually_le_R (L : ℝ)).atConstants C] with γ hthr hδ hR hγ S 𝔇 h𝔇 hnum
  exact
    { isLayerConstants := hnum.transport (p := fun _ hr K eMc _ ↦
        K.IsLayerConstants hr hG Kd ν eMc cQ CQ CQ' KΛ Klr) h
      le_threshold := fun n _ ↦ (hthr hγ S n).trans_eq
        (hnum.transport (p := fun _ _ K' eMc' _ ↦ K.layerBaseThreshold Kd eMc cQ CQ' (L ^ C.m) =
          K'.layerBaseThreshold Kd eMc' cQ CQ' (L ^ C.m)) (hr := hrG) rfl)
      δ_le := fun n _ ↦ by
        rw [h𝔇.δ_eq, hnum.a₁v_eq]
        exact hδ hγ S n
      L_le_R := fun n _ ↦ by exact_mod_cast hR hγ S n }

end PreCouplingConstants

end CoreLean.WilsonLoop
