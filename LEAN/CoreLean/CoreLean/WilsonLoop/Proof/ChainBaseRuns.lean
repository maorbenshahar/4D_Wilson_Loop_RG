module

public import CoreLean.WilsonLoop.Core.ChainBaseRunsBackground
public import CoreLean.WilsonLoop.Proof.LayerBaseRuns

/-!
# The bases for the chain at the new backgrounds along the runs

An operation of a run acts on a term with a field `V_n`, and the gauge field of its evaluation pairs
is the new background `U_n`, or a continuation of it from `W⁺ ∪ 𝒵`.  If `U_n ∈ 𝔘(K_α ε̄_n)`, as at
the terms of the runs, then `U_n` and its first representatives `e^{ia₀𝓗(𝔟_B)}U_n` form a base for
the chain on all domains of the chain, for all small couplings (Core,
`Continuum Limit Drafts/BALABAN_CORE.tex`, `def:chain-base`, `lem:layer-base`).  Its constants are
multiples of `ε̄_n`.  The first one is `t = C_R K_α ε̄_n` with `C_R = 2L²C_Q`, and this `C_R` is a
number of `lem:local-reference`(i).

## Main statements

* `ParameterConstants.TubeSetting.HasLayerConstants.isChainBase_newBackground`: the bases.
* `MinimiserConstants.IsLayerConstants.isLocalReferenceConstants_mul`: the number `C_R = 2L²C_Q`.

## References

* Core, `def:chain-base`, `lem:layer-base`, `def:evaluation-pairs`, `lem:local-reference`,
  `sec:constants`.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open RetainedVariational SequenceIndex SupportField Label.AreSmallOld

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}

/-- **The first constant of the bases at the new backgrounds is that of a reference field** (Core,
`lem:local-reference`(i)): at numbers of the bases, `lem:local-reference`(i) holds with the number
`C_R = 2L²C_Q`, for which `C_Q(2L²α) = C_R α`. -/
theorem MinimiserConstants.IsLayerConstants.isLocalReferenceConstants_mul {r : ℝ}
    {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput}
    {Kd : BackgroundFieldNumbers} {ν : FlowNumbers} {eMc : ℕ} {cQ CQ CQ' KΛ Klr : ℝ}
    (h : K.IsLayerConstants hr hG Kd ν eMc cQ CQ CQ' KΛ Klr) :
    K.IsLocalReferenceConstants hG eMc (K.B₃ * cQ) (2 * (L : ℝ) ^ 2 * CQ) := by
  refine h.isLocalReferenceConstants.mono (mul_pos K.B₃_pos h.cQ_pos) le_rfl ?_
  have hL : (1 : ℝ) ≤ L := Nat.one_le_cast.2 K.L_pos
  have hC := h.CQ_pos
  refine (div_le_self hC.le K.one_le_B₃).trans (le_mul_of_one_le_left hC.le ?_)
  nlinarith

namespace ParameterConstants.TubeSetting.HasLayerConstants

variable {PC : ParameterConstants L} {S : PC.TubeSetting} {𝔇 : RunData S.cubeSystem G}
  {Kd : BackgroundFieldNumbers} {ν : FlowNumbers} {cQ CQ CQ' KΛ Klr Kα : ℝ} {n : ℕ}
  {ℓ : Label S.cubeSystem n} {P : OperationParams} {ρ : ℓ.RChoice} {hρ : ρ.TreatsSmallOld P}

local notation "ε̄" => PC.admissibleConstants.cascadeBackgroundThreshold L S.ref

/-- **The bases for the chain at the new backgrounds along a run** (Core, `def:chain-base`,
`lem:layer-base`): let `𝖵^n` be regular with `a^v_1` for the new sequence on `W⁺ ∪ 𝒵`, and let `U`
be a continuation of the new background, which lies in `𝔘(K_α ε̄_n)`.  Then on all domains of the
chain in `W⁺ ∪ 𝒵`, `U` and `e^{ia₀𝓗(𝔟_B)}U` form a base for the chain with the constants
`C_Q(2L²K_α ε̄_n)` and `C'_Q(2L²K_α ε̄_n)`, for the rows `B` in `𝔤^c` with
`‖B(c)‖ ≤ C_d(2L²K_α ε̄_n)`, and so do `U` and `U`.  The run has the constants of the bases for the
factor `C_b = 2L²K_α`, as it has for small couplings
(`PreCouplingConstants.eventually_hasLayerConstants`). -/
theorem isChainBase_newBackground
    (h : S.HasLayerConstants 𝔇 Kd ν cQ CQ CQ' KΛ Klr (2 * ((L : ℝ) ^ 2 * Kα))) (hKα : 0 ≤ Kα)
    (h𝔱 : 𝔇.c.boundaryParams.𝔱 =
      TransportRule.mean S.cubeSystem.toScales 𝔇.c.boundaryParams.hr 𝔇.c.boundaryParams.hG)
    (h1 : 1 ≤ P.oldOrder n) (hn : P.oldOrder n < n) {V : Data G S.cubeSystem.toScales}
    {Vn : GField G (S.cubeSystem.cellNum n)} {U : GField G S.cubeSystem.size}
    (hV : IsRegularData 𝔇.c.boundaryParams.hr (hρ.chainNewSeq 𝔇.hL) (ℓ.chainNewSupport ρ.treated)
      (ρ.newData V Vn) 𝔇.c.boundaryParams.a₁v)
    (hU : restrict (ℓ.chainNewSupport ρ.treated) U =
      ρ.chainNewMember 𝔇.c.boundaryParams 𝔇.hL hρ V Vn)
    (hreg : restrict (ℓ.chainNewSupport ρ.treated) U ∈ regularFields (hρ.chainNewSeq 𝔇.hL)
      (ℓ.chainNewSupport ρ.treated) 𝔇.c.boundaryParams.hG (Kα * ε̄ n))
    {Y₁ Y₂ Y₃ : Finset (S.cubeSystem.pi n ℓ.ord_le).Idx} {Y : Finset (Site S.cubeSystem.size)}
    (hY₁ : ℓ.IsConfigDomain ρ.treated Y₁) (hY₂ : ℓ.IsConfigDomain ρ.treated Y₂)
    (hY₃ : Cubes.IsConn Y₃)
    (hY : ℓ.HasChainCollars 𝔇.c.boundaryParams ((S.cubeSystem.pi n ℓ.ord_le).unionSites Y₁)
      ((S.cubeSystem.pi n ℓ.ord_le).unionSites Y₂) ((S.cubeSystem.pi n ℓ.ord_le).unionSites Y₃) Y)
    (hYW : Y ⊆ ℓ.chainNewSupport ρ.treated) :
    hρ.IsChainBase 𝔇.c.boundaryParams 𝔇.hL ν Y₁ Y₂ Y₃ Y
        (rowPolydiscC G _ (Kd.Cd * (2 * ((L : ℝ) ^ 2 * (Kα * ε̄ n)))))
        (rowPolydisc G _ (Kd.Cd * (2 * ((L : ℝ) ^ 2 * (Kα * ε̄ n))))) U
        (((hρ.chainNewSeq 𝔇.hL).truncate n).backgroundForm 𝔇.c.boundaryParams.hG
          (ℓ.chainNewSupport ρ.treated) (Data.averages 𝔇.c.boundaryParams.hr U) U
          (Kd.Cd * (2 * ((L : ℝ) ^ 2 * (Kα * ε̄ n)))) Kd.B₆) KΛ
        (CQ * (2 * ((L : ℝ) ^ 2 * (Kα * ε̄ n)))) (CQ' * (2 * ((L : ℝ) ^ 2 * (Kα * ε̄ n)))) ∧
      hρ.IsChainBase 𝔇.c.boundaryParams 𝔇.hL ν Y₁ Y₂ Y₃ Y
        (rowPolydiscC G (LBond ((hρ.chainNewSeq 𝔇.hL).truncate n).toSeqDom)
          (Kd.Cd * (2 * ((L : ℝ) ^ 2 * (Kα * ε̄ n)))))
        (rowPolydisc G _ (Kd.Cd * (2 * ((L : ℝ) ^ 2 * (Kα * ε̄ n))))) U 0 KΛ
        (CQ * (2 * ((L : ℝ) ^ 2 * (Kα * ε̄ n)))) (CQ' * (2 * ((L : ℝ) ^ 2 * (Kα * ε̄ n)))) :=
  h.isLayerConstants.isChainBase_newBackground (𝔟 := 𝔇.c.boundaryParams)
    𝔇.c.isOfMinimiser_boundaryParams h𝔱 (h.L_le_R n ℓ.ord_le) h1 hn hV hU hreg
    (mul_nonneg hKα (AdmissibleConstants.cascadeBackgroundThreshold_pos PC.odd_L.pos (S.ref_pos n)
      (S.ref_lt_one n)).le)
    (le_of_eq_of_le (by change 2 * ((L : ℝ) ^ 2 * (Kα * ε̄ n)) = _; ring)
      (h.le_threshold n ℓ.ord_le)) hY₁ hY₂ hY₃ hY hYW

end ParameterConstants.TubeSetting.HasLayerConstants

end CoreLean.WilsonLoop
