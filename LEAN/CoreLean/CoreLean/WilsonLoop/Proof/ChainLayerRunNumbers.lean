module

public import CoreLean.WilsonLoop.Core.LayerChainNumbers
public import CoreLean.WilsonLoop.Proof.ChainRunNumbers

/-!
# The numbers of the chain and of its bases at the numbers of the run

`ZeroCouplingSetting.exists_eventually_chainRunConstants` chooses the numbers of the chain at the
new background (Core `prop:chain-real`) at the numbers of `thm:minimiser` which the run reads.
Here the constants of the bases of the chain (`lem:root-base`, `lem:layer-base`,
`lem:layer-representative`) are chosen with them, at the same numbers `Kd` of
`thm:background-field`, the same flows `ν` and the same block sizes `M_c`.

## Main statements

* `ZeroCouplingSetting.exists_eventually_chainLayerRunConstants`: the joint choice.

## References

Core `prop:chain-real`, `lem:root-base`, `lem:layer-base`, `lem:layer-representative`,
`sec:constants`; [WL] `app:constants`.
-/

@[expose] public section

open Filter

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ} [NeZero N]

/-- **One choice of the numbers for the chain, for its bases and for the run** (Core,
`prop:chain-real`, `lem:root-base`, `lem:layer-base`, `sec:constants`; [WL] `app:constants`,
stage 2): `ZeroCouplingSetting.exists_eventually_chainRunConstants`, with the constants of the bases
at the same numbers `K` of `thm:minimiser`, `Kd` of `thm:background-field` and `c` of the stages,
for every block size `M_c` beyond the same function `f` of `r_G` and `K`, and for all numbers `ν` of
the flows which the chain allows (`MinimiserConstants.HasLayerConstants`).  These block sizes
satisfy `eq:layer-condition` for the rate `δ₂` of `Kd`, `r₁(½, δ₂/2) ≤ M_c`. -/
theorem ZeroCouplingSetting.exists_eventually_chainLayerRunConstants (G : GaugeGroup N)
    [CompactSpace G.carrier] [ConnectedSpace G.carrier] (L : ℕ) {c₀ A : ℝ → ℝ}
    (hc₀ : ∀ r, 0 < c₀ r) (hA : ∀ r, 0 < A r) (t : ℝ) :
    ∃ f : (Σ r, MinimiserConstants G r L) → ℕ, ∀ᶠ P in wlRegime G L,
      (∃ (PN : PropagatorNumbers L P.K.R₂) (Kd : BackgroundFieldNumbers)
        (Kc : CriticalExpansionNumbers) (c a : ℝ),
        P.K.IsChainCentreNumbers P.isLogRadius G.lieInput_of_compactSpace PN Kd Kc (c₀ P.r) (A P.r)
          c a ∧ t ≤ Kd.Cd' ∧ ∃ (CQ : ℝ) (KΛ : ℝ → ℝ), ∀ eMc ≥ f ⟨P.r, P.K⟩,
            P.K.HasLayerConstants P.isLogRadius G.lieInput_of_compactSpace Kd c eMc CQ KΛ ∧
              summationR1 L (1 / 2) (Kd.δ₂ / 2) ≤ (L : ℝ) ^ eMc) ∧
      (∃ Cu a₂ : ℝ, 0 < a₂ ∧ ∀ eMc ≥ f ⟨P.r, P.K⟩,
        P.K.IsCutConstant P.isLogRadius G.lieInput_of_compactSpace Cu a₂ eMc) ∧
      ∀ eMc ≥ f ⟨P.r, P.K⟩,
        Nonempty (P.K.BoxConstants P.isLogRadius G.lieInput_of_compactSpace eMc) ∧
          P.K.HasHistoryRegularConstants P.isLogRadius G.lieInput_of_compactSpace eMc ∧
            P.K.HasBoxDensityThresholds P.isLogRadius G.lieInput_of_compactSpace eMc := by
  obtain ⟨f, hf⟩ := exists_eventually_chainRunConstants G L hc₀ hA t
  by_cases hL : 28 ≤ L
  swap
  · exact ⟨f, .of_forall fun P ↦ absurd P.twentyEight_le_L hL⟩
  obtain ⟨f', hf'⟩ := exists_eventually_of_orbitRegime_exists (G := G) (L := L)
    (Q := fun r hr K e ↦ ∃ (PN : PropagatorNumbers L K.R₂) (Kd : BackgroundFieldNumbers)
      (Kc : CriticalExpansionNumbers) (c a : ℝ),
      K.IsChainCentreNumbers hr G.lieInput_of_compactSpace PN Kd Kc (c₀ r) (A r) c a ∧
        t ≤ Kd.Cd' ∧ ∃ (CQ : ℝ) (KΛ : ℝ → ℝ), ∀ eMc ≥ e,
          K.HasLayerConstants hr G.lieInput_of_compactSpace Kd c eMc CQ KΛ ∧
            summationR1 L (1 / 2) (Kd.δ₂ / 2) ≤ (L : ℝ) ^ eMc) fun r hr ↦ by
    refine (MinimiserConstants.eventually_exists_isChainCentreNumbers_hasLayerConstants hr
      G.lieInput_of_compactSpace hL (hc₀ r) (hA r) le_rfl one_pos t).mono fun K hK ↦ ?_
    obtain ⟨PN, Kd, Kc, c, a, hN, -, -, ht, CQ, KΛ, h⟩ := hK
    obtain ⟨e, he⟩ := eventually_atTop.1 (h.and (eventually_summationR1_le_mul_pow (L := L)
      (by omega) (1 / 2) (Kd.δ₂ / 2) one_pos))
    simp only [one_mul] at he
    exact ⟨e, PN, Kd, Kc, c, a, hN, ht, CQ, KΛ, he⟩
  refine ⟨fun σ ↦ max (f σ) (f' σ), ?_⟩
  filter_upwards [hf, hf'] with P ⟨_, ⟨Cu, a₂, ha₂, hcut⟩, hbox⟩
    ⟨PN, Kd, Kc, c, a, hN, ht, CQ, KΛ, h⟩
  exact ⟨⟨PN, Kd, Kc, c, a, hN, ht, CQ, KΛ, fun e he ↦ h e (le_of_max_le_right he)⟩,
    ⟨Cu, a₂, ha₂, fun e he ↦ hcut e (le_of_max_le_left he)⟩,
    fun e he ↦ hbox e (le_of_max_le_left he)⟩

end CoreLean.WilsonLoop
