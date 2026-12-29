module

public import CoreLean.WilsonLoop.Core.ChainNumbers
public import CoreLean.WilsonLoop.Core.LayerConstants

/-!
# One choice of the numbers for the chain and for its bases

The chain at the new background (Core `prop:chain-real`) uses numbers `Kd` of
`thm:background-field`, a number `c` of the stages and numbers `ν` of the flows
(`MinimiserConstants.IsChainCentreNumbers`).  The bases of the chain (`lem:root-base`,
`lem:layer-base`, `lem:layer-representative`) use the numbers of
`MinimiserConstants.IsLayerConstants`.  Here both are obtained at the same `K`, `Kd`, `ν` and at
every large block size `M_c`.

## Main definitions

* `MinimiserConstants.HasLayerConstants`: at the block size `M_c` there are constants of the three
  lemmas for all numbers `ν` of the flows which the chain allows.

## Main statements

* `MinimiserConstants.eventually_exists_isChainCentreNumbers_hasLayerConstants`: the joint choice,
  for all numbers of `thm:minimiser` beyond thresholds.

## Implementation notes

**The bounds do not conflict.**
* Of `Kd`, both choices ask a lower bound of `B₆` which depends on `G`, `r_G` and `L`, and a large
  `C'_d`.  The bases ask in addition that the rate `δ₂` be small.
* The chain asks of `ν` the numbers `a^v_0`, `a^v_1` and `B₆`, a radius of at most `C_d c` and
  `|β_d| < 1`.  The bases ask the same with a number `ε_c > 0`, `C'_d ε_c ≤ a^v_1`, in the place of
  `c`; and `C'_d c ≤ a^v_1`, if the factor `A` of the chain is at least `1`
  (`IsChainCentreNumbers.Cd'_mul_le`).
* Both ask a lower bound of `M_c` only.  That of the bases depends on `K` and on the rate `δ₂`.

## References

Core `prop:chain-real`, `lem:root-base`, `lem:layer-base`, `lem:layer-representative`,
`thm:background-field`, `lem:collar-flow`, `eq:layer-condition`, `sec:constants`.
-/

@[expose] public section

open Filter

noncomputable section

namespace CoreLean.WilsonLoop.MinimiserConstants

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} {L : ℕ}

/-- **There are constants of the bases for all flows of the chain** (Core `lem:root-base`,
`lem:layer-base`, `lem:layer-representative`), at the numbers `K`, `Kd` and the block size
`M_c = L^{eMc}`: for all numbers `ν` of the flows with the numbers `a^v_0`, `a^v_1` of `K`, the
bound `B₆`, a radius of at most `C_d c` and `|β_d| < 1`, as the chain asks them for the number `c`
of the stages.  The number `C_Q` does not depend on `ν`, and `K_Λ` depends on `β_d` only. -/
def HasLayerConstants (K : MinimiserConstants G r L) (hr : G.IsLogRadius r) (hG : G.LieInput)
    (Kd : BackgroundFieldNumbers) (c : ℝ) (eMc : ℕ) (CQ : ℝ) (KΛ : ℝ → ℝ) : Prop :=
  ∀ {ν : FlowNumbers}, ν.a₀v = K.a₀v → ν.a₁v = K.a₁v → ν.radius ≤ Kd.Cd * c → ν.bound = Kd.B₆ →
    -1 < ν.βd → ν.βd < 1 →
      ∃ cQ CQ' Klr : ℝ, K.IsLayerConstants hr hG Kd ν eMc cQ CQ CQ' (KΛ ν.βd) Klr

/-- The constants of the bases for the flows with a radius of at most `C_d c` serve for a smaller
number `c` of the stages. -/
theorem HasLayerConstants.mono {K : MinimiserConstants G r L} {hr : G.IsLogRadius r}
    {hG : G.LieInput} {Kd : BackgroundFieldNumbers} {c c' : ℝ} {eMc : ℕ} {CQ : ℝ} {KΛ : ℝ → ℝ}
    (h : K.HasLayerConstants hr hG Kd c eMc CQ KΛ) (hc : c' ≤ c) :
    K.HasLayerConstants hr hG Kd c' eMc CQ KΛ := fun h₀ h₁ hν hb hβ hβ' ↦
  h h₀ h₁ (hν.trans (mul_le_mul_of_nonneg_left hc Kd.Cd_nonneg)) hb hβ hβ'

/-- **The numbers of the chain and those of its bases can be chosen together** (Core,
`prop:chain-real`, `lem:root-base`, `lem:layer-base`, `lem:layer-representative`, `sec:constants`),
for a compact connected group and `L ≥ 28`: for all `c₀ > 0`, `A > 0`, `C_d ≥ 1`, `δ > 0` and `t`,
at all numbers `K` of `thm:minimiser` beyond thresholds there are numbers `Kd` of
`thm:background-field` with this `C_d`, `δ₂ ≤ δ` and `C'_d ≥ t`, and a number `c` of the stages,
with which there are the numbers of the chain (`IsChainCentreNumbers`) and, for every large block
size `M_c`, those of the bases for all flows of the chain (`HasLayerConstants`). -/
theorem eventually_exists_isChainCentreNumbers_hasLayerConstants [ConnectedSpace G.carrier]
    (hr : G.IsLogRadius r) (hG : G.LieInput) (hL : 28 ≤ L) {c₀ A Cd δ : ℝ} (hc₀ : 0 < c₀)
    (hA : 0 < A) (hCd : 1 ≤ Cd) (hδ : 0 < δ) (t : ℝ) :
    ∀ᶠ K in orbitRegime L hr hG, ∃ (P : PropagatorNumbers L K.R₂) (Kd : BackgroundFieldNumbers)
      (Kc : CriticalExpansionNumbers) (c a : ℝ),
      K.IsChainCentreNumbers hr hG P Kd Kc c₀ A c a ∧ Kd.Cd = Cd ∧ Kd.δ₂ ≤ δ ∧ t ≤ Kd.Cd' ∧
        ∃ (CQ : ℝ) (KΛ : ℝ → ℝ), ∀ᶠ eMc : ℕ in atTop, K.HasLayerConstants hr hG Kd c eMc CQ KΛ := by
  obtain ⟨B₀, hchain⟩ :=
    eventually_forall_exists_isChainCentreNumbers (G := G) hr hG (by omega : 3 ≤ L)
  obtain ⟨B₀', δ₀, hδ₀, hlayer⟩ := eventually_exists_isLayerConstants (G := G) hr hG hL
  filter_upwards [hchain hc₀ (lt_max_of_lt_left hA : 0 < max A 1), hlayer]
    with K hchain ⟨CQ, KΛ, hlayer⟩
  obtain ⟨B, hB⟩ : ∃ B, B = max (max B₀ B₀') 0 := ⟨_, rfl⟩
  obtain ⟨c₁, hc₁⟩ := hchain Cd B
  obtain ⟨c₂, hc₂⟩ := hlayer Cd B
  obtain ⟨Kd, h₁, h₂, h₃, h₄⟩ := BackgroundFieldNumbers.exists_le_Cd' hCd
    (hB ▸ le_max_right _ 0 : 0 ≤ B) (lt_min hδ hδ₀) (max (max c₁ c₂) t)
  simp only [max_le_iff] at h₄
  have hB' : max B₀ B₀' ≤ Kd.B₆ := (le_max_left _ _).trans_eq (hB.symm.trans h₂.symm)
  obtain ⟨P, Kc, c, a, hN⟩ := hc₁ Kd h₁.le ((le_max_left _ _).trans hB') h₂.le h₄.1.1
  refine ⟨P, Kd, Kc, c, a, hN.mono le_rfl hA.le (le_max_left _ _), h₁,
    h₃.trans_le (min_le_left _ _), h₄.2, CQ, KΛ, ?_⟩
  filter_upwards [K.eventually_le_blockSize (L * (K.R₂ + 1) * K.M₁),
    eventually_summationR1_le_mul_pow (L := L) (by omega) (1 / 2) (Kd.δ₂ / 2) one_pos]
    with eMc hMc hr₁ ν hν₀ hν₁ hνr hνb hβ hβ₁
  obtain ⟨cQ₀, CQ₀, Klr₀, hcQ₀, hQ⟩ := hc₂ Kd h₁.le ((le_max_right _ _).trans hB') h₂.le h₄.1.2
    (h₃.trans_le (min_le_right _ _)) eMc hMc (by rwa [one_mul, ← Nat.cast_pow] at hr₁) ν
    ⟨hβ, hβ₁⟩ hν₀ hν₁ hνb c hN.c_pos (hN.Cd'_mul_le (le_max_right _ _)) hνr
  exact ⟨cQ₀, CQ₀, Klr₀, hQ cQ₀ CQ₀ Klr₀ hcQ₀ le_rfl le_rfl le_rfl⟩

end CoreLean.WilsonLoop.MinimiserConstants
