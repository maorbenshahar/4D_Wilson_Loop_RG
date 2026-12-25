module

public import CoreLean.WilsonLoop.Core.DeviationSize
public import CoreLean.WilsonLoop.Core.UnitLattice

/-!
# The action and the gauge fixing — the proof of `lem:deviation-test-action`, `eq:deviation-lower`

In the setting of `lem:deviation-test-action` (`HistoryTests.DeviationTestSetting`,
`Core/DeviationTestSetting.lean`) the field `V_n` is written near `𝒪` in the coordinates `B̃` of the
step of the sequence `𝒮` of the cube, `B̃(b) = (1/i) log(V_n(b) V^{(n)}(b)⁻¹)` on `𝖻^*(𝒪)`
(`eq:deviation-coordinates`), and the Core bounds the action of `U` together with the gauge fixing
from below by the form of the unit lattice:
`A(U) - A(Ũ) + 𝐆(𝖯_𝒪, V_n) = ½ ⟨C B̃, Δ^{(n)} C B̃⟩ - Σ_Y ½ ⟨B̃, 𝒬(Y; B̃) B̃⟩`
(`eq:deviation-expansion`), the first term at least `½ γ₀ β̃²` by `thm:unit-lattice`(i), the second
at most `C_V ‖B̃‖_∞ β̃² ≤ ¼ γ₀ β̃²` by `lem:remainder-local`, so that
`A(U) - A(Ũ) + 𝐆(𝖯_𝒪, V_n) ≥ ¼ γ₀ β̃²` (`eq:deviation-lower`).

## Main definitions

* `CoreLean.WilsonLoop.Scales.unitBondLog`, `CoreLean.WilsonLoop.Scales.starBondLog`: the
  coordinates `B̃(b) = (1/i) log(V(b) W(b)⁻¹)` of a field `V` about a field `W` on the bonds
  `𝖻^*(𝒪)` of a step, as a function with values in `𝔤` on the bonds of the unit lattice.
* `HistoryTests.deviationUnitForm`: `⟨C B̃, Δ^{(n)} C B̃⟩` at the pair `(Ũ, J(Ũ))` of the step of
  `𝒮`, for the coordinates of `V_n` about `V^{(n)}`.
* `HistoryTests.deviationRemainder`: `½ ⟨C B̃, Δ^{(n)} C B̃⟩ - (A(U) - A(Ũ) + 𝐆(𝖯_𝒪, V_n))`, the
  sum of the local terms of `eq:deviation-expansion`.

## Main statements

* `CoreLean.WilsonLoop.bondLog_mem_lie`: within the radius `r_G`, `B̃(b) ∈ 𝔤` (`lem:logarithm`(ii)).
* `CoreLean.WilsonLoop.Scales.fluctPairing_starBondLog_self`: `Σ_b tr B̃(b)²` is the pairing of the
  coordinates with themselves.
* `HistoryTests.exists_mul_deviationSq_le_deviationUnitForm`: `⟨C B̃, Δ^{(n)} C B̃⟩ ≥ γ₀ β̃²`, from
  `thm:unit-lattice`(i) (`DomainSeq.exists_unitLattice_positivity`) at the step of `𝒮` with the
  regularity constant `b_⋆`.
* `HistoryTests.exists_abs_deviationRemainder_le`: `|Σ_Y ½ ⟨B̃, 𝒬(Y; B̃) B̃⟩| ≤ C_V b_⋆ β̃²`
  (`eq:deviation-expansion` with `lem:remainder-local`).
* `HistoryTests.exists_mul_deviationSq_le`: `eq:deviation-lower`.

## Implementation notes

* **The block size.**  `thm:unit-lattice` and `lem:remainder-local` hold for the block sizes
  `M ≥ M_*` of `def:block-size`, which the Core fixes once ("from here on"); `M_*` is not
  formalised, and the statements here quantify a bound `M_c`, depending on `L` and `G` only, with
  `M_c ≤ M`, as `DomainSeq.exists_unitLattice_positivity` does.
* **The standing assumptions.**  The group is connected (`[ConnectedSpace G.carrier]`), which
  `thm:unit-lattice`(i) uses, and `L ≥ 28` (`sec:small-field`), under which `lem:remainder-local`
  is proved (upstream's `WalkFamilies.remainder_local` asks both).
* **The coordinates** are the inverse `LieSpace.logChartAt` of the exponential chart centred at
  `V^{(n)}` (`unitBondLog`), the coordinate map of `fluctCoord`; under the closeness
  `‖V_n(b) V^{(n)}(b)⁻¹ - id‖ ≤ b_⋆/2 ≤ r_G` they are the logarithms `bondLog`
  (`val_unitBondLog_unitBond`).

## References

* Core, the proof of `lem:deviation-test-action` ("The action and the gauge fixing"),
  `eq:deviation-coordinates`, `eq:deviation-expansion`, `eq:deviation-lower`, `eq:deviation-a-star`,
  `thm:unit-lattice`(i), `lem:remainder-local`, `eq:fluctuation-weight`, `def:block-size`.
-/

@[expose] public section

open Finset

open scoped ENNReal

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ}

open GaugeGroup

/-! ### The coordinates of a field about another -/

section BondLog

variable {G : GaugeGroup N} {r : ℝ} {m : ℕ} {V W : GField G m} {b : Fin 4 × Site m}

/-- **`B̃(b) ∈ 𝔤` within the radius `r_G`** (Core, `lem:logarithm`(ii)): if
`‖V(b) W(b)⁻¹ - id‖ ≤ r_G`, the coordinate `B̃(b) = (1/i) log(V(b) W(b)⁻¹)` lies in `𝔤`. -/
theorem bondLog_mem_lie (hr : G.IsLogRadius r) (h : bondDeviation V W b ≤ ENNReal.ofReal r) :
    bondLog V W b ∈ G.lie := by
  rw [bondDeviation_le_ofReal_iff hr.pos.le] at h
  have := hr.smul_logM_mem_lie (Subtype.prop (V b.1 b.2 * (W b.1 b.2)⁻¹)) h
  rwa [one_div, Complex.inv_I] at this

end BondLog

namespace Scales

variable {G : GaugeGroup N} {r : ℝ} (S : Scales) (hG : G.LieInput) (n : ℕ) (hn : n + 1 ≤ S.k)

/-- **The coordinates `B̃(b) = (1/i) log(V(b) W(b)⁻¹)` of a field `V` about a field `W`**, read on
the bonds of the unit lattice of `T^{(n+1)}` (`Scales.unitBond`) with values in `𝔤`: the inverse of
the exponential chart centred at `W` (`LieSpace.logChartAt`), the coordinate map of `fluctCoord`
(Core, `eq:deviation-coordinates`, `thm:fluctuation-coordinates`); within the radius `r_G` it is
`bondLog` (`val_unitBondLog_unitBond`). -/
def unitBondLog (V W : GField G (S.cellNum n)) :
    Fin 4 × Site (S.L * S.cellNum (n + 1)) → LieSpace hG :=
  LieSpace.logChartAt hG (fun b ↦ W ((S.unitBond n hn).symm b).1 ((S.unitBond n hn).symm b).2)
    (fun b ↦ V ((S.unitBond n hn).symm b).1 ((S.unitBond n hn).symm b).2)

/-- **The coordinates `B̃` of a field `V` about a field `W` on the bonds `𝖻^*(𝒪)` of a step**
(Core, `eq:deviation-coordinates`, `thm:fluctuation-coordinates`), as a function with values in
`𝔤` on the bonds of the unit lattice, the functions on which the form of the unit lattice is
evaluated (`unitRealForm`). -/
def starBondLog (Ω : Finset (Site S.size)) (V W : GField G (S.cellNum n)) :
    S.unitStarBonds n hn Ω → LieSpace hG :=
  fun b ↦ S.unitBondLog hG n hn V W b

variable {S hG n hn}

/-- **Within the radius `r_G` the coordinate is `bondLog`**: if
`‖V(b) W(b)⁻¹ - id‖ ≤ r_G`, `B̃(b) = (1/i) log(V(b) W(b)⁻¹)` (`LieSpace.val_logChart_eq_smul_logM`,
Core `lem:logarithm`). -/
theorem val_unitBondLog_unitBond (hr : G.IsLogRadius r) {V W : GField G (S.cellNum n)}
    {b : Fin 4 × Site (S.cellNum n)} (h : bondDeviation V W b ≤ ENNReal.ofReal r) :
    LieSpace.val (S.unitBondLog hG n hn V W (S.unitBond n hn b)) = bondLog V W b := by
  rw [bondDeviation_le_ofReal_iff hr.pos.le] at h
  rw [unitBondLog, LieSpace.logChartAt_apply, Equiv.symm_apply_apply,
    LieSpace.val_logChart_eq_smul_logM hr h, bondLog, Average.logU, one_div, Complex.inv_I]

/-- **`Σ_{b ∈ 𝖻^*(𝒪)} tr B̃(b)²` is the pairing of the coordinates with themselves**, where
`‖V(b) W(b)⁻¹ - id‖ ≤ r_G`: `|X|² = tr X²` for `X ∈ 𝔤` (`hs2_eq_re_ntr_mul_self`), the normalised
trace. -/
theorem fluctPairing_starBondLog_self (hr : G.IsLogRadius r) {Ω : Finset (Site S.size)}
    {V W : GField G (S.cellNum n)}
    (h : ∀ b ∈ S.stepStarBonds n hn Ω, bondDeviation V W b ≤ ENNReal.ofReal r) :
    fluctPairing (S.unitStarBonds n hn Ω) (LieSpace hG) (S.starBondLog hG n hn Ω V W)
        (S.starBondLog hG n hn Ω V W) =
      ∑ b ∈ S.stepStarBonds n hn Ω, (ntr (bondLog V W b * bondLog V W b)).re := by
  rw [fluctPairing_self_eq_sum_norm_sq]
  change ∑ b : S.unitStarBonds n hn Ω, ‖S.unitBondLog hG n hn V W b‖ ^ 2 = _
  rw [sum_coe_sort (S.unitStarBonds n hn Ω) fun b ↦ ‖S.unitBondLog hG n hn V W b‖ ^ 2,
    unitStarBonds, sum_map]
  refine sum_congr rfl fun b hb ↦ ?_
  rw [Equiv.coe_toEmbedding, LieSpace.norm_eq_hs, hs_sq, val_unitBondLog_unitBond hr (h b hb),
    hs2_eq_re_ntr_mul_self (bondLog_mem_lie hr (h b hb)).1]

end Scales

namespace HistoryTests

variable [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} {L : ℕ}
  {C : CubeSystem} {n : ℕ} {hk : n < C.k}

/-! ### The form of the unit lattice and the remainder -/

section Defs

variable (H : HistoryTests C G) (hk) (hr : G.IsLogRadius r) (hG : G.LieInput)
  (K : MinimiserConstants G r L) (𝒮 : DomainSeq C.toScales C.eM C.eM_le_mT 27)
  (c : (C.s (n + 1) hk).Idx) (Vn : GField G (C.cellNum n)) (U : GField G C.size)

/-- **`⟨C B̃, Δ^{(n)} C B̃⟩`** (Core, the proof of `lem:deviation-test-action`, "The action and the
gauge fixing"): the form of the unit lattice of the step of the sequence `𝒮` of the cube, with the
averages of `U` as its data, at the pair `(Ũ, J(Ũ))` (`DomainSeq.stepBackgroundData`), at the
coordinates `B̃` of `V_n` about `V^{(n)} = M^n(Ũ)` on `𝖻^*(𝒪)` (`Scales.starBondLog`). -/
def deviationUnitForm : ℝ :=
  unitRealForm hG (𝒮.stepBackgroundData hr hG H.𝔱 K.a₀v K.a₁v n hk (Data.averages hr U))
    (C.unitStarBonds n hk (deviationDomain hk c))
    (C.starBondLog hG n hk (deviationDomain hk c) Vn (H.deviationField hk hr hG K 𝒮 U))

/-- **The remainder of `eq:deviation-expansion`** (Core, the proof of `lem:deviation-test-action`):
`½ ⟨C B̃, Δ^{(n)} C B̃⟩ - (A(U) - A(Ũ) + 𝐆(𝖯_𝒪, V_n))`, which `eq:deviation-expansion` writes as the
sum `Σ_Y ½ ⟨B̃, 𝒬(Y; B̃) B̃⟩` of the local terms of `lem:remainder-local` over the connected unions
`Y` of cubes of `π_n`, by `eq:fluctuation-weight` at the coupling `1` and `A = B̃`
(`HistoryTests.BoundaryChangeStep.neg_half_gaussForm_add_fluctRemainder` at a step of a history)
and upstream's `WalkFamilies.remainder_local` (`RemSumLocal`, `RemVgIII`, `RemBound`). -/
def deviationRemainder : ℝ :=
  H.deviationUnitForm hk hr hG K 𝒮 c Vn U / 2 -
    (regionAction 1 (plaquettesIn univ) U.toConfig -
      regionAction 1 (plaquettesIn univ) (H.deviationBackground hr hG K 𝒮 U).toConfig +
      H.𝔱.gaugeFixingFunction n hk (cubeGaugePoints hk c) Vn)

end Defs

variable (hr : G.IsLogRadius r) (hG : G.LieInput)

/-- **The form of the unit lattice at the coordinates** (Core, the proof of
`lem:deviation-test-action`, "The action and the gauge fixing": "By `thm:unit-lattice`(i) the first
term on the right is at least `½ γ₀ β̃²`"): there are numbers `γ₀ > 0` and `M_c`, depending on `L`
and `G` only (those of `thm:unit-lattice`(i)), and for the numbers `K` of the minimiser and the
block size `M = L^{eM} ≥ M_c` an upper bound `b₉ > 0` on `b_⋆` (`M B₃ b_⋆ ≤ a₉`), such that in the
setting of the lemma, where `‖V_n(b) V^{(n)}(b)⁻¹ - id‖ ≤ r_G` on `𝖻^*(𝒪)`,
`⟨C B̃, Δ^{(n)} C B̃⟩ ≥ γ₀ β̃²`.  The sequence `𝒮` with the averages of `U` is the setting of a
step with the regularity constant `ε₁ = b_⋆` (`DeviationTestSetting.isStepSetting_bStar`). -/
theorem exists_mul_deviationSq_le_deviationUnitForm [ConnectedSpace G.carrier] :
    ∃ γ₀ > 0, ∃ Mc : ℕ, ∀ (K : MinimiserConstants G r L) (eM : ℕ), Mc ≤ L ^ eM → ∃ b₉ > 0,
      ∀ {C : CubeSystem} {H : HistoryTests C G} {eMc n : ℕ} {ℓ : Label C n} {hk : n < C.k}
      {Q : LocalisedBackgroundConstants} {a : ℝ} {P Q' : Finset (C.s (n + 1) hk).Idx}
      {c : (C.s (n + 1) hk).Idx} {Vn : GField G (C.cellNum n)}
      {D : DomainSeq C.toScales C.eM C.eM_le_mT 27} {V' : Data G C.toScales}
      {U' : SupportField G (univ : Finset (Site C.size))}
      {𝒮 : DomainSeq C.toScales C.eM C.eM_le_mT 27}, C.eM = eM →
      H.DeviationTestSetting ℓ K hr hG eMc Q a P Q' c Vn D V' U' → IsDeviationSeq K D 𝒮 c →
      DeviationExplicitConstants K Q a → deviationBStar N L K.B₃ a ≤ b₉ →
      (∀ b ∈ C.stepStarBonds n hk (deviationDomain hk c),
        bondDeviation Vn (H.deviationField hk hr hG K 𝒮 (U'.extend V'.background)) b ≤
          ENNReal.ofReal r) →
      γ₀ * deviationSq c Vn (H.deviationField hk hr hG K 𝒮 (U'.extend V'.background)) ≤
        H.deviationUnitForm hk hr hG K 𝒮 c Vn (U'.extend V'.background) := by
  obtain ⟨γ₀, hγ₀, Mc, -, h⟩ := DomainSeq.exists_unitLattice_positivity_of_mem_regularFields hG L
  obtain ⟨a₉, ha₉, h⟩ := h hr
  refine ⟨γ₀, hγ₀, Mc, fun K eM hM ↦ ⟨a₉ / ((L : ℝ) ^ eM * K.B₃),
    div_pos ha₉ (mul_pos (pow_pos (Nat.cast_pos.2 K.L_pos) _) K.B₃_pos),
    fun {C H eMc n ℓ hk Q a P Q' c Vn D V' U' 𝒮} heM hS h𝒮 ha hb hmem ↦ ?_⟩⟩
  have hL : C.L = L := hS.minimiserSetting.L_eq
  have hMc : Mc ≤ C.L ^ C.eM := by
    rw [hL, heM]
    exact hM
  -- the background `Ũ` of the step of `𝒮`, with the regularity constant `b_⋆`, lies in
  -- `𝔘(B₃ b_⋆)`, and `M B₃ b_⋆ ≤ a₉`
  have hreg := (hS.isStepSetting_bStar ha h𝒮).mem_regularFields_max_stepBackgroundField
    hS.L_le_pow_eMc H.𝔱
  rw [max_eq_left K.B₃_pos.le] at hreg
  have hMB : (0 : ℝ) < (L : ℝ) ^ eM * K.B₃ :=
    mul_pos (pow_pos (Nat.cast_pos.2 K.L_pos) _) K.B₃_pos
  have hαM : ((C.L ^ C.eM : ℕ) : ℝ) * (K.B₃ * deviationBStar N L K.B₃ a) ≤ a₉ := by
    rw [hL, heM, Nat.cast_pow, ← mul_assoc]
    rwa [le_div_iff₀ hMB, mul_comm] at hb
  -- `𝖻^*(𝒪)`, `𝒪 = 𝒮_{n+1}`
  have hT : C.unitStarBonds n hk (deviationDomain hk c) ⊆ C.unitStarBonds n hk (𝒮.Ω (n + 1)) := by
    rw [h𝒮.Ω_succ]
  have hK := mul_sum_norm_sq_le_unitRealForm_of_le
    (h hL 𝒮 hk le_rfl hMc h𝒮.Ω_succ_succ (mul_nonneg K.B₃_pos.le ha.bStar_nonneg) hαM _ hreg _ hT)
    (C.starBondLog hG n hk (deviationDomain hk c) Vn
      (H.deviationField hk hr hG K 𝒮 (U'.extend V'.background)))
  rw [deviationSq, deviationUnitForm, ← Scales.fluctPairing_starBondLog_self (hG := hG) hr hmem,
    fluctPairing_self_eq_sum_norm_sq, DomainSeq.stepBackgroundData, DomainSeq.stepCurrent_eq,
    DomainSeq.stepBackground_eq]
  -- the two sides agree up to their implicit arguments: `exact hK` checks the definitional
  -- equality by unfolding `unitRealForm` and `stepData` (a `whnf` beyond the recursion depth),
  -- `convert` by congruence in the arguments
  convert hK using 1

/-- **The remainder of the expansion** (Core, the proof of `lem:deviation-test-action`, "The action
and the gauge fixing", `eq:deviation-expansion` with `lem:remainder-local`(i), (iii), (v) and
`eq:remainder-local-bounds`, `eq:domain-sum`): there is a number `M_c`, depending on `L` and `G`
only (the block size of `def:block-size` under which `lem:remainder-local` holds), and for the
numbers of the minimiser and the block size `M = L^{eM} ≥ M_c` numbers
`C_V = 64 √N c_dom C_rl e^{640 κ₁} M⁸ ≥ 0` and an upper bound `b₀ > 0` on `b_⋆` (`b_⋆ ≤ a₈`,
`b_⋆ ≤ ½ r_*` and the conditions of `lem:remainder-local` on `ε₁ = b_⋆`), such that in the setting
of the lemma, if `‖V_n(b) V^{(n)}(b)⁻¹ - id‖ ≤ b_⋆/2` on `𝖻(𝒪)`, then
`|½ ⟨C B̃, Δ^{(n)} C B̃⟩ - (A(U) - A(Ũ) + 𝐆(𝖯_𝒪, V_n))| = |Σ_Y ½ ⟨B̃, 𝒬(Y; B̃) B̃⟩| ≤ C_V b_⋆ β̃²`.
The Core's standing assumptions under which `lem:remainder-local` is proved are hypotheses: `G`
connected (Core, `sec:group`) and `L ≥ 28` (`sec:small-field`, the walks of `def:walk-cubes`).

The Core's proof: `U` is a minimal configuration of `Σ_1 ⊃ ⋯ ⊃ Σ_n` for the data
`e^{iB'} V^{(n)}` on `𝖻(𝒪)` (`thm:fluctuation-coordinates`(ii), with `B̃` the coordinates of
`eq:deviation-coordinates`), `𝐆(𝖯_𝒪, V_n) = 𝐆(Γ_{n+1}, e^{iB'} V^{(n)})`, and
`eq:fluctuation-weight` at `g = 1`, `A = B̃` with `lem:remainder-local` gives
`eq:deviation-expansion`; each term `Y` is at most `½ √N q_Y · 8 M⁴ #(Y) Σ_{b ∈ Y} |B̃(b)|²`, and
the sum over `Y` is bounded by `eq:domain-sum`.

The route: `eq:fluctuation-weight` is `HistoryTests.BoundaryChangeStep.fluctRemainder` and
`neg_half_gaussForm_add_fluctRemainder` (`Core/StepInnerIntegral.lean`) at a step of a history;
here it is taken at the step of `𝒮` with the data `M(U)`, at the pair `(Ũ, J(Ũ))`, `g = 1` and
`A = B̃`.  `lem:remainder-local` is upstream's `WalkFamilies.remainder_local`
(`RemLocalWrap.lean`): the sum `eq:remainder-local` is `RemSumLocal`, the bounds
`eq:remainder-local-bounds` are `RemVgIII.VgQ_iii_bound` and `RemBound.exp_count_le`. -/
theorem exists_abs_deviationRemainder_le [ConnectedSpace G.carrier] (hL : 28 ≤ L) :
    ∃ Mc : ℕ, ∀ (K : MinimiserConstants G r L) (Q : LocalisedBackgroundConstants) (eM : ℕ),
      Mc ≤ L ^ eM → ∃ CV, 0 ≤ CV ∧ ∃ b₀ > 0,
      ∀ {C : CubeSystem} {H : HistoryTests C G} {eMc n : ℕ} {ℓ : Label C n} {hk : n < C.k}
      {a : ℝ} {P Q' : Finset (C.s (n + 1) hk).Idx} {c : (C.s (n + 1) hk).Idx}
      {Vn : GField G (C.cellNum n)} {D : DomainSeq C.toScales C.eM C.eM_le_mT 27}
      {V' : Data G C.toScales} {U' : SupportField G (univ : Finset (Site C.size))}
      {𝒮 : DomainSeq C.toScales C.eM C.eM_le_mT 27}, C.eM = eM →
      H.DeviationTestSetting ℓ K hr hG eMc Q a P Q' c Vn D V' U' → IsDeviationSeq K D 𝒮 c →
      DeviationExplicitConstants K Q a → deviationBStar N L K.B₃ a ≤ b₀ →
      bondsDeviation (C.bondsMeeting n hk.le (deviationDomain hk c)) Vn
          (H.deviationField hk hr hG K 𝒮 (U'.extend V'.background)) ≤
        ENNReal.ofReal (deviationBStar N L K.B₃ a / 2) →
      |H.deviationRemainder hk hr hG K 𝒮 c Vn (U'.extend V'.background)| ≤
        CV * deviationBStar N L K.B₃ a *
          deviationSq c Vn (H.deviationField hk hr hG K 𝒮 (U'.extend V'.background)) := by
  sorry

/-- **`eq:deviation-lower`** (Core, the proof of `lem:deviation-test-action`, "The action and the
gauge fixing"): there are numbers `γ₀ > 0` (that of `thm:unit-lattice`(i)) and `M_c`, depending on
`L` and `G` only, and for the numbers of the minimiser and the block size `M = L^{eM} ≥ M_c` an
upper bound `b_lower > 0` on `b_⋆` (the bounds `b_⋆ ≤ ¼ a₈`, `b_⋆ ≤ ½ r_*`, `C_V b_⋆ ≤ ¼ γ₀`,
`b_⋆ ≤ 2 r_G` and the conditions on `ε₁ = b_⋆` of `eq:deviation-a-star`;
`C_V = 64 √N c_dom C_rl e^{640 κ₁} M⁸` and the condition `M ε₁ ≤ a₉` of `thm:unit-lattice` depend
on `M`) such that, in the setting of the lemma with the block size `M`, if
`‖V_n(b) V^{(n)}(b)⁻¹ - id‖ ≤ b_⋆/2` on `𝖻(𝒪)` (`exists_bondsDeviation_le`), so that the
coordinates `B̃` are the logarithms of `V_n V^{(n)}⁻¹` with `‖B̃‖ ≤ b_⋆`,
`A(U) - A(Ũ) + 𝐆(𝖯_𝒪, V_n) ≥ ¼ γ₀ β̃²`: by `eq:deviation-expansion`
(`exists_abs_deviationRemainder_le`) and `thm:unit-lattice`(i)
(`exists_mul_deviationSq_le_deviationUnitForm`). -/
theorem exists_mul_deviationSq_le [ConnectedSpace G.carrier] (hL : 28 ≤ L) :
    ∃ γ₀ > 0, ∃ Mc : ℕ, ∀ (K : MinimiserConstants G r L) (Q : LocalisedBackgroundConstants)
      (eM : ℕ), Mc ≤ L ^ eM → ∃ bLower > 0,
      ∀ {C : CubeSystem} {H : HistoryTests C G} {eMc n : ℕ} {ℓ : Label C n} {hk : n < C.k}
      {a : ℝ} {P Q' : Finset (C.s (n + 1) hk).Idx} {c : (C.s (n + 1) hk).Idx}
      {Vn : GField G (C.cellNum n)} {D : DomainSeq C.toScales C.eM C.eM_le_mT 27}
      {V' : Data G C.toScales} {U' : SupportField G (univ : Finset (Site C.size))}
      {𝒮 : DomainSeq C.toScales C.eM C.eM_le_mT 27}, C.eM = eM →
      H.DeviationTestSetting ℓ K hr hG eMc Q a P Q' c Vn D V' U' → IsDeviationSeq K D 𝒮 c →
      DeviationExplicitConstants K Q a → deviationBStar N L K.B₃ a ≤ bLower →
      bondsDeviation (C.bondsMeeting n hk.le (deviationDomain hk c)) Vn
          (H.deviationField hk hr hG K 𝒮 (U'.extend V'.background)) ≤
        ENNReal.ofReal (deviationBStar N L K.B₃ a / 2) →
      γ₀ / 4 * deviationSq c Vn (H.deviationField hk hr hG K 𝒮 (U'.extend V'.background)) ≤
        regionAction 1 (plaquettesIn univ) (U'.extend V'.background).toConfig -
          regionAction 1 (plaquettesIn univ)
            (H.deviationBackground hr hG K 𝒮 (U'.extend V'.background)).toConfig +
          H.𝔱.gaugeFixingFunction n hk (cubeGaugePoints hk c) Vn := by
  obtain ⟨γ₀, hγ₀, Mc₁, hunit⟩ := exists_mul_deviationSq_le_deviationUnitForm (L := L) hr hG
  obtain ⟨Mc₂, hrem⟩ := exists_abs_deviationRemainder_le hr hG hL
  refine ⟨γ₀, hγ₀, max Mc₁ Mc₂, fun K Q eM hM ↦ ?_⟩
  obtain ⟨b₉, hb₉, hunit⟩ := hunit K eM (le_of_max_le_left hM)
  obtain ⟨CV, hCV, b₀, hb₀, hrem⟩ := hrem K Q eM (le_of_max_le_right hM)
  have hCV₁ : 0 < 4 * (CV + 1) := by positivity
  refine ⟨min (min b₉ b₀) (min (2 * r) (γ₀ / (4 * (CV + 1)))),
    lt_min (lt_min hb₉ hb₀) (lt_min (mul_pos two_pos hr.pos) (div_pos hγ₀ hCV₁)),
    fun {C H eMc n ℓ hk a P Q' c Vn D V' U' 𝒮} heM hS h𝒮 ha hb hcl ↦ ?_⟩
  simp only [le_min_iff] at hb
  obtain ⟨⟨hb₉', hb₀'⟩, hbr, hbγ⟩ := hb
  set W := H.deviationField hk hr hG K 𝒮 (U'.extend V'.background) with hW
  -- on `𝖻^*(𝒪)`, `‖V_n(b) V^{(n)}(b)⁻¹ - id‖ ≤ b_⋆/2 ≤ r_G`
  have hmem : ∀ b ∈ C.stepStarBonds n hk (deviationDomain hk c),
      bondDeviation Vn W b ≤ ENNReal.ofReal r :=
    fun b hb ↦ (bondDeviation_le_bondsDeviation (Scales.stepStarBonds_subset _ _ _ hb)).trans
      (hcl.trans (ENNReal.ofReal_le_ofReal (by linarith)))
  have hβ : 0 ≤ deviationSq c Vn W := by
    rw [deviationSq, ← Scales.fluctPairing_starBondLog_self (hG := hG) hr hmem,
      fluctPairing_self_eq_sum_norm_sq]
    positivity
  have hu := hunit heM hS h𝒮 ha hb₉' hmem
  have hr' := (abs_le.1 (hrem heM hS h𝒮 ha hb₀' hcl)).2
  -- `C_V b_⋆ ≤ ¼ γ₀`
  have hCb : CV * deviationBStar N L K.B₃ a ≤ γ₀ / 4 := by
    have := (le_div_iff₀ hCV₁).1 hbγ
    nlinarith [ha.bStar_nonneg]
  have hCβ := mul_le_mul_of_nonneg_right hCb hβ
  rw [deviationRemainder] at hr'
  linarith

end HistoryTests

end WilsonLoop

end CoreLean
