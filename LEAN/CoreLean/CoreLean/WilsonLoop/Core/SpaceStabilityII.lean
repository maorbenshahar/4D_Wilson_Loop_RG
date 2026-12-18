import CoreLean.SS6p
import CoreLean.WilsonLoop.Core.SpaceStability

/-!
# The moves keep the pairs in the spaces — `prop:space-stability`(ii)

Core (`Continuum Limit Drafts/BALABAN_CORE.tex`) `prop:space-stability`(ii): there are numbers
`a₆ ∈ (0, ½c₁₃]` and `c₁₅ > 0`, depending on `L` and `G` only, such that for `α₀, α₁ ≤ a₆` the
moved pair (`eq:moved-pair`) of a representative of `𝔘^c_j(X; ½α₀, ½α₁)` by a field `𝐀` and a
function `ψ'` with values in `𝔤^c` whose five numbers of `eq:shift-domain` are at most
`ρ ≤ c₁₅ min{α₀, α₁}` belongs to `𝔘^c_j(X; α₀, α₁)`.  This file states it for our pairs, with
upstream's quantifiers (`RetainedSmallField.space_stability_ii`): the numbers are given for the
constants `P₀` of the derived configurations and are uniform in the cube system.

The proof has three parts.  The conditions (i)–(iii) follow from `prop:space-stability`(i)
(`IsPairSpaceRep.exists_move_half`).  The condition (iv) asks that the derived configurations of
the moved configuration satisfy `eq:pair-space-derived` with `α₀` (`exists_derivedBounds_move`,
from upstream's `space_stability_ii`) and be defined (`exists_derivedCharts_move`, stated here and
not yet proved).

## Main statements

* `CoreLean.WilsonLoop.IsPairSpaceRep.exists_move_half`: the conditions (i)–(iii) of the moved pair
  with `(α₀, α₁, α₀)`.
* `CoreLean.WilsonLoop.exists_derivedBounds_move`: the bounds of the condition (iv) of the moved
  pair; `CoreLean.WilsonLoop.exists_derivedCharts_move`: its charts (sorried).
* `CoreLean.WilsonLoop.pairConfig_movedPair`: upstream's moved configuration is ours.
* `CoreLean.WilsonLoop.exists_spaceStability_ii`: **`prop:space-stability`(ii)**;
  `exists_move_mem_pairSpace`, the membership in `𝔘^c_j(X; α₀, α₁)`.
* `CoreLean.WilsonLoop.CorePairSetting.derived_iff`: our condition (iv) is upstream's, for the
  transported real part and pair.
* `CoreLean.RetainedSmallField.PairSetting.two_mul_mul_pow_mc_le`: upstream's side condition
  `2(27 + L) M_c ≤ M` for `L ≥ 9`.

## Implementation notes

* **The bounds of (iv).**  Upstream proves them in `RetainedSmallField.space_stability_ii`
  (through `moved_order_bound`: the disc of configurations and the lemma of Schwarz of the Core's
  proof) for upstream's pairs; our representatives with their condition (iv) are upstream's pairs
  with the same constants (`IsPairSpaceRep.pairConditions`, `CorePairSetting.derived_iff`), so
  `exists_derivedBounds_move` is upstream's conclusion read back.
* **The charts of (iv).**  Our condition (iv) asks the derived configurations to be defined
  (`DerivedCharts`, a chart of `lem:support-moved-minimiser`); upstream's asks the hypotheses of
  `def:derived-minimiser` only, and proves no chart for a moved configuration.  The Core proves it
  in the proof of (ii), "The data": the deviation `B_τ` of the data of `𝐔_τ = e^{ia₀𝔷_τ}U` from
  the data `V₀` of `U` is defined and small, and `U_{m,Z}(𝐔_τ; U) = (e^{ia₀ℋ(𝔟_{B_τ})}U₀)^{w_{B_τ}}`
  by `thm:background-field`(ii), (iii) (`exists_derivedCharts_move`, at `τ = 1`).
* The Core's consequence for the terms (`eq:shifted-term`, holomorphy and the bound
  `E₀e^{-κd_j(X)}`) is not stated here.

## References

* Core `prop:space-stability`(ii), `def:pair-space`(iv), `eq:pair-space-derived`,
  `def:derived-minimiser`, `lem:support-moved-minimiser`, `thm:background-field`.
-/

open Set

noncomputable section

namespace CoreLean

variable {N : ℕ}

namespace RetainedSmallField

/-- **Upstream's side condition `2(27 + L) M_c ≤ M`** of `space_stability_ii` for `L ≥ 9`, from
`M ≥ L² M_c` (`def:block-size`): `2(27 + L) ≤ L²`. -/
theorem PairSetting.two_mul_mul_pow_mc_le [NeZero N] {G : GaugeGroup N} {hG : G.LieInput}
    {S : Lattices.SeqDom} (Q : PairSetting hG S) (hL : 9 ≤ S.L) :
    2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM := by
  have h₂ : 2 * (27 + S.L) ≤ S.L ^ 2 := by nlinarith
  calc 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ 2 * S.L ^ Q.mc := Nat.mul_le_mul_right _ h₂
    _ = S.L ^ (Q.mc + 2) := by ring
    _ ≤ S.L ^ S.mM := Nat.pow_le_pow_right S.Lpos Q.mc_add_two_le

end RetainedSmallField

namespace WilsonLoop

open Lattices RetainedSmallField RetainedVariational

/-! ### The condition (iv) as upstream's -/

/-- **Our condition (iv) is upstream's** (Core, `def:pair-space`(iv)): for a pair on the bonds of
`X` and a real part, the condition is upstream's `DerivedCharts ∧ DerivedBounds` on the closed
union of the cells of `X`, for upstream's real part `U.toSupportedOfEq` and upstream's pair
`pairOnEquiv q`. -/
theorem CorePairSetting.derived_iff [NeZero N] {C : CubeSystem} {G : GaugeGroup N}
    (Q : CorePairSetting N C G) {j : ℕ} {X : Finset (Site C.size)} {α₀ : ℝ} {q : PairOn N X}
    {U : SupportField G X} :
    Q.Derived j X α₀ (U.extend 1).toConfig q.toConfig ↔
      DerivedCharts C.seqDom Q.consts Q.eMc Q.pair.mc_le Q.pair.m₁_le j (C.toTorus X)
          (supportedConfigValue C.seqDom (fineSet C.seqDom (C.toTorus X))
            (U.toSupportedOfEq (C.fineSet_toTorus X)))
          (pairConfig C.seqDom (pairOnEquiv (C.fineSet_toTorus X) q)) ∧
        DerivedBounds C.seqDom Q.consts Q.eMc Q.pair.mc_le Q.pair.m₁_le j (C.toTorus X) α₀
          (supportedConfigValue C.seqDom (fineSet C.seqDom (C.toTorus X))
            (U.toSupportedOfEq (C.fineSet_toTorus X)))
          (pairConfig C.seqDom (pairOnEquiv (C.fineSet_toTorus X) q)) := by
  rw [SupportField.supportedConfigValue_toSupportedOfEq, pairConfig_eq_cast (C.fineSet_toTorus X),
    Equiv.symm_apply_apply]
  rfl

/-- **Upstream's moved configuration is ours** (Core `eq:moved-pair`): the first entry of
upstream's moved pair `movedPair` of the transported pair, by the transported field, is the first
entry of the transported moved pair `PairOn.move`, at the spacing `a₀` of the sequence; so are
their configurations (the function `ψ'` enters the second entries only). -/
theorem pairConfig_movedPair [NeZero N] {n : ℕ} [NeZero n] {S' : SeqDom}
    {h : n = SequenceAverages.N0 S'} {X : Finset (Site n)} {X' : Set (Tor (ellT S'.L S'.mT))}
    (hX : fineSet S' X' = Site.cast h '' (X : Set (Site n))) {G : GaugeGroup N}
    (hG : G.LieInput) (q : PairOn N X) (A : Form1 N n) (ψ₀ : Form0 N n)
    (ψ : Form0 N (SequenceAverages.N0 S')) :
    pairConfig S' (movedPair S' hG (pairOnEquiv hX q) (Form1.cast h A) ψ) =
      (q.move (PairConcrete.aC S') hG A ψ₀).toConfig.cast h := by
  have h₁ : (movedPair S' hG (pairOnEquiv hX q) (Form1.cast h A) ψ).1 =
      (pairOnEquiv hX (q.move (PairConcrete.aC S') hG A ψ₀)).1 := by
    funext b
    obtain ⟨b, rfl⟩ := (bondsInEquivOfEq hX).surjective b
    rw [pairOnEquiv_apply_fst, Equiv.symm_apply_apply, PairOn.move_U]
    change MovedPlaquette.move (pairConfig S' (pairOnEquiv hX q)) (Form1.cast h A)
      (SequenceAverages.a0 S') b.1.1 (b.1.2.cast h) = _
    rw [MovedPlaquette.move, pairConfig_eq_cast hX, Equiv.symm_apply_apply, Config.cast_apply_cast,
      Form1.cast_apply_cast, PairOn.toConfig_of_mem q b.2, PairConcrete.aC, mul_smul]
  calc pairConfig S' (movedPair S' hG (pairOnEquiv hX q) (Form1.cast h A) ψ)
      = pairConfig S' (pairOnEquiv hX (q.move (PairConcrete.aC S') hG A ψ₀)) := by
        simp only [pairConfig, h₁]
    _ = _ := by rw [pairConfig_eq_cast hX, Equiv.symm_apply_apply]

/-! ### The conditions (i)–(iii) -/

section Half

variable [NeZero N] {C : CubeSystem} {G : GaugeGroup N} (P : PairSpaceParams N C G) {j : ℕ}
  {X : Finset (Site C.size)} {α₀ α₁ ρ : ℝ} {q : PairOn N X} {U : SupportField G X}
  {A' A : Form1 N C.size} {ψ : Form0 N C.size}

/-- **The conditions (i)–(iii) of the moved pair** (Core, the proof of `prop:space-stability`(ii),
"The conditions (i)–(iii)"): the moved pair of a representative with `(½α₀, ½α₁, ½α₀)`,
`α₀, α₁ ≤ c₁₃`, by a field and a function with values in `𝔤^c` of the size `ρ` with
`C₂₂ρ ≤ ½α₀` and `4ρ ≤ α₁`, satisfies the conditions (i)–(iii) with `(α₀, α₁, α₀)` and the same
real part, by `prop:space-stability`(i). -/
theorem IsPairSpaceRep.exists_move_half [CompactSpace G.carrier] [ConnectedSpace G.carrier]
    (hq : IsPairSpaceRep C G P.βd P.Br j (α₀ / 2) (α₁ / 2) (α₀ / 2) q U A') (hj : j ≤ C.k)
    (hα₀ : 0 ≤ α₀) (hα₁ : 0 ≤ α₁) (hα₀c : α₀ ≤ spaceStabilityC13 N)
    (hα₁c : α₁ ≤ spaceStabilityC13 N) (hρc : ρ ≤ spaceStabilityC13 N)
    (hρ₀ : spaceStabilityC22 N * ρ ≤ α₀ / 2) (hρ₁ : 4 * ρ ≤ α₁) (hA : ∀ μ x, A μ x ∈ G.lieC)
    (hψ : ∀ x, ψ x ∈ G.lieC)
    (hs : IsShiftOfSize C.toScales (U.extend 1).toConfig X j P.βd ρ A ψ) :
    ∃ A'' : Form1 N C.size, IsPairSpaceRep C G P.βd P.Br j α₀ α₁ α₀
      (q.move (C.spacing 0) P.setting.hG A ψ) U A'' := by
  obtain ⟨A'', h⟩ := hq.exists_move P hj (by positivity) (by positivity) (by linarith) hρc hA hψ hs
  exact ⟨A'', h.mono P.Br_nonneg (by linarith) (by linarith) (by linarith)⟩

end Half

/-! ### The condition (iv) -/

/-- **The bounds of the condition (iv) of the moved pair** (Core, the proof of
`prop:space-stability`(ii), "A disc of configurations", "The crude bound on the disc", "The lemma
of Schwarz"): there are numbers `a, c > 0`, depending on `L` and on the constants `P₀` of the
derived configurations only, such that for `0 ≤ α₀, α₁ ≤ a`, a representative of
`𝔘^c_j(X; ½α₀, ½α₁)` with its condition (iv), and a move of the size `ρ ≤ c min{α₀, α₁}`, the
derived configurations of the moved configuration satisfy `eq:pair-space-derived` with `α₀`
(upstream's `DerivedBounds`).  From upstream's `space_stability_ii`, for our representative as
upstream's pair (`IsPairSpaceRep.pairConditions`, with its condition (iv),
`CorePairSetting.derived_iff`) and the five numbers of the move as upstream's
(`IsShiftOfSize.upstream_le`). -/
theorem exists_derivedBounds_move [NeZero N] (G : GaugeGroup N) [CompactSpace G.carrier]
    [ConnectedSpace G.carrier] (hG : G.LieInput) (R₀ : SeqDom) (P₀ : DerivedConstants hG R₀.L)
    (hP₀ : P₀.Good) :
    ∃ a c : ℝ, 0 < a ∧ 0 < c ∧ ∀ {C : CubeSystem} (P : PairSpaceParams N C G), C.L = R₀.L →
      P.setting.consts.SameNumbers P₀ → 28 ≤ C.L →
    ∀ {j : ℕ}, j ≤ C.k → ∀ {X : Finset (Site C.size)} {α₀ α₁ : ℝ}, 0 ≤ α₀ → 0 ≤ α₁ → α₀ ≤ a →
      α₁ ≤ a → ∀ {q : PairOn N X} {U : SupportField G X} {A' : Form1 N C.size},
      IsPairSpaceRep C G P.βd P.Br j (α₀ / 2) (α₁ / 2) (α₀ / 2) q U A' →
      P.setting.Derived j X (α₀ / 2) (U.extend 1).toConfig q.toConfig →
    ∀ {A : Form1 N C.size} {ψ : Form0 N C.size} {ρ : ℝ}, (∀ μ x, A μ x ∈ G.lieC) →
      (∀ x, ψ x ∈ G.lieC) → ρ ≤ c * min α₀ α₁ →
      IsShiftOfSize C.toScales (U.extend 1).toConfig X j P.βd ρ A ψ →
      DerivedBounds C.seqDom P.setting.consts P.setting.eMc P.setting.pair.mc_le
        P.setting.pair.m₁_le j (C.toTorus X) α₀ ((U.extend 1).toConfig.cast C.size_eq_N0)
        ((q.move (C.spacing 0) P.setting.hG A ψ).toConfig.cast C.size_eq_N0) := by
  obtain ⟨a₆, c₁₅, ha, hc, H⟩ :=
    space_stability_ii G hG G.isClosed_mats G.isConnected_carrier R₀ P₀ hP₀
  refine ⟨a₆, c₁₅, ha, hc, ?_⟩
  intro C P hL hSame h28 j hj X α₀ α₁ hα₀ hα₁ hα₀a hα₁a q U A' hq hD A ψ ρ hA hψ hρ hs
  -- the move with the size `ρ⁺ = max ρ 0`
  have hmin : 0 ≤ c₁₅ * min α₀ α₁ := mul_nonneg hc.le (le_min hα₀ hα₁)
  have hs' := hs.mono_const (le_max_left ρ 0)
  set D := DomainSeq.torus C.toScales C.eM C.eM_le_mT 1 0 (Nat.zero_le _)
  have hXD := D.ef_preimage_toTorus X
  set h := D.size_eq_N0
  obtain ⟨hA₁, hA₂, hA₃, hψ₁, hψ₂⟩ := hs'.upstream_le D (le_max_right ρ 0)
  have hAl : ∀ μ y, Form1.cast h A μ y ∈ G.lieC := fun μ y ↦ by
    rw [← Site.cast_cast_symm h y, Form1.cast_apply_cast]
    exact hA μ _
  have hψl : ∀ y, Form0.castₗ h ψ y ∈ G.lieC := fun y ↦ by
    rw [← Site.cast_cast_symm h y, Form0.castₗ_apply_cast]
    exact hψ _
  -- our representative as upstream's, with its condition (iv)
  have hD' := (P.setting.derived_iff.1 hD).2
  have hrep := (hq.pairConditions D (Q := P.setting.pair) (by positivity) (by positivity)).toRep hD'
  have hϱ : P.setting.pair.P.ϱ ≤ P.setting.pair.layer.ϱb := P.setting.layer_ϱb.ge
  have h₂ := P.setting.pair.two_mul_mul_pow_mc_le (by
    change 9 ≤ C.L
    omega)
  have := (H D.toSeqDom P.setting.pair hL hSame hϱ h₂ hj hα₀ hα₁ hα₀a hα₁a hrep (Form1.cast h A)
    hAl (Form0.castₗ h ψ) hψl (max_le hρ hmin) hA₁ hA₂ hA₃ hψ₁ hψ₂).1.derived
  rw [pairConfig_movedPair hXD, SupportField.supportedConfigValue_toSupportedOfEq hXD U,
    PairConcrete.aC, D.a0_toSeqDom] at this
  exact this

/-- **The derived configurations of the moved configuration are defined** (Core, the proof of
`prop:space-stability`(ii), "The data", with `lem:support-moved-minimiser` and
`thm:background-field`(ii), (iii); the condition (iv) of `def:pair-space` asks it): there are
numbers `a, c > 0`, depending on `L` and on the constants `P₀` only, such that for `0 ≤ α₀, α₁ ≤ a`,
a representative of `𝔘^c_j(X; ½α₀, ½α₁)` with its condition (iv), and a move of the size
`ρ ≤ c min{α₀, α₁}`, the derived configurations `U_{m,Z}(e^{ia₀𝐀}𝐔; U)` and `U_{m,Z}(U; U)` have
charts (`DerivedCharts`).  The Core: the deviation of the data of the moved configuration from
that of `U` is at most `2C'₃α₁ ≤ C_dε₁`, so that the configuration of `thm:background-field` at it
is a chart. -/
theorem exists_derivedCharts_move [NeZero N] (G : GaugeGroup N) [CompactSpace G.carrier]
    [ConnectedSpace G.carrier] (hG : G.LieInput) (R₀ : SeqDom) (P₀ : DerivedConstants hG R₀.L)
    (hP₀ : P₀.Good) :
    ∃ a c : ℝ, 0 < a ∧ 0 < c ∧ ∀ {C : CubeSystem} (P : PairSpaceParams N C G), C.L = R₀.L →
      P.setting.consts.SameNumbers P₀ → 28 ≤ C.L →
    ∀ {j : ℕ}, j ≤ C.k → ∀ {X : Finset (Site C.size)} {α₀ α₁ : ℝ}, 0 ≤ α₀ → 0 ≤ α₁ → α₀ ≤ a →
      α₁ ≤ a → ∀ {q : PairOn N X} {U : SupportField G X} {A' : Form1 N C.size},
      IsPairSpaceRep C G P.βd P.Br j (α₀ / 2) (α₁ / 2) (α₀ / 2) q U A' →
      P.setting.Derived j X (α₀ / 2) (U.extend 1).toConfig q.toConfig →
    ∀ {A : Form1 N C.size} {ψ : Form0 N C.size} {ρ : ℝ}, (∀ μ x, A μ x ∈ G.lieC) →
      (∀ x, ψ x ∈ G.lieC) → ρ ≤ c * min α₀ α₁ →
      IsShiftOfSize C.toScales (U.extend 1).toConfig X j P.βd ρ A ψ →
      DerivedCharts C.seqDom P.setting.consts P.setting.eMc P.setting.pair.mc_le
        P.setting.pair.m₁_le j (C.toTorus X) ((U.extend 1).toConfig.cast C.size_eq_N0)
        ((q.move (C.spacing 0) P.setting.hG A ψ).toConfig.cast C.size_eq_N0) := by
  sorry

/-! ### `prop:space-stability`(ii) -/

/-- **`prop:space-stability`(ii): the moves keep the pairs in the spaces.**  There are numbers
`a₆ ∈ (0, c₁₃]` and `c₁₅ > 0`, depending on `L` and on the constants `P₀` of the derived
configurations only (so on `L` and `G`), such that for every cube system with this `L`, the Core's
`L ≥ 28`, and the constants `P₀`, and for `0 ≤ α₀, α₁ ≤ a₆`: the moved pair of a representative
of `𝔘^c_j(X; ½α₀, ½α₁)` (conditions (i)–(iv)) by a field `𝐀` and a function `ψ'` with values in
`𝔤^c` whose five numbers of `eq:shift-domain` are at most `ρ ≤ c₁₅ min{α₀, α₁}` satisfies the
conditions (i)–(iv) of `𝔘^c_j(X; α₀, α₁)`, with the same real part `U`.  The Core has
`a₆ ≤ ½c₁₃`; here `a₆ ≤ c₁₃`, which is the condition `½(α₀ + α₁) ≤ c₁₃` of the proof. -/
theorem exists_spaceStability_ii [NeZero N] (G : GaugeGroup N) [CompactSpace G.carrier]
    [ConnectedSpace G.carrier] (hG : G.LieInput) (R₀ : SeqDom) (P₀ : DerivedConstants hG R₀.L)
    (hP₀ : P₀.Good) :
    ∃ a₆ c₁₅ : ℝ, 0 < a₆ ∧ a₆ ≤ spaceStabilityC13 N ∧ 0 < c₁₅ ∧
      ∀ {C : CubeSystem} (P : PairSpaceParams N C G), C.L = R₀.L →
      P.setting.consts.SameNumbers P₀ → 28 ≤ C.L →
    ∀ {j : ℕ}, j ≤ C.k → ∀ {X : Finset (Site C.size)} {α₀ α₁ : ℝ}, 0 ≤ α₀ → 0 ≤ α₁ → α₀ ≤ a₆ →
      α₁ ≤ a₆ → ∀ {q : PairOn N X} {U : SupportField G X} {A' : Form1 N C.size},
      IsPairSpaceRep C G P.βd P.Br j (α₀ / 2) (α₁ / 2) (α₀ / 2) q U A' →
      P.setting.Derived j X (α₀ / 2) (U.extend 1).toConfig q.toConfig →
    ∀ {A : Form1 N C.size} {ψ : Form0 N C.size} {ρ : ℝ}, (∀ μ x, A μ x ∈ G.lieC) →
      (∀ x, ψ x ∈ G.lieC) → ρ ≤ c₁₅ * min α₀ α₁ →
      IsShiftOfSize C.toScales (U.extend 1).toConfig X j P.βd ρ A ψ →
      ∃ A'' : Form1 N C.size, IsPairSpaceRep C G P.βd P.Br j α₀ α₁ α₀
          (q.move (C.spacing 0) P.setting.hG A ψ) U A'' ∧
        P.setting.Derived j X α₀ (U.extend 1).toConfig
          (q.move (C.spacing 0) P.setting.hG A ψ).toConfig := by
  obtain ⟨ab, cb, hab, hcb, hB⟩ := exists_derivedBounds_move G hG R₀ P₀ hP₀
  obtain ⟨ac, cc, hac, hcc, hC⟩ := exists_derivedCharts_move G hG R₀ P₀ hP₀
  have h13 := spaceStabilityC13_pos (N := N)
  have h22 := spaceStabilityC22_pos (N := N)
  have h10 := ten_le_spaceStabilityC22 (N := N)
  refine ⟨min (min ab ac) (spaceStabilityC13 N), min (min cb cc) (1 / (2 * spaceStabilityC22 N)),
    lt_min (lt_min hab hac) h13, min_le_right _ _, lt_min (lt_min hcb hcc) (by positivity), ?_⟩
  intro C P hL hSame h28 j hj X α₀ α₁ hα₀ hα₁ hα₀a hα₁a q U A' hq hD A ψ ρ hA hψ hρ hs
  have hmin : 0 ≤ min α₀ α₁ := le_min hα₀ hα₁
  have hρb : ρ ≤ cb * min α₀ α₁ :=
    hρ.trans (mul_le_mul_of_nonneg_right ((min_le_left _ _).trans (min_le_left _ _)) hmin)
  have hρc : ρ ≤ cc * min α₀ α₁ :=
    hρ.trans (mul_le_mul_of_nonneg_right ((min_le_left _ _).trans (min_le_right _ _)) hmin)
  have hρ₂ : ρ ≤ 1 / (2 * spaceStabilityC22 N) * min α₀ α₁ :=
    hρ.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hmin)
  have hα₀b : α₀ ≤ ab := hα₀a.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hα₁b : α₁ ≤ ab := hα₁a.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hα₀c : α₀ ≤ ac := hα₀a.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hα₁c : α₁ ≤ ac := hα₁a.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hα₀13 : α₀ ≤ spaceStabilityC13 N := hα₀a.trans (min_le_right _ _)
  have hα₁13 : α₁ ≤ spaceStabilityC13 N := hα₁a.trans (min_le_right _ _)
  -- `C₂₂ρ ≤ ½ min{α₀, α₁}`, hence `C₂₂ρ ≤ ½α₀`, `4ρ ≤ α₁` and `ρ ≤ c₁₃`
  have hCρ : spaceStabilityC22 N * ρ ≤ min α₀ α₁ / 2 := by
    have := mul_le_mul_of_nonneg_left hρ₂ h22.le
    have e : spaceStabilityC22 N * (1 / (2 * spaceStabilityC22 N)) = 1 / 2 := by
      field_simp
    rw [← mul_assoc, e] at this
    linarith
  have hm₀ := min_le_left α₀ α₁
  have hm₁ := min_le_right α₀ α₁
  obtain ⟨A'', hrep⟩ := hq.exists_move_half P hj hα₀ hα₁ hα₀13 hα₁13 (by nlinarith) (by linarith)
    (by nlinarith) hA hψ hs
  exact ⟨A'', hrep, hC P hL hSame h28 hj hα₀ hα₁ hα₀c hα₁c hq hD hA hψ hρc hs,
    hB P hL hSame h28 hj hα₀ hα₁ hα₀b hα₁b hq hD hA hψ hρb hs⟩

/-- **`prop:space-stability`(ii), the membership**: the moved pair belongs to `𝔘^c_j(X; α₀, α₁)`
(`pairSpace P j X α₀ α₁ α₀`). -/
theorem exists_move_mem_pairSpace [NeZero N] (G : GaugeGroup N) [CompactSpace G.carrier]
    [ConnectedSpace G.carrier] (hG : G.LieInput) (R₀ : SeqDom) (P₀ : DerivedConstants hG R₀.L)
    (hP₀ : P₀.Good) :
    ∃ a₆ c₁₅ : ℝ, 0 < a₆ ∧ a₆ ≤ spaceStabilityC13 N ∧ 0 < c₁₅ ∧
      ∀ {C : CubeSystem} (P : PairSpaceParams N C G), C.L = R₀.L →
      P.setting.consts.SameNumbers P₀ → 28 ≤ C.L →
    ∀ {j : ℕ}, j ≤ C.k → ∀ {X : Finset (Site C.size)} {α₀ α₁ : ℝ}, 0 ≤ α₀ → 0 ≤ α₁ → α₀ ≤ a₆ →
      α₁ ≤ a₆ → ∀ {q : PairOn N X} {U : SupportField G X} {A' : Form1 N C.size},
      IsPairSpaceRep C G P.βd P.Br j (α₀ / 2) (α₁ / 2) (α₀ / 2) q U A' →
      P.setting.Derived j X (α₀ / 2) (U.extend 1).toConfig q.toConfig →
    ∀ {A : Form1 N C.size} {ψ : Form0 N C.size} {ρ : ℝ}, (∀ μ x, A μ x ∈ G.lieC) →
      (∀ x, ψ x ∈ G.lieC) → ρ ≤ c₁₅ * min α₀ α₁ →
      IsShiftOfSize C.toScales (U.extend 1).toConfig X j P.βd ρ A ψ →
      q.move (C.spacing 0) P.setting.hG A ψ ∈ pairSpace P j X α₀ α₁ α₀ := by
  obtain ⟨a₆, c₁₅, ha, ha13, hc, h⟩ := exists_spaceStability_ii G hG R₀ P₀ hP₀
  refine ⟨a₆, c₁₅, ha, ha13, hc, ?_⟩
  intro C P hL hSame h28 j hj X α₀ α₁ hα₀ hα₁ hα₀a hα₁a q U A' hq hD A ψ ρ hA hψ hρ hs
  obtain ⟨A'', hrep, hD'⟩ := h P hL hSame h28 hj hα₀ hα₁ hα₀a hα₁a hq hD hA hψ hρ hs
  exact ⟨_, A'', hrep, hD'⟩

end WilsonLoop

end CoreLean
