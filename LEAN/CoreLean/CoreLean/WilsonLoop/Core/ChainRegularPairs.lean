import CoreLean.BGT1
import CoreLean.RetainedLandauBox
import CoreLean.WilsonLoop.Core.ChainRegularLevel
import CoreLean.WilsonLoop.Core.LevelRegularFamily
import CoreLean.WilsonLoop.Core.MinimalBackgroundBase
import CoreLean.WilsonLoop.Core.TorusMovedBackground

/-!
# The pairs of the regular minimal configurations of a level — `lem:critical-membership`

The families of terms of a level are functions of the pairs of the spaces `𝔘^c_{j+1}(X; α₀, α₁)`
(Core `def:pair-space`, `def:regular-terms`), and the induction on the levels reads them at the
regular minimal configurations of the level (`ZeroCouplingSetting.chainRegularLevel`), whose
definition bounds the plaquettes and the current only.  This file proves that the pairs
`(U|_X, J(U)|_X)` of these configurations lie in the spaces, for a regular constant small against
`α₀`, uniformly in the torus and the level.  It is Core `lem:critical-membership`, whose hypothesis
on the gauges of `def:pair-space`(i) on the boxes of the covering space is supplied by
`prop:landau-variants`.  Upstream has the two steps together in `lem:background-terms`
(`background_terms`); here its hypotheses are read off the chain.

## Main statements

* `ZeroCouplingSetting.exists_regularField_criticalField_of_mem_chainRegularLevel`:
  the regular minimal configurations of a level are regular and critical fields of upstream's
  sequence of the level.
* `ZeroCouplingSetting.eventually_currentPair_mem_pairSpace_of_mem_chainRegularLevel`: their pairs
  lie in the pair spaces of the pair setting of admissible numbers.

## References

* Core `def:pair-space`, `lem:critical-membership`, `prop:landau-variants`, `lem:background-terms`,
  `def:regular-fields`, `def:minimal`.
-/

open Set Filter
open scoped Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom MultiscaleAverages RetainedSmallField RetainedVariational RetainedGauge
  GaugeGroup

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}

namespace ZeroCouplingSetting

/-- **A regular minimal configuration of a level is a regular and critical field of upstream's**
(Core `def:regular-fields`, `def:minimal`): for `α` below a number which depends on the setting
only, a configuration `U` of `chainRegularLevel n m α (j + 1)`, read on the sequence of domains of
the level, is a regular field with the constant `α` and a critical field.

The bounds of the plaquettes and of the current are those of `restrict_univ_mem_regularFields_iff`.
The averages of `U` are regular data with the constant `2α`
(`DomainSeq.isRegularData_torus_ofLayer_fieldAverage`), and `U` is their minimal configuration, so
it is critical (`MinimalOrbit.criticalField_of_isMinimal`). -/
theorem exists_regularField_criticalField_of_mem_chainRegularLevel (P : ZeroCouplingSetting G L) :
    ∃ α₀ > (0 : ℝ), ∀ α, 0 ≤ α → α ≤ α₀ → ∀ n m : ℕ,
      (P.chainScales n m).AdmitsStep (L ^ P.e) (n + 1) → ∀ j (hj : j ≤ n),
      ∀ U ∈ P.chainRegularLevel n m α (j + 1) (Nat.succ_le_succ hj),
        RegularField (P.levelSeqDom n m j hj) G.lieInput_of_compactSpace
            (U.toConfig.cast (P.size_eq_N0_levelSeqDom hj)) α ∧
          CriticalField (P.levelSeqDom n m j hj) G.lieInput_of_compactSpace
            (U.toConfig.cast (P.size_eq_N0_levelSeqDom hj)) := by
  have ha₁ := P.K.a₁v_pos
  have hc₂ : 0 < regAvgSmallConst G P.r L :=
    regAvgSmallConst_pos G P.isLogRadius.pos (by have := P.three_le_L; omega)
  refine ⟨min (regAvgSmallConst G P.r L) (P.K.a₁v / 2), lt_min hc₂ (half_pos ha₁),
    fun α hα hαα₀ n m hm j hj U hU ↦ ?_⟩
  have hαc := hαα₀.trans (min_le_left _ _)
  have hαa : 2 * α ≤ P.K.a₁v := by linarith [hαα₀.trans (min_le_right _ _)]
  have hj' : j + 1 ≤ (P.chainScales n m).k := Nat.succ_le_succ hj
  have hK : P.K.Fits (P.levelTorus n m j hj) := P.fitsBlock_of_admitsStep hm _
  have hO := P.isMinimalOrbit.minimalOrbit_univ hK
  -- the averages of `U` are regular data, of which `U` is the minimal configuration
  have hd := DomainSeq.isRegularData_torus_ofLayer_fieldAverage (hr := P.isLogRadius) hj' hα hαc
    hU.2
  have hmin := isMinimal_torusBackground hK.two_mul_L_le hj' hO ha₁.le (hd.mono hαa)
  have hU₁ := hU.1
  dsimp only [torusAverageMinimiser] at hU₁
  rw [hU₁] at hmin
  have h1 := (restrict_univ_mem_regularFields_iff G.lieInput_of_compactSpace hα U).1 hU.2
  have h2 := hO.criticalField_of_isMinimal (by positivity) hαa hd hmin
  exact ⟨h1, h2⟩

/-- **The pairs of a regular minimal configuration of a level lie in the pair spaces** (Core
`lem:critical-membership`, with the gauges of `def:pair-space`(i) on the covering boxes from
`prop:landau-variants`; `lem:background-terms`): for admissible numbers `A` of a pair setting, in
the regime and for every `α₀ > 0` there is `ρ₀ > 0` such that, on every torus of the chain which
admits the step `n + 1` and at every level `j + 1 ≤ n + 1`, the pairs `(U|_X, J(U)|_X)` of a
configuration `U` of `chainRegularLevel n m ρ₀ (j + 1)` lie in the spaces `𝔘^c_{j+1}(X; α₀, α₁)` of
the pair setting of the numbers, for every `X` and every `α₁ > 0`.

The definition of `chainRegularLevel` bounds the plaquettes and the current of `U` only.  The gauges
on the covering boxes are those of upstream's `retained_landau_box`, which costs a factor of `ρ₀`
that depends on `L` and `G`, and the derived configurations are `U` itself, `U` being critical:
upstream's `background_terms` has both.  Its smallness conditions are linear in `ρ₀`; one of them
contains the block size `L^e`, so `ρ₀` depends on the setting. -/
theorem eventually_currentPair_mem_pairSpace_of_mem_chainRegularLevel [ConnectedSpace G.carrier]
    (hL : Odd L) {P₀ : DerivedConstants G.lieInput_of_compactSpace L} {A : PairSettingNumbers P₀}
    (hA : A.IsAdmissible) :
    ∀ᶠ P : ZeroCouplingSetting G L in regime G L, ∀ (hM : A.blockThreshold ≤ L ^ P.e) {α₀ : ℝ},
      0 < α₀ → ∃ ρ₀ > (0 : ℝ), ∀ n m : ℕ, (P.chainScales n m).AdmitsStep (L ^ P.e) (n + 1) →
        ∀ j (hj : j ≤ n), ∀ U ∈ P.chainRegularLevel n m ρ₀ (j + 1) (Nat.succ_le_succ hj),
        ∀ α₁ > (0 : ℝ), ∀ X, currentPair (P.levelSeqDom n m j hj) G.lieInput_of_compactSpace X
          (U.toConfig.cast (P.size_eq_N0_levelSeqDom hj)) ∈
            pairSpace₂ (P.levelPairSetting A hM n m j hj) (j + 1) X α₀ α₁ := by
  obtain ⟨S₀, hS₀⟩ : ∃ S₀ : SeqDom, S₀.L = L := ⟨refSeqDom L hL A.three_le_L, rfl⟩
  subst hS₀
  have h3 := S₀.three_le_L
  obtain ⟨m₁, hBox⟩ := retained_landau_box S₀ G G.lieInput_of_compactSpace G.isClosed_mats
    G.isConnected_carrier
  have hpow : 1 ≤ S₀.L ^ m₁ := Nat.one_le_pow _ _ (by omega)
  obtain ⟨c₅, B₂, c, hc₅, -, hc, hterms⟩ := background_terms G G.lieInput_of_compactSpace
    G.isClosed_mats G.isConnected_carrier S₀ (by nlinarith : 2 ≤ 21 * S₀.L * S₀.L ^ m₁) hBox
  obtain ⟨-, -, -, haV0, haV1, -, -⟩ := id hA.good
  filter_upwards [eventually_le_pow_e G S₀.L (S₀.L * (21 * S₀.L * S₀.L ^ m₁))] with P hMc hM α₀ hα₀
  have hm₁ : m₁ ≤ P.e := (Nat.pow_le_pow_iff_right (by omega : 1 < S₀.L)).1
    (le_trans (by calc
      S₀.L ^ m₁ = 1 * (1 * S₀.L ^ m₁) := by ring
      _ ≤ _ := by gcongr <;> omega) hMc)
  have hLe : S₀.L ≤ S₀.L ^ P.e := (Nat.le_mul_of_pos_right _ (by positivity)).trans hMc
  obtain ⟨α', hα', hreg⟩ := P.exists_regularField_criticalField_of_mem_chainRegularLevel
  -- the smallness conditions are linear in the constant
  have hlin (K d : ℝ) (hd : 0 < d) : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), K * ρ ≤ d :=
    (((continuous_const.mul continuous_id).tendsto' 0 0 (by simp)).mono_left
      nhdsWithin_le_nhds).eventually (Iic_mem_nhds hd)
  set B := max 1 ((S₀.L : ℝ) ^ 3 * B₂) with hB
  obtain ⟨ρ₀, hρ₀, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉⟩ := (eventually_mem_nhdsWithin.and <|
    (hlin 1 α' hα').and <| (hlin 1 P₀.aV0 haV0).and <|
    (hlin (20 * (S₀.L : ℝ) ^ 4 * (S₀.L : ℝ) ^ P.e) c₅ hc₅).and <| (hlin B c hc).and <|
    (hlin ((S₀.L : ℝ) ^ 2 * B) c hc).and <| (hlin ((S₀.L : ℝ) ^ 2 * (P₀.B₃ * (2 * B))) c hc).and <|
    (hlin (P₀.C_d' * (2 * B)) P₀.aV1' P₀.aV1'_pos).and <| (hlin (2 * B) P₀.aV1 haV1).and
    (hlin B α₀ hα₀)).exists
  refine ⟨ρ₀, hρ₀, fun n m hm j hj U hU α₁ hα₁ X ↦ ?_⟩
  obtain ⟨hUr, hUc⟩ := hreg ρ₀ (le_of_lt hρ₀) (by linarith) n m hm j hj U hU
  refine hterms (P.levelSeqDom n m j hj) (P.levelPairSetting A hM n m j hj) rfl hA.good
    (A.two_mul_pow_mc_le_pow_mM (P.levelSeqDom n m j hj) hM) hA.ϱ_le ?_ hm₁ hMc _
    (retained_regularField_mono _ _ _ (show ρ₀ ≤ P₀.aV0 by linarith) hUr) hUc ρ₀ hρ₀ hUr h₃ h₄ ?_
    ?_ ?_ ?_ (j + 1) (Nat.succ_le_succ hj) X ?_ α₀ α₁ h₉ hα₁
  · have := P.twentySeven_le_R
    change 2 * S₀.L ≤ P.R * S₀.L ^ P.e
    exact Nat.mul_le_mul (by omega) hLe
  · change (S₀.L : ℝ) ^ 2 * (B * ρ₀) ≤ c
    linarith
  · change (S₀.L : ℝ) ^ 2 * (P₀.B₃ * (2 * (B * ρ₀))) ≤ c
    linarith
  · change P₀.C_d' * (2 * (B * ρ₀)) ≤ P₀.aV1'
    linarith
  · change 2 * (B * ρ₀) ≤ P₀.aV1
    linarith
  · have hΩ := DomainSeq.toSeqDom_torus_Ω (S := P.chainScales n m) (he := Scales.le_mT_torusChain)
      (R := P.R) (j + 1) (Nat.succ_le_succ hj) (j + 1)
    rw [ite_eq_left le_rfl] at hΩ
    exact hΩ.symm ▸ subset_univ X

end ZeroCouplingSetting

end CoreLean.WilsonLoop
