module

public import CoreLean.WilsonLoop.Core.LabelBackground
public import CoreLean.WilsonLoop.Core.StepSupport
public import CoreLean.WilsonLoop.Core.SupportRestrictMinimiser

/-!
# `prop:comparison`(i) at a step: the new background is critical for the old sequence

The proof of `prop:history-regular`(ii) (Core, `Continuum Limit Drafts/BALABAN_CORE.tex`, "a step
from an order `n ≥ 1`") compares the background `U_n` of a label with the background `U_{n+1}` of
the label of a step from it, by `lem:step-plaquettes`, which rests on `lem:two-minimisers`(ii) for
two configurations critical for one sequence.  The sequence is the old one: its domains `Ω_j`,
`j ≤ n`, are those of the new sequence, which adds `Ω_{n+1}`, and by `prop:comparison`(i) the new
background, restricted to the support `W⁺` of the old label, is critical for the old sequence, for
its averages on the layers of the old sequence.  For `n ≥ 1` the two labels have the same support
`W⁺ = Ω₁^{∼2}`, since a step keeps `Ω₁`.

This file states these facts for the sequences of the labels, from the forms of `prop:comparison`(i)
on supports (`IsCritical.restrict_averages_of_Ω_subset`, upstream's
`RetainedVariational.retained_comparison_restrict_critical`), and the collar of `W⁺`, which holds
with no hypothesis on the numbers.

## Main statements

* `Label.hasCollar_supportPlus`, `Label.containsLayerBlocks_supportPlus`: `W⁺` has the collar of
  `def:support` for the sequence of its label, and contains the blocks of the bonds of the layers.
* `Label.supportPlus_step_of_one_le`: a step from an order `n ≥ 1` keeps `W⁺`.
* `Label.toDomainSeq_Ω_subset_step`: the domains of a label lie in those of a step from it.
* `Label.isCritical_restrict_of_step`: `prop:comparison`(i) for the new and the old sequence of a
  step.
* `Label.isCritical_restrict_backgroundField_step`: the background of the label of a step from an
  order `n ≥ 1`, restricted to `W⁺`, is critical for the old sequence for its averages.

## References

* Core, `prop:comparison`(i), `prop:history-regular`(ii) and its proof, `lem:step-plaquettes`,
  `def:density`(i), `def:support`, `def:label`.
-/

@[expose] public section

open Finset

namespace CoreLean.WilsonLoop

open SupportField

variable {N : ℕ} {C : CubeSystem} {G : GaugeGroup N} [CompactSpace G.carrier]

namespace Label

variable {n : ℕ} (ℓ : Label C n)

/-- **`W⁺` has the collar of `def:support`** for the sequence of its label: it is a support of
that sequence for the numbers `M₁ = 1`, `R₂ = 2` (`exists_support_toDomainSeq_eq_supportPlus_of_le`,
`R₂ M₁ a₁ = 2 a₁ ≤ M a₁`), whose collar is that of width `2 a₁`. -/
theorem hasCollar_supportPlus : ℓ.toDomainSeq.HasCollar ℓ.supportPlus := by
  have he : C.eM ≠ 0 := by have := C.eM₂_add_two_le; omega
  obtain ⟨W, hW⟩ := ℓ.exists_support_toDomainSeq_eq_supportPlus_of_le (eM₁ := 0) (R₂ := 2)
    (Nat.zero_le _) (Nat.zero_le _) (by
      rw [pow_zero, mul_one, pow_succ]
      exact Nat.mul_le_mul_right _ ((C.three_le_L.trans' (by norm_num)).trans
        (Nat.le_self_pow he _)))
  rw [← hW]
  exact W.hasCollar (by simp)

/-- **`W⁺` contains the blocks of the bonds of the layers** of the sequence of its label
(`DomainSeq.HasCollar.containsLayerBlocks`): the hypothesis `ContainsLayerBlocks` of
`Label.background_eq_axialMinimiser` holds for every label. -/
theorem containsLayerBlocks_supportPlus : ℓ.toDomainSeq.ContainsLayerBlocks ℓ.supportPlus :=
  ℓ.hasCollar_supportPlus.containsLayerBlocks C.two_mul_L_le_mul_pow_eM

variable {hk : n < C.k} (σ : ℓ.StepChoice hk) (hLR : 27 < 8 * C.L * C.R (n + 1))

/-- **A step from an order `n ≥ 1` keeps `W⁺`**: it keeps the domain `Ω₁`, from which
`W⁺ = Ω₁^{∼2}` is formed. -/
theorem supportPlus_step_of_one_le (hn : 1 ≤ n) : (ℓ.step σ hLR).supportPlus = ℓ.supportPlus := by
  rw [supportPlus_of_one_le _ (by omega), supportPlus_of_one_le _ hn, step_Ω_of_ne _ _ (by omega)]

/-- **The domains of a label lie in those of a step from it** (Core, `def:step-setting`): the step
keeps the domains `Ω_j`, `j ≠ n + 1`, and the label has no domain of the order `n + 1`. -/
theorem toDomainSeq_Ω_subset_step (j : ℕ) :
    ℓ.toDomainSeq.Ω j ⊆ (ℓ.step σ hLR).toDomainSeq.Ω j := by
  change ℓ.Ω j ⊆ (ℓ.step σ hLR).Ω j
  rcases eq_or_ne j (n + 1) with rfl | h
  · rw [ℓ.Ω_of_lt _ (by omega)]
    exact empty_subset _
  · rw [step_Ω_of_ne _ _ h]

variable {r : ℝ} {hr : G.IsLogRadius r} {hG : G.LieInput}

/-- **`prop:comparison`(i) at a step** (Core, the proof of `prop:history-regular`(ii)): for sets
`W ⊆ W₁` with the collars of `def:support` for the old and the new sequence, the restriction to `W`
of a field critical on `W₁` for the new sequence is critical on `W` for the old sequence, for its
averages on the layers of the old sequence (`IsCritical.restrict_averages_of_Ω_subset`, with
`toDomainSeq_Ω_subset_step`). -/
theorem isCritical_restrict_of_step [NeZero N] {α : ℝ} {V : Data G C.toScales}
    {W₁ W : Finset (Site C.size)} {U : GField G C.size}
    (hW₁ : (ℓ.step σ hLR).toDomainSeq.HasCollar W₁) (hW : ℓ.toDomainSeq.HasCollar W)
    (hWW : W ⊆ W₁) (h : IsCritical hr (ℓ.step σ hLR).toDomainSeq W₁ hG α V (restrict W₁ U)) :
    IsCritical hr ℓ.toDomainSeq W hG α (Data.averages hr U) (restrict W U) :=
  h.restrict_averages_of_Ω_subset (ℓ.toDomainSeq_Ω_subset_step σ hLR) C.two_mul_L_le_mul_pow_eM
    C.two_mul_L_le_mul_pow_eM hW₁ hW hWW

/-- **The new background is critical for the old sequence** (Core, the proof of
`prop:history-regular`(ii), "a step from an order `n ≥ 1`": the configurations `U_n` and `U_{n+1}`
of `lem:step-plaquettes`): at a step from an order `n ≥ 1`, under `thm:minimiser` for the new
sequence on `W⁺` (`MinimalOrbit`), with `0 ≤ a^v_0 ≤ c₂` (`regAvgSmallConst`) and data regular on
`W⁺` for the new sequence with a constant `0 ≤ ε₁ ≤ a^v_1`, the background `U_{n+1}` of the new
label (`Label.backgroundField`) restricted to `W⁺` is critical in `𝔘_{W⁺}(a^v_0)` for the old
sequence, for its averages on the layers of the old sequence.  It is minimal, hence critical, for
the new sequence (`Label.background_eq_axialMinimiser`, `thm:minimiser`(ii)), and the step keeps
`W⁺` (`supportPlus_step_of_one_le`). -/
theorem isCritical_restrict_backgroundField_step [NeZero N] (hn : 1 ≤ n)
    (P : CubeTestParams C G) (𝔱 : TransportRule G C.toScales) {B₃ ε₁ : ℝ}
    (H : MinimalOrbit P.hr (ℓ.step σ hLR).toDomainSeq (ℓ.step σ hLR).supportPlus P.hG P.a₀v
      P.a₁v B₃) (hε₁₀ : 0 ≤ ε₁) (hε₁ : ε₁ ≤ P.a₁v) (ha₀ : 0 ≤ P.a₀v)
    (hc : P.a₀v ≤ regAvgSmallConst G P.r C.L) {V : Data G C.toScales}
    (hV : IsRegularData P.hr (ℓ.step σ hLR).toDomainSeq (ℓ.step σ hLR).supportPlus V ε₁) :
    IsCritical P.hr ℓ.toDomainSeq ℓ.supportPlus P.hG P.a₀v
      (Data.averages P.hr ((ℓ.step σ hLR).backgroundField P 𝔱 V))
      (restrict ℓ.supportPlus ((ℓ.step σ hLR).backgroundField P 𝔱 V)) := by
  set ℓ' := ℓ.step σ hLR
  have ha₁ := hε₁₀.trans hε₁
  have hmin : IsMinimal P.hr ℓ'.toDomainSeq ℓ'.supportPlus P.hG P.a₀v V (ℓ'.background P 𝔱 V) := by
    rw [background_eq_axialMinimiser n.succ_ne_zero ℓ'.containsLayerBlocks_supportPlus H ha₁ ha₀
      hc V]
    exact isMinimal_axialMinimiser C.two_mul_L_le_mul_pow_eM ℓ'.containsLayerBlocks_supportPlus
      ℓ'.containsΩOneBonds_supportPlus H ha₁ (hV.mono hε₁)
  refine ℓ.isCritical_restrict_of_step σ hLR (V := V) ℓ'.hasCollar_supportPlus
    ℓ.hasCollar_supportPlus (ℓ.supportPlus_step_of_one_le σ hLR hn).ge ?_
  rw [backgroundField, restrict_extend]
  exact H.isCritical_of_isMinimal hε₁₀ hε₁ hV hmin

end Label

end CoreLean.WilsonLoop
