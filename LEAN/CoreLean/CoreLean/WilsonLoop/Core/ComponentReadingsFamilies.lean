module

public import CoreLean.WilsonLoop.Core.ComponentInputsTerms
public import CoreLean.WilsonLoop.Proof.RegularHistoryCoefficient

/-!
# One majorant for the two lists of a history

Core `lem:component-cost`, the terms of the label. The printed maximum
`max {E₀, B₀, ϱ_n}` does not account explicitly for subtraction at the identity,
the second family, or the coefficient of the action. At a fixed scale we use
`max {2 E₀, 2 Eᶜ_n, 2 ϱ_n, 24 |β_n + βᶜ_n|}` for the non-boundary terms.
The boundary terms have their own bound `B₀`. The theorem chooses an upper
bound for this maximum before the coupling, using [WL] `prop:coefficients`.
-/

@[expose] public section

namespace CoreLean.WilsonLoop

open RetainedSmallField ConstructionConstants

/-- Uniform family bounds in Core `lem:component-cost` at every positive scale
of a history of the target tube. The same number works for every density term
with the shared data, on either side of the operation. -/
theorem exists_eventually_componentFamilies {N : ℕ} [NeZero N] (G : GaugeGroup N)
    [CompactSpace G.carrier] [ConnectedSpace G.carrier] (L : ℕ) [NeZero L] :
    ForallWLConstantsBeyond G L fun P T C eMc O Hc K ↦
      ∀ P₀ : DerivedConstants G.lieInput_of_compactSpace L, P₀.Good →
        ∀ βd Br : ℝ, βd ≤ P₀.βb → ∃ E ≥ (0 : ℝ),
          P.ForallWLConstructionsBelow T C eMc O Hc
            (fun w ↦ ∀ S, (w.runFamily.runData S).c.IsConstructionConstants K S.ref)
            (fun w ↦ ∀ (gbar : ℝ) (hg : 0 < gbar) (hle : gbar ≤ w.PC.γ₀)
              (S : w.PC.TubeSetting), S.tube = tube hg hle →
              ∀ (Pp : PairSpaceParams N S.cubeSystem G) derived families relicFamilies,
              Pp.HasNumbers P₀ βd Br eMc →
              ∀ β₁ x, S.tube.IsHistory S.K S.k x → ∀ D, S.IsHistoryDensities (w.runFamily.runData S)
                (DensitySpaces.core Pp S.ref derived families relicFamilies) K.refCoeff
                (S.cubeSystem.size / 2) β₁ (w.βc S.K gbar) x D →
                ∀ j, 1 ≤ j → j ≤ S.k → ∀ u : CoreTerm S.cubeSystem G j,
                  u.IsDensityTerm (w.runFamily.runData S).c D
                    (DensitySpaces.core Pp S.ref derived families relicFamilies) →
                  ComponentFamilies u (w.runFamily.runData S).c D
                    (DensitySpaces.core Pp S.ref derived families relicFamilies) E) := by
  refine (exists_eventually_abs_β_le G L).mono ?_
  intro P T C eMc O Hc K hc h P₀ hP₀ βd Br hd
  obtain ⟨Cβ, _, hβ⟩ := h P₀ hP₀ βd Br hd
  let E := max (2 * T.E₀) ((Cβ * T.E₀ + T.C₉ * T.Cδ * T.E₀) * 24)
  have hE : 2 * T.E₀ ≤ E := le_max_left _ _
  refine ⟨E, (mul_nonneg zero_le_two T.E₀_pos.le).trans hE, hβ.mono ?_⟩
  intro w hw hb gbar hg hle S ht Pp d f r hp β₁ x hx D hD j hj hjk u hu
  have ht₀ := w.isWLConstruction.hasTermBounds
  have he := ht₀.E₀_eq S
  have hec := w.isWLConstruction.Ec_le_E₀ S j
  have hr : (w.runFamily.runData S).c.ϱ j ≤ T.E₀ := by
    rw [ht₀.ϱ_eq]
    exact (Real.rpow_le_one (S.ref_pos j).le (S.ref_lt_one j).le
      (by linarith [T.thirteen_le_κ₀])).trans T.one_le_E₀
  have hreg := hD.isDensity j hjk
  refine ⟨hu, ?_, fun hj' ↦ hreg.regular j hjk hj' le_rfl,
    fun hj' ↦ hreg.regularC j hjk hj' le_rfl, he.symm ▸ hE,
    (mul_le_mul_of_nonneg_left (hec.trans_eq he) zero_le_two).trans hE,
    (mul_le_mul_of_nonneg_left hr zero_le_two).trans hE, ?_⟩
  · rw [(hw S).κ_eq, kappaC]
    linarith [hc.two_pow_nine_mul_add_two_le_κ]
  have h₁ := hb S Pp d f r hp β₁ _ x D hD j hj hjk
  rw [hc.terms_eq] at h₁
  have h₂ : |D.βc j| ≤ T.C₉ * T.Cδ * T.E₀ := by
    rw [ht₀.Ec_eq] at hec
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hj)
    rw [hD.βc_eq j hjk]
    apply le_trans _ (mul_le_mul_of_nonneg_left (hec.trans_eq he)
      (mul_nonneg T.C₉_nonneg T.Cδ_nonneg))
    unfold ParameterConstants.TubeSetting.ref
    rw [ht] at hx ⊢
    exact w.isWLConstruction.isCollectedCoeff.abs_le _ _ hg hle j
      (lt_of_lt_of_le hjk S.le_cutoff) x (hx.mono (Nat.le_of_lt hjk))
  exact (mul_le_mul_of_nonneg_right ((abs_add_le _ _).trans (add_le_add h₁ h₂))
    (by norm_num : (0 : ℝ) ≤ 24)).trans (le_max_right _ _)

end CoreLean.WilsonLoop
