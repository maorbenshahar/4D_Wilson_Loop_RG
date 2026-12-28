module

public import CoreLean.WilsonLoop.Core.TreatedBoxFrame

/-!
# Box constants for a root base

## Main definitions and statements

`MinimiserConstants.HasRootBoxGauges` is the box estimate in Core `lem:root-base`.
`MinimiserConstants.eventually_exists_rootBoxGauges` chooses the constants before the
torus, the support, the block size of the operation and the data.

## Implementation notes

The uniform smallness threshold of `exists_boxGauge_of_mem_regularFields` is met by
choosing the ceiling for `a^v_0` after `M₁` and `R₂`. The Hölder constant `B₄` absorbs
the coefficient of that theorem, preserving `216 max {1, B₄(β)/B₃}`.

## References

Core `lem:box-gauge`, `def:chain-base`(ii), `lem:root-base`.
-/

@[expose] public section

open Finset Filter
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop.MinimiserConstants

open SupportField

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]
  {r : ℝ} {L : ℕ}

/-- The application of `lem:box-gauge` in `lem:root-base`, with the stated threshold.
Only regularity and inclusion of the component in the last domain are used. -/
def HasRootBoxGauges (K : MinimiserConstants G r L) (hG : G.LieInput) (B₄ : ℝ → ℝ) : Prop :=
  ∀ {C : CubeSystem}, C.L = L → K.eM₁ ≤ C.eM → ∀ {n : ℕ}, 28 ≤ C.L → C.L ≤ C.R n →
  ∀ {ℓ : Label C n} {P : OperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx},
    ℓ.IsSmallOld P X → ∀ {e R : ℕ} {he : e ≤ C.mT} {D : DomainSeq C.toScales e he R},
    C.eM ≤ e → 27 ≤ R → ∀ {W : Finset (Site C.size)}, D.Ω 1 ⊆ W →
    (C.pi n ℓ.ord_le).unionSites X ⊆ W ∩ D.Ω n →
    ∀ {ε : ℝ}, 0 ≤ ε → ε ≤ K.a₁v * K.R₂ * K.M₁ / (54 * C.M) →
    ∀ {U : GField G C.size}, restrict W U ∈ regularFields D W hG (K.B₃ * ε) →
    ∀ β : ℝ, 0 < β → β < 1 → ∃ tΛ ≤ 216 * max 1 (B₄ β / K.B₃) * C.M * (K.B₃ * ε),
      ∃ v A, IsBoxFrame C.toScales G n β tΛ (ℓ.treatedBox P X) U.toConfig v A

/-- **Uniform constants for the boxes** in Core `lem:root-base`. The choice of the
minimiser regime absorbs the floor and smallness threshold of `lem:box-gauge`. -/
theorem eventually_exists_rootBoxGauges [ConnectedSpace G.carrier] (hr : G.IsLogRadius r)
    (hG : G.LieInput) (hL : 28 ≤ L) :
    ∀ᶠ K in orbitRegime L hr hG, ∃ B₄, K.HasRootBoxGauges hG B₄ := by
  obtain ⟨m, c, B, B', hc, -, -, H⟩ := exists_boxGauge_of_mem_regularFields hG (by omega : 5 ≤ L)
  let T : MinimiserThresholds :=
    ⟨m, 0, fun e R ↦ c / ((R + 1 : ℝ) * (L : ℝ) ^ e), fun e R ↦ by positivity⟩
  filter_upwards [eventually_holds (hr := hr) (hG := hG) T] with K hK
  refine ⟨fun β ↦ B' β * K.B₃, ?_⟩
  intro C hCL hM n hL' hR ℓ P X hX e R he D heM hsep W hW hsub ε hε hεc U hU β hβ hβ'
  have hB := K.B₃_pos
  have hMc : C.M * (K.B₃ * ε) ≤ c := by
    have hMpos : (0 : ℝ) < C.M := by exact_mod_cast pow_pos C.L_pos C.eM
    have hsmall := (le_div_iff₀ (by positivity)).1 hεc
    have hceil : K.a₀v * ((K.R₂ + 1 : ℝ) * K.M₁) ≤ c := by
      rw [K.M₁_def, Nat.cast_pow]
      exact (le_div_iff₀ (by positivity)).1 hK.a₀v_le
    calc
      _ ≤ K.B₃ * (K.a₁v * K.R₂ * K.M₁) := by
        rw [mul_left_comm, mul_comm (C.M : ℝ)]
        exact mul_le_mul_of_nonneg_left
          ((mul_le_mul_of_nonneg_left (by linarith : (C.M : ℝ) ≤ 54 * C.M) hε).trans hsmall) hB.le
      _ = K.B₃ * K.a₁v * (K.R₂ * (K.M₁ : ℝ)) := by ring
      _ ≤ K.a₀v * ((K.R₂ + 1 : ℝ) * K.M₁) := by
        have := K.a₁v_pos
        exact mul_le_mul (by nlinarith [K.two_mul_B₃_mul_a₁v_le])
          (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) (by positivity) K.a₀v_pos.le
      _ ≤ c := hceil
  obtain ⟨x, q, hq, hq', hqC, hx, hnb⟩ := hX.exists_box_treatedBox hL' hR
  have : NeZero R := ⟨by omega⟩
  have hm : L ^ m ≤ C.M := hCL ▸ Nat.pow_le_pow_right C.L_pos (hK.e₀_le.trans hM)
  have hLn : C.L ^ n ≤ C.M * C.L ^ n := Nat.le_mul_of_pos_left _ (pow_pos C.L_pos _)
  obtain ⟨v, A, hg⟩ := H (S := C.toScales) hCL D hm (Nat.pow_le_pow_right C.L_pos heM)
    hsep ℓ.ord_le hq (hq'.trans (Nat.mul_le_mul_right _ (by norm_num)))
    ((Nat.add_le_add_left hLn q).trans hqC) hW (hnb.trans hsub) (mul_nonneg hB.le hε) hMc hU
  refine ⟨_, ?_, v, A, ((hg.isBoxFrame β hβ hβ').mono hx).congr_field
    ((eqOnBondsIn_toConfig_extend_restrict W U 1).mono
      (hX.treatedBox_subset_unionSites.trans (hsub.trans inter_subset_left)))⟩
  rw [mul_div_cancel_right₀ _ hB.ne', mul_assoc (216 * _)]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  linarith [le_max_left (1 : ℝ) (B' β), le_max_right (1 : ℝ) (B' β)]

end CoreLean.WilsonLoop.MinimiserConstants
