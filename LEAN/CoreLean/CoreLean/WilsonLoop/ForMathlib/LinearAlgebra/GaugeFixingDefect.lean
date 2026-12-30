module

public import Mathlib.LinearAlgebra.Prod
import Mathlib.Tactic.Abel

/-!
# Gauge fixing for the comparison of two runs

## Main statements

* `LinearMap.gaugeFixing_split` transfers the coarse divergence to the fine pairing.
* `LinearMap.gaugeFixing_source_eq` separates the lifted defect from the fine oscillation.
* `LinearMap.projectionDefect_eq` and `LinearMap.projectionDefect_data_eq` expand the
  projection defect and the difference of its data.

## Implementation notes

The restriction `Q` includes the cutoff to the coarse domain. The first row of the fine
data operator acts on shared data and on the extra shell. We include restriction to
the extra shell in the off-diagonal block `C₁₂`.

## References

* Supplement `prop:form-defect`, `eq:gauge-fixing-split-core`, `eq:projection-defect-core`.
-/

public section

namespace LinearMap

section Pairing

variable {R FB SB SA : Type*} [CommRing R] [AddCommGroup FB] [Module R FB]
  [AddCommGroup SB] [Module R SB] [AddCommGroup SA] [Module R SA]

/-- Supplement `eq:gauge-fixing-split-core`, using the divergence relation and adjointness. -/
theorem gaugeFixing_split (pB : SB →ₗ[R] SB →ₗ[R] R) (pA : SA →ₗ[R] SA →ₗ[R] R)
    (Q : SB →ₗ[R] SA) (Lt : SA →ₗ[R] SB) (hQL : ∀ x y, pA (Q x) y = pB x (Lt y))
    (dA : FB →ₗ[R] SA) (dB : FB →ₗ[R] SB) (e : FB →ₗ[R] SA) (hd : dA = Q ∘ₗ dB + e)
    (F : FB) (rA : SA) (rB : SB) :
    pA (dA F) rA - pB (dB F) rB = pB (dB F) (Lt rA - rB) + pA (e F) rA := by
  rw [hd, LinearMap.add_apply, comp_apply, map_add, LinearMap.add_apply, hQL, map_sub]
  abel

end Pairing

variable {R SB SA : Type*} [Semiring R] [AddCommGroup SB] [Module R SB]
  [AddCommGroup SA] [Module R SA]

/-- The second expression for the source `s₂` in Supplement `eq:gauge-fixing-split-core`. -/
theorem gaugeFixing_source_eq (Q : SB →ₗ[R] SA) (Lt : SA →ₗ[R] SB) (rA : SA) (rB : SB) :
    Lt rA - rB = Lt (rA - Q rB) - ((id : SB →ₗ[R] SB) - Lt ∘ₗ Q) rB := by
  simp

variable {DA DB : Type*} [AddCommGroup DA] [Module R DA] [AddCommGroup DB] [Module R DB]

/-- Supplement `eq:projection-defect-core`, first line. The extra-shell component
`μB₀` has already been extended to the fine scalar field space. -/
theorem projectionDefect_eq (Q : SB →ₗ[R] SA) (Lt : SA →ₗ[R] SB)
    (GA : SA →ₗ[R] SA) (GB : SB →ₗ[R] SB)
    (QAT : DA →ₗ[R] SA) (QBT : DB →ₗ[R] SB) (frak : SB →ₗ[R] SA)
    (hQL : Q ∘ₗ Lt = id) (hfrak : Q ∘ₗ GB = frak + GA ∘ₗ Q)
    (μA μB₁ : DA) (μB₀ : SB) (μB : DB) (hμB : QBT μB = Lt (QAT μB₁) + μB₀)
    (fA eA : SA) (fB : SB) (hf : fA = Q fB + eA) :
    (fA - GA (QAT μA)) - Q (fB - GB (QBT μB)) =
      eA - GA (QAT (μA - μB₁)) + frak (Lt (QAT μB₁)) + Q (GB μB₀) := by
  have hL : ∀ x, Q (Lt x) = x := LinearMap.congr_fun hQL
  have hG : ∀ x, Q (GB x) = frak x + GA (Q x) := LinearMap.congr_fun hfrak
  rw [hf, hμB, map_sub, map_add, map_add, hG, hL, map_sub, map_sub]
  abel

/-- Supplement `eq:projection-defect-core`, second line. Split the fine data before
applying the first row of `CB`, then use the scalar intertwining identity at `fB`. -/
theorem projectionDefect_data_eq {D₀ : Type*} [AddCommGroup D₀] [Module R D₀]
    (splitB : DB ≃ₗ[R] DA × D₀) (CA : DA →ₗ[R] DA) (CB : DB →ₗ[R] DB)
    (QA : SA →ₗ[R] DA) (Q₀ : SB →ₗ[R] D₀) (Q : SB →ₗ[R] SA)
    (GA : SA →ₗ[R] SA) (GB : SB →ₗ[R] SB) (frak : SB →ₗ[R] SA)
    (C₁₁ : DA →ₗ[R] DA) (C₁₂ : SB →ₗ[R] DA)
    (h₁₁ : ∀ x, (splitB (CB (splitB.symm (x, 0)))).1 = C₁₁ x)
    (h₁₂ : ∀ z, (splitB (CB (splitB.symm (0, Q₀ z)))).1 = C₁₂ z)
    (fA eA : SA) (fB : SB) (hfrak : Q (GB fB) = frak fB + GA (fA - eA))
    (μA : DA) (μB : DB) (hμA : μA = CA (QA (GA fA)))
    (hμB : μB = CB (splitB.symm (QA (Q (GB fB)), Q₀ (GB fB)))) :
    μA - (splitB μB).1 =
      (CA - C₁₁) (QA (GA fA)) - C₁₁ (QA (frak fB - GA eA)) - C₁₂ (GB fB) := by
  have row (x : DA) (z : SB) :
      (splitB (CB (splitB.symm (x, Q₀ z)))).1 = C₁₁ x + C₁₂ z := by
    rw [← h₁₁, ← h₁₂]
    exact LinearMap.congr_fun (coprod_comp_inl_inr
      (fst R DA D₀ ∘ₗ splitB.toLinearMap ∘ₗ CB ∘ₗ splitB.symm.toLinearMap)).symm (x, Q₀ z)
  rw [hμA, hμB, row, hfrak, LinearMap.sub_apply]
  simp only [map_sub, map_add]
  abel

end LinearMap
