module

public import CoreLean.WilsonLoop.Core.RegularValues
public import CoreLean.WilsonLoop.Proof.ConstructionEstimates
public import CoreLean.WilsonLoop.Proof.FamilyCoefficientBound
public import CoreLean.WilsonLoop.Proof.RunDensities

/-!
# The first coefficient in the regular sums of a history

## Main statements

* `exists_eventually_abs_β_le` gives the estimate of Core `sec:regular-values` at
  every positive scale. The first family of the density is regular on the spaces
  with radii `(ᾱ₀, ᾱ₁, ᾱ₀)`. Its moment and the reference error are each bounded on
  the given torus, independently of the earlier coefficients.

## References

Core `eq:theorem-two`, `prop:polarisation`(i), `eq:coefficient`, `eq:reference-coefficient`.
-/

@[expose] public section

namespace CoreLean.WilsonLoop

open RetainedSmallField

/-- **The coefficient of the first family** (Core `sec:regular-values`).
For every history and all its shared data, `|β_j| ≤ Cβ E₀` with a common constant
at all positive scales, including the error for the reference length `ℓ_𝕋/2`. -/
theorem exists_eventually_abs_β_le {N : ℕ} [NeZero N] (G : GaugeGroup N)
    [CompactSpace G.carrier] [ConnectedSpace G.carrier] (L : ℕ) [NeZero L] :
    ForallWLConstantsBeyond G L fun P T C eMc O Hc K ↦
      ∀ P₀ : DerivedConstants G.lieInput_of_compactSpace L, P₀.Good →
        ∀ βd Br : ℝ, βd ≤ P₀.βb → ∃ Cβ ≥ (0 : ℝ),
          P.ForallWLConstructionsBelow T C eMc O Hc
            (fun w ↦ ∀ S, (w.runFamily.runData S).c.IsConstructionConstants K S.ref)
            (fun w ↦ ∀ S : w.PC.TubeSetting,
              ∀ (Pp : PairSpaceParams N S.cubeSystem G) derived families relicFamilies,
              Pp.HasNumbers P₀ βd Br eMc →
              ∀ β₁ βc x D, S.IsHistoryDensities (w.runFamily.runData S)
                (DensitySpaces.core Pp S.ref derived families relicFamilies) K.refCoeff
                (S.cubeSystem.size / 2) β₁ βc x D →
                ∀ j, 1 ≤ j → j ≤ S.k → |D.β j| ≤ Cβ * K.terms.E₀) := by
  refine ⟨fun _ ↦ default, .of_forall fun P T C _ eMc O Hc K hc _ P₀ hP₀ βd Br hd ↦ ?_⟩
  obtain ⟨B, hB, hb⟩ := DensityConstants.exists_norm_familyCoeff_le P.twentyEight_le_L hP₀
    C.m K.terms.ᾱ₀_pos K.terms.ᾱ₁_pos
  refine ⟨B + |K.refCoeff|, by positivity, .const 1 one_pos, .of_forall ?_⟩
  intro γ w hw _ hK S Pp d f r hp β₁ βc x D hD j hj hjk
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hj)
  have hreg := (hD.isDensity _ hjk).regular _ hjk hj le_rfl
  unfold DensitySpaces.regularPairs at hreg
  rw [(hK S).ᾱ₀_eq, (hK S).ᾱ₁_eq, (hK S).E₀_eq, (hK S).κ_eq] at hreg
  have hr := hD.hasReferenceCoefficients.β_le j hjk hjk
  rw [(hK S).E₀_eq] at hr
  have he : S.cubeSystem.eM = C.m :=
    congrArg (fun Y : PreCouplingConstants L ↦ Y.m) hw.toPreCouplingConstants_eq
  exact hr.abs_le (by positivity) K.terms.E₀_pos.le
    (hb _ rfl he _ (w.isWLConstruction.isWLRun.toIsSettingRun.isMinimalOrbit S)
      Pp hp.sameNumbers (hp.βd_eq.trans_le hd) hjk _ hc.two_pow_nine_mul_add_two_le_κ hreg)

end CoreLean.WilsonLoop
