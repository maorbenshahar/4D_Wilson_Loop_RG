import CoreLean.PropagatorsCorCovariance
import CoreLean.RetainedCriticalSupportedCharts
import CoreLean.RetainedVariationalSupportedGeometry
import CoreLean.WilsonLoop.Core.FreeHessianBase
import CoreLean.WilsonLoop.Lattice.CurrentLie
import CoreLean.ZoneCone

/-!
# Wide regularity along the line of the free Hessian

## Main statements

* `IsFreeHessianBase.regular_pair` gives the regularity constants at each complex
  parameter, including the free minimiser at one.

## Implementation notes

The support determines the current on bonds whose six plaquettes belong to it.
Continue this current by zero. On a bond crossing a layer boundary the current
bound uses the largest layer containing **both** ends, as in the definition of
regularity. The wide class can be taken at any block size, in particular `M₁`.

## References

Core, `def:support`(i), `def:regular-pairs`(ii)–(iv), `eq:regular-complex`,
`lem:free-hessian` (the base and the comparison).
-/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices LatticePaths WalkLocal PairConcrete RetainedVariational RelativeAverage

variable {N : ℕ} {G : GaugeGroup N} {S : SeqDom}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)

/-- The current of a supported field on the bonds of `def:support`(i),
extended by zero where the support does not determine the six plaquettes. -/
def freeHessianCurrent (hG : G.LieInput) {W : Set Fine} (Ue : SupportedConfig S W N) :
    Form1 N (SequenceAverages.N0 S) :=
  fun i ↦ {x | SupportCont.Six (PlaqIn W) i x}.indicator
    (current (aC S) hG (supportedConfigValue S W Ue) i)

/-- **The pair in Core `lem:free-hessian`**. At one the first entry restricts to
the specified minimiser. At `z` the constants of `def:regular-pairs` are
`0, ‖z‖ α, ‖z‖ γ`, with `α = α'₁` and `γ = B₃ ε` for the free minimiser.
The relative field includes the factor `a₀` as in `eq:regular-complex`. -/
theorem IsFreeHessianBase.regular_pair [NeZero N] {hG : G.LieInput}
    {W : Set Fine} {Ue : SupportedConfig S W N} {α γ : ℝ} {w : Fine → Matˣ}
    {A : Form1 N (SequenceAverages.N0 S)} (h : IsFreeHessianBase G S W Ue α w A)
    (hreg : SupportedRegularField S hG W Ue γ) (hγ : 0 ≤ γ) (m : ℕ) :
    let U := oneC.gauge w
    let J := freeHessianCurrent hG Ue
    Ue = restrictSupport S W (retainedPairDiscField S U A 1) ∧
    LatticeKappa.IsGField G U ∧ S.toDomSeq.RegWide G m U 0 Set.univ ∧
    (∀ i j x, vectorBlockSpacing S x * ‖A i x‖ ≤ α ∧
      vectorBlockSpacing S x ^ 2 * ‖Dfw (aC S) U j (A i) x‖ ≤ α) ∧
    (∀ i x, SupportCont.Six (PlaqIn W) i x →
      J i x = current (aC S) hG (supportedConfigValue S W Ue) i x) ∧
    ∀ z : ℂ, let X := retainedPairDiscRelative S A z
      RegCovFieldOn S Set.univ U X (‖z‖ * α) ∧
      (∀ i x, X i x ∈ G.lieC) ∧ (∀ i x, (z • J) i x ∈ G.lieC) ∧
      (∀ j ≤ S.k, ∀ i x, x ∈ S.toDomSeq.Ω j → x + unit _ i ∈ S.toDomSeq.Ω j →
        ‖(z • J) i x‖ ≤ ‖z‖ * γ / sp S.L S.k j ^ 3) ∧
      (S.L : ℝ) ^ m * 0 + ‖z‖ * α + ‖z‖ * γ ≤ ‖z‖ * (α + γ) := by
  classical
  intro U J
  have hJ (i x) (hx : SupportCont.Six (PlaqIn W) i x) :
      J i x = current (aC S) hG (supportedConfigValue S W Ue) i x :=
    Set.indicator_of_mem hx _
  have h₀ (i x) (hx : ¬ SupportCont.Six (PlaqIn W) i x) : J i x = 0 :=
    Set.indicator_of_notMem hx _
  refine ⟨?_, ?_, regWide_gauge_of_mem (RetainedSmallField.regWide_oneC S m Set.univ)
    w h.gauge_mem, ?_, hJ, ?_⟩
  · simpa only [retainedPairDiscField, retainedPairDiscRelative, one_smul] using h.eq_move
  · exact fun i x ↦ G.carrier.mul_mem (G.carrier.mul_mem (h.gauge_mem x) G.carrier.one_mem)
      (G.carrier.inv_mem (h.gauge_mem _))
  · intro i j x
    exact ⟨(vectorBlockSpacing_mul_norm_le_landauFieldNorm U A i x).trans h.norm_le,
      (vectorBlockSpacing_sq_mul_norm_Dfw_le_landauFieldNorm U A j i x).trans h.norm_le⟩
  intro z X
  refine ⟨?_, ?_, ?_, ?_, by rw [mul_zero, zero_add, mul_add]⟩
  · simpa only [X, retainedPairDiscRelative, smul_comm (aC S) z] using
      regCovFieldOn_scale (reg_cov_field_of_landau_norm S U A h.norm_le) z
  · exact fun i x ↦ (G.lieCSubmodule hG).smul_mem (aC S)
      ((G.lieCSubmodule hG).smul_mem z (G.lie_subset_lieC (h.real i x)))
  · intro i x
    refine (G.lieCSubmodule hG).smul_mem z (G.lie_subset_lieC ?_)
    by_cases hx : SupportCont.Six (PlaqIn W) i x
    · rw [hJ i x hx]
      exact current_mem_lie_of_isGField hG rfl (supportedConfigValue_isGField S G W Ue hreg.1) i x
    rw [h₀ i x hx]
    exact G.zero_mem_lie
  · intro j hj i x hx hy
    rw [Pi.smul_apply, Pi.smul_apply, norm_smul, mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg z)
    by_cases hs : SupportCont.Six (PlaqIn W) i x
    · obtain ⟨ν, hν⟩ := exists_ne i
      have hp := (hs ν hν).1
      rw [hJ i x hs]
      exact (hreg.2 j hj).2 i x ⟨hp.1, hx⟩ ⟨hp.2.2.1, hy⟩ hs
    rw [h₀ i x hs, norm_zero]
    exact div_nonneg hγ (pow_nonneg (sp_pos S.Lpos _).le _)

end CoreLean.WilsonLoop
