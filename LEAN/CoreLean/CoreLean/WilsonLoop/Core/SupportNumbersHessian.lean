module

public import CoreLean.WilsonLoop.Core.DataActionSupport
public import CoreLean.WilsonLoop.Core.FreeHessian

/-!
# Numbers of the support which serve the free Hessian

The least action of `prop:free-data` and `prop:box-denominator` is expanded with the numbers of
`thm:support` and `lem:data-action` (`SupportNumbers`), and its second derivative is bounded below
by `lem:free-hessian` on the inner domain given by the block size `L^{m₁}` and the setback `R₁`.
Both must refer to the same `m₁` and `R₁`.

## Main statements

* `SupportNumbers.exists_forall_isHessianComparisonNumbers`: there are such numbers, and they serve
  all numbers of `thm:minimiser` beyond their thresholds.

## References

Core, `lem:free-hessian`, `prop:free-data`, `prop:box-denominator` (the exponent).
-/

@[expose] public section

open Filter

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices RetainedVariational WalkLocal

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ}

/-- **The numbers of `thm:support` and `lem:data-action` which also serve `lem:free-hessian`**
(Core, `prop:free-data`, `prop:box-denominator`): there are numbers `s`, with a block size
`L^{m₁}` beyond any given `M₀`, such that for all numbers `K` of `thm:minimiser` beyond their
thresholds and every large block size `M_c` the comparison with a pure gauge and the lower bound of
`lem:free-hessian` hold on the inner domain given by `s`. -/
theorem SupportNumbers.exists_forall_isHessianComparisonNumbers [ConnectedSpace G.carrier] {L : ℕ}
    (hL : 28 ≤ L) (hr : G.IsLogRadius r) (hG : G.LieInput) (M₀ : ℕ) :
    ∃ s : SupportNumbers hG L, M₀ ≤ L ^ s.m₁ ∧
      ∀ K : MinimiserConstants G r L, K.IsMinimalOrbit hr hG → s.thresholds.Holds K →
        ∃ c : FreeHessianNumbers, ∀ᶠ eMc in atTop,
          K.IsHessianComparisonNumbers hr hG eMc s.m₁ s.R₁ c ∧
            K.IsFreeHessianNumbers hr hG eMc s.m₁ s.R₁ c := by
  by_cases hodd : Odd L
  swap
  · obtain ⟨s, hs⟩ := exists_supportNumbers hG (by omega : 3 ≤ L) M₀
    refine ⟨s, hs.trans (Nat.lt_pow_self (by omega)).le, fun K _ _ ↦ ⟨default, .of_forall
      fun eMc ↦ ⟨⟨fun C hC ↦ ?_⟩, ⟨fun C hC ↦ ?_⟩⟩⟩⟩ <;> exact absurd (hC ▸ C.odd_L) hodd
  obtain ⟨M₀', R₀, -, hR₀, ϱb, hT⟩ := retained_landau_operators (SeqDom.torus L hodd (by omega)) G
    G.isClosed_mats hG G.isConnected_carrier one_pos one_pos one_pos one_pos one_pos
  obtain ⟨s, hs⟩ := exists_supportNumbers hG (by omega : 3 ≤ L) (max M₀ M₀')
  have hM : max M₀ M₀' ≤ L ^ s.m₁ := hs.trans (Nat.lt_pow_self (by omega)).le
  exact ⟨s, (le_max_left _ _).trans hM, fun K hk hK ↦ hk.exists_free_hessian hL hR₀ hT
    s.variationalProblem s.B₃_pos s.two_le_m₁ ((le_max_right _ _).trans hM)
    (s.twentySeven_add_le hL) hK.e₀_le hK.R₀_le hK.a₀v_le⟩

end CoreLean.WilsonLoop
