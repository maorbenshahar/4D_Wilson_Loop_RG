module

public import CoreLean.WilsonLoop.Core.OperationInstance
public import CoreLean.WilsonLoop.Core.ThirdConfigChainPair

/-!
# Choices preceding the third configuration

The tests on `ϑ_col` precede `lem:chain-link`. The logarithm radius
of `lem:third-exists` can then be chosen uniformly for all terms with a
common positive lower bound on `ε_⋆`, before imposing `eq:move-smallness`.
-/

@[expose] public section

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]
  {r : ℝ} {hr : G.IsLogRadius r} {hG : G.LieInput} {L eMc : ℕ} {K : MinimiserConstants G r L}
  {ν : FlowNumbers} {b Cfl cg : ℝ} {Cβ : ℝ → ℝ}

/-- Restrict the maps of `lem:collar-flow` before applying `lem:chain-link`.
The new threshold passes both tests in `prop:third-configuration`, for the
gauge and for `prop:relative-average-order`. -/
theorem MinimiserConstants.IsCollarFlowConstants.exists_third_radius
    (h : K.IsCollarFlowConstants hr hG eMc ν b Cfl cg Cβ) :
    ∃ a ≤ b, K.IsCollarFlowConstants hr hG eMc ν a Cfl cg Cβ ∧
      cg * a ≤ 1 / 4 ∧ Cfl * a ≤ min 1
        ((IsThirdRowComparison.exists_stage_average hr hG L).choose / 2) := by
  let r₀ := (IsThirdRowComparison.exists_stage_average hr hG L).choose
  have hrad : 0 < r₀ := (IsThirdRowComparison.exists_stage_average hr hG L).choose_spec.1
  obtain ⟨a, ha, hab, hg, hf⟩ : ∃ a > (0 : ℝ), a ≤ b ∧ cg * a ≤ 1 / 4 ∧
      Cfl * a ≤ min 1 (r₀ / 2) := by
    simpa using exists_pos_forall_mul_le [(1, b), (cg, 1 / 4),
      (Cfl, min 1 (r₀ / 2))]
        (by simp [h.pos, hrad])
  refine ⟨a, hab, ⟨ha, h.nonneg, ?_, ?_⟩, hg, hf⟩
  · intro S hS f R hf D he hef hR n hn hn' hD eg heg he' hg Y hY
    exact (h.localised hS D he hef hR n hn hn' hD eg heg he' hg Y hY).mono hab
  · intro S hS f R hf he 𝔖 hef hR n hn hn' eg heg he' Y hy hw
    exact (h.refinement hS 𝔖 hef hR n hn hn' eg heg he' Y hy hw).mono hab

/-- The absolute and relative tests on the logarithm in `lem:third-exists`
and `prop:third-inside`. Use the size of the restriction theorem for `d`,
the inside threshold for `c`, and the lower bound on `ε_⋆` for `ε₀`. -/
theorem exists_third_log_bound {d c ε₀ Cd : ℝ} (hd : 0 < d) (hc : 0 < c) (he : 0 < ε₀)
    (hCd : 0 < Cd) (Kh : ℝ) :
    ∃ η > (0 : ℝ), η < Real.log 2 ∧ η ≤ d ∧ η ≤ c ∧
      ∀ εs ≥ ε₀, η ≤ d * εs ∧ η ≤ Cd * εs ∧ Kh * η ≤ Cd * εs := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨η, hη, hlog', h₁, h₂, h₃, h₄, h₅⟩ :
      ∃ η > (0 : ℝ), η ≤ Real.log 2 / 2 ∧ η ≤ d ∧ η ≤ c ∧ η ≤ d * ε₀ ∧
        η ≤ Cd * ε₀ ∧ Kh * η ≤ Cd * ε₀ := by
    simpa using exists_pos_forall_mul_le [(1, Real.log 2 / 2), (1, d), (1, c),
      (1, d * ε₀), (1, Cd * ε₀), (Kh, Cd * ε₀)]
      (by simp [hd, hc, hlog, mul_pos hd he, mul_pos hCd he])
  exact ⟨η, hη, by linarith, h₁, h₂, fun _ hs ↦
    ⟨h₃.trans (mul_le_mul_of_nonneg_left hs hd.le),
      h₄.trans (mul_le_mul_of_nonneg_left hs hCd.le),
      h₅.trans (mul_le_mul_of_nonneg_left hs hCd.le)⟩⟩

end CoreLean.WilsonLoop
