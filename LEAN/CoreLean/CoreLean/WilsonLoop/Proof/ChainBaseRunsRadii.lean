module

public import CoreLean.WilsonLoop.Core.WilsonPartNumbers
public import CoreLean.WilsonLoop.Proof.CascadeSmallness
public import CoreLean.WilsonLoop.Proof.HistoryDensity

/-!
# The radii of the evaluation pairs are small along the runs

The hypotheses of `lem:wilson-configurations` and `lem:third-exists` on the numbers
(`IsWilsonMoveSmall`) hold at every order `n` of a run with `ε = r_⋄ = ĝ_n^{1/2}` and the numbers
`α_{0,n}`, `α_{1,n}` of the parameter system, for all small couplings (Core,
`Continuum Limit Drafts/BALABAN_CORE.tex`, `sec:constants`).  The bounds `θc_{m,n}ρ_{0,m}` and
`θc_{m,n}ρ_{1,m}` of an evaluation pair (E1), (E3) with radii `ρ_{0,m} ≤ α_{0,m}` and
`ρ_{1,m} ≤ α_{1,m}` are at most these numbers (`HasScaledConditions.exists_isLayerPairRep_le`), so
that the pairs satisfy the hypotheses of the two lemmas.

## Main statements

* `PreCouplingConstants.eventually_isWilsonMoveSmall`: the numbers are small along the runs.

## References

* Core, `def:evaluation-pairs`, `lem:wilson-configurations`, `lem:third-exists`, `sec:constants`.
-/

@[expose] public section

open Filter Finset Topology

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

open ParameterConstants.TubeSetting in
/-- **The numbers of `lem:wilson-configurations` are small along the runs** (Core, `sec:constants`,
`lem:wilson-configurations`, `lem:third-exists`): for constants `C` and numbers `c₁₀`, `c`, `K_⋄`,
`C₂₄`, `C_τ` chosen before `γ`, for all small `γ` and at every order `n ≤ k` of a run,
`IsWilsonMoveSmall` holds with `ε = r_⋄ = ĝ_n^{1/2}` for the numbers `α_{0,n}` and `α_{1,n}` of the
parameter system, which bound those of the lower orders. -/
theorem PreCouplingConstants.eventually_isWilsonMoveSmall [CompactSpace G.carrier] {L : ℕ}
    (hL : 1 < L) (C : PreCouplingConstants L) {c₁₀ c Kc C₂₄ : ℝ} (hc₁₀ : 0 < c₁₀) (hc : 0 < c)
    (hKc : 1 ≤ Kc) (hC₂₄ : 0 ≤ C₂₄) (Cτ : ℝ) :
    C.EventuallyForallTubeSettings fun _ S ↦ ∀ (𝔇 : RunData S.cubeSystem G), S.IsRunData 𝔇 →
      ∀ x, S.tube.IsHistory S.K S.k x → ∀ n ≤ S.k,
        IsWilsonMoveSmall S.cubeSystem n (𝔇.op n).toOperationParams c₁₀ c Kc C₂₄ Cτ √(S.ref n)
          √(S.ref n) ((S.parameterSystem x).α₀ n) ((S.parameterSystem x).α₁ n) ∧
        ∀ m ≤ n, (S.parameterSystem x).α₀ m ≤ (S.parameterSystem x).α₀ n ∧
          (S.parameterSystem x).α₁ m ≤ (S.parameterSystem x).α₁ n := by
  by_cases hex : ∃ γ₁, C.IsSmallCoupling γ₁
  swap
  · exact .of_forall fun γ hγ ↦ (hex ⟨γ, hγ⟩).elim
  obtain ⟨γ₁, hγ₁⟩ := hex
  -- the constants at one `γ₁` serve for the smaller ones
  let aγ := (C.toParameterConstants γ₁ hγ₁).admissibleConstants
  obtain ⟨γ₂, hγ₂, hsm⟩ := aγ.exists_isWilsonPartMoveSmall hL (L ^ C.m) hc₁₀ hc hKc hC₂₄ one_pos
    (le_refl (0 : ℝ)) 0 Cτ aγ.Cα₀ aγ.q₀ aγ.Cα₁ aγ.q₁
  obtain ⟨γ₃, hγ₃, hα⟩ := (eventually_mem_nhdsWithin.and aγ.eventually_α₀_le_and_α₁_le).exists
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds (eventually_le_nhds
    (lt_min (lt_min hγ₂ hγ₃) hγ₁.γ_pos))] with γ hγle hγ S 𝔇 hR x hx n hn
  simp only [le_min_iff] at hγle
  have hadm : (S.parameterSystem x).IsAdmissible aγ S.ref :=
    { S.isAdmissible_parameterSystem hx with
      ref_k_le_gamma := (S.isAdmissible_parameterSystem hx).ref_k_le_gamma.trans hγle.2 }
  have href (m : ℕ) : S.ref m ≤ γ := S.tube.ref_le_gamma _
  exact ⟨(hsm hadm rfl rfl ((href _).trans hγle.1.1) (𝔇.op n).toOperationParams n hn
    (hR.depth_eq n) le_rfl le_rfl ((S.parameterSystem x).α₀_pos n hn).le (hadm.α₀_eq n hn).le
    ((S.parameterSystem x).α₁_pos n hn).le (hadm.α₁_eq n hn).le).toIsWilsonMoveSmall,
    hα hadm ((href _).trans hγle.1.2) n hn⟩

end CoreLean.WilsonLoop
