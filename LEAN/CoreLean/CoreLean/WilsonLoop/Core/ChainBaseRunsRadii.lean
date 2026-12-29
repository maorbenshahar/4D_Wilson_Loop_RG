module

public import CoreLean.WilsonLoop.Core.ConstructionPairs

/-!
# The representation of an evaluation pair with uniform bounds

An evaluation pair of `def:evaluation-pairs` (Core, `Continuum Limit Drafts/BALABAN_CORE.tex`) has a
representation `𝐔 = e^{ia₀A'}U` whose bounds in the layer `m` are `θc_{m,n}ρ_{0,m}` for the
plaquettes and `θc_{m,n}ρ_{1,m}` for the form.  The results on the chain at a pair, as
`lem:wilson-configurations` and `lem:third-exists`, ask for one bound of each kind on all layers.

## Main statements

* `HasScaledConditions.exists_isLayerPairRep_le`: the representation, with uniform bounds.

## References

* Core, `def:evaluation-pairs`, `lem:wilson-configurations`, `lem:third-exists`.
-/

@[expose] public section

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

/-- **The representation of an evaluation pair, with uniform bounds** (Core,
`def:evaluation-pairs`, (E1) and (E3)): a pair which satisfies the conditions with the bounds
`θc_{m,n}ρ_{i,m}` has a representation `𝐔 = e^{ia₀A'}U` with them, and they are at most `α` and `τ`
if `ρ_{0,m} ≤ α` and `ρ_{1,m} ≤ τ` for `m ≤ n`. -/
theorem HasScaledConditions.exists_isLayerPairRep_le {C : CubeSystem} {Ps : PairSpaceParams N C G}
    {Ω : ℕ → Finset (Site C.size)} {Rρ : EvaluationRadii} {κ : ConstructionKind} {n : ℕ}
    {X : Finset (Site C.size)} {q : PairOn N X} {U : SupportField G X} {𝔄₀ : Form1 N C.size}
    (hq : HasScaledConditions Ps Ω Rρ κ n q U 𝔄₀) {α τ : ℝ} (hρ₀ : ∀ m ≤ n, Rρ.ρ₀ m ≤ α)
    (hρ₁ : ∀ m ≤ n, Rρ.ρ₁ m ≤ τ) :
    ∃ (A' : Form1 N C.size) (F : SecondEntryForms N C.size),
      IsLayerPairRep C G Ps.βd Ps.Br Ω n (Rρ.scaledBounds Ps.β n) q U A' F ∧
      (∀ m ≤ n, (Rρ.scaledBounds Ps.β n).plaq m ≤ α) ∧
      ∀ m ≤ n, (Rρ.scaledBounds Ps.β n).form m ≤ τ := by
  obtain ⟨A', F, hrep⟩ := hq.1
  have hle (i : ℕ) : Rρ.θ * layerFactor Ps.β n i ≤ 1 :=
    (mul_le_of_le_one_left (layerFactor_nonneg Ps.β_lt_one.le n i) Rρ.θ_lt_one.le).trans
      (layerFactor_le_one Ps.β_pos.le n i)
  exact ⟨A', F, hrep,
    fun m hm ↦ (mul_le_of_le_one_left (Rρ.ρ₀_pos m).le (hle m)).trans (hρ₀ m hm),
    fun m hm ↦ (mul_le_of_le_one_left (Rρ.ρ₁_pos m).le (hle m)).trans (hρ₁ m hm)⟩

end CoreLean.WilsonLoop
