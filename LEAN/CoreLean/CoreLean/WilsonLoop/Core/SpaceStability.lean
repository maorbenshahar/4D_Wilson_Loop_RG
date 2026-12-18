import CoreLean.WilsonLoop.Core.MovedPairConfig

/-!
# The spaces of pairs are stable under the moves — `prop:space-stability`(i)

A step of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`) reads the older terms at the moved
pairs `(e^{ia₀𝐀}𝐔, 𝐉')` of `eq:moved-pair` (`PairOn.move`) over its argument.
`prop:space-stability`(i) says that the moved pair of a pair with the conditions (i)–(iii) of
`def:pair-space` with the constants `(α₀, α₁, γ₀)` and the real part `U`, by a field `𝐀` and a
function `ψ'` with values in `𝔤^c` whose five numbers of `eq:shift-domain` are at most `ρ`, has the
conditions with the same real part, the condition (ii) with `α₁ + 2ρ`, the plaquettes of (iii) with
`α₀ + C₂₂ρ` and the second entry of (iii) with `γ₀ + C₂₂ρ`, when `α₀ + α₁ ≤ c₁₃` and `ρ ≤ c₁₃`.
This file states it for our pairs (`IsPairSpaceRep`), split along the two entries.

## Main definitions

* `CoreLean.WilsonLoop.spaceStabilityC13 N`: `c₁₃ = min{c₆, (512√N)⁻¹}`, `c₆ = (48√N)⁻¹`.
* `CoreLean.WilsonLoop.spaceStabilityC22 N`: `C₂₂ = 13 + 3C₈`, `C₈ = 1024N`
  (`lem:current-expansion`).

## Main statements

* `CoreLean.WilsonLoop.IsPairSpaceConfigRep.exists_move`: the first entry, the condition (ii) with
  `α₁ + 2ρ` and the plaquettes with `α₀ + C₂₂ρ`, with the same real part.
* `CoreLean.WilsonLoop.IsPairSpaceRep.hasDivergenceSize_move`: the second entry, of the size
  `γ₀ + C₂₂ρ`, with values in `𝔤^c`.
* `CoreLean.WilsonLoop.IsPairSpaceRep.exists_move`: **`prop:space-stability`(i)**.

## Implementation notes

* **Upstream's proof.**  Upstream has proved `prop:space-stability`(i) on its own pairs
  (`RetainedSmallField.space_stability_i`, on a set of the torus of a `SeqDom`).  Its condition
  (iii) bounds the plaquettes of `𝐔` of both orientations
  (`RetainedSmallField.PairConditions.plaq_bound`); ours, with the Core, bounds the positively
  oriented ones (`IsPairSpaceConfigRep.plaq_pair_le`), and for a complex `𝐔` the bound of the
  other orientation, `|𝐔(∂p)⁻¹ - 1| ≤ ‖𝐔(∂p)⁻¹‖ |𝐔(∂p) - 1|`, has a constant larger than `α₀`.
  Our pairs are therefore not upstream's pairs (`PairConditions`), and neither upstream's
  statement nor its estimates of the plaquettes and of the second entry, which assume
  `PairConditions`, apply to them.
* **The first entry** is proved in `Core/MovedPairConfig.lean` from upstream's estimates at one
  bond or one plaquette (`lem:product`, `eq:difference-of-differences`, `cor:moved-plaquette`),
  with the sharper constant `10 ≤ C₂₂` of the plaquettes (`IsPairSpaceConfigRep.move`).
* **The second entry** has the forms `(K + D_𝐔𝐀, ψ + ψ', p')` of the proof, with `D_𝐔𝐀`
  antisymmetric; upstream's condition on the second entry does not ask the `2`-form `K` to be
  antisymmetric, ours does (`def:local-divergence-form`), so the second entry is not read back
  from upstream's conclusion either.  Upstream's bounds of the three parts
  (`RetainedSmallField.Kprime_sup`, `Kprime_holder`, `pprime_sup`) assume `PairConditions`; the
  bound of the remainder `𝐅(𝐔, 𝐀)` (`RetainedSmallField.Fcur_bound`) reads the plaquettes of `𝐔`
  of both orientations.
* **The setting.**  The exponent `β_d` and the number `B_r` are those of the fixed data
  `PairSpaceParams`, which carry upstream's `PairSetting`.

## References

* Core `prop:space-stability`(i), `def:pair-space`, `eq:shift-domain`, `eq:moved-pair`,
  `lem:current-expansion`, `def:local-divergence-form`.
-/

open Finset

noncomputable section

namespace CoreLean

variable {N : ℕ}

namespace WilsonLoop

/-! ### The numbers -/

variable (N) in
/-- **`c₁₃ = min{c₆, (512√N)⁻¹}`** (Core `prop:space-stability`), with `c₆ = (48√N)⁻¹` of
`lem:current-expansion`. -/
def spaceStabilityC13 : ℝ := min (1 / (48 * Real.sqrt N)) (1 / (512 * Real.sqrt N))

variable (N) in
/-- **`C₂₂ = 13 + 3C₈`** (Core `prop:space-stability`), with `C₈ = 1024N` of
`lem:current-expansion`. -/
def spaceStabilityC22 : ℝ := 13 + 3 * (1024 * N)

theorem spaceStabilityC13_pos [NeZero N] : 0 < spaceStabilityC13 N := by
  have : 0 < Real.sqrt N := Real.sqrt_pos.2 (by exact_mod_cast (NeZero.pos N))
  exact lt_min (by positivity) (by positivity)

theorem spaceStabilityC22_pos : 0 < spaceStabilityC22 N := by
  unfold spaceStabilityC22
  positivity

/-- `√N c₁₃ ≤ 1/512`: the smallness of upstream's estimates of `prop:space-stability`. -/
theorem sqrt_mul_spaceStabilityC13_le [NeZero N] :
    Real.sqrt N * spaceStabilityC13 N ≤ 1 / 512 := by
  have : 0 < Real.sqrt N := Real.sqrt_pos.2 (by exact_mod_cast (NeZero.pos N))
  calc Real.sqrt N * spaceStabilityC13 N ≤ Real.sqrt N * (1 / (512 * Real.sqrt N)) :=
        mul_le_mul_of_nonneg_left (min_le_right _ _) this.le
    _ = 1 / 512 := by field_simp

/-- `c₁₃ ≤ 1/512`, since `√N ≥ 1`. -/
theorem spaceStabilityC13_le [NeZero N] : spaceStabilityC13 N ≤ 1 / 512 := by
  have hN : (1 : ℝ) ≤ N := by exact_mod_cast NeZero.one_le (n := N)
  have h1 : 1 ≤ Real.sqrt N := Real.one_le_sqrt.2 hN
  have := mul_le_mul_of_nonneg_right h1 (spaceStabilityC13_pos (N := N)).le
  linarith [sqrt_mul_spaceStabilityC13_le (N := N)]

/-- `C₂₂ ≥ 10`, the constant of `cor:moved-plaquette` in the proof of `prop:space-stability`(i). -/
theorem ten_le_spaceStabilityC22 : 10 ≤ spaceStabilityC22 N := by
  unfold spaceStabilityC22
  have : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  linarith

/-! ### The two entries of the moved pair -/

variable [NeZero N] {C : CubeSystem} {G : GaugeGroup N} (P : PairSpaceParams N C G) {j : ℕ}
  {X : Finset (Site C.size)} {α₀ α₁ γ₀ ρ : ℝ} {q : PairOn N X} {U : SupportField G X}
  {A' A : Form1 N C.size} {ψ : Form0 N C.size}

/-- **The first entry of the moved pair** (Core `prop:space-stability`(i)): if the configuration
of a pair satisfies the conditions (i), (ii) and the plaquettes of (iii) of `def:pair-space` with
the constants `α₀, α₁ ≥ 0`, `α₀ + α₁ ≤ c₁₃`, the real part `U` and the form `A'`, then the moved
pair by a field `𝐀` with values in `𝔤^c` and a function `ψ'` whose five numbers of
`eq:shift-domain` are at most `ρ ≤ c₁₃` has, with the same real part `U` and a form `A''`, the
condition (ii) with `α₁ + 2ρ` and the plaquettes with `α₀ + C₂₂ρ`; the condition (i), on `U`
alone, holds with `α₀` (`hq`), hence with `α₀ + C₂₂ρ`.  The form is `A'' = a₀⁻¹Ψ(a₀𝐀, a₀A')`
and the plaquettes are bounded with `α₀ + 10ρ` (`IsPairSpaceConfigRep.move`); the scale `j ≤ k`
and the function `ψ'` play no role. -/
theorem IsPairSpaceConfigRep.exists_move (hq : IsPairSpaceConfigRep C G P.Br j α₀ α₁ q U A')
    (hα₀ : 0 ≤ α₀) (hα₁ : 0 ≤ α₁) (hαc : α₀ + α₁ ≤ spaceStabilityC13 N)
    (hρc : ρ ≤ spaceStabilityC13 N) (hA : ∀ μ x, A μ x ∈ G.lieC)
    (hs : IsShiftOfSize C.toScales (U.extend 1).toConfig X j P.βd ρ A ψ) :
    ∃ A'' : Form1 N C.size, IsPairSpaceConfigRep C G P.Br j (α₀ + spaceStabilityC22 N * ρ)
      (α₁ + 2 * ρ) (q.move (C.spacing 0) P.setting.hG A ψ) U A'' := by
  rcases X.eq_empty_or_nonempty with hX | hX
  · exact ⟨0, .of_eq_empty hX _ _ _⟩
  have hρ₀ := hs.nonneg hX
  have hα₁' : 512 * α₁ ≤ 1 := by linarith [spaceStabilityC13_le (N := N)]
  have hsm : Real.sqrt N * α₀ ≤ 1 / 512 :=
    (mul_le_mul_of_nonneg_left (by linarith) (Real.sqrt_nonneg _)).trans
      sqrt_mul_spaceStabilityC13_le
  refine ⟨_, (hq.move P.Br_nonneg hα₀ hsm hα₁' hρ₀ (hρc.trans spaceStabilityC13_le)
    P.setting.hG hA hs.isFieldOfSize).mono P.Br_nonneg ?_ le_rfl⟩
  nlinarith [ten_le_spaceStabilityC22 (N := N)]

/-- **The second entry of the moved pair** (Core `prop:space-stability`(i)): if a pair satisfies
the conditions (i)–(iii) of `def:pair-space` with the constants `α₀, α₁ ≥ 0`,
`α₀ + α₁ ≤ c₁₃`, `γ₀` and the real part `U`, then the second entry
`𝐉' = 𝐉 + D^*_𝐔(D_𝐔𝐀) + D_𝐔ψ' + 𝐅(𝐔, 𝐀)` of the moved pair by a field `𝐀` and a function `ψ'`
with values in `𝔤^c` whose five numbers of `eq:shift-domain` are at most `ρ ≤ c₁₃` has its values
in `𝔤^c` and is of the size `γ₀ + C₂₂ρ` at the scale `j` on `X` with respect to `U`.  To be proved
with the forms `(K + D_𝐔𝐀, ψ + ψ', p')` of the proof; upstream's bounds of their parts assume
upstream's pairs, which ours are not (see the module docstring). -/
theorem IsPairSpaceRep.hasDivergenceSize_move
    (hq : IsPairSpaceRep C G P.βd P.Br j α₀ α₁ γ₀ q U A') (hj : j ≤ C.k) (hα₀ : 0 ≤ α₀)
    (hα₁ : 0 ≤ α₁) (hαc : α₀ + α₁ ≤ spaceStabilityC13 N) (hρc : ρ ≤ spaceStabilityC13 N)
    (hA : ∀ μ x, A μ x ∈ G.lieC) (hψ : ∀ x, ψ x ∈ G.lieC)
    (hs : IsShiftOfSize C.toScales (U.extend 1).toConfig X j P.βd ρ A ψ) :
    (∀ b, (q.move (C.spacing 0) P.setting.hG A ψ).J b ∈ G.lieC) ∧
      HasDivergenceSize G C.toScales (U.extend 1).toConfig X j P.βd
        (γ₀ + spaceStabilityC22 N * ρ) (q.move (C.spacing 0) P.setting.hG A ψ).J := by
  sorry

/-- **`prop:space-stability`(i): the spaces of pairs are stable under the moves.**  If a pair
satisfies the conditions (i)–(iii) of `def:pair-space` with the constants `α₀, α₁ ≥ 0`,
`α₀ + α₁ ≤ c₁₃`, `γ₀`, the real part `U` and the form `A'`, then its moved pair (`eq:moved-pair`)
by a field `𝐀` and a function `ψ'` with values in `𝔤^c` whose five numbers of `eq:shift-domain`
are at most `ρ ≤ c₁₃` satisfies them with the same real part `U`, the constants
`(α₀ + C₂₂ρ, α₁ + 2ρ, γ₀ + C₂₂ρ)`, and a form `A''`.  The condition (i), which reads `U` alone,
holds with `α₀` itself (`hq`); the Core states the plaquettes of (iii) with `α₀ + C₂₂ρ`, which is
the first constant here. -/
theorem IsPairSpaceRep.exists_move (hq : IsPairSpaceRep C G P.βd P.Br j α₀ α₁ γ₀ q U A')
    (hj : j ≤ C.k) (hα₀ : 0 ≤ α₀) (hα₁ : 0 ≤ α₁) (hαc : α₀ + α₁ ≤ spaceStabilityC13 N)
    (hρc : ρ ≤ spaceStabilityC13 N) (hA : ∀ μ x, A μ x ∈ G.lieC) (hψ : ∀ x, ψ x ∈ G.lieC)
    (hs : IsShiftOfSize C.toScales (U.extend 1).toConfig X j P.βd ρ A ψ) :
    ∃ A'' : Form1 N C.size, IsPairSpaceRep C G P.βd P.Br j (α₀ + spaceStabilityC22 N * ρ)
      (α₁ + 2 * ρ) (γ₀ + spaceStabilityC22 N * ρ) (q.move (C.spacing 0) P.setting.hG A ψ) U A'' :=
  let ⟨A'', h⟩ := hq.toIsPairSpaceConfigRep.exists_move P hα₀ hα₁ hαc hρc hA hs
  let ⟨hJ, hsize⟩ := hq.hasDivergenceSize_move P hj hα₀ hα₁ hαc hρc hA hψ hs
  ⟨A'', { h with J_mem := hJ, size := hsize }⟩

end WilsonLoop

end CoreLean
