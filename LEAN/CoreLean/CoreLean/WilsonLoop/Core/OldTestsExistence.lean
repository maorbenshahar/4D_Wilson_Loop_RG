import CoreLean.OldTestsArith
import CoreLean.WilsonLoop.Core.OldTestsReference

/-!
# `lem:old-tests`: the numbers exist

Core `lem:old-tests` (`Continuum Limit Drafts/BALABAN_CORE.tex`; the conclusion
`OldTestsConstants.Holds`, `Core/OldTests.lean`) is proved here from its five parts
(`OldTestsConstants.holds_iff`, `Core/OldTestsParts.lean`), each of which holds at all small
numbers for every block size `M_c` beyond a bound; the numbers of the lemma are the infimum of
those of the parts.  The first claim of (iii) is proved (`Core/OldTestsReference.lean`); the two
statements of (i) and the assertions of (ii) are stated here, with the proofs of the Core as their
docstrings, and are open.

The numbers of the lemma (`MinimiserConstants.IsOldTestsConstants`) then exist with `c₈` lowered
to the choice in the proof of the lemma (`MinimiserConstants.IsC₈Choice`): `10 B₃ L² c₈ ≤ a^v_1`
and `3 L² c₈ ≤ a_∘`, for the threshold `a_∘` of numbers of `lem:localised-background`.

## Main statements

* `CoreLean.WilsonLoop.MinimiserConstants.IsMinimalOrbit.exists_plaquetteTestsHold`,
  `CoreLean.WilsonLoop.MinimiserConstants.IsMinimalOrbit.exists_transportsHold`: the two statements
  of (i) (open).
* `CoreLean.WilsonLoop.MinimiserConstants.IsMinimalOrbit.exists_newDataRegular`,
  `CoreLean.WilsonLoop.MinimiserConstants.IsMinimalOrbit.exists_newBackgroundHolds`: the first
  assertion and the other two assertions of (ii) (open).
* `CoreLean.WilsonLoop.MinimiserConstants.IsMinimalOrbit.exists_oldTestsHolds`: `lem:old-tests`,
  from its parts.
* `CoreLean.WilsonLoop.MinimiserConstants.IsMinimalOrbit.exists_isOldTestsConstants`: the numbers
  with the Core's choice of `c₈`.

## Implementation notes

* **The form of the parts.**  Each part is stated at all numbers `O ≤ O₀` below some numbers `O₀`
  (a smaller `c₈`, a smaller rate `δ₂`, a larger `C₁₂`): the Core takes "`c₈` so small and `C₁₂`
  so large that the inequalities which are used hold".  The parts are then combined at the
  infimum of their numbers (`OldTestsConstants.instSemilatticeInf`).
* **The arithmetic** of the Core's proofs of (i) and (ii) is upstream's `CoreLean.OldTestsArith`;
  the open parts refer to its lemmas.

## References

* Core, `lem:old-tests` with its proofs of (i) and of (ii), (iii), and the choice of `c₈` in them;
  `lem:localised-background`, `eq:a-star`.
-/

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ}

namespace MinimiserConstants

variable {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N] {r : ℝ} {L : ℕ}
  {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput}

/-! ### The parts which are open -/

/-- **`lem:old-tests`(i), first statement** (Core): for a compact connected group `G` and numbers
`K` at which `thm:minimiser` holds, there are, for every block size `M_c = L^{eMc}` beyond a
bound, numbers `O₀` such that at all numbers `O ≤ O₀`, for the tests of every cube system with the
numbers `K` and `M_c`, `f_□(V_n) ≤ ε_n` for the cubes `□` of `𝗌_n` in `Ω^∼_{n+1}`, where the tests
of the step pass (`OldTestsConstants.PlaquetteTestsHold`).

The Core's proof.  A *tested cube* is a cube `□''` of `𝗌_{n+1}` in `Ω^{∼2}_{n+1}`; its tests give
`U'' = U_{n+1,□''}(V_{n+1})` with plaquettes at most `(1 + κ_s) ε_{n+1} (a₀/a_{n+1})²` in `□''^∼`,
and `‖V_n(b) V^{(n)}_{□''}(b)⁻¹ - 1‖ ≤ 3 ϑ_n` on `(□''^{∼2})^*`.
* *The plaquettes of the averages* (`prop:regular-averages`(ii)): those of `V^{(n)}_{□''}` are at
  most `α_t = 2 (1 + κ_s) ε_{n+1} L⁻²`, those of `V_{n+1}` at most `2 (1 + κ_s) ε_{n+1}`.
* *The central bonds* (`eq:old-tests-central`, by `lem:central-bond` and
  `prop:relative-average-order`(vi)): `‖V_n(b₀) V^{(n)}_{□''}(b₀)⁻¹ - 1‖ ≤ K₀ ϑ_n`.
* *The plaquettes of `V_n`* (`eq:old-tests-data`): at most `α_d = α_t + (9 + K₀) ϑ_n`; for `n = 0`
  this is the statement.
* *The cubes*, `n ≥ 1`: a cube `□` of `𝗌_n` in `Ω^∼_{n+1}` lies in a tested cube `□'`, and the
  data of `U = U_{n,□}(V_n)` and of `U' = U_{n+1,□'}(V_{n+1})` are regular, so that
  `U ∈ 𝔘_W(B₃ α_d)` and `U' ∈ 𝔘_{□'^{∼4}}(2 (1 + κ_s) B₃ ε_{n+1})` (`thm:minimiser`(i),
  `eq:old-tests-regular`).
* *The two configurations on `Y = □^{∼2}`*: both are minimal configurations of the minimal
  sequence of `Y` for their averages (`lem:two-minimisers`(i), `prop:comparison`(i)), which differ
  by `B` with `‖B‖ ≤ 2 K₀ ϑ_n` on the top layer away from the complement of `Y`, and
  `‖B‖ ≤ K₁ B₃ (ε_n + ϑ_n)` on the bonds within `20 M_c a_n` of it (`cor:axial-straight`,
  `eq:old-tests-boundary`).
* *The comparison* (`prop:comparison`(ii), (iii), `thm:minimiser`(ii), `eq:comparison` bounded as
  in `lem:two-minimisers`(ii)): `U` is a gauge transform of `e^{i a₀ 𝓗'} U'` with
  `a_n ‖𝓗'‖ + a_n² ‖∇𝓗'‖ ≤ ρ` on `□^∼`, at the weighted distance `≥ ½ M₂ R_n` from the bonds near
  the complement.
* *The plaquettes* (`cor:moved-plaquette`): `(a_n/a₀)² |U(∂p) - 1| ≤ (1 + κ_s) ε_{n+1} L⁻² + 10 ρ
  ≤ ε_n` for `160 C_c K₀ c₈ ≤ 1` and `C₁₂ ≥ 160 C_c K₁ B₃`.

The arithmetic is upstream's (`OldTestsArith.tested_cube`, `alpha_t_le`, `alpha_d_zero`,
`first_term`, `distance_half`, `rate_half`, `layer_distance`, `plaquette_bound`).

The transport rule of the tests is here an abstract rule (`TransportRule`), while the Core's is
`ax` or `m`; the proof uses the rule through `cor:axial-straight` (ledger #117). -/
theorem IsMinimalOrbit.exists_plaquetteTestsHold [ConnectedSpace G.carrier]
    (hK : K.IsMinimalOrbit hr hG) :
    ∃ eMc₀ : ℕ, ∀ eMc : ℕ, eMc₀ ≤ eMc → ∃ O₀ : OldTestsConstants, ∀ O ≤ O₀,
      ∀ (C : CubeSystem) (H : HistoryTests C G), C.L = L → ∀ heMc : eMc ≤ C.mT,
        H.cubeTest = K.cubeTestParams hr hG C eMc heMc → O.PlaquetteTestsHold H := by
  -- the arithmetic of the Core's proof (upstream)
  have _ := @OldTestsArith.tested_cube
  have _ := @OldTestsArith.alpha_t_le
  have _ := @OldTestsArith.alpha_d_zero
  have _ := @OldTestsArith.first_term
  have _ := @OldTestsArith.distance_half
  have _ := @OldTestsArith.rate_half
  have _ := @OldTestsArith.layer_distance
  have _ := @OldTestsArith.plaquette_bound
  sorry

/-- **`lem:old-tests`(i), second statement** (Core): for a compact connected group `G` and numbers
`K` at which `thm:minimiser` holds, there are, for every block size `M_c = L^{eMc}` beyond a
bound, numbers `O₀` such that at all numbers `O ≤ O₀`, for the tests of every cube system with the
numbers `K` and `M_c`, `‖V_{n,𝔱}(y, x) - 1‖ < ε_n` for `y ∈ T^{(n+1)} ∩ Ω^∼_{n+1}` and
`x ∈ B^1(y)`, where the tests of the step pass (`OldTestsConstants.TransportsHold`).

The Core's proof ("The transports").  The cube `□''` of `𝗌_{n+1}` which contains `y` is a tested
cube, and the bonds of `B^1(y)`, none of them central, belong to `(□''^{∼2})^*`: on them
`V_n = e^{iB''} V^{(n)}_{□''}` with `‖B''‖_∞ ≤ 6 ϑ_n`.  The point `y` is in the top layer of the
determining set of `□''^{∼4}` and `U''` is in the axial gauge, so that
`V^{(n)}_{□'',𝔱}(y, x) = 1`.  By `lem:moved-transports`(ii), (iii), for the gauge field
`V^{(n)}_{□''}`, whose plaquettes in `B^1(y)` are at most `α_t` (`prop:regular-averages`(ii)), and
the form `B''`: `‖V_{n,𝔱}(y, x) - 1‖ ≤ 2^{11} L · 6 ϑ_n ≤ 2^{14} L ϑ_n < ε_n` when
`2^{14} L c₈ < 1` (`eq:old-tests-transports`; upstream's `OldTestsArith.transports`).

**The transport rule.**  The Core's rule `𝔱` is `ax` or `m`, for both of which
`lem:moved-transports`(ii) bounds the change of the transports under a move.  Here the rule of
the tests is an abstract `TransportRule` (ledger #117), which need not be continuous in the field.
Tentative: the statement is expected to need a rule with that bound, and to fail for a rule which
has it not (the mean transports times a central element where the block has a nontrivial
plaquette); it is kept in the generality of `OldTestsConstants.Holds` until the rule of
`lem:old-tests`(i) is settled. -/
theorem IsMinimalOrbit.exists_transportsHold [ConnectedSpace G.carrier]
    (hK : K.IsMinimalOrbit hr hG) :
    ∃ eMc₀ : ℕ, ∀ eMc : ℕ, eMc₀ ≤ eMc → ∃ O₀ : OldTestsConstants, ∀ O ≤ O₀,
      ∀ (C : CubeSystem) (H : HistoryTests C G), C.L = L → ∀ heMc : eMc ≤ C.mT,
        H.cubeTest = K.cubeTestParams hr hG C eMc heMc → O.TransportsHold H := by
  -- the arithmetic of the Core's proof (upstream)
  have _ := @OldTestsArith.tested_cube
  have _ := @OldTestsArith.alpha_t_le
  have _ := @OldTestsArith.transports
  sorry

/-- **`lem:old-tests`(ii), first assertion** (Core): for a compact connected group `G` and numbers
`K` at which `thm:minimiser` holds, there are, for every block size `M_c = L^{eMc}` beyond a
bound, numbers `O₀` such that at all numbers `O ≤ O₀`, for the tests of every cube system with the
numbers `K` and `M_c`, the data of the new sequence of a step are regular with the constant
`ε' = 2 L² (1 + κ_s) ε̂` on `W`, where the plaquette tests of the step do not vanish and the data
of the label are regular (`OldTestsConstants.NewDataRegular`).

The Core's proof ("The data").  The layers below `n` of the new sequence are those of the old
one, with the same data.  A plaquette of the data of its layer `n` is a plaquette of `T^{(n)}`
with a corner in `Ω_n` and none in `Ω_{n+1}`, a plaquette of the data of the layer `n` of the old
label, with the same bonds.  A plaquette of the data of the layer `n + 1` is a plaquette of
`T^{(n+1)}` with a corner in `Ω_{n+1}`; on its bonds the datum is `V_{n+1}` or the average
`M(V_n) = V_{n+1}` of the data of the layer `n`.  It lies within `a_{n+1}` of a tested cube `□''`,
the blocks of its corners lie in `□''^∼`, and its variable is at most
`2 (1 + κ_s) ε_{n+1} ≤ 2 L² (1 + κ_s) ε_n ≤ ε'` away from `1` (`prop:regular-averages`(ii) for
`U'' = U_{n+1,□''}(V_{n+1})`, whose average of the order `n + 1` is `V_{n+1}` on the bonds in
`□''^{∼2}`; upstream's `OldTestsArith.new_data`).  This uses only the tests of
`def:step-regions`(i). -/
theorem IsMinimalOrbit.exists_newDataRegular [ConnectedSpace G.carrier]
    (hK : K.IsMinimalOrbit hr hG) :
    ∃ eMc₀ : ℕ, ∀ eMc : ℕ, eMc₀ ≤ eMc → ∃ O₀ : OldTestsConstants, ∀ O ≤ O₀,
      ∀ (C : CubeSystem) (H : HistoryTests C G), C.L = L → ∀ heMc : eMc ≤ C.mT,
        H.cubeTest = K.cubeTestParams hr hG C eMc heMc → O.NewDataRegular H K.eM₁ K.R₂ := by
  -- the arithmetic of the Core's proof (upstream)
  have _ := @OldTestsArith.new_data
  sorry

/-- **`lem:old-tests`(ii), second and third assertions** (Core): for a compact connected group `G`
and numbers `K` at which `thm:minimiser` holds, there are, for every block size `M_c = L^{eMc}`
beyond a bound, numbers `O₀` such that at all numbers `O ≤ O₀`, for the tests of every cube system
with the numbers `K` and `M_c`, the minimal configuration `U_{n+1}` of the new data of a step has
`|U_{n+1}(∂p) - 1| ≤ 2 B₃ ε_{n+1} (a₀/a_{n+1})²` on `Ω_{n+1}`, and
`‖V_n(b) V^{(n)}(b)⁻¹ - 1‖ ≤ C₁₂ ε_n` on `𝖻(Ω_{n+1})`, where the tests of the step pass and the
data of the label are regular (`OldTestsConstants.NewBackgroundHolds`).

The Core's proof, with the notation of that of (i).  The new data are regular with `ε'`
(`exists_newDataRegular`) and `4 B₃ ε' ≤ 10 B₃ L² c₈ ≤ a^v_1` (upstream's
`OldTestsArith.setting_condition`), so that `U_{n+1} ∈ 𝔘_W(B₃ ε')` (`thm:minimiser`(i)).
* *The sequence on a neighbourhood of a cube.*  For a cube `□'` of `𝗌_{n+1}` in `Ω_{n+1}` and
  `Y' = □'^{∼2} ⊆ Ω^∼_{n+1}`, the domains `Ω_l ∩ Ω_l(Y')` form a sequence with the block size
  `M_c`, the separation `27` and the support `Y'` (as in `def:localised-sequence`), and the
  restrictions of `U_{n+1}` and of `U' = U_{n+1,□'}(V_{n+1})` to `Y'` are minimal configurations
  of it for their averages `𝖵` and `𝖵'` (`lem:two-minimisers`(i), `prop:comparison`(i)), in its
  axial gauge.
* *The function `B = (1/i) log(𝖵 𝖵'⁻¹)`.*  `B = 0` on the layer `n + 1`; `‖B(b)‖ ≤ 2 K₀ ϑ_n` on the
  bonds of the layer `n` of the new sequence (`eq:old-tests-central`, by `lem:central-bond`), but
  the central bonds within `2 a_{n+1}` of the complement of `Y'`; on the other bonds, all with an
  end within `20 M_c a_{n+1}` of the complement of `Y'`,
  `‖M^l(U_{n+1})(c) - M^l(U')(c)‖ ≤ 2 τ_n + C_s B₃ (L² ε' + 2 (1 + κ_s) ε_{n+1})` by
  `cor:axial-straight` with `j = n + 1` for `U'` and for the transform `U^u_{n+1}` by the
  transports `u = V_{n,𝔱}(y, x)` of the blocks of the layer `n` (`lem:average`(iii),
  `def:transports`), with `‖u - 1‖ ≤ τ_n = 2^{14} L ϑ_n` (`eq:old-tests-transports`, the second
  statement of (i) for the rule `m`).  So `‖B(c)‖ ≤ K₂ B₃ (ε̂ + ϑ_n)` there.
* *The comparison* (`prop:comparison`(ii), (iii), `thm:minimiser`(ii),
  `lem:axial-representative`): the restriction of `U_{n+1}` is `(e^{i a₀ 𝓗'} U')^w`, with
  `a_j ‖𝓗'‖ + a_j² ‖∇𝓗'‖ ≤ ρ' = 2 C_c (2 K₀ ϑ_n + e^{-¼ δ₂ M₂ R_{n+1}} K₂ B₃ (ε̂ + ϑ_n))` on `□'^∼`
  (`eq:old-tests-global`).
* *The plaquettes of `U_{n+1}`* (`cor:moved-plaquette`):
  `(a_{n+1}/a₀)² |U_{n+1}(∂p) - 1| ≤ (1 + κ_s) ε_{n+1} + 10 ρ' ≤ 2 B₃ ε_{n+1}`.
* *The field `V^{(n)}`*: `‖w - 1‖ ≤ C_gm ρ'` (`lem:admissible-explicit`(iii), `lem:gauged-bound`),
  and `M^n(e^{i a₀ 𝓗'} U')(b)` is within `C'₃ ρ'` of `M^n(U')(b)`
  (`prop:relative-average-order`(vi)), so that `V^{(n)}(b)` is within `K₃ ρ'` of
  `V^{(n)}_{□'}(b)`; with the tests of `□'` and `eq:old-tests-central`,
  `‖V_n(b) V^{(n)}(b)⁻¹ - 1‖ ≤ K₀ ϑ_n + K₃ ρ' ≤ C₁₂ ε_n`.

The rule of the tests is here the rule `m` (`OldTestsParams.usesMeanTransports`), that of
`lem:gauged-bound`. -/
theorem IsMinimalOrbit.exists_newBackgroundHolds [ConnectedSpace G.carrier]
    (hK : K.IsMinimalOrbit hr hG) :
    ∃ eMc₀ : ℕ, ∀ eMc : ℕ, eMc₀ ≤ eMc → ∃ O₀ : OldTestsConstants, ∀ O ≤ O₀,
      ∀ (C : CubeSystem) (H : HistoryTests C G), C.L = L → ∀ heMc : eMc ≤ C.mT,
        H.cubeTest = K.cubeTestParams hr hG C eMc heMc →
          O.NewBackgroundHolds H K.eM₁ K.R₂ K.B₃ := by
  -- the arithmetic of the Core's proof (upstream)
  have _ := @OldTestsArith.tested_cube
  have _ := @OldTestsArith.alpha_t_le
  have _ := @OldTestsArith.setting_condition
  have _ := @OldTestsArith.distance_half
  have _ := @OldTestsArith.rate_half
  have _ := @OldTestsArith.layer_distance
  sorry

/-! ### The lemma -/

/-- **`lem:old-tests`** (Core): for a compact connected group `G` and numbers `K` of
`thm:minimiser` at which its conclusion holds (`MinimiserConstants.IsMinimalOrbit`), there are, for
every block size `M_c = L^{eMc}` of the minimal sequences of the cubes beyond a bound, numbers
`c₈ > 0`, `C₁₂ ≥ 0` and the rate `δ₂ > 0` at which the conclusion of the lemma holds for the tests
of every cube system with the numbers `K` and `M_c`.  The numbers depend on `G`, `r_G`, `L`, `K`
and `M_c` only.  The conclusion holds at every smaller numbers (`OldTestsConstants.Holds.mono`),
so that `c₈` can be lowered to the Core's choice (`exists_isOldTestsConstants`).

The numbers `a^v_0`, `a^v_1` of the tests are those of `K`: the "smaller `a^v_1` if necessary" of
`thm:background-field` is absorbed by the choice of `c₈`.  If the proof needs a smaller `a^v_1` in
the tests, the statement must change.

The conclusion is the conjunction of its parts (`OldTestsConstants.holds_iff`), each of which
holds at all small numbers: the two statements of (i) (`exists_plaquetteTestsHold`,
`exists_transportsHold`), the first assertion of (ii) (`exists_newDataRegular`), its other two
assertions (`exists_newBackgroundHolds`), and the first claim of (iii)
(`exists_referenceFieldHolds`, by `lem:localised-background`(iii) with `Y = □'^{∼4}`).  The
numbers are the infimum of those of the parts, "`c₈` so small and `C₁₂` so large that the
inequalities which are used hold", and the bound on `M_c` the largest of theirs. -/
theorem IsMinimalOrbit.exists_oldTestsHolds [ConnectedSpace G.carrier]
    (hK : K.IsMinimalOrbit hr hG) :
    ∃ eMc₀ : ℕ, ∀ eMc : ℕ, eMc₀ ≤ eMc → ∃ O : OldTestsConstants,
      ∀ (C : CubeSystem) (H : HistoryTests C G), C.L = L → ∀ heMc : eMc ≤ C.mT,
        H.cubeTest = K.cubeTestParams hr hG C eMc heMc → O.Holds H K.eM₁ K.R₂ K.B₃ := by
  obtain ⟨e₁, h₁⟩ := hK.exists_plaquetteTestsHold
  obtain ⟨e₂, h₂⟩ := hK.exists_transportsHold
  obtain ⟨e₃, h₃⟩ := hK.exists_newDataRegular
  obtain ⟨e₄, h₄⟩ := hK.exists_newBackgroundHolds
  obtain ⟨e₅, h₅⟩ := hK.exists_referenceFieldHolds
  refine ⟨max e₁ (max e₂ (max e₃ (max e₄ e₅))), fun eMc he ↦ ?_⟩
  simp only [max_le_iff] at he
  obtain ⟨O₁, hO₁⟩ := h₁ eMc he.1
  obtain ⟨O₂, hO₂⟩ := h₂ eMc he.2.1
  obtain ⟨O₃, hO₃⟩ := h₃ eMc he.2.2.1
  obtain ⟨O₄, hO₄⟩ := h₄ eMc he.2.2.2.1
  obtain ⟨O₅, hO₅⟩ := h₅ eMc he.2.2.2.2
  exact ⟨O₁ ⊓ (O₂ ⊓ (O₃ ⊓ (O₄ ⊓ O₅))), fun C H hL heMc hH ↦ OldTestsConstants.holds_iff.2
    ⟨hO₁ _ inf_le_left C H hL heMc hH,
      hO₂ _ (inf_le_of_right_le inf_le_left) C H hL heMc hH,
      hO₃ _ (inf_le_of_right_le (inf_le_of_right_le inf_le_left)) C H hL heMc hH,
      hO₄ _ (inf_le_of_right_le (inf_le_of_right_le (inf_le_of_right_le inf_le_left))) C H hL
        heMc hH,
      hO₅ _ (inf_le_of_right_le (inf_le_of_right_le (inf_le_of_right_le inf_le_right))) C H hL
        heMc hH⟩⟩

/-! ### The numbers with the Core's choice of `c₈` -/

/-- **The numbers of `lem:old-tests` with the Core's choice of `c₈`** (Core, `lem:old-tests` and
the choice of `c₈` in its proof): for a compact connected group `G` and numbers `K` at which
`thm:minimiser` holds, there are, for every block size `M_c = L^{eMc}` beyond a bound, numbers of
the lemma (`MinimiserConstants.IsOldTestsConstants`): the conclusion of the lemma holds, and `c₈`
is so small that `10 B₃ L² c₈ ≤ a^v_1` and `3 L² c₈ ≤ a_∘`, for the threshold `a_∘` of numbers of
`lem:localised-background` (`exists_isLocalisedBackgroundConstants`), below which the localised
data of the steps are regular (`IsLocalisedBackgroundConstants.mixedDataRegular`).  The
numbers of the lemma (`exists_oldTestsHolds`) are lowered to
`c₈ = min(c₈, a^v_1/(10 B₃ L²), a_∘/(3 L²))`, at which the conclusion still holds
(`OldTestsConstants.Holds.mono`). -/
theorem IsMinimalOrbit.exists_isOldTestsConstants [ConnectedSpace G.carrier]
    (hK : K.IsMinimalOrbit hr hG) :
    ∃ eMc₀ : ℕ, ∀ eMc : ℕ, eMc₀ ≤ eMc →
      ∃ O : OldTestsConstants, K.IsOldTestsConstants hr hG eMc O := by
  obtain ⟨e₁, h₁⟩ := hK.exists_oldTestsHolds
  obtain ⟨e₂, h₂⟩ := hK.exists_isLocalisedBackgroundConstants
  refine ⟨max e₁ e₂, fun eMc he ↦ ?_⟩
  obtain ⟨O, hO⟩ := h₁ eMc (le_of_max_le_left he)
  obtain ⟨Q, hQ⟩ := h₂ eMc (le_of_max_le_right he)
  have hL : (0 : ℝ) < L := by have := K.one_lt_L; positivity
  have hB := K.one_le_B₃
  have hB' : (0 : ℝ) < 10 * K.B₃ * L ^ 2 := by positivity
  have hL' : (0 : ℝ) < 3 * L ^ 2 := by positivity
  set c := min O.c₈ (min (K.a₁v / (10 * K.B₃ * L ^ 2)) (Q.aCirc / (3 * L ^ 2))) with hc_def
  have hc : 0 < c := lt_min O.c₈_pos (lt_min (div_pos K.a₁v_pos hB') (div_pos Q.aCirc_pos hL'))
  have hle : O.withc₈ c hc ≤ O := OldTestsConstants.withc₈_le (min_le_left _ _)
  refine ⟨O.withc₈ c hc, ⟨⟨?_, Q, hQ, ?_⟩,
    fun C H hL heMc hH ↦ (hO C H hL heMc hH).mono hle⟩⟩
  · have h : c ≤ K.a₁v / (10 * K.B₃ * L ^ 2) := (min_le_right _ _).trans (min_le_left _ _)
    rw [le_div_iff₀ hB'] at h
    rw [OldTestsConstants.withc₈_c₈]
    linarith
  · have h : c ≤ Q.aCirc / (3 * L ^ 2) := (min_le_right _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ hL'] at h
    rw [OldTestsConstants.withc₈_c₈]
    linarith

end MinimiserConstants

end WilsonLoop

end CoreLean
