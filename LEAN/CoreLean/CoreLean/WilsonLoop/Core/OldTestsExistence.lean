import CoreLean.WilsonLoop.Core.OldTestsTestedCube

/-!
# `lem:old-tests`: the numbers exist

Core `lem:old-tests` (`Continuum Limit Drafts/BALABAN_CORE.tex`; the conclusion
`OldTestsConstants.Holds`, `Core/OldTestsHolds.lean`) is proved here from its five parts
(`OldTestsConstants.holds_iff`; `Core/OldTestsParts.lean`), each of which holds at all small
numbers for every block size `M_c` beyond a bound, so that they hold together.  The first claim of
(iii) and the first assertion of (ii) are proved (`Core/OldTestsReference.lean`,
`Core/OldTestsNewData.lean`).  The two statements of (i) are stated here, with the proofs of the
Core as their docstrings, and are open.  The other two assertions of (ii) follow from the first one
and the second statement of (i), by a step which is stated here and is open.

All small numbers are then numbers of the lemma (`MinimiserConstants.IsOldTestsConstants`), with
the choice of `c₈` in its proof (`MinimiserConstants.IsC₈Choice`): `10 B₃ L² c₈ ≤ a^v_1` and
`3 L² c₈ ≤ a_∘`, for the threshold `a_∘` of numbers of `lem:localised-background`.

## Main statements

* `CoreLean.WilsonLoop.MinimiserConstants.IsMinimalOrbit.eventually_plaquetteTestsHold`,
  `CoreLean.WilsonLoop.MinimiserConstants.IsMinimalOrbit.eventually_transportsHold`: the two
  statements of (i) (open).
* `CoreLean.WilsonLoop.MinimiserConstants.eventually_newDataRegular`
  (`Core/OldTestsNewData.lean`): the first assertion of (ii).
* `MinimiserConstants.IsMinimalOrbit.eventually_newBackgroundHolds_of_newDataRegular`: the other two
  assertions of (ii) under the first one and the second statement of (i) (open);
  `IsMinimalOrbit.eventually_newBackgroundHolds`: these assertions, from it.
* `CoreLean.WilsonLoop.MinimiserConstants.IsMinimalOrbit.eventually_oldTestsHolds`,
  `IsMinimalOrbit.exists_oldTestsHolds`: `lem:old-tests`, from its parts.
* `CoreLean.WilsonLoop.MinimiserConstants.IsMinimalOrbit.eventually_isC₈Choice`: the Core's choice
  of `c₈`.
* `CoreLean.WilsonLoop.MinimiserConstants.IsMinimalOrbit.eventually_isOldTestsConstants`,
  `IsMinimalOrbit.exists_isOldTestsConstants`: the numbers of the lemma, with this choice.

## Implementation notes

* **The form of the parts.**  Each part is stated for every large block size `M_c = L^{eMc}` at all
  small numbers `O` (a small `c₈`, a small rate `δ₂`, a large `C₁₂`): the Core takes "`c₈` so small
  and `C₁₂` so large that the inequalities which are used hold".  In Lean this is
  `∀ᶠ eMc in atTop, ∀ᶠ O in atBot, …`, for the order of `OldTestsConstants`, so that the parts are
  combined by the calculus of filters.  The lemma and its numbers are stated in this form
  (`eventually_oldTestsHolds`, `eventually_isOldTestsConstants`), and with the bound on `eMc` and
  the numbers themselves, as their users take them (`exists_oldTestsHolds`,
  `exists_isOldTestsConstants`).
* **The tested cubes**, which the open parts share, are in `Core/OldTestsTestedCube.lean`.
* **The arithmetic** of the Core's proofs of (i) and (ii) is upstream's `CoreLean.OldTestsArith`;
  the open parts refer to its lemmas.

## References

* Core, `lem:old-tests` with its proofs of (i) and of (ii), (iii), and the choice of `c₈` in them;
  `lem:localised-background`, `eq:a-star`.
-/

open Filter

namespace CoreLean

namespace WilsonLoop

open CubeGrid

variable {N : ℕ}

namespace MinimiserConstants

variable {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N] {r : ℝ} {L : ℕ}
  {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput}

/-! ### The parts which are open -/

/-- **`lem:old-tests`(i), first statement** (Core): for a compact connected group `G` and numbers
`K` at which `thm:minimiser` holds, for every large block size `M_c = L^{eMc}`, at all small
numbers `O` (a small `c₈`, a small rate `δ₂`, a large `C₁₂`), for the tests of every cube system
with the numbers `K` and `M_c`, `f_□(V_n) ≤ ε_n` for the cubes `□` of `𝗌_n` in `Ω^∼_{n+1}`, where
the tests of the step pass (`OldTestsConstants.PlaquetteTestsHold`).

The Core's proof.  A *tested cube* is a cube `□''` of `𝗌_{n+1}` in `Ω^{∼2}_{n+1}`; its tests give
`U'' = U_{n+1,□''}(V_{n+1})` with plaquettes at most `(1 + κ_s) ε_{n+1} (a₀/a_{n+1})²` in `□''^∼`,
and `‖V_n(b) V^{(n)}_{□''}(b)⁻¹ - 1‖ ≤ 3 ϑ_n` on `(□''^{∼2})^*` (`HistoryTests.TestedCube`,
`eventually_testedCube`).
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

The arithmetic is upstream's (`OldTestsArith.alpha_t_le`, `alpha_d_zero`,
`first_term`, `distance_half`, `rate_half`, `layer_distance`, `plaquette_bound`).

The transport rule of the tests is here an abstract rule (`TransportRule`, ledger #117), while
the Core's is `ax` or `m`, and its proof uses the rule through `cor:axial-straight`.  The
statement is expected not to depend on the rule: `f_□` is gauge-invariant, and so are the
deviations of the tests under a common gauge transformation of the two fields, so that the
minimisers of the two cubes are to be brought to the axial gauge of the rule `m` before
`cor:axial-straight` is applied.  This is not checked.  Only the second statement of (i) is to
have its rule pinned (`eventually_transportsHold`). -/
theorem IsMinimalOrbit.eventually_plaquetteTestsHold [ConnectedSpace G.carrier]
    (hK : K.IsMinimalOrbit hr hG) :
    ∀ᶠ eMc : ℕ in atTop, ∀ᶠ O : OldTestsConstants in atBot,
      ∀ (C : CubeSystem) (H : HistoryTests C G), C.L = L → ∀ heMc : eMc ≤ C.mT,
        H.cubeTest = K.cubeTestParams hr hG C eMc heMc → O.PlaquetteTestsHold H := by
  -- the tested cubes, and the arithmetic of the Core's proof (upstream)
  have _ := hK.eventually_testedCube
  have _ := @OldTestsArith.alpha_t_le
  have _ := @OldTestsArith.alpha_d_zero
  have _ := @OldTestsArith.first_term
  have _ := @OldTestsArith.distance_half
  have _ := @OldTestsArith.rate_half
  have _ := @OldTestsArith.layer_distance
  have _ := @OldTestsArith.plaquette_bound
  sorry

/-- **`lem:old-tests`(i), second statement** (Core): for a compact connected group `G` and numbers
`K` at which `thm:minimiser` holds, for every large block size `M_c = L^{eMc}`, at all small
numbers `O` (a small `c₈`, a small rate `δ₂`, a large `C₁₂`), for the tests of every cube system
with the numbers `K` and `M_c`, `‖V_{n,𝔱}(y, x) - 1‖ < ε_n` for `y ∈ T^{(n+1)} ∩ Ω^∼_{n+1}` and
`x ∈ B^1(y)`, where the tests of the step pass (`OldTestsConstants.TransportsHold`).

The Core's proof ("The transports").  The cube `□''` of `𝗌_{n+1}` which contains `y` is a tested
cube, and the bonds of `B^1(y)`, none of them central, belong to `(□''^{∼2})^*`: on them
`V_n = e^{iB''} V^{(n)}_{□''}` with `‖B''‖_∞ ≤ 6 ϑ_n`.  The point `y` is in the top layer of the
determining set of `□''^{∼4}` and `U''` is in the axial gauge, so that
`V^{(n)}_{□'',𝔱}(y, x) = 1`.  By `lem:moved-transports`(ii), (iii), for the gauge field
`V^{(n)}_{□''}`, whose plaquettes in `B^1(y)` are at most `α_t` (`prop:regular-averages`(ii)), and
the form `B''`: `‖V_{n,𝔱}(y, x) - 1‖ ≤ 2^{11} L · 6 ϑ_n ≤ 2^{14} L ϑ_n < ε_n` when
`2^{14} L c₈ < 1` (`eq:old-tests-transports`; upstream's `OldTestsArith.transports`).  Here all but
the last step is proved (`HistoryTests.TestedCube`): what is open is `lem:moved-transports`(ii),
(iii) at the block `B^1(y)`.

**The transport rule.**  The Core's rule `𝔱` is `ax` or `m`, for both of which
`lem:moved-transports`(ii), (iii) bound the change of the transports under a move.  Here the rule
of the tests is an abstract `TransportRule` (ledger #117), which need not be continuous in the
field.  Tentative: the statement is probably false for an abstract rule, one whose transports
carry a central factor which jumps with the field (the mean transports times a central element
where the block has a nontrivial plaquette); a debt of the ledger.  The fix is to add to
`OldTestsConstants.TransportsHold` the property of the rule which this proof uses, the bounds
of `lem:moved-transports`(ii), (iii), which hold for `ax` and `m`.  Until then the statement is
kept in the generality of `OldTestsConstants.Holds`. -/
theorem IsMinimalOrbit.eventually_transportsHold [ConnectedSpace G.carrier]
    (hK : K.IsMinimalOrbit hr hG) :
    ∀ᶠ eMc : ℕ in atTop, ∀ᶠ O : OldTestsConstants in atBot,
      ∀ (C : CubeSystem) (H : HistoryTests C G), C.L = L → ∀ heMc : eMc ≤ C.mT,
        H.cubeTest = K.cubeTestParams hr hG C eMc heMc → O.TransportsHold H := by
  filter_upwards [hK.eventually_testedCube] with eMc h
  filter_upwards [h, OldTestsConstants.eventually_mul_c₈_le (2 ^ 15 * L) one_pos]
    with O h hc₈ C H hL heMc hH
  refine ⟨fun n hk ℓ σ Vn hnum hT z hz ↦ ?_⟩
  -- the tested cube of `y`, and its block `B^1(y)`: the transport of `V^{(n)}_{□''}` is trivial,
  -- `V_n` deviates from it by at most `3 ϑ_n`, and its plaquettes are at most `α_t`
  have hc := h C H hL heMc hH n hk ℓ σ Vn hnum hT _ (Label.cubeOf_mem_inner_stepTestRegion hz)
  have h₁ := hc.transport_eq_one_of_mem (z := z) (mem_sites.2 rfl)
  have h₂ := fun b ↦ hc.bondDeviation_le_of_parent_eq (z := z) (mem_sites.2 rfl) (b := b)
  have h₃ := fun x μ ν ↦ hc.plaqDev_le_of_parent_eq (z := z) (mem_sites.2 rfl) (x := x) (μ := μ)
    (ν := ν)
  -- the arithmetic of the Core's proof (upstream)
  have _ := @OldTestsArith.alpha_t_le
  have _ := @OldTestsArith.transports
  -- open: `lem:moved-transports`(ii), (iii) for the rule `𝔱`
  sorry

/-- **`lem:old-tests`(ii), second and third assertions, from the first one and the transports**
(Core): for a compact connected group `G` and numbers `K` at which `thm:minimiser` holds, for
every large block size `M_c = L^{eMc}`, at all small numbers `O` (a small `c₈`, a small rate `δ₂`,
a large `C₁₂`), for the tests of every cube system with the numbers `K` and `M_c` at which the first
assertion of (ii) and the second statement of (i) hold (`OldTestsConstants.NewDataRegular`,
`OldTestsConstants.TransportsHold`), the minimal configuration `U_{n+1}` of the new data of a step
has `|U_{n+1}(∂p) - 1| ≤ 2 B₃ ε_{n+1} (a₀/a_{n+1})²` on `Ω_{n+1}`, and
`‖V_n(b) V^{(n)}(b)⁻¹ - 1‖ ≤ C₁₂ ε_n` on `𝖻(Ω_{n+1})`, where the tests of the step pass and the
data of the label are regular (`OldTestsConstants.NewBackgroundHolds`).

The Core's proof, with the notation of that of (i).  The new data are regular with `ε'` (the
first assertion of (ii), `MinimiserConstants.eventually_newDataRegular`) and
`4 B₃ ε' ≤ 10 B₃ L² c₈ ≤ a^v_1` (upstream's `OldTestsArith.setting_condition`), so that
`U_{n+1} ∈ 𝔘_W(B₃ ε')` (`thm:minimiser`(i)).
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
  `def:transports`), with `‖u - 1‖ ≤ τ_n = 2^{14} L ϑ_n` (`eq:old-tests-transports`, in the proof
  of the second statement of (i) for the rule `m`).  So `‖B(c)‖ ≤ K₂ B₃ (ε̂ + ϑ_n)` there.  The
  second statement of (i) itself, `‖u - 1‖ < ε_n ≤ ε̂`, is enough for this bound.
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
theorem IsMinimalOrbit.eventually_newBackgroundHolds_of_newDataRegular [ConnectedSpace G.carrier]
    (hK : K.IsMinimalOrbit hr hG) :
    ∀ᶠ eMc : ℕ in atTop, ∀ᶠ O : OldTestsConstants in atBot,
      ∀ (C : CubeSystem) (H : HistoryTests C G), C.L = L → ∀ heMc : eMc ≤ C.mT,
        H.cubeTest = K.cubeTestParams hr hG C eMc heMc →
          O.NewDataRegular H K.eM₁ K.R₂ → O.TransportsHold H →
            O.NewBackgroundHolds H K.eM₁ K.R₂ K.B₃ := by
  -- the tested cubes, and the arithmetic of the Core's proof (upstream)
  have _ := hK.eventually_testedCube
  have _ := @OldTestsArith.alpha_t_le
  have _ := @OldTestsArith.setting_condition
  have _ := @OldTestsArith.distance_half
  have _ := @OldTestsArith.rate_half
  have _ := @OldTestsArith.layer_distance
  sorry

/-- **`lem:old-tests`(ii), second and third assertions** (Core): for a compact connected group `G`
and numbers `K` at which `thm:minimiser` holds, for every large block size `M_c = L^{eMc}`, at all
small numbers `O` (a small `c₈`, a small rate `δ₂`, a large `C₁₂`), for the tests of every cube
system with the numbers `K` and `M_c`, the minimal configuration `U_{n+1}` of the new data of a step
has `|U_{n+1}(∂p) - 1| ≤ 2 B₃ ε_{n+1} (a₀/a_{n+1})²` on `Ω_{n+1}`, and
`‖V_n(b) V^{(n)}(b)⁻¹ - 1‖ ≤ C₁₂ ε_n` on `𝖻(Ω_{n+1})`, where the tests of the step pass and the
data of the label are regular (`OldTestsConstants.NewBackgroundHolds`).

The Core proves them from the first assertion of (ii)
(`MinimiserConstants.eventually_newDataRegular`) and the bound of
the transports of (i) (`eventually_transportsHold`): the step is
`eventually_newBackgroundHolds_of_newDataRegular`, at the numbers at which the three hold. -/
theorem IsMinimalOrbit.eventually_newBackgroundHolds [ConnectedSpace G.carrier]
    (hK : K.IsMinimalOrbit hr hG) :
    ∀ᶠ eMc : ℕ in atTop, ∀ᶠ O : OldTestsConstants in atBot,
      ∀ (C : CubeSystem) (H : HistoryTests C G), C.L = L → ∀ heMc : eMc ≤ C.mT,
        H.cubeTest = K.cubeTestParams hr hG C eMc heMc →
          O.NewBackgroundHolds H K.eM₁ K.R₂ K.B₃ := by
  filter_upwards [K.eventually_newDataRegular hr hG, hK.eventually_transportsHold,
    hK.eventually_newBackgroundHolds_of_newDataRegular] with eMc h₁ h₂ h₃
  filter_upwards [h₁, h₂, h₃] with O h₁ h₂ h₃ C H hL heMc hH
  exact h₃ C H hL heMc hH (h₁ C H hL heMc hH) (h₂ C H hL heMc hH)

/-! ### The lemma -/

/-- **`lem:old-tests`, at all small numbers** (Core): for a compact connected group `G` and numbers
`K` at which `thm:minimiser` holds, for every large block size `M_c = L^{eMc}`, the conclusion of
the lemma holds at all small numbers `O` (a small `c₈`, a small rate `δ₂`, a large `C₁₂`) for the
tests of every cube system with the numbers `K` and `M_c`.

The conclusion is the conjunction of its parts (`OldTestsConstants.holds_iff`): the two statements
of (i) (`eventually_plaquetteTestsHold`, `eventually_transportsHold`), the first assertion of (ii)
(`MinimiserConstants.eventually_newDataRegular`), its other two assertions
(`eventually_newBackgroundHolds`, from the first one and the second statement of (i)), and the first
claim of (iii) (`eventually_referenceFieldHolds`, by `lem:localised-background`(iii) with
`Y = □'^{∼4}`).  All of them hold at the same small numbers: "`c₈` so small and `C₁₂` so large that
the inequalities which are used hold". -/
theorem IsMinimalOrbit.eventually_oldTestsHolds [ConnectedSpace G.carrier]
    (hK : K.IsMinimalOrbit hr hG) :
    ∀ᶠ eMc : ℕ in atTop, ∀ᶠ O : OldTestsConstants in atBot,
      ∀ (C : CubeSystem) (H : HistoryTests C G), C.L = L → ∀ heMc : eMc ≤ C.mT,
        H.cubeTest = K.cubeTestParams hr hG C eMc heMc → O.Holds H K.eM₁ K.R₂ K.B₃ := by
  filter_upwards [hK.eventually_plaquetteTestsHold, hK.eventually_transportsHold,
    K.eventually_newDataRegular hr hG, hK.eventually_newBackgroundHolds,
    hK.eventually_referenceFieldHolds] with eMc h₁ h₂ h₃ h₄ h₅
  filter_upwards [h₁, h₂, h₃, h₄, h₅] with O h₁ h₂ h₃ h₄ h₅ C H hL heMc hH
  exact OldTestsConstants.holds_iff.2 ⟨h₁ C H hL heMc hH, h₂ C H hL heMc hH, h₃ C H hL heMc hH,
    h₄ C H hL heMc hH, h₅ C H hL heMc hH⟩

/-- **`lem:old-tests`** (Core): for a compact connected group `G` and numbers `K` of
`thm:minimiser` at which its conclusion holds (`MinimiserConstants.IsMinimalOrbit`), there are, for
every block size `M_c = L^{eMc}` of the minimal sequences of the cubes beyond a bound, numbers
`c₈ > 0`, `C₁₂ ≥ 0` and the rate `δ₂ > 0` at which the conclusion of the lemma holds for the tests
of every cube system with the numbers `K` and `M_c`: it holds at all small numbers
(`eventually_oldTestsHolds`).  The numbers depend on `G`, `r_G`, `L`, `K` and `M_c` only.

The numbers `a^v_0`, `a^v_1` of the tests are those of `K`: the "smaller `a^v_1` if necessary" of
`thm:background-field` is absorbed by the choice of `c₈`.  If the proof needs a smaller `a^v_1` in
the tests, the statement must change. -/
theorem IsMinimalOrbit.exists_oldTestsHolds [ConnectedSpace G.carrier]
    (hK : K.IsMinimalOrbit hr hG) :
    ∃ eMc₀ : ℕ, ∀ eMc : ℕ, eMc₀ ≤ eMc → ∃ O : OldTestsConstants,
      ∀ (C : CubeSystem) (H : HistoryTests C G), C.L = L → ∀ heMc : eMc ≤ C.mT,
        H.cubeTest = K.cubeTestParams hr hG C eMc heMc → O.Holds H K.eM₁ K.R₂ K.B₃ :=
  eventually_atTop.1 (hK.eventually_oldTestsHolds.mono fun _ h ↦ h.exists)

/-! ### The numbers with the Core's choice of `c₈` -/

/-- **The Core's choice of `c₈` in the proof of `lem:old-tests`** holds at all small numbers, for
every large block size `M_c = L^{eMc}` (`MinimiserConstants.IsC₈Choice`): `10 B₃ L² c₈ ≤ a^v_1`, and
`3 L² c₈ ≤ a_∘` for the threshold `a_∘` of numbers of `lem:localised-background`
(`exists_isLocalisedBackgroundConstants`). -/
theorem IsMinimalOrbit.eventually_isC₈Choice [ConnectedSpace G.carrier]
    (hK : K.IsMinimalOrbit hr hG) :
    ∀ᶠ eMc : ℕ in atTop, ∀ᶠ O : OldTestsConstants in atBot, K.IsC₈Choice hr hG eMc O := by
  filter_upwards [eventually_atTop.2 hK.exists_isLocalisedBackgroundConstants] with eMc ⟨Q, hQ⟩
  filter_upwards [OldTestsConstants.eventually_mul_c₈_le (10 * K.B₃ * L ^ 2) K.a₁v_pos,
    OldTestsConstants.eventually_mul_c₈_le (3 * L ^ 2) Q.aCirc_pos] with O hB hQc
  exact ⟨hB, Q, hQ, hQc⟩

/-- **The numbers of `lem:old-tests` with the Core's choice of `c₈`** (Core): for every large block
size `M_c = L^{eMc}`, all small numbers `O` are numbers of the lemma
(`MinimiserConstants.IsOldTestsConstants`), by `eventually_isC₈Choice` and
`eventually_oldTestsHolds`. -/
theorem IsMinimalOrbit.eventually_isOldTestsConstants [ConnectedSpace G.carrier]
    (hK : K.IsMinimalOrbit hr hG) :
    ∀ᶠ eMc : ℕ in atTop, ∀ᶠ O : OldTestsConstants in atBot, K.IsOldTestsConstants hr hG eMc O := by
  filter_upwards [hK.eventually_isC₈Choice, hK.eventually_oldTestsHolds] with eMc h₁ h₂
  filter_upwards [h₁, h₂] with O h₁ h₂
  exact ⟨h₁, h₂⟩

/-- **The numbers of `lem:old-tests` exist, with the Core's choice of `c₈`** (Core, `lem:old-tests`
and the choice of `c₈` in its proof): for a compact connected group `G` and numbers `K` at which
`thm:minimiser` holds, there are, for every block size `M_c = L^{eMc}` beyond a bound, numbers of
the lemma (`MinimiserConstants.IsOldTestsConstants`): the conclusion of the lemma holds, and `c₈`
is so small that `10 B₃ L² c₈ ≤ a^v_1` and `3 L² c₈ ≤ a_∘`, for the threshold `a_∘` of numbers of
`lem:localised-background`, below which the localised data of the steps are regular
(`IsLocalisedBackgroundConstants.mixedDataRegular`).  All small numbers are such numbers
(`eventually_isOldTestsConstants`). -/
theorem IsMinimalOrbit.exists_isOldTestsConstants [ConnectedSpace G.carrier]
    (hK : K.IsMinimalOrbit hr hG) :
    ∃ eMc₀ : ℕ, ∀ eMc : ℕ, eMc₀ ≤ eMc →
      ∃ O : OldTestsConstants, K.IsOldTestsConstants hr hG eMc O :=
  eventually_atTop.1 (hK.eventually_isOldTestsConstants.mono fun _ h ↦ h.exists)

end MinimiserConstants

end WilsonLoop

end CoreLean
