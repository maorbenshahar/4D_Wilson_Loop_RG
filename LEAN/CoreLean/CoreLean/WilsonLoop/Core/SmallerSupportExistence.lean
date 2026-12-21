import CoreLean.AxialStraight
import CoreLean.LocalisedBackgroundArith
import CoreLean.MovedTransports
import CoreLean.RetainedAxialStraight
import CoreLean.WilsonLoop.Core.MinimiserSetting
import CoreLean.WilsonLoop.Core.MovedAverageDeviation
import CoreLean.WilsonLoop.Core.SmallerSupport

/-!
# The numbers of the new background on a smaller support — `lem:localised-background`

The numbers `a_∘`, `C_c`, `C_s`, `C_gm`, `C'_3`, `δ₂` of Core `lem:localised-background`
(`Continuum Limit Drafts/BALABAN_CORE.tex`; `LocalisedBackgroundConstants`,
`MinimiserConstants.IsLocalisedBackgroundConstants` in `Core/SmallerSupport.lean`) exist for
every block size `M_c` beyond a bound.

## Main statements

* `CoreLean.WilsonLoop.MinimiserConstants.IsMinimalOrbit.exists_mixedDataRegular`: the data of
  `U_Y` are regular (`sorry`: `lem:two-minimisers`(i), `cor:axial-straight`,
  `thm:background-field`(iii)).
* `CoreLean.WilsonLoop.MinimiserConstants.IsMinimalOrbit.exists_localisedComparison`: parts (i),
  (ii) of the lemma (`sorry`: `prop:comparison`(ii), (iii), `lem:gauged-bound`).
* `CoreLean.WilsonLoop.MinimiserConstants.IsMinimalOrbit.exists_movedAverageLe`:
  `prop:relative-average-order`(vi) in the setting, from the proposition for `fieldAverage`
  (`exists_bondDeviation_fieldAverage_move_le`) and the regularity of `U_{n+1}`
  (`thm:minimiser`(i)).
* `CoreLean.WilsonLoop.MinimiserConstants.IsMinimalOrbit.exists_isLocalisedBackgroundConstants`:
  there are numbers of the lemma for every block size `M_c` beyond a bound.

## References

* Core, `lem:localised-background`, `prop:comparison`, `lem:two-minimisers`, `cor:axial-straight`,
  `lem:gauged-bound`, `prop:relative-average-order`(vi), `thm:minimiser`(i).
-/

open Finset

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ}

namespace MinimiserConstants

variable [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} {L : ℕ}
  {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput}

/-- **The data of `U_Y` are regular** (Core, the proof of `lem:localised-background`): for a
compact connected group and numbers `K` at which `thm:minimiser` holds, there is, for every block
size `M_c = L^{eMc}` beyond a bound, a threshold `a_∘ > 0` below which, in every setting of the
lemma, the data of `U_Y` are regular with `a^v_1` (`MixedDataRegular`: `U_Y` is the minimal
configuration of `thm:minimiser`).

The Core's proof.  *The averages of `U_{n+1}`*: the averages `𝖵` of `U_{n+1}` on the bonds of the
layers of `{Ω'_i}` are regular with the constant `2 L² B₃ ε' ≤ ε_⋆` (`lem:two-minimisers`(i),
`prop:comparison`(i); the arithmetic of the choice of `a_∘` is upstream's
`LocalisedBackgroundArith.star_bounds`).  *The function `B`*: the data `𝖣` of `U_Y` are `e^{iB}𝖵`
with `B = 0` off the set `S` (by the first property the other bonds are bonds of the layers of
the new sequence, where `U_{n+1}` has the data `V_n`, `V_{n+1}`) and `‖B‖_∞ ≤ 2 C_s B₃ ε' ≤ C_d ε_⋆`
(`cor:axial-straight`: upstream's `AxialStraight.axial_straight`,
`RetainedAxialStraight.retained_axial_straight`; with the second property, whose arithmetic is
`LocalisedBackgroundArith.boundary_distance`).  *The regularity*: `𝖣` is regular with the constant
`C'_d ε_⋆ ≤ a^v_1` (`thm:background-field`(iii), `R₂ M₁ ≤ 40 M_c`). -/
theorem IsMinimalOrbit.exists_mixedDataRegular [ConnectedSpace G.carrier]
    (hK : K.IsMinimalOrbit hr hG) :
    ∃ eMc₀ : ℕ, ∀ eMc : ℕ, eMc₀ ≤ eMc → ∃ a : ℝ, 0 < a ∧ K.MixedDataRegular hr eMc a := by
  have _ := @LocalisedBackgroundArith.star_bounds
  have _ := @LocalisedBackgroundArith.boundary_distance
  have _ := @AxialStraight.axial_straight.{0, 0}
  have _ := @RetainedAxialStraight.retained_axial_straight
  sorry

/-- **`lem:localised-background`(i), (ii)** (Core): for a compact connected group and numbers `K`
at which `thm:minimiser` holds, there are, for every block size `M_c = L^{eMc}` beyond a bound,
numbers `a_∘`, `C_c`, `C_s`, `C_gm` and `δ₂` at which, in every setting of the lemma, parts (i)
and (ii) of the lemma hold with the rule `m` of the mean transports (`LocalisedComparison`).

The Core's proof.  The averages `𝖵` of `U_{n+1}` on the layers of `{Ω'_i}` are regular with the
constant `ε_⋆`, and the data of `U_Y` are `𝖣 = e^{iB}𝖵` with `B = 0` off the set `S` and
`‖B‖_∞ ≤ 2 C_s B₃ ε'` (`cor:axial-straight`; the proof of `exists_mixedDataRegular`).
*(i)*: `prop:comparison`(ii), (iii) give `𝓗'` with `eq:comparison` and `w` such that
`(e^{ia₀𝓗'}U_{n+1})^w` is the minimal configuration of `{Ω'_i}` for the data `𝖣` in the axial
gauge, which is `U_Y` by the uniqueness
(`thm:minimiser`(ii), `lem:axial-representative`).  *(ii)*: the second line of `eq:comparison`,
with `16 B₆ c₁(½, δ₂) = 2 C_c`, bounds its first line by `ρ(d)`, and `lem:gauged-bound`
(for the rule `m`; upstream's `gauged_bound`) bounds `‖w(x) - 1‖` by `C_gm` times the supremum
of the field over the block of `x`. -/
theorem IsMinimalOrbit.exists_localisedComparison [ConnectedSpace G.carrier]
    (hK : K.IsMinimalOrbit hr hG) :
    ∃ eMc₀ : ℕ, ∀ eMc : ℕ, eMc₀ ≤ eMc → ∃ Q : LocalisedBackgroundConstants,
      K.LocalisedComparison hr hG eMc Q := by
  have _ := @gauged_bound
  have _ := @AxialStraight.axial_straight.{0, 0}
  have _ := @IsMinimalOrbit.exists_mixedDataRegular
  sorry

/-- **`prop:relative-average-order`(vi) in the setting of `lem:localised-background`** (Core): for
numbers `K` at which `thm:minimiser` holds there are numbers `C'_3 ≥ 0` and `c > 0` such that, in
every setting of the lemma with `ε' ≤ c`, the averages `M^n` of the moves of `U_{n+1}` by the
forms with `‖a_n 𝓗‖ ≤ ρ ≤ c` on the blocks of a bond `b` of `T^{(n)}` in `Y` deviate from
`M^n(U_{n+1})(b)` by at most `C'_3 ρ` (`MovedAverageLe`).

`U_{n+1}` is in `𝔘_W(B₃ ε')` (`thm:minimiser`(i)), so that its plaquettes with corners in
`B^n(b) ⊆ Y ⊆ W ∩ Ω_n` are at most `B₃ ε' (a₀/a_n)²`, and `prop:relative-average-order`(vi) with
the scales `0` and `n` (`exists_bondDeviation_fieldAverage_move_le`) applies for `B₃ ε' ≤ c'_4`
and `ρ < c'_4`. -/
theorem IsMinimalOrbit.exists_movedAverageLe (hK : K.IsMinimalOrbit hr hG) :
    ∃ C₃' : ℝ, 0 ≤ C₃' ∧ ∃ c : ℝ, 0 < c ∧ ∀ eMc : ℕ, K.MovedAverageLe hr hG eMc c c C₃' := by
  obtain ⟨c, hc, C, hC, h⟩ := exists_bondDeviation_fieldAverage_move_le hG hr L
  have hB := K.one_le_B₃
  have hB₀ : 0 < K.B₃ := by linarith
  refine ⟨C, hC, min (c / K.B₃) (c / 2), lt_min (by positivity) (by positivity), fun eMc ↦ ?_⟩
  intro S e he R _ D heMc D' heM₁ W Y n hn V V' Vn ε 𝔱 hX hε b hb H hH ρ hHρ hρ
  have hreg := (hK.minimiserHyp hX.fits W).axialMinimiser_mem_regularFields 𝔱 hX.ε_nonneg
    hX.ε_le_a₁v hX.isRegularData
  have hα : K.B₃ * ε ≤ c := by
    have h₁ := hε.trans (min_le_left _ _)
    rw [le_div_iff₀ hB₀] at h₁
    linarith
  have hρc : ρ < c := lt_of_le_of_lt (hρ.trans (min_le_right _ _)) (by linarith)
  refine h hX.fits.L_eq (Nat.le_of_succ_le hn) _ b hα (fun p hp ↦ ?_) H hH hHρ hρc
  obtain ⟨x, ν, κ⟩ := p
  exact plaqDev_extend_le_of_mem_regularFields D hG (mul_nonneg K.B₃_nonneg hX.ε_nonneg) hreg _
    (Nat.le_of_succ_le hn) ((mem_plaquettesIn.1 hp).2.trans (hb.trans hX.Y_subset))

/-- **The numbers of `lem:localised-background`** (Core): for a compact connected group and
numbers `K` at which `thm:minimiser` holds, there are, for every block size `M_c = L^{eMc}`
beyond a bound, numbers of the lemma (`IsLocalisedBackgroundConstants`), at which the data of
`U_Y` are regular (`IsLocalisedBackgroundConstants.mixedDataRegular`) and its parts (i),
(ii) (`IsLocalisedBackgroundConstants.comparison`) and (iii)
(`IsLocalisedBackgroundConstants.bondDeviation_fieldAverage_le`) hold in every setting.  The
numbers of (i), (ii) (`exists_localisedComparison`) are taken with the threshold `a_∘` lowered
below that of the regularity of the data of `U_Y` (`exists_mixedDataRegular`), and so that the
bound `ρ(0)` of the field and `B₃ ε'` are below the threshold of
`prop:relative-average-order`(vi) (`exists_movedAverageLe`). -/
theorem IsMinimalOrbit.exists_isLocalisedBackgroundConstants [ConnectedSpace G.carrier]
    (hK : K.IsMinimalOrbit hr hG) :
    ∃ eMc₀ : ℕ, ∀ eMc : ℕ, eMc₀ ≤ eMc → ∃ Q : LocalisedBackgroundConstants,
      K.IsLocalisedBackgroundConstants hr hG eMc Q := by
  obtain ⟨eMc₁, hR⟩ := hK.exists_mixedDataRegular
  obtain ⟨eMc₂, hA⟩ := hK.exists_localisedComparison
  obtain ⟨C₃', hC₃', c, hc, hB⟩ := hK.exists_movedAverageLe
  refine ⟨max eMc₁ eMc₂, fun eMc he ↦ ?_⟩
  obtain ⟨a', ha', hreg⟩ := hR eMc (le_of_max_le_left he)
  obtain ⟨Q, hQ⟩ := hA eMc (le_of_max_le_right he)
  have hB₃ := K.one_le_B₃
  have hm : 0 ≤ 4 * Q.Cc * Q.Cs * K.B₃ := mul_nonneg Q.four_mul_Cc_mul_Cs_nonneg (by linarith)
  set a := min (min Q.aCirc a') (min c (c / (4 * Q.Cc * Q.Cs * K.B₃ + 1))) with ha
  have ha₀ : 0 < a := lt_min (lt_min Q.aCirc_pos ha') (lt_min hc (by positivity))
  refine ⟨{ Q with aCirc := a, C₃' := C₃', aCirc_pos := ha₀, C₃'_nonneg := hC₃' },
    hreg.mono ((min_le_left _ _).trans (min_le_right _ _)),
    hQ.mono ((min_le_left _ _).trans (min_le_left _ _)) le_rfl le_rfl le_rfl le_rfl,
    (hB eMc).mono ((min_le_right _ _).trans (min_le_left _ _)) ?_⟩
  have h₁ : a ≤ c / (4 * Q.Cc * Q.Cs * K.B₃ + 1) := (min_le_right _ _).trans (min_le_right _ _)
  rw [le_div_iff₀ (by positivity)] at h₁
  simp only [LocalisedBackgroundConstants.ρ, mul_zero, neg_zero, Real.exp_zero, mul_one]
  nlinarith [mul_nonneg hm ha₀.le]

end MinimiserConstants

end WilsonLoop

end CoreLean

end
