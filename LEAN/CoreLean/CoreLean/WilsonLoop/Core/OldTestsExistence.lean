import CoreLean.WilsonLoop.Core.OldTests
import CoreLean.WilsonLoop.Core.SmallerSupportExistence

/-!
# The numbers of `lem:old-tests` with the Core's choice of `c₈`

The numbers of Core `lem:old-tests` (`Continuum Limit Drafts/BALABAN_CORE.tex`;
`MinimiserConstants.IsOldTestsConstants`, `Core/OldTests.lean`) exist for every block size `M_c`
beyond a bound, with `c₈` lowered to the choice in the proof of the lemma
(`MinimiserConstants.IsC₈Choice`): `10 B₃ L² c₈ ≤ a^v_1` and `3 L² c₈ ≤ a_∘`, for the threshold
`a_∘` of numbers of `lem:localised-background`.

## Main statements

* `CoreLean.WilsonLoop.MinimiserConstants.IsMinimalOrbit.exists_isOldTestsConstants`.

## References

* Core, `lem:old-tests` and the choice of `c₈` in its proof, `lem:localised-background`,
  `eq:a-star`.
-/

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ}

namespace MinimiserConstants

variable {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N] {r : ℝ} {L : ℕ}
  {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput}

/-- **The numbers of `lem:old-tests` with the Core's choice of `c₈`** (Core, `lem:old-tests` and
the choice of `c₈` in its proof): for a compact connected group `G` and numbers `K` at which
`thm:minimiser` holds, there are, for every block size `M_c = L^{eMc}` beyond a bound, numbers of
the lemma (`MinimiserConstants.IsOldTestsConstants`): the conclusion of the lemma holds, and `c₈`
is so small that `10 B₃ L² c₈ ≤ a^v_1` and `3 L² c₈ ≤ a_∘`, for the threshold `a_∘` of numbers of
`lem:localised-background` (`exists_isLocalisedBackgroundConstants`) and for that of the
regularity of the localised data of the steps (`OldTestsConstants.LocalisedDataRegular`).  The
numbers of the lemma (`exists_oldTestsHolds`) are lowered to
`c₈ = min(c₈, a^v_1/(10 B₃ L²), a_∘/(3 L²))`, at which the conclusion still holds
(`OldTestsConstants.Holds.mono`), and the regularity of the localised data is that of the
threshold `a_∘` (`exists_localisedDataRegular`, `sorry`, in place of the `eq:a-star` formula and
its derivation via `cor:axial-straight` and `prop:comparison`). -/
theorem IsMinimalOrbit.exists_isOldTestsConstants [ConnectedSpace G.carrier]
    (hK : K.IsMinimalOrbit hr hG) :
    ∃ eMc₀ : ℕ, ∀ eMc : ℕ, eMc₀ ≤ eMc →
      ∃ O : OldTestsConstants, K.IsOldTestsConstants hr hG eMc O := by
  obtain ⟨e₁, h₁⟩ := hK.exists_oldTestsHolds
  obtain ⟨e₂, h₂⟩ := hK.exists_localisedDataRegular
  obtain ⟨e₃, h₃⟩ := hK.exists_isLocalisedBackgroundConstants
  refine ⟨max e₁ (max e₂ e₃), fun eMc he ↦ ?_⟩
  obtain ⟨O, hO⟩ := h₁ eMc (le_of_max_le_left he)
  obtain ⟨a, ha, hreg⟩ := h₂ eMc (le_of_max_le_left (le_of_max_le_right he))
  obtain ⟨Q, hQ⟩ := h₃ eMc (le_of_max_le_right (le_of_max_le_right he))
  have hL : (0 : ℝ) < L := by have := K.one_lt_L; positivity
  have hB := K.one_le_B₃
  have hB' : (0 : ℝ) < 10 * K.B₃ * L ^ 2 := by positivity
  have hL' : (0 : ℝ) < 3 * L ^ 2 := by positivity
  set c := min O.c₈ (min (K.a₁v / (10 * K.B₃ * L ^ 2))
    (min (a / (3 * L ^ 2)) (Q.aCirc / (3 * L ^ 2)))) with hc_def
  have hc : 0 < c := lt_min O.c₈_pos (lt_min (div_pos K.a₁v_pos hB')
    (lt_min (div_pos ha hL') (div_pos Q.aCirc_pos hL')))
  have hle : O.withc₈ c hc ≤ O := OldTestsConstants.withc₈_le (min_le_left _ _)
  have h₃' : c ≤ min (a / (3 * L ^ 2)) (Q.aCirc / (3 * L ^ 2)) :=
    (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨O.withc₈ c hc, ⟨⟨?_, fun C H hL heMc hH ↦ hreg _ ?_ C H hL heMc hH, Q, hQ, ?_⟩,
    fun C H hL heMc hH ↦ (hO C H hL heMc hH).mono hle⟩⟩
  · have h : c ≤ K.a₁v / (10 * K.B₃ * L ^ 2) := (min_le_right _ _).trans (min_le_left _ _)
    rw [le_div_iff₀ hB'] at h
    rw [OldTestsConstants.withc₈_c₈]
    linarith
  · have h : c ≤ a / (3 * L ^ 2) := h₃'.trans (min_le_left _ _)
    rw [le_div_iff₀ hL'] at h
    rw [OldTestsConstants.withc₈_c₈]
    linarith
  · have h : c ≤ Q.aCirc / (3 * L ^ 2) := h₃'.trans (min_le_right _ _)
    rw [le_div_iff₀ hL'] at h
    rw [OldTestsConstants.withc₈_c₈]
    linarith

end MinimiserConstants

end WilsonLoop

end CoreLean
