module

public import CoreLean.WilsonLoop.Core.MinimiserComparison

/-!
# The lower bounds of the numbers `M₁` and `R₂` of `thm:minimiser`

The Core (`Continuum Limit Drafts/BALABAN_CORE.tex`) fixes the block size `M₁` and the least
separation `R₂` in `thm:minimiser`, and asserts results which use the theorem, as `prop:comparison`,
at the same numbers.  `minimiserFloors G r L` are lower bounds of the exponent of `M₁ = L^{eM₁}` and
of `R₂` beyond which these results are proved here; they are fields of `MinimiserConstants`
(`Core/Minimiser.lean`).  They depend on `G`, `r_G` and `L` only.

## Main statements

* `CoreLean.WilsonLoop.hasRestrictionComparison_of_minimiserFloors_le`: `prop:comparison` holds at
  all numbers above the floors.

## Implementation notes

* **An addition to the Core.**  Of `M₁` and `R₂` the Core's theorem asks that `M₁` be the number of
  `thm:propagators`, `R₂ ≥ R₁` and `R₂M₁ ≥ ϱ_b`.  It does not say that they are enlarged for the
  results which use the theorem, and `prop:comparison` is stated without a condition on them.  The
  floors make the requirement explicit; the theorem still gives such numbers
  (`exists_isMinimalOrbit`).
* **One maximum.**  The floors are the maximum (`⊔` of the pairs) of the floors of the single
  results; at present there is one, `comparisonFloors`.  A further result joins with a floor of its
  own in `minimiserFloors` and a lemma like `hasRestrictionComparison_of_minimiserFloors_le`.  The
  definitions are choices, and are to be used through these lemmas only.
* **The relation `R₂ ≥ R₁`** of the Core.  Upstream proves `prop:comparison`
  (`RetainedVariational.retained_minimiser_comparison_and_two_moves`) at a width `R₂` with
  `L(20 + 5R₁) + 6 ≤ R₂`, for its number `R₁`, which exists inside that theorem only.  The floors
  ask for the conclusion, the proposition at `(m₁, R₂)`, and not for the relation: the number `R₁`
  has no name to which a lemma could refer.

## References

* Core, `thm:minimiser`, `prop:comparison`.
-/

@[expose] public section

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ} [NeZero N]

/-- There are no sequences of domains for an even scale factor (`Scales.odd_L`), so
`prop:comparison` holds for an even `L` at every block size and width. -/
theorem HasRestrictionComparison.of_not_odd {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ}
    (hG : G.LieInput) (hr : G.IsLogRadius r) {L : ℕ} (hL : 0 < L) (hodd : ¬ Odd L) (m₁ R₂ : ℕ) :
    HasRestrictionComparison hG hr L m₁ R₂ := by
  let Q : ComparisonConstants :=
    { a₀ := regAvgSmallConst G r L
      εMax := avgDomainConst N r L
      B₃ := 1
      ρ := 1
      ε' := 0
      B₆ := 0
      δ₂ := 1
      Ctm := 1
      ϱ := 0
      a₀_pos := regAvgSmallConst_pos G hr.pos hL
      εMax_pos := avgDomainConst_pos hr.pos hL
      one_le_B₃ := le_rfl
      ρ_pos := one_pos
      ε'_nonneg := le_rfl
      B₆_nonneg := le_rfl
      δ₂_pos := one_pos
      Ctm_pos := one_pos }
  exact ⟨Q, le_rfl, le_rfl, .of_not_odd hodd⟩

section Floors

variable (G : GaugeGroup N) [CompactSpace G.carrier] (r : ℝ) (L : ℕ)

open scoped Classical in
/-- **The floors of `prop:comparison`** for `G`, `r_G`, `L`: numbers `m₁`, `R₂` at which the
proposition holds (`HasRestrictionComparison`), if there are any, and `0` otherwise.  A choice, used
through `hasRestrictionComparison_of_minimiserFloors_le` only. -/
def comparisonFloors : ℕ × ℕ :=
  if h : ∃ p : ℕ × ℕ, ∀ (hG : G.LieInput) (hr : G.IsLogRadius r),
    HasRestrictionComparison hG hr L p.1 p.2 then h.choose else 0

/-- **The lower bounds of the exponent `eM₁` of `M₁ = L^{eM₁}` and of `R₂`** in `thm:minimiser`: the
maximum of the floors of the results which use the theorem, at present `comparisonFloors`. -/
def minimiserFloors : ℕ × ℕ :=
  comparisonFloors G r L

end Floors

/-- **`prop:comparison` holds above the floors** (Core, `prop:comparison`, for the numbers `M₁`,
`R₂` of `thm:minimiser`): for a compact connected group and `L > 1`.  The Core's `L` is odd; there
are no sequences for an even `L` (`HasRestrictionComparison.of_not_odd`). -/
theorem hasRestrictionComparison_of_minimiserFloors_le {G : GaugeGroup N} [CompactSpace G.carrier]
    [ConnectedSpace G.carrier] {r : ℝ} (hG : G.LieInput) (hr : G.IsLogRadius r) {L : ℕ}
    (hL : 1 < L) {m₁ R₂ : ℕ} (hm : (minimiserFloors G r L).1 ≤ m₁)
    (hR : (minimiserFloors G r L).2 ≤ R₂) : HasRestrictionComparison hG hr L m₁ R₂ := by
  by_cases hodd : Odd L
  swap
  · exact .of_not_odd hG hr (by omega) hodd m₁ R₂
  have hL3 : 3 ≤ L := by
    obtain ⟨m, rfl⟩ := hodd
    omega
  have h : ∃ p : ℕ × ℕ, ∀ (hG : G.LieInput) (hr : G.IsLogRadius r),
      HasRestrictionComparison hG hr L p.1 p.2 :=
    let ⟨m, R, h⟩ := exists_hasRestrictionComparison hG hr hodd hL3
    ⟨(m, R), fun _ _ ↦ h⟩
  refine HasRestrictionComparison.mono ?_ hm hR
  rw [minimiserFloors, comparisonFloors, dite_eq_left h]
  exact h.choose_spec hG hr

end WilsonLoop

end CoreLean
