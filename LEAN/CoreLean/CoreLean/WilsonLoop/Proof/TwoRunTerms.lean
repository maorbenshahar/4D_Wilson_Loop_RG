import CoreLean.WilsonLoop.Proof.StoppingTerms
import CoreLean.WilsonLoop.Proof.SharedScales
import CoreLean.WilsonLoop.Proof.PhysicalQuotient
import CoreLean.WilsonLoop.ForMathlib.Analysis.Normed.Group.InfiniteSum

/-!
# The labelled terms of two runs: the matched decomposition and the physical quotient

[WL] §9–§11 compare the renormalised expectations `W_K(𝒞)` and `W_{K+1}(𝒞)` of two runs, run A
at the cutoff `K` and run B at `K + 1`, on common lattices (`sec:two-runs`).  By
`thm:stopping-identity` each is the quotient `N / Z` of the numerator and the mass of its labelled
terms at the stopping step, the constant of run B being replaced by that of run A
(`eq:constant-swap`).  The terms of the two runs are matched by their choices at the shared scales
(`lem:matched-decomposition`), and the proof of `thm:cauchy` (`sec:cauchy-proof`) bounds the
difference of the two runs class by class:

* the unmatched terms of run B and the old pairs, by `lem:old-component` and `cor:unmatched-old`,
  from `prop:large-field-weight` alone;
* the young pairs by `thm:lf-comparison` and the common-support argument in `sec:cauchy-proof`,
  including the all-small-field pair with its shells from `prop:stopping-shells`.

This file states the two runs with their matching (`TwoRunTerms`) and the bounds of the young and
the all-small-field pairs as predicates, and proves the rest: from `lem:old-component` in each run
(`StoppingTerms.summable_and_tsum_indicator_norm_le`, `Proof/StoppingTerms.lean`) and the
decomposition of the difference of the two runs along the matching
(`norm_tsum_sub_tsum_le_of_injective`, split by the classes of the pairs in
`norm_tsum_sub_tsum_le_of_injective_split`), the two-run bound
(`TwoRunTerms.abs_sub_add_norm_sub_le`) and the presentation of `W_K`, `W_{K+1}` as a physical
quotient (`TwoRunTerms.toPhysicalQuotient`), from which `thm:cauchy` is proved
(`Proof/PhysicalQuotient.lean`).

## Main definitions

* `CoreLean.WilsonLoop.TwoRunTerms W W' L K'`: the labelled terms of the two runs, at the stopping
  steps `K'` and `K' + 1`, matched, with the same labels at the shared scales.
* `ComparisonScales.youngDepth K` is the depth `⌊H/2⌋` of [WL] `eq:young-old`.
* `TwoRunTerms.IsYoung`: the young pairs of [WL] `eq:young-old`; `TwoRunTerms.oldVolume m` and
  `TwoRunTerms.unmatchedVolume K'`, the numbers `m + 1` and `K' + 1` of `cor:unmatched-old`.
* `TwoRunTerms.TrivialPairBound`, `TwoRunTerms.YoungPairBound` split the comparison in
  [WL] `sec:cauchy-proof` into the trivial pair and the other young pairs.
* `CoreLean.WilsonLoop.TwoRunTermBounds W L K'`: matched two runs for the consecutive terms of a
  sequence, from some index on, at the stopping steps `K'(K)`, with the rates of
  `eq:cauchy-sequence`.
* `CoreLean.WilsonLoop.RGConstruction.HasTwoRunTermBounds`: these for the renormalised
  expectations of an RG construction.

## Main statements

* `norm_tsum_sub_tsum_le_of_injective_split`: the difference of the sums of two families matched
  by an injection, by the classes of the pairs (from `norm_tsum_sub_tsum_le_of_injective`,
  `ForMathlib/Analysis/Normed/Group/InfiniteSum.lean`).
* `TwoRunTerms.exists_le_historyVolume_of_notMem_range`,
  `TwoRunTerms.exists_le_historyVolume_of_not_isYoung`: the counts of [WL] `cor:unmatched-old`,
  from the labels (`Proof/SharedScales.lean`).
* `TwoRunTerms.abs_sub_add_norm_sub_le`: the two-run bound of the proof of `thm:cauchy`
  (`cor:unmatched-old` with the matched pairs of `sec:cauchy-proof`).
* `TwoRunTerms.toPhysicalQuotient`: the matched two runs give a `PhysicalQuotient`.
* `ComparisonScales.youngDepth_le_sub` and `ComparisonScales.oldComponentFactor_le_mul_cauchyRate`
  give the depth and the cost of the discarded terms in [WL] `sec:cauchy-proof`.
* `RGConstruction.HasTwoRunTermBounds.hasTwoRunBounds`: the bounds on two runs with the labelled
  terms give `RGConstruction.HasTwoRunBounds`, hence `thm:cauchy`.

## Implementation notes

* As in `StoppingTerms`, the terms of the two runs are existential data: the matching is tied to
  the labels (`TwoRunTerms.label_agree`, `TwoRunTerms.matching_Z_one_eq_empty`,
  `TwoRunTerms.mem_range_matching_of_Z_one_eq_empty`) but not to the choices of the construction
  until the densities are defined, and for an odd `L ≥ 3` a presentation by one
  term in each run exists for every pair of numbers (see `TwoRunTerms`), so that
  for the stopping steps `K - j_q`, `TwoRunTermBounds` is equivalent to `TwoRunBounds` in Lean.
* [WL] `eq:young-old` uses `m = ⌊H/2⌋` with `H` evaluated at the cutoff `K`.
  The earlier depth `⌊K'/2⌋` and normalisation by the trivial masses required more than
  `lem:old-component` and `thm:lf-comparison` give in `sec:cauchy-proof`. We keep the trivial
  mass in each one-run estimate and use the sum of the total masses for the pair bounds.
-/

noncomputable section

open Set

namespace CoreLean

namespace WilsonLoop

open StoppingTerms

/-! ### Two families matched by an injection, split by the classes of the pairs -/

/-- **The difference of two families matched by an injection, by classes of pairs** (the
decomposition of the proof of [WL] `thm:cauchy`, `sec:cauchy-proof`): for an injection
`m : α → β`, absolutely summable families `f` on `β` and `g` on `α`, an index `a₀` and a set `Y`
of indices, `‖∑ f - ∑ g‖` is at most the difference at `a₀`, the differences on `Y \ {a₀}`, the
norms of `g` and of `f ∘ m` on the other indices `O = {a₀}ᶜ \ Y`, and the norms of `f` off the
range of `m`.  This is `norm_tsum_sub_tsum_le_of_injective` with the sum over the matched pairs
split into these classes. -/
theorem norm_tsum_sub_tsum_le_of_injective_split {α β E : Type*} [NormedAddCommGroup E]
    [CompleteSpace E] {m : α → β} (hm : Function.Injective m) {f : β → E} {g : α → E}
    (hf : Summable fun b ↦ ‖f b‖) (hg : Summable fun a ↦ ‖g a‖) (a₀ : α) (Y : Set α) :
    ‖∑' b, f b - ∑' a, g a‖ ≤ ‖f (m a₀) - g a₀‖ +
      ∑' a, (Y \ {a₀}).indicator (fun a ↦ ‖f (m a) - g a‖) a +
      ∑' a, ({a₀}ᶜ \ Y).indicator (fun a ↦ ‖g a‖) a +
      ∑' b, (m '' ({a₀}ᶜ \ Y)).indicator (fun b ↦ ‖f b‖) b +
      ∑' b, (range m)ᶜ.indicator (fun b ↦ ‖f b‖) b := by
  classical
  set O : Set α := {a₀}ᶜ \ Y
  have hfm : Summable fun a ↦ ‖f (m a)‖ := hf.comp_injective hm
  have hd : Summable fun a ↦ ‖f (m a) - g a‖ :=
    (hfm.add hg).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun a ↦ norm_sub_le _ _
  -- each matched pair falls in one of the classes `{a₀}`, `Y \ {a₀}` and `O`
  have hparts : ∀ a, ‖f (m a) - g a‖ ≤ ({a₀} : Set α).indicator (fun a ↦ ‖f (m a) - g a‖) a +
      (Y \ {a₀}).indicator (fun a ↦ ‖f (m a) - g a‖) a +
      (O.indicator (fun a ↦ ‖g a‖) a + O.indicator (fun a ↦ ‖f (m a)‖) a) := fun a ↦ by
    by_cases h0 : a = a₀
    · subst h0
      simp [O]
    by_cases hY : a ∈ Y
    · simp [h0, hY, O]
    · have hO : a ∈ O := ⟨h0, hY⟩
      rw [indicator_of_mem hO, indicator_of_mem hO,
        indicator_of_notMem (show a ∉ ({a₀} : Set α) from h0),
        indicator_of_notMem (show a ∉ Y \ {a₀} from fun h ↦ hY h.1), zero_add, zero_add,
        add_comm ‖g a‖]
      exact norm_sub_le _ _
  have hs₀ : Summable (({a₀} : Set α).indicator fun a ↦ ‖f (m a) - g a‖) := hd.indicator _
  have hsY : Summable ((Y \ {a₀}).indicator fun a ↦ ‖f (m a) - g a‖) := hd.indicator _
  have hsg : Summable (O.indicator fun a ↦ ‖g a‖) := hg.indicator _
  have hsf : Summable (O.indicator fun a ↦ ‖f (m a)‖) := hfm.indicator _
  have himage : ∑' a, O.indicator (fun a ↦ ‖f (m a)‖) a =
      ∑' b, (m '' O).indicator (fun b ↦ ‖f b‖) b := by
    rw [← hm.tsum_eq (f := (m '' O).indicator fun b ↦ ‖f b‖)
      (support_indicator_subset.trans (image_subset_range _ _))]
    refine tsum_congr fun a ↦ ?_
    rw [indicator_image hm]
    rfl
  calc ‖∑' b, f b - ∑' a, g a‖
      ≤ ∑' a, ‖f (m a) - g a‖ + ∑' b, (range m)ᶜ.indicator (fun b ↦ ‖f b‖) b := by
        rw [← tsum_subtype]
        exact norm_tsum_sub_tsum_le_of_injective hm hf hg
    _ ≤ (‖f (m a₀) - g a₀‖ + ∑' a, (Y \ {a₀}).indicator (fun a ↦ ‖f (m a) - g a‖) a +
          (∑' a, O.indicator (fun a ↦ ‖g a‖) a + ∑' a, O.indicator (fun a ↦ ‖f (m a)‖) a)) +
          ∑' b, (range m)ᶜ.indicator (fun b ↦ ‖f b‖) b := by
        gcongr
        refine (hd.tsum_le_tsum hparts ((hs₀.add hsY).add (hsg.add hsf))).trans (le_of_eq ?_)
        rw [(hs₀.add hsY).tsum_add (hsg.add hsf), hs₀.tsum_add hsY, hsg.tsum_add hsf,
          tsum_eq_single a₀ fun a ha ↦ indicator_of_notMem ha _, indicator_of_mem rfl]
    _ = _ := by
        rw [himage]
        ring

/-- **Two runs at their common stopping step, matched** ([WL] `sec:two-runs`,
`lem:matched-decomposition`, the proof of `thm:cauchy` in `sec:cauchy-proof`), for two numbers `W`
(run A, the renormalised expectation `W_K(𝒞)`) and `W'` (run B, `W_{K+1}(𝒞)`): the difference
`E^B_const - E^A_const` of the constants of the dressed loops of the two runs; the labelled terms
of run A at its stopping step `K'` (`StoppingTerms W L K'`) and those of run B with the constant of
run A at its stopping step `K' + 1` (`StoppingTerms W^{B,A} L (K' + 1)`,
`W' = e^{E^B - E^A} W^{B,A}`, `eq:constant-swap`), on cube systems of which that of run B is the
shift of that of run A (`lem:shared-parameters`, `CubeSystem.IsShift`); and the matching of the
choices at the shared scales, an injection of the terms of run A into those of run B under which
matched terms have the same labels at the shared scales `j ≥ 1` (Supplement `S-lem:matched-terms`,
`Label.AgreeShifted`), which sends `ℓ₀` to `ℓ₀`, whose range has no large field at the extra step,
`Z^B_1 = ∅`, and contains every term of run B with none (`lem:matched-decomposition`).

From these, the young pairs (`TwoRunTerms.IsYoung`, `eq:young-old`) are defined, and the lower
bounds `m + 1` and `K' + 1` of the history volumes of a component of the terms of an old pair and
of an unmatched term of run B are proved (`cor:unmatched-old`:
`TwoRunTerms.exists_le_historyVolume_of_not_isYoung`,
`TwoRunTerms.exists_le_historyVolume_of_notMem_range`), as is the agreement of the young pairs of
the two runs (`TwoRunTerms.isYoung_iff`).

The Lean does not pin these data down: as in `StoppingTerms`, the terms are existential, not tied
to the densities of the two runs.  For an odd `L ≥ 3` (the blocking factors of the cube systems,
`Scales.odd_L`, `Scales.three_le_L`; for other `L` there are no `StoppingTerms`), every pair of
numbers has a presentation by one term in each run (with `constSwap = 0`, the cube systems `C` and
`CubeSystem.succ C`, the labels `Label.top` and the identity matching); with it
`TrivialPairBound r` says `|W' - W| ≤ 2 r`, `YoungPairBound m r` holds for `r ≥ 0`, and there are no
old pairs or unmatched terms. For the stopping steps `K - j_q`, the bounds of `TwoRunTermBounds`
are therefore equivalent to those of `TwoRunBounds` (compare `PhysicalQuotient.of_norm_le`).
They are tied to the construction once the densities are defined.

The last two fields encode `lem:matched-decomposition` with Supplement `S-lem:matched-terms` in the
form in which the proof of `cor:unmatched-old` uses it.  A matched term of run B has no large
field at the extra step (`matching_Z_one_eq_empty`): its choices there are trivial.  An unmatched
term of run B has one (`mem_range_matching_of_Z_one_eq_empty`, **tentative**): the source says
that it "has a component of its region of large fields at the stopping step which contains a
region born at the shared scale `0`", but its proof covers only the terms which still carry that
region, and an operation may treat it later (Core `lem:relic-reach`(i): an operation sets
`Λ_j ∪ 𝒵` at the scales `j < n`, `Label.rLabel`, `Core/RLabel.lean`), leaving `Z^B_1 = ∅` on a
term whose extra step was not trivial.  Only the bound of the unmatched terms uses the tentative
half (`exists_le_historyVolume_of_notMem_range`, hence `abs_sub_add_norm_sub_le`,
`toPhysicalQuotient` and `TwoRunTermBounds.toTwoRunBounds`). -/
structure TwoRunTerms (W W' : ℂ) (L K' : ℕ) where
  /-- The difference `E^B_const - E^A_const` of the constants of the two runs. -/
  constSwap : ℂ
  /-- The number `W^{B,A}`: run B with the constant of run A ([WL] `eq:constant-swap`).  It is
  determined by the other data, as `e^{-constSwap} W'` (`eq_exp_constSwap_mul`); it is a field
  only so that the type of `runB` does not involve `Complex.exp`. -/
  swappedValue : ℂ
  /-- `W' = e^{E^B - E^A} W^{B,A}` ([WL] `eq:constant-swap`). -/
  eq_exp_constSwap_mul : W' = Complex.exp constSwap * swappedValue
  /-- The labelled terms of run A at its stopping step `K'`. -/
  runA : StoppingTerms W L K'
  /-- The labelled terms of run B at its stopping step `K' + 1` ([WL] `lem:shared-parameters`(ii)),
  with the constant of run A. -/
  runB : StoppingTerms swappedValue L (K' + 1)
  /-- The cube system of run B is the shift of that of run A: the same grids at the shared scales
  ([WL] `lem:shared-parameters`(i)). -/
  cubeSystem_isShift : runA.cubeSystem.IsShift runB.cubeSystem
  /-- The matching of the choices at the shared scales ([WL] `lem:matched-decomposition`). -/
  matching : runA.expansion.Index → runB.expansion.Index
  matching_injective : Function.Injective matching
  /-- Matched terms have the same labels at the shared scales `j ≥ 1` and the same relic regions
  ([WL] `lem:matched-decomposition`, Supplement `S-lem:matched-terms`). -/
  label_agree : ∀ ℓ, (runA.label ℓ).AgreeShifted (runB.label (matching ℓ))
  /-- The all-small-field terms are matched: all the choices of `ℓ₀` are trivial ([WL]
  `lem:matched-decomposition`). -/
  matching_trivialTerm : matching runA.trivialTerm = runB.trivialTerm
  /-- A matched term of run B has no large field at the extra step: its choices there are trivial
  ([WL] `lem:matched-decomposition`, Supplement `S-lem:matched-terms`). -/
  matching_Z_one_eq_empty : ∀ ℓ, (runB.label (matching ℓ)).Z 1 = ∅
  /-- **Tentative.**  A term of run B with no large field at the extra step is matched ([WL]
  `lem:matched-decomposition`, last sentence, in contrapositive: every other term has a region of
  large fields born at the shared scale `0`).  The source's proof covers only the terms which still
  carry that region at the stopping step; an operation which treats it later sets `Λ_j ∪ 𝒵` at the
  scales `j < n` (Core `lem:relic-reach`(i), `Label.rLabel`) and may leave `Z^B_1 = ∅`.  Only
  `exists_le_historyVolume_of_notMem_range` uses this field. -/
  mem_range_matching_of_Z_one_eq_empty : ∀ ℓ, (runB.label ℓ).Z 1 = ∅ → ℓ ∈ Set.range matching

/-- An old component has history volume at least `m + 1` ([WL] `cor:unmatched-old`).
The former split at `⌊K'/2⌋` used a larger volume in `lem:old-component` at the cost
of comparing more pairs than `thm:lf-comparison` covers. -/
def TwoRunTerms.oldVolume {K' : ℕ} (m : Fin (K' + 1)) : ℝ :=
  (m.val : ℝ) + 1

/-- The lower bound `K' + 1` of a history volume of an unmatched term of run B, at the stopping
step `K'` of run A ([WL] `cor:unmatched-old`). -/
def TwoRunTerms.unmatchedVolume (K' : ℕ) : ℝ :=
  K' + 1

namespace TwoRunTerms

variable {W W' : ℂ} {L K' : ℕ} (R : TwoRunTerms W W' L K')

/-- A matched pair is young at depth `m ≤ K'` when every component of run A is born
at a scale `≥ K' - m` ([WL] `eq:young-old`). The earlier `⌊K'/2⌋` included more pairs
than `thm:lf-comparison` covers at `⌊H/2⌋`. -/
def IsYoung (m : Fin (K' + 1)) (ℓ : R.runA.expansion.Index) : Prop :=
  (R.runA.label ℓ).IsYoung (K' - m.val)

/-- Both terms are young at the same shared scale ([WL] `eq:young-old`).
The general depth includes `⌊H/2⌋`, where `thm:lf-comparison` gives the estimate
previously required on the larger class at `⌊K'/2⌋`. -/
theorem isYoung_iff (m : Fin (K' + 1)) (ℓ : R.runA.expansion.Index) :
    R.IsYoung m ℓ ↔ (R.runB.label (R.matching ℓ)).IsYoung (K' - m.val + 1) :=
  ((R.label_agree ℓ).isYoung_succ_iff R.cubeSystem_isShift (R.matching_Z_one_eq_empty ℓ)).symm

/-- The trivial pair has no components and is young at every depth ([WL] `eq:young-old`),
including `⌊H/2⌋`. The earlier `⌊K'/2⌋` asked for a larger comparison than `thm:lf-comparison`. -/
theorem isYoung_trivialTerm (m : Fin (K' + 1)) : R.IsYoung m R.runA.trivialTerm := fun _ hX ↦
  absurd ((Label.largeComponents_eq_empty_of_Z_eq_empty
    ((R.runA.Z_eq_empty_iff _).2 rfl)) ▸ hX) (Finset.notMem_empty _)

/-- **An unmatched term of run B has a component of history volume at least `K' + 1`** ([WL]
`cor:unmatched-old`, from `lem:matched-decomposition`): it has a large field at the extra step,
the scale `1` of run B, and that lies in a component born at the latest at the scale `1`.  It uses
the tentative field `mem_range_matching_of_Z_one_eq_empty`. -/
theorem exists_le_historyVolume_of_notMem_range {ℓ : R.runB.expansion.Index}
    (hℓ : ℓ ∉ range R.matching) : ∃ X, unmatchedVolume K' ≤ R.runB.historyVolume ℓ X := by
  obtain ⟨x, hx⟩ :=
    Finset.nonempty_iff_ne_empty.2 (mt (R.mem_range_matching_of_Z_one_eq_empty ℓ) hℓ)
  obtain ⟨Y, hY, hb⟩ :=
    (R.runB.label ℓ).exists_mem_largeComponents_birthScale_le (Nat.le_add_left 1 K') hx
  refine ⟨⟨Y, hY⟩, le_of_eq_of_le ?_ (R.runB.sub_le_historyVolume_of_birthScale_le ⟨Y, hY⟩ hb)⟩
  simp [unmatchedVolume]

/-- **Both terms of an old pair have a component of history volume at least `m + 1`** ([WL]
`cor:unmatched-old`): the term of run A is not young at the scale `K' - m`, and that of run B, which
has the same labels at the shared scales, is not young at the scale `K' - m + 1`; each has a
component born before these scales, of history volume at least `m + 2`. The earlier
`⌊K'/2⌋ + 1` for `lem:old-component` left more pairs to compare than `thm:lf-comparison` covers. -/
theorem exists_le_historyVolume_of_not_isYoung {m : Fin (K' + 1)}
    {ℓ : R.runA.expansion.Index} (hℓ : ¬ R.IsYoung m ℓ) :
    (∃ X, oldVolume m ≤ R.runA.historyVolume ℓ X) ∧
      ∃ X, oldVolume m ≤ R.runB.historyVolume (R.matching ℓ) X := by
  have hm := m.isLt
  obtain ⟨XA, hXA⟩ := R.runA.exists_le_historyVolume_of_not_isYoung hℓ
  obtain ⟨XB, hXB⟩ := R.runB.exists_le_historyVolume_of_not_isYoung
    ((R.label_agree ℓ).not_isYoung_succ R.cubeSystem_isShift hℓ)
  refine ⟨⟨XA, le_trans ?_ hXA⟩, ⟨XB, le_trans ?_ hXB⟩⟩ <;>
  · rw [oldVolume]
    exact_mod_cast (by omega)

/-- **The bound of the all-small-field pair** ([WL] `sec:cauchy-proof`, with
`prop:stopping-shells` for the stopping tests). The masses and the numerators of the
two terms `ℓ₀` differ by at most `r (Z_A + Z_B)`. The earlier trivial-mass normalisation
was stronger than the comparison using `thm:lf-comparison`. -/
def TrivialPairBound (r : ℝ) : Prop :=
  |R.runB.mass R.runB.trivialTerm - R.runA.mass R.runA.trivialTerm| +
      ‖R.runB.termNumerator R.runB.trivialTerm - R.runA.termNumerator R.runA.trivialTerm‖ ≤
    r * (R.runA.totalMass + R.runB.totalMass)

/-- **The bound of the nontrivial young pairs** ([WL] `sec:cauchy-proof`, from
`thm:lf-comparison`, `lem:soft-shells` and Supplement `S-prop:dressed-loops-two-runs`).
The earlier depth `⌊K'/2⌋` and trivial masses asked for more than `thm:lf-comparison`
gives at `⌊H/2⌋` relative to the total masses. -/
def YoungPairBound (m : Fin (K' + 1)) (r : ℝ) : Prop :=
  ∑' ℓ, ({ℓ | R.IsYoung m ℓ} \ {R.runA.trivialTerm}).indicator (fun ℓ ↦
      |R.runB.mass (R.matching ℓ) - R.runA.mass ℓ| +
        ‖R.runB.termNumerator (R.matching ℓ) - R.runA.termNumerator ℓ‖) ℓ ≤
    r * (R.runA.totalMass + R.runB.totalMass)

variable {R}

/-- Positivity of the total mass sum suffices in [WL] `sec:cauchy-proof`.
The earlier trivial-mass bound was stronger than `thm:lf-comparison` gives. -/
theorem TrivialPairBound.nonneg {r : ℝ} (h : R.TrivialPairBound r)
    (hpos : 0 < R.runA.totalMass + R.runB.totalMass) : 0 ≤ r :=
  nonneg_of_mul_nonneg_left ((by positivity : (0 : ℝ) ≤ _).trans h) hpos

/-- The rate for any depth is nonnegative given positive total mass ([WL] `sec:cauchy-proof`).
The earlier bound at `⌊K'/2⌋` with trivial masses required more than `thm:lf-comparison` gives. -/
theorem YoungPairBound.nonneg {m : Fin (K' + 1)} {r : ℝ} (h : R.YoungPairBound m r)
    (hpos : 0 < R.runA.totalMass + R.runB.totalMass) : 0 ≤ r :=
  nonneg_of_mul_nonneg_left ((tsum_nonneg fun ℓ ↦ indicator_nonneg
    (fun ℓ _ ↦ by positivity) ℓ).trans h) hpos

/-- **The two-run bound** ([WL] `sec:cauchy-proof`): along the matching, the difference of the
masses and of the numerators of the two runs is at most the bound of the all-small-field pair
and that of the other young pairs (`sec:cauchy-proof`), plus the sums over the old pairs
and the unmatched terms of run B (`cor:unmatched-old`, by `lem:old-component` in each run).
Only the one-run estimates use the trivial masses. The earlier pair bounds with these
masses at `⌊K'/2⌋` were stronger than `thm:lf-comparison` and `lem:old-component` give. -/
theorem abs_sub_add_norm_sub_le {m : Fin (K' + 1)} {B I CP δ r₀ r : ℝ}
    (hTA : R.runA.TermBound B I) (hTB : R.runB.TermBound B I)
    (hLA : R.runA.LargeFieldWeight CP δ) (hLB : R.runB.LargeFieldWeight CP δ) (hCP : 1 ≤ CP)
    (h₀ : R.TrivialPairBound r₀) (hy : R.YoungPairBound m r) :
    |R.runB.totalMass - R.runA.totalMass| + ‖R.runB.numerator - R.runA.numerator‖ ≤
      (r₀ + r + δ * (2 * oldComponentFactor B I CP (oldVolume m) +
        oldComponentFactor B I CP (unmatchedVolume K'))) *
        (R.runA.totalMass + R.runB.totalMass) := by
  classical
  -- the young pairs `Y` and the old pairs `O` of run A
  have hm := R.matching_injective
  have hm₀ := R.matching_trivialTerm
  -- the old pairs and the unmatched terms, by `lem:old-component`
  have hOA := R.runA.summable_and_tsum_indicator_norm_le hTA hLA hCP
    (S := {R.runA.trivialTerm}ᶜ \ {ℓ | R.IsYoung m ℓ}) (p := oldVolume m) (fun h ↦ h.1 rfl)
    fun _ hℓ ↦ (R.exists_le_historyVolume_of_not_isYoung hℓ.2).1
  have hOB := R.runB.summable_and_tsum_indicator_norm_le hTB hLB hCP
    (S := R.matching '' ({R.runA.trivialTerm}ᶜ \ {ℓ | R.IsYoung m ℓ})) (p := oldVolume m)
    (fun ⟨ℓ, hℓ, he⟩ ↦ hℓ.1 (hm (he.trans hm₀.symm)))
    (by
      rintro _ ⟨ℓ, hℓ, rfl⟩
      exact (R.exists_le_historyVolume_of_not_isYoung hℓ.2).2)
  have hU := R.runB.summable_and_tsum_indicator_norm_le hTB hLB hCP (S := (range R.matching)ᶜ)
    (p := unmatchedVolume K') (fun h ↦ h ⟨_, hm₀⟩)
    fun _ hℓ ↦ R.exists_le_historyVolume_of_notMem_range hℓ
  -- the masses and the numerators are absolutely summable
  have hsZ : ∀ {W L n} (T : StoppingTerms W L n), Summable fun ℓ ↦ ‖T.mass ℓ‖ := fun T ↦
    T.hasSum_mass.summable.congr fun ℓ ↦ (Real.norm_of_nonneg (mass_nonneg ℓ)).symm
  have hsNA := R.runA.summable_norm_termNumerator hTA hLA hCP
  have hsNB := R.runB.summable_norm_termNumerator hTB hLB hCP
  have hdZ : Summable fun ℓ ↦ ‖R.runB.mass (R.matching ℓ) - R.runA.mass ℓ‖ :=
    (((hsZ _).comp_injective hm).add (hsZ _)).of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      fun _ ↦ norm_sub_le _ _
  have hdN : Summable fun ℓ ↦ ‖R.runB.termNumerator (R.matching ℓ) - R.runA.termNumerator ℓ‖ :=
    ((hsNB.comp_injective hm).add hsNA).of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      fun _ ↦ norm_sub_le _ _
  -- the difference along the matching, for the masses and for the numerators
  have hZ := norm_tsum_sub_tsum_le_of_injective_split hm (hsZ _) (hsZ _) R.runA.trivialTerm
    {ℓ | R.IsYoung m ℓ}
  have hN := norm_tsum_sub_tsum_le_of_injective_split hm hsNB hsNA
    R.runA.trivialTerm {ℓ | R.IsYoung m ℓ}
  -- the sums over a set of a sum of two summable families
  have hadd : ∀ {ι : Type} (S : Set ι) {u v : ι → ℝ}, Summable u → Summable v →
      ∑' i, S.indicator u i + ∑' i, S.indicator v i =
        ∑' i, S.indicator (fun i ↦ u i + v i) i := fun S u v hu hv ↦ by
    rw [← (hu.indicator S).tsum_add (hv.indicator S)]
    exact tsum_congr fun i ↦ (congrFun (indicator_add' S u v) i).symm
  have eY := hadd ({ℓ | R.IsYoung m ℓ} \ {R.runA.trivialTerm}) hdZ hdN
  have eOA := hadd ({R.runA.trivialTerm}ᶜ \ {ℓ | R.IsYoung m ℓ}) (hsZ R.runA) hsNA
  have eOB := hadd (R.matching '' ({R.runA.trivialTerm}ᶜ \ {ℓ | R.IsYoung m ℓ})) (hsZ R.runB) hsNB
  have eU := hadd (range R.matching)ᶜ (hsZ R.runB) hsNB
  -- the bounds of the all-small-field pair and of the young pairs
  have h₀' : ‖R.runB.mass (R.matching R.runA.trivialTerm) - R.runA.mass R.runA.trivialTerm‖ +
      ‖R.runB.termNumerator (R.matching R.runA.trivialTerm) -
        R.runA.termNumerator R.runA.trivialTerm‖ ≤
      r₀ * (R.runA.totalMass + R.runB.totalMass) := by
    rw [hm₀, Real.norm_eq_abs]
    exact h₀
  have hy' : ∑' ℓ, ({ℓ | R.IsYoung m ℓ} \ {R.runA.trivialTerm}).indicator (fun ℓ ↦
      ‖R.runB.mass (R.matching ℓ) - R.runA.mass ℓ‖ +
        ‖R.runB.termNumerator (R.matching ℓ) - R.runA.termNumerator ℓ‖) ℓ ≤
      r * (R.runA.totalMass + R.runB.totalMass) := by
    simpa only [YoungPairBound, Real.norm_eq_abs] using hy
  -- Only the discarded terms still carry a factor of the trivial mass.
  have hA₀ := mass_le_totalMass (T := R.runA) R.runA.trivialTerm
  have hB₀ := mass_le_totalMass (T := R.runB) R.runB.trivialTerm
  have hδo := mul_nonneg (hLA.nonneg (zero_le_one.trans hCP))
    (oldComponentFactor_nonneg B I CP (oldVolume m))
  have hδu := mul_nonneg (hLA.nonneg (zero_le_one.trans hCP))
    (oldComponentFactor_nonneg B I CP (unmatchedVolume K'))
  have hZA := totalMass_nonneg (T := R.runA)
  have hZB := totalMass_nonneg (T := R.runB)
  rw [← Real.norm_eq_abs]
  unfold totalMass numerator at *
  linarith [mul_le_mul_of_nonneg_left hA₀ hδo,
    mul_le_mul_of_nonneg_left hB₀ hδo, mul_le_mul_of_nonneg_left hB₀ hδu, mul_nonneg hδo hZA,
    mul_nonneg hδo hZB, mul_nonneg hδu hZA]

/-- **The physical quotient of the two runs** ([WL] `sec:cauchy-proof`): `W = N^A / Z^A` and
`W' = e^{E^B - E^A} N^B / Z^B` (`thm:stopping-identity`, `eq:constant-swap`), with the numerator
bounds `|N| ≤ e^{B + I} (1 + δ_LF) Z` (`lem:term-bound`, `prop:large-field-weight`) and the
two-run bound `abs_sub_add_norm_sub_le`. The earlier inputs at `⌊K'/2⌋` with trivial
masses were stronger than `lem:old-component` and `thm:lf-comparison` give. -/
def toPhysicalQuotient {m : Fin (K' + 1)} {B I CP δ r₀ r η : ℝ}
    (hTA : R.runA.TermBound B I) (hTB : R.runB.TermBound B I)
    (hLA : R.runA.LargeFieldWeight CP δ) (hLB : R.runB.LargeFieldWeight CP δ) (hCP : 1 ≤ CP)
    (h₀ : R.TrivialPairBound r₀) (hy : R.YoungPairBound m r) (hη : ‖R.constSwap‖ ≤ η) :
    PhysicalQuotient W W' (Real.exp (B + I) * (1 + δ))
      (r₀ + r + δ * (2 * oldComponentFactor B I CP (oldVolume m) +
        oldComponentFactor B I CP (unmatchedVolume K'))) η where
  massA := R.runA.totalMass
  massB := R.runB.totalMass
  numA := R.runA.numerator
  numB := R.runB.numerator
  constSwap := R.constSwap
  massA_pos := hLA.totalMass_pos
  massB_pos := hLB.totalMass_pos
  left_eq := by
    refine R.runA.eq_numerator_div.trans ?_
    rw [Complex.real_smul, Complex.ofReal_inv, div_eq_inv_mul]
  right_eq := by
    refine R.eq_exp_constSwap_mul.trans
      ((congrArg (Complex.exp R.constSwap * ·) R.runB.eq_numerator_div).trans ?_)
    rw [Complex.real_smul, Complex.ofReal_inv, smul_eq_mul, div_eq_inv_mul]
  norm_numA_le := R.runA.norm_numerator_le hTA hLA hCP
  norm_numB_le := R.runB.norm_numerator_le hTB hLB hCP
  abs_sub_add_norm_sub_le := R.abs_sub_add_norm_sub_le hTA hTB hLA hLB hCP h₀ hy
  norm_constSwap_le := hη

end TwoRunTerms

/-! ### The depth of the comparison and the cost of discarded terms -/

namespace ComparisonScales

variable (S : ComparisonScales)

/-- The depth `m = ⌊H/2⌋` of [WL] `eq:young-old`. Supplement `S-def:close-densities`
sets `H = ⌊K^α/8⌋` at the cutoff `K`, with the exponent `S.α` of `intervalLength`.
The same cutoff enters `w` in `S-eq:comparison-scales`. The stopping step `K' = K - j_q`
enters the birth threshold `K' - m`. -/
def youngDepth (K : ℕ) : ℕ := S.intervalLength K / 2

/-- The depth of [WL] `eq:young-old` fits before the stopping step `K - j` for
`K ≥ 2j`, since `α < 1` gives `H ≤ K` (Supplement `S-def:close-densities`). -/
theorem youngDepth_le_sub {j K : ℕ} (hK : 2 * j ≤ K) : S.youngDepth K ≤ K - j := by
  have hH : S.intervalLength K ≤ K := by
    rcases Nat.eq_zero_or_pos K with rfl | h
    · simp [intervalLength, Real.zero_rpow S.α_pos.ne']
    have h₁ : (1 : ℝ) ≤ K := by exact_mod_cast h
    apply (Nat.cast_le (α := ℝ)).mp
    linarith [S.intervalLength_le K, Real.rpow_le_self_of_one_le h₁ S.α_lt_one.le]
  unfold youngDepth
  omega

/-- Decreasing the decay constant in [WL] `eq:cauchy-sequence` increases the rate. -/
theorem cauchyRate_antitone (ρ : ℝ) (K : ℕ) :
    Antitone fun c ↦ S.cauchyRate c ρ K := by
  intro c d h
  dsimp only [cauchyRate]
  gcongr

/-- The two exponentials in [WL] `lem:old-component` fit the exponential term of
`eq:cauchy-sequence` for both history cutoffs of `cor:unmatched-old`. Indeed
`p ≥ m + 1 ≥ H/2` allows any decay constant up to `(C_P - 1)/2`. -/
theorem oldComponentFactor_le_mul_cauchyRate {B I CP c ρ p : ℝ} {K : ℕ}
    (hCP : 1 ≤ CP) (hc : c ≤ (CP - 1) / 2) (hρ : 0 ≤ ρ)
    (hp : (S.youngDepth K : ℝ) + 1 ≤ p) :
    oldComponentFactor B I CP p ≤ (1 + Real.exp (B + I)) * S.cauchyRate c ρ K := by
  have hH : S.intervalLength K ≤ 2 * (S.youngDepth K + 1) := by
    unfold youngDepth
    omega
  have hH' : (S.intervalLength K : ℝ) ≤ 2 * p := by
    have : (S.intervalLength K : ℝ) ≤ 2 * ((S.youngDepth K : ℝ) + 1) := by exact_mod_cast hH
    linarith
  have h : c * S.intervalLength K ≤ (CP - 1) * p := by
    linarith [mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg (α := ℝ) (S.intervalLength K)),
      mul_le_mul_of_nonneg_left hH' (sub_nonneg.mpr hCP)]
  have he : Real.exp (-(c * S.intervalLength K)) ≤ S.cauchyRate c ρ K := by
    unfold cauchyRate
    linarith [pow_nonneg hρ K, S.loopNumber_nonneg K,
      Real.rpow_nonneg (Nat.cast_nonneg (α := ℝ) (S.intervalLength K)) (2 - S.aStar)]
  have hp₀ : 0 ≤ p := (by positivity : (0 : ℝ) ≤ _).trans hp
  rw [oldComponentFactor, add_mul, one_mul]
  exact add_le_add ((Real.exp_le_exp.mpr (by linarith)).trans he)
    (mul_le_mul_of_nonneg_left ((Real.exp_le_exp.mpr (neg_le_neg h)).trans he)
      (Real.exp_pos _).le)

end ComparisonScales

/-! ### The two-run bounds with the labelled terms -/

/-- **The bounds on two runs with the labelled terms** ([WL] §9–§11, the proof of `thm:cauchy` in
`sec:cauchy-proof`) for a sequence `W` (the renormalised expectations `W_K(𝒞)`), the blocking
factor `L` and the stopping steps `stopStep K` of run A (`K' = K - j_q`): the exponents of
the comparison and the constants `C`, `c`, `ρ` of `eq:cauchy-sequence`; the constants of the
ensemble, `B = B_E(𝒞)` and `I = I_*(𝒞)` of `lem:term-bound`, `C_P ≥ 2` and `δ = δ̄_LF` of
`prop:large-field-weight`, with `e^{B + I} (1 + δ) ≤ C` (`thm:uniform-bound`); and an index from
which, whenever `m ≤ stopStep K`, the two runs at `stopStep K` and `stopStep K + 1`
are matched (`TwoRunTerms`) with

* the bounds of `lem:term-bound` and `prop:large-field-weight` in both runs, with these constants
  (the number `δ_LF ≤ δ̄_LF` of a run, which moves with `K`, is replaced by `δ̄_LF`, as the source
  does at the end of the proof of `lem:old-component`);
* the bounds of the all-small-field pair and the other young pairs (`sec:cauchy-proof`)
  by `C a_K (Z_A + Z_B)`, with `a_K` given by `eq:cauchy-sequence` (`ComparisonScales.cauchyRate`)
  and depth `m = ⌊H/2⌋` of `eq:young-old` once `m ≤ stopStep K`;
* the bound `|E^B_const - E^A_const| ≤ C x^W_K` of the constants (Supplement `S-eq:loop-numbers`,
  `S-prop:dressed-loops-two-runs`; `ComparisonScales.loopNumber`).

The former depth `⌊K'/2⌋` and trivial masses required more than `thm:lf-comparison` and
`lem:old-component` give. For `stopStep K = K - j_q`, `ComparisonScales.youngDepth_le_sub`
supplies the depth bound. The costs at `m + 1` and `K' + 1` follow from
`ComparisonScales.oldComponentFactor_le_mul_cauchyRate` in `toTwoRunBounds`.

The constants are fields, fixed for the sequence as in the source.  They are not yet tied to the
quantities `StoppingQuantities.remainderSum`, `StoppingQuantities.insertionTotal`,
`StoppingQuantities.largeFieldWeight` and `StoppingTermEstimates.historyConstant` of the stopping
step: in `RGConstruction.HasStoppingTermEstimates` these are existential for each torus size and
level, and tying them is the next step of the statement.

For general stopping steps these estimates apply only where the depth fits. For the steps
`K - j_q` this holds for all large `K`. As for `StoppingTerms`, the terms are existential.
With one term per run and odd `L ≥ 3`, the bounds then say only that `|W_K| ≤ C` and
`|W_{K+1} - W_K| ≤ 2 C a_K` for `K` large (see `TwoRunTerms`), as in `TwoRunBounds`. -/
structure TwoRunTermBounds (W : ℕ → ℂ) (L : ℕ) (stopStep : ℕ → ℕ) where
  /-- The exponents of the comparison. -/
  scales : ComparisonScales
  /-- The constant `C` of `eq:cauchy-sequence`. -/
  const : ℝ
  /-- The constant `c` of the term `e^{-cH}` of `eq:cauchy-sequence`. -/
  decay : ℝ
  /-- The ratio `ρ` of the geometric terms of `eq:cauchy-sequence`. -/
  ratio : ℝ
  /-- The index from which the bounds hold. -/
  start : ℕ
  decay_pos : 0 < decay
  ratio_nonneg : 0 ≤ ratio
  ratio_lt_one : ratio < 1
  /-- `B_E(𝒞)` ([WL] `cor:remainder-sum`, `lem:term-bound`). -/
  remainderSum : ℝ
  /-- `I_*(𝒞)` ([WL] `eq:insertion-total`, `lem:term-bound`). -/
  insertionTotal : ℝ
  /-- The constant `C_P` of the history volumes ([WL] `prop:large-field-weight`). -/
  historyConstant : ℝ
  /-- `δ̄_LF` ([WL] `prop:large-field-weight`). -/
  largeFieldWeight : ℝ
  /-- `C_P ≥ 2` ([WL] `sec:large-field-weight`). -/
  two_le_historyConstant : 2 ≤ historyConstant
  /-- `e^{B_E + I_*} (1 + δ̄_LF) ≤ C`: the bound of `thm:uniform-bound` is at most `C`. -/
  exp_mul_le_const : Real.exp (remainderSum + insertionTotal) * (1 + largeFieldWeight) ≤ const
  /-- The pair bounds of [WL] `sec:cauchy-proof` at `⌊H/2⌋`, relative to total masses.
  The former `⌊K'/2⌋` and trivial masses required more than `lem:old-component` and
  `thm:lf-comparison` give. -/
  exists_twoRunTerms : ∀ K, start ≤ K → ∀ hm : scales.youngDepth K ≤ stopStep K,
    ∃ R : TwoRunTerms (W K) (W (K + 1)) L (stopStep K),
      R.runA.TermBound remainderSum insertionTotal ∧ R.runB.TermBound remainderSum insertionTotal ∧
      R.runA.LargeFieldWeight historyConstant largeFieldWeight ∧
      R.runB.LargeFieldWeight historyConstant largeFieldWeight ∧
      R.TrivialPairBound (const * scales.cauchyRate decay ratio K) ∧
      R.YoungPairBound ⟨scales.youngDepth K, Nat.lt_succ_of_le hm⟩
        (const * scales.cauchyRate decay ratio K) ∧
      ‖R.constSwap‖ ≤ const * scales.loopNumber K

namespace TwoRunTermBounds

variable {W : ℕ → ℂ} {L : ℕ} {stopStep : ℕ → ℕ} (B : TwoRunTermBounds W L stopStep)

/-- `C_P ≥ 1`, the form in which `lem:term-bound` and `lem:old-component` use it. -/
theorem one_le_historyConstant : 1 ≤ B.historyConstant :=
  one_le_two.trans B.two_le_historyConstant

/-- The constant `C` is nonnegative, if `δ̄_LF ≥ 0`. -/
theorem const_nonneg (hδ : 0 ≤ B.largeFieldWeight) : 0 ≤ B.const :=
  (by positivity : (0 : ℝ) ≤ _).trans B.exp_mul_le_const

/-- The physical quotients of [WL] `sec:cauchy-proof` from the index where the depth fits.
The earlier comparison at `⌊K'/2⌋` with trivial masses asked for more than `thm:lf-comparison`
and `lem:old-component` give. Here the latter costs at most
`δ (1 + e^{B + I}) a_K` per discarded class after decreasing the free decay constant.
For the RG stopping steps the caller proves `hk` with `k = 2 j_q` by `youngDepth_le_sub`. -/
def toTwoRunBounds (k : ℕ) (hk : ∀ K, k ≤ K → B.scales.youngDepth K ≤ stopStep K) :
    TwoRunBounds W where
  scales := B.scales
  const := 2 * B.const + 3 * B.largeFieldWeight * (1 + Real.exp (B.remainderSum + B.insertionTotal))
  decay := min B.decay ((B.historyConstant - 1) / 2)
  ratio := B.ratio
  start := max B.start k
  decay_pos := lt_min B.decay_pos (by linarith [B.two_le_historyConstant])
  ratio_nonneg := B.ratio_nonneg
  ratio_lt_one := B.ratio_lt_one
  physicalQuotient K hK := by
    have hm := hk K (le_trans (le_max_right _ _) hK)
    obtain ⟨R, hTA, hTB, hLA, hLB, h₀, hy, hη⟩ :=
      B.exists_twoRunTerms K (le_trans (le_max_left _ _) hK) hm
    have hδ := hLA.nonneg (zero_le_one.trans B.one_le_historyConstant)
    have hC := B.const_nonneg hδ
    let c := min B.decay ((B.historyConstant - 1) / 2)
    have hconst : B.const ≤ 2 * B.const +
        3 * B.largeFieldWeight * (1 + Real.exp (B.remainderSum + B.insertionTotal)) :=
      le_add_of_le_of_nonneg (by linarith) (by positivity)
    refine ⟨(R.toPhysicalQuotient hTA hTB hLA hLB B.one_le_historyConstant h₀ hy hη).mono
      (B.exp_mul_le_const.trans hconst) ?_
      (mul_le_mul_of_nonneg_right hconst (B.scales.loopNumber_nonneg K))⟩
    have hrate : B.const * B.scales.cauchyRate B.decay B.ratio K ≤
        B.const * B.scales.cauchyRate c B.ratio K :=
      mul_le_mul_of_nonneg_left (B.scales.cauchyRate_antitone B.ratio K (min_le_left _ _)) hC
    have hcost := fun {p : ℝ} (hp : (B.scales.youngDepth K : ℝ) + 1 ≤ p) ↦
      mul_le_mul_of_nonneg_left
        (B.scales.oldComponentFactor_le_mul_cauchyRate (B := B.remainderSum)
          (I := B.insertionTotal) B.one_le_historyConstant (min_le_right B.decay _)
          B.ratio_nonneg hp) hδ
    have hu := hcost (p := TwoRunTerms.unmatchedVolume (stopStep K))
      (add_le_add_left (Nat.cast_le.mpr hm) 1)
    have ho := hcost le_rfl
    unfold TwoRunTerms.oldVolume
    dsimp only [Fin.val_mk]
    dsimp only [c] at hrate
    linarith only [hrate, ho, hu]

end TwoRunTermBounds

namespace RGConstruction

variable {N : ℕ} {G : GaugeGroup N} {L : ℕ} (rg : RGConstruction G L) [NeZero L]
  [CompactSpace G.carrier]

/-- **The bounds on two runs with the labelled terms for an RG construction** ([WL] §9–§11): for
an ensemble `𝒞` at a level `q ≥ q_♯(c_𝒞, ḡ)` with admissible loops, the renormalised expectations
`W_K(𝒞)` have bounds on two runs with the labelled terms (`TwoRunTermBounds`), at the blocking
factor `L` of the construction and the stopping steps `K' = K - j_q` ([WL] `sec:two-runs`). -/
def HasTwoRunTermBounds (Λstar : ℝ) : Prop :=
  ∀ (mT : ℕ) (gbar : ℝ), 0 < gbar → gbar ≤ rg.constants.γ₀ → ∀ q : ℕ, 1 ≤ mT + q →
    ∀ E : Ensemble (2 * L ^ (mT + q)) G, E.Admissible Λstar →
      rg.constants.qsharp E.repConst gbar ≤ q →
      Nonempty (TwoRunTermBounds (rg.renormExpect mT q gbar E) L
        (fun K ↦ K - rg.stoppingIndex gbar q))

variable {rg} {Λstar : ℝ}

/-- The bounds on two runs with the labelled terms give `HasTwoRunBounds`, hence [WL]
`thm:cauchy` (`HasTwoRunBounds.cutoffComparison`). -/
theorem HasTwoRunTermBounds.hasTwoRunBounds (h : rg.HasTwoRunTermBounds Λstar) :
    rg.HasTwoRunBounds Λstar :=
  fun mT gbar hg hg' q hq E hE hlevel ↦
    (h mT gbar hg hg' q hq E hE hlevel).map fun B ↦
      B.toTwoRunBounds (2 * rg.stoppingIndex gbar q) fun _ hK ↦ B.scales.youngDepth_le_sub hK

end RGConstruction

end WilsonLoop

end CoreLean
