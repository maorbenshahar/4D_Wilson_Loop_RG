import CoreLean.WilsonLoop.Core.EvaluationPairs
import CoreLean.WilsonLoop.Core.MinimiserPairs
import CoreLean.WilsonLoop.Core.CubeSystemSeqDom
import CoreLean.WilsonLoop.Core.SeqDomBridge

/-!
# The roots of the minimisers over the trivial gauge field — the first form of the roots of `𝔈°`

The sets `𝔈°_m(X̂; ρ̄)` of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`, the definition
before `prop:deep-membership`; `Core/EvaluationPairs.lean`) are formed over roots. The roots of the
first form are the restrictions to `X̂` of the first representatives `(W₀, J(W₀))`,
`W₀ = e^{ia₀ℋ(𝔟_B)}U₀`, of the minimisers `U(B)` of `thm:background-field` over the trivial gauge
field `U₀ = 1`: of a sequence with a block size of at least `M_c` and a separation of at least
`27`, with a support which contains `X̂`, whose layer has an index of at least `m` at the points
whose blocks contain a site of `X̂`, with a function `B` with values in `𝔤^c` bounded as in
`thm:background-field`, whose weighted supremum `Σ_B(y)` (`eq:weighted-data`) is at most
`ϱ⋆ = min{1/(2K_lr), ρ̄₁}` at these points.

Upstream's charts at the trivial pair (`RetainedSmallField.ZoneChart`, the chart of
`thm:background-field`(iii) for the minimal sequence of a set `Z` of the order `j`, of the block
size `M_c` and the separation `27`) give these minimisers: the configuration `zoneE c B` of a chart
is the first representative `e^{ia₀ℋ(B)}` over the trivial gauge field, and its pair with its
current is the moved trivial pair (`ofCurrent_zoneE_J`). This file defines the weighted supremum,
the roots of the first form on the torus of a cube system with a pair setting, proves that they
restrict to roots on the subsets at the lower scales, and builds from them the roots of the sets
`𝔈°` (`EvaluationRoots.ofZone`).

## Main definitions

* `CoreLean.WilsonLoop.weightedSup`: the weighted supremum `Σ_B(y)` of `eq:weighted-data`.
* `CoreLean.WilsonLoop.zoneRoots`: the roots of the first form at the scale `m` on `X`.
* `CoreLean.WilsonLoop.EvaluationRoots.ofZone`: the roots of `𝔈°` whose minimisers are the roots of
  the first form and given roots of the second form.

## Main statements

* `CoreLean.WilsonLoop.weightedSup_le`: the weighted supremum is at most the supremum norm (the
  suppositions on `B` hold if `‖B‖_∞` is small, `lem:minimiser-function`(ii)).
* `CoreLean.WilsonLoop.zoneRoots_restrict`: the roots of the first form restrict to roots on the
  subsets at the lower scales (Core, the proof of `prop:deep-membership`, "Minimisers").

## Implementation notes

* **The roots of the second form**, over a base with the conditions of `def:evaluation-pairs`(i)
  for the radii of `prop:chain-membership` (critical, in its axial gauge, with averages regular
  with a constant `ε̂ ≤ ϑ_f` and plaquettes bounded by `K_b ε̄_l`, and a function `B` with
  `Σ_B ≤ 1/(2K_lr)` and `L^{-(ĵ-i)} Σ_B ≤ β_i ≤ 4C'₃ρ_{1,i}`), read numbers of the Core which are
  not formalised (`K_b`, `ε̄_l`, `ϑ_f`, `K_lr`, `C'₃`); `EvaluationRoots.ofZone` takes them as a
  set closed under the restrictions.  Upstream's background fields at a base
  (`RetainedVariational.IsBackgroundFieldOn`, `IsBackgroundFieldOn.ofCurrent_J`;
  `MinimiserConstants.exists_backgroundField_isMinimal` for our sequences) give their
  configurations.
* **The number `ϱ⋆`** is a parameter: the Core's `ϱ⋆ = min{1/(2K_lr), ρ̄₁}` reads the number `K_lr`
  of `lem:layer-representative`, which is not formalised.
* **The weighted distance and the number `δ₂`** are upstream's: the weighted distance of the
  sequence (`wdist` of its domain data) and the number `δ` of the derived constants, the rate of
  the bounds of `thm:background-field`.
* **The bound of `B`** is the radius of upstream's chart, `‖B‖_∞ < C_d ε` with `ε = a'^v_1/C'_d`
  (`cubeEps`), where the Core asks `‖B(c)‖ ≤ C_d ε_B` for an `ε_B` with `C'_d ε_B ≤ a^v_1`.
* **The sites in the blocks.**  A block `Δ(y)` of the sequence contains a site `x` of `X̂` when the
  point `x` of the torus (`Scales.emb`) lies in it.

## References

* Core `def:evaluation-pairs`(i), the sets `𝔈°` before `prop:deep-membership`,
  `prop:deep-membership`, `eq:weighted-data`, `lem:minimiser-function`(ii), `thm:background-field`,
  `def:minimal-sequence`.
-/

open Set

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

namespace WilsonLoop

open Lattices RetainedSmallField RetainedVariational SequenceIndex

/-! ### The weighted supremum -/

/-- **The weighted supremum** `Σ_B(y) = sup_{c'} e^{-½δ d(y, c'_-)} ‖B(c')‖` of a function `B` on
the bonds of the layers of a sequence `T` at a point `y` of the torus (Core `eq:weighted-data`),
with the weighted distance `d` of the sequence and the rate `δ`. -/
def weightedSup (T : SeqDom) (δ : ℝ) (B : LBond T → Mat) (y : Tor (ellT T.L T.mT)) : ℝ :=
  ⨆ c : LBond T, Real.exp (-(δ / 2) * (wdist T.toContSeq.D y c.1.2.1).toReal) * ‖B c‖

section WeightedSup

variable {T : SeqDom} {δ : ℝ} {B : LBond T → Matrix (Fin N) (Fin N) ℂ}
  {y : Tor (ellT T.L T.mT)}

/-- **Each weighted value is at most the weighted supremum.** -/
theorem exp_mul_norm_le_weightedSup (c : LBond T) :
    Real.exp (-(δ / 2) * (wdist T.toContSeq.D y c.1.2.1).toReal) * ‖B c‖ ≤ weightedSup T δ B y :=
  le_ciSup (Finite.bddAbove_range (fun c : LBond T ↦
    Real.exp (-(δ / 2) * (wdist T.toContSeq.D y c.1.2.1).toReal) * ‖B c‖)) c

/-- The weighted supremum is nonnegative. -/
theorem weightedSup_nonneg : 0 ≤ weightedSup T δ B y := by
  unfold weightedSup
  rcases isEmpty_or_nonempty (LBond T) with h | h
  · simp
  · obtain ⟨c⟩ := h
    exact (by positivity : 0 ≤ Real.exp (-(δ / 2) * (wdist T.toContSeq.D y c.1.2.1).toReal) *
      ‖B c‖).trans (exp_mul_norm_le_weightedSup c)

/-- **The weighted supremum is at most the supremum of the values** (Core
`lem:minimiser-function`(ii): "the suppositions on `B̂` hold if `‖B̂‖_∞ ≤ C_d ε̂`"), for a rate
`δ ≥ 0`. -/
theorem weightedSup_le (hδ : 0 ≤ δ) {r : ℝ} (hr : 0 ≤ r) (hB : ∀ c, ‖B c‖ ≤ r) :
    weightedSup T δ B y ≤ r := by
  unfold weightedSup
  rcases isEmpty_or_nonempty (LBond T) with h | h
  · simpa using hr
  · refine ciSup_le fun c ↦ ?_
    have h1 : Real.exp (-(δ / 2) * (wdist T.toContSeq.D y c.1.2.1).toReal) ≤ 1 :=
      Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg (by linarith) ENNReal.toReal_nonneg)
    calc _ ≤ 1 * ‖B c‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
      _ ≤ r := by rw [one_mul]; exact hB c

end WeightedSup

/-! ### The roots of the first form -/

variable [NeZero N] {G : GaugeGroup N} {C : CubeSystem}

/-- **The roots of the first form** at the scale `m` on `X` (Core, the sets `𝔈°` before
`prop:deep-membership`, `def:evaluation-pairs`(i)): the pairs `(W₀, J(W₀))` on the bonds of `X`,
with the trivial gauge field of their base, of the first representatives
`W₀ = zoneE c B = e^{ia₀ℋ(B)}` of the minimisers over the trivial gauge field of a chart `c` of
upstream's (`ZoneChart`) for the minimal sequence `T` of a set `Z ⊇ X` of an order `j` (block
size `M_c`, separation `27`) on the torus of `C`, at a function `B` with values in `𝔤^c` in the
polydisc of the chart, such that at every point `y` of the determining set of `T` whose block
contains a site of `X` the layer has an index of at least `m` and the weighted supremum `Σ_B(y)` is
at most `ϱ⋆`. -/
def zoneRoots (P : PairSpaceParams N C G) (ϱs : ℝ) (m : ℕ) (X : Finset (Site C.size)) :
    Set (PairOn N X × SupportField G X) :=
  {p | ∃ (Z : Set (Tor (ellT C.L C.mT))) (j : ℕ) (hj : j ≤ C.seqDom.k)
    (c : ZoneChart C.seqDom P.setting.pair Z j hj)
    (B : LBond (zoneT C.seqDom P.setting.pair Z j hj) → Mat),
      C.toTorus X ⊆ Z ∧ (∀ b, B b ∈ G.lieC) ∧
      ‖B‖ < P.setting.consts.C_d * cubeEps C.seqDom P.setting.pair ∧
      (∀ q ∈ (zoneT C.seqDom P.setting.pair Z j hj).detSet,
        (∃ x ∈ X, C.emb x ∈ (zoneT C.seqDom P.setting.pair Z j hj).Δy q) →
          m ≤ q.1 ∧ weightedSup _ P.setting.consts.δ B q.2 ≤ ϱs) ∧
      p = (PairOn.ofCurrent (C.spacing 0) P.setting.hG X ((zoneE c B).cast C.size_eq_N0.symm), 1)}

omit [NeZero N] in
/-- The restriction of the trivial gauge field is trivial. -/
theorem SupportField.restrict_extend_one {X Y : Finset (Site C.size)} :
    SupportField.restrict X ((1 : SupportField G Y).extend 1) = 1 := by
  rw [SupportField.extend_one_one]
  rfl

/-- **The roots of the first form restrict to roots on the subsets at the lower scales** (Core, the
proof of `prop:deep-membership`, "Minimisers"): the support contains the subset, the points whose
blocks contain a site of the subset are among those for the set, and the conditions there weaken
at a lower scale; the pair of `W₀` restricts to the pair of `W₀` on the subset. -/
theorem zoneRoots_restrict {P : PairSpaceParams N C G} {ϱs : ℝ} {j m : ℕ}
    {X Y : Finset (Site C.size)} (hXY : X ⊆ Y) {p : PairOn N Y × SupportField G Y} (hjm : j ≤ m)
    (hp : p ∈ zoneRoots P ϱs m Y) :
    (p.1.restrict hXY, SupportField.restrict X (p.2.extend 1)) ∈ zoneRoots P ϱs j X := by
  obtain ⟨Z, i, hi, c, B, hZ, hB, hBn, hdet, rfl⟩ := hp
  refine ⟨Z, i, hi, c, B, (C.toTorus_mono hXY).trans hZ, hB, hBn, fun q hq hqX ↦ ?_, ?_⟩
  · obtain ⟨x, hx, hxq⟩ := hqX
    obtain ⟨hm, hs⟩ := hdet q hq ⟨x, hXY hx, hxq⟩
    exact ⟨hjm.trans hm, hs⟩
  · rw [SupportField.restrict_extend_one]
    rfl

/-! ### The roots of the sets `𝔈°` -/

/-- **The roots of the sets `𝔈°` with the roots of the first form** (Core, the sets `𝔈°` before
`prop:deep-membership`): the roots of the minimisers are the roots of the first form
(`zoneRoots`) and given roots `base` of the second form, closed under the restrictions to the
subsets at the lower scales; the sets `𝔈_{m'}(Y; ρ)` of `prop:chain-membership` are given. -/
def EvaluationRoots.ofZone (P : PairSpaceParams N C G) (ϱs : ℝ)
    (base : (m : ℕ) → (X : Finset (Site C.size)) → Set (PairOn N X × SupportField G X))
    (base_restrict : ∀ {j m : ℕ} {X Y : Finset (Site C.size)} (hXY : X ⊆ Y)
      {p : PairOn N Y × SupportField G Y}, j ≤ m → p ∈ base m Y →
        (p.1.restrict hXY, SupportField.restrict X (p.2.extend 1)) ∈ base j X)
    (chain : (m' : ℕ) → (Y : Finset (Site C.size)) → Set (PairOn N Y × SupportField G Y)) :
    EvaluationRoots C G where
  minimiser m X := zoneRoots P ϱs m X ∪ base m X
  minimiser_restrict hXY _ hjm hp := hp.imp (zoneRoots_restrict hXY hjm) (base_restrict hXY hjm)
  chain := chain

/-- The roots of the first form are roots of `EvaluationRoots.ofZone`. -/
theorem zoneRoots_subset_ofZone {P : PairSpaceParams N C G} {ϱs : ℝ}
    {base : (m : ℕ) → (X : Finset (Site C.size)) → Set (PairOn N X × SupportField G X)}
    {base_restrict : ∀ {j m : ℕ} {X Y : Finset (Site C.size)} (hXY : X ⊆ Y)
      {p : PairOn N Y × SupportField G Y}, j ≤ m → p ∈ base m Y →
        (p.1.restrict hXY, SupportField.restrict X (p.2.extend 1)) ∈ base j X}
    {chain : (m' : ℕ) → (Y : Finset (Site C.size)) → Set (PairOn N Y × SupportField G Y)}
    (m : ℕ) (X : Finset (Site C.size)) :
    zoneRoots P ϱs m X ⊆ (EvaluationRoots.ofZone P ϱs base base_restrict chain).minimiser m X :=
  subset_union_left

end WilsonLoop

end CoreLean
