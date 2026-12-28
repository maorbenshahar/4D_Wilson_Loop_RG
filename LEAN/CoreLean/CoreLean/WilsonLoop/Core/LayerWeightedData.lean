module

public import CoreLean.WilsonLoop.Core.ChainFieldDecay
public import CoreLean.WilsonLoop.Core.ComparisonBounds
public import CoreLean.WilsonLoop.Core.EvaluationRoots
public import CoreLean.WilsonLoop.Core.LayerGain

/-!
# Data bounded layer by layer, in the weighted supremum

The last statement of `lem:layer-representative` of the Core (`Continuum Limit
Drafts/BALABAN_CORE.tex`): the condition `eq:layer-weighted-data` on a function `B` on the bonds of
the layers of a sequence of domains follows from bounds `‖B(c)‖ ≤ β'_l` layer by layer, for numbers
`β'_l` which increase, by at most a factor of two from a layer to the next.

## Main definitions

* `CoreLean.WilsonLoop.DomainSeq.LayerWeightedLE D Y δ b n σ β`: the condition
  `eq:layer-weighted-data` at the points of the determining set whose blocks contain a site of `Y`.

## Main statements

* `CoreLean.WilsonLoop.DomainSeq.rowGrowthLE_iff_weightedSup_le`: the rows of growth `δ/2` with the
  number `β` are those with `Σ_B(y) ≤ β`.
* `CoreLean.WilsonLoop.DomainSeq.le_siteDist_lbondSite`: a bond of the layer `l` is at a weighted
  distance of at least `RM (l - j - 1) - 4 L` from the points of the layer `j`.
* `CoreLean.WilsonLoop.DomainSeq.layerWeightedLE_of_layerwise`: **the last statement of
  `lem:layer-representative`**.

## Implementation notes

* **The first end of a bond.**  A bond of the layer `l` has one of its ends in `Ω_l`, not always the
  first.  So the distance of the first end is `RM (l - j - 1)` only up to the length of the bond,
  which is at most `4 L`.  The constant `2` of the Core is not affected: the condition
  `4 log 2 ≤ δ RM` leaves enough room.
* **The points of the determining set** whose blocks contain a site `x` are the centres
  `SmallFieldBlocks.bc D.toDomSeq x`, whose layer is that of `x`.

## References

* Core, `lem:layer-representative`, `eq:layer-weighted-data`, `eq:weighted-data`,
  `lem:distance`(ii), `eq:layer-condition`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop.DomainSeq

open RetainedVariational Lattices Finset SequenceIndex

variable {N : ℕ} {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R] {D : DomainSeq S e he R}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **The rows of growth `δ/2` are those with a small weighted supremum** (Core,
`eq:weighted-data`): `‖b(c')‖ ≤ β e^{(δ/2) d(y, c'_-)}` for all `c'` if and only if
`Σ_b(y) ≤ β`. -/
theorem rowGrowthLE_iff_weightedSup_le {b : LBond D.toSeqDom → Mat} {δ β : ℝ} (hβ : 0 ≤ β)
    {y : Site S.size} :
    D.RowGrowthLE b (δ / 2) β y ↔ weightedSup D.toSeqDom δ b (S.emb y) ≤ β := by
  have key (c : LBond D.toSeqDom) :
      ‖b c‖ ≤ β * Real.exp (δ / 2 *
          D.siteDist y ((S.cells c.scale c.2.1).centre (D.lbondSite c))) ↔
        Real.exp (-(δ / 2) * (wdist D.toSeqDom.toContSeq.D (S.emb y) c.1.2.1).toReal) * ‖b c‖ ≤
          β := by
    rw [siteDist_eq_toReal_wdist, D.emb_centre_lbondSite, neg_mul, Real.exp_neg,
      inv_mul_le_iff₀ (Real.exp_pos _), mul_comm β]
  exact ⟨fun h ↦ Real.iSup_le (fun c ↦ (key c).1 (h c)) hβ,
    fun h c ↦ (key c).2 ((exp_mul_norm_le_weightedSup c).trans h)⟩

/-- **The distance of the bonds of the coarser layers** (Core, `lem:distance`(ii)): the first end of
a bond of the layer `l` is at a weighted distance of at least `RM (l - j - 1) - 4 L` from the
centre of the block of a site of the layer `j`.  One of its ends lies in `Ω_l`, and the bond is not
longer than `4 L`. -/
theorem le_siteDist_lbondSite (hRM : 2 * S.L ≤ R * S.L ^ e) (x : Site S.size)
    (c : LBond D.toSeqDom) :
    ((R * S.L ^ e : ℕ) : ℝ) * ((c.scale : ℝ) - D.toDomSeq.sc x - 1) - 4 * S.L ≤
      D.siteDist (SmallFieldBlocks.bc D.toDomSeq x)
        ((S.cells c.scale c.2.1).centre (D.lbondSite c)) := by
  obtain ⟨hc, hc₁, hc₂⟩ := (D.mem_layerBonds).1 (D.mem_layerBonds_lbondSite c)
  have hL : (0 : ℝ) ≤ S.L := Nat.cast_nonneg _
  have hx := D.bc_notMem_Ω_sc_succ x
  rcases hc with hc | hc
  · linarith [(PathsMeet.of_mem (x := SmallFieldBlocks.bc D.toDomSeq x) hc).le_siteDist hx]
  · have h₁ := (PathsMeet.of_mem (x := SmallFieldBlocks.bc D.toDomSeq x) hc).le_siteDist hx
    have h₂ := D.siteDist_triangle (SmallFieldBlocks.bc D.toDomSeq x)
      ((S.cells c.scale c.2.1).centre (D.lbondSite c))
      ((S.cells c.scale c.2.1).centre (D.lbondSite c + unit _ c.1.2.2))
    have hsc : D.toDomSeq.sc ((S.cells c.scale c.2.1).centre (D.lbondSite c + unit _ c.1.2.2)) =
        c.scale :=
      le_antisymm (not_lt.1 fun h ↦ hc₂ (D.mem_toDomSeq_Ω.1 ((D.toDomSeq.mem_iff _ _).2 h)))
        ((D.toDomSeq.mem_iff _ _).1 (D.mem_toDomSeq_Ω.2 hc))
    have h₃ := D.siteDist_le_of_dinf_le (c := 1) (by omega)
      (x := (S.cells c.scale c.2.1).centre (D.lbondSite c + unit _ c.1.2.2))
      (y := (S.cells c.scale c.2.1).centre (D.lbondSite c)) (by
        rw [hsc, one_mul, Blocks.dinf_comm]
        exact (S.cells c.scale c.2.1).dinf_centre_add_unit_le _ _)
    rw [siteDist_comm] at h₃
    push_cast at h₃
    linarith

/-- Numbers which increase, by at most a factor of two from one to the next, are nonnegative. -/
private theorem nonneg_of_le_two_pow_mul {β' : ℕ → ℝ} (hmono : Monotone β')
    (htwo : ∀ l l', l ≤ l' → β' l' ≤ 2 ^ (l' - l) * β' l) (l : ℕ) : 0 ≤ β' l := by
  have h₁ := hmono (Nat.le_succ l)
  have h₂ := htwo l (l + 1) (Nat.le_succ l)
  rw [Nat.add_sub_cancel_left, pow_one] at h₂
  linarith

/-- **Rows bounded layer by layer** (Core, the last statement of `lem:layer-representative`, the
first step of its proof): let `‖b(c)‖ ≤ β'_l` on the bonds of each layer `l`, with numbers which
increase and with `β'_{l'} ≤ 2^{l' - l} β'_l` for `l ≤ l'`.  Then, seen from the centre of the block
of a site of the layer `j`, the rows have the growth `δ/2` with the number `2 β'_j`: a bond of the
layer `j + 1 + q`, `q ≥ 1`, is at a distance of at least `q RM / 2`, over which the weight absorbs
the factor `2^q`. -/
theorem rowGrowthLE_of_layerwise {δ : ℝ} (hδ : 0 ≤ δ) (hRM : 8 * S.L ≤ R * S.L ^ e)
    (hlog : 4 * Real.log 2 ≤ δ * ((R * S.L ^ e : ℕ) : ℝ)) {b : LBond D.toSeqDom → Mat} {β' : ℕ → ℝ}
    (hb : ∀ c, ‖b c‖ ≤ β' c.scale) (hmono : Monotone β')
    (htwo : ∀ l l', l ≤ l' → β' l' ≤ 2 ^ (l' - l) * β' l) (x : Site S.size) :
    D.RowGrowthLE b (δ / 2) (2 * β' (D.toDomSeq.sc x)) (SmallFieldBlocks.bc D.toDomSeq x) :=
      fun c ↦ by
  set j := D.toDomSeq.sc x with hj
  set d := D.siteDist (SmallFieldBlocks.bc D.toDomSeq x)
    ((S.cells c.scale c.2.1).centre (D.lbondSite c)) with hd
  have hβ : 0 ≤ β' j := nonneg_of_le_two_pow_mul hmono htwo j
  have hexp : 1 ≤ Real.exp (δ / 2 * d) :=
    Real.one_le_exp (mul_nonneg (by linarith) (D.siteDist_nonneg _ _))
  refine (hb c).trans ?_
  obtain hle | hlt := le_or_gt c.scale (j + 1)
  · refine le_trans ?_ (le_mul_of_one_le_right (by positivity) hexp)
    calc β' c.scale ≤ β' (j + 1) := hmono hle
      _ ≤ 2 ^ (j + 1 - j) * β' j := htwo _ _ (Nat.le_succ j)
      _ = 2 * β' j := by rw [Nat.add_sub_cancel_left, pow_one]
  · obtain ⟨q, hq⟩ := Nat.exists_eq_add_of_lt hlt
    have hdist := D.le_siteDist_lbondSite (by omega) x c
    rw [← hj, ← hd, hq] at hdist
    have hRM' : 8 * (S.L : ℝ) ≤ ((R * S.L ^ e : ℕ) : ℝ) := by exact_mod_cast hRM
    set P := ((R * S.L ^ e : ℕ) : ℝ)
    have hP : 0 ≤ P := Nat.cast_nonneg _
    have hq₀ : (0 : ℝ) ≤ q := Nat.cast_nonneg _
    have hd' : P / 2 * (q + 1) ≤ d := by
      push_cast at hdist
      nlinarith [mul_nonneg hP hq₀]
    have hpow : (2 : ℝ) ^ (q + 1) ≤ Real.exp (δ / 2 * d) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos two_pos, Real.exp_le_exp, mul_comm]
      push_cast
      calc ((q : ℝ) + 1) * Real.log 2 ≤ (q + 1) * (δ * P / 4) := by gcongr; linarith
        _ = δ / 2 * (P / 2 * (q + 1)) := by ring
        _ ≤ δ / 2 * d := by gcongr
    calc β' c.scale ≤ 2 ^ (c.scale - j) * β' j := htwo _ _ (by omega)
      _ = 2 * β' j * 2 ^ (q + 1) := by
        rw [show c.scale - j = q + 1 + 1 by omega, pow_succ]
        ring
      _ ≤ _ := by gcongr

variable (D) in
/-- **The condition `eq:layer-weighted-data`** (Core, `lem:layer-representative`) on a function `b`
on the bonds of the layers of `D`, with the numbers `σ` and `β_0, …, β_n`: at every point `y` of the
determining set whose block contains a site of `Y`, with the index `j` of its layer,
`Σ_b(y) ≤ σ`, and `L^{-(j - i)} Σ_b(y) ≤ β_i` for `i ≤ min {n, j}`.  These points are the centres of
the blocks of the sites of `Y`. -/
def LayerWeightedLE (Y : Finset (Site S.size)) (δ : ℝ) (b : LBond D.toSeqDom → Mat) (n : ℕ)
    (σ : ℝ) (β : ℕ → ℝ) : Prop :=
  ∀ x ∈ Y, weightedSup D.toSeqDom δ b (S.emb (SmallFieldBlocks.bc D.toDomSeq x)) ≤ σ ∧
    ∀ i ≤ min n (D.toDomSeq.sc x), ((S.L : ℝ) ^ (D.toDomSeq.sc x - i))⁻¹ *
      weightedSup D.toSeqDom δ b (S.emb (SmallFieldBlocks.bc D.toDomSeq x)) ≤ β i

/-- **The last statement of `lem:layer-representative`** (Core, `eq:layer-weighted-data`): if
`‖b‖_∞ ≤ r` and `‖b(c)‖ ≤ β'_l` on the bonds `c` of each layer `l`, with numbers
`β'_0 ≤ β'_1 ≤ …` such that `β'_{l'} ≤ 2^{l' - l} β'_l` for `l ≤ l'`, then `eq:layer-weighted-data`
holds with `σ = r` and `β_i = 2 β'_i`.  In the Core `r = C_d ε̂`, and the conditions on `RM` follow
from `eq:layer-condition`. -/
theorem layerWeightedLE_of_layerwise {δ : ℝ} (hδ : 0 ≤ δ) (hRM : 8 * S.L ≤ R * S.L ^ e)
    (hlog : 4 * Real.log 2 ≤ δ * ((R * S.L ^ e : ℕ) : ℝ)) {b : LBond D.toSeqDom → Mat} {β' : ℕ → ℝ}
    (hb : ∀ c, ‖b c‖ ≤ β' c.scale) (hmono : Monotone β')
    (htwo : ∀ l l', l ≤ l' → β' l' ≤ 2 ^ (l' - l) * β' l) {r : ℝ} (hr : ‖b‖ ≤ r)
    (Y : Finset (Site S.size)) (n : ℕ) : D.LayerWeightedLE Y δ b n r fun i ↦ 2 * β' i := by
  intro x _
  have hr₀ := (norm_nonneg b).trans hr
  have h := rowGrowthLE_of_layerwise hδ hRM hlog hb hmono htwo x
  refine ⟨weightedSup_le hδ hr₀ fun c ↦ (norm_le_pi_norm b c).trans hr, fun i hi ↦ ?_⟩
  have hij := (le_min_iff.1 hi).2
  have hL : (2 : ℝ) ≤ S.L := by exact_mod_cast (by norm_num : 2 ≤ 3).trans S.three_le_L
  have hβ := nonneg_of_le_two_pow_mul hmono htwo
  rw [inv_mul_le_iff₀ (by positivity)]
  calc _ ≤ 2 * β' (D.toDomSeq.sc x) :=
        (rowGrowthLE_iff_weightedSup_le (mul_nonneg zero_le_two (hβ _))).1 h
    _ ≤ 2 * ((S.L : ℝ) ^ (D.toDomSeq.sc x - i) * β' i) := by
        have := hβ i
        refine mul_le_mul_of_nonneg_left ((htwo _ _ hij).trans ?_) zero_le_two
        gcongr
    _ = _ := by ring

end CoreLean.WilsonLoop.DomainSeq
