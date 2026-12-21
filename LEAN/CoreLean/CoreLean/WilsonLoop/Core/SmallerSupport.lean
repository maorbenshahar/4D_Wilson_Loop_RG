import CoreLean.AxialStraight
import CoreLean.LocalisedBackgroundArith
import CoreLean.MovedTransports
import CoreLean.RetainedAxialStraight
import CoreLean.WilsonLoop.Core.BoundaryField
import CoreLean.WilsonLoop.Core.ConstraintLocality
import CoreLean.WilsonLoop.Core.FieldAverageLocality
import CoreLean.WilsonLoop.Core.LocalDeviationTest
import CoreLean.WilsonLoop.Core.MeanTransport
import CoreLean.WilsonLoop.Core.MinimiserSetting
import CoreLean.WilsonLoop.Core.MovedAverageDeviation
import CoreLean.WilsonLoop.Core.SequenceSiteDistance
import CoreLean.WilsonLoop.Core.SiteNeighbourhood
import CoreLean.WilsonLoop.Core.StepBackground
import CoreLean.WilsonLoop.Lattice.RootedForest

/-!
# The new background on a smaller support — `lem:localised-background`

The Core (`Continuum Limit Drafts/BALABAN_CORE.tex`, `lem:localised-background`) compares the
minimal configuration `U_{n+1}` of the new sequence of a step, on a support `W`, with the minimal
configuration `U_Y` of a second sequence `{Ω'_i}` on a smaller support `Y ⊆ W ∩ Ω_n`, whose data
are formed from the fields `V_{n+1}` and `V_n`: away from the complement of `Y` the two
configurations differ by a gauge transformation and a move which decay exponentially in the
weighted distance from the bonds `S` of the layers of `{Ω'_i}` near the complement of `Y`, and so
do their averages `M^n`.  The Core uses the lemma with `Y = 𝖸` and the localised sequence (the
proof of `prop:boundary-change`(i)) and with `Y = □'^{∼4}` (the proof of `lem:old-tests`(iii)).

This file states the setting and the parts (i)–(iii) of the lemma for a general second sequence
and support, and proves (iii) from (i), (ii) and `prop:relative-average-order`(vi).

## Main definitions

* `CoreLean.WilsonLoop.DomainSeq.collarBonds`: the set `S` of the lemma, the bonds of the layers of
  a sequence with an end within a distance of the complement of a set.
* `CoreLean.WilsonLoop.DomainSeq.CollarDistGE`: `d'(y, S) ≥ d` in the weighted distance of the
  sequence.
* `CoreLean.WilsonLoop.DomainSeq.IsDeep`: the points at which (ii) and (iii) hold.
* `CoreLean.WilsonLoop.DomainSeq.EqOnLayer`: two fields of `T^{(j)}` agree at the bonds of the
  layer `j` with both ends in `W` (`Data.eqOnLayers_iff`, `mem_fieldsWithData_iff`).
* `CoreLean.WilsonLoop.LocalisedBackgroundConstants`: the numbers `a_∘`, `C_c`, `C_s`, `C_gm`,
  `C'_3`, `δ₂` of the lemma, with `K₃ = 2 C_gm + C'_3` and `ρ(d) = 4 C_c C_s p e^{-δ₂ d/2}`.
* `CoreLean.WilsonLoop.MinimiserConstants.IsLocalisedBackgroundSetting`: the hypotheses of the
  lemma on the two sequences, their supports, the data and the fields `V_{n+1}`, `V_n`.
* `CoreLean.WilsonLoop.MinimiserConstants.IsLocalisedBackgroundConstants`: the lemma holds at
  the numbers: (i) with (ii) (`LocalisedComparison`) and `prop:relative-average-order`(vi) in the
  setting (`MovedAverageLe`).

## Main statements

* `MinimiserConstants.IsLocalisedBackgroundConstants.bondDeviation_fieldAverage_le`:
  `lem:localised-background`(iii), `eq:localised-background`, proved from (i), (ii) and
  `prop:relative-average-order`(vi) as in the Core.
* `CoreLean.WilsonLoop.MinimiserConstants.IsMinimalOrbit.exists_movedAverageLe`:
  `prop:relative-average-order`(vi) in the setting, from the proposition for `fieldAverage`
  (`exists_bondDeviation_fieldAverage_move_le`) and the regularity of `U_{n+1}`.
* `CoreLean.WilsonLoop.MinimiserConstants.IsMinimalOrbit.exists_isLocalisedBackgroundConstants`:
  there are numbers of the lemma for every block size `M_c` beyond a bound, from
  `exists_localisedComparison` (`sorry`: `prop:comparison`(ii), (iii), `cor:axial-straight`,
  `lem:gauged-bound`) and `exists_movedAverageLe`.

## Implementation notes

* **Units.**  Distances between sites are in the units of the fine lattice (`a₀` is one site,
  `a_j` is `L^j` sites); the spacings of the bounds are `Scales.spacing` (`a_k = 1`).
* **The numbers.**  The Core's numbers `a_∘` (`eq:a-star`), `C_c`, `C_s`, `C_gm`, `C'_3` are
  those of results which are not formalised as numbers; they are carried by
  `LocalisedBackgroundConstants` and claimed to exist
  (`exists_isLocalisedBackgroundConstants`), in the style of `IsOldTestsConstants`.
* **The rate `δ₂`** is that of `thm:background-field`, the rate of `lem:old-tests`.  The lemma
  holds at every smaller rate (`IsLocalisedBackgroundConstants.withδ₂`), so that a caller which
  has the rate of `lem:old-tests` takes the smaller of the two for both.
* **The data of `U_Y`** are `mixedData`, without the factor of the mean transport of the Core's
  statement on the bonds of the layer `n` with exactly one end in `Ω_{n+1}`.  Under the second
  property of the lemma these bonds lie in `S`, where the factor changes the function `B` of (i)
  but not its bound; the factor matters in (iv), which this file does not state.
* **Part (i)** is stated without the function `B` and the bound `eq:comparison` of
  `prop:comparison`, which are not formalised: `LocalisedComparison` records the representation
  `U_Y = (e^{ia₀𝓗'}U_{n+1})^w` and the bounds (ii) which the Core derives from them.
* **The fields `V_{n+1}`, `V_n`** are any fields which agree with the data of the new sequence on
  the bonds of its layers `n + 1` and `n` with ends in `W`: for the Core's data they are the data
  themselves, and for the data of `def:boundary-field` the averages `M^{n+1}(𝐔)`, `M^n(𝐔)` of a
  field with the data.
* **The transport rule** of the axial gauge of the two minimal configurations is a parameter `𝔱`
  of the statements, so that they apply to the rule of the tests of a history.  Parts (i), (ii)
  and (iii) take the hypothesis that `𝔱` is the rule `m` of the mean transports
  (`TransportRule.mean`), the rule of the Core in the section of the step: the bound of the gauge
  transformation `w` in (ii) is `lem:gauged-bound`, a statement on the rule `m`, and a
  `TransportRule` need not be continuous in the field.  `prop:relative-average-order`(vi) in the
  setting (`MovedAverageLe`) does not read the gauge and holds for every rule.

## References

* Core, `lem:localised-background`, `eq:localised-field`, `eq:localised-background`,
  `prop:comparison`, `lem:two-minimisers`, `lem:gauged-bound`, `prop:relative-average-order`(vi),
  `def:distance`, `def:support`, `def:axial-gauge`.
-/

open scoped Matrix.Norms.L2Operator ENNReal

open Finset

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-! ### The deviation of a gauge transform -/

section Deviation

variable {G : GaugeGroup N}

/-- **The deviation of a gauge transform from the field** (Core, the proof of
`lem:localised-background`(iii): "the three matrices being unitary"): at a bond `b`,
`‖u(b₋) V(b) u(b₊)⁻¹ V(b)⁻¹ - 1‖ ≤ ‖u(b₋) - 1‖ + ‖u(b₊) - 1‖`.

It belongs with `bondDeviation_gauge` in `Core/DeviationTest.lean`; it is stated here because that
file is imported by most of the tree. -/
theorem bondDeviation_gauge_self_le {m : ℕ} (V : GField G m) (u : Site m → G.carrier)
    (b : Fin 4 × Site m) :
    bondDeviation (V.gauge u) V b ≤ ENNReal.ofReal
      (‖((u b.2 : GLN) : Mat) - 1‖ + ‖((u (b.2 + unit m b.1) : GLN) : Mat) - 1‖) := by
  rw [bondDeviation_le_ofReal_iff (add_nonneg (norm_nonneg _) (norm_nonneg _))]
  have hV : LatticePaths.IsU (V b.1 b.2 : GLN) := G.unitary _ (Subtype.prop _)
  have hu : LatticePaths.IsU (u b.2 : GLN) := G.unitary _ (Subtype.prop _)
  have hu' : LatticePaths.IsU (u (b.2 + unit m b.1) : GLN) := G.unitary _ (Subtype.prop _)
  have e : V.gauge u b.1 b.2 * (V b.1 b.2)⁻¹ =
      u b.2 * (V b.1 b.2 * (u (b.2 + unit m b.1))⁻¹ * (V b.1 b.2)⁻¹) := by
    change u b.2 * V b.1 b.2 * (u (b.2 + unit m b.1))⁻¹ * (V b.1 b.2)⁻¹ = _
    simp only [mul_assoc]
  rw [e, Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv, Subgroup.coe_inv]
  refine (LatticePaths.norm_mul_sub_one_le hu).trans (add_le_add le_rfl (le_of_eq ?_))
  rw [LatticePaths.norm_conj_sub_one' hV, LatticePaths.norm_inv_sub_one' hu']

end Deviation

/-! ### Cells and blocks -/

/-- The centre of the cell of scale `0` of a site is the site (`Scales.centre_cubeOf_zero`), for a
scale which is zero. -/
theorem Scales.centre_cubeOf_cells_of_eq_zero (S : Scales) {m : ℕ} (hm : m ≤ S.k) (h : m = 0)
    (x : Site S.size) : (S.cells m hm).centre ((S.cells m hm).cubeOf x) = x := by
  subst h
  exact Scales.centre_cubeOf_zero x

namespace DomainSeq

open Blocks

variable {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} (D : DomainSeq S e he R)

/-- **The centre of the block of a site**, upstream's `SmallFieldBlocks.bc`, is the centre of its
cell of the scale `j(x)`. -/
theorem bc_toDomSeq (x : Site S.size) :
    SmallFieldBlocks.bc D.toDomSeq x =
      (S.cells (D.toDomSeq.sc x) (D.toDomSeq.sc_le x)).centre
        ((S.cells (D.toDomSeq.sc x) (D.toDomSeq.sc_le x)).cubeOf x) :=
  (S.centre_cubeOf_cells _ (D.toDomSeq.sc_le x) x).symm

/-- **The centre of a cell of a scale `n ≤ j(x)` of a site lies in the block of the site**: it has
the same block centre. -/
theorem bc_centre_cubeOf {n : ℕ} {x : Site S.size} (h : n ≤ D.toDomSeq.sc x) :
    SmallFieldBlocks.bc D.toDomSeq ((S.cells n (h.trans (D.toDomSeq.sc_le x))).centre
        ((S.cells n (h.trans (D.toDomSeq.sc_le x))).cubeOf x)) =
      SmallFieldBlocks.bc D.toDomSeq x := by
  have hk := D.toDomSeq.sc_le x
  rw [SmallFieldBlocks.bc, SmallFieldBlocks.bc, D.sc_centre_cubeOf h]
  change cen S.L _ _ = cen S.L _ x
  rw [← S.centre_cubeOf_cells _ hk, ← S.centre_cubeOf_cells _ hk,
    Scales.cubeOf_centre_cubeOf (h.trans hk) hk h]

/-! ### Fields which agree on a layer -/

section EqOnLayer

variable {G : GaugeGroup N}

/-- **Two fields of `T^{(j)}` agree at the bonds of the layer `j` with both ends in `W`** (Core,
`def:regular-fields`(ii), `def:support`(ii)): the bonds at which the constraints `𝔙_W` read the
datum of the layer `j`.  `Data.EqOnLayers` is the agreement on every layer
(`Data.eqOnLayers_iff`). -/
def EqOnLayer (W : Finset (Site S.size)) (j : ℕ) (hj : j ≤ S.k) (A B : GField G (S.cellNum j)) :
    Prop :=
  ∀ b ∈ D.layerBonds j hj, (S.cells j hj).centre b.2 ∈ W →
    (S.cells j hj).centre (b.2 + unit _ b.1) ∈ W → A b.1 b.2 = B b.1 b.2

variable {D} {W : Finset (Site S.size)} {j : ℕ} {hj : j ≤ S.k} {A B C : GField G (S.cellNum j)}

theorem EqOnLayer.symm (h : D.EqOnLayer W j hj A B) : D.EqOnLayer W j hj B A :=
  fun b hb h₁ h₂ ↦ (h b hb h₁ h₂).symm

theorem EqOnLayer.trans (h : D.EqOnLayer W j hj A B) (h' : D.EqOnLayer W j hj B C) :
    D.EqOnLayer W j hj A C :=
  fun b hb h₁ h₂ ↦ (h b hb h₁ h₂).trans (h' b hb h₁ h₂)

end EqOnLayer

/-! ### The bonds near the complement of the support -/

variable (Y : Finset (Site S.size)) (r : ℕ)

/-- **The set `S` of `lem:localised-background`** on the layer `j` (Core): the bonds of the layer
`j` of the sequence with an end within the `ℓ^∞`-distance `r` of the complement of `Y` (in the
units of the fine lattice). -/
def collarBonds (j : ℕ) (hj : j ≤ S.k) : Finset (Fin 4 × Site (S.cellNum j)) :=
  D.layerBonds j hj ∩ S.bondsMeeting j hj (siteNbhd Yᶜ r)

variable {D Y r} in
@[simp]
theorem mem_collarBonds {j : ℕ} {hj : j ≤ S.k} {b : Fin 4 × Site (S.cellNum j)} :
    b ∈ D.collarBonds Y r j hj ↔
      b ∈ D.layerBonds j hj ∧ b ∈ S.bondsMeeting j hj (siteNbhd Yᶜ r) :=
  mem_inter

variable [NeZero R]

/-- **`d'(y, S) ≥ d`** (Core, `lem:localised-background`(ii), (iii)): the weighted distance of the
sequence (`DomainSeq.siteDist`, `def:distance`) from the site `y` to the bonds of the set `S`
(`collarBonds`) is at least `d`.  As in `prop:comparison`(ii) (after `eq:comparison`),
"`d'(y, S)` is the least weighted distance from `y` to an end of a bond of `S`"; the ends of a
bond of the layer `j` are the centres of its two cells of the scale `j`. -/
def CollarDistGE (d : ℝ) (y : Site S.size) : Prop :=
  ∀ j (hj : j ≤ S.k), ∀ b ∈ D.collarBonds Y r j hj, ∀ z ∈ bondEnds b,
    d ≤ D.siteDist y ((S.cells j hj).centre z)

variable {D Y r}

theorem CollarDistGE.mono {d d' : ℝ} {y : Site S.size} (h : D.CollarDistGE Y r d y)
    (hd : d' ≤ d) : D.CollarDistGE Y r d' y :=
  fun j hj b hb z hz ↦ hd.trans (h j hj b hb z hz)

/-- The weighted distance is nonnegative: `d'(y, S) ≥ 0`. -/
theorem collarDistGE_zero (y : Site S.size) : D.CollarDistGE Y r 0 y :=
  fun _ _ _ _ _ _ ↦ D.siteDist_nonneg _ _

/-- `d'(y, S) ≥ d` implies `d'(y, S) ≥ max d 0`. -/
theorem CollarDistGE.max_zero {d : ℝ} {y : Site S.size} (h : D.CollarDistGE Y r d y) :
    D.CollarDistGE Y r (max d 0) y :=
  fun j hj b hb z hz ↦ max_le (h j hj b hb z hz) (D.siteDist_nonneg _ _)

variable (D Y r) in
/-- **The points of `lem:localised-background`(ii)** (Core): the points `x` of `Y` in a block of
the sequence which is the cell of a point `y` of its layers `n` and `n + 1` (`n ≤ j(x)`, `y` the
centre `SmallFieldBlocks.bc` of the block of `x`) with `d'(y, S) ≥ d`, where `S` is the set of
the bonds of the layers with an end within the distance `r` of the complement of `Y`
(`DomainSeq.collarBonds`). -/
structure IsDeep (n : ℕ) (d : ℝ) (x : Site S.size) : Prop where
  /-- The point lies in `Y`. -/
  mem : x ∈ Y
  /-- The block of the point is a cell of a scale `≥ n`. -/
  le_sc : n ≤ D.toDomSeq.sc x
  /-- The centre `y` of the block of the point has `d'(y, S) ≥ d`. -/
  collarDistGE : D.CollarDistGE Y r d (SmallFieldBlocks.bc D.toDomSeq x)

theorem IsDeep.mono {n : ℕ} {d d' : ℝ} {x : Site S.size} (h : D.IsDeep Y r n d x)
    (hd : d' ≤ d) : D.IsDeep Y r n d' x :=
  ⟨h.mem, h.le_sc, h.collarDistGE.mono hd⟩

/-- A point with `d'(y, S) ≥ d` has `d'(y, S) ≥ max d 0`: the weighted distance is nonnegative. -/
theorem IsDeep.max_zero {n : ℕ} {d : ℝ} {x : Site S.size} (h : D.IsDeep Y r n d x) :
    D.IsDeep Y r n (max d 0) x :=
  ⟨h.mem, h.le_sc, h.collarDistGE.max_zero⟩

/-- **The points of the cell of scale `n` of a point of (ii) are points of (ii)**, if
`Ω₁ ⊆ Y`: the cell lies in the block of the point, a cell of a scale `≥ n`, and for `n ≥ 1` in
`Ω₁ ⊆ Y`. -/
theorem IsDeep.of_cubeOf_eq {n : ℕ} (hn : n ≤ S.k) (hY : D.Ω 1 ⊆ Y) {d : ℝ}
    {z : Site (S.cellNum n)} (h : D.IsDeep Y r n d ((S.cells n hn).centre z)) {x : Site S.size}
    (hx : (S.cells n hn).cubeOf x = z) : D.IsDeep Y r n d x := by
  subst hx
  have hxΩ : x ∈ D.Ω n := by
    have h₁ := (D.toDomSeq.mem_iff _ _).2 h.le_sc
    rw [Scales.centre_cubeOf_cells] at h₁
    exact (D.toDomSeq.cells n hn x).2 h₁
  have hsc : n ≤ D.toDomSeq.sc x := (D.toDomSeq.mem_iff _ _).1 hxΩ
  refine ⟨?_, hsc, D.bc_centre_cubeOf hsc ▸ h.collarDistGE⟩
  rcases Nat.eq_zero_or_pos n with h0 | h0
  · exact S.centre_cubeOf_cells_of_eq_zero hn h0 x ▸ h.mem
  · exact hY (D.Ω_anti h0 hxΩ)

end DomainSeq

section EqOnLayers

variable {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} {S : Scales} {e : ℕ}
  {he : e ≤ S.mT} {R : ℕ} {hr : G.IsLogRadius r} {D : DomainSeq S e he R}
  {W : Finset (Site S.size)}

omit [CompactSpace G.carrier] in
/-- Data agree at the bonds of the layers in `W` iff they agree on every layer. -/
theorem Data.eqOnLayers_iff {V V' : Data G S} :
    V.EqOnLayers D W V' ↔ ∀ j (hj : j ≤ S.k), D.EqOnLayer W j hj (V j) (V' j) :=
  ⟨fun h ↦ h.layer, fun h ↦ ⟨h⟩⟩

/-- **The fields with the data `V`** (`fieldsWithData`, the set `𝔙_W(V)`) are those whose
averages agree with the data on every layer. -/
theorem mem_fieldsWithData_iff {V : Data G S} {U : SupportField G W} :
    U ∈ fieldsWithData hr D W V ↔ ∀ j (hj : j ≤ S.k),
      D.EqOnLayer W j hj (fieldAverage S hr j hj (U.extend V.background)) (V j) :=
  Iff.rfl

end EqOnLayers

/-! ### The numbers of the lemma -/

/-- **The numbers of `lem:localised-background`** (Core): the threshold `a_∘` of
`lem:two-minimisers` (`eq:a-star`), the numbers `C_c` (`eq:comparison`, `C_c = 8 B₆ c₁(½, δ₂)`),
`C_s` (`cor:axial-straight`), `C_gm` (`lem:gauged-bound`), `C'_3`
(`prop:relative-average-order`) and the rate `δ₂` of `thm:background-field`.  Parts (i), (ii)
(`MinimiserConstants.LocalisedComparison`) read all of them but `C'_3`, which enters in (iii)
through `K₃`. -/
structure LocalisedBackgroundConstants where
  /-- The threshold `a_∘` of `lem:two-minimisers`. -/
  aCirc : ℝ
  /-- The number `C_c` of `eq:comparison`. -/
  Cc : ℝ
  /-- The number `C_s` of `cor:axial-straight`. -/
  Cs : ℝ
  /-- The number `C_gm` of `lem:gauged-bound`. -/
  Cgm : ℝ
  /-- The number `C'_3` of `prop:relative-average-order`. -/
  C₃' : ℝ
  /-- The rate `δ₂` of `thm:background-field`. -/
  δ₂ : ℝ
  aCirc_pos : 0 < aCirc
  Cc_nonneg : 0 ≤ Cc
  Cs_nonneg : 0 ≤ Cs
  Cgm_nonneg : 0 ≤ Cgm
  C₃'_nonneg : 0 ≤ C₃'
  δ₂_pos : 0 < δ₂

namespace LocalisedBackgroundConstants

variable (Q : LocalisedBackgroundConstants)

/-- **The number `K₃ = 2 C_gm + C'_3`** of `eq:localised-background`. -/
def K₃ : ℝ := 2 * Q.Cgm + Q.C₃'

theorem K₃_nonneg : 0 ≤ Q.K₃ :=
  add_nonneg (mul_nonneg zero_le_two Q.Cgm_nonneg) Q.C₃'_nonneg

/-- **The bound `ρ(d) = 4 C_c C_s p e^{-δ₂ d/2}`** of `eq:localised-field` (Core,
`lem:localised-background`(ii), with `p = B₃ ε'`; (v), with the bound `p ≤ B₃ ε'` of the
plaquettes near `S`). -/
def ρ (p d : ℝ) : ℝ := 4 * Q.Cc * Q.Cs * p * Real.exp (-(Q.δ₂ / 2 * d))

theorem four_mul_Cc_mul_Cs_nonneg : 0 ≤ 4 * Q.Cc * Q.Cs :=
  mul_nonneg (mul_nonneg zero_le_four Q.Cc_nonneg) Q.Cs_nonneg

theorem ρ_nonneg {p : ℝ} (hp : 0 ≤ p) (d : ℝ) : 0 ≤ Q.ρ p d :=
  mul_nonneg (mul_nonneg Q.four_mul_Cc_mul_Cs_nonneg hp) (Real.exp_pos _).le

/-- The bound `ρ(d)` decreases in the distance `d`. -/
theorem ρ_anti {p d d' : ℝ} (hp : 0 ≤ p) (hd : d' ≤ d) : Q.ρ p d ≤ Q.ρ p d' :=
  mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left hd
    (div_pos Q.δ₂_pos two_pos).le))) (mul_nonneg Q.four_mul_Cc_mul_Cs_nonneg hp)

/-- The bound `ρ(d)` increases in `p`. -/
theorem ρ_mono_left {p p' : ℝ} (hp : p ≤ p') (d : ℝ) : Q.ρ p d ≤ Q.ρ p' d :=
  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp Q.four_mul_Cc_mul_Cs_nonneg)
    (Real.exp_pos _).le

variable {Q} in
/-- The bound `ρ(d)` at a distance `d ≥ 0` increases with the numbers `C_c`, `C_s` and decreases
with the rate `δ₂`. -/
theorem ρ_le_ρ_of_le {Q' : LocalisedBackgroundConstants} (hCc : Q.Cc ≤ Q'.Cc)
    (hCs : Q.Cs ≤ Q'.Cs) (hδ : Q'.δ₂ ≤ Q.δ₂) {p d : ℝ} (hp : 0 ≤ p) (hd : 0 ≤ d) :
    Q.ρ p d ≤ Q'.ρ p d :=
  mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left hCc zero_le_four)
      hCs Q.Cs_nonneg (mul_nonneg zero_le_four Q'.Cc_nonneg)) hp)
    (Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right (by linarith) hd)))
    (Real.exp_pos _).le (mul_nonneg Q'.four_mul_Cc_mul_Cs_nonneg hp)

/-- The numbers with the rate `δ`. -/
def withδ₂ (δ : ℝ) (hδ : 0 < δ) : LocalisedBackgroundConstants :=
  { Q with δ₂ := δ, δ₂_pos := hδ }

@[simp]
theorem withδ₂_ρ_zero (δ : ℝ) (hδ : 0 < δ) (p : ℝ) : (Q.withδ₂ δ hδ).ρ p 0 = Q.ρ p 0 := by
  simp [ρ, withδ₂]

end LocalisedBackgroundConstants

/-! ### The setting of the lemma -/

/-- **The left side of the first bound of `eq:localised-field`** (Core,
`lem:localised-background`(ii)) at a point `x`, for components of the three terms:
`a ‖𝓗(x)‖ + a² ‖(∇_U 𝓗)(x)‖ + a'³ ‖(D^*_U D_U 𝓗)(x)‖`, for the spacings `a = a_n` and `a' = a_j`
of the lemma.  The norms of the Core are the suprema over the components (`def:norms`). -/
def localisedFieldSize {G : GaugeGroup N} {S : Scales} (U : GField G S.size)
    (H : Form1 N S.size) (a a' : ℝ) (x : Site S.size) (μ ν μ' μ'' : Fin 4) : ℝ :=
  a * ‖H μ x‖ + a ^ 2 * ‖Dfw (S.spacing 0 : ℂ) U.toConfig ν (H μ') x‖ +
    a' ^ 3 * ‖Ds2 (S.spacing 0 : ℂ) U.toConfig (D1 (S.spacing 0 : ℂ) U.toConfig H) μ'' x‖

/-- The first term of `localisedFieldSize` is at most the whole. -/
theorem mul_norm_le_localisedFieldSize {G : GaugeGroup N} {S : Scales} (U : GField G S.size)
    (H : Form1 N S.size) {a a' : ℝ} (ha' : 0 ≤ a') (x : Site S.size) (μ ν μ' μ'' : Fin 4) :
    a * ‖H μ x‖ ≤ localisedFieldSize U H a a' x μ ν μ' μ'' := by
  rw [localisedFieldSize]
  have h₃ : 0 ≤ a ^ 2 * ‖Dfw (S.spacing 0 : ℂ) U.toConfig ν (H μ') x‖ := by positivity
  have h₄ : 0 ≤ a' ^ 3 *
      ‖Ds2 (S.spacing 0 : ℂ) U.toConfig (D1 (S.spacing 0 : ℂ) U.toConfig H) μ'' x‖ := by
    positivity
  linarith

namespace MinimiserConstants

variable [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} {L : ℕ}

/-- **The setting of `lem:localised-background`** (Core) at the numbers `K` of `thm:minimiser` and
the block size `M_c = L^{eMc}`:
* a sequence of domains `D` of the order `n + 1` (the new sequence of a step to the order `n + 1`:
  block size `M ≥ M_c`, separation `R ≥ 27`), a support `W` of it, and data `V` regular on `W`
  with a constant `ε'` such that `4 B₃ ε' ≤ a^v_1` (the condition `ε' ≤ a_∘` is a hypothesis of the
  statements);
* a sequence of domains `D' = {Ω'_i}` with the block size `M_c` and the separation `27`, a support
  `Y ⊆ W ∩ Ω_n` of it, and `Ω'_i ⊆ Ω_i` for all `i`, with the two properties of the lemma
  (`layerBonds_sdiff_subset`, `mem_or_le_dinf`);
* fields `V_{n+1}` and `V_n`, the data of the new sequence on the bonds of its layers `n + 1` and
  `n` with ends in `W`.

Both sequences fit the numbers `K` (`MinimiserConstants.Fits`): they are sequences of
`thm:minimiser`. -/
structure IsLocalisedBackgroundSetting (K : MinimiserConstants G r L) (hr : G.IsLogRadius r)
    (eMc : ℕ) {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} (D : DomainSeq S e he R)
    {heMc : eMc ≤ S.mT} (D' : DomainSeq S eMc heMc 27) {heM₁ : K.eM₁ ≤ S.mT + S.k}
    (W : D.Support K.eM₁ heM₁ K.R₂) (Y : D'.Support K.eM₁ heM₁ K.R₂) {n : ℕ}
    (hn : n + 1 ≤ S.k) (V : Data G S) (V' : GField G (S.cellNum (n + 1)))
    (Vn : GField G (S.cellNum n)) (ε : ℝ) : Prop where
  /-- The new sequence is a sequence of `thm:minimiser` at the numbers `K`. -/
  fits : K.Fits D
  /-- The second sequence is a sequence of `thm:minimiser` at the numbers `K`. -/
  fits' : K.Fits D'
  /-- The block size of the new sequence is at least `M_c`. -/
  eMc_le : eMc ≤ e
  /-- The separation of the new sequence is at least `27`. -/
  twentySeven_le : 27 ≤ R
  /-- The new sequence is of the order `n + 1`. -/
  Ω_eq_empty : D.Ω (n + 2) = ∅
  /-- `Y ⊆ W ∩ Ω_n`. -/
  Y_subset : Y.sites ⊆ W.sites ∩ D.Ω n
  /-- `Ω'_i ⊆ Ω_i` for all `i`. -/
  Ω_subset : ∀ i, D'.Ω i ⊆ D.Ω i
  /-- **The first property**: every bond of a layer of `{Ω'_i}` which is not a bond of the layer of
  the same index of the new sequence has an end within the `ℓ^∞`-distance `20 M_c a_{n+1}` of the
  complement of `Y`. -/
  layerBonds_sdiff_subset : ∀ i (hi : i ≤ S.k), D'.layerBonds i hi \ D.layerBonds i hi ⊆
    S.bondsMeeting i hi (siteNbhd Y.sitesᶜ (20 * S.L ^ eMc * S.L ^ (n + 1)))
  /-- **The second property**: every point of `Y` within the distance `21 M_c a_{n+1}` of its
  complement lies in `Ω_{n+1}` or at a distance of at least `2 a_{n+1}` from `Ω_{n+1}`. -/
  mem_or_le_dinf : ∀ x ∈ Y.sites, x ∈ siteNbhd Y.sitesᶜ (21 * S.L ^ eMc * S.L ^ (n + 1)) →
    x ∈ D.Ω (n + 1) ∨ ∀ z ∈ D.Ω (n + 1), 2 * S.L ^ (n + 1) ≤ Blocks.dinf x z
  /-- The data of the new sequence are regular on `W` with the constant `ε'`. -/
  isRegularData : IsRegularData hr D W.sites V ε
  /-- The constant `ε'` of the regularity is nonnegative, as the constants of the Core are.  On
  the torus it follows from the regularity (`IsRegularData.nonneg`); on a support the regularity
  is vacuous if no plaquette of the data has its corners in the support. -/
  ε_nonneg : 0 ≤ ε
  /-- `4 B₃ ε' ≤ a^v_1`. -/
  four_mul_B₃_mul_le : 4 * K.B₃ * ε ≤ K.a₁v
  /-- The data of the new sequence on the bonds of its layer `n + 1` with ends in `W` are
  `V_{n+1}`. -/
  eqOnLayer_succ : D.EqOnLayer W.sites (n + 1) hn (V (n + 1)) V'
  /-- The data of the new sequence on the bonds of its layer `n` with ends in `W` are `V_n`. -/
  eqOnLayer : D.EqOnLayer W.sites n (Nat.le_of_succ_le hn) (V n) Vn

variable (K : MinimiserConstants G r L) (hr : G.IsLogRadius r) (hG : G.LieInput) (eMc : ℕ)

/-! ### The statements -/

/-- **`lem:localised-background`(i), (ii) at the numbers `Q`** (Core): in every setting of the
lemma (`IsLocalisedBackgroundSetting`) with `ε' ≤ a_∘`, for the minimal configurations in the
axial gauge of the mean transports (a transport rule `𝔱` which is `TransportRule.mean`, the rule
`m` of `lem:gauged-bound`), `U_{n+1}` of the new sequence on `W` (`stepBackgroundField`)
and `U_Y` of `{Ω'_i}` on `Y` for the data which on a bond `c` of the layer `i` are
`M^i(Q^{s*}_{n+1}V_{n+1})(c)` if `c` has an end in `Ω_{n+1}` and `M^i(Q^{s*}_n V_n)(c)` otherwise
(`mixedData`), there are a form `𝓗'` with values in `𝔤` and a gauge transformation `w` such that
* `U_Y = (e^{ia₀𝓗'}U_{n+1})^w` on the bonds of `Y` ((i));
* at a point `x` of (ii) with `d'(y, S) ≥ d` (`DomainSeq.IsDeep`, with the set `S` of the bonds of
  the layers of `{Ω'_i}` with an end within `20 M_c a_{n+1}` of the complement of `Y`),
  `a_n ‖𝓗'(x)‖ + a_n² ‖(∇𝓗')(x)‖ + a_j³ ‖(D^*D𝓗')(x)‖ ≤ ρ(d)` and `‖w(x) - 1‖ ≤ C_gm ρ(d)`,
  `ρ(d) = 4 C_c C_s B₃ ε' e^{-δ₂ d/2}` (`eq:localised-field`).

The data `mixedData` are the Core's data of `U_Y` without the factor of the mean transport on the
bonds of the layer `n` with exactly one end in `Ω_{n+1}`: under the second property these bonds
lie in `S`, and the configuration is the Core's `U_Y` up to the function `B` of (i), within its
bound; part (iv) of the lemma needs the factor.  The function `B` of (i) and the bound
`eq:comparison` of `𝓗'`, from which the Core derives (ii), are not recorded.  The number `C'_3`
of `Q` is not read. -/
def LocalisedComparison (Q : LocalisedBackgroundConstants) : Prop :=
  ∀ ⦃S : Scales⦄ ⦃e : ℕ⦄ ⦃he : e ≤ S.mT⦄ ⦃R : ℕ⦄ [NeZero R] ⦃D : DomainSeq S e he R⦄
    ⦃heMc : eMc ≤ S.mT⦄ ⦃D' : DomainSeq S eMc heMc 27⦄ ⦃heM₁ : K.eM₁ ≤ S.mT + S.k⦄
    ⦃W : D.Support K.eM₁ heM₁ K.R₂⦄ ⦃Y : D'.Support K.eM₁ heM₁ K.R₂⦄ ⦃n : ℕ⦄ ⦃hn : n + 1 ≤ S.k⦄
    ⦃V : Data G S⦄ ⦃V' : GField G (S.cellNum (n + 1))⦄ ⦃Vn : GField G (S.cellNum n)⦄ ⦃ε : ℝ⦄
    (𝔱 : TransportRule G S), 𝔱 = TransportRule.mean S hr hG →
    K.IsLocalisedBackgroundSetting hr eMc D D' W Y hn V V' Vn ε → ε ≤ Q.aCirc →
    ∃ (H : Form1 N S.size) (hH : ∀ μ x, H μ x ∈ G.lie) (w : Site S.size → G.carrier),
      axialMinimiser hr D' Y.sites hG 𝔱 K.a₀v K.a₁v (mixedData S hr (D.Ω (n + 1)) n hn V' Vn) =
          SupportField.restrict Y.sites
            (((stepBackgroundField hr D W.sites hG 𝔱 K.a₀v K.a₁v V).move
              ((S.spacing 0 : ℂ) • H) (smul_mem_lie_of_forall hH _)).gauge w) ∧
        ∀ (d : ℝ) (x : Site S.size),
          D'.IsDeep Y.sites (20 * S.L ^ eMc * S.L ^ (n + 1)) n d x →
          (∀ μ ν μ' μ'', localisedFieldSize (stepBackgroundField hr D W.sites hG 𝔱 K.a₀v K.a₁v V)
              H (S.spacing n) (S.spacing (D'.toDomSeq.sc x)) x μ ν μ' μ'' ≤
            Q.ρ (K.B₃ * ε) d) ∧
            ‖((w x : GLN) : Mat) - 1‖ ≤ Q.Cgm * Q.ρ (K.B₃ * ε) d

/-- **`prop:relative-average-order`(vi) in the setting of `lem:localised-background`** (Core, with
the scales `0` and `n`), at the numbers `a`, `c`, `C`: in every setting of the lemma with
`ε' ≤ a`, for a bond `b` of `T^{(n)}` whose blocks `B^n(b)` lie in `Y` and a form `𝓗` with values
in `𝔤` with `‖a_n 𝓗‖ ≤ ρ ≤ c` on the bonds `𝖡^n_b` of `B^n(b)`,
`‖M^n(e^{ia₀𝓗}U_{n+1})(b) M^n(U_{n+1})(b)⁻¹ - 1‖ ≤ C ρ`.  It holds at numbers which do not depend
on `M_c` (`IsMinimalOrbit.exists_movedAverageLe`). -/
def MovedAverageLe (a c C : ℝ) : Prop :=
  ∀ ⦃S : Scales⦄ ⦃e : ℕ⦄ ⦃he : e ≤ S.mT⦄ ⦃R : ℕ⦄ [NeZero R] ⦃D : DomainSeq S e he R⦄
    ⦃heMc : eMc ≤ S.mT⦄ ⦃D' : DomainSeq S eMc heMc 27⦄ ⦃heM₁ : K.eM₁ ≤ S.mT + S.k⦄
    ⦃W : D.Support K.eM₁ heM₁ K.R₂⦄ ⦃Y : D'.Support K.eM₁ heM₁ K.R₂⦄ ⦃n : ℕ⦄ ⦃hn : n + 1 ≤ S.k⦄
    ⦃V : Data G S⦄ ⦃V' : GField G (S.cellNum (n + 1))⦄ ⦃Vn : GField G (S.cellNum n)⦄ ⦃ε : ℝ⦄
    (𝔱 : TransportRule G S), K.IsLocalisedBackgroundSetting hr eMc D D' W Y hn V V' Vn ε →
    ε ≤ a → ∀ b : Fin 4 × Site (S.cellNum n),
    S.bondCells (Nat.le_of_succ_le hn) b ⊆ Y.sites →
    ∀ (H : Form1 N S.size) (hH : ∀ μ x, H μ x ∈ G.lie) {ρ : ℝ},
      (∀ μ x, x ∈ S.bondCells (Nat.le_of_succ_le hn) b →
        x + unit _ μ ∈ S.bondCells (Nat.le_of_succ_le hn) b → S.spacing n * ‖H μ x‖ ≤ ρ) →
      ρ ≤ c →
      bondDeviation
          (fieldAverage S hr n (Nat.le_of_succ_le hn)
            ((stepBackgroundField hr D W.sites hG 𝔱 K.a₀v K.a₁v V).move ((S.spacing 0 : ℂ) • H)
              (smul_mem_lie_of_forall hH _)))
          (fieldAverage S hr n (Nat.le_of_succ_le hn)
            (stepBackgroundField hr D W.sites hG 𝔱 K.a₀v K.a₁v V)) b ≤
        ENNReal.ofReal (C * ρ)

/-- **The numbers of `lem:localised-background`** (Core) for the numbers `K` of `thm:minimiser`
and the block size `M_c = L^{eMc}`: parts (i) and (ii) of the lemma hold at `Q`
(`LocalisedComparison`), and `prop:relative-average-order`(vi) holds in the setting of the lemma
with the number `C'_3`, for the fields below the bound `ρ(0)` of (ii) at `ε' = a_∘`
(`MovedAverageLe`).  Part (iii) follows (`bondDeviation_fieldAverage_le`). -/
structure IsLocalisedBackgroundConstants (Q : LocalisedBackgroundConstants) : Prop where
  /-- Parts (i) and (ii) of the lemma. -/
  comparison : K.LocalisedComparison hr hG eMc Q
  /-- `prop:relative-average-order`(vi) in the setting, for the fields of (ii). -/
  movedAverage : K.MovedAverageLe hr hG eMc Q.aCirc (Q.ρ (K.B₃ * Q.aCirc) 0) Q.C₃'

variable {K hr hG eMc}

/-- **(i) and (ii) hold at weaker numbers**: a smaller threshold `a_∘`, larger numbers `C_c`,
`C_s`, `C_gm`, and a smaller rate `δ₂` (the weighted distance is nonnegative). -/
theorem LocalisedComparison.mono {Q Q' : LocalisedBackgroundConstants}
    (h : K.LocalisedComparison hr hG eMc Q) (ha : Q'.aCirc ≤ Q.aCirc) (hCc : Q.Cc ≤ Q'.Cc)
    (hCs : Q.Cs ≤ Q'.Cs) (hCgm : Q.Cgm ≤ Q'.Cgm) (hδ : Q'.δ₂ ≤ Q.δ₂) :
    K.LocalisedComparison hr hG eMc Q' := by
  intro S e he R _ D heMc D' heM₁ W Y n hn V V' Vn ε 𝔱 h𝔱 hX hε
  obtain ⟨H, hH, w, hU, hbd⟩ := h 𝔱 h𝔱 hX (hε.trans ha)
  refine ⟨H, hH, w, hU, fun d x hx ↦ ?_⟩
  have hp : 0 ≤ K.B₃ * ε := mul_nonneg K.B₃_nonneg hX.ε_nonneg
  have hρ : Q.ρ (K.B₃ * ε) (max d 0) ≤ Q'.ρ (K.B₃ * ε) d :=
    (LocalisedBackgroundConstants.ρ_le_ρ_of_le hCc hCs hδ hp (le_max_right _ _)).trans
      (Q'.ρ_anti hp (le_max_left _ _))
  obtain ⟨h₁, h₂⟩ := hbd _ x hx.max_zero
  exact ⟨fun μ ν μ' μ'' ↦ (h₁ μ ν μ' μ'').trans hρ,
    h₂.trans (mul_le_mul hCgm hρ (Q.ρ_nonneg hp _) Q'.Cgm_nonneg)⟩

/-- `prop:relative-average-order`(vi) in the setting holds at smaller thresholds. -/
theorem MovedAverageLe.mono {a a' c c' C : ℝ} (h : K.MovedAverageLe hr hG eMc a c C)
    (ha : a' ≤ a) (hc : c' ≤ c) : K.MovedAverageLe hr hG eMc a' c' C :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ 𝔱 hX hε b hb H hH _ hHρ hρ ↦
    h 𝔱 hX (hε.trans ha) b hb H hH hHρ (hρ.trans hc)

/-- **The numbers of the lemma at a smaller rate** `δ ≤ δ₂` are numbers of the lemma: a caller
with a rate of its own (the rate of `lem:old-tests`) takes the smaller of the two. -/
theorem IsLocalisedBackgroundConstants.withδ₂ {Q : LocalisedBackgroundConstants}
    (hQ : K.IsLocalisedBackgroundConstants hr hG eMc Q) {δ : ℝ} (hδ : 0 < δ) (hle : δ ≤ Q.δ₂) :
    K.IsLocalisedBackgroundConstants hr hG eMc (Q.withδ₂ δ hδ) where
  comparison := hQ.comparison.mono le_rfl le_rfl le_rfl le_rfl hle
  movedAverage := by
    rw [LocalisedBackgroundConstants.withδ₂_ρ_zero]
    exact hQ.movedAverage

section Setting

variable {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R] {D : DomainSeq S e he R}
  {heMc : eMc ≤ S.mT} {D' : DomainSeq S eMc heMc 27} {heM₁ : K.eM₁ ≤ S.mT + S.k}
  {W : D.Support K.eM₁ heM₁ K.R₂} {Y : D'.Support K.eM₁ heM₁ K.R₂} {n : ℕ} {hn : n + 1 ≤ S.k}
  {V : Data G S} {V' : GField G (S.cellNum (n + 1))} {Vn : GField G (S.cellNum n)} {ε : ℝ}

omit [NeZero R] in
/-- `ε' ≤ a^v_1` in the setting of the lemma, since `4 B₃ ε' ≤ a^v_1` and `B₃ ≥ 1`. -/
theorem IsLocalisedBackgroundSetting.ε_le_a₁v
    (hX : K.IsLocalisedBackgroundSetting hr eMc D D' W Y hn V V' Vn ε) : ε ≤ K.a₁v := by
  nlinarith [hX.four_mul_B₃_mul_le, hX.ε_nonneg, K.one_le_B₃]

/-- **`lem:localised-background`(iii)** (Core, `eq:localised-background`): in a setting of the
lemma with `ε' ≤ a_∘` and the rule `m` of the mean transports, if `b` is a bond of `T^{(n)}`
whose ends are points of (ii) with `d'(y, S) ≥ d` (`DomainSeq.IsDeep`: the ends, and the blocks
of `{Ω'_i}` which contain them, lie in the cells of points `y` of the layers `n` and `n + 1` of
`{Ω'_i}` with `d'(y, S) ≥ d`), then
`‖M^n(U_Y)(b) M^n(U_{n+1})(b)⁻¹ - 1‖ ≤ K₃ ρ(d)`, `K₃ = 2 C_gm + C'_3`.  The average of `U_Y`
at `b` is that of any field `F` of the torus which is `U_Y` on the bonds of `Y`: it reads the
bonds of the blocks `B^n(b) ⊆ Y` only.

The Core's proof: by (i) and `lem:average`(iii) (`fieldAverage_gauge`),
`M^n(U_Y)(b) = w(b₋) M^n(e^{ia₀𝓗'}U_{n+1})(b) w(b₊)⁻¹`; by (ii) at the points of the blocks of
the ends, which are points of (ii) (`DomainSeq.IsDeep.of_cubeOf_eq`),
`‖w(b_±) - 1‖ ≤ C_gm ρ(d)` and `‖a_n 𝓗'‖ ≤ ρ(d)` on `B^n(b)`; by
`prop:relative-average-order`(vi) the middle factor is within `C'_3 ρ(d)` of `M^n(U_{n+1})(b)`;
and the matrices are unitary (`bondDeviation_gauge_self_le`, `bondDeviation_le_add`). -/
theorem IsLocalisedBackgroundConstants.bondDeviation_fieldAverage_le
    {Q : LocalisedBackgroundConstants} (hQ : K.IsLocalisedBackgroundConstants hr hG eMc Q)
    {𝔱 : TransportRule G S} (h𝔱 : 𝔱 = TransportRule.mean S hr hG)
    (hX : K.IsLocalisedBackgroundSetting hr eMc D D' W Y hn V V' Vn ε) (hε : ε ≤ Q.aCirc)
    {F : GField G S.size}
    (hF : SupportField.restrict Y.sites F =
      axialMinimiser hr D' Y.sites hG 𝔱 K.a₀v K.a₁v (mixedData S hr (D.Ω (n + 1)) n hn V' Vn))
    {b : Fin 4 × Site (S.cellNum n)} {d : ℝ}
    (hb : ∀ z ∈ bondEnds b, D'.IsDeep Y.sites (20 * S.L ^ eMc * S.L ^ (n + 1)) n d
      ((S.cells n (Nat.le_of_succ_le hn)).centre z)) :
    bondDeviation (fieldAverage S hr n (Nat.le_of_succ_le hn) F)
        (fieldAverage S hr n (Nat.le_of_succ_le hn)
          (stepBackgroundField hr D W.sites hG 𝔱 K.a₀v K.a₁v V)) b ≤
      ENNReal.ofReal (Q.K₃ * Q.ρ (K.B₃ * ε) d) := by
  have hnk : n ≤ S.k := Nat.le_of_succ_le hn
  obtain ⟨H, hH, w, hU, hbd⟩ := hQ.comparison 𝔱 h𝔱 hX hε
  -- the points of the blocks of the ends are points of (ii), with the distance `max d 0`
  have hdeep : ∀ x ∈ S.bondCells hnk b,
      D'.IsDeep Y.sites (20 * S.L ^ eMc * S.L ^ (n + 1)) n (max d 0) x := fun x hx ↦ by
    rcases Scales.mem_bondCells.1 hx with h | h
    · exact ((hb _ (Sym2.mem_mk_left _ _)).of_cubeOf_eq hnk Y.Ω_one_subset h).max_zero
    · exact ((hb _ (Sym2.mem_mk_right _ _)).of_cubeOf_eq hnk Y.Ω_one_subset h).max_zero
  have hl := hdeep _ (S.centre_mem_bondCells_left hnk b)
  have hr' := hdeep _ (S.centre_mem_bondCells_right hnk b)
  -- the bound `ρ(max d 0)` is at most `ρ(d)` and at most `ρ(0)` at `ε' = a_∘`
  have hp : 0 ≤ K.B₃ * ε := mul_nonneg K.B₃_nonneg hX.ε_nonneg
  have hρd : Q.ρ (K.B₃ * ε) (max d 0) ≤ Q.ρ (K.B₃ * ε) d := Q.ρ_anti hp (le_max_left _ _)
  have hρa : Q.ρ (K.B₃ * ε) (max d 0) ≤ Q.ρ (K.B₃ * Q.aCirc) 0 :=
    (Q.ρ_anti hp (le_max_right _ _)).trans
      (Q.ρ_mono_left (mul_le_mul_of_nonneg_left hε K.B₃_nonneg) 0)
  -- the average of `F` at `b` is that of `(e^{ia₀𝓗'}U_{n+1})^w`
  have havg := fieldAverage_apply_congr_of_bondCells S hr hnk b (V := F)
    fun μ x hx hx' ↦ congrFun (hF.trans hU)
      ⟨(μ, x), mem_bondsIn.2 ⟨(hdeep x hx).mem, (hdeep _ hx').mem⟩⟩
  rw [fieldAverage_gauge] at havg
  -- the three deviations
  have h₁ := bondDeviation_gauge_self_le
    (fieldAverage S hr n hnk ((stepBackgroundField hr D W.sites hG 𝔱 K.a₀v K.a₁v V).move
      ((S.spacing 0 : ℂ) • H) (smul_mem_lie_of_forall hH _)))
    (fun y ↦ w ((S.cells n hnk).centre y)) b
  have h₂ := hQ.movedAverage 𝔱 hX hε b (fun x hx ↦ (hdeep x hx).mem) H hH
    (fun μ x hx _ ↦ (mul_norm_le_localisedFieldSize _ H (S.spacing_pos _).le x μ 0 0 0).trans
      ((hbd _ _ (hdeep x hx)).1 μ 0 0 0)) hρa
  rw [bondDeviation_congr havg rfl]
  refine (bondDeviation_le_add _ _ _ b).trans ((add_le_add h₁ h₂).trans ?_)
  rw [← ENNReal.ofReal_add (add_nonneg (norm_nonneg _) (norm_nonneg _))
    (mul_nonneg Q.C₃'_nonneg (Q.ρ_nonneg hp _))]
  refine ENNReal.ofReal_le_ofReal ?_
  calc _ ≤ Q.Cgm * Q.ρ (K.B₃ * ε) (max d 0) + Q.Cgm * Q.ρ (K.B₃ * ε) (max d 0) +
        Q.C₃' * Q.ρ (K.B₃ * ε) (max d 0) :=
      add_le_add (add_le_add (hbd _ _ hl).2 (hbd _ _ hr').2) le_rfl
    _ = Q.K₃ * Q.ρ (K.B₃ * ε) (max d 0) := by rw [LocalisedBackgroundConstants.K₃]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hρd Q.K₃_nonneg

end Setting

/-- **`lem:localised-background`(i), (ii)** (Core): for a compact connected group and numbers `K`
at which `thm:minimiser` holds, there are, for every block size `M_c = L^{eMc}` beyond a bound,
numbers `a_∘`, `C_c`, `C_s`, `C_gm` and `δ₂` at which parts (i) and (ii) of the lemma hold in
every setting of the lemma with the rule `m` of the mean transports (`LocalisedComparison`).

The Core's proof.  *The averages of `U_{n+1}`*: the averages `𝖵` of `U_{n+1}` on the bonds of the
layers of `{Ω'_i}` are regular with the constant `ε_⋆` (`lem:two-minimisers`(i),
`prop:comparison`(i); the arithmetic of the choice of `a_∘` is upstream's
`LocalisedBackgroundArith.star_bounds`).  *The function `B`*: the data `𝖣` of `U_Y` are `e^{iB}𝖵`
with `B = 0` off the set `S` (by the first property the other bonds are bonds of the layers of
the new sequence, where `U_{n+1}` has the data `V_n`, `V_{n+1}`) and `‖B‖_∞ ≤ 2 C_s B₃ ε'`
(`cor:axial-straight`: upstream's `AxialStraight.axial_straight`,
`RetainedAxialStraight.retained_axial_straight`; with the second property, whose arithmetic is
`LocalisedBackgroundArith.boundary_distance`).  *(i)*: `prop:comparison`(ii), (iii) give `𝓗'` with
`eq:comparison` and `w` such that `(e^{ia₀𝓗'}U_{n+1})^w` is the minimal configuration of
`{Ω'_i}` for the data `𝖣` in the axial gauge, which is `U_Y` by the uniqueness
(`thm:minimiser`(ii), `lem:axial-representative`).  *(ii)*: the second line of `eq:comparison`,
with `16 B₆ c₁(½, δ₂) = 2 C_c`, bounds its first line by `ρ(d)`, and `lem:gauged-bound`
(for the rule `m`; upstream's `gauged_bound`) bounds `‖w(x) - 1‖` by `C_gm` times the supremum
of the field over the block of `x`. -/
theorem IsMinimalOrbit.exists_localisedComparison [ConnectedSpace G.carrier]
    (hK : K.IsMinimalOrbit hr hG) :
    ∃ eMc₀ : ℕ, ∀ eMc : ℕ, eMc₀ ≤ eMc → ∃ Q : LocalisedBackgroundConstants,
      K.LocalisedComparison hr hG eMc Q := by
  have _ := @LocalisedBackgroundArith.star_bounds
  have _ := @LocalisedBackgroundArith.boundary_distance
  have _ := @AxialStraight.axial_straight.{0, 0}
  have _ := @RetainedAxialStraight.retained_axial_straight
  have _ := @gauged_bound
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
beyond a bound, numbers of the lemma (`IsLocalisedBackgroundConstants`), at which its parts (i),
(ii) (`IsLocalisedBackgroundConstants.comparison`) and (iii)
(`IsLocalisedBackgroundConstants.bondDeviation_fieldAverage_le`) hold in every setting.  The
numbers of (i), (ii) (`exists_localisedComparison`) are taken with the threshold `a_∘` lowered
so that the bound `ρ(0)` of the field and `B₃ ε'` are below the threshold of
`prop:relative-average-order`(vi) (`exists_movedAverageLe`). -/
theorem IsMinimalOrbit.exists_isLocalisedBackgroundConstants [ConnectedSpace G.carrier]
    (hK : K.IsMinimalOrbit hr hG) :
    ∃ eMc₀ : ℕ, ∀ eMc : ℕ, eMc₀ ≤ eMc → ∃ Q : LocalisedBackgroundConstants,
      K.IsLocalisedBackgroundConstants hr hG eMc Q := by
  obtain ⟨eMc₀, hA⟩ := hK.exists_localisedComparison
  obtain ⟨C₃', hC₃', c, hc, hB⟩ := hK.exists_movedAverageLe
  refine ⟨eMc₀, fun eMc he ↦ ?_⟩
  obtain ⟨Q, hQ⟩ := hA eMc he
  have hB₃ := K.one_le_B₃
  have hm : 0 ≤ 4 * Q.Cc * Q.Cs * K.B₃ := mul_nonneg Q.four_mul_Cc_mul_Cs_nonneg (by linarith)
  set a := min Q.aCirc (min c (c / (4 * Q.Cc * Q.Cs * K.B₃ + 1))) with ha
  have ha₀ : 0 < a := lt_min Q.aCirc_pos (lt_min hc (by positivity))
  refine ⟨{ Q with aCirc := a, C₃' := C₃', aCirc_pos := ha₀, C₃'_nonneg := hC₃' },
    hQ.mono (min_le_left _ _) le_rfl le_rfl le_rfl le_rfl,
    (hB eMc).mono ((min_le_right _ _).trans (min_le_left _ _)) ?_⟩
  have h₁ : a ≤ c / (4 * Q.Cc * Q.Cs * K.B₃ + 1) := (min_le_right _ _).trans (min_le_right _ _)
  rw [le_div_iff₀ (by positivity)] at h₁
  simp only [LocalisedBackgroundConstants.ρ, mul_zero, neg_zero, Real.exp_zero, mul_one]
  nlinarith [mul_nonneg hm ha₀.le]

end MinimiserConstants

end WilsonLoop

end CoreLean

end
