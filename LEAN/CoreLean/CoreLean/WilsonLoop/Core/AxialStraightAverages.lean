import CoreLean.AxialStraight
import CoreLean.WilsonLoop.Core.ActivitySumGeometry
import CoreLean.WilsonLoop.Core.AxialSmallnessBetween
import CoreLean.WilsonLoop.Core.BondDeviationNorm
import CoreLean.WilsonLoop.Core.GridParentCentre
import CoreLean.WilsonLoop.Core.MeanTransport
import CoreLean.WilsonLoop.Core.StraightPlaquettes

/-!
# The averages inside two blocks of a field in the axial gauge — `cor:axial-straight`

Core `cor:axial-straight` (`Continuum Limit Drafts/BALABAN_CORE.tex`): let `c'` be a bond of
`T^{(j)}` and `U` a gauge field whose plaquettes with corners in the two blocks `B^j(c')` are at
most `α (a₀/a_j)²`, `α ≤ c_s`, and which is in the axial gauge there: the transports
`M^n(U)_𝔱(x_{n+1}, x_n)` along the chains of the two blocks are `1` for `n < j`.  Then, for
`i ≤ j` and every bond `c` of `T^{(i)}` in the two blocks, `‖M^i(U)(c) - s(c)‖ ≤ C_s α`, where
`s(c) = 1` if both ends of `c` lie in one of the two blocks and `s(c) = M^j(U)(c')` if they lie in
the two: `s = M^i(Q^{s*}_j M^j(U))`, the average of the straight extension
(`lem:chain-transport`(iii), `fieldAverage_straightExt`).

The proof is the Core's induction downwards on `i`, from `lem:axial-smallness` applied on
`T^{(i)}` with the reference field which is trivial inside the blocks of order one and equals
`M^{i+1}(U)` on the bonds between them: a bond of `T^{(i)}` with both ends in one block `B¹(ỹ)`
has `‖M^i(U)(b) - 1‖ ≤ C_ax α₀`, and a bond from `B¹(ỹ)` to `B¹(ỹ + e_ρ)` has
`‖M^i(U)(b) - M^{i+1}(U)(ρ, ỹ)‖ ≤ C_ax α₀`, with `α₀ = 2 α L^{-2(j-i-1)}` by
`prop:regular-averages`(ii).  The sum of the errors is upstream's `AxialStraight.sigma`, at most
`4 C_ax α`.

## Main statements

* `CoreLean.WilsonLoop.fieldAverage_straightExt_apply`: the value `s(c)` of the averages of a
  straight extension at a bond, in terms of the blocks of its ends;
  `CoreLean.WilsonLoop.fieldAverage_straightExt_eq_one_of_parent_eq`,
  `CoreLean.WilsonLoop.fieldAverage_succ_straightExt_eq_of_parent_eq`: its values at a bond of
  `T^{(i)}` inside a block of order one, and at a bond between two such blocks (the value at the
  bond of `T^{(i+1)}` between their centres).
* `CoreLean.WilsonLoop.TransportRule.chainStep_centre_self`: the step of the order `i` of the
  chain of a point of `T^{(i)}` is the transport of `M^i(F)` to it.
* `CoreLean.WilsonLoop.plaqDev_fieldAverage_le_two_mul_pow_of_le`: `prop:regular-averages`(ii)
  between the orders `i ≤ j`, the plaquettes of `M^i(U)` are at most `2 α L^{-2(j-i)}`.
* `CoreLean.WilsonLoop.exists_norm_sub_one_le_of_transport_eq_one`,
  `CoreLean.WilsonLoop.exists_norm_sub_stepAverage_le_of_transport_eq_one`:
  **`lem:axial-smallness`** for the rules `ax` and `m`, at the bonds in one block with the
  reference field `1` (from `exists_norm_mul_inv_sub_one_le_of_transport_eq` of
  `Core/AxialSmallness.lean`), and at the bonds between two blocks with the reference field of
  `cor:axial-straight` (from `exists_norm_mul_inv_sub_one_le_of_transport_eq_of_stepAverage` of
  `Core/AxialSmallnessBetween.lean`, with `α₁ = 0`).
* `CoreLean.WilsonLoop.plaqDev_fieldAverage_straightExt_eq_zero`: the plaquettes of the reference
  field in two blocks are trivial.
* `CoreLean.WilsonLoop.exists_norm_fieldAverage_sub_straightExt_le`: **`cor:axial-straight`** for
  the rules `ax` and `m`, on a union of blocks;
  `CoreLean.WilsonLoop.exists_bondDeviation_fieldAverage_straightExt_le`: the same in the
  deviation `bondDeviation` of the tests.

## Implementation notes

* **The rules.**  The Core states the lemma and the corollary for `𝔱 ∈ {ax, m}`
  (`def:transports`).  They are stated here for a rule `𝔱 : TransportRule G S` with
  `𝔱 = TransportRule.ax G S ∨ 𝔱 = TransportRule.mean S hr hG`: a general `TransportRule` carries
  the covariance and the locality only.  The induction uses the rule through the two forms of
  `lem:axial-smallness` and `TransportRule.chainStep_centre_self` only.
* **A union of blocks.**  The Core's corollary is for the two blocks `B^j(c')` of a bond `c'` of
  `T^{(j)}`.  Its proof bounds each bond of `T^{(i)}` through the blocks of its two ends, so the
  statement holds, and is proved here, for every union `R` of blocks of points of `T^{(j)}`; the
  Core's is the case `R = S.bondCells hj c'`.  One block is a case, with no neighbour.
* **One block.**  The Core applies `lem:axial-smallness` at a bond `c̃` of `T^{(i+1)}` whose two
  blocks contain the ends of `b`, and picks a neighbouring point when both ends lie in one block.
  The proof of the lemma for such a bond reads the fields in that block only, and it is stated
  for one block here, so that no neighbour is chosen.
* **The blocks of order one** of `T^{(i)}` are given by the points of `T^{(i+1)}` of the points of
  `T^{(i)}` (`CubeGrid.parent` of the grids of the cells), as for the transports
  (`Scales.EqOnBlock`, `TransportRule.transport_congr`).
* **The induction.**  Upstream's `AxialStraight.axial_straight` is this induction for abstract
  families of bonds with a map from the bonds of each order to those of the next; a bond in one
  block has no bond of the next order, so the induction is run here on the bonds of the lattices,
  with upstream's sums `AxialStraight.sigma` and their bound `AxialStraight.sigma_le`.
* **Upstream** proves the corollary for its holomorphic averages `Mpow` of a configuration of
  the fine lattice, in the coordinates of the two blocks
  (`CoreLean.RetainedAxialStraight.retained_axial_straight_all_bonds`).  Reading it for
  `fieldAverage` needs the dictionary of these coordinates at all the orders `i ≤ j`; the
  induction needs it for one step.
* **The constants** `C_s`, `c_s` depend on `G`, `r_G` and `L` only; the Core's values
  `C_s = max {1, 4 C_ax}`, `c_s = min {c₂, c_ax / 2}`, `C_ax = 59 √N` are not recorded.
* **The place of the lemmas.**  The general lemmas of this file are here to spare the dependents
  of their homes a rebuild: `AxialStraight.sigma_nonneg` belongs in upstream's
  `CoreLean/AxialStraight.lean` (it is a step of the proof of `AxialStraight.axial_straight`
  there); `Scales.spacing_zero_div_sq_eq_pow_mul` next to `Scales.spacing_zero_div_sq_mul_pow`
  (`Core/Scales.lean`); `Scales.cubeOf_centre_parent` next to `Scales.cubeOf_centre_cubeOf` and
  `TransportRule.chainStep_centre_self` next to `TransportRule.chainStep_of_lt`
  (`Core/AxialGauge.lean`); `plaqDev_fieldAverage_le_two_mul_pow_of_le` next to
  `plaqDev_fieldAverage_le_two_mul_of_le` (`Core/AveragePlaquettes.lean`); and the lemmas
  `fieldAverage_straightExt_*`, `fieldAverage_succ_straightExt_*` next to
  `fieldAverage_straightExt` (`Core/StraightAverages.lean`, with `Scales.cubeOf_cellsOn` of
  `Core/StraightPlaquettes.lean`); `plaquettesIn_eq_empty_of_card_lt` next to
  `mem_plaquettesIn` (`Proof/PlaquetteTest.lean`).

## References

* Core `cor:axial-straight`, `lem:axial-smallness`, `prop:regular-averages`(ii),
  `lem:chain-transport`(iii), `def:axial-gauge`, `def:transports`, `lem:norms`(ii).
-/

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

/-- The sums `σ` of `cor:axial-straight` are nonnegative. -/
theorem AxialStraight.sigma_nonneg {C L : ℝ} (hC : 0 ≤ C) (k : ℕ) :
    0 ≤ AxialStraight.sigma C L k := by
  induction k with
  | zero => simp [AxialStraight.sigma]
  | succ k ih => rw [AxialStraight.sigma]; positivity

namespace WilsonLoop

open CubeGrid

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- **The scale factor of the plaquettes between two orders**: `(a₀/a_j)² = L^{-2(j-i)} (a₀/a_i)²`
for `i ≤ j` (Core, `def:regular-fields`(i)). -/
theorem Scales.spacing_zero_div_sq_eq_pow_mul (S : Scales) {i j : ℕ} (hij : i ≤ j) :
    (S.spacing 0 / S.spacing j) ^ 2 =
      (((S.L : ℝ) ^ 2)⁻¹) ^ (j - i) * (S.spacing 0 / S.spacing i) ^ 2 := by
  have hi := eq_inv_of_mul_eq_one_left (S.spacing_zero_div_sq_mul_pow i)
  have hj := eq_inv_of_mul_eq_one_left (S.spacing_zero_div_sq_mul_pow j)
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [hi, hj, Nat.add_sub_cancel_left, pow_add, mul_inv, inv_pow, mul_comm]

/-- The cell of scale `n` of the centre of the point of `T^{(m+1)}` of a point `z` of `T^{(m)}` is
the cell of scale `n ≥ m + 1` of `z`: the blocks are nested (`CubeGrid.cubeOf_centre_parent` for
the grids of the cells). -/
theorem Scales.cubeOf_centre_parent (S : Scales) {m n : ℕ} (hm : m + 1 ≤ S.k) (hn : n ≤ S.k)
    (h : m + 1 ≤ n) (z : Site (S.cellNum m)) :
    (S.cells n hn).cubeOf ((S.cells (m + 1) hm).centre
        (parent (S.cells m (by omega)) (S.cells (m + 1) hm) z)) =
      (S.cells n hn).cubeOf ((S.cells m (by omega)).centre z) :=
  CubeGrid.cubeOf_centre_parent (S.cells_side_dvd_cells _ _ m.le_succ)
    (S.cells_side_dvd_cells _ _ h) z

omit [NeZero N] in
/-- **The step of the order `i` of the chain of a point of `T^{(i)}` is the transport of the
average `M^i(F)` to the point** (Core, `def:axial-gauge`): `M^i(F)_𝔱(x_{i+1}, x_i)` for
`x_i = z`, the point being read as a fine site. -/
theorem TransportRule.chainStep_centre_self {S : Scales} (𝔱 : TransportRule G S)
    (hr : G.IsLogRadius r) (F : GField G S.size) {i : ℕ} (hi : i + 1 ≤ S.k)
    (z : Site (S.cellNum i)) :
    𝔱.chainStep hr F i ((S.cells i (by omega)).centre z) =
      𝔱.transport i hi (fieldAverage S hr i (by omega) F) z :=
  (𝔱.chainStep_of_lt hr hi _).trans (congrArg (𝔱.transport i hi (fieldAverage S hr i (by omega) F))
    (CubeGrid.cubeOf_centre (g := S.cells i (by omega)) z))

/-- **`prop:regular-averages`(ii) between the orders `i ≤ j`** (Core, the proof of
`cor:axial-straight`: "the plaquettes of `U` with corners in `B^j(c')` are at most
`α (a_i/a_j)² (a₀/a_i)²`, so that those of `M^i(U)` are at most `2 α (a_i/a_j)²`"): let `R` be a
union of cells of `T^{(j)}` and `i ≤ j`.  If the plaquettes of a fine field `U` with corners in
`R` are at most `α (a₀/a_j)²`, `0 ≤ α ≤ c₂`, then the plaquettes of `M^i(U)` whose corners are
centres in `R` are at most `2 α L^{-2(j-i)}` (`plaqDev_fieldAverage_le_two_mul_of_le` with
`α L^{-2(j-i)}`). -/
theorem plaqDev_fieldAverage_le_two_mul_pow_of_le {S : Scales} (hr : G.IsLogRadius r)
    {R : Finset (Site S.size)} {j : ℕ} (hj : j ≤ S.k) (hR : (S.cells j hj).IsUnion R) {i : ℕ}
    (hij : i ≤ j) {U : GField G S.size} {α : ℝ} (hα : 0 ≤ α)
    (hc : α ≤ regAvgSmallConst G r S.L)
    (hU : ∀ x ν ρ, plaqCorners x ν ρ ⊆ R →
      (plaqDev U (x, ν, ρ) : ℝ) ≤ α * (S.spacing 0 / S.spacing j) ^ 2)
    (p : Site (S.cellNum i) × Fin 4 × Fin 4)
    (hp : DomainSeq.plaqCornerSites i (hij.trans hj) p ⊆ R) :
    (plaqDev (fieldAverage S hr i (hij.trans hj) U) p : ℝ) ≤
      2 * α * (((S.L : ℝ) ^ 2)⁻¹) ^ (j - i) := by
  have hL : (1 : ℝ) ≤ (S.L : ℝ) ^ 2 :=
    one_le_pow₀ (by exact_mod_cast S.one_lt_L.le)
  have hq : (((S.L : ℝ) ^ 2)⁻¹) ^ (j - i) ≤ 1 :=
    pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hL)
  refine (plaqDev_fieldAverage_le_two_mul_of_le S hr hj hR hij (V := U)
    (α := α * (((S.L : ℝ) ^ 2)⁻¹) ^ (j - i)) (by positivity)
    ((mul_le_of_le_one_right hα hq).trans hc) (fun x ν ρ hx ↦ ?_) le_rfl p hp).trans_eq
    (mul_assoc _ _ _).symm
  rw [mul_assoc, ← Scales.spacing_zero_div_sq_eq_pow_mul S hij]
  exact hU x ν ρ hx

omit [NeZero N] in
/-- **The averages of a straight extension at a bond** (Core, `lem:chain-transport`(iii)): for
`i ≤ j` and a bond `(ρ, y)` of `T^{(i)}`, `M^i(Q^{s*}_j W)(ρ, y)` is `1` if the two ends lie in
one block of the order `j`, and `W` at the bond of `T^{(j)}` from the block of `y` otherwise
(`fieldAverage_straightExt`, `Scales.cubeOf_cellsOn`). -/
theorem fieldAverage_straightExt_apply {S : Scales} (hr : G.IsLogRadius r) {i j : ℕ}
    (hij : i ≤ j) (hj : j ≤ S.k) (W : GField G (S.cellNum j)) (ρ : Fin 4)
    (y : Site (S.cellNum i)) :
    fieldAverage S hr i (hij.trans hj) (straightExt S j hj W) ρ y =
      if (S.cells j hj).cubeOf ((S.cells i (hij.trans hj)).centre y) =
          (S.cells j hj).cubeOf ((S.cells i (hij.trans hj)).centre (y + unit _ ρ)) then 1
      else W ρ ((S.cells j hj).cubeOf ((S.cells i (hij.trans hj)).centre y)) := by
  have e : ∀ z : Site (S.cellNum i), (S.cellsOn hij hj).cubeOf z =
      (S.cells j hj).cubeOf ((S.cells i (hij.trans hj)).centre z) := Scales.cubeOf_cellsOn hij hj
  rw [(fieldAverage_straightExt S hr hij hj W).1]
  by_cases h : (S.cells j hj).cubeOf ((S.cells i (hij.trans hj)).centre y) =
      (S.cells j hj).cubeOf ((S.cells i (hij.trans hj)).centre (y + unit _ ρ))
  · have h₁ : gridExt (S.cellsOn hij hj) W ρ y = 1 :=
      gridExt_of_eq _ _ ((e y).trans (h.trans (e _).symm))
    refine h₁.trans ?_
    simp only [h, ↓reduceIte]
  · have h₂ : gridExt (S.cellsOn hij hj) W ρ y =
        W ρ ((S.cells j hj).cubeOf ((S.cells i (hij.trans hj)).centre y)) :=
      (gridExt_of_ne _ _ fun h' ↦ h ((e y).symm.trans (h'.trans (e _)))).trans
        (congrArg (W ρ) (e y))
    refine h₂.trans ?_
    simp only [h, ↓reduceIte]

omit [NeZero N] in
/-- **The averages of a straight extension at a bond inside a block of order one are trivial**
(Core, `lem:chain-transport`(iii)): for `i + 1 ≤ j`, if the two ends of a bond `(ρ, y)` of
`T^{(i)}` have the same point of `T^{(i+1)}`, then `M^i(Q^{s*}_j W)(ρ, y) = 1`. -/
theorem fieldAverage_straightExt_eq_one_of_parent_eq {S : Scales} (hr : G.IsLogRadius r) {i j : ℕ}
    (hi : i + 1 ≤ j) (hj : j ≤ S.k) (W : GField G (S.cellNum j)) {ρ : Fin 4}
    {y : Site (S.cellNum i)}
    (h : parent (S.cells i (by omega)) (S.cells (i + 1) (hi.trans hj))
        (y + unit _ ρ) =
      parent (S.cells i (by omega)) (S.cells (i + 1) (hi.trans hj)) y) :
    fieldAverage S hr i (by omega) (straightExt S j hj W) ρ y = 1 := by
  have e : (S.cells j hj).cubeOf ((S.cells i (by omega)).centre y) =
      (S.cells j hj).cubeOf ((S.cells i (by omega)).centre (y + unit _ ρ)) :=
    (S.cubeOf_centre_parent (hi.trans hj) hj hi y).symm.trans
      ((congrArg (fun c ↦ (S.cells j hj).cubeOf ((S.cells (i + 1) (hi.trans hj)).centre c))
        h.symm).trans (S.cubeOf_centre_parent (hi.trans hj) hj hi _))
  refine (fieldAverage_straightExt_apply hr (Nat.le_of_succ_le hi) hj W ρ y).trans ?_
  simp only [e, ↓reduceIte]

omit [NeZero N] in
/-- **The averages of a straight extension at a bond between two blocks of order one and at the
bond of `T^{(i+1)}` between their centres agree** (Core, `lem:chain-transport`(iii); the proof of
`cor:axial-straight`: "`s(b) = s(c̃)`, because `b_±` and `c̃_±` lie in the same blocks of the order
`j`"): for `i + 1 ≤ j` and a bond `(ρ, y)` of `T^{(i)}` whose ends have the points `ỹ` and
`ỹ + e_ρ` of `T^{(i+1)}`, `M^{i+1}(Q^{s*}_j W)(ρ, ỹ) = M^i(Q^{s*}_j W)(ρ, y)`. -/
theorem fieldAverage_succ_straightExt_eq_of_parent_eq {S : Scales} (hr : G.IsLogRadius r) {i j : ℕ}
    (hi : i + 1 ≤ j) (hj : j ≤ S.k) (W : GField G (S.cellNum j)) {ρ : Fin 4}
    {y : Site (S.cellNum i)} {y₁ : Site (S.cellNum (i + 1))}
    (h : parent (S.cells i (by omega)) (S.cells (i + 1) (hi.trans hj)) y = y₁)
    (h' : parent (S.cells i (by omega)) (S.cells (i + 1) (hi.trans hj))
      (y + unit _ ρ) = y₁ + unit (S.cellNum (i + 1)) ρ) :
    fieldAverage S hr (i + 1) (hi.trans hj) (straightExt S j hj W) ρ y₁ =
      fieldAverage S hr i (by omega) (straightExt S j hj W) ρ y := by
  have e₁ : (S.cells j hj).cubeOf ((S.cells (i + 1) (hi.trans hj)).centre y₁) =
      (S.cells j hj).cubeOf ((S.cells i (by omega)).centre y) :=
    (congrArg (fun c ↦ (S.cells j hj).cubeOf ((S.cells (i + 1) (hi.trans hj)).centre c))
      h.symm).trans (S.cubeOf_centre_parent (hi.trans hj) hj hi y)
  have e₂ : (S.cells j hj).cubeOf ((S.cells (i + 1) (hi.trans hj)).centre
        (y₁ + unit (S.cellNum (i + 1)) ρ)) =
      (S.cells j hj).cubeOf ((S.cells i (by omega)).centre (y + unit _ ρ)) :=
    (congrArg (fun c ↦ (S.cells j hj).cubeOf ((S.cells (i + 1) (hi.trans hj)).centre c))
      h'.symm).trans (S.cubeOf_centre_parent (hi.trans hj) hj hi _)
  exact (fieldAverage_straightExt_apply hr hi hj W ρ y₁).trans
    ((if_congr (Iff.of_eq (congrArg₂ (· = ·) e₁ e₂)) rfl (congrArg (W ρ) e₁)).trans
      (fieldAverage_straightExt_apply hr (Nat.le_of_succ_le hi) hj W ρ y).symm)

/-! ### `lem:axial-smallness` with the reference field of the corollary -/

/-- **A plaquette has at least three corners**: a set of at most two sites of a lattice with at
least two sites per side contains the corners of no plaquette. -/
theorem plaquettesIn_eq_empty_of_card_lt {n : ℕ} [NeZero n] (hn : 1 < n) {E : Finset (Site n)}
    (hE : E.card < 3) : plaquettesIn E = ∅ := by
  have : Fact (1 < n) := ⟨hn⟩
  refine eq_empty_of_forall_notMem fun ⟨x, μ, ν⟩ hp ↦ ?_
  obtain ⟨hμν, hp⟩ := mem_plaquettesIn.1 hp
  have h1 : ∀ σ, x + unit n σ ≠ x := fun σ h ↦ by
    simpa [unit] using congrFun h σ
  have h2 : x + unit n μ ≠ x + unit n ν := fun h ↦ by
    simpa [unit, Pi.single_eq_of_ne hμν.ne] using congrFun h μ
  have h3 : ({x, x + unit n μ, x + unit n ν} : Finset (Site n)) ⊆ E := by
    refine subset_trans (fun w hw ↦ ?_) hp
    simp only [plaqCorners, mem_insert, mem_singleton] at hw ⊢
    tauto
  have := (card_le_card h3).trans_lt hE
  rw [card_eq_three.2 ⟨_, _, _, (h1 μ).symm, (h1 ν).symm, h2, rfl⟩] at this
  exact lt_irrefl _ this

omit [NeZero N] in
/-- **The plaquettes of the average of a straight extension in two blocks are trivial** (Core, the
proof of `cor:axial-straight`: hypothesis (i) for the reference field): for a field `W` of
`T^{(i+1)}` and two of its points `a`, `b`, the plaquettes of `M^i(Q^{s*}_{i+1} W)` with corners
in the blocks of order one of `a` and `b` are `0`: such a plaquette is trivial or a plaquette of
`W` (`plaqDev_gridExt_le`), and no plaquette of `W` has its corners among two points. -/
theorem plaqDev_fieldAverage_straightExt_eq_zero {S : Scales} (hr : G.IsLogRadius r) {i : ℕ}
    (hi : i + 1 ≤ S.k) (W : GField G (S.cellNum (i + 1))) (a b : Site (S.cellNum (i + 1)))
    {z : Site (S.cellNum i)} {μ ν : Fin 4}
    (hz : ∀ w ∈ plaqCorners z μ ν,
      parent (S.cells i (by omega)) (S.cells (i + 1) hi) w = a ∨
      parent (S.cells i (by omega)) (S.cells (i + 1) hi) w = b) :
    (plaqDev (fieldAverage S hr i (by omega) (straightExt S (i + 1) hi W)) (z, μ, ν) : ℝ) = 0 := by
  have hdvd := S.cells_side_dvd_cells (Nat.le_of_succ_le hi) hi i.le_succ
  have hE : plaquettesIn ({a, b} : Finset (Site (S.cellNum (i + 1)))) = ∅ :=
    plaquettesIn_eq_empty_of_card_lt (by have := S.three_le_cellNum_succ hi; omega)
      (card_le_two.trans_lt (by norm_num))
  refine le_antisymm ?_ (NNReal.coe_nonneg _)
  rw [(fieldAverage_straightExt S hr i.le_succ hi W).1]
  refine plaqDev_gridExt_le (S.cellsOn i.le_succ hi) (E := ({a, b} : Finset _)) le_rfl
    (fun p hp ↦ absurd (hE ▸ hp) (notMem_empty p)) fun w hw ↦ ?_
  have hc : (S.cellsOn i.le_succ hi).cubeOf w =
      parent (S.cells i (by omega)) (S.cells (i + 1) hi) w :=
    (Scales.cubeOf_cellsOn i.le_succ hi w).trans (CubeGrid.cubeOf_centre_eq_parent hdvd w)
  exact mem_insert.2 ((hz w hw).imp hc.trans fun h ↦ mem_singleton.2 (hc.trans h))

/-- **`lem:axial-smallness` at the bonds in one block, with the trivial reference field** (Core,
the case "Bonds in one block" of the proof, for the rules `ax` and `m`): there are numbers
`C_ax ≥ 0` and `c_ax > 0`, depending on `G`, `r_G` and `L` only, such that for a rule `𝔱` which is
`ax` or `m`, every gauge field `V` of `T^{(i)}`, `i + 1 ≤ k`, every `0 ≤ α₀ ≤ c_ax` and every
point `ỹ` of `T^{(i+1)}`: if the plaquettes of `V` with corners in the block `B¹(ỹ)` are at most
`α₀ L⁻²` and the transports `V_𝔱(ỹ, z)` to the points `z` of the block are `1`, then
`‖V(b) - 1‖ ≤ C_ax α₀` for every bond `b` of `T^{(i)}` with both ends in the block.

For a bond with both ends in one block, the Core's proof compares `V` with the reference field
through the transports and the plaquettes in that block only: it uses the hypotheses (i) and (ii)
of the lemma on the one block, and neither (iii) nor the neighbouring block.  This is that case
with the reference field `1`, whose plaquettes and transports are trivial.  The Core's `C_ax` is
`59 √N`.

It is `exists_norm_mul_inv_sub_one_le_of_transport_eq`, the same case for two fields `V₀` and `V`,
at `V₀ = 1`. -/
theorem exists_norm_sub_one_le_of_transport_eq_one (hr : G.IsLogRadius r) (hG : G.LieInput)
    (L : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ c : ℝ, 0 < c ∧ ∀ ⦃S : Scales⦄, S.L = L → ∀ 𝔱 : TransportRule G S,
      𝔱 = TransportRule.ax G S ∨ 𝔱 = TransportRule.mean S hr hG → ∀ ⦃i : ℕ⦄ (hi : i + 1 ≤ S.k)
      (V : GField G (S.cellNum i)) ⦃α₀ : ℝ⦄, 0 ≤ α₀ → α₀ ≤ c → ∀ y₁ : Site (S.cellNum (i + 1)),
      (∀ (z : Site (S.cellNum i)) (μ ν : Fin 4), (∀ w ∈ plaqCorners z μ ν,
          parent (S.cells i (by omega)) (S.cells (i + 1) hi) w = y₁) →
        (plaqDev V (z, μ, ν) : ℝ) ≤ α₀ * ((S.L : ℝ) ^ 2)⁻¹) →
      (∀ z : Site (S.cellNum i),
          parent (S.cells i (by omega)) (S.cells (i + 1) hi) z = y₁ →
        𝔱.transport i hi V z = 1) →
      ∀ (ρ : Fin 4) (z : Site (S.cellNum i)),
        parent (S.cells i (by omega)) (S.cells (i + 1) hi) z = y₁ →
        parent (S.cells i (by omega)) (S.cells (i + 1) hi) (z + unit _ ρ) = y₁ →
        ‖(((V ρ z : G.carrier) : GLN) : Mat) - 1‖ ≤ C * α₀ := by
  obtain ⟨c, hc, H⟩ := exists_norm_mul_inv_sub_one_le_of_transport_eq hr hG L
  refine ⟨59 * Real.sqrt N, by positivity, c, hc,
    fun S hS 𝔱 h𝔱 i hi V α₀ hα₀ hα y₁ hP htr ρ z hz hz' ↦ ?_⟩
  have h1 : ∀ z : Site (S.cellNum i), 𝔱.transport i hi 1 z = 1 := by
    rcases h𝔱 with rfl | rfl
    · exact TransportRule.ax_transport_one hi
    · exact TransportRule.mean_transport_one hr hG hi
  have h := H hS 𝔱 h𝔱 hi 1 V hα₀ hα y₁
    (fun z μ ν _ ↦ by rw [plaqDev_one, NNReal.coe_zero]; positivity) hP
    (fun z hz ↦ (htr z hz).trans (h1 z).symm) ρ z hz hz'
  simpa using h

/-- **`lem:axial-smallness` between two blocks, with the reference field of `cor:axial-straight`**
(Core, the case "Bonds between the blocks" of the proof, for the rules `ax` and `m`): there are
numbers `C_ax ≥ 0` and `c_ax > 0`, depending on `G`, `r_G` and `L` only, such that for a rule `𝔱`
which is `ax` or `m`, every gauge field `V` of `T^{(i)}`, `i + 1 ≤ k`, every `0 ≤ α₀ ≤ c_ax` and
every bond `c̃ = (ρ, ỹ)` of `T^{(i+1)}`: if the plaquettes of `V` with corners in
`B¹(ỹ) ∪ B¹(ỹ + e_ρ)` are at most `α₀ L⁻²` and the transports `V_𝔱` from `ỹ` and from `ỹ + e_ρ` to
the points of their blocks are `1`, then `‖V(b) - M(V)(c̃)‖ ≤ C_ax α₀` for every bond `b` of
`T^{(i)}` from `B¹(ỹ)` to `B¹(ỹ + e_ρ)`.

It is the lemma (`exists_norm_mul_inv_sub_one_le_of_transport_eq_of_stepAverage`) with `α₁ = 0` and
the field `V₀` which is `1` on the bonds inside the blocks of order one and `M(V)` on the bonds
between them, the average `M^i(Q^{s*}_{i+1} M(V))` of a straight extension: its plaquettes in the
two blocks are trivial (`plaqDev_fieldAverage_straightExt_eq_zero`), its transports are those of the
trivial field, and `M(V₀) = M(V)` (`fieldAverage_straightExt_self`).  The Core's `C_ax` is
`59 √N`. -/
theorem exists_norm_sub_stepAverage_le_of_transport_eq_one (hr : G.IsLogRadius r)
    (hG : G.LieInput) (L : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ c : ℝ, 0 < c ∧ ∀ ⦃S : Scales⦄, S.L = L → ∀ 𝔱 : TransportRule G S,
      𝔱 = TransportRule.ax G S ∨ 𝔱 = TransportRule.mean S hr hG → ∀ ⦃i : ℕ⦄ (hi : i + 1 ≤ S.k)
      (V : GField G (S.cellNum i)) ⦃α₀ : ℝ⦄, 0 ≤ α₀ → α₀ ≤ c →
      ∀ (ρ : Fin 4) (y₁ : Site (S.cellNum (i + 1))),
      (∀ (z : Site (S.cellNum i)) (μ ν : Fin 4), (∀ w ∈ plaqCorners z μ ν,
          parent (S.cells i (by omega)) (S.cells (i + 1) hi) w = y₁ ∨
          parent (S.cells i (by omega)) (S.cells (i + 1) hi) w =
            y₁ + unit (S.cellNum (i + 1)) ρ) →
        (plaqDev V (z, μ, ν) : ℝ) ≤ α₀ * ((S.L : ℝ) ^ 2)⁻¹) →
      (∀ z : Site (S.cellNum i),
          parent (S.cells i (by omega)) (S.cells (i + 1) hi) z = y₁ ∨
          parent (S.cells i (by omega)) (S.cells (i + 1) hi) z =
            y₁ + unit (S.cellNum (i + 1)) ρ →
        𝔱.transport i hi V z = 1) →
      ∀ z : Site (S.cellNum i),
        parent (S.cells i (by omega)) (S.cells (i + 1) hi) z = y₁ →
        parent (S.cells i (by omega)) (S.cells (i + 1) hi) (z + unit _ ρ) =
          y₁ + unit (S.cellNum (i + 1)) ρ →
        ‖(((V ρ z : G.carrier) : GLN) : Mat) -
          (((stepAverage S hr i hi V ρ y₁ : G.carrier) : GLN) : Mat)‖ ≤ C * α₀ := by
  obtain ⟨c, hc, H⟩ := exists_norm_mul_inv_sub_one_le_of_transport_eq_of_stepAverage hr hG L
  refine ⟨59 * Real.sqrt N, by positivity, c, hc,
    fun S hS 𝔱 h𝔱 i hi V α₀ hα₀ hα ρ y₁ hP htr z hz hz' ↦ ?_⟩
  have h𝔱1 : 𝔱.TransportsOne := by
    rcases h𝔱 with rfl | rfl
    · exact TransportRule.ax_transportsOne
    · exact TransportRule.mean_transportsOne hr hG
  -- the reference field: the average of the straight extension of `M(V)`
  obtain ⟨W, hW⟩ : ∃ W, stepAverage S hr i hi V = W := ⟨_, rfl⟩
  obtain ⟨V₀, hV₀⟩ : ∃ V₀, fieldAverage S hr i (by omega) (straightExt S (i + 1) hi W) = V₀ :=
    ⟨_, rfl⟩
  have hM : stepAverage S hr i hi V₀ = W := by
    rw [← hV₀, ← fieldAverage_succ_eq_stepAverage, fieldAverage_straightExt_self]
  have htr₀ : ∀ w : Site (S.cellNum i), 𝔱.transport i hi V₀ w = 1 := fun w ↦
    (𝔱.transport_congr i hi V₀ 1 w ((S.eqOnBlock_iff hi).2 fun σ u hu hu' ↦ by
      rw [← hV₀]
      exact fieldAverage_straightExt_eq_one_of_parent_eq hr le_rfl hi W (hu'.trans hu.symm))).trans
      (h𝔱1 i hi w)
  have hval : V₀ ρ z = W ρ y₁ := by
    rw [← hV₀, ← fieldAverage_succ_straightExt_eq_of_parent_eq hr le_rfl hi W hz hz',
      fieldAverage_straightExt_self]
  have h := H hS 𝔱 h𝔱 hi V₀ V (α₁ := 0) hα₀ (by rwa [add_zero]) ρ y₁
    (fun w μ ν hw ↦ by
      rw [← hV₀, plaqDev_fieldAverage_straightExt_eq_zero hr hi W _ _ hw]
      positivity) hP
    (fun w hw ↦ (htr w hw).trans (htr₀ w).symm) (by rw [hM, hW, mul_inv_cancel]; simp)
    ρ z (Or.inl hz) (Or.inr hz')
  rw [add_zero, hval] at h
  rw [hW]
  exact (LatticeKappa.norm_mul_inv_sub_one'' (G.unitary _ (Subtype.prop _))).symm.trans_le h

/-! ### The averages inside a union of blocks -/

/-- **`cor:axial-straight`: the averages inside two blocks of a field in the axial gauge** (Core,
for the rules `𝔱 ∈ {ax, m}` of `def:transports`), on a union of blocks: there are numbers
`C_s ≥ 1` and `c_s > 0`, depending on `G`, `r_G` and `L` only, with the following property.  Let
`𝔱` be the rule `ax` or the rule `m`, let `j ≤ k`, let `R` be a union of blocks of points of
`T^{(j)}`, and let `U` be a gauge field whose plaquettes with
corners in `R` are at most `α (a₀/a_j)²`, `0 ≤ α ≤ c_s`, and such that `M^n(U)_𝔱(x_{n+1}, x_n) = 1`
for every chain in `R` and every `n < j`.  Then for `i ≤ j` and every bond `c` of `T^{(i)}` with
both ends in `R`,
`‖M^i(U)(c) - s(c)‖ ≤ C_s α`, where `s = M^i(Q^{s*}_j M^j(U))` is `1` at the bonds with both ends
in one block and `M^j(U)(c')` at the bonds from the block of `c'₋` to that of `c'₊`, for the bonds
`c'` of `T^{(j)}` (`fieldAverage_straightExt_apply`, `lem:chain-transport`(iii)).

The Core's statement is the case `R = B^j(c')` of the two blocks of a bond `c'` of `T^{(j)}`
(`Scales.bondCells`, `Scales.isUnion_bondCells`); its proof bounds each bond `c` through the
blocks of its two ends only, and so gives the statement for a union of blocks, which includes one
block.  The Core's numbers are `C_s = max {1, 4 C_ax}` and `c_s = min {c₂, c_ax / 2}`.

The proof is the Core's induction downwards on `i`, with the bound `σ_i α`,
`σ_i = σ_{i+1} + 2 C_ax L^{-2(j-i-1)} ≤ 4 C_ax` (`AxialStraight.sigma`): `lem:axial-smallness` on
`T^{(i)}` (`exists_norm_sub_one_le_of_transport_eq_one`,
`exists_norm_sub_stepAverage_le_of_transport_eq_one`) with `α₀ = 2 α L^{-2(j-i-1)}`, the
plaquettes of `M^i(U)` being at most `2 α L^{-2(j-i)}` by `prop:regular-averages`(ii)
(`plaqDev_fieldAverage_le_two_mul_pow_of_le`) and its transports trivial by the hypothesis on
the chains (`TransportRule.chainStep_centre_self`). -/
theorem exists_norm_fieldAverage_sub_straightExt_le (hr : G.IsLogRadius r) (hG : G.LieInput)
    (L : ℕ) :
    ∃ Cs : ℝ, 1 ≤ Cs ∧ ∃ cs : ℝ, 0 < cs ∧ ∀ ⦃S : Scales⦄, S.L = L → ∀ 𝔱 : TransportRule G S,
      𝔱 = TransportRule.ax G S ∨ 𝔱 = TransportRule.mean S hr hG → ∀ ⦃j : ℕ⦄ (hj : j ≤ S.k)
      ⦃R : Finset (Site S.size)⦄, (S.cells j hj).IsUnion R → ∀ (U : GField G S.size) ⦃α : ℝ⦄,
      0 ≤ α → α ≤ cs →
      (∀ x ν ρ, plaqCorners x ν ρ ⊆ R →
        (plaqDev U (x, ν, ρ) : ℝ) ≤ α * (S.spacing 0 / S.spacing j) ^ 2) →
      (∀ x ∈ R, ∀ n < j, 𝔱.chainStep hr U n x = 1) →
      ∀ ⦃i : ℕ⦄ (hij : i ≤ j) (ρ : Fin 4) (y : Site (S.cellNum i)),
        (S.cells i (hij.trans hj)).centre y ∈ R →
        (S.cells i (hij.trans hj)).centre (y + unit _ ρ) ∈ R →
        ‖(((fieldAverage S hr i (hij.trans hj) U ρ y : G.carrier) : GLN) : Mat) -
          (((fieldAverage S hr i (hij.trans hj)
            (straightExt S j hj (fieldAverage S hr j hj U)) ρ y : G.carrier) : GLN) : Mat)‖ ≤
          Cs * α := by
  obtain ⟨C₁, hC₁, c₁, hc₁, H₁⟩ := exists_norm_sub_one_le_of_transport_eq_one hr hG L
  obtain ⟨C₂, hC₂, c₂, hc₂, H₂⟩ :=
    exists_norm_sub_stepAverage_le_of_transport_eq_one hr hG L
  obtain ⟨C, hC, h₁C, h₂C⟩ : ∃ C : ℝ, 0 ≤ C ∧ C₁ ≤ C ∧ C₂ ≤ C :=
    ⟨max C₁ C₂, hC₁.trans (le_max_left _ _), le_max_left _ _, le_max_right _ _⟩
  obtain ⟨c₀, hc₀, h₁c, h₂c⟩ : ∃ c₀ : ℝ, 0 < c₀ ∧ c₀ ≤ c₁ ∧ c₀ ≤ c₂ :=
    ⟨min c₁ c₂, lt_min hc₁ hc₂, min_le_left _ _, min_le_right _ _⟩
  rcases Nat.lt_or_ge L 3 with hL | hL
  · exact ⟨1, le_rfl, 1, one_pos, fun S hS ↦ absurd S.three_le_L (by omega)⟩
  refine ⟨max 1 (4 * C), le_max_left _ _, min (regAvgSmallConst G r L) (c₀ / 2),
    lt_min (regAvgSmallConst_pos G hr.pos (by omega)) (half_pos hc₀), ?_⟩
  intro S hS 𝔱 h𝔱 j hj R hR U α hα hαc hplaq hchain i hij ρ y hy hy'
  subst hS
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = ((S.L : ℝ) ^ 2)⁻¹ := ⟨_, rfl⟩
  have hL3 : (3 : ℝ) ≤ S.L := by exact_mod_cast S.three_le_L
  have hq0 : 0 ≤ q := hq ▸ by positivity
  have hq1 : q ≤ 1 := hq ▸ inv_le_one_of_one_le₀ (by nlinarith)
  obtain ⟨W, hW⟩ : ∃ W, fieldAverage S hr j hj U = W := ⟨_, rfl⟩
  rw [hW]
  -- the induction of the Core, on `k = j - i`
  have key : ∀ (k i : ℕ) (hij : i ≤ j), j - i = k → ∀ (ρ : Fin 4) (y : Site (S.cellNum i)),
      (S.cells i (hij.trans hj)).centre y ∈ R →
      (S.cells i (hij.trans hj)).centre (y + unit _ ρ) ∈ R →
      ‖(((fieldAverage S hr i (hij.trans hj) U ρ y : G.carrier) : GLN) : Mat) -
        (((fieldAverage S hr i (hij.trans hj) (straightExt S j hj W) ρ y : G.carrier) : GLN) :
          Mat)‖ ≤ AxialStraight.sigma C S.L k * α := by
    intro k
    induction k with
    | zero =>
      intro i hij hk ρ y _ _
      obtain rfl : i = j := by omega
      rw [fieldAverage_straightExt_self, hW, sub_self, norm_zero, AxialStraight.sigma, zero_mul]
    | succ k ih =>
      intro i hij hk ρ y hy hy'
      have hi : i + 1 ≤ j := by omega
      have hik : i + 1 ≤ S.k := hi.trans hj
      have hdvd := S.cells_side_dvd_cells (hij.trans hj) hik i.le_succ
      have hR₁ : (S.cells (i + 1) hik).IsUnion R :=
        hR.of_dvd (S.cells_side_dvd_cells hik hj hi)
      -- a point of `T^{(i)}` lies in `R` iff its point of `T^{(i+1)}` does
      have hdown : ∀ (w : Site (S.cellNum i)) (c : Site (S.cellNum (i + 1))),
          parent (S.cells i (hij.trans hj)) (S.cells (i + 1) hik) w = c →
          ((S.cells i (hij.trans hj)).centre w ∈ R ↔ (S.cells (i + 1) hik).centre c ∈ R) :=
        fun w c h ↦ h ▸ hR₁.centre_mem_iff_centre_parent_mem hdvd w
      obtain ⟨α₀, hα₀e⟩ : ∃ a : ℝ, a = 2 * α * q ^ k := ⟨_, rfl⟩
      have hα₀ : 0 ≤ α₀ := hα₀e ▸ by positivity
      have hα₀c : α₀ ≤ c₀ := by
        have h₁ : α * q ^ k ≤ α := mul_le_of_le_one_right hα (pow_le_one₀ hq0 hq1)
        have h₂ := hαc.trans (min_le_right _ _)
        rw [hα₀e]
        linarith
      -- the plaquettes of `M^i(U)` in `R`, by `prop:regular-averages`(ii)
      have hpl : ∀ z μ ν, (∀ w ∈ plaqCorners z μ ν, (S.cells i (hij.trans hj)).centre w ∈ R) →
          (plaqDev (fieldAverage S hr i (hij.trans hj) U) (z, μ, ν) : ℝ) ≤
            α₀ * ((S.L : ℝ) ^ 2)⁻¹ := fun z μ ν hz ↦
        (plaqDev_fieldAverage_le_two_mul_pow_of_le hr hj hR hij hα (hαc.trans (min_le_left _ _))
          hplaq (z, μ, ν) fun x hx ↦ by
            obtain ⟨w, hw, rfl⟩ := DomainSeq.exists_centre_eq_of_mem_plaqCornerSites hx
            exact hz w hw).trans_eq (by rw [hk, hα₀e, hq, pow_succ]; ring)
      -- the transports of `M^i(U)` in `R`, by the axial gauge
      have htr : ∀ z : Site (S.cellNum i), (S.cells i (hij.trans hj)).centre z ∈ R →
          𝔱.transport i hik (fieldAverage S hr i (hij.trans hj) U) z = 1 :=
        fun z hz ↦ (𝔱.chainStep_centre_self hr U hik z).symm.trans (hchain _ hz i (by omega))
      obtain ⟨y₁, hy₁⟩ : ∃ y₁ : Site (S.cellNum (i + 1)),
          parent (S.cells i (hij.trans hj)) (S.cells (i + 1) hik) y = y₁ := ⟨_, rfl⟩
      have hy₁R : (S.cells (i + 1) hik).centre y₁ ∈ R := (hdown y y₁ hy₁).1 hy
      have hσ := AxialStraight.sigma_nonneg (L := S.L) hC k
      rw [AxialStraight.sigma, ← hq]
      rcases CubeGrid.parent_add_unit hdvd y ρ with hp | hp
      · -- both ends in one block of order one: `s = 1`
        have h := H₁ rfl 𝔱 h𝔱 hik (fieldAverage S hr i (hij.trans hj) U) hα₀ (hα₀c.trans h₁c) y₁
          (fun z μ ν hz ↦ hpl z μ ν fun w hw ↦ (hdown w y₁ (hz w hw)).2 hy₁R)
          (fun z hz ↦ htr z ((hdown z y₁ hz).2 hy₁R)) ρ y hy₁ (hp.trans hy₁)
        rw [fieldAverage_straightExt_eq_one_of_parent_eq hr hi hj W hp, OneMemClass.coe_one,
          Units.val_one]
        calc _ ≤ C₁ * α₀ := h
          _ ≤ C * α₀ := mul_le_mul_of_nonneg_right h₁C hα₀
          _ ≤ AxialStraight.sigma C S.L k * α + C * α₀ :=
            le_add_of_nonneg_left (mul_nonneg hσ hα)
          _ = (AxialStraight.sigma C S.L k + 2 * C * q ^ k) * α := by rw [hα₀e]; ring
      · -- the ends in two blocks of order one: `s(b) = s(c̃)`, and the induction for `c̃`
        have hp' : parent (S.cells i (hij.trans hj)) (S.cells (i + 1) hik)
            (y + unit _ ρ) = y₁ + unit (S.cellNum (i + 1)) ρ :=
          hp.trans (congrArg (· + unit (S.cellNum (i + 1)) ρ) hy₁)
        have hy₁R' : (S.cells (i + 1) hik).centre (y₁ + unit (S.cellNum (i + 1)) ρ) ∈ R :=
          (hdown _ _ hp').1 hy'
        have h := H₂ rfl 𝔱 h𝔱 hik (fieldAverage S hr i (hij.trans hj) U) hα₀ (hα₀c.trans h₂c) ρ y₁
          (fun z μ ν hz ↦ hpl z μ ν fun w hw ↦ (hz w hw).elim
            (fun h ↦ (hdown w _ h).2 hy₁R) fun h ↦ (hdown w _ h).2 hy₁R')
          (fun z hz ↦ htr z (hz.elim (fun h ↦ (hdown z _ h).2 hy₁R)
            fun h ↦ (hdown z _ h).2 hy₁R')) y hy₁ hp'
        rw [← fieldAverage_succ_eq_stepAverage] at h
        have hIH := ih (i + 1) hi (by omega) ρ y₁ hy₁R hy₁R'
        rw [fieldAverage_succ_straightExt_eq_of_parent_eq hr hi hj W hy₁ hp'] at hIH
        calc _ ≤ _ + _ := norm_sub_le_norm_sub_add_norm_sub _
              (((fieldAverage S hr (i + 1) hik U ρ y₁ : G.carrier) : GLN) : Mat) _
          _ ≤ C₂ * α₀ + AxialStraight.sigma C S.L k * α := add_le_add h hIH
          _ ≤ C * α₀ + AxialStraight.sigma C S.L k * α := by
            gcongr
          _ = (AxialStraight.sigma C S.L k + 2 * C * q ^ k) * α := by rw [hα₀e]; ring
  exact (key (j - i) i hij rfl ρ y hy hy').trans (mul_le_mul_of_nonneg_right
    ((AxialStraight.sigma_le C S.L hC (by linarith) _).trans (le_max_right _ _)) hα)

/-- **`cor:axial-straight` in the deviation of the tests**
(`exists_norm_fieldAverage_sub_straightExt_le`, `bondDeviation_le_ofReal_iff_norm_sub_le`): in the
setting of the corollary, on a union `R` of blocks of points of `T^{(j)}`, the average `M^i(U)`
deviates from `M^i(Q^{s*}_j M^j(U))` by at most `C_s α` at the bonds of `T^{(i)}` with both ends
in `R`, `i ≤ j`. -/
theorem exists_bondDeviation_fieldAverage_straightExt_le (hr : G.IsLogRadius r) (hG : G.LieInput)
    (L : ℕ) :
    ∃ Cs : ℝ, 1 ≤ Cs ∧ ∃ cs : ℝ, 0 < cs ∧ ∀ ⦃S : Scales⦄, S.L = L → ∀ 𝔱 : TransportRule G S,
      𝔱 = TransportRule.ax G S ∨ 𝔱 = TransportRule.mean S hr hG → ∀ ⦃j : ℕ⦄ (hj : j ≤ S.k)
      ⦃R : Finset (Site S.size)⦄, (S.cells j hj).IsUnion R → ∀ (U : GField G S.size) ⦃α : ℝ⦄,
      0 ≤ α → α ≤ cs →
      (∀ x ν ρ, plaqCorners x ν ρ ⊆ R →
        (plaqDev U (x, ν, ρ) : ℝ) ≤ α * (S.spacing 0 / S.spacing j) ^ 2) →
      (∀ x ∈ R, ∀ n < j, 𝔱.chainStep hr U n x = 1) →
      ∀ ⦃i : ℕ⦄ (hij : i ≤ j) (c : Fin 4 × Site (S.cellNum i)),
        (S.cells i (hij.trans hj)).centre c.2 ∈ R →
        (S.cells i (hij.trans hj)).centre (c.2 + unit _ c.1) ∈ R →
        bondDeviation (fieldAverage S hr i (hij.trans hj) U)
          (fieldAverage S hr i (hij.trans hj) (straightExt S j hj (fieldAverage S hr j hj U))) c ≤
          ENNReal.ofReal (Cs * α) := by
  obtain ⟨Cs, hCs, cs, hcs, H⟩ := exists_norm_fieldAverage_sub_straightExt_le hr hG L
  exact ⟨Cs, hCs, cs, hcs, fun S hS 𝔱 h𝔱 j hj R hR U α hα hαc hplaq hchain i hij c hc hc' ↦
    (bondDeviation_le_ofReal_iff_norm_sub_le (mul_nonneg (zero_le_one.trans hCs) hα)).2
      (H hS 𝔱 h𝔱 hj hR U hα hαc hplaq hchain hij c.1 c.2 hc hc')⟩

end WilsonLoop

end CoreLean
