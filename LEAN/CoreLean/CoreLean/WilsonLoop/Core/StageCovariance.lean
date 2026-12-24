import CoreLean.WilsonLoop.Core.BoundaryDataCovariance
import CoreLean.WilsonLoop.Core.MinimalSequenceDepth
import CoreLean.WilsonLoop.Core.StageLocality

/-!
# The covariance of the localised data of the stages under the groups `𝒢_j`

The proof of `lem:stage-invariance`(i) in the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`) says
that the transformation `ũ` of `u ∈ 𝒢_j` is constant on the blocks of the determining partition,
that "the data transforms at its sites by covariance of the averages", and that the transports of
the axial gauge are conjugated; `lem:problem-covariance` and the uniqueness in the axial gauge then
give the covariance of the localised minimiser `U^{(l)}_{n,X}`.  This file proves the first two
facts for the data of `U^{(l)}_{n,X}` (`IsSmallOld.stageLocalData`), with the action of `𝒢_j` by
`ũ` on all scales (`Label.stageGaugeTransform`):

* where the localised problem on `X` reads them (`Data.EqOnProblem`), the data of `U^{(l)}_{n,X}`
  at `W^{ũ}` are those at `W` transformed by `ũ`, for every `j < n` and every `l`;
* so are the data of the plaquettes of the layers, which the regularity reads, if `2L ≤ 27 M_c`;
  the regularity of the data of `U^{(l)}_{n,X}` is then invariant;
* for `h + l ≤ j`, `ũ` preserves the axial gauge of the localised sequence.

`lem:stage-invariance`(i) and (iii) follow in `Core/StageInvariance.lean`.

## The geometry

At a bond of a layer of the localised sequence `{Ω^{(l)}_i ∩ Ω_i(X)}` which is not a bond of the
layer of the sequence `{Ω^{(l)}_i}` the data of `U^{(l)}_{n,X}` are the averages
`M^i(Q^{s*}_n V_n)`, which `ũ` does not move; there `ũ` must be `1` at both ends.  Such a bond has
an end in `Ω^{(l)}_{i+1} \ Ω_{i+1}(X)`, near the boundary of `X` (the remark after
`def:minimal-sequence`, `subset_minimalDomain_of_distGE_two_mul`, with `M₁ ≤ M_c`), while `ũ` is
`1` off `W_j^{∼5}`, which lies at a distance `2 M R_{j+1} a_{j+1}` from the complement of
`X ⊇ W_j^{∼8}` (`lem:preparatory-geometry`(iv): `W_j^{∼8} ⊂ X^{∼-2}`); `M ≥ L² M_c` compares the
two distances (`IsSmallOld.oldNbhd_subset_minimalDomain`).  The axial gauge is preserved because
`ũ` is constant on the cells of `T^{(j)}` and `1` on `Ω_{j+1}`, which contains the domain of the
index `j + 1` of the localised sequence for `h + l ≤ j` (`stageBlockGauge_eq_one_of_mem_Ω`).

## Main statements

* `CoreLean.WilsonLoop.Label.IsSmallOld.oldNbhd_subset_minimalDomain`: `W_j^{∼k} ⊂ Ω_{i+1}(X)` for
  `i ≤ j`, `h ≤ j < n`.
* `CoreLean.WilsonLoop.Label.stageBlockGauge_eq_one_of_mem_Ω`,
  `.stageBlockGauge_eq_one_of_lt_oldOrder`,
  `.IsSmallOld.stageBlockGauge_centre_eq_one_of_notMem_minimalDomain`,
  `.IsSmallOld.stageBlockGauge_eq_one_of_notMem_bondsIn`: where `ũ` is `1`.
* `CoreLean.WilsonLoop.Label.IsSmallOld.eqOnProblem_stageLocalData_stageGaugeTransform`: the data
  of `U^{(l)}_{n,X}` at `W^{ũ}` agree with those at `W` transformed by `ũ` where the problem reads
  them.
* `CoreLean.WilsonLoop.Label.IsSmallOld.isRegularData_stageLocalData_stageGaugeTransform_iff`,
  `.isStageRegular_stageGaugeTransform`: the regularity of the data of `U^{(l)}_{n,X}` is invariant
  under `𝒢_j`, for every `j < n`.
* `CoreLean.WilsonLoop.Label.IsSmallOld.isAxialGauge_gauge_stageBlockGauge`: `ũ` preserves the
  axial gauge of the localised sequence `l`, `h + l ≤ j`.
* `CoreLean.WilsonLoop.Label.IsSmallOld.extend_gauge_stageBlockGauge`: a field on `X` continued by a
  background and then transformed by `ũ` is the transformed field continued by the same background.
* `CoreLean.WilsonLoop.TransportRule.gaugeFixingWeight_gauge_of_blockCentre`,
  `CoreLean.WilsonLoop.bondsDeviation_gauge`: the gauge fixing is invariant under a transformation
  constant on the blocks of order one, and the largest deviation of two fields under a common
  transformation (for `lem:stage-invariance`(iii), the weights `𝗀_iψ_i`, `i < j`).

## Implementation notes

* The covariance of the data and of the regularity hold for every `j < n` and every `l`: for
  `j < h + l` the data do not move (`IsSmallOld.stageLocalData_stageGaugeTransform_of_lt`), and the
  statements here do not separate the cases.  Only the axial gauge needs `h + l ≤ j`.
* `TransportRule.gaugeFixingWeight_gauge_of_blockCentre` and `bondsDeviation_gauge` belong next to
  `TransportRule.gaugeFixingWeight` (`Core/StepWeights.lean`) and `bondDeviation_gauge`
  (`Core/DeviationTest.lean`), modules with many downstream modules.

## References

* Core, `lem:stage-invariance`(i) and its proof, `lem:problem-covariance`, `lem:average`(iii),
  `lem:preparatory-geometry`(iv), `def:minimal-sequence` and the remark after it,
  `def:localised-sequence`, `def:successive-sequences`(iii), `def:regular-data`,
  `def:axial-gauge`.
-/

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-! ### Two invariances of the pieces of the weights -/

section Pieces

variable {G : GaugeGroup N}

/-- **The largest deviation of two gauge fields on a set of bonds is invariant under a common gauge
transformation** (`bondDeviation_gauge`). -/
theorem bondsDeviation_gauge {m : ℕ} (B : Finset (Fin 4 × Site m)) (V W : GField G m)
    (u : Site m → G.carrier) : bondsDeviation B (V.gauge u) (W.gauge u) = bondsDeviation B V W :=
  sup_congr rfl fun b _ ↦ bondDeviation_gauge V W u b

section GaugeFixingWeight

variable {S : Scales} (𝔱 : TransportRule G S) {j : ℕ} {hj : j + 1 ≤ S.k}
  (P : Finset (S.cells (j + 1) hj).Idx) (V : GField G (S.cellNum j))
  {u : Site (S.cellNum j) → G.carrier}

/-- **A transport `V(y, z)` is conjugated by a gauge transformation which has the same value at `z`
and at the centre `y` of its block** (Core, `def:transports`). -/
theorem TransportRule.coe_transport_gauge_of_blockCentre {z : Site (S.cellNum j)}
    (hu : u (S.blockCentre j hj z) = u z) :
    ((𝔱.transport j hj (V.gauge u) z : G.carrier) : GLN) =
      (u z : GLN) * 𝔱.transport j hj V z * (u z : GLN)⁻¹ := by
  rw [𝔱.transport_gauge, hu]
  simp

/-- **`𝐆(𝖯, V)` is invariant under the gauge transformations which are constant on the blocks of the
points of `𝖯'`** (Core, `eq:gauge-fixing-function`): the traces of the transports are. -/
theorem TransportRule.gaugeFixingFunction_gauge_of_blockCentre
    (hu : ∀ z ∈ S.offCentrePoints j hj P, u (S.blockCentre j hj z) = u z) :
    𝔱.gaugeFixingFunction j hj P (V.gauge u) = 𝔱.gaugeFixingFunction j hj P V :=
  sum_congr rfl fun z hz ↦ by
    rw [𝔱.coe_transport_gauge_of_blockCentre V (hu z hz)]
    simp only [ntr, Units.val_mul]
    rw [Matrix.trace_mul_cycle, Units.inv_mul, Matrix.one_mul]

/-- **`χ_Ax(𝖯, V)` is invariant under the gauge transformations which are constant on the blocks of
the points of `𝖯'`** (Core, `eq:gauge-fixing-function`): the operator norm is invariant under
conjugation by unitary matrices. -/
theorem TransportRule.axialCutoff_gauge_of_blockCentre (ε : ℝ)
    (hu : ∀ z ∈ S.offCentrePoints j hj P, u (S.blockCentre j hj z) = u z) :
    𝔱.axialCutoff j hj ε P (V.gauge u) = 𝔱.axialCutoff j hj ε P V :=
  prod_congr rfl fun z hz ↦ by
    have h : (((𝔱.transport j hj (V.gauge u) z : G.carrier) : GLN) : Mat) - 1 =
        Ad (u z : GLN) ((((𝔱.transport j hj V z : G.carrier) : GLN) : Mat) - 1) := by
      rw [𝔱.coe_transport_gauge_of_blockCentre V (hu z hz)]
      simp only [Ad, Units.val_mul, mul_sub, sub_mul, mul_one, Units.mul_inv]
    simp only [Set.indicator, Set.mem_ofPred_eq, h, SmallPlaquettes.norm_Ad_unitary G (u z).2,
      Pi.one_apply]

/-- **The weight of the gauge fixing is invariant under the gauge transformations which are constant
on the blocks of the points of `𝖯'`** (Core, `def:transports`, `eq:gauge-fixing-function`, the proof
of `lem:stage-invariance`(iii): "for `i < j` the transformation is constant on each block of the
fixing at `i`; it conjugates its tree transports"). -/
theorem TransportRule.gaugeFixingWeight_gauge_of_blockCentre [CompactSpace G.carrier] (g ε : ℝ)
    (P : Finset (S.cells (j + 1) hj).Idx) (V : GField G (S.cellNum j))
    (hu : ∀ z ∈ S.offCentrePoints j hj P, u (S.blockCentre j hj z) = u z) :
    𝔱.gaugeFixingWeight j hj g ε P (V.gauge u) = 𝔱.gaugeFixingWeight j hj g ε P V := by
  rw [gaugeFixingWeight, gaugeFixingWeight, 𝔱.axialCutoff_gauge_of_blockCentre P V ε hu,
    𝔱.gaugeFixingFunction_gauge_of_blockCentre P V hu]

end GaugeFixingWeight

end Pieces

namespace Label

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {G : GaugeGroup N}

/-! ### Where `ũ` is `1` -/

section Support

variable {P : OperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}

/-- **`ũ` of a stage `j` is constant on the cells of `T^{(i)}`, `i ≤ j`**: its value at a point is
its value at the centre of the cell of `T^{(i)}` of the point. -/
theorem stageBlockGauge_centre_cubeOf {i j : ℕ} (hi : i ≤ C.k) {hj : j < n} (hij : i ≤ j)
    (v : ℓ.stageGaugeSites P X j hj → G.carrier) (x : Site C.size) :
    ℓ.stageBlockGauge P X j hj v ((C.cells i hi).centre ((C.cells i hi).cubeOf x)) =
      ℓ.stageBlockGauge P X j hj v x := by
  simp only [stageBlockGauge, CubeGrid.blockConst]
  rw [Scales.cubeOf_centre_cubeOf hi (hj.trans_le ℓ.ord_le).le hij]

/-- **`ũ` is `1` for `j < h`**: then `D_j = ∅` (`stageDomain_eq_empty_of_lt`), and `𝖯_j` is
empty. -/
theorem stageBlockGauge_eq_one_of_lt_oldOrder {j : ℕ} {hj : j < n} (hjh : j < P.oldOrder n)
    (u : ℓ.stageGaugeSites P X j hj → G.carrier) (x : Site C.size) :
    ℓ.stageBlockGauge P X j hj u x = 1 :=
  stageBlockGauge_eq_one_of_notMem_of_isUnion CubeGrid.isUnion_empty
    (by rw [stageDomain_eq_empty_of_lt hjh, empty_inter]) u (notMem_empty x)

/-- **`ũ` is `1` on `Ω_{j+1}`**: the points of `𝖯_j` lie in `D_j`, which does not meet `Ω_{j+1}`,
a union of cells of `T^{(j+1)}`. -/
theorem stageBlockGauge_eq_one_of_mem_Ω {j : ℕ} {hj : j < n}
    (u : ℓ.stageGaugeSites P X j hj → G.carrier) {x : Site C.size} (hx : x ∈ ℓ.Ω (j + 1)) :
    ℓ.stageBlockGauge P X j hj u x = 1 :=
  stageBlockGauge_eq_one_of_notMem_of_isUnion
    (ℓ.toDomainSeq.isUnion_cells (hj.trans_le ℓ.ord_le)).compl
    (fun _ hy ↦ mem_compl.2 (mem_sdiff.1 (mem_inter.1 (mem_inter.1 hy).1).2).2) u
    (fun h ↦ mem_compl.1 h hx)

namespace IsSmallOld

variable (hX : ℓ.IsSmallOld P X)
include hX

/-- **`W_j^{∼k}`, `k ≤ 8`, lies in the domains `Ω_{i+1}(X)`, `i ≤ j`, of the minimal sequence of
`X`** (Core, `lem:preparatory-geometry`(iv) and the remark after `def:minimal-sequence`), for
`h ≤ j < n`, `M₁ ≤ M_c` and `M ≥ L² M_c`: `W_j^{∼k}` lies at the distance `2 M R_{j+1} a_{j+1}` from
the complement of `W_j^{∼(k+2)} ⊂ X`, at least `2 (27 + L) M_c a_i`.  For `k = 8` it is
`D_j ⊂ Ω_{j+1}(X)` (`stageDomain_subset_oldNbhd`). -/
theorem oldNbhd_subset_minimalDomain {k : ℕ} (hk8 : k ≤ 8) (hL : 28 ≤ C.L) {eMc M₁ : ℕ}
    (hM₁ : M₁ ≤ C.L ^ eMc) (heMc : eMc + 2 ≤ C.eM) {i j : ℕ} (hhj : P.oldOrder n ≤ j)
    (hjn : j < n) (hij : i ≤ j) :
    ℓ.oldNbhd X j k ⊆
      minimalDomain C.toScales eMc M₁ ((C.pi n ℓ.ord_le).unionSites X) (i + 1) := by
  have hk : j + 1 ≤ C.k := hjn.trans_le ℓ.ord_le
  refine subset_minimalDomain_of_distGE_two_mul hM₁
    (by have := C.eM_le_mT; omega) ?_
  refine ((distGE_oldNbhd hjn k 2).symm).mono ?_
    (compl_subset_compl.2 (hX.oldNbhd_subset_unionSites hhj hjn (by omega))) Subset.rfl
  have hL28 : 27 + C.L ≤ C.L ^ 2 := by nlinarith
  have hM : (27 + C.L) * C.L ^ eMc ≤ C.M :=
    calc (27 + C.L) * C.L ^ eMc ≤ C.L ^ 2 * C.L ^ eMc := Nat.mul_le_mul_right _ hL28
      _ = C.L ^ (eMc + 2) := by ring
      _ ≤ C.M := Nat.pow_le_pow_right C.L_pos heMc
  have hR : C.L ^ (i + 1 - 1) ≤ C.R (j + 1) * C.L ^ (j + 1) :=
    (Nat.pow_le_pow_right C.L_pos (by omega)).trans
      (Nat.le_mul_of_pos_left _ (pow_pos C.L_pos _))
  calc 2 * (27 + C.L) * C.L ^ eMc * C.L ^ (i + 1 - 1)
      = 2 * ((27 + C.L) * C.L ^ eMc) * C.L ^ (i + 1 - 1) := by ring
    _ ≤ 2 * C.M * (C.R (j + 1) * C.L ^ (j + 1)) := by gcongr
    _ = 2 * (C.M * C.R (j + 1) * C.L ^ (j + 1)) := by ring

/-- **`ũ` is `1` at both ends of a bond of `T^{(i)}`, `i ≤ j`, with an end outside `Ω_{i+1}(X)`**
(Core, the proof of `lem:stage-invariance`(i)): `ũ` is `1` off `W_j^{∼5}`, the bonds of `T^{(i)}`
which meet `W_j^{∼5}` lie within `W_j^{∼6}` (`bondsMeeting_oldNbhd_subset_bondsWithin`), and
`W_j^{∼6} ⊂ Ω_{i+1}(X)` (`oldNbhd_subset_minimalDomain`). -/
theorem stageBlockGauge_centre_eq_one_of_notMem_minimalDomain (hL : 28 ≤ C.L) {eMc M₁ : ℕ}
    (hM₁ : M₁ ≤ C.L ^ eMc) (heMc : eMc + 2 ≤ C.eM) {i j : ℕ} (hij : i ≤ j) {hj : j < n}
    (u : ℓ.stageGaugeSites P X j hj → G.carrier) (hi : i ≤ C.k) {b : Fin 4 × Site (C.cellNum i)}
    (hb : (C.cells i hi).centre b.2 ∉
        minimalDomain C.toScales eMc M₁ ((C.pi n ℓ.ord_le).unionSites X) (i + 1) ∨
      (C.cells i hi).centre (b.2 + unit _ b.1) ∉
        minimalDomain C.toScales eMc M₁ ((C.pi n ℓ.ord_le).unionSites X) (i + 1)) :
    ℓ.stageBlockGauge P X j hj u ((C.cells i hi).centre b.2) = 1 ∧
      ℓ.stageBlockGauge P X j hj u ((C.cells i hi).centre (b.2 + unit _ b.1)) = 1 := by
  rcases lt_or_ge j (P.oldOrder n) with hjh | hjh
  · exact ⟨stageBlockGauge_eq_one_of_lt_oldOrder hjh u _,
      stageBlockGauge_eq_one_of_lt_oldOrder hjh u _⟩
  have hsub := hX.oldNbhd_subset_minimalDomain (k := 6) (by norm_num) hL hM₁ heMc hjh hj hij
  have hW : b ∉ C.bondsMeeting i hi (ℓ.oldNbhd X j 5) := fun hm ↦ by
    obtain ⟨h₁, h₂⟩ := Scales.mem_bondsWithin.1
      (bondsMeeting_oldNbhd_subset_bondsWithin hi (by omega) 5 hm)
    exact hb.elim (fun h ↦ h (hsub h₁)) fun h ↦ h (hsub h₂)
  rw [Scales.mem_bondsMeeting, not_or] at hW
  exact ⟨stageBlockGauge_eq_one_of_notMem_oldNbhd u hW.1,
    stageBlockGauge_eq_one_of_notMem_oldNbhd u hW.2⟩

/-- **`ũ` is `1` at both ends of a fine bond which is not a bond of `X`** (Core,
`lem:stage-invariance`): it is `1` off `X`, and `1` off `W_j^{∼5}`, which lies at the distance
`M R_{j+1} a_{j+1}` from the complement of `W_j^{∼6} ⊂ X`. -/
theorem stageBlockGauge_eq_one_of_notMem_bondsIn {j : ℕ} {hj : j < n}
    (u : ℓ.stageGaugeSites P X j hj → G.carrier) {b : Fin 4 × Site C.size}
    (hb : b ∉ bondsIn ((C.pi n ℓ.ord_le).unionSites X)) :
    ℓ.stageBlockGauge P X j hj u b.2 = 1 ∧
      ℓ.stageBlockGauge P X j hj u (b.2 + unit _ b.1) = 1 := by
  rcases lt_or_ge j (P.oldOrder n) with hjh | hjh
  · exact ⟨stageBlockGauge_eq_one_of_lt_oldOrder hjh u _,
      stageBlockGauge_eq_one_of_lt_oldOrder hjh u _⟩
  have hsep := distGE_oldNbhd (ℓ := ℓ) (X := X) hj 5 1
  have h6 := hX.oldNbhd_subset_unionSites (k := 6) hjh hj (by norm_num)
  have hpos : 0 < 1 * (C.M * C.R (j + 1) * C.L ^ (j + 1)) := by
    have := C.L_pos
    unfold CubeSystem.M CubeSystem.R
    positivity
  -- an end in `W_j^{∼5}` and the other end off `X` would be too far apart
  have key : ∀ x y : Site C.size, Blocks.dinf y x ≤ 1 → x ∉ (C.pi n ℓ.ord_le).unionSites X →
      ℓ.stageBlockGauge P X j hj u y = 1 := fun x y hyx hx ↦ by
    refine stageBlockGauge_eq_one_of_notMem_oldNbhd u fun hy ↦ ?_
    have h := hsep y hy x (mem_compl.2 fun h ↦ hx (h6 h))
    rw [Nat.sub_eq_zero_of_le hyx] at h
    exact absurd h (Nat.not_le.2 hpos)
  rw [mem_bondsIn, not_and_or] at hb
  rcases hb with hb | hb
  · exact ⟨hX.stageBlockGauge_eq_one_of_notMem_unionSites u hb,
      key _ _ (dinf_add_unit _ _) hb⟩
  · refine ⟨key _ _ ?_ hb, hX.stageBlockGauge_eq_one_of_notMem_unionSites u hb⟩
    rw [Blocks.dinf_comm]
    exact dinf_add_unit _ _

/-- **A field on `X` continued by a background and transformed by `ũ` is the transformed field
continued by the same background**: `ũ` is `1` at both ends of the bonds which are not bonds of
`X` (`stageBlockGauge_eq_one_of_notMem_bondsIn`), where the background is read
(`SupportField.extend_gauge`). -/
theorem extend_gauge_stageBlockGauge {j : ℕ} {hj : j < n}
    (u : ℓ.stageGaugeSites P X j hj → G.carrier)
    (U : SupportField G ((C.pi n ℓ.ord_le).unionSites X)) (B : GField G C.size) :
    (U.gauge (ℓ.stageBlockGauge P X j hj u)).extend B =
      (U.extend B).gauge (ℓ.stageBlockGauge P X j hj u) := by
  rw [← SupportField.extend_gauge]
  refine SupportField.extend_congr_background (fun b hb ↦ ?_) _
  obtain ⟨h₁, h₂⟩ := hX.stageBlockGauge_eq_one_of_notMem_bondsIn u hb
  change B b.1 b.2 = _ * B b.1 b.2 * _⁻¹
  rw [h₁, h₂, one_mul, inv_one, mul_one]

end IsSmallOld

end Support

/-! ### The gauge fixing of an earlier stage -/

section GaugeFixing

variable {P : OperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx} [CompactSpace G.carrier]
  (𝔫 : StageNumbers C G)

/-- **`𝗀_i` is invariant under `𝒢_j`, `i < j`** (Core, the proof of `lem:stage-invariance`(iii):
"for `i < j` the transformation is constant on each block of the fixing at `i`"): on the scale `i`
the action is the transform by `ũ`, constant on the cells of `T^{(j)}` and so on the blocks of
order one of `T^{(i)}` (`TransportRule.gaugeFixingWeight_gauge_of_blockCentre`). -/
theorem stageGaugeFixing_stageGaugeTransform_of_lt {i : ℕ}
    (hi : i < n) {j : ℕ} {hj : j < n} (hij : i < j)
    (u : ℓ.stageGaugeSites P X j hj → G.carrier) (W : Data G C.toScales) :
    ℓ.stageGaugeFixing P X 𝔫 i hi
        (ℓ.stageGaugeTransform P X j hj u W) =
      ℓ.stageGaugeFixing P X 𝔫 i hi W := by
  have hk : i + 1 ≤ C.k := hi.trans_le ℓ.ord_le
  rw [stageGaugeFixing, stageGaugeFixing, stageGaugeTransform,
    Data.gauge_apply_of_le _ _ (by omega)]
  refine 𝔫.𝔱.gaugeFixingWeight_gauge_of_blockCentre _ _ _ _ fun z _ ↦ ?_
  rw [Scales.blockCentre, stageBlockGauge_centre_cubeOf _ hij.le]
  exact (congrArg (fun c ↦ ℓ.stageBlockGauge P X j hj u
      ((C.cells (i + 1) hk).centre c))
    (CubeGrid.cubeOf_centre_eq_parent (Scales.cells_side_dvd_cells _ _ i.le_succ) z).symm).trans
    (stageBlockGauge_centre_cubeOf hk hij u _)

end GaugeFixing

/-! ### The data of the localised configurations -/

namespace IsSmallOld

variable {P : ROperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}
  (hX : ℓ.IsSmallOld P.toOperationParams X) (hL : 28 ≤ C.L) [CompactSpace G.carrier]
  (𝔫 : StageNumbers C G)

/-- **On a bond of the layer of the sequence `l`, the data of `U^{(l)}_{n,X}` at `W^{ũ}` are those
at `W` transformed by `ũ`**: there they are the data `W` themselves. -/
theorem stageLocalData_stageGaugeTransform_apply_of_mem_layerBonds {l j : ℕ} {hj : j < n}
    (u : ℓ.stageGaugeSites P.toOperationParams X j hj → G.carrier) (W : Data G C.toScales)
    {i : ℕ} (hi : i ≤ C.k) {b : Fin 4 × Site (C.cellNum i)}
    (hb : b ∈ (hX.stageSeq hL l).layerBonds i hi) :
    hX.stageLocalData hL 𝔫 l (ℓ.stageGaugeTransform P.toOperationParams X j hj u W) i b.1 b.2 =
      (hX.stageLocalData hL 𝔫 l W).gauge (ℓ.stageBlockGauge P.toOperationParams X j hj u) i b.1
        b.2 := by
  rw [hX.stageLocalData_of_mem hL 𝔫 hi hb, stageGaugeTransform, Data.gauge_apply_of_le _ _ hi,
    Data.gauge_apply_of_le _ _ hi]
  change _ * W i b.1 b.2 * _ = _ * hX.stageLocalData hL 𝔫 l W i b.1 b.2 * _
  rw [hX.stageLocalData_of_mem hL 𝔫 hi hb]

/-- **At a bond at both of whose ends `ũ` is `1`, the data of `U^{(l)}_{n,X}` at `W^{ũ}` are those
at `W` transformed by `ũ`**: both are those at `W`, `ũ` being `1` on the scale `n > j` of the
averages `M^i(Q^{s*}_n V_n)` (`stageGaugeTransform_apply_of_lt`). -/
theorem stageLocalData_stageGaugeTransform_apply_of_eq_one {l j : ℕ} {hj : j < n}
    (u : ℓ.stageGaugeSites P.toOperationParams X j hj → G.carrier) (W : Data G C.toScales)
    {i : ℕ} (hi : i ≤ C.k) {b : Fin 4 × Site (C.cellNum i)}
    (h₁ : ℓ.stageBlockGauge P.toOperationParams X j hj u ((C.cells i hi).centre b.2) = 1)
    (h₂ : ℓ.stageBlockGauge P.toOperationParams X j hj u
      ((C.cells i hi).centre (b.2 + unit _ b.1)) = 1) :
    hX.stageLocalData hL 𝔫 l (ℓ.stageGaugeTransform P.toOperationParams X j hj u W) i b.1 b.2 =
      (hX.stageLocalData hL 𝔫 l W).gauge (ℓ.stageBlockGauge P.toOperationParams X j hj u) i b.1
        b.2 := by
  rw [Data.gauge_apply_eq_self _ hi h₁ h₂]
  by_cases hb : b ∈ (hX.stageSeq hL l).layerBonds i hi
  · rw [hX.stageLocalData_of_mem hL 𝔫 hi hb, hX.stageLocalData_of_mem hL 𝔫 hi hb]
    exact Data.gauge_apply_eq_self W hi h₁ h₂
  · rw [hX.stageLocalData_of_notMem hL 𝔫 hi hb, hX.stageLocalData_of_notMem hL 𝔫 hi hb,
      stageGaugeTransform_apply_of_lt u W hj]

/-- **At a bond of `T^{(i)}` which meets the domain `Ω^{(l)}_i ∩ Ω_i(X)` of the localised sequence
and has no end in its next domain, the data of `U^{(l)}_{n,X}` at `W^{ũ}` are those at `W`
transformed by `ũ`** (Core, the proof of `lem:stage-invariance`(i): "the data transforms at its
sites by covariance of the averages"), for every `j < n` and every `l`.  Either the bond is a bond
of the layer `i` of the sequence `l`, or it has an end in `Ω^{(l)}_{i+1} \ Ω_{i+1}(X)`; then
`i > j` and `ũ` is `1` at the centres of the cells of `T^{(i)}`, or `i ≤ j` and `ũ` is `1` at both
ends (`stageBlockGauge_centre_eq_one_of_notMem_minimalDomain`). -/
theorem stageLocalData_stageGaugeTransform_apply {l j : ℕ} {hj : j < n}
    (u : ℓ.stageGaugeSites P.toOperationParams X j hj → G.carrier) (W : Data G C.toScales)
    {i : ℕ} (hi : i ≤ C.k) {b : Fin 4 × Site (C.cellNum i)}
    (hb : b ∈ C.bondsMeeting i hi ((hX.stageLocalSeq hL 𝔫 l).Ω i))
    (hb₁ : (C.cells i hi).centre b.2 ∉ (hX.stageLocalSeq hL 𝔫 l).Ω (i + 1))
    (hb₂ : (C.cells i hi).centre (b.2 + unit _ b.1) ∉ (hX.stageLocalSeq hL 𝔫 l).Ω (i + 1)) :
    hX.stageLocalData hL 𝔫 l (ℓ.stageGaugeTransform P.toOperationParams X j hj u W) i b.1 b.2 =
      (hX.stageLocalData hL 𝔫 l W).gauge (ℓ.stageBlockGauge P.toOperationParams X j hj u) i b.1
        b.2 := by
  by_cases hl : b ∈ (hX.stageSeq hL l).layerBonds i hi
  · exact hX.stageLocalData_stageGaugeTransform_apply_of_mem_layerBonds hL 𝔫 u W hi hl
  rcases lt_or_ge j i with hji | hij
  · exact hX.stageLocalData_stageGaugeTransform_apply_of_eq_one hL 𝔫 u W hi
      (stageBlockGauge_centre_of_lt u hji hi _) (stageBlockGauge_centre_of_lt u hji hi _)
  have hin : i + 1 ≤ n := by omega
  have hΩ : (hX.stageLocalSeq hL 𝔫 l).Ω (i + 1) = (hX.stageSeq hL l).Ω (i + 1) ∩
      minimalDomain C.toScales 𝔫.cubeTest.eMc 𝔫.cubeTest.M₁ ((C.pi n ℓ.ord_le).unionSites X)
        (i + 1) :=
    DomainSeq.localisedSeq_Ω_of_le hin
  have hmeet : b ∈ C.bondsMeeting i hi ((hX.stageSeq hL l).Ω i) :=
    Scales.bondsMeeting_mono (DomainSeq.localisedSeq_Ω_subset i) hb
  have hcut : (C.cells i hi).centre b.2 ∉ minimalDomain C.toScales 𝔫.cubeTest.eMc 𝔫.cubeTest.M₁
        ((C.pi n ℓ.ord_le).unionSites X) (i + 1) ∨
      (C.cells i hi).centre (b.2 + unit _ b.1) ∉ minimalDomain C.toScales 𝔫.cubeTest.eMc
        𝔫.cubeTest.M₁ ((C.pi n ℓ.ord_le).unionSites X) (i + 1) := by
    rw [DomainSeq.mem_layerBonds, not_and, not_and_or, not_not, not_not] at hl
    rw [hΩ, mem_inter, not_and] at hb₁ hb₂
    exact (hl (Scales.mem_bondsMeeting.1 hmeet)).imp hb₁ hb₂
  obtain ⟨h₁, h₂⟩ := hX.stageBlockGauge_centre_eq_one_of_notMem_minimalDomain hL 𝔫.M₁_le
    𝔫.eMc_add_two_le hij u hi hcut
  exact hX.stageLocalData_stageGaugeTransform_apply_of_eq_one hL 𝔫 u W hi h₁ h₂

/-- **The data of `U^{(l)}_{n,X}` at `W^{ũ}` agree with those at `W` transformed by `ũ` where the
localised problem on `X` reads them** (Core, the proof of `lem:stage-invariance`(i)), for every
`j < n` and every `l`: on the bonds of its layers (`stageLocalData_stageGaugeTransform_apply`), and
off the bonds of `X`, where `ũ` is `1` at both ends (`stageBlockGauge_eq_one_of_notMem_bondsIn`). -/
theorem eqOnProblem_stageLocalData_stageGaugeTransform (l : ℕ) {j : ℕ} {hj : j < n}
    (u : ℓ.stageGaugeSites P.toOperationParams X j hj → G.carrier) (W : Data G C.toScales) :
    (hX.stageLocalData hL 𝔫 l (ℓ.stageGaugeTransform P.toOperationParams X j hj u W)).EqOnProblem
      (hX.stageLocalSeq hL 𝔫 l) ((C.pi n ℓ.ord_le).unionSites X)
      ((hX.stageLocalData hL 𝔫 l W).gauge (ℓ.stageBlockGauge P.toOperationParams X j hj u)) := by
  refine ⟨⟨fun i hi b hb _ _ ↦ ?_⟩, fun b hb ↦ ?_⟩
  · obtain ⟨hm, h₁, h₂⟩ := (DomainSeq.mem_layerBonds _).1 hb
    exact hX.stageLocalData_stageGaugeTransform_apply hL 𝔫 u W hi (Scales.mem_bondsMeeting.2 hm)
      h₁ h₂
  · obtain ⟨h₁, h₂⟩ := hX.stageBlockGauge_eq_one_of_notMem_bondsIn u hb
    rw [Data.background_apply, Data.background_apply]
    refine hX.stageLocalData_stageGaugeTransform_apply_of_eq_one hL 𝔫 u W (Nat.zero_le _)
      (b := (b.1, b.2.cast C.cellNum_zero.symm)) ?_ ?_
    · exact (congrArg (ℓ.stageBlockGauge P.toOperationParams X j hj u)
        (C.centre_cells_zero_cast b.2)).trans h₁
    · exact (congrArg (ℓ.stageBlockGauge P.toOperationParams X j hj u)
        (C.centre_cells_zero_cast_add_unit b.2 b.1)).trans h₂

/-- **On the bonds of the plaquettes of the layers of the localised sequence, the data of the
plaquettes of the data of `U^{(l)}_{n,X}` at `W^{ũ}` are those at `W` transformed by `ũ`** (Core,
`def:regular-data`, the proof of `lem:stage-invariance`(i)), for every `j < n` and every `l`, if
`2L ≤ 27 M_c`.  At a bond which meets the domain of the layer the datum is the data
(`stageLocalData_stageGaugeTransform_apply`); at the others it is the average `M` of the data of the
layer below on the blocks of the bond, which lie in that layer (`DomainSeq.bondCells_subset_sdiff`),
where the data agree in the same way. -/
theorem eqOnBondsIn_dataPlaqField_stageLocalData_stageGaugeTransform
    (hRM : 2 * C.L ≤ 27 * C.L ^ 𝔫.cubeTest.eMc) (l : ℕ) {j : ℕ} {hj : j < n}
    (u : ℓ.stageGaugeSites P.toOperationParams X j hj → G.carrier) (W : Data G C.toScales)
    {i : ℕ} (hi : i ≤ C.k) {p : Site (C.cellNum i) × Fin 4 × Fin 4}
    (hp : p ∈ (hX.stageLocalSeq hL 𝔫 l).layerPlaquettes i hi) :
    EqOnBondsIn (plaqCorners p.1 p.2.1 p.2.2)
      (dataPlaqField 𝔫.cubeTest.hr (hX.stageLocalSeq hL 𝔫 l)
        (hX.stageLocalData hL 𝔫 l (ℓ.stageGaugeTransform P.toOperationParams X j hj u W)) i hi)
      (dataPlaqField 𝔫.cubeTest.hr (hX.stageLocalSeq hL 𝔫 l)
        ((hX.stageLocalData hL 𝔫 l W).gauge (ℓ.stageBlockGauge P.toOperationParams X j hj u))
        i hi) := by
  set D := hX.stageLocalSeq hL 𝔫 l
  obtain ⟨hlt, ⟨x, hxp, hxΩ⟩, hcorner⟩ := D.mem_layerPlaquettes.1 hp
  intro b hb
  obtain ⟨hb₁, hb₂⟩ := mem_bondsIn.1 hb
  have hc₁ := DomainSeq.centre_mem_plaqCornerSites_of_mem hi hb₁
  have hc₂ := DomainSeq.centre_mem_plaqCornerSites_of_mem hi hb₂
  by_cases hm : (C.cells i hi).centre b.2 ∈ D.Ω i ∨
      (C.cells i hi).centre (b.2 + unit _ b.1) ∈ D.Ω i
  · rw [dataPlaqField_apply_of_mem _ _ _ hi hm, dataPlaqField_apply_of_mem _ _ _ hi hm]
    exact hX.stageLocalData_stageGaugeTransform_apply hL 𝔫 u W hi (Scales.mem_bondsMeeting.2 hm)
      (hcorner _ hc₁) (hcorner _ hc₂)
  obtain _ | i := i
  · exact absurd (Or.inl (by rw [D.Ω_zero]; exact mem_univ _)) hm
  -- the corner of the plaquette in `Ω_{i+1}`, which both ends of the bond touch
  obtain ⟨q, rfl⟩ : ∃ q, (C.cells (i + 1) hi).centre q = x := by
    simp only [DomainSeq.plaqCornerSites, mem_insert, mem_singleton] at hxp
    rcases hxp with h | h | h | h <;> exact ⟨_, h.symm⟩
  have hne : p.2.1 ≠ p.2.2 := hlt.ne
  have hq₁ := DomainSeq.touch_of_mem_plaqCornerSites hne hc₁ hxp
  have hq₂ := DomainSeq.touch_of_mem_plaqCornerSites hne hc₂ hxp
  rw [not_or] at hm
  have hcells := D.bondCells_subset_sdiff hRM hi hm.1 hm.2 hxΩ hq₁ hq₂
  refine dataPlaqField_succ_apply_congr_of_notMem 𝔫.cubeTest.hr D hi (W := C.bondCells hi b)
    (CubeGrid.isUnion_unionSites _) (not_or.2 hm) ?_ ?_ fun c hc ↦ ?_
  · exact Scales.mem_bondCells.2 (Or.inl (CubeGrid.cubeOf_centre _))
  · exact Scales.mem_bondCells.2 (Or.inr (CubeGrid.cubeOf_centre _))
  obtain ⟨h₁, h₂⟩ := mem_bondsIn.1 hc
  have e₁ := mem_sdiff.1 (hcells (CubeGrid.mem_pointsIn.1 h₁))
  have e₂ := mem_sdiff.1 (hcells (CubeGrid.mem_pointsIn.1 h₂))
  exact congrArg Subtype.val (hX.stageLocalData_stageGaugeTransform_apply hL 𝔫 u W (by omega)
    (Scales.mem_bondsMeeting.2 (Or.inl e₁.1)) e₁.2 e₂.2)

/-- **The regularity of the data of `U^{(l)}_{n,X}` is invariant under `𝒢_j`** (Core, the proof of
`lem:stage-invariance`(iii): "the regularity tests are invariant"), on the support `X` and with
every constant, for every `j < n` and every `l`, if `2L ≤ 27 M_c`: the data of the plaquettes of the
layers are those of the data at `W` transformed by `ũ`
(`eqOnBondsIn_dataPlaqField_stageLocalData_stageGaugeTransform`), and the regularity is gauge
invariant (`isRegularData_gauge_iff`). -/
theorem isRegularData_stageLocalData_stageGaugeTransform_iff
    (hRM : 2 * C.L ≤ 27 * C.L ^ 𝔫.cubeTest.eMc) (l : ℕ) {j : ℕ} {hj : j < n}
    (u : ℓ.stageGaugeSites P.toOperationParams X j hj → G.carrier) (W : Data G C.toScales)
    (ε : ℝ) :
    IsRegularData 𝔫.cubeTest.hr (hX.stageLocalSeq hL 𝔫 l) ((C.pi n ℓ.ord_le).unionSites X)
        (hX.stageLocalData hL 𝔫 l (ℓ.stageGaugeTransform P.toOperationParams X j hj u W)) ε ↔
      IsRegularData 𝔫.cubeTest.hr (hX.stageLocalSeq hL 𝔫 l) ((C.pi n ℓ.ord_le).unionSites X)
        (hX.stageLocalData hL 𝔫 l W) ε :=
  (isRegularData_congr fun _ hi _ hp ↦
    hX.eqOnBondsIn_dataPlaqField_stageLocalData_stageGaugeTransform hL 𝔫 hRM l u W hi hp).trans
    (isRegularData_gauge_iff _ _ _ _ _ _)

/-- **`U^{(l)}_{n,X}` is defined at `W^{ũ}` iff it is defined at `W`**, for every `j < n` and every
`l`, if `2L ≤ 27 M_c` (`isRegularData_stageLocalData_stageGaugeTransform_iff`); for `j < h + l`
with no condition (`isStageRegular_stageGaugeTransform_of_lt`, `Core/StageInvariance.lean`). -/
theorem isStageRegular_stageGaugeTransform (hRM : 2 * C.L ≤ 27 * C.L ^ 𝔫.cubeTest.eMc) (l : ℕ)
    {j : ℕ} {hj : j < n} (u : ℓ.stageGaugeSites P.toOperationParams X j hj → G.carrier)
    (W : Data G C.toScales) :
    hX.IsStageRegular hL 𝔫 l (ℓ.stageGaugeTransform P.toOperationParams X j hj u W) ↔
      hX.IsStageRegular hL 𝔫 l W :=
  hX.isRegularData_stageLocalData_stageGaugeTransform_iff hL 𝔫 hRM l u W _

/-- **`ũ` preserves the axial gauge of the localised sequence `l`, `h + l ≤ j`** (Core, the proof
of `lem:stage-invariance`(i): "the transports of the axial gauge are conjugated within each
block"): by `DomainSeq.IsAxialGauge.gauge` it suffices that `ũ` take the same value at the centres
of the cells of `T^{(m+1)}` and `T^{(m)}` of a point `x` of `Ω_{m+1}`.  For `m < j` both lie in
the cell of `T^{(j)}` of `x`, on which `ũ` is constant; for `m > j` `ũ` is `1` at both; for
`m = j`, `ũ` is `1` at the first and equals `ũ(x)` at the second, and `x` lies in the domain
`Ω^{(l)}_{j+1} = Ω_{j+1}` (`h + l ≤ j`), where `ũ` is `1` (`stageBlockGauge_eq_one_of_mem_Ω`). -/
theorem isAxialGauge_gauge_stageBlockGauge {l j : ℕ} {hj : j < n}
    (hlj : P.oldOrder n + l ≤ j) (u : ℓ.stageGaugeSites P.toOperationParams X j hj → G.carrier)
    {F : GField G C.size}
    (hF : (hX.stageLocalSeq hL 𝔫 l).IsAxialGauge 𝔫.𝔱 𝔫.cubeTest.hr F) :
    (hX.stageLocalSeq hL 𝔫 l).IsAxialGauge 𝔫.𝔱 𝔫.cubeTest.hr
      (F.gauge (ℓ.stageBlockGauge P.toOperationParams X j hj u)) := by
  set D := hX.stageLocalSeq hL 𝔫 l
  refine hF.gauge fun x m hm ↦ ?_
  have hm1 : x ∈ D.Ω (m + 1) := (D.mem_toDomSeq_Ω).1 ((D.toDomSeq.mem_iff x (m + 1)).2 hm)
  have hk : m + 1 ≤ C.k := hm.trans_le (D.toDomSeq.sc_le x)
  rcases lt_or_ge m j with hmj | hjm
  · exact (stageBlockGauge_centre_cubeOf hk hmj u x).trans
      (stageBlockGauge_centre_cubeOf _ hmj.le u x).symm
  rcases eq_or_lt_of_le hjm with hjm | hjm
  · subst hjm
    have hx : x ∈ ℓ.Ω (j + 1) := by
      have := DomainSeq.localisedSeq_Ω_subset (j + 1) hm1
      rwa [stageSeq_Ω, stageΩ_of_gt (by omega)] at this
    exact (stageBlockGauge_centre_of_lt u (Nat.lt_succ_self _) hk _).trans
      ((stageBlockGauge_eq_one_of_mem_Ω u hx).symm.trans
        (stageBlockGauge_centre_cubeOf _ le_rfl u x).symm)
  · exact (stageBlockGauge_centre_of_lt u (by omega) hk _).trans
      (stageBlockGauge_centre_of_lt u hjm _ _).symm

end IsSmallOld

end Label

end WilsonLoop

end CoreLean
