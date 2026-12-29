module

public import CoreLean.WilsonLoop.Core.BoundaryFieldThird
public import CoreLean.WilsonLoop.Core.LocalReference
public import CoreLean.WilsonLoop.Core.OldRegionField
public import CoreLean.WilsonLoop.Core.ThirdInsideSurface
public import CoreLean.WilsonLoop.Core.ThirdInsideUnits

/-!
# The bounds of a move inside a treated component (`prop:third-inside`)

The first two identities of `eq:third-inside` are moves on the sequence of the box, the sequence of
the label localised to `Y_h = W_h^{∼3}`, for functions `B` on the bonds of its layers with the same
three sets of bonds: `B = 0` at the bonds with an end in `W_h^{∼1}`, `‖B‖ ≤ b°` at the bonds `𝐁₀` of
the layer `h` of the old sequence, and the set `S_+` of the others lies next to the complement of
`Y_h`.  This file derives from the first line of `eq:comparison` the bounds
`eq:third-inside-bounds` of such a move at the sites `Y_h^-` of `Y_h` at a distance of at least
`σ/8` from the complement of `Y_h`, `σ = M R_{h+1} a_{h+1}`, with the factor
`λ_j = L^{-16 max{h-j-2, 0}}`, and with the factor `e^{-δ₂ L M R_{h+1}/4}` of `b°` next to `W_h`.

## Main definitions

* `Label.boxHalfInner`: the set `Y_h^-`.
* `Label.IsInsideRow`: the bounds of the function `B` on the three sets of bonds.
* `Label.HasInsideBounds`: the first two lines of `eq:third-inside-bounds` with the sentences after
  them.

## Main statements

* `MinimiserConstants.IsLocalReferenceConstants.hasUnitGaugeOn_axialMinimiser`: the minimiser in the
  axial gauge has the gauges `eq:unit-gauge` of the units, by `lem:local-reference`(i).
* `Label.IsSmallOld.add_le_siteDist_boxHalfSeq`: the weighted distance from a site of `Y_h^-` to a
  site outside `W_h^{∼1}`, with the length which a path spends in the layers below `h`.
* `Label.IsSmallOld.hasInsideBounds`: the bounds of a move on the sequence of the box.

## Implementation notes

* **The sum over the bonds.**  The first line of `eq:comparison` is a sum over the bonds, so each of
  the three sets enters with its own bound and distance (`HasComparisonBounds.isMoveBoundAt`).
* **The unit gauge.**  The Hölder modulus is taken from the interior Schauder estimate, which needs
  a gauge in which the base is close to `1` on the cube `Q(x)`.  For a minimiser it is
  `lem:local-reference`(i), used at the numbers `c_R`, `C_R` for which it holds
  (`MinimiserConstants.IsLocalReferenceConstants`).

## References

* Core: `prop:third-inside`, `eq:third-inside-bounds`, `prop:comparison`, `lem:distance`(ii),
  `lem:local-reference`(i), `lem:reference-field`(i).
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

open Finset _root_.CoreLean.GaugeGroup

noncomputable section

namespace CoreLean

namespace WilsonLoop

open Blocks LatticeKappa

/-! ### The block size -/

/-- **The conditions on the block size `M_c`** of the estimates inside a treated component (Core,
`prop:third-inside`: "`M_c` is large"): from some exponent on, `27 L^m` is at least a given number
`ϱ` and the number `r₁(½, ½δ)` of `eq:summation`, and it makes the decay between two layers beat the
factor `L^{16}`. -/
theorem exists_blockSize {L : ℕ} (hL : 1 < L) (ϱ : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ m₀ : ℕ, ∀ m, m₀ ≤ m → ϱ ≤ ((27 * L ^ m : ℕ) : ℝ) ∧
      summationR1 L (1 / 2) (δ / 2) ≤ ((27 * L ^ m : ℕ) : ℝ) ∧
      16 * Real.log L ≤ δ / 2 * (1 - (L : ℝ)⁻¹) * ((27 * L ^ m : ℕ) : ℝ) := by
  have hL₁ : (1 : ℝ) < L := by exact_mod_cast hL
  have hθ : 0 < 1 - (L : ℝ)⁻¹ := sub_pos.2 (inv_lt_one_of_one_lt₀ hL₁)
  obtain ⟨m₀, hm₀⟩ := exists_nat_ge (max (max ϱ (summationR1 L (1 / 2) (δ / 2)))
    (16 * Real.log L / (δ / 2 * (1 - (L : ℝ)⁻¹))))
  refine ⟨m₀, fun m hm ↦ ?_⟩
  have h := hm₀.trans (Nat.cast_le (α := ℝ).2 (hm.trans ((Nat.lt_pow_self hL).le.trans
    (Nat.le_mul_of_pos_left (L ^ m) (by omega : 0 < 27)))))
  simp only [max_le_iff] at h
  exact ⟨h.1.1, h.1.2, (div_le_iff₀' (by positivity)).1 h.2⟩

/-! ### The gauges of the units of a minimiser -/

section UnitGauge

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} {L : ℕ}
  {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput}

/-- A reference cube can be formed for a sequence with smaller domains. This allows the
sequence to be truncated at the layer whose unit is used (Core, `lem:local-reference`(i)). -/
theorem MinimiserConstants.IsLocalReferenceConstants.hasUnitGaugeOn_of_subset {eMc : ℕ}
    {cR CR : ℝ} (h : K.IsLocalReferenceConstants hG eMc cR CR) {S : Scales} (hL : S.L = L)
    {e R : ℕ} {he : e ≤ S.mT} [NeZero R] {D : DomainSeq S e he R} (heMc : eMc ≤ e) (hR : 27 ≤ R)
    (hR₂ : K.R₂ * S.L ^ K.eM₁ ≤ S.L ^ eMc) {n : ℕ} (hn : n ≤ S.k) (hn₁ : 1 ≤ n)
    (hD : D.Ω (n + 1) = ∅) {eM : ℕ} (heM : eM + n ≤ S.mT + S.k) (hM : eMc + 2 ≤ eM)
    {W : Finset (Site S.size)} {a₀v a₁v B₃ : ℝ}
    {D₁ : DomainSeq S e he R} (hsubD : ∀ i, D.Ω i ⊆ D₁.Ω i)
    (H : D₁.MinimiserUniquenessHyp hr W hG a₀v a₁v B₃)
    (hB₃ : 0 ≤ B₃) {ε₁ : ℝ} (hε₁ : 0 ≤ ε₁) (hεa : ε₁ ≤ a₁v) (hεc : B₃ * ε₁ ≤ cR) {V : Data G S}
    (hV : IsRegularData hr D₁ W V ε₁) (𝔱 : TransportRule G S) {x : Site S.size}
    (hx : ∀ z, dinf z x ≤ 3 * S.L ^ (eM + n) → z ∈ W) :
    HasUnitGaugeOn G (S.spacing 0) (D.spacingAt x)
      ((axialMinimiser hr D₁ W hG 𝔱 a₀v a₁v V).extend 1).toConfig (D.unitCube x)
      (CR * (B₃ * ε₁)) := by
  have hL₁ := S.L_pos
  have hL₃ := S.three_le_L
  have he₁ : K.eM₁ ≤ eMc := by
    subst hL
    exact K.eM₁_le_of_mul_le hR₂
  set g := S.grid (eM + n) heM with hg
  have hgs : g.side = S.L ^ (eM + n) := rfl
  set Y₀ := g.unionSites {g.cubeOf x} with hY₀
  have hxY : x ∈ Y₀ := CubeGrid.mem_unionSites.2 (mem_singleton_self _)
  have hside : 2 * S.L ^ n ≤ g.side := by
    rw [hgs, pow_add]
    refine Nat.mul_le_mul_right _ ((by omega : 2 ≤ S.L).trans (Nat.le_self_pow (by omega) _))
  have hU {e' : ℕ} (he' : e' ≤ S.mT + S.k) (hle : e' ≤ eM + n) : (S.grid e' he').IsUnion Y₀ :=
    (CubeGrid.isUnion_unionSites _).of_dvd (Scales.grid_side_dvd _ _ hle)
  have hsub : g.enlargeSites 1 Y₀ ⊆ W := fun z hz ↦ hx z <| by
    obtain ⟨y, hy, hzy⟩ := mem_siteNbhd.1 (g.enlargeSites_subset_siteNbhd 1 Y₀ hz)
    have h₁ := CubeGrid.dinf_le_side_sub_one (g := g)
      ((mem_singleton.1 (CubeGrid.mem_unionSites.1 hy)))
    have h₂ := dinf_triangle z y x
    rw [← hgs]
    omega
  have key := h.isReferenceField_axialMinimiser hL (heMc := heMc.trans he)
    (𝔖 := D.localisedSetting eMc K.M₁ Y₀ (heMc.trans he) heMc hR n hn hD g hside) heMc hR hn hn₁
    (heM := heM) hM
    (DomainSeq.isRefinement_localisedSetting
      (CubeGrid.unionSites_mem_domainSites.2 (Cubes.isConn_singleton _)))
    ⟨by omega, DomainSeq.isSupport_localisedSetting (hU _ (by omega))
      (hg' := by omega) (fun _ ↦ hU _ (by omega)) K.M₁_pos hR₂⟩
    (W := W) hsub (fun i _ _ ↦ inter_subset_left.trans (hsubD i)) H hB₃ hε₁ hεa hεc hV 𝔱
    (F := (axialMinimiser hr D₁ W hG 𝔱 a₀v a₁v V).extend 1) (SupportField.restrict_extend _ _)
  exact (key.unitGauge x hxY).congr (EqOnBondsIn.mono
    (SupportField.eqOnBondsIn_toConfig_extend_restrict (g.enlargeSites 1 Y₀) _ 1).symm
    (DomainSeq.unitCube_subset_enlargeSites hD g hside hxY))

/-- **The minimiser in the axial gauge has the gauges of the units** (Core, `eq:unit-gauge` with
`lem:reference-field`(i), `lem:local-reference`(i)): let `{Ω_i}` be a sequence of the order `n ≥ 1`
and `U` its minimiser in the axial gauge on `W`, for data regular with a constant `ε₁`,
`B₃ε₁ ≤ c_R`.  At every site `x` for which `W` contains the sites within `3 M a_n` of `x`, there is
on the cube `Q(x)` a gauge in which `U` is close to `1` in the unit of `x`, with the constant
`C_R B₃ ε₁`.  The reference field is the restriction of `U` to the neighbourhood of the cube of
`π_n` which contains `x`. -/
theorem MinimiserConstants.IsLocalReferenceConstants.hasUnitGaugeOn_axialMinimiser {eMc : ℕ}
    {cR CR : ℝ} (h : K.IsLocalReferenceConstants hG eMc cR CR) {S : Scales} (hL : S.L = L)
    {e R : ℕ} {he : e ≤ S.mT} [NeZero R] {D : DomainSeq S e he R} (heMc : eMc ≤ e) (hR : 27 ≤ R)
    (hR₂ : K.R₂ * S.L ^ K.eM₁ ≤ S.L ^ eMc) {n : ℕ} (hn : n ≤ S.k) (hn₁ : 1 ≤ n)
    (hD : D.Ω (n + 1) = ∅) {eM : ℕ} (heM : eM + n ≤ S.mT + S.k) (hM : eMc + 2 ≤ eM)
    {W : Finset (Site S.size)} {a₀v a₁v B₃ : ℝ} (H : D.MinimiserUniquenessHyp hr W hG a₀v a₁v B₃)
    (hB₃ : 0 ≤ B₃) {ε₁ : ℝ} (hε₁ : 0 ≤ ε₁) (hεa : ε₁ ≤ a₁v) (hεc : B₃ * ε₁ ≤ cR) {V : Data G S}
    (hV : IsRegularData hr D W V ε₁) (𝔱 : TransportRule G S) {x : Site S.size}
    (hx : ∀ z, dinf z x ≤ 3 * S.L ^ (eM + n) → z ∈ W) :
    HasUnitGaugeOn G (S.spacing 0) (D.spacingAt x)
      ((axialMinimiser hr D W hG 𝔱 a₀v a₁v V).extend 1).toConfig (D.unitCube x)
      (CR * (B₃ * ε₁)) :=
  h.hasUnitGaugeOn_of_subset hL heMc hR hR₂ hn hn₁ hD heM hM (fun _ ↦ Subset.rfl)
    H hB₃ hε₁ hεa hεc hV 𝔱 hx

end UnitGauge

/-! ### The set `Y_h^-` and the weighted distances -/

namespace Label

variable {N : ℕ} {G : GaugeGroup N} {C : CubeSystem} {n : ℕ}

/-- **The set `Y_h^- ∩ W⁺`** (Core, `prop:third-inside`): the supported sites at a distance of
at least `σ/8` from the complement of `Y_h`, `σ = M R_{h+1} a_{h+1}`.

The Core names all of `Y_h^-`. By the convention after `def:successive-sequences` we read
the interior bounds on `Y_h^- ∩ W⁺` (MathePhysics#87). -/
def boxHalfInner (ℓ : Label C n) (P : OperationParams) (X : Finset (C.pi n ℓ.ord_le).Idx) :
    Finset (Site C.size) :=
  {x ∈ ℓ.oldNbhd X (P.oldOrder n) 3 ∩ ℓ.supportPlus | ∀ z ∉ ℓ.oldNbhd X (P.oldOrder n) 3,
    chainWidth C n P ≤ 8 * dinf x z}

variable {ℓ : Label C n} {P : ROperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}
  {𝔫 : StageNumbers C G}

/-- Membership in the supported interior of the half box.
The Core names all of `Y_h^-`. By the convention after `def:successive-sequences` we read
the interior bounds on `Y_h^- ∩ W⁺` (MathePhysics#87). -/
theorem mem_boxHalfInner {x : Site C.size} : x ∈ ℓ.boxHalfInner P.toOperationParams X ↔
    x ∈ ℓ.boxHalfSites P X ∧ ∀ z ∉ ℓ.oldNbhd X (P.oldOrder n) 3,
      chainWidth C n P.toOperationParams ≤ 8 * dinf x z :=
  mem_filter

namespace IsSmallOld

variable (hX : ℓ.IsSmallOld P.toOperationParams X) (hL : 28 ≤ C.L)
include hX

/-- **`W_h^{∼2} ∩ W⁺` lies in `Y_h^- ∩ W⁺`** (Core, `prop:third-inside`).

The Core names all of `Y_h^-`. By the convention after `def:successive-sequences` we read
the interior bounds on `Y_h^- ∩ W⁺` (MathePhysics#87). -/
theorem oldNbhd_two_subset_boxHalfInner :
    ℓ.oldNbhd X (P.oldOrder n) 2 ∩ ℓ.supportPlus ⊆ ℓ.boxHalfInner P.toOperationParams X := by
  intro x hx
  obtain ⟨hx₂, hs⟩ := mem_inter.1 hx
  exact mem_boxHalfInner.2 ⟨mem_inter.2 ⟨oldNbhd_mono (by norm_num) hx₂, hs⟩, fun _ hz ↦
    (hX.chainWidth_lt_dinf hx₂ hz).le.trans (Nat.le_mul_of_pos_left _ (by norm_num))⟩

include hL

omit hX in
variable (P) in
/-- The width `σ` against the numbers of the minimal sequences: `σ ≥ 28³ M_c a_h`. -/
private theorem width_bounds (𝔫 : StageNumbers C G) :
    21952 * (C.L ^ 𝔫.cubeTest.eMc * C.L ^ P.oldOrder n) ≤ chainWidth C n P.toOperationParams ∧
      C.L ^ P.oldOrder n ≤ C.L ^ 𝔫.cubeTest.eMc * C.L ^ P.oldOrder n :=
  ⟨(Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hL 3)).trans
    (pow_three_mul_le_chainWidth 𝔫.eMc_add_two_le),
    Nat.le_mul_of_pos_left _ (pow_pos C.L_pos _)⟩

/-- **The sites near `Y_h^-` outside `W_h` lie in the domain `Ω^h_h`** (Core, the proof of
`prop:third-inside`, the third fact about the sequence). -/
theorem mem_boxHalfSeq_Ω_oldOrder_of_dinf_le {x z : Site C.size}
    (hx : x ∈ ℓ.boxHalfInner P.toOperationParams X) (hxz : dinf x z ≤ 3 * C.L ^ P.oldOrder n)
    (hz : z ∉ ℓ.oldNbhd X (P.oldOrder n) 0) : z ∈ (ℓ.boxHalfSeq P X 𝔫).Ω (P.oldOrder n) := by
  obtain ⟨-, hd⟩ := mem_boxHalfInner.1 hx
  obtain ⟨hw, hq⟩ := width_bounds (n := n) P hL 𝔫
  have hdepth := minimalDepth_le_four_mul (S := C.toScales) (by omega) 𝔫.M₁_le (P.oldOrder n)
  rw [mul_assoc] at hdepth
  refine hX.mem_boxHalfSeq_Ω_oldOrder_of_distGE (by_contra fun h ↦ ?_) hz fun y hy ↦ ?_
  · have := hd z h
    have := pow_pos C.L_pos (P.oldOrder n)
    omega
  · have h₁ := hd y hy
    have h₂ := dinf_triangle x z y
    rw [dinf_comm z y] at h₂
    have := pow_pos C.L_pos (P.oldOrder n)
    omega

/-- **On `Y_h^-` the layers of the sequence of the box are those of the old sequence** (Core, the
proof of `prop:third-inside`: "by the second fact `j` is the index of the layer of the old sequence
at `x`"). -/
theorem sc_boxHalfSeq_of_mem_boxHalfInner {x : Site C.size}
    (hx : x ∈ ℓ.boxHalfInner P.toOperationParams X) :
    (ℓ.boxHalfSeq P X 𝔫).toDomSeq.sc x =
      (ℓ.toDomainSeq.truncate (P.oldOrder n)).toDomSeq.sc x := by
  obtain ⟨-, hd⟩ := mem_boxHalfInner.1 hx
  obtain ⟨hw, hq⟩ := width_bounds (n := n) P hL 𝔫
  have hdepth := minimalDepth_le_four_mul (S := C.toScales) (by omega) 𝔫.M₁_le (P.oldOrder n)
  rw [mul_assoc] at hdepth
  have hxm : x ∈ minimalDomain C.toScales 𝔫.cubeTest.eMc 𝔫.cubeTest.M₁
      (ℓ.oldNbhd X (P.oldOrder n) 3) (P.oldOrder n) := by
    refine mem_minimalDomain_of_distGE
      (Nat.add_le_add 𝔫.cubeTest.heMc (hX.oldOrder_lt.le.trans ℓ.ord_le))
      (distGE_singleton_right_iff.2 fun z hz ↦ ?_)
    have h₁ := hd z (mem_compl.1 hz)
    rw [dinf_comm] at h₁
    have := pow_pos C.L_pos (P.oldOrder n)
    omega
  have key : ∀ i, x ∈ (ℓ.boxHalfSeq P X 𝔫).Ω i ↔ x ∈ (ℓ.toDomainSeq.truncate (P.oldOrder n)).Ω i :=
    fun i ↦ by
      rcases le_or_gt i (P.oldOrder n) with hi | hi
      · rw [boxHalfSeq, DomainSeq.localisedSeq_Ω_of_le hi, DomainSeq.truncate_Ω_of_le hi,
          mem_inter, and_iff_left (minimalDomain_anti hi hxm)]
      · rw [boxHalfSeq, DomainSeq.localisedSeq_Ω_of_lt hi, DomainSeq.truncate_Ω_of_lt hi]
  refine ((ℓ.toDomainSeq.truncate (P.oldOrder n)).mem_sdiff_iff_eq_sc.1 ?_)
  have h := (ℓ.boxHalfSeq P X 𝔫).mem_sdiff_sc x
  rwa [mem_sdiff, key, key, ← mem_sdiff] at h

/-- **The weighted distance from `Y_h^-` to the bonds outside `W_h^{∼1}`** (Core, the proof of
`prop:third-inside`, with `lem:distance`(ii)): let `x ∈ Y_h^-` be in the layer `j` of the sequence
of the box, `z` a site of the cube `Q(x)` and `y ∉ W_h^{∼1}`.  If the centre of the block of `z` has
the distance `(d + 27 M_c) a_h` from `y`, then its weighted distance from `y` is at least
`d + (1 - L⁻¹) 27 M_c (h - j - 1)`: a path to `y` leaves `W_h`, which contains the layers below `h`,
and has the length `d` outside of it. -/
theorem add_le_siteDist_boxHalfSeq {x y z : Site C.size}
    (hx : x ∈ ℓ.boxHalfInner P.toOperationParams X) (hz : z ∈ (ℓ.boxHalfSeq P X 𝔫).unitCube x)
    (hy : y ∉ ℓ.oldNbhd X (P.oldOrder n) 1) {d : ℝ}
    (hd : (d + (27 * C.L ^ 𝔫.cubeTest.eMc : ℕ)) * (C.L : ℝ) ^ P.oldOrder n ≤
      dinf (SmallFieldBlocks.bc (ℓ.boxHalfSeq P X 𝔫).toDomSeq z) y) :
    d + (1 - (C.L : ℝ)⁻¹) * ((27 * C.L ^ 𝔫.cubeTest.eMc : ℕ) *
        ((P.oldOrder n - (ℓ.boxHalfSeq P X 𝔫).toDomSeq.sc x - 1 : ℕ) : ℝ)) ≤
      (ℓ.boxHalfSeq P X 𝔫).siteDist (SmallFieldBlocks.bc (ℓ.boxHalfSeq P X 𝔫).toDomSeq z) y := by
  set S := ℓ.boxHalfSeq P X 𝔫 with hS
  set h := P.oldOrder n with hh
  set m : ℝ := ((27 * C.L ^ 𝔫.cubeTest.eMc : ℕ) : ℝ) with hm
  have hm₀ : 0 ≤ m := Nat.cast_nonneg _
  have hLpos : (0 : ℝ) < C.L := by exact_mod_cast C.L_pos
  have hθ₀ : 0 ≤ 1 - (C.L : ℝ)⁻¹ := sub_nonneg.2 (inv_le_one_of_one_le₀ (by exact_mod_cast C.L_pos))
  have hθ₁ : 1 - (C.L : ℝ)⁻¹ ≤ 1 := sub_le_self _ (by positivity)
  have hd' : d + m ≤ dinf (SmallFieldBlocks.bc S.toDomSeq z) y / (C.L : ℝ) ^ h :=
    (le_div_iff₀ (by positivity)).2 hd
  have hΩ : S.Ω (h + 1) = ∅ := ℓ.boxHalfSeq_Ω_succ_oldOrder P X 𝔫
  have hzx := S.mem_unitCube.1 hz
  have hxh : S.toDomSeq.sc x ≤ h := DomainSeq.le_of_mem_Ω hΩ (mem_sdiff.1 (S.mem_sdiff_sc x)).1
  by_cases hzW : z ∈ ℓ.oldNbhd X h 0
  · -- `z` lies in the layer `i ≤ j + 1` of `W_h`
    rw [← hX.biUnion_oldLayer] at hzW
    obtain ⟨⟨i, hi⟩, -, hzi⟩ := mem_biUnion.1 hzW
    have hi : i ≤ h := Nat.lt_succ_iff.1 hi
    have hsc : S.toDomSeq.sc z = i := hX.sc_boxHalfSeq_of_mem_oldLayer hL hi hzi
    have hsucc : S.toDomSeq.sc z ≤ S.toDomSeq.sc x + 1 := by
      refine S.toDomSeq.sc_le_succ_of_dinf_le (Nat.cast_nonneg _) ?_
      rw [S.toDomSeq_RM, dinf_comm]
      refine (Nat.cast_le.2 hzx).trans ?_
      push_cast
      have : (1 : ℝ) ≤ (C.L : ℝ) ^ 𝔫.cubeTest.eMc := one_le_pow₀ (by exact_mod_cast C.L_pos)
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    obtain ⟨hbW, hbi⟩ := hX.bc_boxHalfSeq_mem_oldNbhd hL (𝔫 := 𝔫) hi hzi
    refine le_trans ?_ (S.dinf_div_pow_add_le_siteDist (hX.oldOrder_lt.le.trans ℓ.ord_le) hΩ
      (fun u hu v hv ↦ hX.mem_boxHalfSeq_Ω_oldOrder hL hu hv) hbW
      (fun h ↦ hy (oldNbhd_mono (Nat.zero_le 1) h)) hbi)
    have hnat : ((h - S.toDomSeq.sc x - 1 : ℕ) : ℝ) ≤ ((h - i - 1 : ℕ) : ℝ) + 1 := by
      exact_mod_cast (by omega : h - S.toDomSeq.sc x - 1 ≤ h - i - 1 + 1)
    calc d + (1 - (C.L : ℝ)⁻¹) * (m * ((h - S.toDomSeq.sc x - 1 : ℕ) : ℝ))
        ≤ d + (1 - (C.L : ℝ)⁻¹) * (m * (((h - i - 1 : ℕ) : ℝ) + 1)) := by gcongr
      _ = d + (1 - (C.L : ℝ)⁻¹) * m + (1 - (C.L : ℝ)⁻¹) * (m * ((h - i - 1 : ℕ) : ℝ)) := by ring
      _ ≤ _ := add_le_add ((add_le_add_right (mul_le_of_le_one_left hm₀ hθ₁) _).trans hd') le_rfl
  · -- `z` lies in the layer `h`, so that `j ≥ h - 1`
    have hpow : C.L ^ S.toDomSeq.sc x ≤ C.L ^ h := Nat.pow_le_pow_right C.L_pos hxh
    have hzΩ : z ∈ S.Ω h := hX.mem_boxHalfSeq_Ω_oldOrder_of_dinf_le hL hx
      (by rw [dinf_comm]; change _ ≤ 3 * C.L ^ h; omega) hzW
    have hsucc : h ≤ S.toDomSeq.sc x + 1 := by
      refine ((S.toDomSeq.mem_iff z h).1 hzΩ).trans
        (S.toDomSeq.sc_le_succ_of_dinf_le (Nat.cast_nonneg _) ?_)
      rw [S.toDomSeq_RM, dinf_comm]
      refine (Nat.cast_le.2 hzx).trans ?_
      push_cast
      have : (1 : ℝ) ≤ (C.L : ℝ) ^ 𝔫.cubeTest.eMc := one_le_pow₀ (by exact_mod_cast C.L_pos)
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    rw [show h - S.toDomSeq.sc x - 1 = 0 by omega, Nat.cast_zero, mul_zero, mul_zero, add_zero]
    exact ((le_add_of_nonneg_right hm₀).trans hd').trans (S.dinf_div_pow_le_siteDist hΩ _ _)

omit hX hL in
/-- The centre of the block of a site of `Q(x)` is within `3a_h` of `x`. -/
private theorem dinf_bc_le {x z : Site C.size} (hz : z ∈ (ℓ.boxHalfSeq P X 𝔫).unitCube x) :
    dinf x (SmallFieldBlocks.bc (ℓ.boxHalfSeq P X 𝔫).toDomSeq z) ≤ 3 * C.L ^ P.oldOrder n := by
  have hle (u : Site C.size) :
      C.L ^ (ℓ.boxHalfSeq P X 𝔫).toDomSeq.sc u ≤ C.L ^ P.oldOrder n :=
    Nat.pow_le_pow_right C.L_pos (DomainSeq.le_of_mem_Ω (ℓ.boxHalfSeq_Ω_succ_oldOrder P X 𝔫)
      (mem_sdiff.1 ((ℓ.boxHalfSeq P X 𝔫).mem_sdiff_sc u)).1)
  have h₁ := (ℓ.boxHalfSeq P X 𝔫).mem_unitCube.1 hz
  have h₂ := SmallFieldBlocks.dinf_bc_lt (ℓ.boxHalfSeq P X 𝔫).toDomSeq z
  have h₃ := dinf_triangle x z (SmallFieldBlocks.bc (ℓ.boxHalfSeq P X 𝔫).toDomSeq z)
  have h₄ := hle x
  have h₅ := hle z
  rw [dinf_comm] at h₁
  change _ < C.L ^ _ at h₂
  omega

/-- **From `Y_h^-` to the bonds `S_+`** (Core, the proof of `prop:third-inside`): the weighted
distance is at least `L M R_{h+1} / 16`, besides the length in the layers below `h`. -/
theorem sixteenth_add_le_siteDist_boxHalfSeq {x y z : Site C.size}
    (hx : x ∈ ℓ.boxHalfInner P.toOperationParams X) (hz : z ∈ (ℓ.boxHalfSeq P X 𝔫).unitCube x)
    (hy₁ : y ∉ ℓ.oldNbhd X (P.oldOrder n) 1)
    (hy : y ∈ siteNbhd (ℓ.oldNbhd X (P.oldOrder n) 3)ᶜ
      ((4 * C.L ^ 𝔫.cubeTest.eMc + 1) * C.L ^ P.oldOrder n)) :
    (1 / 16 : ℝ) * (C.L * C.M * C.R (P.oldOrder n + 1)) +
        (1 - (C.L : ℝ)⁻¹) * ((27 * C.L ^ 𝔫.cubeTest.eMc : ℕ) *
          ((P.oldOrder n - (ℓ.boxHalfSeq P X 𝔫).toDomSeq.sc x - 1 : ℕ) : ℝ)) ≤
      (ℓ.boxHalfSeq P X 𝔫).siteDist (SmallFieldBlocks.bc (ℓ.boxHalfSeq P X 𝔫).toDomSeq z) y := by
  refine hX.add_le_siteDist_boxHalfSeq hL hx hz hy₁ ?_
  obtain ⟨v, hv, hyv⟩ := mem_siteNbhd.1 hy
  have h₁ := (mem_boxHalfInner.1 hx).2 v (mem_compl.1 hv)
  obtain ⟨hw, hq⟩ := width_bounds (n := n) P hL 𝔫
  have h₂ := dinf_bc_le hz
  have h₃ := dinf_triangle x (SmallFieldBlocks.bc (ℓ.boxHalfSeq P X 𝔫).toDomSeq z) v
  have h₄ := dinf_triangle (SmallFieldBlocks.bc (ℓ.boxHalfSeq P X 𝔫).toDomSeq z) y v
  rw [add_mul, mul_assoc] at hyv
  have key : chainWidth C n P.toOperationParams +
      16 * (27 * (C.L ^ 𝔫.cubeTest.eMc * C.L ^ P.oldOrder n)) ≤
        16 * dinf (SmallFieldBlocks.bc (ℓ.boxHalfSeq P X 𝔫).toDomSeq z) y := by omega
  have key' : (C.M : ℝ) * C.R (P.oldOrder n + 1) * (C.L : ℝ) ^ (P.oldOrder n + 1) +
      16 * (27 * ((C.L : ℝ) ^ 𝔫.cubeTest.eMc * (C.L : ℝ) ^ P.oldOrder n)) ≤
        16 * (dinf (SmallFieldBlocks.bc (ℓ.boxHalfSeq P X 𝔫).toDomSeq z) y : ℝ) := by
    exact_mod_cast key
  rw [pow_succ] at key'
  push_cast
  linarith

/-- **From the sites next to `W_h` to the bonds outside `W_h^{∼1}`** (Core, the proof of
`prop:third-inside`): the weighted distance is at least `L M R_{h+1} / 2`, besides the length in the
layers below `h`. -/
theorem half_add_le_siteDist_boxHalfSeq {x y z : Site C.size}
    (hx : x ∈ ℓ.boxHalfInner P.toOperationParams X)
    (hxW : x ∈ siteNbhd (ℓ.oldNbhd X (P.oldOrder n) 0) (C.L ^ P.oldOrder n))
    (hz : z ∈ (ℓ.boxHalfSeq P X 𝔫).unitCube x) (hy : y ∉ ℓ.oldNbhd X (P.oldOrder n) 1) :
    (1 / 2 : ℝ) * (C.L * C.M * C.R (P.oldOrder n + 1)) +
        (1 - (C.L : ℝ)⁻¹) * ((27 * C.L ^ 𝔫.cubeTest.eMc : ℕ) *
          ((P.oldOrder n - (ℓ.boxHalfSeq P X 𝔫).toDomSeq.sc x - 1 : ℕ) : ℝ)) ≤
      (ℓ.boxHalfSeq P X 𝔫).siteDist (SmallFieldBlocks.bc (ℓ.boxHalfSeq P X 𝔫).toDomSeq z) y := by
  refine hX.add_le_siteDist_boxHalfSeq hL hx hz hy ?_
  obtain ⟨v, hv, hxv⟩ := mem_siteNbhd.1 hxW
  have h₁ := hX.chainWidth_lt_dinf hv hy
  obtain ⟨hw, hq⟩ := width_bounds (n := n) P hL 𝔫
  have h₂ := dinf_bc_le hz
  have h₃ := dinf_triangle v (SmallFieldBlocks.bc (ℓ.boxHalfSeq P X 𝔫).toDomSeq z) y
  have h₄ := dinf_triangle v x (SmallFieldBlocks.bc (ℓ.boxHalfSeq P X 𝔫).toDomSeq z)
  rw [dinf_comm] at hxv
  have key : chainWidth C n P.toOperationParams +
      2 * (27 * (C.L ^ 𝔫.cubeTest.eMc * C.L ^ P.oldOrder n)) ≤
        2 * dinf (SmallFieldBlocks.bc (ℓ.boxHalfSeq P X 𝔫).toDomSeq z) y := by omega
  have key' : (C.M : ℝ) * C.R (P.oldOrder n + 1) * (C.L : ℝ) ^ (P.oldOrder n + 1) +
      2 * (27 * ((C.L : ℝ) ^ 𝔫.cubeTest.eMc * (C.L : ℝ) ^ P.oldOrder n)) ≤
        2 * (dinf (SmallFieldBlocks.bc (ℓ.boxHalfSeq P X 𝔫).toDomSeq z) y : ℝ) := by
    exact_mod_cast key
  rw [pow_succ] at key'
  push_cast
  linarith

/-- **From `Y_h^-` to the bonds outside `W_h^{∼1}`** (Core, the proof of `prop:third-inside`, "for
the factor `λ_j`"): the weighted distance is at least the length in the layers below `h`. -/
theorem length_le_siteDist_boxHalfSeq {x y z : Site C.size}
    (hx : x ∈ ℓ.boxHalfInner P.toOperationParams X) (hz : z ∈ (ℓ.boxHalfSeq P X 𝔫).unitCube x)
    (hy : y ∉ ℓ.oldNbhd X (P.oldOrder n) 1) :
    (1 - (C.L : ℝ)⁻¹) * ((27 * C.L ^ 𝔫.cubeTest.eMc : ℕ) *
        ((P.oldOrder n - (ℓ.boxHalfSeq P X 𝔫).toDomSeq.sc x - 1 : ℕ) : ℝ)) ≤
      (ℓ.boxHalfSeq P X 𝔫).siteDist (SmallFieldBlocks.bc (ℓ.boxHalfSeq P X 𝔫).toDomSeq z) y := by
  by_cases hxW : x ∈ ℓ.oldNbhd X (P.oldOrder n) 0
  · exact (le_add_of_nonneg_left (by positivity)).trans (hX.half_add_le_siteDist_boxHalfSeq hL hx
      (mem_siteNbhd.2 ⟨x, hxW, by simp⟩) hz hy)
  · have h : P.oldOrder n ≤ (ℓ.boxHalfSeq P X 𝔫).toDomSeq.sc x :=
      ((ℓ.boxHalfSeq P X 𝔫).toDomSeq.mem_iff x _).1
        (hX.mem_boxHalfSeq_Ω_oldOrder_of_dinf_le hL hx (by simp) hxW)
    rw [Nat.sub_eq_zero_of_le (by omega), Nat.cast_zero, mul_zero, mul_zero]
    exact DomainSeq.siteDist_nonneg _ _ _

/-- **The bonds of the layers with no end in `W_h^{∼1}`** (Core, the proof of `prop:third-inside`):
a bond of a layer of the sequence of the box with both ends in `Y_h` and no end in `W_h^{∼1}` is a
bond of the layer `h` of the old sequence, or it lies in `S_+`, with both ends within
`(4 M_c + 1) a_h` of the complement of `Y_h`. -/
theorem eq_oldOrder_and_mem_layerBonds_or_mem_siteNbhd {j : ℕ} {hj : j ≤ C.k}
    {b : Fin 4 × Site (C.cellNum j)} (hb : b ∈ (ℓ.boxHalfSeq P X 𝔫).layerBonds j hj)
    (hbY : b ∈ C.bondsWithin j hj (ℓ.oldNbhd X (P.oldOrder n) 3))
    (hb₁ : (C.cells j hj).centre b.2 ∉ ℓ.oldNbhd X (P.oldOrder n) 1) :
    (j = P.oldOrder n ∧ b ∈ ℓ.toDomainSeq.layerBonds j hj) ∨
      b ∈ C.bondsWithin j hj (siteNbhd (ℓ.oldNbhd X (P.oldOrder n) 3)ᶜ
        ((4 * C.L ^ 𝔫.cubeTest.eMc + 1) * C.L ^ P.oldOrder n)) := by
  refine (DomainSeq.mem_layerBonds_or_mem_siteNbhd (D := ℓ.toDomainSeq) (by omega) 𝔫.M₁_le
    (disjoint_left.2 fun x hx ↦ hX.notMem_Ω_of_mem_oldNbhd_three hx) hb hbY).imp
      (fun hbD ↦ ⟨le_antisymm ?_ ?_, hbD⟩) And.right
  · have h := ((DomainSeq.mem_layerBonds _).1 hb).1
    exact h.elim (DomainSeq.le_of_mem_Ω (ℓ.boxHalfSeq_Ω_succ_oldOrder P X 𝔫))
      (DomainSeq.le_of_mem_Ω (ℓ.boxHalfSeq_Ω_succ_oldOrder P X 𝔫))
  · by_contra! hlt
    have hbΩ : (C.cells j hj).centre b.2 ∈ ℓ.Ω (P.oldOrder n) := by
      by_contra h
      exact hb₁ (oldNbhd_mono (Nat.zero_le 1) (hX.sdiff_Ω_oldOrder_subset (mem_sdiff.2
        ⟨hX.oldNbhd_subset_unionSites le_rfl hX.oldOrder_lt (by norm_num)
          (Scales.mem_bondsWithin.1 hbY).1, h⟩)))
    exact ((DomainSeq.mem_layerBonds _).1 hbD).2.1
      (ℓ.toDomainSeq.Ω_anti (Nat.succ_le_of_lt hlt) hbΩ)

end IsSmallOld

/-! ### The bounds inside -/

variable (ℓ P X 𝔫) in
/-- **The bounds of the function `B` of the first two identities** (Core, the proof of
`prop:third-inside`: the bonds with an end in `W_h^{∼1}`, those of `𝐁₀`, and `S_+`), as bounds `q`
of its values at the bonds of the layers of the sequence of the box:

* `q ≤ β`;
* `q = 0` unless both ends of the bond lie in `Y_h` and outside `W_h^{∼1}`;
* `q ≤ b₀` at the bonds of the layer `h` of the old sequence in `Y_h` with no end in `W_h^{∼1}`, the
  bonds of `𝐁₀` over which the Core takes the suprema `b°` and `b°_r`. -/
structure IsInsideRow (q : (j : ℕ) → Fin 4 × Site (C.cellNum j) → ℝ) (β b₀ : ℝ) : Prop where
  le : ∀ j (hj : j ≤ C.k), ∀ b ∈ (ℓ.boxHalfSeq P X 𝔫).layerBonds j hj, q j b ≤ β
  mem_of_ne_zero : ∀ j (hj : j ≤ C.k), ∀ b ∈ (ℓ.boxHalfSeq P X 𝔫).layerBonds j hj, q j b ≠ 0 →
    b ∈ C.bondsWithin j hj (ℓ.oldNbhd X (P.oldOrder n) 3) ∧
      b ∉ C.bondsMeeting j hj (ℓ.oldNbhd X (P.oldOrder n) 1)
  le_oldOrder : ∀ b ∈ ℓ.toDomainSeq.layerBonds _ ((P.oldOrder_le n).trans ℓ.ord_le),
    b ∈ C.bondsWithin _ ((P.oldOrder_le n).trans ℓ.ord_le) (ℓ.oldNbhd X (P.oldOrder n) 3) →
    b ∉ C.bondsMeeting _ ((P.oldOrder_le n).trans ℓ.ord_le) (ℓ.oldNbhd X (P.oldOrder n) 1) →
    q _ b ≤ b₀

variable (ℓ) in
/-- **The first two lines of `eq:third-inside-bounds`** (Core, `prop:third-inside`), with the
sentences after them, for a move `(e^{ia₀𝓗}V)^w`: at every site `x` of `Y_h^- ∩ W⁺`, in layer `j`
of the old sequence, the left side in the unit `a_j`, the distance of `w` from `1` and the Hölder
modulus of the first differences of `𝓗` (`IsMoveBoundAt`) are bounded by
`C λ_j (b₀ + e^{-δ L M R_{h+1}/32} β)`, `λ_j = L^{-16 max{h-j-2, 0}}`, and at the sites within `a_h`
of `W_h` by `C λ_j (e^{-δ L M R_{h+1}/4} b₀ + e^{-δ L M R_{h+1}/32} β)`.

The Core names all of `Y_h^-`. By the convention after `def:successive-sequences` we read
the interior bounds on `Y_h^- ∩ W⁺` (MathePhysics#87). -/
structure HasInsideBounds (P : OperationParams) (X : Finset (C.pi n ℓ.ord_le).Idx)
    (V : GField G C.size) (H : Form1 N C.size) (w : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ)
    (δ K₀ β b₀ : ℝ) : Prop where
  /-- The bounds on `Y_h^- ∩ W⁺`. -/
  isMoveBoundAt : ∀ x ∈ ℓ.boxHalfInner P X,
    IsMoveBoundAt V H w ((ℓ.toDomainSeq.truncate (P.oldOrder n)).toDomSeq.sc x) x
      (K₀ * (oldLayerDecay C.L (P.oldOrder n)
          ((ℓ.toDomainSeq.truncate (P.oldOrder n)).toDomSeq.sc x) *
        (b₀ + Real.exp (-(δ / 32 * (C.L * C.M * C.R (P.oldOrder n + 1)))) * β)))
  /-- The bounds on `Y_h^- ∩ W⁺` within distance `a_h` of `W_h`. -/
  isMoveBoundAt_of_mem_siteNbhd : ∀ x ∈ ℓ.boxHalfInner P X,
    x ∈ siteNbhd (ℓ.oldNbhd X (P.oldOrder n) 0) (C.L ^ P.oldOrder n) →
    IsMoveBoundAt V H w ((ℓ.toDomainSeq.truncate (P.oldOrder n)).toDomSeq.sc x) x
      (K₀ * (oldLayerDecay C.L (P.oldOrder n)
          ((ℓ.toDomainSeq.truncate (P.oldOrder n)).toDomSeq.sc x) *
        (Real.exp (-(δ / 4 * (C.L * C.M * C.R (P.oldOrder n + 1)))) * b₀ +
          Real.exp (-(δ / 32 * (C.L * C.M * C.R (P.oldOrder n + 1)))) * β)))

/-- The growth of a row at one bond, with the length `d + l` of the paths to it, if
`e^{-δl} ≤ λ`. -/
private theorem norm_le_mul_exp_of_add_le {q β δ d l dist lam : ℝ} (hβ : 0 ≤ β) (hδ : 0 ≤ δ)
    (hq : q ≤ β) (hd : d + l ≤ dist) (hl : Real.exp (-(δ * l)) ≤ lam) :
    q ≤ lam * (Real.exp (-(δ * d)) * β) * Real.exp (δ * dist) := by
  have h₁ : 1 ≤ lam * Real.exp (-(δ * d)) * Real.exp (δ * dist) := by
    calc (1 : ℝ) ≤ Real.exp (-(δ * l) + -(δ * d) + δ * dist) :=
          Real.one_le_exp (by nlinarith [mul_le_mul_of_nonneg_left hd hδ])
      _ = Real.exp (-(δ * l)) * Real.exp (-(δ * d)) * Real.exp (δ * dist) := by
          rw [Real.exp_add, Real.exp_add]
      _ ≤ _ := by gcongr
  calc q ≤ 1 * β := by rwa [one_mul]
    _ ≤ (lam * Real.exp (-(δ * d)) * Real.exp (δ * dist)) * β := by gcongr
    _ = _ := by ring

private theorem IsSmallOld.hasInsideBounds_of_move [NeZero N]
    (hX : ℓ.IsSmallOld P.toOperationParams X)
    (hL : 28 ≤ C.L) {V : GField G C.size} {δ A : ℝ}
    {b : SequenceIndex.LBond (ℓ.boxHalfSeq P X 𝔫).toSeqDom → Matrix (Fin N) (Fin N) ℂ}
    {H : Form1 N C.size} {w : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    (hδ : 0 < δ)
    (hlog : 16 * Real.log C.L ≤ δ / 2 * (1 - (C.L : ℝ)⁻¹) * ((27 * C.L ^ 𝔫.cubeTest.eMc : ℕ) : ℝ))
    (hmove : ∀ x ∈ ℓ.boxHalfInner P.toOperationParams X, ∀ u : ℝ, 0 ≤ u →
      (∀ z ∈ (ℓ.boxHalfSeq P X 𝔫).unitCube x, (ℓ.boxHalfSeq P X 𝔫).RowGrowthLE b (δ / 2) u
        (SmallFieldBlocks.bc (ℓ.boxHalfSeq P X 𝔫).toDomSeq z)) →
      IsMoveBoundAt V H w ((ℓ.boxHalfSeq P X 𝔫).toDomSeq.sc x) x (A * u))
    {q : (j : ℕ) → Fin 4 × Site (C.cellNum j) → ℝ} {β b₀ : ℝ} (hβ : 0 ≤ β) (hb₀ : 0 ≤ b₀)
    (hq : ℓ.IsInsideRow P X 𝔫 q β b₀)
    (hb : ∀ c, ‖b c‖ ≤ q c.scale (c.1.2.2, (ℓ.boxHalfSeq P X 𝔫).lbondSite c)) :
    ℓ.HasInsideBounds P.toOperationParams X V H w δ A β b₀ := by
  set S := ℓ.boxHalfSeq P X 𝔫 with hSdef
  -- the bounds, for the distance `d` of the bonds of the layer `h`
  have key : ∀ x ∈ ℓ.boxHalfInner P.toOperationParams X, ∀ d : ℝ,
      (∀ z ∈ S.unitCube x, ∀ y ∉ ℓ.oldNbhd X (P.oldOrder n) 1,
        d + (1 - (C.L : ℝ)⁻¹) * ((27 * C.L ^ 𝔫.cubeTest.eMc : ℕ) *
          ((P.oldOrder n - S.toDomSeq.sc x - 1 : ℕ) : ℝ)) ≤
            S.siteDist (SmallFieldBlocks.bc S.toDomSeq z) y) →
      IsMoveBoundAt V H w (S.toDomSeq.sc x) x
        (A *
          (oldLayerDecay C.L (P.oldOrder n) (S.toDomSeq.sc x) *
            (Real.exp (-(δ / 2 * d)) * b₀ +
              Real.exp (-(δ / 32 * (C.L * C.M * C.R (P.oldOrder n + 1)))) * β))) := by
    intro x hx d hd
    -- the decay `λ_j`
    have hdecay := exp_neg_mul_le_oldLayerDecay C.L_pos hlog (P.oldOrder n) (S.toDomSeq.sc x)
    rw [mul_assoc, mul_assoc] at hdecay
    have hlam := oldLayerDecay_nonneg C.L (P.oldOrder n) (S.toDomSeq.sc x)
    refine hmove x hx _ (by positivity) fun z hz c ↦ (hb c).trans ?_
    refine (?_ : ∀ j (hj : j ≤ C.k), ∀ b ∈ S.layerBonds j hj, q j b ≤ _ * Real.exp (δ / 2 *
      S.siteDist (SmallFieldBlocks.bc S.toDomSeq z) ((C.cells j hj).centre b.2))) _ _ _
        (S.mem_layerBonds_lbondSite c)
    -- the three sets of bonds
    intro j hj b hbS
    by_cases hq₀ : q j b = 0
    · rw [hq₀]
      positivity
    obtain ⟨hbY, hb₁⟩ := hq.mem_of_ne_zero j hj b hbS hq₀
    have hb₂ := fun h ↦ hb₁ (Scales.mem_bondsMeeting.2 (Or.inl h))
    rcases hX.eq_oldOrder_and_mem_layerBonds_or_mem_siteNbhd hL hbS hbY hb₂ with
      ⟨rfl, hbD⟩ | hbP
    · refine (norm_le_mul_exp_of_add_le hb₀ (half_pos hδ).le (hq.le_oldOrder _ hbD hbY hb₁)
        (hd z hz _ hb₂) hdecay).trans ?_
      gcongr
      exact le_add_of_nonneg_right (by positivity)
    · refine (norm_le_mul_exp_of_add_le hβ (half_pos hδ).le (hq.le j hj b hbS)
        (hX.sixteenth_add_le_siteDist_boxHalfSeq hL hx hz hb₂ (Scales.mem_bondsWithin.1 hbP).1)
          hdecay).trans ?_
      rw [show δ / 2 * (1 / 16 * ((C.L : ℝ) * C.M * C.R (P.oldOrder n + 1))) =
        δ / 32 * (C.L * C.M * C.R (P.oldOrder n + 1)) by ring]
      gcongr
      exact le_add_of_nonneg_left (by positivity)
  refine ⟨fun x hx ↦ ?_, fun x hx hxW ↦ ?_⟩ <;>
    rw [← hX.sc_boxHalfSeq_of_mem_boxHalfInner hL (𝔫 := 𝔫) hx]
  · have := key x hx 0 fun z hz y hy ↦ by
      rw [zero_add]
      exact hX.length_le_siteDist_boxHalfSeq hL hx hz hy
    rwa [mul_zero, neg_zero, Real.exp_zero, one_mul] at this
  · have := key x hx _ fun z hz y hy ↦ hX.half_add_le_siteDist_boxHalfSeq hL hx hxW hz hy
    rwa [show δ / 2 * (1 / 2 * ((C.L : ℝ) * C.M * C.R (P.oldOrder n + 1))) =
      δ / 4 * (C.L * C.M * C.R (P.oldOrder n + 1)) by ring] at this

/-- **The bounds of a move on the sequence of the box** (Core, the common part of the proofs of the
first two identities of `prop:third-inside`): let `𝓗` and `w` have the first line of `eq:comparison`
on the sequence of the box, over a gauge field `V`, for rows `b` whose norms are bounded by `q` with
the three sets of bonds of `Label.IsInsideRow`.  Let the block size satisfy
`27 M_c ≥ r₁(½, δ/2)` and `½δ(1 - L⁻¹) 27 M_c ≥ 16 log L`, and let `V` have at every site of `Y_h^-`
a gauge of the unit in which it is close to `1`.  Then the move has the bounds
`eq:third-inside-bounds` on `Y_h^-`, with the number `2L³ max(1, C') 8 C c₁(½, δ/2)`.

The Core names all of `Y_h^-`. By the convention after `def:successive-sequences` we read
the interior bounds on `Y_h^- ∩ W⁺` (MathePhysics#87). -/
theorem IsSmallOld.hasInsideBounds [NeZero N] (hX : ℓ.IsSmallOld P.toOperationParams X)
    (hL : 28 ≤ C.L) {V : GField G C.size} {δ K₁ K₂ : ℝ}
    {b : SequenceIndex.LBond (ℓ.boxHalfSeq P X 𝔫).toSeqDom → Matrix (Fin N) (Fin N) ℂ}
    {H : Form1 N C.size} {w : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    (hbd : HasComparisonBounds (ℓ.boxHalfSeq P X 𝔫) V δ K₁ K₂ b H w) (hδ : 0 < δ) (hK₁ : 0 ≤ K₁)
    (hK₂ : 0 ≤ K₂)
    (hr1 : summationR1 C.L (1 / 2) (δ / 2) ≤ ((27 * C.L ^ 𝔫.cubeTest.eMc : ℕ) : ℝ))
    (hlog : 16 * Real.log C.L ≤ δ / 2 * (1 - (C.L : ℝ)⁻¹) * ((27 * C.L ^ 𝔫.cubeTest.eMc : ℕ) : ℝ))
    {t : ℝ} (hV : ∀ x ∈ ℓ.boxHalfInner P.toOperationParams X,
      HasUnitGaugeOn G (C.spacing 0) ((ℓ.boxHalfSeq P X 𝔫).spacingAt x) V.toConfig
        ((ℓ.boxHalfSeq P X 𝔫).unitCube x) t)
    (ht : t ≤ WalkLocal.retainedVectorSchauderGaugeCutoff N)
    {q : (j : ℕ) → Fin 4 × Site (C.cellNum j) → ℝ} {β b₀ : ℝ} (hβ : 0 ≤ β) (hb₀ : 0 ≤ b₀)
    (hq : ℓ.IsInsideRow P X 𝔫 q β b₀)
    (hb : ∀ c, ‖b c‖ ≤ q c.scale (c.1.2.2, (ℓ.boxHalfSeq P X 𝔫).lbondSite c)) :
    ℓ.HasInsideBounds P.toOperationParams X V H w δ
      (2 * (C.L ^ 3 * (max 1 K₂ * (8 * K₁ * summationC1 C.L (1 / 2) (δ / 2))))) β b₀ := by
  refine hX.hasInsideBounds_of_move hL hδ hlog (fun x hx u hu h ↦ ?_) hβ hb₀ hq hb
  exact (hbd.isMoveBoundAt hδ hK₁ hK₂ 𝔫.two_mul_L_le_mul_pow_eMc hr1
    (by have := C.eM_le_mT; have := 𝔫.eMc_add_two_le; omega) (hV x hx) ht hu h).mono
      (le_of_eq (by ring))

/-- The comparison bounds with the gauges one layer lower, at the cost of a factor `L³`.
The Core names all of `Y_h^-` in `prop:third-inside`. By the convention after
`def:successive-sequences` we read the bounds inside `W⁺` (MathePhysics#87). -/
theorem IsSmallOld.hasInsideBounds_of_prev [NeZero N] (hX : ℓ.IsSmallOld P.toOperationParams X)
    (hL : 28 ≤ C.L) {V : GField G C.size} {δ K₁ K₂ : ℝ}
    {b : SequenceIndex.LBond (ℓ.boxHalfSeq P X 𝔫).toSeqDom → Matrix (Fin N) (Fin N) ℂ}
    {H : Form1 N C.size} {w : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    (hbd : HasComparisonBounds (ℓ.boxHalfSeq P X 𝔫) V δ K₁ K₂ b H w) (hδ : 0 < δ) (hK₁ : 0 ≤ K₁)
    (hK₂ : 0 ≤ K₂)
    (hr1 : summationR1 C.L (1 / 2) (δ / 2) ≤ ((27 * C.L ^ 𝔫.cubeTest.eMc : ℕ) : ℝ))
    (hlog : 16 * Real.log C.L ≤ δ / 2 * (1 - (C.L : ℝ)⁻¹) * ((27 * C.L ^ 𝔫.cubeTest.eMc : ℕ) : ℝ))
    {t : ℝ} (hV : ∀ x ∈ ℓ.boxHalfInner P.toOperationParams X,
      2 ≤ (ℓ.boxHalfSeq P X 𝔫).toDomSeq.sc x → HasUnitGaugeOn G (C.spacing 0)
        (C.spacing ((ℓ.boxHalfSeq P X 𝔫).toDomSeq.sc x - 1)) V.toConfig
          (siteBox x (2 * C.L ^ ((ℓ.boxHalfSeq P X 𝔫).toDomSeq.sc x - 1))) t)
    (ht : t ≤ WalkLocal.retainedVectorSchauderGaugeCutoff N)
    {q : (j : ℕ) → Fin 4 × Site (C.cellNum j) → ℝ} {β b₀ : ℝ} (hβ : 0 ≤ β) (hb₀ : 0 ≤ b₀)
    (hq : ℓ.IsInsideRow P X 𝔫 q β b₀)
    (hb : ∀ c, ‖b c‖ ≤ q c.scale (c.1.2.2, (ℓ.boxHalfSeq P X 𝔫).lbondSite c)) :
    ℓ.HasInsideBounds P.toOperationParams X V H w δ
      (2 * (C.L ^ 6 * (max 1 K₂ * (8 * K₁ * summationC1 C.L (1 / 2) (δ / 2))))) β b₀ := by
  refine hX.hasInsideBounds_of_move hL hδ hlog (fun x hx u hu h ↦ ?_) hβ hb₀ hq hb
  exact (hbd.isMoveBoundAt_of_prev hδ hK₁ hK₂ 𝔫.two_mul_L_le_mul_pow_eMc hr1
    (by have := C.eM_le_mT; have := 𝔫.eMc_add_two_le; omega) (hV x hx) ht hu h).mono
      (le_of_eq (by ring))

/-- **The sites within `3M a_h` of `Y_h^-` lie in `Y_h`**: the condition of
`MinimiserConstants.IsLocalReferenceConstants.hasUnitGaugeOn_axialMinimiser` for the minimisers on
`Y_h`. -/
theorem mem_oldNbhd_three_of_dinf_le (hL : 28 ≤ C.L) {x z : Site C.size}
    (hx : x ∈ ℓ.boxHalfInner P.toOperationParams X)
    (hz : dinf z x ≤ 3 * C.L ^ (C.eM + P.oldOrder n)) : z ∈ ℓ.oldNbhd X (P.oldOrder n) 3 := by
  by_contra hzY
  have h₁ := (mem_boxHalfInner.1 hx).2 z hzY
  have h₂ : 28 * C.L ^ (C.eM + P.oldOrder n) ≤ chainWidth C n P.toOperationParams := by
    rw [chainWidth, pow_succ, pow_add]
    calc 28 * (C.L ^ C.eM * C.L ^ P.oldOrder n)
        ≤ C.L * (C.L ^ C.eM * C.L ^ P.oldOrder n) := Nat.mul_le_mul_right _ hL
      _ = C.L ^ C.eM * 1 * (C.L ^ P.oldOrder n * C.L) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.one_le_pow _ _ C.L_pos))
  have h₃ := pow_pos C.L_pos (C.eM + P.oldOrder n)
  rw [dinf_comm] at h₁
  omega

/-- The cube of the preceding layer, with its reference collar, lies in the support of the
half box. For `j ≥ 2` this follows from the separation of `Ω_j` and the complement of `Ω_{j-1}`.
The Core names all of `Y_h^-` in `prop:third-inside`. By the convention after
`def:successive-sequences` we read it inside `W⁺` (MathePhysics#87). -/
theorem mem_boxHalfSites_of_prev (hL : 28 ≤ C.L) {x z : Site C.size}
    (hx : x ∈ ℓ.boxHalfInner P.toOperationParams X)
    (hj : 2 ≤ (ℓ.boxHalfSeq P X 𝔫).toDomSeq.sc x)
    (hz : dinf z x ≤ 3 * C.L ^ (C.eM + ((ℓ.boxHalfSeq P X 𝔫).toDomSeq.sc x - 1))) :
    z ∈ ℓ.boxHalfSites P X := by
  set D := ℓ.boxHalfSeq P X 𝔫
  set i := D.toDomSeq.sc x - 1
  have hi : i + 1 = D.toDomSeq.sc x := by omega
  have hi₁ : 1 ≤ i := by omega
  have hiₖ : i < C.k := hi.trans_le (D.toDomSeq.sc_le x)
  have hih : i ≤ P.oldOrder n := (Nat.sub_le _ _).trans
    (DomainSeq.sc_le_of_notMem (by simp [D, ℓ.boxHalfSeq_Ω_succ_oldOrder P X 𝔫]))
  refine mem_inter.2 ⟨mem_oldNbhd_three_of_dinf_le hL hx (hz.trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right C.L_pos (Nat.add_le_add_left hih _)))),
      ℓ.mem_supportPlus_of_dinf_le (y := z) (ℓ.toDomainSeq.Ω_anti hi₁ ?_) (by simp)⟩
  have hx' : x ∈ ℓ.Ω (i + 1) :=
    DomainSeq.localisedSeq_Ω_subset _ (hi.symm ▸ (mem_sdiff.1 (D.mem_sdiff_sc x)).1 :
      x ∈ D.Ω (i + 1))
  by_contra hzi
  have hsep := ℓ.toDomainSeq.sep i hi₁ hiₖ z (mem_compl.2 hzi) x hx'
  change dinf z x ≤ 3 * C.L ^ (C.eM + i) at hz
  rw [pow_add, ← mul_assoc] at hz
  have hle : 3 * C.L ^ C.eM * C.L ^ i ≤ 27 * C.L ^ C.eM * C.L ^ i := by gcongr; norm_num
  omega

/-- For a minimiser on the half box use `lem:local-reference`(i) on the sequence truncated
at the preceding layer. The Core names all of `Y_h^-` in `prop:third-inside`. By the convention
after `def:successive-sequences` we read it inside `W⁺` (MathePhysics#87). -/
theorem hasUnitGaugeOn_prev_boxHalf [NeZero N] [CompactSpace G.carrier]
    {r : ℝ} {hr : G.IsLogRadius r} {hG : G.LieInput} {K : MinimiserConstants G r C.L}
    {cR CR : ℝ} (hR : K.IsLocalReferenceConstants hG 𝔫.cubeTest.eMc cR CR) (hL : 28 ≤ C.L)
    (hR₂ : K.R₂ * C.L ^ K.eM₁ ≤ C.L ^ 𝔫.cubeTest.eMc)
    {a₀v a₁v ε : ℝ}
    (hmin : (ℓ.boxHalfSeq P X 𝔫).MinimiserUniquenessHyp hr (ℓ.boxHalfSites P X)
      hG a₀v a₁v K.B₃)
    (hε : 0 ≤ ε) (ha : ε ≤ a₁v) (hc : K.B₃ * ε ≤ cR) {V : Data G C.toScales}
    (hV : IsRegularData hr (ℓ.boxHalfSeq P X 𝔫) (ℓ.boxHalfSites P X) V ε)
    {𝔱 : TransportRule G C.toScales} {F : GField G C.size}
    (hF : SupportField.restrict (ℓ.boxHalfSites P X) F =
      axialMinimiser hr (ℓ.boxHalfSeq P X 𝔫) (ℓ.boxHalfSites P X) hG 𝔱 a₀v a₁v V)
    {x : Site C.size} (hx : x ∈ ℓ.boxHalfInner P.toOperationParams X)
    (hj : 2 ≤ (ℓ.boxHalfSeq P X 𝔫).toDomSeq.sc x) :
    HasUnitGaugeOn G (C.spacing 0) (C.spacing ((ℓ.boxHalfSeq P X 𝔫).toDomSeq.sc x - 1))
      F.toConfig (siteBox x (2 * C.L ^ ((ℓ.boxHalfSeq P X 𝔫).toDomSeq.sc x - 1)))
        (CR * (K.B₃ * ε)) := by
  set D := ℓ.boxHalfSeq P X 𝔫
  set i := D.toDomSeq.sc x - 1
  have hi : i ≤ D.toDomSeq.sc x := Nat.sub_le _ _
  have hiₖ : i ≤ C.k := hi.trans (D.toDomSeq.sc_le x)
  have ht : (D.truncate i).toDomSeq.sc x = i := by
    apply Eq.symm
    apply (D.truncate i).mem_sdiff_iff_eq_sc.1
    rw [mem_sdiff, DomainSeq.truncate_Ω_of_le le_rfl, DomainSeq.truncate_Ω_of_lt
      (Nat.lt_succ_self i)]
    exact ⟨D.Ω_anti hi (mem_sdiff.1 (D.mem_sdiff_sc x)).1, notMem_empty _⟩
  have hg := hR.hasUnitGaugeOn_of_subset rfl le_rfl le_rfl hR₂ hiₖ (by omega)
    (D := D.truncate i) (DomainSeq.truncate_Ω_of_lt (Nat.lt_succ_self i))
    (eM := C.eM) (Nat.add_le_add C.eM_le_mT hiₖ) 𝔫.eMc_add_two_le
    (DomainSeq.truncate_Ω_subset _) hmin K.B₃_nonneg hε ha hc hV 𝔱
    (fun _ hz ↦ mem_boxHalfSites_of_prev hL hx hj hz)
  rw [DomainSeq.spacingAt, DomainSeq.unitCube, ht, ← hF] at hg
  refine hg.congr ((SupportField.eqOnBondsIn_toConfig_extend_restrict _ F 1).symm.mono
    fun z hz ↦ mem_boxHalfSites_of_prev hL hx hj ((mem_siteBox.1 hz).trans ?_))
  exact Nat.mul_le_mul (by norm_num) (Nat.pow_le_pow_right C.L_pos (Nat.le_add_left _ _))

end Label

end WilsonLoop

end CoreLean
