module

public import CoreLean.WilsonLoop.Proof.CellEnergySteps

/-!
# The kernel of a cell — Core `lem:cell-energy`, "The kernel of the cell"

The proof of Core `lem:cell-energy` (`Continuum Limit Drafts/BALABAN_CORE.tex`,
`sec:regular-values`) takes the coefficients `K(b, b')` of the second derivative at `0` of the sum
`Φ_□` of a cell at the minimal configurations (`DensityConstants.cellPhi`), as a kernel
`K_{μν}(x, y)` about the centre of the cell (`DensityConstants.cellKernel`).  It asserts that `Φ_□`
is invariant under the constant gauge transformations, and the properties (W), (S), (Perm), (Dec)
of a kernel of a cell (`IsCellKernel`).  The library proves these for the kernel of a part of the
terms on upstream's lattice (`partialKernel`, `RegularFamily.IsRegular.isCellKernel_partialKernel`).
This file identifies the two kernels and proves the step.

## Main statements

* `IsCellKernel.smul`, `IsCellKernel.mono`, `IsCellKernel.comp_cast`: multiples, larger constants
  and smaller rates, and the transport along an equality of sizes.
* `CubeSystem.centre_piCentrePoint`: the centre of a cube of `π_{j+1}` is the centre of its cell.
* `CubeSystem.dist_levelPoint_piCentrePoint_le`: the points of `T^{(j+1)}` in a cube lie within
  `M a_{j+1}` of its centre.
* `RegularFamily.IsRegular.cellSum_gauge`: the sum of a cell is invariant under the gauge
  transformations with values in `G`.
* `DensityConstants.cellPhi_comp_adField`: `Φ_□` is invariant under the constant gauge
  transformations near `0`.
* `DensityConstants.eventually_cellPhi_eq_partialPhi`: near `0`, `Φ_□` is the part of the sum of
  the family less its counterterm with the domains in `Q'_c` and the base points in the cell.
* `DensityConstants.cellKernel_eq_partialKernel`: the kernel of the cell is `N` times upstream's
  kernel of that part, about the cell of the centre.
* `DensityConstants.exists_isCellKernel_cellKernel_of_two_mul_side_le`: the step on the tori of
  more than two cubes per side.
* `DensityConstants.exists_isCellKernel_cellKernel_of_num_eq_two`: the step on the tori of two
  cubes per side.  Not proved.
* `DensityConstants.exists_isCellKernel_cellKernel`: **"The kernel of the cell"**, (W), (S),
  (Perm), (Dec).

## Implementation notes

* **The counterterm.**  The counterterm `β A(h_z, ·)` of a base point `z` is the term of the
  family less its counterterm (`RegularFamily.subAction`) at the domain of the cubes which touch
  the cube of `z`.  When these cubes lie in `Q'_c`, `Φ_□` is a part of the terms of one family of
  regular terms; this holds on a torus of at least twelve cubes of `π_{j+1}` per side
  (`CubeSystem.two_mul_side_le_of_le_num`).  The number of the cubes per side is `2 L^m`
  (`CubeSystem.pi_num_eq_two_or`), so the other tori have two cubes per side; there the domain of
  the counterterm is the whole torus, which does not fit in half of it, and the covariance (Perm)
  of the counterterm needs its own argument.
* **The normalisation.**  `cellKernel` reads the coefficients for the scalar product
  `⟨X, Y⟩ = N⁻¹ Tr XY` of `𝔤`, upstream's coefficients are those of the trace form `Tr XY`; hence
  the factor `N` (`HasNearBounds.polarisationCoeff_eq`).
* **The constants.**  `C_K = N C M⁴ (C₀/m)² (1 + 96 (√N α)² e^{80κ})` and
  `δ_K = min{δ/4, 1/(2M)}`, with the numbers `C`, `C₀`, `m` of `exists_coefficients` and
  `exists_hasNearBounds_toTermFamily`, `α = min{α₀, 1/(2√N)}` and the rate `δ` of `P₀`.

## References

* Core `lem:cell-energy` and its proof, `def:polarisation`, `prop:polarisation`,
  `prop:near-derivatives`, `def:regular-terms`(v), `eq:base-point-partition`.
-/

@[expose] public section

open Set Filter
open scoped Topology

noncomputable section

namespace CoreLean

namespace WilsonLoop

open RetainedSmallField Polarisation Lattices SeqDom SequenceAverages SequenceIndex
  MultiscaleAverages RetainedGauge

/-! ### Kernels of a cell -/

namespace IsCellKernel

variable {n : ℕ} [NeZero n] {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {K : Fin 4 → Fin 4 → (Fin 4 → ZMod n) → (Fin 4 → ZMod n) → V} {C δ : ℝ}

/-- A multiple of the kernel of a cell is the kernel of a cell. -/
theorem smul (h : IsCellKernel K C δ) (r : ℝ) :
    IsCellKernel (fun μ ν x y ↦ r • K μ ν x y) (‖r‖ * C) δ where
  ward ν y lam := by
    simp_rw [smul_comm _ r, ← Finset.smul_sum, h.ward ν y lam, smul_zero]
  symm μ ν x y := by rw [h.symm]
  perm σ μ ν x y := by rw [h.perm]
  norm_le μ ν x y i k := by
    rw [norm_smul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (h.norm_le μ ν x y i k) (norm_nonneg r)

/-- The kernel of a cell with a constant `C` and a rate `δ` is one with a larger constant and a
smaller nonnegative rate. -/
theorem mono (h : IsCellKernel K C δ) {C' δ' : ℝ} (hC : C ≤ C') (hδ : δ' ≤ δ) :
    IsCellKernel K C' δ' where
  __ := h
  norm_le μ ν x y i k := by
    refine (h.norm_le μ ν x y i k).trans (mul_le_mul hC (Real.exp_le_exp.2 ?_)
      (Real.exp_pos _).le (h.nonneg.trans hC))
    have : 0 ≤ |(nc x i : ℝ)| + |(nc y k : ℝ)| := by positivity
    nlinarith

/-- The kernel of a cell on `(ℤ/n)⁴`, read on `(ℤ/m)⁴` for `n = m`, is the kernel of a cell. -/
theorem comp_cast {m : ℕ} [NeZero m] (e : n = m) (h : IsCellKernel K C δ) :
    IsCellKernel (fun μ ν (x y : Fin 4 → ZMod m) ↦ K μ ν (Site.cast e.symm x) (Site.cast e.symm y))
      C δ := by
  subst e
  exact h

end IsCellKernel

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

/-! ### The centre of a cube as a cell -/

namespace CubeSystem

variable (C : CubeSystem) {j : ℕ} (hj : j + 1 ≤ C.k)

/-- **The centre of a cube of `π_{j+1}` is the centre of its cell**
(`CubeGrid.centre_cubeOf_centre`): the spec of `piCentrePoint`. -/
@[simp]
theorem centre_piCentrePoint (b : (C.pi (j + 1) hj).Idx) :
    (C.cells (j + 1) hj).centre (C.piCentrePoint hj b) = (C.pi (j + 1) hj).centre b :=
  CubeGrid.centre_cubeOf_centre (C.cells_side_dvd_pi hj) b

/-- **The number of the cubes of `π_j` per side** is `2 L^m`: two, or at least `2 L`. -/
theorem pi_num_eq_two_or {i : ℕ} (hi : i ≤ C.k) :
    (C.pi i hi).num = 2 ∨ 2 * C.L ≤ (C.pi i hi).num := by
  change 2 * C.L ^ _ = 2 ∨ 2 * C.L ≤ 2 * C.L ^ _
  rcases Nat.eq_zero_or_pos (C.mT + C.k - (C.eM + i)) with h | h
  · left
    rw [h, pow_zero, mul_one]
  · right
    exact Nat.mul_le_mul_left 2 (Nat.le_self_pow h.ne' C.L)

/-- **The cubes which touch a cube lie in `Q'_c`** on a torus of more than two cubes per side:
`2 M a_{j+1} ≤ ¼ ℓ_𝕋 − a₀` if there are at least twelve cubes per side. -/
theorem two_mul_side_le_of_le_num {i : ℕ} (hi : i ≤ C.k) (h : 12 ≤ (C.pi i hi).num) :
    2 * (C.pi i hi).side ≤ C.size / 4 - 1 := by
  have hs := (C.pi i hi).side_pos
  have h₁ : 12 * (C.pi i hi).side ≤ C.size := by
    calc 12 * (C.pi i hi).side ≤ (C.pi i hi).num * (C.pi i hi).side := Nat.mul_le_mul_right _ h
      _ = C.size := by rw [mul_comm, (C.pi i hi).side_mul_num]
  omega

variable {C hj} in
/-- **The points of `T^{(j+1)}` in a cube of `π_{j+1}` lie within `M a_{j+1}` of its centre**, on
upstream's lattice: the bound on the base points which `exists_coefficients` asks. -/
theorem dist_levelPoint_piCentrePoint_le {b : (C.pi (j + 1) hj).Idx}
    {y : Site (nn (hS C.seqDom) C.seqDom.mT C.seqDom.k (j + 1))}
    (hy : C.levelCellEquiv hj y ∈ (C.cells (j + 1) hj).pointsIn ((C.pi (j + 1) hj).sites b)) :
    dist (levelPoint C.seqDom (j + 1) y) (levelPoint C.seqDom (j + 1)
        ((C.levelCellEquiv hj).symm
          ((C.cells (j + 1) hj).cubeOf ((C.pi (j + 1) hj).centre b)))) /
      sp C.seqDom.L C.seqDom.k (j + 1) ≤ (C.seqDom.L : ℝ) ^ C.seqDom.mM := by
  have hy' : dist (levelPoint C.seqDom (j + 1) y) (levelPoint C.seqDom (j + 1)
      ((C.levelCellEquiv hj).symm ((C.cells (j + 1) hj).cubeOf ((C.pi (j + 1) hj).centre b)))) =
        dist (C.emb ((C.cells (j + 1) hj).centre (C.levelCellEquiv hj y)))
          (C.emb ((C.pi (j + 1) hj).centre b)) := by
    have h₁ := levelPoint_eq_emb_centre (hj := hj) y
    have h₂ := levelPoint_eq_emb_centre (hj := hj)
      ((C.levelCellEquiv hj).symm ((C.cells (j + 1) hj).cubeOf ((C.pi (j + 1) hj).centre b)))
    simp only [Equiv.apply_symm_apply,
      CubeGrid.centre_cubeOf_centre (C.cells_side_dvd_pi hj)] at h₂
    exact congrArg₂ dist h₁ h₂
  rw [hy']
  change dist (C.emb _) (C.emb _) / sp C.L C.k (j + 1) ≤ (C.L : ℝ) ^ C.eM
  have hd := CubeGrid.dinf_le_side_sub_one_of_mem_sites (CubeGrid.mem_pointsIn.1 hy)
    (CubeGrid.centre_mem_sites b)
  rw [CubeSystem.pi_side] at hd
  have hsp : C.spacing (j + 1) = (C.L : ℝ) ^ (j + 1) * C.spacing 0 := by
    rw [← div_eq_iff (C.spacing_pos 0).ne', C.spacing_div_spacing, Nat.cast_zero, sub_zero,
      zpow_natCast]
  rw [Scales.dist_emb, C.sp_eq_spacing, div_le_iff₀ (C.spacing_pos _), hsp, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (C.spacing_pos 0).le
  exact_mod_cast hd.trans (Nat.sub_le (C.L ^ C.eM * C.L ^ (j + 1)) 1)

end CubeSystem

omit [NeZero N] [CompactSpace G.carrier] in
/-- **The sum of a cell is invariant under the gauge transformations with values in `G`** (Core
`def:regular-terms`(ii); the plaquette action is gauge invariant), at the configurations whose pairs
lie in the spaces. -/
theorem RegularFamily.IsRegular.cellSum_gauge {n : ℕ} [NeZero n] {π c : CubeGrid n}
    {E : RegularFamily N π c} {𝔘 : PairSets N π} {E₀ κ : ℝ} (hE : E.IsRegular G 𝔘 E₀ κ) (a : ℝ)
    (hG : G.LieInput) (β : ℝ) (Q S : Finset (Site n)) {U : Config N n}
    (hU : ∀ X, PairOn.ofCurrent (a : ℂ) hG (π.unionSites X) U ∈ 𝔘 X)
    {w : Site n → (Matrix (Fin N) (Fin N) ℂ)ˣ} (hw : ∀ x, w x ∈ G.carrier) :
    E.cellSum a hG β Q S (U.gauge w) = E.cellSum a hG β Q S U :=
  Finset.sum_congr rfl fun z _ ↦ by rw [hE.sumIn_gauge _ _ hU hw, weightedAction_gauge]

/-! ### The kernel of a cell and upstream's kernel -/

namespace DensityConstants

variable {C : CubeSystem} (c : DensityConstants C G) {j : ℕ} (hj : j + 1 ≤ C.k)

/-- `27 ≤ R₂` for the numbers of `thm:minimiser` of the constants of a density, which the facts of
the minimal configurations of the torus ask. -/
theorem twentySeven_le_R₂ : 27 ≤ c.minimiser.R₂ := by
  have h₁ := c.minimiser.twentyOne_mul_le_R₂
  have h₂ := c.minimiser.one_lt_L
  omega

/-- `L ≤ L^{eMc}` for the block size of the minimal sequences of the constants of a density:
`L ≤ R₂ ≤ R₂ M₁ ≤ M_c`. -/
theorem L_le_pow_eMc : C.L ≤ C.L ^ c.eMc :=
  ((by have := c.minimiser.twentyOne_mul_le_R₂; omega : C.L ≤ c.minimiser.R₂).trans
    (Nat.le_mul_of_pos_right _ c.minimiser.M₁_pos)).trans c.R₂_mul_M₁_le

/-- **`Φ_□` is invariant under the constant gauge transformations** near `0` (Core
`lem:cell-energy`, the proof, "The kernel of the cell": "both families being invariant under the
constant gauge transformations"): `Φ_□(Ad_w B) = Φ_□(B)` for `B` near `0`.  The minimal
configuration of `e^{i Ad_w B}` is a gauge transform of the transform of that of `e^{iB}` by the
constant `w`, its pairs lie in the spaces of pairs near `0`, and the terms and the plaquette action
are gauge invariant there (`def:regular-terms`(ii)): `U(Ad_w B) = U(B)^w`
(`torusMovedMinimiser_adField`), and `U(B)` is a gauge transform of the configuration of a chart,
whose pairs lie in the spaces (`eventually_torusMovedMinimiser_eq_gauge_cast_zoneE`). -/
theorem cellPhi_comp_adField [ConnectedSpace G.carrier] {L : ℕ} (hL : 49 ≤ L)
    {P₀ : DerivedConstants G.lieInput_of_compactSpace L} (hP₀ : P₀.Good) {βd : ℝ}
    (hβd : βd ≤ P₀.βb) {Br : ℝ} {mc : ℕ} (hCL : C.L = L)
    (hc : c.minimiser.IsMinimalOrbit c.hr c.hG) {Pp : PairSpaceParams N C G}
    (hPp : Pp.HasNumbers P₀ βd Br mc) {E : RegularFamily N (C.pi (j + 1) hj) (C.cells (j + 1) hj)}
    {α₀ α₁ E₀ κ : ℝ} (hα₀ : 0 < α₀) (hα₁ : 0 < α₁)
    (hE : E.IsRegular G (fun X ↦ pairSpace Pp (j + 1) ((C.pi (j + 1) hj).unionSites X) α₀ α₁ α₀)
      E₀ κ) (β : ℝ) (b : (C.pi (j + 1) hj).Idx) (w : G.carrier) :
    c.cellPhi hj E β b ∘ adField c.hG (Fin 4 × Site (C.cellNum (j + 1))) w =ᶠ[𝓝 0]
      c.cellPhi hj E β b := by
  subst hCL
  have h28 : 28 ≤ C.L := by omega
  have : NeZero c.minimiser.R₂ := ⟨c.minimiser.R₂_pos.ne'⟩
  obtain ⟨ch⟩ := zone_chart_univ Pp.setting.hG G.isClosed_mats C.seqDom P₀ hP₀ C.seqDom
    Pp.setting.pair rfl hPp.sameNumbers Pp.setting.layer_ϱb.ge
    (Pp.setting.pair.two_mul_mul_pow_mc_le (by rw [C.seqDom_L]; omega)) (Nat.succ_pos j) hj
  -- near `0` the minimal configuration is a gauge transform of that of the chart, whose pairs lie
  -- in the spaces
  have hmem : ∀ᶠ B in 𝓝 (0 : LBond (zoneT C.seqDom Pp.setting.pair univ (j + 1) hj) →
      G.lieCSubmodule Pp.setting.hG), ∀ X, PairOn.ofCurrent (C.spacing 0 : ℂ) Pp.setting.hG
        ((C.pi (j + 1) hj).unionSites X) ((zoneE ch (dataL Pp.setting.hG _ B)).cast
          C.size_eq_N0.symm) ∈ pairSpace Pp (j + 1) ((C.pi (j + 1) hj).unionSites X) α₀ α₁ α₀ :=
    eventually_all.2 fun X ↦
      eventually_ofCurrent_zoneE_mem_pairSpace hP₀ hPp.sameNumbers h28 hj ch _ hα₀ hα₁
  filter_upwards [eventually_torusMovedMinimiser_eq_gauge_cast_zoneE hP₀ hPp.sameNumbers h28 hc
    (c.fits_torus hj) c.twentySeven_le_R₂ c.L_le_pow_eMc ch, (tendsto_zoneField Pp.setting.pair hj
      (C.toScales.cellNum_eq_nn hj).symm).eventually hmem] with B hU hB
  obtain ⟨u, hu, hU⟩ := hU
  -- `U(Ad_w B) = U(B)^w`
  have hw := torusMovedMinimiser_adField (c.fits_torus hj).two_mul_L_le
    (hc.minimalOrbit_univ (c.fits_torus hj)) c.minimiser.a₁v_pos.le w B
  rw [Function.comp_apply, cellPhi, cellPhi, hw, hU, Config.gauge_gauge]
  exact (hE.cellSum_gauge _ _ _ _ _ hB fun x ↦ G.carrier.mul_mem w.2 (hu x)).trans
    (hE.cellSum_gauge _ _ _ _ _ hB hu).symm

variable [ConnectedSpace G.carrier] {Pp : PairSpaceParams N C G}
  {P₀ : DerivedConstants Pp.setting.hG C.L}
  {E : RegularFamily N (C.pi (j + 1) hj) (C.cells (j + 1) hj)} {β α₀ α₁ E₀ κ : ℝ}

/-- **`Φ_□` is a part of the sum of one family of regular terms** (Core `lem:cell-energy`, the
proof, "The kernel of the cell"): on a torus on which the cubes which touch a cube `b` of `π_{j+1}`
lie in `Q'_c` (`2 M a_{j+1} ≤ ¼ ℓ_𝕋 − a₀`), near `0` the sum `Φ_□` of the cell `b` is the part
`partialPhi` of the terms of the family less its counterterm (`RegularFamily.subAction`) with the
base points in `b` and the domains in `Q'_c`, at upstream's field `ι B` (`zoneField`), for every
chart at the trivial pair. -/
theorem eventually_cellPhi_eq_partialPhi (hP₀ : P₀.Good) (hP : Pp.setting.consts.SameNumbers P₀)
    (hL : 28 ≤ C.L) (hc : c.minimiser.IsMinimalOrbit c.hr c.hG)
    (ch : ZoneChart C.seqDom Pp.setting.pair univ (j + 1) hj) (hα₀ : 0 < α₀) (hα₁ : 0 < α₁)
    (hE : (E.subAction β).IsRegular G
      (fun X ↦ pairSpace Pp (j + 1) ((C.pi (j + 1) hj).unionSites X) α₀ α₁ α₀) E₀ κ)
    (hside : 2 * (C.pi (j + 1) hj).side ≤ C.size / 4 - 1) (b : (C.pi (j + 1) hj).Idx) :
    ∀ᶠ B in 𝓝 0, c.cellPhi hj E β b B =
      partialPhi C.seqDom ch (E.subAction β).toTermFamily
        (C.cellDomains hj (siteBox ((C.pi (j + 1) hj).centre b) (C.size / 4 - 1))
          ((C.pi (j + 1) hj).sites b))
        (zoneField C.seqDom Pp.setting.pair hj (C.toScales.cellNum_eq_nn hj).symm B) := by
  have : NeZero c.minimiser.R₂ := ⟨c.minimiser.R₂_pos.ne'⟩
  filter_upwards [hE.eventually_sum_sumIn_torusMovedMinimiser_eq_partialPhi hP₀ hP hL hc
    (c.fits_torus hj) c.twentySeven_le_R₂ c.L_le_pow_eMc ch hα₀ hα₁ _ _] with B hB
  refine (E.cellSum_eq_sum_sumIn (Nat.le_of_dvd (C.pi (j + 1) hj).side_pos
    (CubeSystem.cells_side_dvd_pi hj)) _ _ β (fun z hz ↦ ?_) _).trans hB
  rw [CubeGrid.mem_sites.1 (CubeGrid.mem_pointsIn.1 hz)]
  exact CubeGrid.unionSites_enlarge_singleton_subset_siteBox b hside

/-- **The kernel of a cell is `N` times upstream's kernel of the part of the cell** (Core
`lem:cell-energy`, the proof, "The kernel of the cell"; `def:polarisation`(ii)): in the setting of
`eventually_cellPhi_eq_partialPhi`, if `T` are the coefficients of the polarisation of the part of
the cell `b` for the trace form, then
`K_{μν}(x, y) = N T(⟨x + c, x + c + e_μ⟩, ⟨y + c, y + c + e_ν⟩)` (`partialKernel`), `c` the
centre of `b`, a point of `T^{(j+1)}` (`CubeSystem.piCentrePoint`). -/
theorem cellKernel_eq_partialKernel (hsimple : G.IsSimple) (hP₀ : P₀.Good)
    (hP : Pp.setting.consts.SameNumbers P₀) (hL : 28 ≤ C.L)
    (hc : c.minimiser.IsMinimalOrbit c.hr c.hG)
    {ch : ZoneChart C.seqDom Pp.setting.pair univ (j + 1) hj} (hα₀ : 0 < α₀) (hα₁ : 0 < α₁)
    (hE : (E.subAction β).IsRegular G
      (fun X ↦ pairSpace Pp (j + 1) ((C.pi (j + 1) hj).unionSites X) α₀ α₁ α₀) E₀ κ)
    (hside : 2 * (C.pi (j + 1) hj).side ≤ C.size / 4 - 1) (b : (C.pi (j + 1) hj).Idx)
    {r A κ' δ : ℝ} (hN : HasNearBounds ch (E.subAction β).toTermFamily r A κ' δ)
    {T : LBond (zoneT C.seqDom Pp.setting.pair univ (j + 1) hj) →
      LBond (zoneT C.seqDom Pp.setting.pair univ (j + 1) hj) → ℂ}
    (hT : ∀ B₁ B₂, partialForm C.seqDom ch (E.subAction β).toTermFamily
        (C.cellDomains hj (siteBox ((C.pi (j + 1) hj).centre b) (C.size / 4 - 1))
          ((C.pi (j + 1) hj).sites b)) B₁ B₂ =
      ∑ b, ∑ b', T b b' * Matrix.trace
        ((B₁ b : Matrix (Fin N) (Fin N) ℂ) * (B₂ b' : Matrix (Fin N) (Fin N) ℂ)))
    (μ ν : Fin 4) (x y : Site (C.cellNum (j + 1))) :
    c.cellKernel hj E β b μ ν x y =
      N * partialKernel T
        ((C.levelCellEquiv hj).symm ((C.cells (j + 1) hj).cubeOf ((C.pi (j + 1) hj).centre b))) μ ν
        (x.cast (C.toScales.cellNum_eq_nn hj)) (y.cast (C.toScales.cellNum_eq_nn hj)) := by
  have := hsimple.nontrivial_lieSpace Pp.setting.hG
  rw [cellKernel, hN.polarisationCoeff_eq (fun y ↦ CubeSystem.cellDomains_subset _ _ y) _
    (c.eventually_cellPhi_eq_partialPhi hj hP₀ hP hL hc ch hα₀ hα₁ hE hside b) hT]
  refine congrArg₂ (fun u v ↦ (N : ℂ) * T u v) ?_ ?_ <;>
  · refine (levelBondEquiv_apply _ _ _ _ _).trans ?_
    rw [Site.cast_add]
    rfl

omit [ConnectedSpace G.carrier] in
/-- `E₀ + |β| D ≤ (1 + D)(E₀ + |β|)` for `E₀, D ≥ 0`: the bound of the family less its
counterterm. -/
private theorem add_abs_mul_le {E₀ β D : ℝ} (hE₀ : 0 ≤ E₀) (hD : 0 ≤ D) :
    E₀ + ‖(β : ℂ)‖ * D ≤ (1 + D) * (E₀ + |β|) := by
  rw [Complex.norm_real, Real.norm_eq_abs]
  nlinarith [abs_nonneg β]

/-- **The kernel of a cell, on a torus of more than two cubes per side** (Core `lem:cell-energy`,
the proof, "The kernel of the cell"): `exists_isCellKernel_cellKernel` for the tori on which
the cubes which touch a cube of `π_{j+1}` lie in `Q'_c`.  The kernel is `N` times the kernel of a
part of the terms of the family less its counterterm (`cellKernel_eq_partialKernel`), whose
coefficients decay from the cell of the centre with the constant `C M⁴ A` (`exists_coefficients`),
`A` the constant of the single terms (`exists_hasNearBounds_toTermFamily`), and have (Perm)
(`RegularFamily.IsRegular.isCellKernel_partialKernel`). -/
theorem exists_isCellKernel_cellKernel_of_two_mul_side_le (hsimple : G.IsSimple) {L : ℕ}
    (hL : 49 ≤ L) {P₀ : DerivedConstants G.lieInput_of_compactSpace L} (hP₀ : P₀.Good) {βd : ℝ}
    (hβd : βd ≤ P₀.βb) (Br : ℝ) (mc eM : ℕ) {α₀ α₁ κ : ℝ} (hα₀ : 0 < α₀) (hα₁ : 0 < α₁)
    (hκ : polarisationKappa ≤ κ) :
    ∃ CK δK : ℝ, 0 ≤ CK ∧ 0 < δK ∧ ∀ C : CubeSystem, C.L = L → C.eM = eM →
      ∀ (c : DensityConstants C G), c.minimiser.IsMinimalOrbit c.hr c.hG →
      ∀ Pp : PairSpaceParams N C G, Pp.HasNumbers P₀ βd Br mc →
      ∀ {j : ℕ} (hj : j + 1 ≤ C.k), 2 * (C.pi (j + 1) hj).side ≤ C.size / 4 - 1 →
      ∀ (E : RegularFamily N (C.pi (j + 1) hj) (C.cells (j + 1) hj)) {E₀ : ℝ},
        E.IsRegular G (fun X ↦ pairSpace Pp (j + 1) ((C.pi (j + 1) hj).unionSites X) α₀ α₁ α₀)
          E₀ κ →
      ∀ (β : ℝ) (b : (C.pi (j + 1) hj).Idx),
        IsCellKernel (c.cellKernel hj E β b) (CK * (E₀ + |β|)) δK := by
  by_cases hodd : Odd L
  swap
  · exact ⟨0, 1, le_rfl, one_pos, fun C hC ↦ absurd (hC ▸ C.odd_L) hodd⟩
  obtain ⟨a, c₀, C₀, ha, -, hC₀, HN⟩ := exists_hasNearBounds_toTermFamily (N := N) (G := G)
    G.lieInput_of_compactSpace (SeqDom.torus L hodd (by omega)) P₀ hP₀
  obtain ⟨Cc, hCc, HC⟩ := exists_coefficients (N := N) G.lieInput_of_compactSpace G.isClosed_mats
    (hsimple.simpleLie _)
  have hN₀ : 0 < √(N : ℝ) := Real.sqrt_pos.2 (Nat.cast_pos.2 (NeZero.pos N))
  have hκ₀ : 0 ≤ κ := le_trans (by unfold polarisationKappa; positivity) hκ
  -- the spaces on which the family less its counterterm is regular
  set α := min α₀ (1 / 2 / √N)
  have hα : 0 < α := lt_min hα₀ (by positivity)
  have hαN : √N * α ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_left (min_le_right _ _) hN₀.le).trans_eq (mul_div_cancel₀ _ hN₀.ne')
  set m := min (min α α₁) a
  have hm : 0 < m := lt_min (lt_min hα hα₁) ha
  set D := 96 * (√N * α) ^ 2 * Real.exp (80 * κ)
  have hD : 0 ≤ D := by positivity
  set M : ℝ := (L : ℝ) ^ eM
  have hM : 0 < M := by positivity
  set ρ := min (P₀.δ / 4) (1 / (2 * M))
  have hρ : 0 < ρ := lt_min (by have := P₀.δ_pos; positivity) (by positivity)
  refine ⟨N * (Cc * M ^ 4 * ((C₀ / m) ^ 2 * (1 + D))), ρ, by positivity, hρ, ?_⟩
  intro C hCL hCM c hc Pp hPp j hj hside E E₀ hE β b
  subst hCL hCM
  have h28 : 28 ≤ C.L := by omega
  have hE₀ := hE.nonneg_pairSpace hα₀.le hα₁.le hα₀.le
  have hsub := (hE.mono fun X ↦ pairSpace_mono (min_le_left _ _) le_rfl
    (min_le_left _ _)).subAction_pairSpace hαN hκ₀ (β : ℂ)
  obtain ⟨ch⟩ := zone_chart_univ Pp.setting.hG G.isClosed_mats C.seqDom P₀ hP₀ C.seqDom
    Pp.setting.pair rfl hPp.sameNumbers Pp.setting.layer_ϱb.ge
    (Pp.setting.pair.two_mul_mul_pow_mc_le (by rw [C.seqDom_L]; omega)) (Nat.succ_pos j) hj
  have hN := HN Pp rfl hPp.sameNumbers h28 (hPp.βd_eq ▸ hβd) hj ch (E.subAction β) hα hα₁ hsub
  -- the coefficients of the part of the cell decay from the cell of the centre
  set p := (C.levelCellEquiv hj).symm ((C.cells (j + 1) hj).cubeOf ((C.pi (j + 1) hj).centre b))
  set Y := ((C.cells (j + 1) hj).pointsIn ((C.pi (j + 1) hj).sites b)).map
    (C.levelCellEquiv hj).symm.toEmbedding
  have hY : ∀ y, y ∉ Y → C.cellDomains hj (siteBox ((C.pi (j + 1) hj).centre b) (C.size / 4 - 1))
      ((C.pi (j + 1) hj).sites b) y = ∅ := fun y hy ↦
    CubeSystem.cellDomains_eq_empty fun hy' ↦ hy (Finset.mem_map_equiv.2 (by rwa [Equiv.symm_symm]))
  have hρM : 2 * ρ * (C.seqDom.L : ℝ) ^ C.seqDom.mM ≤ 1 := by
    have h := min_le_right (P₀.δ / 4) (1 / (2 * M))
    rw [le_div_iff₀ (by positivity)] at h
    change 2 * ρ * M ≤ 1
    linarith
  obtain ⟨T, hT, hdec⟩ := HC hN (fun y ↦ CubeSystem.cellDomains_subset _ _ y)
    (le_polarisationKappa.trans hκ) hρ.le
    (by linarith [min_le_left (P₀.δ / 4) (1 / (2 * M))]) hρM hY (p := p) fun y hy ↦
      CubeSystem.dist_levelPoint_piCentrePoint_le
        (by have := Finset.mem_map_equiv.1 hy; rwa [Equiv.symm_symm] at this)
  -- (Perm), and the kernel of the cell is `N` times that of the part
  have : NeZero c.minimiser.R₂ := ⟨c.minimiser.R₂_pos.ne'⟩
  have hA : 0 ≤ (C₀ / m) ^ 2 * (E₀ + ‖(β : ℂ)‖ * D) := by positivity
  have hK := hsub.isCellKernel_partialKernel hsimple hP₀ hPp.sameNumbers h28 hc (c.fits_torus hj)
    c.twentySeven_le_R₂ c.L_le_pow_eMc hα hα₁ hN b hT (by positivity) hρ.le hdec
  have hkernel : c.cellKernel hj E β b = fun μ ν x y ↦ (N : ℝ) • partialKernel T p μ ν
      (x.cast (C.toScales.cellNum_eq_nn hj)) (y.cast (C.toScales.cellNum_eq_nn hj)) := by
    funext μ ν x y
    rw [c.cellKernel_eq_partialKernel hj hsimple hP₀ hPp.sameNumbers h28 hc hα hα₁ hsub hside b hN
      hT, Complex.real_smul, Complex.ofReal_natCast]
  rw [hkernel]
  refine ((hK.comp_cast (C.toScales.cellNum_eq_nn hj).symm).smul N).mono ?_ le_rfl
  -- the constant
  have hcard : (Y.card : ℝ) = M ^ 4 := by
    rw [Finset.card_map, ← CubeGrid.unionSites_singleton,
      CubeGrid.card_pointsIn_unionSites (CubeSystem.cells_side_dvd_pi hj), Finset.card_singleton,
      one_mul, CubeSystem.pi_side, Scales.cells_side, Nat.mul_div_cancel _ (pow_pos C.L_pos _)]
    simp [CubeSystem.M, M, ← pow_mul]
  rw [Real.norm_natCast, hcard]
  calc (N : ℝ) * (Cc * M ^ 4 * ((C₀ / m) ^ 2 * (E₀ + ‖(β : ℂ)‖ * D)))
      _ ≤ N * (Cc * M ^ 4 * ((C₀ / m) ^ 2 * ((1 + D) * (E₀ + |β|)))) := by
        gcongr
        exact add_abs_mul_le hE₀ hD
      _ = _ := by ring

/-- **The kernel of a cell, on a torus of two cubes per side** (Core `lem:cell-energy`, the proof,
"The kernel of the cell"): `exists_isCellKernel_cellKernel` for the tori on which `π_{j+1}` has two
cubes per side.  There the domain of the counterterm `β A(h_z, ·)` of a base point `z`, the cubes
which touch the cube of `z`, is the whole torus, and the part of the cell is not a part of the
terms of one family in `Q'_c`.  The terms of the family in `Q'_c` give a kernel of a cell as on the
larger tori; the counterterm `β ∑_{z ∈ □} A(h_z, U(B))` is gauge invariant, its weights
`∑_{z ∈ □} h_z` are invariant under the permutations of the coordinates about the centre of `□`, the
action is invariant under the symmetries of the lattice and the minimal configurations are
covariant (`torusMovedMinimiser_latticeSymm`), which gives (W) and (Perm); (Dec) holds with a
constant which depends on `M`, as `|n(x)|_∞ ≤ M` on this torus.  Not proved. -/
theorem exists_isCellKernel_cellKernel_of_num_eq_two (hsimple : G.IsSimple) {L : ℕ}
    (hL : 49 ≤ L) {P₀ : DerivedConstants G.lieInput_of_compactSpace L} (hP₀ : P₀.Good) {βd : ℝ}
    (hβd : βd ≤ P₀.βb) (Br : ℝ) (mc eM : ℕ) {α₀ α₁ κ : ℝ} (hα₀ : 0 < α₀) (hα₁ : 0 < α₁)
    (hκ : polarisationKappa ≤ κ) :
    ∃ CK δK : ℝ, 0 ≤ CK ∧ 0 < δK ∧ ∀ C : CubeSystem, C.L = L → C.eM = eM →
      ∀ (c : DensityConstants C G), c.minimiser.IsMinimalOrbit c.hr c.hG →
      ∀ Pp : PairSpaceParams N C G, Pp.HasNumbers P₀ βd Br mc →
      ∀ {j : ℕ} (hj : j + 1 ≤ C.k), (C.pi (j + 1) hj).num = 2 →
      ∀ (E : RegularFamily N (C.pi (j + 1) hj) (C.cells (j + 1) hj)) {E₀ : ℝ},
        E.IsRegular G (fun X ↦ pairSpace Pp (j + 1) ((C.pi (j + 1) hj).unionSites X) α₀ α₁ α₀)
          E₀ κ →
      ∀ (β : ℝ) (b : (C.pi (j + 1) hj).Idx),
        IsCellKernel (c.cellKernel hj E β b) (CK * (E₀ + |β|)) δK := by
  -- the terms of the family in `Q'_c` are a part of one family; the counterterm is covariant
  have _ := @RegularFamily.IsRegular.isCellKernel_partialKernel
  have _ := @torusMovedMinimiser_latticeSymm
  sorry

/-- **The kernel of a cell** (Core `lem:cell-energy`, the proof, "The kernel of the cell", the
properties (W), (S), (Perm), (Dec)): for a simple group there are numbers `C_K` and `δ_K > 0`,
which depend on `L`, the numbers `P₀`, `β_d`, `B_r`, `m_c`, the block size `M = L^{eM}`, `α₀`, `α₁`
and `κ`, such that for every family `𝐄` with the constants `(α₀, α₁, E₀, κ)`, every number `β` and
every cube `b` of `π_{j+1}`, the kernel of the cell about its centre (`cellKernel`) is a kernel of
a cell (`IsCellKernel`) with the constant `C_K (E₀ + |β|)` and the rate `δ_K`.

The number of the cubes of `π_{j+1}` per side is two or at least `2 L`
(`CubeSystem.pi_num_eq_two_or`): `exists_isCellKernel_cellKernel_of_two_mul_side_le` and
`exists_isCellKernel_cellKernel_of_num_eq_two`. -/
theorem exists_isCellKernel_cellKernel (hsimple : G.IsSimple) {L : ℕ}
    (hL : 49 ≤ L) {P₀ : DerivedConstants G.lieInput_of_compactSpace L} (hP₀ : P₀.Good) {βd : ℝ}
    (hβd : βd ≤ P₀.βb) (Br : ℝ) (mc eM : ℕ) {α₀ α₁ κ : ℝ} (hα₀ : 0 < α₀) (hα₁ : 0 < α₁)
    (hκ : polarisationKappa ≤ κ) :
    ∃ CK δK : ℝ, 0 ≤ CK ∧ 0 < δK ∧ ∀ C : CubeSystem, C.L = L → C.eM = eM →
      ∀ (c : DensityConstants C G), c.minimiser.IsMinimalOrbit c.hr c.hG →
      ∀ Pp : PairSpaceParams N C G, Pp.HasNumbers P₀ βd Br mc →
      ∀ {j : ℕ} (hj : j + 1 ≤ C.k) (E : RegularFamily N (C.pi (j + 1) hj) (C.cells (j + 1) hj))
        {E₀ : ℝ},
        E.IsRegular G (fun X ↦ pairSpace Pp (j + 1) ((C.pi (j + 1) hj).unionSites X) α₀ α₁ α₀)
          E₀ κ →
      ∀ (β : ℝ) (b : (C.pi (j + 1) hj).Idx),
        IsCellKernel (c.cellKernel hj E β b) (CK * (E₀ + |β|)) δK := by
  obtain ⟨C₁, δ₁, hC₁, hδ₁, H₁⟩ := exists_isCellKernel_cellKernel_of_two_mul_side_le hsimple hL hP₀
    hβd Br mc eM hα₀ hα₁ hκ
  obtain ⟨C₂, δ₂, hC₂, hδ₂, H₂⟩ := exists_isCellKernel_cellKernel_of_num_eq_two hsimple hL hP₀
    hβd Br mc eM hα₀ hα₁ hκ
  refine ⟨max C₁ C₂, min δ₁ δ₂, le_max_of_le_left hC₁, lt_min hδ₁ hδ₂, ?_⟩
  intro C hCL hCM c hc Pp hPp j hj E E₀ hE β b
  have hE₀ : 0 ≤ E₀ + |β| := add_nonneg (hE.nonneg_pairSpace hα₀.le hα₁.le hα₀.le) (abs_nonneg β)
  rcases C.pi_num_eq_two_or (i := j + 1) hj with h | h
  · exact (H₂ C hCL hCM c hc Pp hPp hj h E hE β b).mono
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hE₀) (min_le_right _ _)
  · have hside := C.two_mul_side_le_of_le_num hj (by omega)
    exact (H₁ C hCL hCM c hc Pp hPp hj hside E hE β b).mono
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hE₀) (min_le_left _ _)

end DensityConstants

end WilsonLoop

end CoreLean
