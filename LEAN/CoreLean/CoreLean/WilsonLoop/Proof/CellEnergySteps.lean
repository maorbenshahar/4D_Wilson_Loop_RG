module

public import CoreLean.WilsonLoop.Core.ActionFamily
public import CoreLean.WilsonLoop.Core.CellEnergy
public import CoreLean.WilsonLoop.Core.CellMoments
public import CoreLean.WilsonLoop.Core.FamilyNearBounds
public import CoreLean.WilsonLoop.Core.PairSettingNumbers
public import CoreLean.WilsonLoop.Core.PairSpaceNearTrivial
public import CoreLean.WilsonLoop.Core.PartialCovariance
public import CoreLean.WilsonLoop.Core.PartialPolarisation
public import CoreLean.WilsonLoop.Core.PartialTotal
public import CoreLean.WilsonLoop.Core.RegularValues
public import CoreLean.WilsonLoop.Proof.CellKernelForm
public import CoreLean.WilsonLoop.Proof.CovariantFamily
public import CoreLean.WilsonLoop.Proof.FamilyCoefficientBound
public import CoreLean.WilsonLoop.Proof.FamilyTotalSetting

/-!
# The steps of the proof of Core `lem:cell-energy`

The proof of Core `lem:cell-energy` (`Continuum Limit Drafts/BALABAN_CORE.tex`,
`sec:regular-values`) compares the energy `𝔈_□(F̂)` of the affine field in a cell `□` with the
second derivative at `0` of the sum of the cell at the minimal configurations,

`Φ_□(B) = ∑_{z ∈ T^{(j)} ∩ □} (𝐄(U_j(e^{iB}), z) − β_j 𝒜_z(U_j(e^{iB})))`,

whose coefficients `K(b, b')` are the kernel of the cell.  This file defines `Φ_□` and its kernel,
and states the steps of the proof as named theorems; `Proof/CellEnergy.lean` assembles them, with
the form of a kernel at an affine field (`Proof/CellKernelForm.lean`).

## Main definitions

* `CubeSystem.cellEnergyRate`: the rate `M⁸ N⁸ e^{−δN} + M¹⁰ e^{−δN_r}` of the lemma.
* `DensityConstants.cellPhi`: the function `Φ_□` of the unit fields of `T^{(j+1)}`.
* `DensityConstants.cellKernel`: its kernel `K_{μν}(x, y)` about the centre of the cell, the
  coefficients `Π(b, b')` of its polarisation (`polarisationCoeff`).

## Main statements

* `DensityConstants.cellPhi_comp_adField`: `Φ_□` is invariant under the constant gauge
  transformations near `0`.  Not proved.
* `DensityConstants.polarisation_cellPhi_eq_cellKernelForm`: the second derivative of `Φ_□` at `0`
  is the form of its kernel.
* `DensityConstants.exists_isCellKernel_cellKernel`: "The kernel of the cell", (W), (S), (Perm),
  (Dec).  Not proved.
* `DensityConstants.exists_norm_pairMoment_cellKernel_le`: "The moments", from (P) and the
  coefficient.  Not proved.
* `DensityConstants.exists_norm_cellEnergy_sub_polarisation_le`: "The data of the affine field" and
  "The fine field": `𝔈_□(F̂)` is the second derivative of `Φ_□` at a unit field which is affine
  about the centre of the cell, up to an error.  Not proved.

## Implementation notes

* **The domains.**  `Φ_□` takes the domains in the cube `Q'_c` of the sites within `¼ ℓ_𝕋 − a₀` of
  the centre `c`, which lies in less than half the torus (`Scales.fitsHalfTorus_siteBox`), as the
  kernel of `Core/PartialCovariance.lean` does; `𝔈_□` takes those in `Q_c`, the sites within
  `¼ ℓ_𝕋`.  The domains of `Q_c` not in `Q'_c` are large, and they enter the error of the step
  "The fine field".
* **The affine field.**  The Core takes the unit field `B̃ = a_j Q_j(χ L^{F̂})`, which is affine,
  `B̃_ν(x) = g_ν + ∑_κ G̃_{κν} n_κ(x)`, on the cube of the side `⅛ ℓ_𝕋` about `c`, with
  `|G̃| ≤ C a_j² |F̂|`.  The step `exists_norm_cellEnergy_sub_polarisation_le` asserts the existence
  of a unit field with these properties, which is what the assembly uses.
* **The constants** of the steps are chosen, as those of the lemma, before the cube system and the
  numbers of `thm:minimiser` of `c`.  They may depend on the block size `M = L^{eM}`; the errors
  are written with the powers of `M` of the Core where the lemma has them.

## References

* Core `lem:cell-energy` and its proof, `def:regular-terms`(iv), `def:polarisation`,
  `prop:polarisation`, `lem:action-coefficient`.
-/

@[expose] public section

open Filter
open scoped Topology Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace WilsonLoop

open RetainedSmallField Polarisation

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

variable (C : CubeSystem) {j : ℕ} (hj : j + 1 ≤ C.k) in
/-- **The centre of a cube of `π_{j+1}` as a point of `T^{(j+1)}`**: the centre of the cube `b`
(`CubeGrid.centre_cubeOf_centre`) is a point of the lattice `T^{(j+1)}` of the cells, the centres
of the cubes of `π^{(0)}_{j+1}`. -/
def CubeSystem.piCentrePoint (b : (C.pi (j + 1) hj).Idx) : Site (C.cellNum (j + 1)) :=
  (C.cells (j + 1) hj).cubeOf ((C.pi (j + 1) hj).centre b)

namespace CubeSystem

variable (C : CubeSystem)

/-- **The rate of Core `lem:cell-energy`** at the scale `i`, for the reference length `ℓ_r` and
the rate `δ`: `M⁸ N⁸ e^{−δN} + M¹⁰ e^{−δ N_r}`, with `N = ℓ_𝕋/a_i` (`cellNum i`) and
`N_r = ℓ_r/a_i`, `ℓ_r` measured in units of `a₀`. -/
def cellEnergyRate (i : ℕ) (ℓr δ : ℝ) : ℝ :=
  (C.M : ℝ) ^ 8 * (C.cellNum i : ℝ) ^ 8 * Real.exp (-δ * C.cellNum i) +
    (C.M : ℝ) ^ 10 * Real.exp (-δ * (ℓr / C.L ^ i))

theorem cellEnergyRate_nonneg (i : ℕ) (ℓr δ : ℝ) : 0 ≤ C.cellEnergyRate i ℓr δ := by
  unfold cellEnergyRate
  positivity

/-- The rate decreases with `δ`, for a nonnegative reference length. -/
theorem cellEnergyRate_anti (i : ℕ) {ℓr : ℝ} (hℓ : 0 ≤ ℓr) : Antitone (C.cellEnergyRate i ℓr) :=
  fun δ δ' h ↦ by
  unfold cellEnergyRate
  have hNr : 0 ≤ ℓr / (C.L : ℝ) ^ i := by positivity
  gcongr

/-- The first part of the rate, `M⁸ N⁸ e^{−δN}`, is at most the rate. -/
theorem le_cellEnergyRate (i : ℕ) (ℓr δ : ℝ) :
    (C.M : ℝ) ^ 8 * (C.cellNum i : ℝ) ^ 8 * Real.exp (-δ * C.cellNum i) ≤
      C.cellEnergyRate i ℓr δ :=
  le_add_of_nonneg_right (by positivity)

/-- The first part of the rate without the power of `M`, `N⁸ e^{−δN}`, is at most the rate. -/
theorem pow_mul_exp_le_cellEnergyRate (i : ℕ) (ℓr δ : ℝ) :
    (C.cellNum i : ℝ) ^ 8 * Real.exp (-δ * C.cellNum i) ≤ C.cellEnergyRate i ℓr δ := by
  have hM : (1 : ℝ) ≤ (C.M : ℝ) ^ 8 :=
    one_le_pow₀ (by exact_mod_cast Nat.one_le_pow _ _ C.L_pos)
  refine le_trans ?_ (C.le_cellEnergyRate i ℓr δ)
  rw [mul_assoc]
  exact le_mul_of_one_le_left (by positivity) hM

end CubeSystem

namespace DensityConstants

variable {C : CubeSystem} (c : DensityConstants C G) {j : ℕ} (hj : j + 1 ≤ C.k)

/-- **The sum of a cell at the minimal configurations** (Core `lem:cell-energy`, the proof, "The
kernel of the cell"): for the cube `b` of `π_{j+1}`, a family `𝐄` and a number `β`,

`Φ_□(B) = ∑_{z ∈ T^{(j+1)} ∩ □} (∑_{X ∋ z, X ⊂ Q'_c} 𝐄(X, U(B), z) − β A(h_z, U(B)))`,
`U(B) = U_{j+1}(e^{iB})`,

(`RegularFamily.cellSum`) at the minimal configurations of the torus sequence
(`torusMovedMinimiser`), with the numbers of `c`, at the spacing `a₀`; `Q'_c` is the set of the
sites within `¼ ℓ_𝕋 − a₀` of the centre `c` of the cube. -/
def cellPhi (E : RegularFamily N (C.pi (j + 1) hj) (C.cells (j + 1) hj)) (β : ℝ)
    (b : (C.pi (j + 1) hj).Idx)
    (B : Fin 4 × Site (C.cellNum (j + 1)) → GaugeGroup.LieSpace c.hG) : ℂ :=
  haveI : NeZero c.minimiser.R₂ := ⟨c.minimiser.R₂_pos.ne'⟩
  E.cellSum (C.spacing 0) c.hG β (siteBox ((C.pi (j + 1) hj).centre b) (C.size / 4 - 1))
    ((C.pi (j + 1) hj).sites b)
    (torusMovedMinimiser c.hr c.hG C.toScales c.eMc c.heMc c.minimiser.R₂ c.a₀v c.a₁v j hj B)

/-- **The kernel of a cell** (Core `lem:cell-energy`, the proof, "The kernel of the cell"):
`K_{μν}(x, y) = Π(⟨x + c, x + c + e_μ⟩, ⟨y + c, y + c + e_ν⟩)`, the coefficients
(`polarisationCoeff`, Core `def:polarisation`(ii)) of the second derivative at `0` of `Φ_□`
(`cellPhi`) about the centre `c` of the cube `b`, a point of `T^{(j+1)}`. -/
def cellKernel (E : RegularFamily N (C.pi (j + 1) hj) (C.cells (j + 1) hj)) (β : ℝ)
    (b : (C.pi (j + 1) hj).Idx) (μ ν : Fin 4) (x y : Site (C.cellNum (j + 1))) : ℂ :=
  polarisationCoeff (c.cellPhi hj E β b)
    (μ, x + C.piCentrePoint hj b)
    (ν, y + C.piCentrePoint hj b)

/-- **`Φ_□` is invariant under the constant gauge transformations** near `0` (Core
`lem:cell-energy`, the proof, "The kernel of the cell": "both families being invariant under the
constant gauge transformations"): `Φ_□(Ad_w B) = Φ_□(B)` for `B` near `0`.  The minimal
configuration of `e^{i Ad_w B}` is a gauge transform of the transform of that of `e^{iB}` by the
constant `w`, its pairs lie in the spaces of pairs near `0`, and the terms and the plaquette action
are gauge invariant there (`def:regular-terms`(ii)).  Not proved. -/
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
  -- the minimal configurations near `0` are gauge transforms of those of a chart, whose pairs lie
  -- in the spaces of pairs, where the terms are gauge invariant
  have _ := @eventually_torusMovedMinimiser_eq_gauge_cast_zoneE
  have _ := @eventually_ofCurrent_zoneE_mem_pairSpace
  have _ := @RegularFamily.IsRegular.sumIn_gauge
  sorry

/-- **The second derivative of `Φ_□` at `0` is the form of its kernel** (Core `lem:cell-energy`,
the proof, "The kernel of the cell"; `def:polarisation`(ii)): for a simple group,
`D²Φ_□(0)[B₁, B₂] = ∑_{μ,ν,x,y} ⟨B₁(μ, x + c), B₂(ν, y + c)⟩ K_{μν}(x, y)`. -/
theorem polarisation_cellPhi_eq_cellKernelForm (hsimple : G.IsSimple)
    {E : RegularFamily N (C.pi (j + 1) hj) (C.cells (j + 1) hj)} {β : ℝ}
    {b : (C.pi (j + 1) hj).Idx}
    (hΦ : ∀ w : G.carrier, c.cellPhi hj E β b ∘ adField c.hG (Fin 4 × Site (C.cellNum (j + 1))) w
      =ᶠ[𝓝 0] c.cellPhi hj E β b)
    (B₁ B₂ : Fin 4 × Site (C.cellNum (j + 1)) → GaugeGroup.LieSpace c.hG) :
    polarisation (c.cellPhi hj E β b) B₁ B₂ = cellKernelForm (c.cellKernel hj E β b)
      (fun μ x ↦ B₁ (μ, x + C.piCentrePoint hj b))
      (fun ν y ↦ B₂ (ν, y + C.piCentrePoint hj b)) := by
  set p := C.piCentrePoint hj b
  rw [polarisation_eq_sum hsimple hΦ, cellKernelForm_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  conv_rhs => rw [Finset.sum_comm]
  rw [← Equiv.sum_comp (Equiv.addRight p)]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun ν _ ↦ ?_
  rw [← Equiv.sum_comp (Equiv.addRight p)]
  rfl

/-- **The kernel of a cell** (Core `lem:cell-energy`, the proof, "The kernel of the cell", the
properties (W), (S), (Perm), (Dec)): for a simple group there are numbers `C_K` and `δ_K > 0`,
which depend on `L`, the numbers `P₀`, `β_d`, `B_r`, `m_c`, the block size `M = L^{eM}`, `α₀`, `α₁`
and `κ`, such that for every family `𝐄` with the constants `(α₀, α₁, E₀, κ)`, every number `β` and
every cube `b` of `π_{j+1}`, the kernel of the cell about its centre (`cellKernel`) is a kernel of
a cell (`IsCellKernel`) with the constant `C_K (E₀ + |β|)` and the rate `δ_K`.

The terms of the family and the counterterm `β A(h_z, ·)` form one family of regular terms
(`RegularFamily.subAction`, `RegularFamily.cellSum_eq_sum_sumIn`); its part of the cell is
`upstream`'s `partialPhi` near `0`
(`RegularFamily.IsRegular.eventually_sum_sumIn_torusMovedMinimiser_eq_partialPhi`), with the
facts of the single terms (`exists_hasNearBounds_toTermFamily`), the coefficients
(`exists_coefficients`) and (Perm)
(`RegularFamily.IsRegular.isCellKernel_partialKernel`).  Not proved. -/
theorem exists_isCellKernel_cellKernel [ConnectedSpace G.carrier] (hsimple : G.IsSimple) {L : ℕ}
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
  -- the sum of the cell is that of the terms of one family of regular terms
  have _ := @RegularFamily.cellSum_eq_sum_sumIn
  have _ := @RegularFamily.IsRegular.subAction_pairSpace
  -- its part of the cell, the facts of the single terms, the coefficients and (Perm)
  have _ := @RegularFamily.IsRegular.eventually_sum_sumIn_torusMovedMinimiser_eq_partialPhi
  have _ := @exists_hasNearBounds_toTermFamily
  have _ := @exists_coefficients
  have _ := @RegularFamily.IsRegular.isCellKernel_partialKernel
  sorry

/-- **The moments of the kernel of a cell vanish up to an error** (Core `lem:cell-energy`, the
proof, (P) and "The moments"): for a simple group there are numbers `C_m` and `δ_m > 0`, which
depend on the numbers of `exists_isCellKernel_cellKernel` and `K₉`, such that for a family `𝐄` with
the covariance (`IsCovariantFamily`) and a coefficient `β` of it with the reference length `ℓ_r`,
`32 M a_k ≤ ℓ_r ≤ ℓ_𝕋`, the moments `T_{μκ,νλ}` (`pairMoment`) of the kernel of every cell are at
most

`C_m E₀ (M⁸ N⁸ e^{−δ_m N} + M¹⁰ e^{−δ_m N_r})` (`CubeSystem.cellEnergyRate`),
`N = ℓ_𝕋/a_{j+1}`, `N_r = ℓ_r/a_{j+1}`.

By (P) the second moments in the difference of the kernel are `M⁴` times those of the polarisation
of `𝐄 − β 𝒜` on the torus, up to an error
(`RegularFamily.IsRegular.norm_polarisationPairMoment_cellTotal_le`,
`HasNearBounds.sum_partialKernel_eq`); these are `(β(𝐄) − β β^a)(δ_{μκ}δ_{νλ} + δ_{μλ}δ_{νκ} −
2δ_{μν}δ_{κλ})` up to an error, by `eq:polarisation-moments` for `𝐄` and by
`lem:action-coefficient`(iii) for the action, which upstream proves as
`RetainedSmallField.action_moments` for the polarisation `actForm` of the action in a zone chart;
and `|β(𝐄) − β| ≤ C_* M⁶ C₉ E₀ e^{−δ₄ N_r/4}` (`IsRefCoeff`).  Then
`IsCellKernel.norm_pairMoment_le`.  The gap is the bridge from the counterterm part of
`RegularFamily.subAction` to upstream's `actForm` and its kernel `polK`.  Not proved. -/
theorem exists_norm_pairMoment_cellKernel_le [ConnectedSpace G.carrier] (hsimple : G.IsSimple)
    {L : ℕ} (hL : 49 ≤ L) {P₀ : DerivedConstants G.lieInput_of_compactSpace L} (hP₀ : P₀.Good)
    {βd : ℝ} (hβd : βd ≤ P₀.βb) (Br : ℝ) (mc eM : ℕ) {α₀ α₁ κ : ℝ} (hα₀ : 0 < α₀)
    (hα₁ : 0 < α₁) (hκ : polarisationKappa ≤ κ) (K₉ : ℝ) :
    ∃ Cm δm : ℝ, 0 ≤ Cm ∧ 0 < δm ∧ ∀ C : CubeSystem, C.L = L → C.eM = eM →
      ∀ (c : DensityConstants C G), c.minimiser.IsMinimalOrbit c.hr c.hG →
      ∀ Pp : PairSpaceParams N C G, Pp.HasNumbers P₀ βd Br mc →
      ∀ {j : ℕ} (hj : j + 1 ≤ C.k) (E : RegularFamily N (C.pi (j + 1) hj) (C.cells (j + 1) hj))
        {E₀ : ℝ},
        E.IsRegular G (fun X ↦ pairSpace Pp (j + 1) ((C.pi (j + 1) hj).unionSites X) α₀ α₁ α₀)
          E₀ κ → c.IsCovariantFamily hj E →
      ∀ {ℓr β : ℝ}, 32 * (C.M : ℝ) * C.L ^ C.k ≤ ℓr → ℓr ≤ C.size →
        c.IsRefCoeff K₉ ℓr hj E E₀ β →
      ∀ (b : (C.pi (j + 1) hj).Idx) (μ κ' ν l : Fin 4),
        ‖pairMoment (c.cellKernel hj E β b) μ κ' ν l‖ ≤
          Cm * E₀ * C.cellEnergyRate (j + 1) ℓr δm := by
  -- the germ of the minimal configurations does not contain the numbers of `c`
  have _ := @DensityConstants.eventuallyEq_familyTotal
  -- (P): the second moments of the kernel of a cell are those of the polarisation of the family
  have _ := @DensityConstants.exists_isRegular_subAction
  have _ := @RegularFamily.IsRegular.norm_polarisationPairMoment_cellTotal_le
  have _ := @HasNearBounds.sum_partialKernel_eq
  -- `lem:action-coefficient`(iii), upstream's, for the counterterm: needs a bridge from the
  -- counterterm part of `RegularFamily.subAction` to `actForm`/`polK` of a zone chart
  have _ := @RetainedSmallField.action_moments
  -- "The moments"
  have _ := @IsCellKernel.norm_pairMoment_le (V := ℂ)
  sorry

/-- **The energy of the affine field is the second derivative of `Φ_□` at an affine unit field**
(Core `lem:cell-energy`, the proof, "The data of the affine field" and "The fine field"): for a
simple group there are numbers `C_f` and `δ_f > 0`, which depend on the numbers of
`exists_isCellKernel_cellKernel`, with the following property.  Let `□` be the cube `b` of
`π_{j+1}`, `c` its centre, a point of `T^{(j+1)}`, `x₀` a site of `□`, `F̂` an antisymmetric family
of elements of `𝔤` with `‖F̂_{κν}‖ ≤ f`, and `N = ℓ_𝕋/a_{j+1}`.  Then there are a unit field `B̃` of
`T^{(j+1)}` with `‖B̃‖ ≤ C_f N a_{j+1}² f`, and `g_ν`, `G̃_{κν}` in `𝔤` with `‖g_ν‖, ‖G̃_{κν}‖ ≤
C_f a_{j+1}² f`, such that `B̃_ν(x + c) = g_ν + ∑_κ G̃_{κν} n_κ(x)` for `|n(x)|_∞ ≤ N/16`, and

`|𝔈_□(F̂) − D²Φ_□(0)[B̃, B̃]| ≤ C_f (E₀ + |β|) M⁸ N⁸ e^{−δ_f N} a_{j+1}⁴ f²`.

In the Core `B̃ = a_j Q_j(χ L^{F̂})`, `χ` a cut-off which is one on the cube of the side `¼ ℓ_𝕋`
about `c`.  The minimal configuration `U_j(e^{isB̃})` is, up to a gauge transformation with values
in `G`, `e^{i a₀ 𝓗(sB̃)}`, and `∂_s 𝓗(sB̃)` at `s = 0` is the minimiser `L̃ + Y` of
`⟨∂X, ∂X⟩` under `a_j Q_j X = B̃` in the Landau gauge of the trivial field
(`lem:action-coefficient`(i), `lem:nested-dirichlet`), with `Y = −G̃ Δ_𝖺 L̃` exponentially small
near `□` (`thm:propagators`(vii), the bound (T3) of the triple at the trivial pair).  The first
derivatives of the terms vanish at the trivial pair, their second derivatives vanish in the gauge
directions, and the domains which reach beyond the cube of the side `⅛ ℓ_𝕋` about `c`, among them
those of `Q_c` not in `Q'_c`, are large (`def:regular-terms`(iii)).  Not proved. -/
theorem exists_norm_cellEnergy_sub_polarisation_le [ConnectedSpace G.carrier]
    (hsimple : G.IsSimple) {L : ℕ} (hL : 49 ≤ L)
    {P₀ : DerivedConstants G.lieInput_of_compactSpace L} (hP₀ : P₀.Good) {βd : ℝ}
    (hβd : βd ≤ P₀.βb) (Br : ℝ) (mc eM : ℕ) {α₀ α₁ κ : ℝ} (hα₀ : 0 < α₀) (hα₁ : 0 < α₁)
    (hκ : polarisationKappa ≤ κ) :
    ∃ Cf δf : ℝ, 0 ≤ Cf ∧ 0 < δf ∧ ∀ C : CubeSystem, C.L = L → C.eM = eM →
      ∀ (c : DensityConstants C G), c.minimiser.IsMinimalOrbit c.hr c.hG →
      ∀ Pp : PairSpaceParams N C G, Pp.HasNumbers P₀ βd Br mc →
      ∀ {j : ℕ} (hj : j + 1 ≤ C.k) (E : RegularFamily N (C.pi (j + 1) hj) (C.cells (j + 1) hj))
        {E₀ : ℝ},
        E.IsRegular G (fun X ↦ pairSpace Pp (j + 1) ((C.pi (j + 1) hj).unionSites X) α₀ α₁ α₀)
          E₀ κ →
      ∀ (β : ℝ) (b : (C.pi (j + 1) hj).Idx), ∀ x₀ ∈ (C.pi (j + 1) hj).sites b,
      ∀ {F : Fin 4 → Fin 4 → Matrix (Fin N) (Fin N) ℂ} {f : ℝ}, (∀ κ' ν, F κ' ν ∈ G.lie) →
        (∀ κ' ν, F ν κ' = -F κ' ν) → (∀ κ' ν, ‖F κ' ν‖ ≤ f) →
      ∃ (g : Fin 4 → GaugeGroup.LieSpace c.hG) (Gt : Fin 4 → Fin 4 → GaugeGroup.LieSpace c.hG)
        (Bt : Fin 4 × Site (C.cellNum (j + 1)) → GaugeGroup.LieSpace c.hG),
        (∀ ν, ‖g ν‖ ≤ Cf * C.spacing (j + 1) ^ 2 * f) ∧
        (∀ κ' ν, ‖Gt κ' ν‖ ≤ Cf * C.spacing (j + 1) ^ 2 * f) ∧
        (∀ b', ‖Bt b'‖ ≤ Cf * C.cellNum (j + 1) * C.spacing (j + 1) ^ 2 * f) ∧
        (∀ ν (x : Site (C.cellNum (j + 1))), (∀ i, |(nc x i : ℝ)| ≤ C.cellNum (j + 1) / 16) →
          Bt (ν, x + C.piCentrePoint hj b) =
            torusAffineForm g Gt ν x) ∧
        ‖E.cellEnergy (C.spacing 0) c.hG β (siteBox ((C.pi (j + 1) hj).centre b) (C.size / 4))
            ((C.pi (j + 1) hj).sites b) x₀ F - polarisation (c.cellPhi hj E β b) Bt Bt‖ ≤
          Cf * (E₀ + |β|) * ((C.M : ℝ) ^ 8 * (C.cellNum (j + 1) : ℝ) ^ 8 *
            Real.exp (-δf * C.cellNum (j + 1))) * C.spacing (j + 1) ^ 4 * f ^ 2 := by
  -- the line of the affine field stays in the spaces of pairs near `s = 0`, where the terms are
  -- holomorphic, so that `𝔈_□` is the derivative of the terms on their domains
  have _ := @eventually_ofCurrent_expMul_mem_pairSpace
  have _ := @RegularFamily.IsRegular.analyticAt_cellSum_expMul
  sorry

end DensityConstants

end WilsonLoop

end CoreLean
