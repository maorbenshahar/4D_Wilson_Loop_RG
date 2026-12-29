module

public import CoreLean.WilsonLoop.Core.PolarisationSymmetry
public import CoreLean.WilsonLoop.Core.SmoothPair
public import CoreLean.WilsonLoop.Proof.CellEnergySteps

/-!
# The energy of an affine field in a cell is exponentially small — Core `lem:cell-energy`

Core `lem:cell-energy` (`Continuum Limit Drafts/BALABAN_CORE.tex`, `sec:regular-values`): for a
family `𝐄` of regular terms of the scale `j` and a coefficient `β_j` of it with a reference length
`ℓ_r`, the second-order part `𝔈_□(F̂)` of the sum of a cell `□` of `π_j`, less the counterterm, at
the affine field `L^{F̂}` of constant curvature is at most

`C_e E₀ (M⁸ N⁸ e^{−δ_e N} + M¹⁰ e^{−δ_e N_r}) a_j⁴ |F̂|²`,

`N = ℓ_𝕋/a_j`, `N_r = ℓ_r/a_j`.  This is the statement by which the counterterm cancels the terms of
the second order in the proof of `eq:theorem-two` (`Proof/RegularValues.lean`).

The steps of the proof are stated in `Proof/CellEnergySteps.lean`, with the covariance
`DensityConstants.IsCovariantFamily` of the families (Core `def:regular-terms`(iv)); this file
assembles them.

## Main statements

* `exists_norm_polarisation_cellPhi_le`: the step "The data of the affine field": the second
  derivative of the sum of a cell at the minimal configurations is small at a unit field which is
  affine about the centre of the cell.
* `exists_norm_cellEnergy_le`: **Core `lem:cell-energy`**, from the steps.

## Implementation notes

* **The covariance is needed.**  `RegularFamily.IsRegular` does not contain the clause (iv) of
  `def:regular-terms` (ledger #85), and without the reflections the lemma is false: a density
  `∑ tr F_{μν} F_{μκ}`, `ν ≠ κ`, is invariant under the gauge transformations, the translations and
  the permutations of the coordinates, but is not a multiple of the action.  The clause enters only
  through the coefficients `Π(b, b')` of `prop:polarisation`(ii), (iv), so it is asked of the total
  at the minimal configurations near the trivial one.
* **The radii and the bound.**  The numbers of the family are any `α₀, α₁ > 0`, `κ` beyond the
  threshold of `prop:polarisation` and `E₀`, not only those of the first family: the Core applies
  the lemma also to the second family with its own bound and coefficient.
* **What the constants depend on**: the group, `L`, the numbers of the spaces of pairs, the block
  size `M`, `α₀`, `α₁`, `κ` and the number `K₉` of the coefficients with a reference length; not on
  the torus, the scale, the family, `E₀`, `β_j` or `ℓ_r`.  They do not depend on the numbers of
  `thm:minimiser` in `c` either: these enter through the germ of the minimal configurations at the
  trivial data only, which is the same for all of them (`eventuallyEq_torusMovedMinimiser`,
  `DensityConstants.eventuallyEq_familyTotal`).
* **The derivative is that of the terms.**  A family is constrained on the spaces of pairs only,
  and `𝔈_□` is a derivative along a line of pairs.  The line stays in the spaces near `s = 0`, for
  every set of sites (`eventually_ofCurrent_expMul_mem_pairSpace`), where the terms are holomorphic
  (`RegularFamily.IsRegular.analyticAt_cellSum_expMul`), so no free value of a term is read.  The
  same holds for the minimal configurations near the trivial data
  (`eventually_ofCurrent_zoneE_mem_pairSpace`).
* **The step "The kernel of the cell"** uses the polarisation of a part of the terms
  (`Core/PartialPolarisation.lean`).  The Core takes the kernel of all the domains with a base point
  in the cell and says that it is invariant under the permutations of the coordinates about the
  centre.  Clause (v) of `def:regular-terms`, which this needs, holds for the domains in less than
  half the torus only.  So the part to take is that of the domains in `Q'_c`, the sites within
  `¼ ℓ_𝕋 - a₀` of `c`: `Q'_c` is invariant, and its domains lie in less than half the torus
  (`Scales.fitsHalfTorus_siteBox`), which those of the Core's `Q_c` of the statement need not (its
  closed cells fill a cube of the side `½ ℓ_𝕋`); the domains of `Q_c` not in `Q'_c` leave `Q'_c` and
  are large (`CubeSystem.le_linearSize_of_mem_outerDomains`), so they join the error.  The kernel
  has the property (Perm) without an error (`RegularFamily.IsRegular.isCellKernel_partialKernel`).
  The other domains then enter in the sum over the translations of the grid, where the Core has
  their error anyway.  That
  sum bounds the second moments of the kernel by those of the polarisation of the family
  (`RegularFamily.IsRegular.norm_polarisationPairMoment_cellTotal_le`, `Core/CellMoments.lean`).
  The family of the lemma has the facts of the single terms which this step uses
  (`exists_hasNearBounds_toTermFamily`, Core `prop:near-derivatives`), with constants which depend
  on `α₀`, `α₁` through `min{α₀, α₁, a}`: the lemma asks no smallness of `α₀`, `α₁`, and
  `prop:near-derivatives` asks `α₀, α₁ ≤ a₆`.  The sum of the terms of the cell at the minimal
  configurations is the function whose polarisation that file bounds
  (`RegularFamily.IsRegular.eventually_sum_sumIn_torusMovedMinimiser_eq_partialPhi`).
* **The counterterm** is a part of the family.  The functions `β_j A(h_z, ·)` form a family of
  regular terms on the smaller spaces with `√N α₀ ≤ ½`, and so does the family of the lemma less its
  counterterm, with a multiple of `E₀` as its bound, since `|β_j| ≤ C E₀` by `prop:polarisation`(i)
  (`DensityConstants.exists_isRegular_subAction`); the sum of the cell is the sum of the terms of
  this family (`RegularFamily.cellSum_siteBox_eq_sum_sumIn`).
* **The step "The moments"** of the proof is `IsCellKernel.norm_pairMoment_le`
  (`Core/TwoPointMoments.lean`).

## References

* Core `lem:cell-energy`, `def:regular-terms`(iv), `prop:polarisation`,
  `def:reference-coefficient`.
-/

@[expose] public section

open Filter
open scoped Topology Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace WilsonLoop

open RetainedSmallField Polarisation

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

/-- **The second derivative of `Φ_□` at a unit field which is affine about the centre of the cell
is exponentially small** (Core `lem:cell-energy`, the proof, "The data of the affine field": the
identity `Φ''_□(0)[B̃, B̃] = ∑ tr(G̃G̃) T + ε |F̂|² a_j⁴ = ε |F̂|² a_j⁴`).  For a simple group and
every number `A` there are numbers `C_p ≥ 0` and `δ_p > 0` with the following property.  Let
`𝐄` be a family with the constants `(α₀, α₁, E₀, κ)` and the covariance, `β` a coefficient of it
with the reference length `ℓ_r`, `32 M a_k ≤ ℓ_r ≤ ℓ_𝕋`, `□` the cube `b` of `π_{j+1}` with the
centre `c`, and `B̃` a unit field of `T^{(j+1)}` with `‖B̃‖ ≤ A N a_{j+1}² f` which is affine,
`B̃_ν(x + c) = g_ν + ∑_κ G̃_{κν} n_κ(x)`, for `|n(x)|_∞ ≤ N/16`, with `‖g_ν‖, ‖G̃_{κν}‖ ≤
A a_{j+1}² f`.  Then, for `N = ℓ_𝕋/a_{j+1}`, `N_r = ℓ_r/a_{j+1}`,

`|D²Φ_□(0)[B̃, B̃]| ≤ C_p E₀ (M⁸ N⁸ e^{−δ_p N} + M¹⁰ e^{−δ_p N_r}) a_{j+1}⁴ f²`.

The second derivative is the form of the kernel of the cell
(`DensityConstants.polarisation_cellPhi_eq_cellKernelForm`), a kernel of a cell
(`DensityConstants.exists_isCellKernel_cellKernel`) whose moments are small
(`DensityConstants.exists_norm_pairMoment_cellKernel_le`), and the form of such a kernel at an
affine field is at most its moments, up to errors (`IsCellKernel.norm_cellKernelForm_le`). -/
theorem exists_norm_polarisation_cellPhi_le [ConnectedSpace G.carrier] (hsimple : G.IsSimple)
    {L : ℕ} (hL : 49 ≤ L) {P₀ : DerivedConstants G.lieInput_of_compactSpace L} (hP₀ : P₀.Good)
    {βd : ℝ} (hβd : βd ≤ P₀.βb) (Br : ℝ) (mc eM : ℕ) {α₀ α₁ κ : ℝ} (hα₀ : 0 < α₀)
    (hα₁ : 0 < α₁) (hκ : polarisationKappa ≤ κ) (K₉ A : ℝ) :
    ∃ Cp δp : ℝ, 0 ≤ Cp ∧ 0 < δp ∧ ∀ C : CubeSystem, C.L = L → C.eM = eM →
      ∀ (c : DensityConstants C G), c.minimiser.IsMinimalOrbit c.hr c.hG →
      ∀ Pp : PairSpaceParams N C G, Pp.HasNumbers P₀ βd Br mc →
      ∀ {j : ℕ} (hj : j + 1 ≤ C.k) (E : RegularFamily N (C.pi (j + 1) hj) (C.cells (j + 1) hj))
        {E₀ : ℝ},
        E.IsRegular G (fun X ↦ pairSpace Pp (j + 1) ((C.pi (j + 1) hj).unionSites X) α₀ α₁ α₀)
          E₀ κ → c.IsCovariantFamily hj E →
      ∀ {ℓr β : ℝ}, 32 * (C.M : ℝ) * C.L ^ C.k ≤ ℓr → ℓr ≤ C.size →
        c.IsRefCoeff K₉ ℓr hj E E₀ β →
      ∀ (b : (C.pi (j + 1) hj).Idx) {f : ℝ} (g : Fin 4 → GaugeGroup.LieSpace c.hG)
        (Gt : Fin 4 → Fin 4 → GaugeGroup.LieSpace c.hG)
        (Bt : Fin 4 × Site (C.cellNum (j + 1)) → GaugeGroup.LieSpace c.hG),
        (∀ ν, ‖g ν‖ ≤ A * C.spacing (j + 1) ^ 2 * f) →
        (∀ κ' ν, ‖Gt κ' ν‖ ≤ A * C.spacing (j + 1) ^ 2 * f) →
        (∀ b', ‖Bt b'‖ ≤ A * C.cellNum (j + 1) * C.spacing (j + 1) ^ 2 * f) →
        (∀ ν (x : Site (C.cellNum (j + 1))), (∀ i, |(nc x i : ℝ)| ≤ C.cellNum (j + 1) / 16) →
          Bt (ν, x + C.piCentrePoint hj b) = torusAffineForm g Gt ν x) →
        ‖polarisation (c.cellPhi hj E β b) Bt Bt‖ ≤
          Cp * E₀ * ((C.M : ℝ) ^ 8 * (C.cellNum (j + 1) : ℝ) ^ 8 *
                Real.exp (-δp * C.cellNum (j + 1)) +
              (C.M : ℝ) ^ 10 * Real.exp (-δp * (ℓr / C.L ^ (j + 1)))) *
            C.spacing (j + 1) ^ 4 * f ^ 2 := by
  obtain ⟨Cβ, hCβ, Hβ⟩ := DensityConstants.exists_norm_familyCoeff_le (by omega : 28 ≤ L) hP₀ eM
    hα₀ hα₁
  obtain ⟨CK, δK, hCK, hδK, HK⟩ := DensityConstants.exists_isCellKernel_cellKernel hsimple hL hP₀
    hβd Br mc eM hα₀ hα₁ hκ
  obtain ⟨Cm, δm, hCm, hδm, Hm⟩ := DensityConstants.exists_norm_pairMoment_cellKernel_le hsimple
    hL hP₀ hβd Br mc eM hα₀ hα₁ hκ K₉
  -- the powers of `N` which the rate absorbs
  set D₁ : ℝ := (Nat.factorial 5 : ℝ) / (δK / 4) ^ 5 * Real.exp (δK / 4)
  set D₂ : ℝ := (Nat.factorial 2 : ℝ) / (δK / 32) ^ 2 * Real.exp (δK / 32)
  set Bβ := Cβ + |K₉|
  refine ⟨256 * A ^ 2 * Cm + 9 * A ^ 2 * CK * (1 + Bβ) *
    (16 * 8 * 27 * Real.exp (2 * δK) * D₁ + 32 * D₂), min (δK / 32) δm, by positivity,
    lt_min (by positivity) hδm, ?_⟩
  intro C hCL hCM c hc Pp hPp j hj E E₀ hE hcov ℓr β hℓ hℓ' hβ b f g Gt Bt hg hGt hBt haff
  have hE₀ : 0 ≤ E₀ := hE.nonneg fun _ ↦ ⟨_, PairOn.trivial_mem_pairSpace hα₀.le hα₁.le hα₀.le⟩
  have hβB : |β| ≤ Bβ * E₀ := hβ.abs_le (le_trans (by positivity) hℓ) hE₀
    (Hβ C hCL hCM c hc Pp hPp.sameNumbers (hPp.βd_eq.trans_le hβd) hj E
      (le_polarisationKappa.trans hκ) hE)
  -- the second derivative is the form of the kernel of the cell
  rw [c.polarisation_cellPhi_eq_cellKernelForm hj hsimple
    (c.cellPhi_comp_adField hj hL hP₀ hβd hCL hc hPp hα₀ hα₁ hE β b)]
  set n : ℝ := (C.cellNum (j + 1) : ℝ) with hn
  set θ := A * C.spacing (j + 1) ^ 2 * f
  have hθ : 0 ≤ θ := (norm_nonneg _).trans (hGt 0 0)
  have hn₁ : 1 ≤ n := by
    have := C.toScales.two_le_cellNum (j + 1)
    rw [hn]
    exact_mod_cast (by omega : 1 ≤ C.cellNum (j + 1))
  have key := (HK C hCL hCM c hc Pp hPp hj E hE β b).norm_cellKernelForm_le
    (even_two_mul _) hδK.le (Hm C hCL hCM c hc Pp hPp hj E hE hcov hℓ hℓ' hβ b) hg hGt
    (b := 3 * n * θ) (R := n / 16) haff (fun ν x ↦ (hBt _).trans (by nlinarith)) (by nlinarith)
  refine key.trans ?_
  simp only [← hn]
  -- the rate `δ_p` absorbs the powers of `N`
  set δp := min (δK / 32) δm
  set X := (C.M : ℝ) ^ 8 * n ^ 8 * Real.exp (-δp * n) with hXd
  set Y := (C.M : ℝ) ^ 10 * Real.exp (-δp * (ℓr / C.L ^ (j + 1))) with hYd
  have hn₀ : 0 ≤ n := zero_le_one.trans hn₁
  have hδp : δp + δK / 4 ≤ δK / 2 := by linarith [min_le_left (δK / 32) δm]
  have hδp' : δp + δK / 32 ≤ δK / 16 := by linarith [min_le_left (δK / 32) δm]
  have hM : (1 : ℝ) ≤ (C.M : ℝ) ^ 8 :=
    one_le_pow₀ (by exact_mod_cast Nat.one_le_pow _ _ C.L_pos)
  have hX : n ^ 8 * Real.exp (-(δp * n)) ≤ X := by
    rw [hXd, ← neg_mul, mul_assoc]
    exact le_mul_of_one_le_left (by positivity) hM
  have hP : (C.M : ℝ) ^ 8 * n ^ 8 * Real.exp (-δm * n) +
      (C.M : ℝ) ^ 10 * Real.exp (-δm * (ℓr / C.L ^ (j + 1))) ≤ X + Y := by
    have hNr : 0 ≤ ℓr / (C.L : ℝ) ^ (j + 1) := div_nonneg (le_trans (by positivity) hℓ)
      (by positivity)
    have hδ := min_le_right (δK / 32) δm
    rw [hXd, hYd]
    exact add_le_add (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith)) (by positivity))
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith)) (by positivity))
  have hQ : n ^ 2 * (n ^ 4 * ((n + 2) ^ 3 * n ^ 4 * Real.exp (-δK * (n / 2 - 2)))) ≤
      27 * Real.exp (2 * δK) * D₁ * X := by
    have h₁ := Real.pow_add_mul_exp_neg_le 8 5 (by positivity : 0 < δK / 4) hδp hn₀
    have h₂ : (n + 2) ^ 3 ≤ 27 * n ^ 3 := by
      have : n + 2 ≤ 3 * n := by linarith
      calc (n + 2) ^ 3 ≤ (3 * n) ^ 3 := by gcongr
        _ = 27 * n ^ 3 := by ring
    have e : Real.exp (-δK * (n / 2 - 2)) = Real.exp (2 * δK) * Real.exp (-(δK / 2 * n)) := by
      rw [← Real.exp_add]
      ring_nf
    rw [e]
    calc n ^ 2 * (n ^ 4 * ((n + 2) ^ 3 * n ^ 4 * (Real.exp (2 * δK) * Real.exp (-(δK / 2 * n)))))
        ≤ n ^ 2 * (n ^ 4 * (27 * n ^ 3 * n ^ 4 * (Real.exp (2 * δK) *
            Real.exp (-(δK / 2 * n))))) := by gcongr
      _ = 27 * Real.exp (2 * δK) * (n ^ (8 + 5) * Real.exp (-(δK / 2 * n))) := by ring
      _ ≤ 27 * Real.exp (2 * δK) * (D₁ * (n ^ 8 * Real.exp (-(δp * n)))) := by gcongr
      _ ≤ 27 * Real.exp (2 * δK) * D₁ * X := by
        rw [← mul_assoc]
        gcongr
  have hR : n ^ 2 * n ^ 8 * Real.exp (-δK * (n / 16)) ≤ D₂ * X := by
    have h₁ := Real.pow_add_mul_exp_neg_le 8 2 (by positivity : 0 < δK / 32) hδp' hn₀
    calc n ^ 2 * n ^ 8 * Real.exp (-δK * (n / 16)) = n ^ (8 + 2) * Real.exp (-(δK / 16 * n)) := by
          ring_nf
      _ ≤ D₂ * (n ^ 8 * Real.exp (-(δp * n))) := h₁
      _ ≤ D₂ * X := by gcongr
  have hβ' : E₀ + |β| ≤ (1 + Bβ) * E₀ := by linarith
  set s := C.spacing (j + 1) ^ 4 * f ^ 2
  have hθs : θ ^ 2 = A ^ 2 * s := by ring
  have hY : 0 ≤ Y := by positivity
  calc _ = 256 * A ^ 2 * Cm * E₀ * s * ((C.M : ℝ) ^ 8 * n ^ 8 * Real.exp (-δm * n) +
          (C.M : ℝ) ^ 10 * Real.exp (-δm * (ℓr / C.L ^ (j + 1)))) +
        1152 * A ^ 2 * CK * s * (E₀ + |β|) *
          (n ^ 2 * (n ^ 4 * ((n + 2) ^ 3 * n ^ 4 * Real.exp (-δK * (n / 2 - 2))))) +
        288 * A ^ 2 * CK * s * (E₀ + |β|) * (n ^ 2 * n ^ 8 * Real.exp (-δK * (n / 16))) := by
        have e : (3 * n * θ) ^ 2 = 9 * n ^ 2 * (A ^ 2 * s) := by rw [← hθs]; ring
        rw [hθs, e]
        ring
    _ ≤ 256 * A ^ 2 * Cm * E₀ * s * (X + Y) +
        1152 * A ^ 2 * CK * s * ((1 + Bβ) * E₀) * (27 * Real.exp (2 * δK) * D₁ * X) +
        288 * A ^ 2 * CK * s * ((1 + Bβ) * E₀) * (D₂ * X) := by gcongr
    _ ≤ _ := by
      have : 0 ≤ 9 * A ^ 2 * CK * (1 + Bβ) * (16 * 8 * 27 * Real.exp (2 * δK) * D₁ + 32 * D₂) *
          E₀ * s * Y := by positivity
      linarith

/-- **Core `lem:cell-energy`: the energy of an affine field in a cell.**  For a simple group there
are numbers `C_e` and `δ_e > 0`, depending on the constants of the construction, with the following
property.  Let `𝐄` be a family of regular terms of the scale `j + 1` on the spaces of pairs with the
constants `(α₀, α₁, E₀, κ)`, covariant under the isometries of the torus
(`DensityConstants.IsCovariantFamily`), and let `β` be a coefficient of `𝐄` with the reference
length `ℓ_r`, `32 M a_k ≤ ℓ_r ≤ ℓ_𝕋`.  Let `□` be a cell, a cube of `π_{j+1}`, with the centre `c`,
`x₀` a site in `□`, `Q_c` the cube of the side `½ ℓ_𝕋` about `c`, and `F̂` an antisymmetric family
of elements of `𝔤` with `‖F̂_{κν}‖ ≤ f`.  Then, for `N = ℓ_𝕋/a_{j+1}`, `N_r = ℓ_r/a_{j+1}`,

`|𝔈_□(F̂)| ≤ C_e E₀ (M⁸ N⁸ e^{−δ_e N} + M¹⁰ e^{−δ_e N_r}) a_{j+1}⁴ f²`.

Here `ℓ_r` is measured in units of `a₀`, as in `DensityConstants.IsRefCoeff`, and `Q_c` is the set
of the sites within `¼ ℓ_𝕋` of `c`: a cube of `π_{j+1}` lies in the cube of the side `½ ℓ_𝕋`
exactly when its sites do.  The pairs of `e^{i a₀ s L^{F̂}}` lie in the spaces of pairs for `s` near
`0`, and the sum of the cell is holomorphic in `s` there
(`RegularFamily.IsRegular.analyticAt_cellSum_expMul`), so that `𝔈_□(F̂)` is the derivative of the
terms on their domains.

*The proof* is that of the Core, assembled from its steps: "The fine field"
(`DensityConstants.exists_norm_cellEnergy_sub_polarisation_le`) makes `𝔈_□(F̂)` the second
derivative of the sum `Φ_□` of the cell at the minimal configurations (`DensityConstants.cellPhi`)
at a unit field which is affine about `c`, up to an error, and "The data of the affine field"
(`exists_norm_polarisation_cellPhi_le`) bounds that second derivative by the moments of the kernel
of the cell. -/
theorem exists_norm_cellEnergy_le [ConnectedSpace G.carrier] (hsimple : G.IsSimple) {L : ℕ}
    (hL : 49 ≤ L) {P₀ : DerivedConstants G.lieInput_of_compactSpace L} (hP₀ : P₀.Good) {βd : ℝ}
    (hβd : βd ≤ P₀.βb) (Br : ℝ) (mc eM : ℕ) {α₀ α₁ κ : ℝ} (hα₀ : 0 < α₀) (hα₁ : 0 < α₁)
    (hκ : polarisationKappa ≤ κ) (K₉ : ℝ) :
    ∃ Ce δe : ℝ, 0 < δe ∧ ∀ C : CubeSystem, C.L = L → C.eM = eM →
      ∀ (c : DensityConstants C G), c.minimiser.IsMinimalOrbit c.hr c.hG →
      ∀ Pp : PairSpaceParams N C G, Pp.HasNumbers P₀ βd Br mc →
      ∀ {j : ℕ} (hj : j + 1 ≤ C.k) (E : RegularFamily N (C.pi (j + 1) hj) (C.cells (j + 1) hj))
        {E₀ : ℝ},
        E.IsRegular G (fun X ↦ pairSpace Pp (j + 1) ((C.pi (j + 1) hj).unionSites X) α₀ α₁ α₀)
          E₀ κ → c.IsCovariantFamily hj E →
      ∀ {ℓr β : ℝ}, 32 * (C.M : ℝ) * C.L ^ C.k ≤ ℓr → ℓr ≤ C.size →
        c.IsRefCoeff K₉ ℓr hj E E₀ β →
      ∀ (b : (C.pi (j + 1) hj).Idx), ∀ x₀ ∈ (C.pi (j + 1) hj).sites b,
      ∀ {F : Fin 4 → Fin 4 → Matrix (Fin N) (Fin N) ℂ} {f : ℝ}, (∀ κ' ν, F κ' ν ∈ G.lie) →
        (∀ κ' ν, F ν κ' = -F κ' ν) → (∀ κ' ν, ‖F κ' ν‖ ≤ f) →
        ‖E.cellEnergy (C.spacing 0) c.hG β
            (siteBox ((C.pi (j + 1) hj).centre b) (C.size / 4))
            ((C.pi (j + 1) hj).sites b) x₀ F‖ ≤
          Ce * E₀ * ((C.M : ℝ) ^ 8 * (C.cellNum (j + 1) : ℝ) ^ 8 *
                Real.exp (-δe * C.cellNum (j + 1)) +
              (C.M : ℝ) ^ 10 * Real.exp (-δe * (ℓr / C.L ^ (j + 1)))) *
            C.spacing (j + 1) ^ 4 * f ^ 2 := by
  obtain ⟨Cβ, hCβ, Hβ⟩ := DensityConstants.exists_norm_familyCoeff_le (by omega : 28 ≤ L) hP₀ eM
    hα₀ hα₁
  obtain ⟨Cf, δf, hCf, hδf, Hf⟩ := DensityConstants.exists_norm_cellEnergy_sub_polarisation_le
    hsimple hL hP₀ hβd Br mc eM hα₀ hα₁ hκ
  obtain ⟨Cp, δp, hCp, hδp, Hp⟩ := exists_norm_polarisation_cellPhi_le hsimple hL hP₀ hβd Br mc eM
    hα₀ hα₁ hκ K₉ Cf
  refine ⟨Cf * (1 + (Cβ + |K₉|)) + Cp, min δf δp, lt_min hδf hδp, ?_⟩
  intro C hCL hCM c hc Pp hPp j hj E E₀ hE hcov ℓr β hℓ hℓ' hβ b x₀ hx₀ F f hF hFa hFf
  have hE₀ : 0 ≤ E₀ := hE.nonneg fun _ ↦ ⟨_, PairOn.trivial_mem_pairSpace hα₀.le hα₁.le hα₀.le⟩
  have hβB : |β| ≤ (Cβ + |K₉|) * E₀ := hβ.abs_le (le_trans (by positivity) hℓ) hE₀
    (Hβ C hCL hCM c hc Pp hPp.sameNumbers (hPp.βd_eq.trans_le hβd) hj E
      (le_polarisationKappa.trans hκ) hE)
  -- "The fine field": the energy is the second derivative of `Φ_□` at an affine unit field
  obtain ⟨g, Gt, Bt, hg, hGt, hBt, haff, hfine⟩ :=
    Hf C hCL hCM c hc Pp hPp hj E hE β b x₀ hx₀ hF hFa hFf
  -- "The data of the affine field": that second derivative is small
  have hpol := Hp C hCL hCM c hc Pp hPp hj E hE hcov hℓ hℓ' hβ b g Gt Bt hg hGt hBt haff
  -- the smaller rate
  set n : ℝ := (C.cellNum (j + 1) : ℝ)
  set Nr := ℓr / (C.L : ℝ) ^ (j + 1)
  have hn₀ : 0 ≤ n := Nat.cast_nonneg _
  have hNr : 0 ≤ Nr := div_nonneg (le_trans (by positivity) hℓ) (by positivity)
  set δe := min δf δp
  set X := (C.M : ℝ) ^ 8 * n ^ 8 * Real.exp (-δe * n)
  set Y := (C.M : ℝ) ^ 10 * Real.exp (-δe * Nr)
  have hf : (C.M : ℝ) ^ 8 * n ^ 8 * Real.exp (-δf * n) ≤ X :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith [min_le_left δf δp]))
      (by positivity)
  have hp : (C.M : ℝ) ^ 8 * n ^ 8 * Real.exp (-δp * n) + (C.M : ℝ) ^ 10 * Real.exp (-δp * Nr) ≤
      X + Y := by
    have := min_le_right δf δp
    exact add_le_add
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith)) (by positivity))
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith)) (by positivity))
  have hβ' : E₀ + |β| ≤ (1 + (Cβ + |K₉|)) * E₀ := by linarith
  have hY : 0 ≤ Cf * (1 + (Cβ + |K₉|)) * E₀ * Y * (C.spacing (j + 1) ^ 4 * f ^ 2) := by
    positivity
  calc _ ≤ _ := norm_le_norm_sub_add _ (polarisation (c.cellPhi hj E β b) Bt Bt)
    _ ≤ _ := add_le_add hfine hpol
    _ ≤ Cf * ((1 + (Cβ + |K₉|)) * E₀) * X * C.spacing (j + 1) ^ 4 * f ^ 2 +
        Cp * E₀ * (X + Y) * C.spacing (j + 1) ^ 4 * f ^ 2 := by gcongr
    _ ≤ _ := by nlinarith

end WilsonLoop

end CoreLean
