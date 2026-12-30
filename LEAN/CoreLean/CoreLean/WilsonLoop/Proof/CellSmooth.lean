module

public import CoreLean.WilsonLoop.Core.BoxShellWeight
public import CoreLean.WilsonLoop.Core.CellAction
public import CoreLean.WilsonLoop.Core.CellAffine
public import CoreLean.WilsonLoop.Core.CellAffineBounds
public import CoreLean.WilsonLoop.Core.CellAffineCurrent
public import CoreLean.WilsonLoop.Core.CellAssembly
public import CoreLean.WilsonLoop.Core.CellChart
public import CoreLean.WilsonLoop.Core.CellDirections
public import CoreLean.WilsonLoop.Core.CellChartValue
public import CoreLean.WilsonLoop.Core.CellCrossTerms
public import CoreLean.WilsonLoop.Core.CellEnergyPolarisation
public import CoreLean.WilsonLoop.Core.CellGaugeContinuation
public import CoreLean.WilsonLoop.Core.CellNear
public import CoreLean.WilsonLoop.Core.CellOmitted
public import CoreLean.WilsonLoop.Core.CellWard
public import CoreLean.WilsonLoop.Core.CellSumBounds
public import CoreLean.WilsonLoop.Core.DomainSum
public import CoreLean.WilsonLoop.Core.LinearSizeDiameter
public import CoreLean.WilsonLoop.Core.SecondOrder
public import CoreLean.WilsonLoop.Core.SmoothPairSpace
public import CoreLean.WilsonLoop.Core.SpacingsWeightedDistance
public import CoreLean.WilsonLoop.Core.WeightedActionCongr
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Complex.TaylorRemainder
public import CoreLean.WilsonLoop.Proof.CellEnergy
public import CoreLean.WilsonLoop.Proof.CellEnergyAllBlockSizes
public import CoreLean.WilsonLoop.Proof.FamilyCoefficientBound

/-!
# The near sum of a cell at a smooth pair — Core `lem:cell-smooth`

## Main definitions

* `CubeGrid.cellBox` and `CubeGrid.cellDomains` give the cube and the domains at a cutoff
  independent of a label. At the cutoff `Label.cellReach` the cube is `Label.lowerCellCube`.
* `RegularFamily.nearCellSum` is Δ_* of `eq:cell-smooth`.

## Main statements

* `exists_norm_nearCellSum_le_all_mc` states Core `lem:cell-smooth` for the families of
  `lem:cell-energy`, for every block size `M_c` of the spaces of pairs. The proof reduces it
  to the comparison with real affine energies and per-domain errors in "The quadratic part".
  `hasNearCellComparison` proves the comparison before either sum.
* `exists_norm_nearCellSum_le` is upstream's statement, with `M_c` beyond the threshold of
  `exists_norm_cellEnergy_le`; it is the case of the threshold `0` of the former.
* `exists_mem_pairSpace_of_isSmoothPairRep` proves membership on the box.
* `RegularFamily.IsRegular.norm_sub_quadratic_le` bounds the Taylor remainder on a line
  in equivariant coordinates. The coordinates must map the line into the term's domain.
* `norm_sum_cellDomains_le` and `norm_cellEnergy_le_of_refLength` give the final sums
  and the absorption of the exponential errors.

## Implementation notes

The Core gives the second entry only on interior bonds. `PairOn.interiorPart` fills the
other entries with zero before restriction. The counterterm uses the original configuration.
All lengths of boxes and the reference length are measured in units of the fine spacing.

## References

Core `sec:regular-values`, `def:smooth-pair`, `lem:cell-smooth`, `eq:cell-smooth`,
`lem:cell-energy`, `def:regular-terms`.
-/

@[expose] public section

open Finset Filter
open scoped Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop

open RetainedSmallField

variable {N n : ℕ} [NeZero n]

variable [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] [ConnectedSpace G.carrier]

omit [CompactSpace G.carrier] [ConnectedSpace G.carrier] in
@[simp]
theorem RegularFamily.nearCellSum_trivial {π c : CubeGrid n} (E : RegularFamily N π c)
    (β : ℝ) (b : π.Idx) (D : ℕ) :
    E.nearCellSum β b D .trivial (1 : Site n → G.carrier) = 0 := by
  have e : (fun x : Site n ↦ ((1 : Site n → G.carrier) x :
      (Matrix (Fin N) (Fin N) ℂ)ˣ)) = 1 := rfl
  unfold nearCellSum
  rw [e, PairOn.gauge_one]
  simp [weightedAction_trivial]

/-- Agreement of the readings in Core `lem:cell-smooth`, "The near domains".
First change the boundary entries by interior locality, then use gauge invariance. -/
theorem RegularFamily.IsRegular.interiorPart_gauge_eq {C : CubeSystem} {j : ℕ} {hj : j ≤ C.k}
    {E : RegularFamily N (C.pi j hj) (C.cells j hj)} {P : PairSpaceParams N C G}
    {α₀ α₁ E₀ κ : ℝ}
    (hE : E.IsRegular G (fun X ↦ pairSpace P j ((C.pi j hj).unionSites X) α₀ α₁ α₀) E₀ κ)
    {X : Finset (C.pi j hj).Idx} (hX : X ∈ Cubes.domains (C.pi j hj).num)
    {Q : Finset (Site C.size)} (hQ : (C.pi j hj).unionSites X ⊆ Q)
    {q : PairOn N Q} {u : Site C.size → G.carrier}
    (hu : (q.gauge fun x ↦ u x).interiorPart.restrict hQ ∈
      pairSpace P j ((C.pi j hj).unionSites X) α₀ α₁ α₀)
    (hq : q.restrict hQ ∈ pairSpace P j ((C.pi j hj).unionSites X) α₀ α₁ α₀)
    (z : (C.cells j hj).Idx) (hz : z ∈ (C.cells j hj).pointsIn ((C.pi j hj).unionSites X)) :
    E X ((q.gauge fun x ↦ u x).interiorPart.restrict hQ) z = E X (q.restrict hQ) z := by
  have hmem : ∀ r ∈ pairSpace P j ((C.pi j hj).unionSites X) α₀ α₁ α₀,
      PairOn.MemComplexified G r := by
    rintro r ⟨_, _, hr, _⟩ b
    exact ⟨hr.U_mem_complexified P.setting.hG b, hr.J_mem b⟩
  have hloc := hE.interiorLocalOn P.setting.hG
    (fun _ _ ↦ pairSpace_interiorSaturated _ _ _ _ _ _) hX hz
  rw [← hE.gauge_invariant X hX z hz _ hq (fun x ↦ u x) (fun x ↦ (u x).2)]
  exact (hloc _ hu (hmem _ hu) _ ((hmem _ hq).gauge P.setting.hG
    fun x ↦ G.carrier_le_complexified (u x).2)
    ((PairOn.eqOnInterior_interiorPart _).restrict hQ).symm).symm

open GaugeGroup Metric in
omit [NeZero N] [CompactSpace G.carrier] [ConnectedSpace G.carrier] in
/-- Core `lem:cell-smooth`, "The third order", in any equivariant coordinates `φ` of a
regular term through the trivial pair. The coordinate neighbourhood need only contain
the disc on the chosen line. The constant gauge transformations kill the linear term. -/
theorem RegularFamily.IsRegular.norm_sub_quadratic_le {π c : CubeGrid n}
    {E : RegularFamily N π c} {D : PairSets N π} {E₀ κ : ℝ} (hE : E.IsRegular G D E₀ κ)
    (hsimple : G.IsSimple) {hG : G.LieInput}
    {X : Finset π.Idx} (hX : X ∈ Cubes.domains π.num)
    {z : c.Idx} (hz : z ∈ c.pointsIn (π.unionSites X))
    {ι : Type*} [Finite ι] {U : Set (ι → G.lieCSubmodule hG)} (hU : U ∈ 𝓝 0)
    (φ : (ι → G.lieCSubmodule hG) → PairOn N (π.unionSites X)) (h₀ : φ 0 = .trivial)
    (hφ : DifferentiableOn ℂ (PairOn.toAmbient ∘ φ) U)
    (hmem : ∀ v ∈ U, φ v ∈ D X ∧ (φ v).MemComplexified G)
    (hact : ∀ (w : G.carrier) v, φ (realField hG ι (adField hG ι w v)) =
      (φ (realField hG ι v)).gauge fun _ ↦ w)
    {V : ι → G.lieCSubmodule hG} {r : ℝ} (hr : 2 ≤ r)
    (hline : ∀ s ∈ ball (0 : ℂ) r, s • V ∈ U) :
    ‖E X (φ V) z - E X .trivial z - (2 : ℂ)⁻¹ •
      fderiv ℂ (fderiv ℂ (fun s : ℂ ↦ E X (φ (s • V)) z)) 0 1 1‖ ≤
      2 * (E₀ * Real.exp (-κ * π.linSize X)) * (1 / r) ^ 3 := by
  let _ := Fintype.ofFinite ι
  let f := fun v ↦ E X (φ v) z
  have hf : DifferentiableOn ℂ f U :=
    (hE.holomorphicNear _ hX _ hz).holomorphicOn.differentiableOn_comp hφ (fun v hv ↦ hmem v hv)
  have hdf := hf.differentiableAt hU
  have hzero : fderiv ℂ f 0 = 0 := by
    refine fderiv_eq_zero_of_adInvariant hsimple hdf fun w ↦ ?_
    have ht : Tendsto (realField hG ι) (𝓝 0) (𝓝 0) := by
      simpa using (realField hG ι).continuous.tendsto 0
    filter_upwards [ht hU] with v hv
    dsimp only [f]
    rw [hact]
    exact hE.gauge_invariant _ hX _ hz _ (hmem _ hv).1 _ fun _ ↦ w.2
  let l := fun s : ℂ ↦ s • V
  have hl : Differentiable ℂ l := by unfold l; fun_prop
  have hd : fderiv ℂ (f ∘ l) 0 = 0 := by
    have he : l 0 = 0 := zero_smul _ _
    rw [fderiv_comp _ (he.symm ▸ hdf : DifferentiableAt ℂ f (l 0)) (hl 0), he, hzero]
    rfl
  have ha := (hf.comp hl.differentiableOn hline).analyticOnNhd isOpen_ball
  have hb : ∀ s ∈ ball (0 : ℂ) r, ‖(f ∘ l) s‖ ≤ E₀ * Real.exp (-κ * π.linSize X) :=
    fun s hs ↦ hE.norm_le _ hX _ hz _ (hmem _ (hline s hs)).1
  have h := ha.norm_taylor_remainder_two_le_of_ball (by linarith) hb
    (v := 1) (by rw [norm_one]; linarith)
  rw [hd, _root_.zero_apply, sub_zero] at h
  simpa only [zero_add, Function.comp_def, l, f, one_smul, zero_smul, h₀, norm_one] using h

/-- The sum over domains and points in Core `lem:cell-smooth`, "The quadratic part".
The set of domains can be any part of the domains through the cell, including a tail.
`A` is the common factor in the per-term error before summation. -/
theorem norm_sum_cellDomains_le {C : CubeSystem} {j : ℕ} {hj : j ≤ C.k}
    {κ A : ℝ} (hκ : kappaC + 4 ≤ κ) (hA : 0 ≤ A) (b : (C.pi j hj).Idx)
    {s : Finset (Finset (C.pi j hj).Idx)}
    (hs : ∀ X ∈ s, Cubes.IsConn X ∧ b ∈ X)
    (R : (C.cells j hj).Idx → Finset (C.pi j hj).Idx → ℂ)
    (hR : ∀ z ∈ (C.cells j hj).pointsIn ((C.pi j hj).sites b), ∀ X ∈ s,
      ‖R z X‖ ≤ A * Real.exp (-κ * (C.pi j hj).linSize X) * ((C.pi j hj).linSize X + 2) ^ 4) :
    ‖∑ z ∈ (C.cells j hj).pointsIn ((C.pi j hj).sites b), ∑ X ∈ s, R z X‖ ≤
      (C.M : ℝ) ^ 4 * (16 * A * PolymerGrid.D7) := by
  let π := C.pi j hj
  have hpoint : ∀ z ∈ (C.cells j hj).pointsIn (π.sites b),
      ‖∑ X ∈ s, R z X‖ ≤ 16 * A * PolymerGrid.D7 := by
    intro z hz
    have hκ' : kappaC ≤ κ - 4 := by linarith
    refine le_trans (CubeGrid.norm_sum_domains_le hκ' (by positivity : 0 ≤ 16 * A)
      b hs (fun X _ ↦ π.linSize_nonneg X) (R z) ?_) (by simp)
    intro X hX
    refine (hR z hz X hX).trans ?_
    set d := π.linSize X
    have hd := π.linSize_nonneg X
    have he : d + 2 ≤ 2 * Real.exp d := by linarith [Real.add_one_le_exp d]
    calc
      _ ≤ A * Real.exp (-κ * d) * (2 * Real.exp d) ^ 4 := by gcongr
      _ = 16 * A * Real.exp (-(κ - 4) * d) := by
        rw [mul_pow, ← Real.exp_nat_mul, show -(κ - 4) * d = -κ * d + (4 : ℕ) * d by
          push_cast; ring, Real.exp_add]
        ring
  refine (norm_sum_le_of_le _ hpoint).trans_eq ?_
  rw [sum_const, CubeSystem.card_pointsIn_pi, nsmul_eq_mul, Nat.cast_pow]

/-- The two exponential errors of Core `lem:cell-energy` gain a factor `h^β'`
at the reference length of `lem:cell-smooth`. Even the powers of `M` are absorbed. -/
private theorem cellEnergy_decay {M T R δ h β' : ℝ}
    (hM : 1 ≤ M) (hh : 0 < h) (hh₁ : h ≤ 1) (hR : 32 * M / h ≤ R) (hT : R ≤ T)
    (hδ : 0 < δ) (hβ : β' ≤ 1) :
    M ^ 8 * T ^ 8 * Real.exp (-δ * T) + M ^ 10 * Real.exp (-δ * R) ≤
      (polyExpSup 17 δ + polyExpSup 11 δ) * h ^ β' := by
  have hm : M ≤ R * h := by linarith [(div_le_iff₀ hh).1 hR]
  have hr : 0 ≤ R := (div_nonneg (by linarith) hh.le).trans hR
  have hmR := hm.trans (mul_le_of_le_one_right hr hh₁)
  have ht := hr.trans hT
  have hd (p : ℕ) {x : ℝ} (hx : R ≤ x) :
      x ^ p * Real.exp (-δ * x) ≤ polyExpSup (p + 1) δ * h ^ β' := by
    have h0 := hr.trans hx
    have h1 : 1 ≤ x * h := hM.trans (hm.trans (by gcongr))
    calc
      _ ≤ x ^ p * Real.exp (-δ * x) * (x * h) :=
        le_mul_of_one_le_right (by positivity) h1
      _ = x ^ (p + 1) * Real.exp (-(δ * x)) * h := by rw [neg_mul, pow_succ]; ring
      _ ≤ (1 + x) ^ (p + 1) * Real.exp (-(δ * x)) * h := by gcongr; linarith
      _ ≤ _ := mul_le_mul (one_add_pow_mul_exp_le_polyExpSup _ hδ h0)
        (Real.self_le_rpow_of_le_one hh.le hh₁ hβ) hh.le
        (zero_le_one.trans (one_le_polyExpSup _ hδ))
  have hM₀ := zero_le_one.trans hM
  have hmT := hmR.trans hT
  rw [add_mul]
  apply add_le_add
  · refine le_trans ?_ (hd 16 hT)
    rw [show T ^ 16 = T ^ 8 * T ^ 8 by ring]
    gcongr
  · exact le_trans (by gcongr) (hd 10 le_rfl)

/-- The affine part of Core `lem:cell-smooth` at a real curvature. In fine units
`N_r = ℓ_r/L^j ≥ 32M/h` and `N = cellNum j`. The bound on `f` is in physical units. -/
theorem norm_cellEnergy_le_of_refLength {C : CubeSystem} {j m : ℕ} (hj : j ≤ C.k)
    {ℓr β' Ce δ E₀ f B : ℝ} {z : ℂ}
    (hr : 32 * (C.M : ℝ) * C.L ^ (j + m) ≤ ℓr) (hrT : ℓr ≤ C.size)
    (hδ : 0 < δ) (hβ : β' ≤ 1) (hE : 0 ≤ E₀) (hf : 0 ≤ f)
    (hF : C.spacing j ^ 2 * f ≤ B * ((C.L : ℝ) ^ m)⁻¹ ^ 2)
    (hz : ‖z‖ ≤ Ce * E₀ * ((C.M : ℝ) ^ 8 * (C.cellNum j : ℝ) ^ 8 *
        Real.exp (-δ * C.cellNum j) + (C.M : ℝ) ^ 10 * Real.exp (-δ * (ℓr / C.L ^ j))) *
        C.spacing j ^ 4 * f ^ 2) :
    ‖z‖ ≤ |Ce| * (polyExpSup 17 δ + polyExpSup 11 δ) * B ^ 2 * E₀ *
      ((C.L : ℝ) ^ m)⁻¹ ^ (4 + β') := by
  have hL : 1 ≤ (C.L : ℝ) := by exact_mod_cast C.L_pos
  have hM : 1 ≤ (C.M : ℝ) := by exact_mod_cast Nat.one_le_pow C.eM C.L C.L_pos
  have hLj : 0 < (C.L : ℝ) ^ j := by positivity
  have hN : ℓr / (C.L : ℝ) ^ j ≤ C.cellNum j := by
    rw [div_le_iff₀' hLj]
    have he := C.L_pow_mul_cellNum (hj.trans (Nat.le_add_left ..))
    exact hrT.trans_eq (by exact_mod_cast he.symm)
  have hR : 32 * (C.M : ℝ) / ((C.L : ℝ) ^ m)⁻¹ ≤ ℓr / (C.L : ℝ) ^ j := by
    rw [le_div_iff₀ hLj, div_inv_eq_mul, mul_assoc, mul_comm ((C.L : ℝ) ^ m), ← pow_add]
    exact hr
  have hd := cellEnergy_decay hM (by positivity) (inv_le_one_of_one_le₀ (one_le_pow₀ hL))
    hR hN hδ hβ
  refine hz.trans ?_
  set h := ((C.L : ℝ) ^ m)⁻¹
  have hh : 0 < h := by unfold h; positivity
  rw [mul_assoc _ (C.spacing j ^ 4), show C.spacing j ^ 4 * f ^ 2 =
    (C.spacing j ^ 2 * f) ^ 2 by ring]
  refine le_trans (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_right (le_abs_self Ce) hE)
    hd (by positivity) (by positivity)) (pow_le_pow_left₀ (by positivity) hF 2)
    (sq_nonneg _) ?_) ?_
  · have h₁ := zero_le_one.trans (one_le_polyExpSup 17 hδ)
    have h₂ := zero_le_one.trans (one_le_polyExpSup 11 hδ)
    positivity
  · rw [Real.rpow_add hh, Real.rpow_ofNat]
    exact le_of_eq (by ring)

/-- The comparison in Core `lem:cell-smooth`, from "The linear gauge" to "The quadratic
part". The four real curvatures are used for polarising a complex curvature. The error
at the singleton domain can include the local action error. Lengths are in fine units. -/
def HasNearCellComparison {L : ℕ} (P₀ : DerivedConstants G.lieInput_of_compactSpace L)
    (βd Br : ℝ) (mc eM : ℕ) (α₀ α₁ κ K₉ : ℝ) : Prop :=
    ∃ cD : ℝ, 0 < cD ∧ ∀ β' ∈ Set.Ioc 0 βd, ∃ B : ℝ, 0 ≤ B ∧
      ∀ C : CubeSystem, C.L = L → C.eM = eM →
      ∀ (c : DensityConstants C G), c.minimiser.IsMinimalOrbit c.hr c.hG →
      ∀ Pp : PairSpaceParams N C G, Pp.HasNumbers P₀ βd Br mc →
      ∀ {j : ℕ} (hj : j + 1 ≤ C.k) (E : RegularFamily N (C.pi (j + 1) hj) (C.cells (j + 1) hj))
        {E₀ : ℝ},
        E.IsRegular G (fun X ↦ pairSpace Pp (j + 1) ((C.pi (j + 1) hj).unionSites X) α₀ α₁ α₀)
          E₀ κ → c.IsCovariantFamily hj E →
      ∀ {ℓr β : ℝ}, 32 * (C.M : ℝ) * C.L ^ C.k ≤ ℓr → ℓr ≤ C.size →
        c.IsRefCoeff K₉ ℓr hj E E₀ β →
      ∀ (m : ℕ), 2 ≤ m → 32 * (C.M : ℝ) * C.L ^ (j + 1 + m) ≤ ℓr →
      ∀ t ∈ Set.Ioc (0 : ℝ) 1, (C.M : ℝ) * t ≤ cD →
      ∀ (b : (C.pi (j + 1) hj).Idx)
        (q : PairOn N ((C.pi (j + 1) hj).cellBox b (C.L ^ (m - 1) / 8)))
        (u : Site C.size → G.carrier) (A : Form1 N C.size) (F : SecondEntryForms N C.size),
        IsSmoothPairRep (j + 1) βd ((C.L : ℝ) ^ m)⁻¹ t β' q u A F →
        ∃ x₀ ∈ (C.pi (j + 1) hj).sites b,
        ∃ (W : Fin 4 → Fin 4 → Fin 4 → Matrix (Fin N) (Fin N) ℂ) (f : ℝ),
          (∀ i μ ν, W i μ ν ∈ G.lie) ∧ (∀ i μ ν, W i ν μ = -W i μ ν) ∧
          (∀ i μ ν, ‖W i μ ν‖ ≤ f) ∧ C.spacing (j + 1) ^ 2 * f ≤ B * ((C.L : ℝ) ^ m)⁻¹ ^ 2 ∧
        ∃ R : (C.cells (j + 1) hj).Idx → Finset (C.pi (j + 1) hj).Idx → ℂ,
          (∀ z ∈ (C.cells (j + 1) hj).pointsIn ((C.pi (j + 1) hj).sites b),
            ∀ X ∈ Cubes.domains (C.pi (j + 1) hj).num, b ∈ X →
              ‖R z X‖ ≤ B * E₀ * (C.M : ℝ) ^ 4 * ((C.L : ℝ) ^ m)⁻¹ ^ (4 + β') *
                Real.exp (-κ * (C.pi (j + 1) hj).linSize X) *
                  ((C.pi (j + 1) hj).linSize X + 2) ^ 4) ∧
          ‖E.nearCellSum β b (C.L ^ (m - 1) / 8) q u‖ ≤
            ‖∑ z ∈ (C.cells (j + 1) hj).pointsIn ((C.pi (j + 1) hj).sites b),
              ∑ X ∈ Cubes.domains (C.pi (j + 1) hj).num with b ∈ X, R z X‖ +
            ∑ i, ‖E.cellEnergy (C.spacing 0) c.hG β
              (siteBox ((C.pi (j + 1) hj).centre b) (C.size / 4))
              ((C.pi (j + 1) hj).sites b) x₀ (W i)‖

/-- Core `lem:cell-smooth`, "The linear gauge" through "The quadratic part".
Compare the near sum with real affine energies and errors indexed by point and domain. -/
theorem hasNearCellComparison (hsimple : G.IsSimple) {L : ℕ}
    (hL : 49 ≤ L) {P₀ : DerivedConstants G.lieInput_of_compactSpace L} (hP₀ : P₀.Good) {βd : ℝ}
    (hβd : βd ≤ P₀.βb) (Br : ℝ) (mc eM : ℕ) {α₀ α₁ κ : ℝ} (hα₀ : 0 < α₀) (hα₁ : 0 < α₁)
    (hκ : polarisationKappa ≤ κ) (K₉ : ℝ) :
    HasNearCellComparison P₀ βd Br mc eM α₀ α₁ κ K₉ := by
  have hl : 28 ≤ L := by omega
  obtain ⟨Cβ, hCβ, hcoeff⟩ :=
    DensityConstants.exists_norm_familyCoeff_le hl hP₀ eM hα₀ hα₁
  let D := Cβ + |K₉|
  have hD : 0 ≤ D := by unfold D; positivity
  -- A common space for the family and the action.
  have hN : 0 < Real.sqrt N := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos N))
  let α := min α₀ (1 / 2 / Real.sqrt N)
  have hα : 0 < α := lt_min hα₀ (by positivity)
  have hα' : Real.sqrt N * α ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_left (min_le_right _ _) hN.le).trans_eq (mul_div_cancel₀ _ hN.ne')
  obtain ⟨δ, hδ, hmem⟩ := exists_isCellRadius hl hP₀ hα hα₁
  obtain ⟨cD, hcD, hcD', K, hK, hTaylor⟩ := exists_cellTaylorAt hL hP₀ hα hα₁
  let B := K + cellOmittedConst L δ + K * D * 24
  refine ⟨cD, hcD, fun β' hβ' ↦ ⟨max B 65664, by positivity, ?_⟩⟩
  rintro C rfl e c hc P hP j hj E E₀ hE _ ℓr β hr hrT hβ m hm hmR t ht hmt b q u A F H
  have hE₀ := hE.nonneg fun _ ↦ ⟨_, PairOn.trivial_mem_pairSpace hα₀.le hα₁.le hα₀.le⟩
  have hβd' : P.βd ≤ P₀.βb := hP.βd_eq.le.trans hβd
  have hcβ : |β| ≤ D * E₀ := hβ.abs_le (le_trans (by positivity) hr) hE₀
    (hcoeff C rfl e c hc P hP.sameNumbers hβd' hj E (le_polarisationKappa.trans hκ) hE)
  have hE' := hE.mono fun X ↦ pairSpace_mono (min_le_left α₀ (1 / 2 / Real.sqrt N)) le_rfl
    (min_le_left α₀ (1 / 2 / Real.sqrt N))
  rw [← hP.βd_eq] at hβ' H
  have hT : CellTaylorAt hj P α α₁ K b (C.L ^ (m - 1) / 8) q u A ((C.L : ℝ) ^ m)⁻¹ β' :=
    hTaylor C rfl P hP.sameNumbers hj hm (hmR.trans hrT) t ht hmt β' hβ' b q u A F H hsimple
  let π := C.pi (j + 1) hj
  let cut := C.L ^ (m - 1) / 8
  have hh : ((C.L : ℝ) ^ m)⁻¹ ∈ Set.Ioc (0 : ℝ) 1 := by
    have hl' : 1 ≤ (C.L : ℝ) := by exact_mod_cast C.L_pos
    exact ⟨by positivity, inv_le_one_of_one_le₀ (one_le_pow₀ hl')⟩
  obtain ⟨hr', hR, -, he, hs⟩ := cellGauge_radius hj hL hm hmR hrT ht.1.le (hmt.trans hcD')
    (Nat.cast_nonneg cut) le_rfl (R := (cut + 2) * π.side) (by simp [π])
  have ht' : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2⟩
  have hF := (cellAffine_mem P.setting.hG hr' (fun a ha ↦
    H.cellGaugeForm_mem P.setting.hG hr' hh.1.le ht.1.le he hs ha) (C.spacing 0)).2.2
  obtain ⟨R, -, hR', hsum⟩ := hT.exists_cellResidual hE' hsimple hl hP₀ hP.sameNumbers hα hα₁
    hα' hδ (hmem P rfl hP.sameNumbers hj) hE₀ hK hD hcβ (by omega) (by omega) ht
    (hβ'.2.trans P.βd_lt_one.le) (cellBox_subset_quarter b hR) hF
    (H.norm_cellCurvature_le hr' hR hh ht' he hs)
  obtain ⟨W, f, hw, ha, hf, hscale, hpol⟩ := H.exists_real_cellCurvatures hr' hR hh ht' he hs
    hE hP₀ hP.sameNumbers hl hα₀ hα₁ β (siteBox (π.centre b) (C.size / 4)) (π.sites b)
  refine ⟨π.centre b, CubeGrid.centre_mem_sites b, W, f, hw, ha, hf, ?_, R, ?_, ?_⟩
  · exact hscale.trans ((mul_le_of_le_one_right (by positivity) ht.2).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)))
  · intro z hz X hx hb
    refine (hR' z hz X hx hb).trans ?_
    gcongr
    exact le_max_left _ _
  · rw [← hsum]
    refine (norm_le_norm_sub_add _ _).trans (add_le_add le_rfl ?_)
    rw [norm_smul, norm_inv, show ‖(2 : ℂ)‖ = 2 by norm_num]
    exact (mul_le_of_le_one_left (norm_nonneg _) (by norm_num)).trans hpol

/-- Sum the errors of Core `lem:cell-smooth` over the domains and the points, and apply
`lem:cell-energy` to the four real curvatures. -/
theorem exists_norm_nearCellSum_le_of_comparison (hsimple : G.IsSimple) {L : ℕ}
    (hL : 49 ≤ L) {P₀ : DerivedConstants G.lieInput_of_compactSpace L} (hP₀ : P₀.Good) {βd : ℝ}
    (hβd : βd ≤ P₀.βb) (Br : ℝ) (mc eM : ℕ) {α₀ α₁ κ : ℝ} (hα₀ : 0 < α₀) (hα₁ : 0 < α₁)
    (hκ : polarisationKappa ≤ κ) (K₉ : ℝ)
    (comparison : HasNearCellComparison P₀ βd Br mc eM α₀ α₁ κ K₉) :
    ∃ cD : ℝ, 0 < cD ∧ ∀ β' ∈ Set.Ioc 0 βd, ∃ CD : ℝ,
      ∀ C : CubeSystem, C.L = L → C.eM = eM →
      ∀ (c : DensityConstants C G), c.minimiser.IsMinimalOrbit c.hr c.hG →
      ∀ Pp : PairSpaceParams N C G, Pp.HasNumbers P₀ βd Br mc →
      ∀ {j : ℕ} (hj : j + 1 ≤ C.k) (E : RegularFamily N (C.pi (j + 1) hj) (C.cells (j + 1) hj))
        {E₀ : ℝ},
        E.IsRegular G (fun X ↦ pairSpace Pp (j + 1) ((C.pi (j + 1) hj).unionSites X) α₀ α₁ α₀)
          E₀ κ → c.IsCovariantFamily hj E →
      ∀ {ℓr β : ℝ}, 32 * (C.M : ℝ) * C.L ^ C.k ≤ ℓr → ℓr ≤ C.size →
        c.IsRefCoeff K₉ ℓr hj E E₀ β →
      ∀ (m : ℕ), 2 ≤ m → 32 * (C.M : ℝ) * C.L ^ (j + 1 + m) ≤ ℓr →
      ∀ t ∈ Set.Ioc (0 : ℝ) 1, (C.M : ℝ) * t ≤ cD →
      ∀ (b : (C.pi (j + 1) hj).Idx)
        (q : PairOn N ((C.pi (j + 1) hj).cellBox b (C.L ^ (m - 1) / 8)))
        (u : Site C.size → G.carrier) (A : Form1 N C.size) (F : SecondEntryForms N C.size),
        IsSmoothPairRep (j + 1) βd ((C.L : ℝ) ^ m)⁻¹ t β' q u A F →
        (∀ X ∈ Cubes.domains (C.pi (j + 1) hj).num,
          ∀ hX : (C.pi (j + 1) hj).unionSites X ⊆
              (C.pi (j + 1) hj).cellBox b (C.L ^ (m - 1) / 8),
            (q.gauge fun x ↦ u x).interiorPart.restrict hX ∈
              pairSpace Pp (j + 1) ((C.pi (j + 1) hj).unionSites X) α₀ α₁ α₀ ∧
            (q.restrict hX ∈ pairSpace Pp (j + 1) ((C.pi (j + 1) hj).unionSites X) α₀ α₁ α₀ →
              ∀ z ∈ (C.cells (j + 1) hj).pointsIn ((C.pi (j + 1) hj).unionSites X),
                E X ((q.gauge fun x ↦ u x).interiorPart.restrict hX) z = E X (q.restrict hX) z)) ∧
        ‖E.nearCellSum β b (C.L ^ (m - 1) / 8) q u‖ ≤
          CD * E₀ * (C.M : ℝ) ^ 8 * ((C.L : ℝ) ^ m)⁻¹ ^ (4 + β') := by
  obtain ⟨d, hd, hmem⟩ := exists_mem_pairSpace_of_isSmoothPairRep
    (le_trans (by norm_num) hL) hP₀ hα₀ hα₁
  obtain ⟨Ce, δ, hδ, henergy⟩ :=
    exists_norm_cellEnergy_le_all_mc hsimple hL hP₀ hβd Br mc eM hα₀ hα₁ hκ K₉
  obtain ⟨d', hd', hcmp⟩ := comparison
  refine ⟨min d d', lt_min hd hd', fun β' hβ' ↦ ?_⟩
  obtain ⟨B, hB, hcmp⟩ := hcmp β' hβ'
  set K := |Ce| * (polyExpSup 17 δ + polyExpSup 11 δ) * B ^ 2
  refine ⟨16 * B * PolymerGrid.D7 + 4 * K, ?_⟩
  intro C e e' c hc P hP j hj E E₀ hE hcov ℓr β hr hrT hβ m hm hmR t ht hmt b q u A F H
  have hM : 1 ≤ (C.M : ℝ) := by exact_mod_cast Nat.one_le_pow C.eM C.L C.L_pos
  have hL₁ : 1 ≤ (C.L : ℝ) := by exact_mod_cast C.L_pos
  have hpos : 0 < ((C.L : ℝ) ^ m)⁻¹ := by positivity
  constructor
  · have hsmall := (le_mul_of_one_le_left ht.1.le hM).trans (le_min_iff.1 hmt).1
    have hq := hmem P e hP.sameNumbers hj
      ⟨hpos.le, inv_le_one_of_one_le₀ (one_le_pow₀ hL₁)⟩ ht.1.le hsmall
      (show IsSmoothPairRep _ P.βd _ _ _ q u A F by rw [hP.βd_eq]; exact H)
    intro X hX hQ
    have hrq := PairOn.restrict_mem_pairSpace hq hQ hj
    exact ⟨hrq, hE.interiorPart_gauge_eq hX hQ hrq⟩
  obtain ⟨x₀, hx, W, f, hw, ha, hf, hscale, R, hR, hsum⟩ :=
    hcmp C e e' c hc P hP hj E hE hcov hr hrT hβ m hm hmR t ht (le_min_iff.1 hmt).2 b q u A F H
  have hE₀ : 0 ≤ E₀ := by
    let a := (C.pi (j + 1) hj).cubeOf ((C.cells (j + 1) hj).centre 0)
    have hv := hE.norm_le {a} (Cubes.mem_domains.2 (Cubes.isConn_singleton _)) 0
      (by rw [CubeGrid.mem_pointsIn, CubeGrid.mem_unionSites]; exact mem_singleton_self _)
      _ (PairOn.trivial_mem_pairSpace hα₀.le hα₁.le hα₀.le)
    exact (mul_nonneg_iff_of_pos_right (Real.exp_pos _)).1 ((norm_nonneg _).trans hv)
  have h₄ : kappaC + 4 ≤ κ := by
    apply le_trans _ hκ
    unfold polarisationKappa kappaC
    linarith
  have herr := norm_sum_cellDomains_le h₄
    (show 0 ≤ B * E₀ * (C.M : ℝ) ^ 4 * ((C.L : ℝ) ^ m)⁻¹ ^ (4 + β') by positivity)
    b (s := (Cubes.domains (C.pi (j + 1) hj).num).filter (b ∈ ·))
    (by simp [Cubes.mem_domains]) R (fun z hz X hX ↦
      hR z hz X (mem_filter.1 hX).1 (mem_filter.1 hX).2)
  have hβ₁ := hβ'.2.trans (hP.βd_eq ▸ P.βd_lt_one.le)
  have hreal (i : Fin 4) := henergy C e e' c hc P hP hj E hE hcov hr hrT hβ b x₀ hx
    (hw i) (ha i) (hf i)
  have hK : 0 ≤ K := by
    have := zero_le_one.trans (one_le_polyExpSup 17 hδ)
    have := zero_le_one.trans (one_le_polyExpSup 11 hδ)
    unfold K
    positivity
  refine hsum.trans ((add_le_add herr (sum_le_sum fun i _ ↦
    norm_cellEnergy_le_of_refLength hj hmR hrT hδ hβ₁ hE₀
      ((norm_nonneg _).trans (hf 0 0 0)) hscale (hreal i))).trans ?_)
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
  set r := ((C.L : ℝ) ^ m)⁻¹ ^ (4 + β')
  have hkr : 0 ≤ 4 * (K * E₀ * r) := by unfold r; positivity
  exact le_trans (add_le_add le_rfl (le_mul_of_one_le_right hkr (one_le_pow₀ hM (n := 8))))
    (le_of_eq (by unfold K; ring))

/-- **Core `lem:cell-smooth`**, for every block size `M_c` of the spaces of pairs. At scale
`j + 1`, put `h = L⁻ᵐ` and `D_* = ⌊L^(m-1)/8⌋`.
The gauged pair lies in the space on every domain in `Q_*` and gives the original value
whenever the original restriction also lies in the space. With the coefficient of this
family the near sum is at most `C'_D(β') E₀ M⁸ h^(4+β')` in norm. The construction-wide
lower bound on the reference length is the standing assumption of `sec:regular-values`.
The extra bound at scale `j + 1 + m` does not require this scale to be at most `k`.

`hasNearCellComparison` handles the linear gauge, Taylor expansion and comparison
with the affine energies. The proof here applies `exists_norm_nearCellSum_le_of_comparison`
for membership, equality of readings, the two sums and the use of `lem:cell-energy`
(`exists_norm_cellEnergy_le_all_mc`, which has no threshold on `M_c`). -/
theorem exists_norm_nearCellSum_le_all_mc (hsimple : G.IsSimple) {L : ℕ}
    (hL : 49 ≤ L) {P₀ : DerivedConstants G.lieInput_of_compactSpace L} (hP₀ : P₀.Good) {βd : ℝ}
    (hβd : βd ≤ P₀.βb) (Br : ℝ) (mc eM : ℕ) {α₀ α₁ κ : ℝ} (hα₀ : 0 < α₀) (hα₁ : 0 < α₁)
    (hκ : polarisationKappa ≤ κ) (K₉ : ℝ) :
    ∃ cD : ℝ, 0 < cD ∧ ∀ β' ∈ Set.Ioc 0 βd, ∃ CD : ℝ,
      ∀ C : CubeSystem, C.L = L → C.eM = eM →
      ∀ (c : DensityConstants C G), c.minimiser.IsMinimalOrbit c.hr c.hG →
      ∀ Pp : PairSpaceParams N C G, Pp.HasNumbers P₀ βd Br mc →
      ∀ {j : ℕ} (hj : j + 1 ≤ C.k) (E : RegularFamily N (C.pi (j + 1) hj) (C.cells (j + 1) hj))
        {E₀ : ℝ},
        E.IsRegular G (fun X ↦ pairSpace Pp (j + 1) ((C.pi (j + 1) hj).unionSites X) α₀ α₁ α₀)
          E₀ κ → c.IsCovariantFamily hj E →
      ∀ {ℓr β : ℝ}, 32 * (C.M : ℝ) * C.L ^ C.k ≤ ℓr → ℓr ≤ C.size →
        c.IsRefCoeff K₉ ℓr hj E E₀ β →
      ∀ (m : ℕ), 2 ≤ m → 32 * (C.M : ℝ) * C.L ^ (j + 1 + m) ≤ ℓr →
      ∀ t ∈ Set.Ioc (0 : ℝ) 1, (C.M : ℝ) * t ≤ cD →
      ∀ (b : (C.pi (j + 1) hj).Idx)
        (q : PairOn N ((C.pi (j + 1) hj).cellBox b (C.L ^ (m - 1) / 8)))
        (u : Site C.size → G.carrier) (A : Form1 N C.size) (F : SecondEntryForms N C.size),
        IsSmoothPairRep (j + 1) βd ((C.L : ℝ) ^ m)⁻¹ t β' q u A F →
        (∀ X ∈ Cubes.domains (C.pi (j + 1) hj).num,
          ∀ hX : (C.pi (j + 1) hj).unionSites X ⊆
              (C.pi (j + 1) hj).cellBox b (C.L ^ (m - 1) / 8),
            (q.gauge fun x ↦ u x).interiorPart.restrict hX ∈
              pairSpace Pp (j + 1) ((C.pi (j + 1) hj).unionSites X) α₀ α₁ α₀ ∧
            (q.restrict hX ∈ pairSpace Pp (j + 1) ((C.pi (j + 1) hj).unionSites X) α₀ α₁ α₀ →
              ∀ z ∈ (C.cells (j + 1) hj).pointsIn ((C.pi (j + 1) hj).unionSites X),
                E X ((q.gauge fun x ↦ u x).interiorPart.restrict hX) z = E X (q.restrict hX) z)) ∧
        ‖E.nearCellSum β b (C.L ^ (m - 1) / 8) q u‖ ≤
          CD * E₀ * (C.M : ℝ) ^ 8 * ((C.L : ℝ) ^ m)⁻¹ ^ (4 + β') := by
  have comparison := hasNearCellComparison hsimple hL hP₀ hβd Br mc eM hα₀ hα₁ hκ K₉
  exact exists_norm_nearCellSum_le_of_comparison hsimple hL hP₀ hβd Br mc eM hα₀ hα₁ hκ K₉
    comparison

/-- **Core `lem:cell-smooth`**. At scale `j + 1`, put `h = L⁻ᵐ` and `D_* = ⌊L^(m-1)/8⌋`.
The gauged pair lies in the space on every domain in `Q_*` and gives the original value
whenever the original restriction also lies in the space. With the coefficient of this
family the near sum is at most `C'_D(β') E₀ M⁸ h^(4+β')` in norm. The construction-wide
lower bound on the reference length is the standing assumption of `sec:regular-values`.
The extra bound at scale `j + 1 + m` does not require this scale to be at most `k`.
The block size `M_c` of the pair spaces is beyond the threshold of `lem:cell-energy`.
The threshold `0` will do: this is a case of `exists_norm_nearCellSum_le_all_mc`. -/
theorem exists_norm_nearCellSum_le (hsimple : G.IsSimple) {L : ℕ}
    (hL : 49 ≤ L) : ∃ Mc : ℕ, ∀ {P₀ : DerivedConstants G.lieInput_of_compactSpace L}, P₀.Good →
    ∀ {βd : ℝ}, βd ≤ P₀.βb → ∀ (Br : ℝ) (mc eM : ℕ), Mc ≤ L ^ mc →
    ∀ {α₀ α₁ κ : ℝ}, 0 < α₀ → 0 < α₁ → polarisationKappa ≤ κ → ∀ K₉ : ℝ,
    ∃ cD : ℝ, 0 < cD ∧ ∀ β' ∈ Set.Ioc 0 βd, ∃ CD : ℝ,
      ∀ C : CubeSystem, C.L = L → C.eM = eM →
      ∀ (c : DensityConstants C G), c.minimiser.IsMinimalOrbit c.hr c.hG →
      ∀ Pp : PairSpaceParams N C G, Pp.HasNumbers P₀ βd Br mc →
      ∀ {j : ℕ} (hj : j + 1 ≤ C.k) (E : RegularFamily N (C.pi (j + 1) hj) (C.cells (j + 1) hj))
        {E₀ : ℝ},
        E.IsRegular G (fun X ↦ pairSpace Pp (j + 1) ((C.pi (j + 1) hj).unionSites X) α₀ α₁ α₀)
          E₀ κ → c.IsCovariantFamily hj E →
      ∀ {ℓr β : ℝ}, 32 * (C.M : ℝ) * C.L ^ C.k ≤ ℓr → ℓr ≤ C.size →
        c.IsRefCoeff K₉ ℓr hj E E₀ β →
      ∀ (m : ℕ), 2 ≤ m → 32 * (C.M : ℝ) * C.L ^ (j + 1 + m) ≤ ℓr →
      ∀ t ∈ Set.Ioc (0 : ℝ) 1, (C.M : ℝ) * t ≤ cD →
      ∀ (b : (C.pi (j + 1) hj).Idx)
        (q : PairOn N ((C.pi (j + 1) hj).cellBox b (C.L ^ (m - 1) / 8)))
        (u : Site C.size → G.carrier) (A : Form1 N C.size) (F : SecondEntryForms N C.size),
        IsSmoothPairRep (j + 1) βd ((C.L : ℝ) ^ m)⁻¹ t β' q u A F →
        (∀ X ∈ Cubes.domains (C.pi (j + 1) hj).num,
          ∀ hX : (C.pi (j + 1) hj).unionSites X ⊆
              (C.pi (j + 1) hj).cellBox b (C.L ^ (m - 1) / 8),
            (q.gauge fun x ↦ u x).interiorPart.restrict hX ∈
              pairSpace Pp (j + 1) ((C.pi (j + 1) hj).unionSites X) α₀ α₁ α₀ ∧
            (q.restrict hX ∈ pairSpace Pp (j + 1) ((C.pi (j + 1) hj).unionSites X) α₀ α₁ α₀ →
              ∀ z ∈ (C.cells (j + 1) hj).pointsIn ((C.pi (j + 1) hj).unionSites X),
                E X ((q.gauge fun x ↦ u x).interiorPart.restrict hX) z = E X (q.restrict hX) z)) ∧
        ‖E.nearCellSum β b (C.L ^ (m - 1) / 8) q u‖ ≤
          CD * E₀ * (C.M : ℝ) ^ 8 * ((C.L : ℝ) ^ m)⁻¹ ^ (4 + β') :=
  ⟨0, fun {_} hP₀ {_} hβd Br mc eM _ {_ _ _} hα₀ hα₁ hκ K₉ ↦
    exists_norm_nearCellSum_le_all_mc hsimple hL hP₀ hβd Br mc eM hα₀ hα₁ hκ K₉⟩

end CoreLean.WilsonLoop
