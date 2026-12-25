module

public import CoreLean.LocalUnitsSource
public import CoreLean.P3B15
public import CoreLean.WilsonLoop.Core.BoxMinimiserFamily
public import CoreLean.WilsonLoop.Core.BoxWeightDistance
public import CoreLean.WilsonLoop.Core.SupportedConfigBridge
public import CoreLean.WilsonLoop.Core.TorusDeterminingSet
public import CoreLean.WilsonLoop.Core.WeightedActionGradient

/-!
# The derivative of the boundary term in the exponent of the box

Core `prop:box-denominator`, "The exponent", splits the increment of the action with the weight
`ζ_X` into `Φ - Φ_{1-ζ}`.  The weight `1 - ζ_X` vanishes at a distance of less than `7 M R_n a_n`
from the box `Λ_X`, so the derivative of `Φ_{1-ζ}` in the direction of one free bond is of the order
`e^{-3δ₂ M R_n}`.

## Main statements

* `CoreLean.WilsonLoop.DomainSeq.norm_fderiv_plaquetteActionOn_familyOn_single_le_exp`: along a
  family of the minimisers, the derivative of a weighted action in the direction of one bond of the
  top layer decays in the distance of the weight from the bond.
* `CoreLean.WilsonLoop.Label.IsSmallOld.norm_fderiv_boxBoundaryAction_le`: the bound of
  `DΦ_{1-ζ}(B)[δ]` for the free bonds of the box.

## Implementation notes

* The Core asserts the factor `e^{-3δ₂ M R_n}`.  Half of the decay over the distance `7 M R_n` of
  the units `a_n` gives `7/2`; the site of a plaquette and the centre of its cell differ by less
  than one unit, and `(7 M R_n - 1)/2 ≥ 3 M R_n` because `M R_n ≥ 1`.
* The order `n` is positive, as `X` is small and old, so the free bonds are not bonds of the layer
  zero, which `lem:data-action`(ii) excludes.
* The constant depends on `N`, `L` and the numbers `C`, `δ₂` of the family.  The condition on
  the block size `L^{eMc}` of the minimal sequence is that of `eq:summation`.

## References

* Core, `prop:box-denominator` ("The exponent"), `lem:data-action`(ii), `eq:background-derivative`,
  `eq:summation`, `sec:normalised-weight`.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open RetainedVariational SequenceIndex GaugeGroup Blocks PairConcrete

/-- The number `C` of `|DΦ_{1-ζ}(B)[δ]| ≤ C ε e^{-3δ₂ M R_n} ‖δ‖` (Core `prop:box-denominator`, "The
exponent"), for a family of minimisers with the bound `B₆` and the rate `δ₂`. -/
def boundaryGradientBound (N L : ℕ) (B₆ δ₂ : ℝ) : ℝ :=
  672 * B₆ * (Real.sqrt N * (L : ℝ) ^ 2 + 40 * B₆) * summationC1 L (1 / 2) δ₂

theorem boundaryGradientBound_nonneg (N L : ℕ) {B₆ : ℝ} (hB : 0 ≤ B₆) (δ₂ : ℝ) :
    0 ≤ boundaryGradientBound N L B₆ δ₂ := by
  have := summationC1_nonneg L (1 / 2) δ₂
  unfold boundaryGradientBound
  positivity

variable {N : ℕ} {G : GaugeGroup N} {hG : G.LieInput}

namespace DomainSeq

variable {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R] {D : DomainSeq S e he R} {j : ℕ}

/-- **The weighted distance of a sequence with the last domain `Ω_j`**, from the cell of a fine site
`x` to a point of `T^{(j)}`, in the units `a_j` (Core `def:distance`): it is at least the
`ℓ^∞`-distance less one. -/
theorem div_sub_one_le_dF_centre (hj : j ≤ S.k) (hj₀ : 0 < j) (hΩ : D.Ω (j + 1) = ∅)
    (x : Site S.size) (y : Site (S.cellNum j)) :
    (dinf x ((S.cells j hj).centre y) : ℝ) / (S.L : ℝ) ^ j - 1 ≤
      D.toSeqDom.dF (SmallFieldBlocks.bc D.toSeqDom.toDomSeq (x.cast D.size_eq_N0))
        (SequenceAverages.crd D.toSeqDom 0 (S.emb ((S.cells j hj).centre y))) := by
  have hΩ' : D.toSeqDom.Ω (j + 1) = ∅ := by rw [toSeqDom_Ω, hΩ]; exact Scales.toTorus_empty
  have hL : (0 : ℝ) < (S.L : ℝ) ^ j := pow_pos (by exact_mod_cast S.L_pos) _
  let x' := x.cast D.size_eq_N0
  let z := (S.cells j hj).centre y
  rw [crd_zero_emb]
  refine le_trans ?_ (D.toSeqDom.dF_ge_dinf hΩ' _ _)
  have hsc : D.toSeqDom.toDomSeq.sc x' ≤ j := by
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    exact RetainedSmallField.sc_le_of_empty _ hΩ' _
  have hcell : dinf x' (SmallFieldBlocks.bc D.toSeqDom.toDomSeq x') ≤ S.L ^ j :=
    (WalkFamilies.dinf_bc_lt x').le.trans (Nat.pow_le_pow_right S.L_pos hsc)
  have htri := dinf_triangle x' (SmallFieldBlocks.bc D.toSeqDom.toDomSeq x') (z.cast D.size_eq_N0)
  rw [dinf_cast] at htri
  have h : (dinf x z : ℝ) ≤ (S.L : ℝ) ^ j +
      dinf (SmallFieldBlocks.bc D.toSeqDom.toDomSeq x') (z.cast D.size_eq_N0) := by
    exact_mod_cast htri.trans (Nat.add_le_add_right hcell _)
  change _ ≤ _ / (S.L : ℝ) ^ j
  rw [div_sub_one hL.ne']
  gcongr
  linarith

variable [NeZero N] {s : Finset (Fin 4 × Site (S.cellNum j))}
  {φ : (LBond D.toSeqDom → Matrix (Fin N) (Fin N) ℂ) → Form1 N (SequenceAverages.N0 D.toSeqDom)}
  {r : ℝ} {A : ↥s → G.lieCSubmodule hG} {Z : Finset (Site S.size)}

/-- **The derivative of a weighted action in the direction of a bond far from the weight** (Core
`prop:box-denominator`, "The exponent", as in `lem:data-action`(ii)), along a family of the
minimisers based at a field `U ∈ 𝔘_Z(α)`.  The weight is at most `1` and its plaquettes lie at a
distance of at least `d a_j` from the start of the bond, a bond of the last layer `j > 0`. -/
theorem norm_fderiv_plaquetteActionOn_familyOn_single_le_exp
    {W : Set (Site (SequenceAverages.N0 D.toSeqDom))} {a C C' δ₂ β α : ℝ}
    {V₀ : LBond D.toSeqDom → (Matrix (Fin N) (Fin N) ℂ)ˣ} {U : SupportField G Z}
    (h : IsSupportedMinimiserFamily D.toSeqDom hG W a V₀
      ((U.extend 1).toConfig.cast D.size_eq_N0) r C C' δ₂ β φ)
    (hU : U ∈ regularFields D Z hG α) (hα : 0 ≤ α)
    (hαs : Real.sqrt N * ((S.L : ℝ) ^ 2 * α) ≤ 1 / 512) (hC : 0 ≤ C) (hδ₂ : 0 < δ₂)
    (hRM : 4 * S.L ≤ R * S.L ^ e)
    (hs : summationR1 S.L (1 / 2) δ₂ ≤ ((R * S.L ^ e : ℕ) : ℝ))
    (hj : j ≤ S.k) (hj₀ : 0 < j) (hΩ : D.Ω (j + 1) = ∅) (hA : ‖A‖ ≤ r)
    (hAs : C * ‖A‖ < 1 / 2048) (b : ↥s) (hb : b.1 ∈ D.layerBonds j hj)
    {ζ : Site S.size × Fin 4 × Fin 4 → ℝ} (hζ : ∀ p, |ζ p| ≤ 1) {d : ℝ}
    (hd : ∀ p ∈ plaquettesIn Z, ζ p ≠ 0 →
      d * (S.L : ℝ) ^ j ≤ dinf p.1 ((S.cells j hj).centre b.1.2))
    (w : G.lieCSubmodule hG) :
    ‖fderiv ℂ (fun A ↦ plaquetteActionOn Z ζ
        (expMul (S.spacing 0) (D.familyOn hG j s φ A) (U.extend 1).toConfig)) A (Pi.single b w)‖ ≤
      boundaryGradientBound N S.L C δ₂ * (α + ‖A‖) * Real.exp (-(δ₂ * (d - 1) / 2)) * ‖w‖ := by
  let U' := (U.extend 1).toConfig.cast D.size_eq_N0
  let Z' := Z.map (Site.castEquiv D.size_eq_N0).toEmbedding
  let ζ' (p : Site (SequenceAverages.N0 D.toSeqDom) × Fin 4 × Fin 4) :=
    ζ (p.1.cast D.size_eq_N0.symm, p.2)
  let f (X : Form1 N (SequenceAverages.N0 D.toSeqDom)) :=
    plaquetteActionOn Z' ζ' (expMul (aC D.toSeqDom) X U')
  have hrow := lieCRows_mem_rowPolydiscC (D := D) hA
  have he : (fun A ↦ plaquetteActionOn Z ζ
      (expMul (S.spacing 0) (D.familyOn hG j s φ A) (U.extend 1).toConfig)) =
        fun A ↦ f (φ (D.lieCRows hG j s A)) := by
    funext A
    simp only [f, U', expMul_lieCRows]
    exact (plaquetteActionOn_cast D.size_eq_N0 Z ζ _).symm
  have hf : DifferentiableAt ℂ f (φ (D.lieCRows hG j s A)) :=
    (analyticAt_plaquetteActionOn_expMul Z' ζ' _ U' _).differentiableAt
  have hdiff := (hf.hasFDerivAt.comp _ (h.analytic _ hrow).differentiableAt.hasFDerivAt).comp A
    (D.lieCRows hG j s).hasFDerivAt
  rw [he]
  refine (congrArg (fun L ↦ ‖L (Pi.single b w)‖) hdiff.fderiv).trans_le ?_
  have hsum := summationC1_nonneg S.L (1 / 2) δ₂
  have hK := (derivativeBounds_familyOn_single h hj hj₀ hA b hb w).2
  refine (hK.norm_fderiv_plaquetteActionOn_le (W := Z') (α := α) (ρ := C * ‖A‖) (D := d - 1)
    ((LatticeKappa.isGField_cast _).2 (U.extend 1).isGField_toConfig) (fun i hi ↦ ?_) hα hαs
    ((h.norm_le _ hrow).trans (mul_le_mul_of_nonneg_left (norm_lieCRows_le (D := D) A) hC)) hAs
    hRM hC (norm_nonneg _) hδ₂ hs (fun p ↦ hζ _) (fun p hp hp0 ↦ ?_)).trans ?_
  · have := (plaqBoundHS_toSupported_iff α U hα i).2 (hU.1 i hi)
    rwa [show ((Z' : Finset _) : Set (Site (SequenceAverages.N0 D.toSeqDom))) =
      Site.cast D.size_eq_N0 '' (Z : Set (Site S.size)) by rw [Finset.coe_map]; rfl]
  · obtain ⟨x, k⟩ := p
    have hx := hd _ ((mem_plaquettesIn_map_iff _).1 hp) hp0
    have hL : (0 : ℝ) < (S.L : ℝ) ^ j := pow_pos (by exact_mod_cast S.L_pos) _
    have := D.div_sub_one_le_dF_centre hj hj₀ hΩ (x.cast D.size_eq_N0.symm) b.1.2
    rw [Site.cast_cast_symm] at this
    exact (sub_le_sub_right ((le_div_iff₀ hL).2 hx) 1).trans this
  · have hE := (Real.exp_pos (-(δ₂ * (d - 1) / 2))).le
    have h0 : 0 ≤ Real.sqrt N * (S.L : ℝ) ^ 2 := by positivity
    calc
      _ = 672 * C * (Real.sqrt N * (S.L : ℝ) ^ 2 * α + 40 * C * ‖A‖) *
          summationC1 S.L (1 / 2) δ₂ * Real.exp (-(δ₂ * (d - 1) / 2)) * ‖w‖ := by
        change 672 * C * (Real.sqrt N * ((S.L : ℝ) ^ 2 * α) + 40 * (C * ‖A‖)) *
          summationC1 S.L (1 / 2) δ₂ * _ * _ = _
        ring
      _ ≤ 672 * C * ((Real.sqrt N * (S.L : ℝ) ^ 2 + 40 * C) * (α + ‖A‖)) *
          summationC1 S.L (1 / 2) δ₂ * Real.exp (-(δ₂ * (d - 1) / 2)) * ‖w‖ := by
        gcongr
        nlinarith [mul_nonneg h0 (norm_nonneg A), mul_nonneg hC hα]
      _ = _ := by unfold boundaryGradientBound; ring

end DomainSeq

namespace Label.IsSmallOld

variable [NeZero N] {n : ℕ} {C : CubeSystem} {ℓ : Label C n} {P : ROperationParams}
  {X : Finset (C.pi n ℓ.ord_le).Idx} {R : SignedPerm (Fin 4)}

/-- **`|DΦ_{1-ζ}(B)[δ]| ≤ C ε e^{-3δ₂ M R_n} ‖δ‖`** (Core `prop:box-denominator`, "The exponent"),
for `δ` on one free bond of the box, along a family of the minimisers based at a field
`U ∈ 𝔘_X(α)`, and at `B` with `B₆ ‖B‖_∞ < 1/2048`.  The Core's `C ε` is `C (α + ‖B‖_∞)`, as in
`lem:data-action`(ii): the free minimiser of data with plaquettes at most `ε` has `α = B₃ ε`
(`CubeTestParams.freeMinimiser_mem_regularFields`), and `‖B‖_∞ ≤ r_⋆ ≤ C_d ε`. -/
theorem norm_fderiv_boxBoundaryAction_le (hX : ℓ.IsSmallOld P.toOperationParams X)
    (Q : CubeTestParams C G) (hMc : Q.eMc ≤ C.eM₂) (hM₁ : Q.M₁ ≤ C.L ^ Q.eMc)
    {W : Set (Site (SequenceAverages.N0
      (Q.freeSeq n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)).toSeqDom))}
    {a r B₆ B₆' δ₂ β α : ℝ}
    {V₀ : LBond (Q.freeSeq n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)).toSeqDom →
      (Matrix (Fin N) (Fin N) ℂ)ˣ}
    {U : SupportField G ((C.pi n ℓ.ord_le).unionSites X)}
    {φ : (LBond (Q.freeSeq n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)).toSeqDom →
      Matrix (Fin N) (Fin N) ℂ) → Form1 N (SequenceAverages.N0
        (Q.freeSeq n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)).toSeqDom)}
    (h : IsSupportedMinimiserFamily
      (Q.freeSeq n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)).toSeqDom hG W a V₀
      ((U.extend 1).toConfig.cast (DomainSeq.size_eq_N0 _)) r B₆ B₆' δ₂ β φ)
    (hU : U ∈ regularFields (Q.freeSeq n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)) _ hG α)
    (hα : 0 ≤ α) (hαs : Real.sqrt N * ((C.L : ℝ) ^ 2 * α) ≤ 1 / 512) (hB₆ : 0 ≤ B₆)
    (hδ₂ : 0 < δ₂) (hRM : 4 * C.L ≤ 27 * C.L ^ Q.eMc)
    (hs : summationR1 C.L (1 / 2) δ₂ ≤ ((27 * C.L ^ Q.eMc : ℕ) : ℝ))
    {B : ↥(ℓ.boxFreeBonds P X R) → G.lieCSubmodule hG} (hB : ‖B‖ ≤ r) (hBs : B₆ * ‖B‖ < 1 / 2048)
    (b : ↥(ℓ.boxFreeBonds P X R)) (w : G.lieCSubmodule hG) :
    ‖fderiv ℂ (fun B ↦ plaquetteActionOn ((C.pi n ℓ.ord_le).unionSites X) (1 - ℓ.boxActionWeight X)
        (expMul (C.spacing 0) ((Q.freeSeq n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)).familyOn hG n
          (ℓ.boxFreeBonds P X R) φ B) (U.extend 1).toConfig)) B (Pi.single b w)‖ ≤
      boundaryGradientBound N C.L B₆ δ₂ * (α + ‖B‖) *
        Real.exp (-(3 * δ₂ * (C.M * C.R n))) * ‖w‖ := by
  have hn : 0 < n := by
    have := hX.isActive.one_le_oldOrder
    unfold OperationParams.oldOrder at this
    omega
  have hL : (0 : ℝ) < (C.L : ℝ) ^ n := pow_pos (by exact_mod_cast C.L_pos) _
  have hMR : (1 : ℝ) ≤ C.M * C.R n := by
    have h := C.one_le_M_mul_R_mul_pow n
    exact_mod_cast Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at h
  refine (DomainSeq.norm_fderiv_plaquetteActionOn_familyOn_single_le_exp h hU hα hαs hB₆ hδ₂ hRM hs
    ℓ.ord_le hn (Q.freeSeq_Ω_succ n ℓ.ord_le _) hB hBs b
    (hX.mem_layerBonds_of_mem_boxFreeBonds Q hMc hM₁ b.2) (d := 7 * (C.M * C.R n))
    (fun p ↦ ?_) (fun p hp hp0 ↦ ?_) w).trans ?_
  · have := boxActionWeight_mem_Icc (ℓ := ℓ) (X := X) p
    rw [Pi.sub_apply, Pi.one_apply, abs_le]
    constructor <;> linarith [this.1, this.2]
  · have hp1 : ℓ.boxActionWeight X p ≠ 1 := fun h1 ↦ hp0 (by simp [h1])
    have := hX.le_dinf_of_mem_boxFreeBonds b.2 (y := b.1.2) (by simp [bondEnds])
      (mem_plaquettesIn.1 hp).1.ne hp1 (mem_plaqCorners_self p.1 p.2.1 p.2.2)
    rw [mul_assoc]
    exact_mod_cast this
  · have := boundaryGradientBound_nonneg N C.L hB₆ δ₂
    gcongr
    nlinarith

end Label.IsSmallOld

end CoreLean.WilsonLoop
