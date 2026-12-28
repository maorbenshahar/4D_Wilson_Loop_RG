module

public import CoreLean.LipSteps
public import CoreLean.WilsonLoop.Core.ChainCutoffs
public import CoreLean.WilsonLoop.Core.ScaleTorusDistance
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Calculus.BumpFunction.NormedTranslate

/-!
# The bounds of the functions `θ` and `θ₁` of the source at the cut

The functions `θ`, `θ₁` of Core `def:chain-fields` are indicators smoothed at the radius
`M_c a_h/4`.  The Core uses in the proof of `lem:cut-source-size` that they have values in `[0, 1]`
and that `a_h‖∂θ‖_∞ ≤ 1`.  Both are proved here for the functions `Label.chainCutoff`.

## Main statements

* `smoothedIndicator_mem_Icc`: a smoothed indicator has values in `[0, 1]`.
* `exists_abs_smoothedIndicator_sub_le`: its increments are at most `K` times the distance over the
  radius of the smoothing, with one number `K` for all the sets and all the bump functions with one
  ratio of the radii.
* `Label.exists_abs_chainCutoff_sub_le`: `|θ(x) - θ(z)| ≤ K |x - z|₁ / (M_c a_h)`, for a number `K`.
* `Label.exists_le_eMc_abs_chainCutoff_sub_le`: `a_h‖∂θ‖_∞ ≤ 1` for all block sizes `M_c = L^{eMc}`
  with `eMc ≥ e₀`, for a number `e₀`.

## Implementation notes

* `K` and `e₀` depend on nothing: they come before the cube system, the label, the parameters and
  the radius `m`.  They are not explicit, since the density of `Label.cutBump` is that of Mathlib's
  bump functions, which are obtained by choice.  The Core takes any smooth radial density and does
  not say how the bound `a_h‖∂θ‖_∞ ≤ 1` follows from the size of `M_c`.

## References

* Core `def:chain-fields`, `lem:cut-source-size`.
-/

@[expose] public section

open Finset MeasureTheory CoreLean.Blocks CoreLean.Lattices

open scoped Convolution

noncomputable section

namespace CoreLean.WilsonLoop

/-! ### Smoothed indicators -/

section SmoothedIndicator

variable {p : ℝ} {φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin 4))} {A : Set (Tor p)}

theorem smoothedIndicator_eq_integral (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin 4)))
    (A : Set (Tor p)) (z : Tor p) : smoothedIndicator φ A z =
      ∫ x, φ.normed volume x * A.indicator (1 : Tor p → ℝ) (z + projT p (-x).ofLp) := by
  simp only [smoothedIndicator, convolution, ContinuousLinearMap.lsmul_apply, smul_eq_mul, zero_sub]

/-- An indicator has values in `[0, 1]`. -/
private theorem indicator_mem_Icc (A : Set (Tor p)) (z : Tor p) :
    A.indicator (1 : Tor p → ℝ) z ∈ Set.Icc 0 1 :=
  ⟨Set.indicator_nonneg (fun _ _ ↦ zero_le_one) z,
    Set.indicator_le_self' (fun _ _ ↦ zero_le_one) z⟩

/-- **A smoothed indicator has values in `[0, 1]`**. -/
theorem smoothedIndicator_mem_Icc (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin 4)))
    (A : Set (Tor p)) (z : Tor p) : smoothedIndicator φ A z ∈ Set.Icc 0 1 := by
  rw [smoothedIndicator_eq_integral]
  refine ⟨integral_nonneg fun x ↦ mul_nonneg (φ.nonneg_normed x) (indicator_mem_Icc A _).1, ?_⟩
  refine (integral_mono_of_nonneg (.of_forall fun x ↦
    mul_nonneg (φ.nonneg_normed x) (indicator_mem_Icc A _).1) φ.integrable_normed
      (.of_forall fun x ↦ ?_)).trans_eq (φ.integral_normed (μ := volume))
  exact mul_le_of_le_one_right (φ.nonneg_normed x) (indicator_mem_Icc A _).2

theorem integrable_normed_mul_indicator (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin 4)))
    (hA : MeasurableSet A) (z : Tor p) : Integrable fun x : EuclideanSpace ℝ (Fin 4) ↦
      φ.normed volume x * A.indicator (1 : Tor p → ℝ) (z + projT p (-x).ofLp) := by
  have hm : Measurable fun x : EuclideanSpace ℝ (Fin 4) ↦ z + projT p (-x).ofLp :=
    (continuous_const.add (continuous_projT.comp
      ((PiLp.continuous_ofLp 2 _).comp continuous_neg))).measurable
  refine φ.integrable_normed.mul_bdd (c := 1)
    ((measurable_one.indicator hA).comp hm).aestronglyMeasurable (.of_forall fun x ↦ ?_)
  obtain ⟨h₀, h₁⟩ := indicator_mem_Icc A (z + projT p (-x).ofLp)
  exact (Real.norm_of_nonneg h₀).trans_le h₁

/-- **The increments of a smoothed indicator** are at most those of the density in `L¹`. -/
theorem abs_smoothedIndicator_add_projT_sub_le
    (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin 4))) (hA : MeasurableSet A) (z : Tor p)
    (w : EuclideanSpace ℝ (Fin 4)) :
    |smoothedIndicator φ A (z + projT p w.ofLp) - smoothedIndicator φ A z| ≤
      ∫ x, |φ.normed volume (x + w) - φ.normed volume x| := by
  have hshift : smoothedIndicator φ A (z + projT p w.ofLp) =
      ∫ x, φ.normed volume (x + w) * A.indicator (1 : Tor p → ℝ) (z + projT p (-x).ofLp) := by
    rw [smoothedIndicator_eq_integral, ← integral_add_right_eq_self _ w]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    beta_reduce
    congr 2
    rw [add_assoc]
    congr 1
    funext ν
    simp [projT]
  have hint : Integrable fun x : EuclideanSpace ℝ (Fin 4) ↦
      φ.normed volume (x + w) * A.indicator (1 : Tor p → ℝ) (z + projT p (-x).ofLp) := by
    refine ((integrable_normed_mul_indicator φ hA (z + projT p w.ofLp)).comp_add_right w).congr
      (.of_forall fun x ↦ ?_)
    beta_reduce
    congr 2
    rw [add_assoc]
    congr 1
    funext ν
    simp [projT]
  rw [hshift, smoothedIndicator_eq_integral,
    ← integral_sub hint (integrable_normed_mul_indicator φ hA z)]
  refine (abs_integral_le_integral_abs).trans (integral_mono_of_nonneg
    (.of_forall fun _ ↦ abs_nonneg _)
    ((φ.integrable_normed.comp_add_right w).sub φ.integrable_normed).abs (.of_forall fun x ↦ ?_))
  beta_reduce
  obtain ⟨h₀, h₁⟩ := indicator_mem_Icc A (z + projT p (-x).ofLp)
  rw [← sub_mul, abs_mul, abs_of_nonneg h₀]
  exact mul_le_of_le_one_right (abs_nonneg _) h₁

/-- **The increments of a smoothed indicator** are at most `K` times the distance over the radius of
the smoothing: one number `K` serves all the bump functions with one ratio `R` of the radii, all the
tori and all the sets. -/
theorem exists_abs_smoothedIndicator_sub_le {R : ℝ} (hR : 1 < R) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin 4))), φ.rOut = R * φ.rIn →
      ∀ (p : ℝ) (A : Set (Tor p)), MeasurableSet A → ∀ z (w : EuclideanSpace ℝ (Fin 4)),
        |smoothedIndicator φ A (z + projT p w.ofLp) - smoothedIndicator φ A z| ≤
          K * (‖w‖ / φ.rOut) := by
  obtain ⟨K, hK₀, hK⟩ := ContDiffBump.exists_integral_abs_normed_add_sub_le
    (EuclideanSpace ℝ (Fin 4)) volume hR
  exact ⟨K, hK₀, fun φ hφ _ _ hA z w ↦
    (abs_smoothedIndicator_add_projT_sub_le φ hA z w).trans (hK 0 φ hφ w)⟩

end SmoothedIndicator

/-- The point of `T^{(0)}` of the neighbour `x + e_μ` is `x a₀ + a₀e_μ`. -/
theorem Scales.emb_add_unit {S : Scales} (x : Site S.size) (μ : Fin 4) :
    S.emb (x + unit _ μ) = S.emb x +
      projT (ellT S.L S.mT) (EuclideanSpace.single μ (S.spacing 0)).ofLp := by
  rw [← SFBox.castS_xbar x, ← SFBox.castS_add_e4, Scales.emb_castS, Scales.emb_castS]
  funext ν
  simp only [projT, Pi.add_apply, ← AddCircle.coe_add]
  congr 1
  by_cases h : ν = μ
  · subst h; simp [e4]; ring
  · simp [e4, h]

namespace Label

variable {C : CubeSystem} {n : ℕ}

/-- **The functions `θ`, `θ₁` have values in `[0, 1]`** (Core `def:chain-fields`). -/
theorem chainCutoff_mem_Icc (ℓ : Label C n) (P : OperationParams)
    (𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)) (eMc : ℕ) (m : ℝ) (x : Site C.size) :
    ℓ.chainCutoff P 𝒳 eMc m x ∈ Set.Icc 0 1 :=
  smoothedIndicator_mem_Icc _ _ _

/-- **The functions `θ`, `θ₁` are Lipschitz continuous in the unit `M_c a_h`** (Core
`def:chain-fields`): `|θ(x) - θ(z)| ≤ K |x - z|₁ / (M_c a_h)`, with a number `K`. -/
theorem exists_abs_chainCutoff_sub_le :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (C : CubeSystem) (n : ℕ) (ℓ : Label C n) (P : OperationParams)
      (𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)) (eMc : ℕ) (m : ℝ) (x z : Site C.size),
        |ℓ.chainCutoff P 𝒳 eMc m x - ℓ.chainCutoff P 𝒳 eMc m z| ≤
          K * ((d1 x z : ℝ) / ((C.L : ℝ) ^ eMc * (C.L : ℝ) ^ P.oldOrder n)) := by
  obtain ⟨K, hK₀, hK⟩ := exists_abs_smoothedIndicator_sub_le one_lt_two
  refine ⟨K * 4, by positivity, fun C n ℓ P 𝒳 eMc m x z ↦ ?_⟩
  have hL : (0 : ℝ) < C.L := Nat.cast_pos.2 C.L_pos
  have hs := C.spacing_pos 0
  rw [mul_div_assoc', mul_div_right_comm]
  refine LipSteps.lip_of_steps _ (fun y μ ↦ ?_) x z
  rw [chainCutoff, chainCutoff, Scales.emb_add_unit]
  refine (hK (cutBump C n P eMc) (by simp only [cutBump]; ring) _ _
    Metric.isClosed_cthickening.measurableSet _ _).trans_eq ?_
  rw [PiLp.norm_single, Real.norm_of_nonneg hs.le]
  simp only [cutBump, cutLength]
  push_cast
  field_simp

/-- **`a_h‖∂θ‖_∞ ≤ 1` for every block size `M_c` beyond a number** (Core, the proof of
`lem:cut-source-size`), along paths and in the form of `Label.AreSmallOld.IsCutSourceData`: there is
a number `e₀` such that the functions `θ`, `θ₁` have increments of at most `|x - z|₁ / a_h` for all
`M_c = L^{eMc}` with `eMc ≥ e₀`. -/
theorem exists_le_eMc_abs_chainCutoff_sub_le :
    ∃ e₀ : ℕ, ∀ (C : CubeSystem) (n : ℕ) (ℓ : Label C n) (P : OperationParams)
      (𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)) (eMc : ℕ) (m : ℝ), e₀ ≤ eMc →
        ∀ x z : Site C.size, |ℓ.chainCutoff P 𝒳 eMc m x - ℓ.chainCutoff P 𝒳 eMc m z| ≤
          (d1 x z : ℝ) / (C.L : ℝ) ^ P.oldOrder n := by
  obtain ⟨K, -, hK⟩ := exists_abs_chainCutoff_sub_le
  obtain ⟨e₀, he₀⟩ := pow_unbounded_of_one_lt K one_lt_two
  refine ⟨e₀, fun C n ℓ P 𝒳 eMc m he x z ↦ (hK C n ℓ P 𝒳 eMc m x z).trans ?_⟩
  have hL₂ : (2 : ℝ) ≤ C.L := by exact_mod_cast C.one_lt_L
  have hKL : K ≤ (C.L : ℝ) ^ eMc := he₀.le.trans
    ((pow_le_pow_right₀ one_le_two he).trans (pow_le_pow_left₀ zero_le_two hL₂ _))
  have hp : (0 : ℝ) < (C.L : ℝ) ^ eMc := by positivity
  have hh : (0 : ℝ) < (C.L : ℝ) ^ P.oldOrder n := by positivity
  rw [mul_div_assoc', div_le_div_iff₀ (mul_pos hp hh) hh]
  have := mul_le_mul_of_nonneg_right hKL
    (mul_nonneg (Nat.cast_nonneg (α := ℝ) (d1 x z)) hh.le)
  linarith

end Label

end CoreLean.WilsonLoop
