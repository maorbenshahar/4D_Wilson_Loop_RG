import CoreLean.ConcretePairing
import CoreLean.OpNorm
import CoreLean.PairConcrete
import CoreLean.WilsonLoop.ForMathlib.RepresentationTheory.FundamentalChartExpect
import Mathlib.Algebra.Order.BigOperators.Expect

/-!
# The Hessian defect on a Bloch cell

## Main definitions

* `cellSiteSup`, `cellBondSup`, `cellSiteL2`, `cellBondL2` use the normalised
  Hilbert–Schmidt norm of the field values.
* `cellHessianDefect` is the complex pairing of Supplement `S-eq:hessian-defect` on a cell.
* `cellDefectBound` is the minimum of the two bounds in `S-eq:defect-bloch`.

## Main statements

* `PairConcrete.hs_defect1_le` and `PairConcrete.norm_ntr_defect1_mul_le` are the estimates on one
  bond.
* `norm_cellHessianDefect_le` proves both estimates for arbitrary Bloch momenta.
* `half_pairForm1_defect1_eq_card_mul_cellHessianDefect` relates the torus form, at any
  spacing, to the cell sum when the three momenta add to zero.
* `norm_inv_card_mul_half_pairForm1_defect1_le` bounds the torus form per cell.

## Implementation notes

The pairing is complex bilinear in the two fields, as in `PairConcrete.Data.hessianDefectForm`.
The character of a conjugated test field already includes the minus sign. The weight
`η⁴` is the reciprocal of the number of sites in the cell. We average over sites and
sum over the four directions. Only the site field needs to be a Bloch wave for the
bound, since it is evaluated also at the far endpoint of each bond.

## References

Supplement `S-eq:hessian-defect`, `S-eq:hessian-difference`, `S-eq:defect-bloch`,
`S-prop:top-level` (b)–(c) and Core `eq:gauge-defect`, `lem:norms`.
-/

open Finset AddAction
open scoped BigOperators Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

open PairConcrete RegularAverages

variable {N n : ℕ} {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- The commutator estimate in the normalised Hilbert–Schmidt norm (Core `lem:norms`).
Compare `norm_brk_le` in the operator norm. The factor two cancels the half in
Supplement `S-eq:hessian-defect`, giving the choice `c_𝒩 = √N` throughout. -/
theorem hs_brk_le (X Y : Mat) :
    hs (brk X Y) ≤ 2 * Real.sqrt N * hs X * hs Y := by
  calc
    _ ≤ hs (X * Y) + hs (Y * X) := hs_sub_le' _ _
    _ ≤ ‖X‖ * hs Y + hs Y * ‖X‖ :=
      add_le_add (hs_mul_le_opNorm_mul_hs _ _) (hs_mul_le_hs_mul_opNorm _ _)
    _ = 2 * ‖X‖ * hs Y := by ring
    _ ≤ 2 * (Real.sqrt N * hs X) * hs Y :=
      mul_le_mul_of_nonneg_right (by gcongr; exact opNorm_le_sqrt_mul_hs X) (hs_nonneg _)
    _ = _ := by ring

/-- The pointwise bound of the gauge defect `X_λ(A)` of `S-eq:hessian-defect` by the values at the
bond and its two ends. Transport by a group element preserves `hs`. -/
theorem PairConcrete.hs_defect1_le {U : Config N n} (hU : LatticeKappa.IsGField G U)
    (l : Form0 N n) (A : Form1 N n) (μ : Fin 4) (x : Site n) :
    hs (defect1 U l A μ x) ≤
      2 * Real.sqrt N * hs (A μ x) * (hs (l x) + hs (l (x + unit n μ))) := by
  simp only [defect1, LinearMap.mk₂_apply]
  refine (hs_sub_le' _ _).trans ?_
  rw [hs_smul, hs_smul, Complex.norm_I, one_mul, one_mul]
  refine (add_le_add (hs_brk_le _ _) (hs_brk_le _ _)).trans_eq ?_
  rw [GaugeGroup.hs_Ad (hU μ x)]
  ring

/-- The contribution of a single positive bond to `S-eq:hessian-defect`, including
the half and both endpoints. -/
theorem PairConcrete.norm_ntr_defect1_mul_le {U : Config N n} (hU : LatticeKappa.IsGField G U)
    (j : Form1 N n) (l : Form0 N n) (A : Form1 N n) (μ : Fin 4) (x : Site n) :
    ‖(2 : ℂ)⁻¹ * ntr (defect1 U l A μ x * j μ x)‖ ≤
      Real.sqrt N * hs (j μ x) * (hs (A μ x) * (hs (l x) + hs (l (x + unit n μ)))) := by
  rw [norm_mul, norm_inv, Complex.norm_ofNat]
  refine (mul_le_mul_of_nonneg_left ((norm_ntr_mul_le _ _).trans
    (mul_le_mul_of_nonneg_right (hs_defect1_le hU l A μ x) (hs_nonneg _)))
      (by norm_num : (0 : ℝ) ≤ 2⁻¹)).trans_eq ?_
  ring

namespace WilsonLoop

variable {D : Type*} [Fintype D] (s : D → Site n)

/-- The site supremum on one cell in `S-eq:defect-bloch`, in the normalised Hilbert–Schmidt norm.
Compare `Form1.supNormOn` in the operator norm, over the bonds of a region. -/
def cellSiteSup (l : Form0 N n) : ℝ := ‖fun t ↦ hs (l (s t))‖

/-- The supremum over the positive bonds based in one cell in `S-eq:defect-bloch`. -/
def cellBondSup (A : Form1 N n) : ℝ := ‖fun μ ↦ cellSiteSup s (A μ)‖

/-- The site norm with cell volume one in `S-eq:defect-bloch`, on an arbitrary cell. Compare
upstream's `physicalScalarBlockL2` on the blocks of a sequence of domains, with the weight `a₀⁴`. -/
def cellSiteL2 (l : Form0 N n) : ℝ := Real.sqrt (𝔼 t, hs (l (s t)) ^ 2)

/-- The bond norm in `S-eq:defect-bloch`. Its square sums the four directional energies. -/
def cellBondL2 (A : Form1 N n) : ℝ :=
  Real.sqrt (∑ μ, 𝔼 t, hs (A μ (s t)) ^ 2)

/-- The normalised cell sum of `S-eq:hessian-defect` with an independent complex current.
Compare `half_pairForm1_defect1_valForm1L2` for the real form. -/
def cellHessianDefect (U : Config N n) (j : Form1 N n) (l : Form0 N n) (A : Form1 N n) : ℂ :=
  ∑ μ, 𝔼 t, (2 : ℂ)⁻¹ * ntr (defect1 U l A μ (s t) * j μ (s t))

/-- The right hand side of `S-eq:defect-bloch` with `d = 4` and the very same
`c_𝒩 = √N` as in the pointwise estimate `PairConcrete.norm_ntr_defect1_mul_le`. -/
def cellDefectBound (j : Form1 N n) (l : Form0 N n) (A : Form1 N n) : ℝ :=
  2 * 4 * Real.sqrt N * cellBondSup s j *
    min (cellSiteSup s l * cellBondL2 s A) (cellBondSup s A * cellSiteL2 s l)

theorem hs_le_cellSiteSup (l : Form0 N n) (t : D) : hs (l (s t)) ≤ cellSiteSup s l :=
  (le_abs_self _).trans (norm_le_pi_norm (fun u ↦ hs (l (s u))) t)

theorem hs_le_cellBondSup (A : Form1 N n) (μ : Fin 4) (t : D) :
    hs (A μ (s t)) ≤ cellBondSup s A :=
  (hs_le_cellSiteSup s (A μ) t).trans <|
    (le_abs_self _).trans (norm_le_pi_norm (fun ν ↦ cellSiteSup s (A ν)) μ)

/-- Cauchy–Schwarz with the cell volume one in `S-eq:defect-bloch`. -/
theorem expect_hs_le_cellSiteL2 (l : Form0 N n) :
    (𝔼 t, hs (l (s t))) ≤ cellSiteL2 s l := by
  apply Real.le_sqrt_of_sq_le
  cases isEmpty_or_nonempty D with
  | inl h => simp
  | inr h =>
    simpa only [mul_one, one_pow, Fintype.expect_const] using
      expect_mul_sq_le_sq_mul_sq univ (fun t ↦ hs (l (s t))) (fun _ ↦ (1 : ℝ))

theorem cellSiteL2_le_cellBondL2 (A : Form1 N n) (μ : Fin 4) :
    cellSiteL2 s (A μ) ≤ cellBondL2 s A :=
  Real.sqrt_le_sqrt <| single_le_sum (f := fun ν ↦ 𝔼 t, hs (A ν (s t)) ^ 2)
    (fun _ _ ↦ expect_nonneg fun _ _ ↦ sq_nonneg _) (mem_univ μ)

section Bloch

variable [NeZero n] {H : Type*} [AddCommGroup H] {ρ : H →+ Site n}
  (c : @FundamentalChart H D (Site n) _ (AddAction.compHom _ ρ))

local notation "ι" =>
  (fun t ↦ @FundamentalChart.equiv H D (Site n) _ (AddAction.compHom _ ρ) c (0, t))

/-- Either endpoint of a positive bond gives the same estimate in `S-eq:defect-bloch`.
The Bloch phase drops out of the norm, so the mean is unchanged by the shift `v`. -/
private theorem expect_hs_mul_le [Finite H] (l : Form0 N n) (A : Form1 N n)
    (hl : ∀ g x, hs (l (ρ g + x)) = hs (l x)) (μ : Fin 4) (v : Site n) :
    (𝔼 t, hs (A μ (ι t)) * hs (l (ι t + v))) ≤
      min (cellSiteSup ι l * cellBondL2 ι A) (cellBondSup ι A * cellSiteL2 ι l) := by
  let := AddAction.compHom (Site n) ρ
  have hsup (x : Site n) : hs (l x) ≤ cellSiteSup ι l := by
    obtain ⟨⟨g, t⟩, rfl⟩ := c.equiv.surjective x
    rw [c.equiv_eq_vadd]
    exact (hl g _).trans_le (hs_le_cellSiteSup ι l t)
  have hshift : (𝔼 t, hs (l (ι t + v))) = 𝔼 t, hs (l (ι t)) := by
    rw [← c.expect_eq_of_invariant (fun x ↦ hs (l (x + v))) (fun g x ↦ by
      change hs (l (ρ g + x + v)) = _
      rw [add_assoc, hl]), ← c.expect_eq_of_invariant (fun x ↦ hs (l x)) hl]
    exact Fintype.expect_equiv (Equiv.addRight v) _ _ fun _ ↦ rfl
  apply le_min
  · calc
      _ ≤ 𝔼 t, hs (A μ (ι t)) * cellSiteSup ι l :=
        expect_le_expect fun _ _ ↦ mul_le_mul_of_nonneg_left (hsup _) (hs_nonneg _)
      _ ≤ _ := by
        rw [← expect_mul, mul_comm]
        exact mul_le_mul_of_nonneg_left ((expect_hs_le_cellSiteL2 ι (A μ)).trans
          (cellSiteL2_le_cellBondL2 ι A μ)) (norm_nonneg _)
  · calc
      _ ≤ 𝔼 t, cellBondSup ι A * hs (l (ι t + v)) :=
        expect_le_expect fun t _ ↦ mul_le_mul_of_nonneg_right
          (hs_le_cellBondSup ι A μ t) (hs_nonneg _)
      _ ≤ _ := by
        rw [← mul_expect, hshift]
        exact mul_le_mul_of_nonneg_left (expect_hs_le_cellSiteL2 ι l) (norm_nonneg _)

/-- **The two bounds for the Bloch pairing** (Supplement `S-eq:defect-bloch`).
The same pointwise constant works at every level and on every torus. The current
and bond field may even be arbitrary on the cell. -/
theorem norm_cellHessianDefect_le [Finite H] {U : Config N n} (hU : LatticeKappa.IsGField G U)
    (j : Form1 N n) {l : Form0 N n} {χ : AddChar H ℂ}
    (hl : ∀ g x, l (ρ g + x) = χ g • l x) (A : Form1 N n) :
    ‖cellHessianDefect ι U j l A‖ ≤ cellDefectBound ι j l A := by
  have hp (g : H) (x : Site n) : hs (l (ρ g + x)) = hs (l x) := by
    rw [hl, hs_smul, AddChar.norm_apply, one_mul]
  let B := min (cellSiteSup ι l * cellBondL2 ι A) (cellBondSup ι A * cellSiteL2 ι l)
  let C := Real.sqrt N * cellBondSup ι j
  have hC : 0 ≤ C := mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
  unfold cellHessianDefect
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _μ : Fin 4, C * (B + B) := by
      refine sum_le_sum fun μ _ ↦ (RCLike.norm_expect_le (K := ℂ)).trans ?_
      calc
        _ ≤ 𝔼 t, C * (hs (A μ (ι t)) * (hs (l (ι t)) + hs (l (ι t + unit n μ)))) := by
          refine expect_le_expect fun t _ ↦ (norm_ntr_defect1_mul_le hU j l A μ (ι t)).trans ?_
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (hs_le_cellBondSup ι j μ t) (Real.sqrt_nonneg _))
            (mul_nonneg (hs_nonneg _) (add_nonneg (hs_nonneg _) (hs_nonneg _)))
        _ ≤ _ := by
          rw [← mul_expect]
          refine mul_le_mul_of_nonneg_left ?_ hC
          simp only [mul_add, expect_add_distrib]
          exact add_le_add (by simpa only [add_zero] using expect_hs_mul_le c l A hp μ 0)
            (expect_hs_mul_le c l A hp μ (unit n μ))
    _ = _ := by
      rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      unfold C B cellDefectBound
      push_cast
      ring

/-- **The torus pairing is the number of cells times the cell pairing**
(Supplement `S-eq:hessian-defect`, `S-eq:defect-bloch`), at any spacing `a`: the integrand is
periodic on a periodic background when the three Bloch characters sum to zero, and the cell has the
volume `a⁴ |D|`. This is the trilinear counterpart of
`Representation.piSum_blochWave_blochWave`. -/
theorem half_pairForm1_defect1_eq_card_mul_cellHessianDefect [Fintype H] {U : Config N n}
    (hU : ∀ g μ x, U μ (ρ g + x) = U μ x) {j A : Form1 N n} {l : Form0 N n}
    {χ ψ ξ : AddChar H ℂ} (hl : ∀ g x, l (ρ g + x) = χ g • l x)
    (hA : ∀ g μ x, A μ (ρ g + x) = ψ g • A μ x)
    (hj : ∀ g μ x, j μ (ρ g + x) = ξ g • j μ x) (hχ : χ + ψ + ξ = 0) (a : ℂ) :
    2⁻¹ * ConcretePairing.pairForm1 a (defect1 U l A) j =
      Fintype.card H * (a ^ 4 * Fintype.card D * cellHessianDefect ι U j l A) := by
  let := AddAction.compHom (Site n) ρ
  rw [ConcretePairing.pairForm1_apply, pair1, cellHessianDefect, mul_sum, mul_sum, mul_sum]
  refine sum_congr rfl fun μ _ ↦ ?_
  let f (x : Site n) := (2 : ℂ)⁻¹ * ntr (defect1 U l A μ x * j μ x)
  have hi (g : H) (x : Site n) : f (ρ g + x) = f x := by
    have hd : defect1 U l A μ (ρ g + x) = defect1 U (χ g • l) (ψ g • A) μ x := by
      simp only [defect1, LinearMap.mk₂_apply, add_assoc, hl, hA, hU, Pi.smul_apply]
    have he : χ g * ψ g * ξ g = 1 := by
      rw [← AddChar.add_apply, ← AddChar.add_apply, hχ, AddChar.zero_apply]
    simp only [f, hd, hj, map_smul, LinearMap.smul_apply, Pi.smul_apply, smul_mul_assoc,
      mul_smul_comm, ntr_smul, ← mul_assoc]
    linear_combination 2⁻¹ * ntr (defect1 U l A μ x * j μ x) * he
  calc
    _ = a ^ 4 * ∑ x, f x := by
      simp only [pair0, f, ← mul_sum]
      ring
    _ = _ := by
      rw [c.sum_eq_card_smul_sum_of_invariant f hi, ← Fintype.card_mul_expect, nsmul_eq_mul]
      ring

/-- **The pairing of `S-eq:defect-bloch` on the torus, per cell**, at any spacing `a`. The factor
`|a|⁴ |D|` is the volume of the cell, which is one at the fine spacing of the source. -/
theorem norm_inv_card_mul_half_pairForm1_defect1_le [Fintype H] {U : Config N n}
    (hU : LatticeKappa.IsGField G U) (hper : ∀ g μ x, U μ (ρ g + x) = U μ x)
    {j A : Form1 N n} {l : Form0 N n} {χ ψ ξ : AddChar H ℂ}
    (hl : ∀ g x, l (ρ g + x) = χ g • l x) (hA : ∀ g μ x, A μ (ρ g + x) = ψ g • A μ x)
    (hj : ∀ g μ x, j μ (ρ g + x) = ξ g • j μ x) (hχ : χ + ψ + ξ = 0) (a : ℂ) :
    ‖(Fintype.card H : ℂ)⁻¹ * (2⁻¹ * ConcretePairing.pairForm1 a (defect1 U l A) j)‖ ≤
      ‖a‖ ^ 4 * Fintype.card D * cellDefectBound ι j l A := by
  rw [half_pairForm1_defect1_eq_card_mul_cellHessianDefect c hper hl hA hj hχ,
    inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), norm_mul, norm_mul, norm_pow,
    Complex.norm_natCast]
  gcongr
  exact norm_cellHessianDefect_le c hU j hl A

end Bloch

end WilsonLoop

end CoreLean
