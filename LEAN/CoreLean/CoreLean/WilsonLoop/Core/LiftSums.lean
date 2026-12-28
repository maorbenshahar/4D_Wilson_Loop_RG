module

public import CoreLean.WilsonLoop.Core.AverageTranslates
public import CoreLean.WilsonLoop.Core.LiftCurlDefect

/-!
# The lifts in the `L¹` norm

The proof of Core `lem:cut-source-size` carries a pair `(K, p)` through the transposes of the lifts,
one scale at a time, in the supremum norm: "each face has `L³` bonds and each corner `L²`
plaquettes, with volume ratio `L⁻⁴`, so both lift adjoints have supremum norm at most `1 + Crt/R`".
The supremum norm of a transpose is the `L¹` norm of the operator, and this file has the estimates
in this form, for the lifts themselves: the lift `𝓛C` and its curl have, on one scale,

`Σ‖𝓛C‖ ≤ L⁴(1 + Kδ) Σ‖C‖`,
`Σ‖D_X𝓛C‖ ≤ L⁴((1 + Kδ) Σ‖D_{M(X)}C‖ + K(δ² + η)a⁻¹ Σ‖C‖)`

for the averaged field `X = e^{iA}` with `‖A‖ ≤ δ` and increments of `A` at most `η`.

## Main definitions

* `CoreLean.Form1.sumNorm`, `CoreLean.Form2.sumNorm`: the sums of the norms of the values.

## Main statements

* `CoreLean.MultiscaleAverages.card_offP_eq`: the numbers `L³` and `L²` of the bonds of a face and
  of the plaquettes of a corner.
* `CoreLean.MultiscaleAverages.exists_sumNorm_stepLift_le`: the two estimates on one scale.

## References

* Core `lem:cut-source-size`, `def:chain-fields`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "logM" => fun W : (Matrix (Fin N) (Fin N) ℂ)ˣ ↦ LogM (W : Matrix (Fin N) (Fin N) ℂ)

/-! ### Sums of norms -/

section Sums

variable {n : ℕ} [NeZero n]

/-- The sum `Σ_{μ, x} ‖A_μ(x)‖` of the norms of the values of a `1`-form. -/
def Form1.sumNorm (A : Form1 N n) : ℝ := ∑ μ, ∑ x, ‖A μ x‖

/-- The sum `Σ_{μ, ν, x} ‖K_{μν}(x)‖` of the norms of the values of a `2`-form. -/
def Form2.sumNorm (K : Form2 N n) : ℝ := ∑ μ, ∑ ν, ∑ x, ‖K μ ν x‖

theorem Form1.sumNorm_nonneg (A : Form1 N n) : 0 ≤ A.sumNorm := by
  unfold Form1.sumNorm
  positivity

theorem Form2.sumNorm_nonneg (K : Form2 N n) : 0 ≤ K.sumNorm := by
  unfold Form2.sumNorm
  positivity

/-- The sum over the four bonds of the plaquettes. -/
theorem Form1.sum_plaquette (A : Form1 N n) :
    ∑ μ, ∑ ν, ∑ x, ((‖A ν x‖ + ‖A ν (x + unit n μ)‖) + (‖A μ x‖ + ‖A μ (x + unit n ν)‖)) =
      16 * A.sumNorm := by
  have hs (μ ν : Fin 4) : ∑ x, ‖A ν (x + unit n μ)‖ = ∑ x, ‖A ν x‖ :=
    Equiv.sum_comp (Equiv.addRight (unit n μ)) fun x ↦ ‖A ν x‖
  simp only [Finset.sum_add_distrib, hs, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Form1.sumNorm, ← Finset.mul_sum]
  push_cast
  ring

end Sums

namespace MultiscaleAverages

open LatticePaths BlockPaths AxialReference RelativeAverage AverageHolo RetainedUnit

variable {h m k j : ℕ}

/-- **The points of a block in the last layers in the directions of `s`** number `L^{4 - |s|}`: a
face has `L³` bonds, and a corner `L²` plaquettes. -/
theorem card_offP_eq (h : ℕ) (s : Finset (Fin 4)) :
    ({p : Pts h | ∀ σ ∈ s, offP h p σ = h} : Finset (Pts h)).card =
      (2 * h + 1) ^ (4 - s.card) := by
  have e : ({p : Pts h | ∀ σ ∈ s, offP h p σ = h} : Finset (Pts h)) =
      Fintype.piFinset fun σ ↦ if σ ∈ s then {Fin.last (2 * h)} else Finset.univ := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset]
    refine forall_congr' fun σ ↦ ?_
    split_ifs with hσ
    · simp only [hσ, true_imp_iff, Finset.mem_singleton, offP, Fin.ext_iff, Fin.val_last]
      omega
    · simp [hσ]
  rw [e, Fintype.card_piFinset]
  simp only [apply_ite Finset.card, Finset.card_singleton, Finset.card_univ, Fintype.card_fin,
    Finset.prod_ite, Finset.prod_const, one_pow, one_mul]
  congr 1
  rw [Finset.filter_not, Finset.card_sdiff_of_subset (Finset.filter_subset _ _)]
  simp

/-- A sum over the lattice is one over the blocks and their points. -/
theorem sum_blockSite (hj : j < k) {M : Type*} [AddCommMonoid M] (f : Site (nn h m k j) → M) :
    ∑ x, f x = ∑ y, ∑ p : Pts h, f (ofs (up h m k j y) (offP h p)) := by
  rw [← Fintype.sum_prod_type']
  exact ((Fintype.sum_bijective _ (bijective_blockSite hj) _ _ fun _ ↦ rfl)).symm

/-- The sum of the norms of a `1`-form over the blocks. -/
theorem sumNorm_eq_sum_blockSite (hj : j < k) (A : Form1 N (nn h m k j)) :
    A.sumNorm = ∑ ν, ∑ y, ∑ p : Pts h, ‖A ν (ofs (up h m k j y) (offP h p))‖ := by
  unfold Form1.sumNorm
  exact Finset.sum_congr rfl fun ν _ ↦ sum_blockSite hj fun x ↦ ‖A ν x‖

/-- The sum of the norms of a `2`-form over the blocks. -/
theorem sumNorm_eq_sum_blockSite₂ (hj : j < k) (K : Form2 N (nn h m k j)) :
    K.sumNorm = ∑ μ, ∑ ν, ∑ y, ∑ p : Pts h, ‖K μ ν (ofs (up h m k j y) (offP h p))‖ := by
  unfold Form2.sumNorm
  exact Finset.sum_congr rfl fun μ _ ↦ Finset.sum_congr rfl fun ν _ ↦
    sum_blockSite hj fun x ↦ ‖K μ ν x‖

/-- **A form with small increments is nearly constant on the boxes.** -/
theorem _root_.CoreLean.RelativeAverage.isNearConstantOn_of_norm_le {n : ℕ} [NeZero n]
    {A : Form1 N n} {δ η : ℝ} (hA : ‖A‖ ≤ δ) (hη : ∀ ρ z σ, ‖A ρ (z + unit n σ) - A ρ z‖ ≤ η)
    (y : Site n) (H : ℕ) : IsNearConstantOn y H A δ (4 * H * η) where
  norm_centre_le ν := ((norm_le_pi_norm (A ν) y).trans (norm_le_pi_norm A ν)).trans hA
  norm_sub_le ν z hz _ := by
    have hη0 : 0 ≤ η := (norm_nonneg _).trans (hη 0 0 0)
    refine (norm_sub_le_mul_d1 (hη ν) z y).trans ?_
    have h1 : Blocks.d1 z y ≤ 4 * H := by
      rw [← StraightExtension.ofs_rep y H z]
      refine (Finset.sum_le_card_nsmul _ _ H fun σ _ ↦ ?_).trans (by simp)
      rw [ofs, Pi.add_apply, add_sub_cancel_left]
      refine (Blocks.cd_intCast_le _).trans ?_
      have := hz σ
      omega
    have h2 : (Blocks.d1 z y : ℝ) ≤ 4 * H := by exact_mod_cast h1
    nlinarith

/-- The sum over a block of a number `b` at the points of a face or of a corner, and of a number `c`
at all points. -/
theorem sum_ite_offP_add (h : ℕ) (s : Finset (Fin 4)) (b c : ℝ) :
    ∑ p : Pts h, ((if ∀ σ ∈ s, offP h p σ = h then b else 0) + c) =
      Lr h ^ (4 - s.card) * b + Lr h ^ 4 * c := by
  rw [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, card_offP_eq, Finset.sum_const,
    Finset.card_univ, BlockPaths.card_pts, nsmul_eq_mul, nsmul_eq_mul, Nat.cast_pow, Nat.cast_pow]

section Trivial

variable {X : Form1 N (nn h m k j)}

/-- **`Σ‖𝓛C‖ ≤ L⁴(1 + K‖X‖)Σ‖C‖`** at `e^{iX}`: a face has `L³` bonds, and `𝓛` has the factor
`L`. -/
theorem sumNorm_stepLift_UX_le (hj : j < k) (hX : ‖X‖ ≤ 1 / (64 * (256 * Lr h) ^ 2))
    (C : Form1 N (nn h m k (j + 1))) :
    (stepLift h m k j (UX X) C).sumNorm ≤
      Lr h ^ 4 * ((1 + 128 * (256 * Lr h) ^ 2 * Lr h * ‖X‖) * C.sumNorm) := by
  set K : ℝ := 128 * (256 * Lr h) ^ 2 * Lr h
  have hsum (ν : Fin 4) (y : Site (nn h m k (j + 1))) :
      ∑ p : Pts h, ‖stepLift h m k j (UX X) C ν (ofs (up h m k j y) (offP h p))‖ ≤
        Lr h ^ 4 * ((1 + K * ‖X‖) * ‖C ν y‖) := by
    have hval (p : Pts h) : ‖stepLift h m k j (UX X) C ν (ofs (up h m k j y) (offP h p))‖ ≤
        (if ∀ σ ∈ ({ν} : Finset (Fin 4)), offP h p σ = h then Lr h * ‖C ν y‖ else 0) +
          K * ‖X‖ * ‖C ν y‖ := by
      have h2 := norm_le_norm_add_norm_sub' (stepLift h m k j (UX X) C ν
        (ofs (up h m k j y) (offP h p)))
          (if offP h p ν = h then ((2 * h + 1 : ℕ) : ℂ) • C ν y else 0)
      refine h2.trans (add_le_add (le_of_eq ?_) (norm_stepLift_UX_sub_le hj hX C ν y p))
      simp only [Finset.mem_singleton, forall_eq]
      split_ifs
      · rw [norm_smul, Complex.norm_natCast]
      · exact norm_zero
    refine (Finset.sum_le_sum fun p _ ↦ hval p).trans_eq ?_
    rw [sum_ite_offP_add, Finset.card_singleton]
    ring
  rw [sumNorm_eq_sum_blockSite hj]
  refine (Finset.sum_le_sum fun ν _ ↦ Finset.sum_le_sum fun y _ ↦ hsum ν y).trans_eq ?_
  simp only [← Finset.mul_sum, Form1.sumNorm]

/-- **`Σ‖𝓛₂F‖ ≤ L⁴(1 + K‖X‖)Σ‖F‖`** at `e^{iX}`, for a `2`-form `F` which vanishes on the diagonal:
a corner has `L²` plaquettes, and `𝓛₂` has the factor `L²`. -/
theorem sumNorm_cornerLift_UX_le (hj : j < k) (hX : 4 * h * ‖X‖ ≤ 1 / 8192)
    {F : Form2 N (nn h m k (j + 1))} (hF : ∀ μ y, F μ μ y = 0) :
    (cornerLift h m k j (UX X) F).sumNorm ≤
      Lr h ^ 4 * ((1 + 1024 * h * ‖X‖) * F.sumNorm) := by
  have hsum (μ ν : Fin 4) (y : Site (nn h m k (j + 1))) :
      ∑ p : Pts h, ‖cornerLift h m k j (UX X) F μ ν (ofs (up h m k j y) (offP h p))‖ ≤
        Lr h ^ 4 * ((1 + 1024 * h * ‖X‖) * ‖F μ ν y‖) := by
    by_cases hμν : μ = ν
    · subst hμν
      have h0 (p : Pts h) : Ad (trans (UX (N := N) X) (up h m k j y) h p)⁻¹ 0 = 0 :=
        map_zero (AdL _)
      simp [cornerLift_apply_ofs hj, hF, h0]
    have hval (p : Pts h) : ‖cornerLift h m k j (UX X) F μ ν (ofs (up h m k j y) (offP h p))‖ ≤
        (if ∀ σ ∈ ({μ, ν} : Finset (Fin 4)), offP h p σ = h then
          Lr h ^ 2 * ((1 + 1024 * h * ‖X‖) * ‖F μ ν y‖) else 0) + 0 := by
      rw [cornerLift_apply_ofs hj]
      simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq, add_zero]
      split_ifs
      · rw [norm_smul, norm_pow, Complex.norm_natCast]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have h1 := norm_Ad_inv_trans_UX_sub_le (up h m k j y) p hX (F μ ν y)
        have h2 := norm_le_norm_add_norm_sub' (Ad (trans (UX (N := N) X) (up h m k j y) h p)⁻¹
          (F μ ν y)) (F μ ν y)
        linarith
      · rw [norm_zero]
    refine (Finset.sum_le_sum fun p _ ↦ hval p).trans_eq ?_
    rw [sum_ite_offP_add, Finset.card_pair hμν]
    ring
  rw [sumNorm_eq_sum_blockSite₂ hj]
  refine (Finset.sum_le_sum fun μ _ ↦ Finset.sum_le_sum fun ν _ ↦
    Finset.sum_le_sum fun y _ ↦ hsum μ ν y).trans_eq ?_
  simp only [← Finset.mul_sum, Form2.sumNorm]

end Trivial

variable (N h) in
/-- **The lift and its curl on one scale, in the `L¹` norm** (Core, the proof of
`lem:cut-source-size`): for the field `e^{iX}` of `T^{(j)}` with `‖X‖ ≤ δ`, and increments of `X`
over the bonds at most `η`, `Σ‖𝓛C‖ ≤ L⁴(1 + Kδ)Σ‖C‖`, and
`Σ‖D𝓛C‖ ≤ L⁴((1 + Kδ)Σ‖DC‖ + K(δ² + η)|a|⁻¹Σ‖C‖)`, with the differences of `T^{(j)}` at the spacing
`a` and those of `T^{(j+1)}` at `La`.  The constant depends on `L = 2h + 1` and `N` only. -/
theorem exists_sumNorm_stepLift_le [NeZero N] :
    ∃ K > (0 : ℝ), ∀ {m k j : ℕ}, j < k → 6 * h + 4 ≤ nn h m k j →
      ∀ {X : Form1 N (nn h m k j)} {δ η : ℝ}, ‖X‖ ≤ δ →
      (∀ ρ z σ, ‖X ρ (z + unit _ σ) - X ρ z‖ ≤ η) → K * δ ≤ 1 → K * (δ ^ 2 + η) ≤ 1 →
      ∀ (a : ℂ) (C : Form1 N (nn h m k (j + 1))),
        (stepLift h m k j (UX X) C).sumNorm ≤
          ((2 * h + 1 : ℕ) : ℝ) ^ 4 * ((1 + K * δ) * C.sumNorm) ∧
        (D1 a (UX X) (stepLift h m k j (UX X) C)).sumNorm ≤
          ((2 * h + 1 : ℕ) : ℝ) ^ 4 * ((1 + K * δ) *
            (D1 (((2 * h + 1 : ℕ) : ℂ) * a)
              (Mcfg h m k (fun _ ↦ True) logM j (UX X)) C).sumNorm +
            K * (δ ^ 2 + η) * ‖a⁻¹‖ * C.sumNorm) := by
  obtain ⟨K₁, hK₁, hdef⟩ := exists_norm_liftCurlDefect_le_of_isNearConstantOn h
  have hL := Lr_pos h
  have hL1 : (1 : ℝ) ≤ Lr h := by exact_mod_cast (by omega : 1 ≤ 2 * h + 1)
  have hLh : 2 * (h : ℝ) ≤ Lr h := by
    have : Lr h = 2 * h + 1 := by simp [Lr]
    linarith
  set H : ℝ := 4 * ((3 * h + 1 : ℕ) : ℝ) with hH
  have hH1 : 1 ≤ H := by
    rw [hH]
    push_cast
    linarith [(Nat.cast_nonneg h : (0 : ℝ) ≤ h)]
  set K₂ : ℝ := 128 * (256 * Lr h) ^ 2 * Lr h with hK₂
  have hK₂0 : 0 < K₂ := by positivity
  have hK₂1 : 65536 * Lr h ≤ K₂ := by nlinarith [mul_nonneg (sub_nonneg.2 hL1) hL.le]
  have hKH : 0 < K₁ * H := by positivity
  refine ⟨K₂ + 16 * (K₁ * H), by positivity,
    fun {m k j} hj hn {X δ η} hX hη hs hs' a C ↦ ?_⟩
  set K := K₂ + 16 * (K₁ * H) with hKdef
  have hδ : 0 ≤ δ := (norm_nonneg X).trans hX
  have hη0 : 0 ≤ η := (norm_nonneg _).trans (hη 0 0 0)
  have hKδ : K₂ * ‖X‖ ≤ K * δ := mul_le_mul (by linarith) hX (norm_nonneg X) (by positivity)
  have hXs : ‖X‖ ≤ 1 / (64 * (256 * Lr h) ^ 2) := by
    refine (le_div_iff₀ (by positivity)).2 (le_trans ?_ (hKδ.trans hs))
    rw [mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg X)
    nlinarith [mul_nonneg (sub_nonneg.2 hL1) (sq_nonneg (256 * Lr h)), sq_nonneg (256 * Lr h)]
  have hXh : 4 * h * ‖X‖ ≤ 1 / 8192 := by
    have h1 := (mul_le_mul_of_nonneg_right hK₂1 (norm_nonneg X)).trans (hKδ.trans hs)
    have h2 := mul_le_mul_of_nonneg_right hLh (norm_nonneg X)
    linarith
  refine ⟨(sumNorm_stepLift_UX_le hj hXs C).trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (by linarith) C.sumNorm_nonneg) (by positivity)), ?_⟩
  set F := D1 (((2 * h + 1 : ℕ) : ℂ) * a) (Mcfg h m k (fun _ ↦ True) logM j (UX X)) C with hF
  -- the defect
  have hP : (liftCurlDefect h m k a j (UX X) C).sumNorm ≤
      Lr h ^ 4 * (K * (δ ^ 2 + η) * ‖a⁻¹‖ * C.sumNorm) := by
    have hHη : δ ^ 2 + H * η ≤ H * (δ ^ 2 + η) := by nlinarith [sq_nonneg δ]
    have hHη' : K₁ * (δ ^ 2 + 4 * ((3 * h + 1 : ℕ) : ℝ) * η) ≤ K₁ * H * (δ ^ 2 + η) :=
      (mul_le_mul_of_nonneg_left hHη hK₁.le).trans_eq (mul_assoc _ _ _).symm
    have hsum (μ ν : Fin 4) (y : Site (nn h m k (j + 1))) :
        ∑ p : Pts h, ‖liftCurlDefect h m k a j (UX X) C μ ν (ofs (up h m k j y) (offP h p))‖ ≤
          Lr h ^ 4 * (K₁ * H * (δ ^ 2 + η) * ‖a⁻¹‖ * ((‖C ν y‖ + ‖C ν (y + unit _ μ)‖) +
            (‖C μ y‖ + ‖C μ (y + unit _ ν)‖))) := by
      refine (Finset.sum_le_card_nsmul _ _ (K₁ * H * (δ ^ 2 + η) * ‖a⁻¹‖ *
        ((‖C ν y‖ + ‖C ν (y + unit _ μ)‖) + (‖C μ y‖ + ‖C μ (y + unit _ ν)‖)))
          fun p _ ↦ ?_).trans_eq ?_
      · refine (hdef hj hn (isNearConstantOn_of_norm_le hX hη _ _) (by positivity) ?_
          (fun _ _ _ _ ↦ rfl) a C μ ν p).trans ?_
        · have h2 : 0 ≤ K₁ * H * (δ ^ 2 + η) := by positivity
          have h3 : 0 ≤ K₂ * (δ ^ 2 + η) := by positivity
          rw [hKdef] at hs'
          linarith
        · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hHη' (norm_nonneg _))
            (by positivity)
      · rw [Finset.card_univ, BlockPaths.card_pts, nsmul_eq_mul, Nat.cast_pow]
    rw [sumNorm_eq_sum_blockSite₂ hj]
    refine (Finset.sum_le_sum fun μ _ ↦ Finset.sum_le_sum fun ν _ ↦
      Finset.sum_le_sum fun y _ ↦ hsum μ ν y).trans ?_
    simp only [← Finset.mul_sum, Form1.sum_plaquette]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have h1 : 0 ≤ (δ ^ 2 + η) * ‖a⁻¹‖ * C.sumNorm :=
      mul_nonneg (by positivity) C.sumNorm_nonneg
    have h2 := mul_le_mul_of_nonneg_right (by linarith : 16 * (K₁ * H) ≤ K) h1
    linarith
  -- the corner plaquettes
  have hC := sumNorm_cornerLift_UX_le hj hXh (F := F) fun μ y ↦ by simp [hF, D1]
  have hadd : (D1 a (UX X) (stepLift h m k j (UX X) C)).sumNorm ≤
      (cornerLift h m k j (UX X) F).sumNorm +
        (liftCurlDefect h m k a j (UX X) C).sumNorm := by
    simp only [Form2.sumNorm, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun μ _ ↦ Finset.sum_le_sum fun ν _ ↦ Finset.sum_le_sum fun x _ ↦ ?_
    refine le_trans (le_of_eq ?_) (norm_add_le _ _)
    simp only [liftCurlDefect, Pi.sub_apply, hF, add_sub_cancel]
  refine hadd.trans ((add_le_add hC hP).trans ?_)
  rw [← mul_add]
  refine mul_le_mul_of_nonneg_left (add_le_add_left (mul_le_mul_of_nonneg_right ?_
    F.sumNorm_nonneg) _) (by positivity)
  have h1 := mul_le_mul_of_nonneg_right (by linarith : 1024 * (h : ℝ) ≤ K₂) (norm_nonneg X)
  linarith

end MultiscaleAverages

end CoreLean
