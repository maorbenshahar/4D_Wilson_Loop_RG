module

public import CoreLean.WilsonLoop.ForMathlib.Analysis.Normed.Module.Mean
public import Mathlib.Algebra.Group.ForwardDiff
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Int.Interval
public import Mathlib.Tactic.FieldSimp

/-!
# Means over integer boxes

## Main definitions

* `latticeBox d k` is the set of translates of sup norm at most `k` in dimension `d`.
* `boxMean k` averages over these translates.

## Main statements

`norm_sub_boxMean_boxMean_le`, `norm_fwdDiff_boxMean_boxMean_le` and
`norm_fwdDiff_fwdDiff_boxMean_boxMean_le` control the error and the first two differences of
the double mean by the oscillation from its centre.
`norm_sub_le_of_holder_below_scale` and `Real.split_scale_exponents` give the small-scale
estimate and the powers used in splitting a source.

## Implementation notes

In lattice units the side has `2 * k + 1` sites. Translation by one step cancels all but
two faces, giving the factor `2 / (2 * k + 1)` even for `k = 0`. The two differences can
be taken in different directions.

## References

Supplement `lem:two-run-one-cube` (ii) and (e), `def:two-run-families`, `eq:split-scale`,
`eq:split-means` and `eq:split-bounds`.
-/

@[expose] public section

open Finset

/-- The integer box of radius `k` about zero, in lattice units (Supplement `eq:split-means`). -/
def latticeBox (d k : ℕ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset fun _ ↦ Finset.Icc (-(k : ℤ)) k

variable {d k l : ℕ} {v w : Fin d → ℤ}

@[simp]
theorem mem_latticeBox : v ∈ latticeBox d k ↔ ∀ i, -(k : ℤ) ≤ v i ∧ v i ≤ k := by
  simp [latticeBox, Fintype.mem_piFinset]

private theorem card_symmetric_interval (k : ℕ) :
    #(Icc (-(k : ℤ)) k) = 2 * k + 1 := by
  rw [Int.card_Icc]
  omega

@[simp]
theorem card_latticeBox (d k : ℕ) : #(latticeBox d k) = (2 * k + 1) ^ d := by
  rw [latticeBox, Fintype.card_piFinset_const, card_symmetric_interval]

/-- Addition of offsets in the two averages in Supplement `eq:split-means`. -/
theorem add_mem_latticeBox {r : ℕ} (hv : v ∈ latticeBox d k) (hw : w ∈ latticeBox d l)
    (hr : k + l ≤ r) : v + w ∈ latticeBox d r := by
  refine mem_latticeBox.mpr fun i ↦ ?_
  have := mem_latticeBox.mp hv i
  have := mem_latticeBox.mp hw i
  rw [Pi.add_apply]
  omega

/-- The common part of adjacent boxes cancels, leaving the faces in Supplement
`eq:split-means`. -/
theorem sum_latticeBox_add_single_sub {G : Type*} [AddCommGroup G]
    (k : ℕ) (μ : Fin d) (F : (Fin d → ℤ) → G) :
    (∑ v ∈ latticeBox d k, F (v + Pi.single μ 1)) - ∑ v ∈ latticeBox d k, F v =
      (∑ v ∈ latticeBox d k with v μ = (k : ℤ), F (v + Pi.single μ 1)) -
        ∑ v ∈ latticeBox d k with v μ = -(k : ℤ), F v := by
  let e : Fin d → ℤ := Pi.single μ 1
  have cancel :
      (∑ v ∈ latticeBox d k with v μ ≠ (k : ℤ), F (v + e)) =
        ∑ v ∈ latticeBox d k with v μ ≠ -(k : ℤ), F v := by
    refine sum_equiv (Equiv.addRight e) (fun v ↦ ?_) (fun _ _ ↦ rfl)
    simp only [mem_filter, mem_latticeBox, Equiv.coe_addRight, Pi.add_apply, e,
      Pi.single_apply, ite_true]
    grind
  rw [← sum_filter_add_sum_filter_not _ (fun v ↦ v μ = (k : ℤ)),
    ← sum_filter_add_sum_filter_not (latticeBox d k) (fun v ↦ v μ = -(k : ℤ)) F,
    cancel, add_sub_add_right_eq_sub]

variable {E : Type*}

section Module

variable [AddCommGroup E] [Module ℝ E]

/-- The mean over translates in an integer box (Supplement `eq:split-means`). -/
noncomputable def boxMean (k : ℕ) (X : (Fin d → ℤ) → E) (p : Fin d → ℤ) : E :=
  (((2 * k + 1 : ℕ) : ℝ) ^ d)⁻¹ • ∑ v ∈ latticeBox d k, X (p + v)

/-- The box mean fixes constants (Supplement `eq:split-means`). -/
@[simp]
theorem boxMean_const (k : ℕ) (c : E) (p : Fin d → ℤ) :
    boxMean k (fun _ ↦ c) p = c := by
  rw [boxMean, sum_const, card_latticeBox, ← Nat.cast_smul_eq_nsmul ℝ, Nat.cast_pow,
    inv_smul_smul₀ (by positivity)]

/-- The box mean preserves addition of a constant (Supplement `eq:split-means`). -/
theorem boxMean_add_const (k : ℕ) (X : (Fin d → ℤ) → E) (c : E) (p : Fin d → ℤ) :
    boxMean k (fun q ↦ X q + c) p = boxMean k X p + c := by
  calc
    _ = boxMean k X p + boxMean k (fun _ ↦ c) p := by
      simp only [boxMean, sum_add_distrib, smul_add]
    _ = _ := by rw [boxMean_const]

/-- The box mean commutes with translations (Supplement `eq:split-means`). -/
theorem boxMean_comp_add (k : ℕ) (X : (Fin d → ℤ) → E) (v p : Fin d → ℤ) :
    boxMean k (fun q ↦ X (q + v)) p = boxMean k X (p + v) := by
  unfold boxMean
  congr 1
  exact sum_congr rfl fun w _ ↦ congrArg X (add_right_comm p w v)

/-- Differences commute with the box mean (Supplement `eq:split-means`). -/
theorem fwdDiff_boxMean (k : ℕ) (X : (Fin d → ℤ) → E) (v : Fin d → ℤ) :
    fwdDiff v (boxMean k X) = boxMean k (fwdDiff v X) := by
  funext p
  rw [fwdDiff, ← boxMean_comp_add]
  simp only [boxMean, fwdDiff, sum_sub_distrib, smul_sub]

end Module

variable [SeminormedAddCommGroup E]

section Estimates

variable [NormedSpace ℝ E] {X : (Fin d → ℤ) → E} {p : Fin d → ℤ} {ε : ℝ}

/-- A ball containing the values on the box contains the mean (Supplement `eq:split-means`). -/
theorem norm_boxMean_sub_le {c : E} (h : ∀ v ∈ latticeBox d k, ‖X (p + v) - c‖ ≤ ε) :
    ‖boxMean k X p - c‖ ≤ ε := by
  rw [boxMean, ← Nat.cast_pow]
  exact norm_inv_smul_sum_sub_le (by positivity) (card_latticeBox d k) h

/-- Approximation by the double mean in Supplement `eq:split-means`. -/
theorem norm_sub_boxMean_boxMean_le
    (h : ∀ v ∈ latticeBox d (2 * k), ‖X (p + v) - X p‖ ≤ ε) :
    ‖X p - boxMean k (boxMean k X) p‖ ≤ ε := by
  rw [norm_sub_rev]
  refine norm_boxMean_sub_le fun v hv ↦ norm_boxMean_sub_le fun w hw ↦ ?_
  simpa only [add_assoc] using h _ (add_mem_latticeBox hv hw (by omega))

/-- The opposite faces estimate in Supplement `eq:split-means`, with the exact side length. -/
theorem norm_boxMean_add_single_sub_le (μ : Fin d)
    (h : ∀ v ∈ latticeBox d (k + 1), ‖X (p + v)‖ ≤ ε) :
    ‖boxMean k X (p + Pi.single μ 1) - boxMean k X p‖ ≤ 2 / (2 * k + 1) * ε := by
  have hface (c : ℤ) (hc : c ∈ Icc (-(k : ℤ)) k) (Y : (Fin d → ℤ) → E)
      (hY : ∀ v ∈ latticeBox d k, ‖Y v‖ ≤ ε) :
      ‖∑ v ∈ latticeBox d k with v μ = c, Y v‖ ≤ (2 * (k : ℝ) + 1) ^ (d - 1) * ε := by
    refine (norm_sum_le_of_le _ (n := fun _ ↦ ε)
      (fun v hv ↦ hY v (mem_filter.mp hv).1)).trans_eq ?_
    rw [sum_const, nsmul_eq_mul, latticeBox,
      Fintype.card_filter_piFinset_const_eq_of_mem _ μ hc, Fintype.card_fin,
      card_symmetric_interval]
    push_cast
    rfl
  have he : Pi.single μ (1 : ℤ) ∈ latticeBox d 1 := by
    simp only [mem_latticeBox, Pi.single_apply]
    grind
  have htop := hface k (by simp) (fun v ↦ X (p + (v + Pi.single μ 1)))
    fun v hv ↦ h _ (add_mem_latticeBox hv he le_rfl)
  have hbot := hface (-k) (by simp) (fun v ↦ X (p + v)) fun v hv ↦
    h v (mem_latticeBox.mpr fun i ↦ by have := mem_latticeBox.mp hv i; omega)
  rw [← boxMean_comp_add k X (Pi.single μ 1) p]
  simp only [boxMean, ← smul_sub, add_assoc]
  rw [sum_latticeBox_add_single_sub k μ (fun v ↦ X (p + v)), norm_smul,
    Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ (by positivity)]
  refine (norm_sub_le _ _).trans ((add_le_add htop hbot).trans_eq ?_)
  push_cast
  have hd : (2 * (k : ℝ) + 1) ^ d =
      (2 * k + 1 : ℝ) ^ (d - 1) * (2 * k + 1 : ℝ) := by
    rw [← pow_succ, Nat.sub_add_cancel μ.pos]
  rw [hd]
  field_simp
  ring

/-- Subtract any fixed value before using the face bound (Supplement `eq:split-means`). -/
theorem norm_fwdDiff_boxMean_le (μ : Fin d) {c : E}
    (h : ∀ v ∈ latticeBox d (k + 1), ‖X (p + v) - c‖ ≤ ε) :
    ‖fwdDiff (Pi.single μ 1) (boxMean k X) p‖ ≤ 2 / (2 * k + 1) * ε := by
  have h' := norm_boxMean_add_single_sub_le (k := k) (X := fun q ↦ X q + -c) (p := p)
    (ε := ε) μ (fun v hv ↦ by simpa only [sub_eq_add_neg] using h v hv)
  simpa only [fwdDiff, boxMean_add_const, add_sub_add_right_eq_sub] using h'

/-- First difference of the double mean in Supplement `eq:split-means`. -/
theorem norm_fwdDiff_boxMean_boxMean_le (μ : Fin d)
    (h : ∀ v ∈ latticeBox d (2 * k + 1), ‖X (p + v) - X p‖ ≤ ε) :
    ‖fwdDiff (Pi.single μ 1) (boxMean k (boxMean k X)) p‖ ≤ 2 / (2 * k + 1) * ε := by
  refine norm_fwdDiff_boxMean_le μ (c := X p) fun v hv ↦ norm_boxMean_sub_le fun w hw ↦ ?_
  simpa only [add_assoc] using h _ (add_mem_latticeBox hv hw (by omega))

/-- Mixed second difference of the double mean in Supplement `eq:split-means`. -/
theorem norm_fwdDiff_fwdDiff_boxMean_boxMean_le (μ ν : Fin d)
    (h : ∀ v ∈ latticeBox d (2 * k + 2), ‖X (p + v) - X p‖ ≤ ε) :
    ‖fwdDiff (Pi.single ν 1) (fwdDiff (Pi.single μ 1) (boxMean k (boxMean k X))) p‖ ≤
      (2 / (2 * k + 1)) ^ 2 * ε := by
  rw [fwdDiff_boxMean k (boxMean k X), pow_two, mul_assoc]
  refine norm_boxMean_add_single_sub_le ν fun v hv ↦
    norm_fwdDiff_boxMean_le μ (c := X p) fun w hw ↦ ?_
  simpa only [add_assoc] using h _ (add_mem_latticeBox hv hw (by omega))

end Estimates

/-! ### The intermediate scale -/

variable {X : Type*} [PseudoMetricSpace X]

/-- Supplement `lem:two-run-one-cube` (ii), the part below the scale in `eq:split-bounds`.
A local Hölder bound up to `ρ` and a uniform bound at `ρ` suffice at all distances. -/
theorem norm_sub_le_of_holder_below_scale {g : X → E} {B a ρ β β₀ : ℝ}
    (ha : 0 < a) (hρ : 0 ≤ ρ) (hB : 0 ≤ B) (hβ : 0 ≤ β) (hle : β ≤ β₀)
    (hnear : ∀ x y, dist x y ≤ ρ → ‖g x - g y‖ ≤ B * (dist x y / a) ^ β₀)
    (hbound : ∀ x, ‖g x‖ ≤ B * (ρ / a) ^ β₀) (x y : X) :
    ‖g x - g y‖ ≤ 2 * B * (dist x y / a) ^ β * (ρ / a) ^ (β₀ - β) := by
  have hδ := sub_nonneg.mpr hle
  have split (r : ℝ) (hr : 0 ≤ r) :
      r ^ β₀ = r ^ β * r ^ (β₀ - β) := by
    rw [← Real.rpow_add_of_nonneg hr hβ hδ, add_sub_cancel]
  rcases le_total (dist x y) ρ with h | h
  · refine (hnear x y h).trans ?_
    rw [split _ (by positivity), ← mul_assoc]
    gcongr
    linarith
  · refine (norm_sub_le _ _).trans ((add_le_add (hbound x) (hbound y)).trans ?_)
    rw [← two_mul, split _ (by positivity), ← mul_assoc, ← mul_assoc]
    gcongr

/-- The powers in Supplement `eq:split-scale` and `lem:two-run-one-cube` (e) for the
exponents of `def:two-run-families`. -/
theorem Real.split_scale_exponents {β β₀ s γ : ℝ} (hβ : 0 ≤ β) (hβ1 : β ≤ 1)
    (h₀ : β₀ = (1 + β) / 2) (hs : s = β₀ / (2 * (1 + β₀)))
    (hγ : γ = β₀ * (β₀ - β) / (2 * (1 + β₀))) :
    s ≤ 1 / 4 ∧ s * (β₀ - β) = γ ∧ s * (1 - β₀) = γ ∧ γ ≤ 1 / 12 ∧
      2 / 3 ≤ 1 - s - γ ∧ 2 * γ = β₀ ^ 2 / (1 + β₀) * ((β₀ - β) / β₀) := by
  have hp : 0 < β₀ := by linarith
  have hd : 0 < 2 * (1 + β₀) := by positivity
  have hdiff : 1 - β₀ = β₀ - β := by linarith
  have hs' : s ≤ 1 / 4 := by
    rw [hs, div_le_iff₀ hd]
    linarith
  have hγ' : γ ≤ 1 / 12 := by
    rw [hγ, div_le_iff₀ hd, ← hdiff]
    nlinarith [sq_nonneg (β₀ - 1 / 2)]
  have he : s * (β₀ - β) = γ := by rw [hs, hγ, div_mul_eq_mul_div]
  refine ⟨hs', he, hdiff ▸ he, hγ', by linarith, ?_⟩
  rw [hγ]
  field_simp
