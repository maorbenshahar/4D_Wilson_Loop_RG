import CoreLean.WilsonLoop.Core.InfiniteVolume
import CoreLean.WilsonLoop.Core.OneLoopLipschitz

/-!
# Sums of one-loop integrands

The integrands of the one-loop integrals of the Balaban supplement are sums of products of
singular and regular factors, each term with its own degrees `a` at `q` and `b` at `q + p`
(`S-prop:current-terms`, step (d): "every integrand has degrees `(a, b)` at `(q, q + p)` with
`a + b ≤ 2`"; `S-lem:one-loop-lipschitz`: "for a sum of `n` such functions, with `(a, b)` varying,
the bounds hold with `n C_I` in place of `C_I`").  This file names the class of such sums and
gives it the bounds of `S-lem:one-loop-lipschitz` and the hypotheses of `S-lem:infinite-volume`.

## Main definitions

* `CoreLean.WilsonLoop.IsOneLoopIntegrandSum D M f`: `f` is a finite sum of one-loop integrands
  (`IsOneLoopIntegrand`) of degrees `a, b ≥ 0` with `a + b ≤ D`, whose constants add up to at
  most `M`.

## Main statements

For `h : IsOneLoopIntegrandSum D M f`:

* `IsOneLoopIntegrandSum.add`, `.mono`, `.mono_degree`, `.of_isOneLoopIntegrand`: the class is
  closed under sums, and monotone in the constant and the degree.
* `IsOneLoopIntegrandSum.norm_integral_le`, `.norm_integral_sub_integral_le`: **the bounds of
  `S-lem:one-loop-lipschitz` for a sum**, `|I(p)| ≤ C_I M` for all `p` and
  `|I(p) - I(0)| ≤ C_I M |p|` for `|p| ≤ π`, when `D ≤ d - 2`; and the same for the normalised
  integrals `∫ f(q, p) dq / (2π)^d` (`norm_infiniteVolumeIntegral_le`,
  `norm_infiniteVolumeIntegral_sub_le`).
* `IsOneLoopIntegrandSum.norm_le_add`: `|f(q, p)| ≤ R^D M (d(q)^{-D} + d(q + p)^{-D})`,
  `R = π √d`.
* `IsOneLoopIntegrandSum.isInfiniteVolumeIntegrand`: a sum which is jointly continuous off its
  singular points is an integrand of `S-lem:infinite-volume` with the singular points `{0, -p}` and
  the degree `D`.

## Implementation notes

* The class is an inductive predicate: the sums built from `0` by adding one integrand at a time.
  The constant of the empty sum may be any `M ≥ 0`, so that the class is monotone in `M`
  (`mono`).
* The joint continuity which `S-lem:infinite-volume` asks is a hypothesis on the sum, not on its
  terms: the bounds of `S-lem:one-loop-lipschitz` do not use it.

## References

* Balaban supplement, `lem:one-loop-lipschitz`, `lem:infinite-volume`, `prop:current-terms`
  (step (d) of its proof).
-/

open Set MeasureTheory EuclideanSpace Function
open scoped Real

noncomputable section

namespace CoreLean.WilsonLoop

variable {ι : Type*} [Fintype ι] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **A sum of one-loop integrands of total degree at most `D`** (Balaban supplement,
`lem:one-loop-lipschitz`, "a sum of `n` such functions, with `(a, b)` varying", and
`prop:current-terms`, step (d)): `f = Σ_i f_i` with `f_i` a one-loop integrand of the degrees
`a_i, b_i ≥ 0`, `a_i + b_i ≤ D`, and the constant `M_i` (`IsOneLoopIntegrand`), where
`Σ_i M_i ≤ M`. -/
inductive IsOneLoopIntegrandSum (D : ℝ) :
    ℝ → (EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → F) → Prop
  /-- The empty sum, with any constant `M ≥ 0`. -/
  | zero {M : ℝ} (hM : 0 ≤ M) : IsOneLoopIntegrandSum D M 0
  /-- Adding one integrand of the degrees `a, b ≥ 0` with `a + b ≤ D` and the constant `M'`. -/
  | add_integrand {M a b M' : ℝ} {f g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → F}
      (hf : IsOneLoopIntegrandSum D M f) (hg : IsOneLoopIntegrand a b M' g) (ha : 0 ≤ a)
      (hb : 0 ≤ b) (hab : a + b ≤ D) : IsOneLoopIntegrandSum D (M + M') (f + g)

namespace IsOneLoopIntegrandSum

variable {D M M' : ℝ} {f g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → F}

/-- A one-loop integrand of the degrees `a, b ≥ 0` with `a + b ≤ D` is a sum of one term. -/
theorem of_isOneLoopIntegrand {a b : ℝ} (h : IsOneLoopIntegrand a b M f) (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hab : a + b ≤ D) : IsOneLoopIntegrandSum D M f := by
  simpa using (zero le_rfl).add_integrand h ha hb hab

/-- The constant of a sum is nonnegative. -/
theorem nonneg [Nonempty ι] (h : IsOneLoopIntegrandSum D M f) : 0 ≤ M := by
  induction h with
  | zero hM => exact hM
  | add_integrand _ hg _ _ _ ih => exact add_nonneg ih hg.nonneg

/-- **A sum is a sum of every larger constant.** -/
theorem mono (h : IsOneLoopIntegrandSum D M f) (hM : M ≤ M') : IsOneLoopIntegrandSum D M' f := by
  induction h generalizing M' with
  | zero hM₀ => exact zero (hM₀.trans hM)
  | @add_integrand M a b M'' f g _ hg ha hb hab ih =>
    simpa using (ih (M' := M' - M'') (by linarith)).add_integrand hg ha hb hab

/-- **A sum of total degree `D` has every larger total degree.** -/
theorem mono_degree {D' : ℝ} (h : IsOneLoopIntegrandSum D M f) (hD : D ≤ D') :
    IsOneLoopIntegrandSum D' M f := by
  induction h with
  | zero hM => exact zero hM
  | add_integrand _ hg ha hb hab ih => exact ih.add_integrand hg ha hb (hab.trans hD)

/-- **The sum of two sums**, with the sum of the constants. -/
theorem add (hf : IsOneLoopIntegrandSum D M f) (hg : IsOneLoopIntegrandSum D M' g) :
    IsOneLoopIntegrandSum D (M + M') (f + g) := by
  induction hg with
  | zero hM => simpa using hf.mono (le_add_of_nonneg_right hM)
  | @add_integrand M' a b M'' g g' _ hg' ha hb hab ih =>
    simpa only [add_assoc] using ih.add_integrand hg' ha hb hab

/-- **A sum is integrable on the Brillouin zone** when `D < d`
(`IsOneLoopIntegrand.integrableOn`). -/
theorem integrableOn (h : IsOneLoopIntegrandSum D M f) (hD : D < Fintype.card ι)
    (p : EuclideanSpace ℝ ι) : IntegrableOn (fun q ↦ f q p) (cube ι π) := by
  induction h with
  | zero _ => exact integrableOn_zero
  | add_integrand _ hg ha hb hab ih => exact ih.add (hg.integrableOn ha hb (hab.trans_lt hD) p)

/-- **`S-lem:one-loop-lipschitz` for a sum, the uniform bound**: for a sum of one-loop integrands
of total degree at most `D ≤ d - 2` with the constant `M`, `|I(p)| ≤ C_I M` for all `p`
(`IsOneLoopIntegrand.norm_integral_le`). -/
theorem norm_integral_le (h : IsOneLoopIntegrandSum D M f) (hD : D ≤ Fintype.card ι - 2)
    (p : EuclideanSpace ℝ ι) : ‖∫ q in cube ι π, f q p‖ ≤ oneLoopConst ι * M := by
  induction h with
  | zero hM => simpa using mul_nonneg oneLoopConst_nonneg hM
  | add_integrand hf hg ha hb hab ih =>
    have hD' : _ < (Fintype.card ι : ℝ) := hD.trans_lt (by linarith)
    simp only [Pi.add_apply]
    rw [integral_add (hf.integrableOn hD' p) (hg.integrableOn ha hb (hab.trans_lt hD') p),
      mul_add]
    exact (norm_add_le _ _).trans (add_le_add ih (hg.norm_integral_le ha hb (hab.trans hD) p))

/-- **`S-lem:one-loop-lipschitz` for a sum, the Lipschitz bound**: for a sum of one-loop
integrands of total degree at most `D ≤ d - 2` with the constant `M`,
`|I(p) - I(0)| ≤ C_I M |p|` for `|p| ≤ π` (`IsOneLoopIntegrand.norm_integral_sub_integral_le`). -/
theorem norm_integral_sub_integral_le (h : IsOneLoopIntegrandSum D M f)
    (hD : D ≤ Fintype.card ι - 2) {p : EuclideanSpace ℝ ι} (hp : ‖p‖ ≤ π) :
    ‖(∫ q in cube ι π, f q p) - ∫ q in cube ι π, f q 0‖ ≤ oneLoopConst ι * M * ‖p‖ := by
  induction h with
  | zero hM => simpa using mul_nonneg (mul_nonneg oneLoopConst_nonneg hM) (norm_nonneg p)
  | add_integrand hf hg ha hb hab ih =>
    have hD' : _ < (Fintype.card ι : ℝ) := hD.trans_lt (by linarith)
    simp only [Pi.add_apply]
    rw [integral_add (hf.integrableOn hD' p) (hg.integrableOn ha hb (hab.trans_lt hD') p),
      integral_add (hf.integrableOn hD' 0) (hg.integrableOn ha hb (hab.trans_lt hD') 0),
      add_sub_add_comm, mul_add, add_mul]
    exact (norm_add_le _ _).trans
      (add_le_add ih (hg.norm_integral_sub_integral_le ha hb (hab.trans hD) hp))

/-- **The uniform bound for the normalised integral**:
`|∫ f(q, p) dq / (2π)^d| ≤ (2π)^{-d} C_I M` (`norm_integral_le`). -/
theorem norm_infiniteVolumeIntegral_le (h : IsOneLoopIntegrandSum D M f)
    (hD : D ≤ Fintype.card ι - 2) (p : EuclideanSpace ℝ ι) :
    ‖infiniteVolumeIntegral f p‖ ≤ ((2 * π) ^ Fintype.card ι)⁻¹ * (oneLoopConst ι * M) := by
  rw [infiniteVolumeIntegral, norm_smul, Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left (h.norm_integral_le hD p) (by positivity)

/-- **The Lipschitz bound for the normalised integral**:
`|I(p) - I(0)| ≤ (2π)^{-d} C_I M |p|` for `|p| ≤ π`, with `I(p) = ∫ f(q, p) dq / (2π)^d`
(`norm_integral_sub_integral_le`). -/
theorem norm_infiniteVolumeIntegral_sub_le (h : IsOneLoopIntegrandSum D M f)
    (hD : D ≤ Fintype.card ι - 2) {p : EuclideanSpace ℝ ι} (hp : ‖p‖ ≤ π) :
    ‖infiniteVolumeIntegral f p - infiniteVolumeIntegral f 0‖ ≤
      ((2 * π) ^ Fintype.card ι)⁻¹ * (oneLoopConst ι * M * ‖p‖) := by
  rw [infiniteVolumeIntegral, infiniteVolumeIntegral, ← smul_sub, norm_smul,
    Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left (h.norm_integral_sub_integral_le hD hp) (by positivity)

/-- **`|f(q, p)| ≤ R^D M (d(q)^{-D} + d(q + p)^{-D})`**, `R = π √d`: every term has the singular
points `q ≡ 0` and `q ≡ -p`, of the degree `a + b ≤ D` each (`IsOneLoopIntegrand.norm_le_add`),
raised to `D` (`rpow_neg_momentumDist_le_mul_rpow_neg`). -/
theorem norm_le_add (h : IsOneLoopIntegrandSum D M f) {q p : EuclideanSpace ℝ ι}
    (hq : q ∈ cube ι π) (hq₀ : 0 < momentumDist q) (hqp : 0 < momentumDist (q + p)) :
    ‖f q p‖ ≤ (π * √(Fintype.card ι)) ^ D * M *
      (momentumDist q ^ (-D) + momentumDist (q + p) ^ (-D)) := by
  have := nonempty_of_momentumDist_pos hq₀
  set R := π * √(Fintype.card ι)
  have hR : 1 ≤ R := by
    have : (1 : ℝ) ≤ √(Fintype.card ι) :=
      Real.one_le_sqrt.2 (by exact_mod_cast Fintype.card_pos)
    nlinarith [Real.two_le_pi]
  -- a singularity of degree `s ∈ [0, D]` is at most `R^D` times one of degree `D`
  have hraise {x : EuclideanSpace ℝ ι} (hx : 0 < momentumDist x) {s : ℝ} (hs : 0 ≤ s)
      (hsD : s ≤ D) : momentumDist x ^ (-s) ≤ R ^ D * momentumDist x ^ (-D) :=
    (rpow_neg_momentumDist_le_mul_rpow_neg hx hsD).trans (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le hR (by linarith)) (Real.rpow_nonneg hx.le _))
  induction h with
  | zero hM =>
    simp only [Pi.zero_apply, norm_zero]
    have := Real.rpow_nonneg (zero_le_one.trans hR) D
    positivity
  | @add_integrand M a b M' f g hf hg ha hb hab ih =>
    have hab₀ : 0 ≤ a + b := add_nonneg ha hb
    have hg' := hg.norm_le_add ha hb hq hq₀ hqp
    have h₁ := hraise hq₀ hab₀ hab
    have h₂ := hraise hqp hab₀ hab
    calc ‖(f + g) q p‖ ≤ ‖f q p‖ + ‖g q p‖ := norm_add_le _ _
      _ ≤ R ^ D * M * (momentumDist q ^ (-D) + momentumDist (q + p) ^ (-D)) +
          M' * (R ^ D * momentumDist q ^ (-D) + R ^ D * momentumDist (q + p) ^ (-D)) :=
        add_le_add ih (hg'.trans (mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) hg.nonneg))
      _ = R ^ D * (M + M') * (momentumDist q ^ (-D) + momentumDist (q + p) ^ (-D)) := by ring

/-- **A sum of one-loop integrands which is jointly continuous off its singular points is an
integrand of `S-lem:infinite-volume`**, with the singular points `{0, -p}` and the degree `D ≥ 0`
(`norm_le_add`, `IsInfiniteVolumeIntegrand.of_pair`).  The joint continuity is the hypothesis of
`lem:infinite-volume` which the bounds of `lem:one-loop-lipschitz` do not contain ("the symbols to
which the lemma is applied are products of the singular and the regular factors, which are
jointly continuous away from the singular points"). -/
theorem isInfiniteVolumeIntegrand (h : IsOneLoopIntegrandSum D M f)
    (hc : ContinuousOn (uncurry f)
      {x | 0 < momentumDist x.1 ∧ 0 < momentumDist (x.1 + x.2) ∧ 0 < momentumDist x.2}) :
    IsInfiniteVolumeIntegrand {0, 1} D f :=
  .of_pair hc fun _ _ _ ↦ ⟨_, fun _ _ _ hq hq₀ hqp ↦ h.norm_le_add hq hq₀ hqp⟩

end IsOneLoopIntegrandSum

end CoreLean.WilsonLoop
