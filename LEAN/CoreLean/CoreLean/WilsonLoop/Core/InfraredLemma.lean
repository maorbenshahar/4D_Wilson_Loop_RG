import CoreLean.WilsonLoop.Core.AngularCoefficient
import CoreLean.WilsonLoop.Core.LatticeBubble

/-!
# The infrared lemma: the logarithm of a lattice bubble

Supplement `S-lem:infrared`: for a numerator `N` with quadratic part `N₂`
(`IsLatticeBubbleNumerator`), the lattice bubble
`I(ξ) = ∫_{[-π, π]^4} N(ℓ, ξ) / (s(ℓ) s(ℓ + ξ)) d⁴ℓ/(2π)⁴` is
`I(ξ) = I(0) + Σ(ξ) ln(1/|ξ|) + O(|ξ|²)` as `ξ → 0` (`S-eq:infrared-expansion`), with the
coefficient `Σ(ξ) = (2π)⁻⁴ ∫_{S³} f₂(ω, ξ) dσ(ω)` (`BubbleNumerator.logCoefficient`) of the part
`f₂` of second order in `ξ` of the homogeneous integrand `f = N₂ / (|ℓ|² |ℓ + ξ|²)`.

The proof follows the source.  By the parity, `I(ξ) - I(0) = ½ ∫ Δ²G d⁴ℓ/(2π)⁴` with the
central second difference `Δ²G(ℓ) = G(ℓ, ξ) + G(ℓ, -ξ) - 2 G(ℓ, 0)` of the integrand `G`; the
Brillouin zone is cut, for `0 < |ξ| ≤ π/16`, into three regions:

* the outer region `|ℓ| ≥ π/2`, where `G ∈ DC(0)` and `|Δ²G| ≤ C |ξ|²`;
* the inner ball `|ℓ| ≤ 2|ξ|`, where `|G(ℓ, η)| ≤ C (|ℓ|⁻² + |ℓ + η|⁻²)`;
* the annulus `2|ξ| < |ℓ| < π/2`, where `G = f + F_r` (`S-eq:annulus-split`) with
  `F_r ∈ DC(-1)`, `|Δ²f - 2f₂| ≤ C |ξ|⁴ |ℓ|⁻⁶` (`S-eq:second-difference-identity`) and
  `∫ f₂ = ln(π/(4|ξ|)) ∫_{S³} f₂(ω, ξ) dσ(ω)`.

## Main definitions

* `CoreLean.WilsonLoop.latticeBubbleRemainder N N₂ ℓ ξ`: the remainder `F_r` of
  `S-eq:annulus-split`.

## Main statements

* `latticeBubbleIntegrand_eq_integrand_add_latticeBubbleRemainder`: `S-eq:annulus-split`,
  `G = f + F_r`.
* `IsLatticeBubbleNumerator.secondDiffClass_latticeBubbleRemainder`: `F_r ∈ DC(-1)` on the inner
  region `{0 < |ℓ| ≤ π/2, |ξ| ≤ |ℓ|/2}`.
* `IsLatticeBubbleNumerator.latticeBubble_sub_latticeBubble_zero`:
  `I(ξ) - I(0) = ½ ∫ Δ²G d⁴ℓ/(2π)⁴`.
* `IsLatticeBubbleNumerator.exists_norm_setIntegral_outer_le`,
  `IsLatticeBubbleNumerator.exists_norm_setIntegral_closedBall_le`,
  `IsLatticeBubbleNumerator.exists_norm_setIntegral_annulus_sub_le`: the three regions.
* `IsLatticeBubbleNumerator.isBigO_latticeBubble_sub_log_smul_logCoefficient`:
  `S-lem:infrared`, `S-eq:infrared-expansion`.

## Implementation notes

The source works entrywise with a matrix-valued `N`; here `N` takes values in any real Banach
space.  The last assertion of the source, that a bubble with one propagator is `C^∞` in `ξ`, is
not stated here.

## References

* Supplement `S-lem:infrared` and its proof: `S-eq:bubble-integral`, `S-eq:infrared-expansion`,
  `S-eq:annulus-split`, `S-eq:f-two`, `S-eq:second-difference-identity`.
-/

open Filter Set Metric Asymptotics MeasureTheory EuclideanSpace CoreLean.MomentumSymbols
open scoped Topology Real

noncomputable section

namespace CoreLean.WilsonLoop

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {N : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) → V}
  {N₂ : BubbleNumerator (EuclideanSpace ℝ (Fin 4)) V}

/-! ### The annulus split -/

section Remainder

/-- **The remainder of the annulus split** (Supplement `S-eq:annulus-split`):
`F_r = N_r / (|ℓ|² |ℓ + ξ|²) + N [h_s(ℓ) / |ℓ + ξ|² + h_s(ℓ + ξ) / |ℓ|² + h_s(ℓ) h_s(ℓ + ξ)]`,
with `N_r = N - N₂` and `h_s = 1/s - 1/|·|²` (`invDel0Defect`), so that `G = f + F_r`. -/
def latticeBubbleRemainder (N : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) → V)
    (N₂ : BubbleNumerator (EuclideanSpace ℝ (Fin 4)) V) (ℓ ξ : EuclideanSpace ℝ (Fin 4)) : V :=
  (‖ℓ‖ ^ 2 * ‖ℓ + ξ‖ ^ 2)⁻¹ • (N ℓ ξ - N₂ ℓ ξ) +
    (invDel0Defect ℓ * (‖ℓ + ξ‖ ^ 2)⁻¹ + invDel0Defect (ℓ + ξ) * (‖ℓ‖ ^ 2)⁻¹ +
      invDel0Defect ℓ * invDel0Defect (ℓ + ξ)) • N ℓ ξ

/-- **The annulus split** (Supplement `S-eq:annulus-split`): `G = f + F_r`, because
`1/s = 1/|·|² + h_s`.  It holds at every `(ℓ, ξ)`. -/
theorem latticeBubbleIntegrand_eq_integrand_add_latticeBubbleRemainder
    (N : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) → V)
    (N₂ : BubbleNumerator (EuclideanSpace ℝ (Fin 4)) V) (ℓ ξ : EuclideanSpace ℝ (Fin 4)) :
    latticeBubbleIntegrand N ℓ ξ = N₂.integrand ℓ ξ + latticeBubbleRemainder N N₂ ℓ ξ := by
  rw [latticeBubbleIntegrand, BubbleNumerator.integrand, latticeBubbleRemainder, mul_inv,
    mul_inv, inv_Del0_eq ℓ, inv_Del0_eq (ℓ + ξ)]
  module

/-- **`F_r ∈ DC(-1)`** on the inner region `{0 < |ℓ| ≤ π/2, |ξ| ≤ |ℓ|/2}` (Supplement, proof
of `S-lem:infrared`, the annulus): `N_r ∈ DC(3)` and `1/|ℓ|², 1/|ℓ + ξ|² ∈ DC(-2)`, while
`N ∈ DC(2)` and `h_s(ℓ), h_s(ℓ + ξ) ∈ DC(0)`, and `DC(0) ⊂ DC(-1)` on the bounded region. -/
theorem IsLatticeBubbleNumerator.secondDiffClass_latticeBubbleRemainder
    (hN : IsLatticeBubbleNumerator N N₂) :
    SecondDiffClass (-1)
      {p : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) |
        0 < ‖p.1‖ ∧ ‖p.1‖ ≤ π / 2 ∧ ‖p.2‖ ≤ ‖p.1‖ / 2}
      (latticeBubbleRemainder N N₂) := by
  set S := {p : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) |
    0 < ‖p.1‖ ∧ ‖p.1‖ ≤ π / 2 ∧ ‖p.2‖ ≤ ‖p.1‖ / 2}
  have hS : IsSecondDiffRegion S := isSecondDiffRegion_inner _
  have hR : ∀ ⦃ℓ ξ : EuclideanSpace ℝ (Fin 4)⦄, (ℓ, ξ) ∈ S → ‖ℓ‖ ≤ π / 2 := fun _ _ h ↦ h.2.1
  have hπ : π / 2 ≤ 8 * π / 9 := by linarith [Real.pi_pos]
  -- the factors
  have ha := (secondDiffClassWith_inv_norm_sq (X := EuclideanSpace ℝ (Fin 4)) hS).secondDiffClass
  have hb := (secondDiffClassWith_inv_norm_add_sq hS fun _ h ↦ h.2.2).secondDiffClass
  have hk := secondDiffClass_invDel0Defect_add hπ
  obtain ⟨Ck, hk'⟩ := hk
  have hh : SecondDiffClass 0 S fun ℓ (_ : EuclideanSpace ℝ (Fin 4)) ↦ invDel0Defect ℓ :=
    (secondDiffClassWith_const_step hS (C := Ck) (m := 0) fun ℓ ξ h ↦ by
      simpa using hk'.norm_zero_step_le hS h).secondDiffClass
  -- the first term, in `DC(-2 - 2 + 3)`
  have h₁ := (ha.mul hS hb).smul hS (hN.secondDiffClass_sub (π / 2))
  rw [show (-2 : ℤ) + -2 + 3 = -1 by norm_num] at h₁
  -- the second term, in `DC(0 - 2 + 2)`
  have h₂ := (((hh.mul hS hb).add (hk'.secondDiffClass.mul hS ha)).add
    ((hh.mul hS hk'.secondDiffClass).of_le_of_norm_le hS (by norm_num : (-2 : ℤ) ≤ 0 + 0)
      hR)).smul hS (hN.secondDiffClass (π / 2))
  rw [show (0 : ℤ) + -2 + 2 = 0 by norm_num] at h₂
  refine (h₁.add (h₂.of_le_of_norm_le hS (by norm_num : (-1 : ℤ) ≤ 0) hR)).congr hS
    fun ℓ ξ _ ↦ ?_
  rw [latticeBubbleRemainder, mul_inv]

end Remainder

/-! ### The parity -/

/-- **The parity of the bubble** (Supplement, proof of `S-lem:infrared`): since `I(-ξ) = I(ξ)`,
`I(ξ) - I(0) = ½ ∫ Δ²G d⁴ℓ/(2π)⁴`, with `Δ²G(ℓ) = G(ℓ, ξ) + G(ℓ, -ξ) - 2 G(ℓ, 0)`, for
`|ξ| ≤ π/3` (where the integrands are integrable). -/
theorem IsLatticeBubbleNumerator.latticeBubble_sub_latticeBubble_zero
    (hN : IsLatticeBubbleNumerator N N₂) {ξ : EuclideanSpace ℝ (Fin 4)} (hξ : ‖ξ‖ ≤ π / 3) :
    latticeBubble N ξ - latticeBubble N 0 = (2 * (2 * π) ^ 4)⁻¹ •
      ∫ ℓ in cube (Fin 4) π, secondCentralDiff ξ (latticeBubbleIntegrand N ℓ) 0 := by
  have hp := hN.integrableOn_cube_latticeBubbleIntegrand hξ
  have hm := hN.integrableOn_cube_latticeBubbleIntegrand (η := -ξ) (by rwa [norm_neg])
  have h₀ := hN.integrableOn_cube_latticeBubbleIntegrand (η := 0) (by
    rw [norm_zero]; positivity)
  have hA : ∫ ℓ in cube (Fin 4) π, latticeBubbleIntegrand N ℓ (-ξ) =
      ∫ ℓ in cube (Fin 4) π, latticeBubbleIntegrand N ℓ ξ := by
    have h := (latticeBubble_neg hN.apply_neg_neg ξ).symm
    rw [latticeBubble_eq, latticeBubble_eq] at h
    exact smul_right_injective V (inv_ne_zero (by positivity)) h.symm
  simp only [secondCentralDiff_apply, zero_add, zero_sub, two_nsmul]
  rw [integral_sub (f := fun ℓ ↦ latticeBubbleIntegrand N ℓ ξ + latticeBubbleIntegrand N ℓ (-ξ))
    (g := fun ℓ ↦ latticeBubbleIntegrand N ℓ 0 + latticeBubbleIntegrand N ℓ 0) (hp.add hm)
    (h₀.add h₀), integral_add hp hm, integral_add h₀ h₀, hA,
    latticeBubble_eq, latticeBubble_eq, ← smul_sub,
    show ∀ a b : V, a + a - (b + b) = (2 : ℝ) • (a - b) from fun a b ↦ by module, smul_smul]
  congr 1
  field_simp

/-- **`Δ²G` is integrable on the Brillouin zone** for `|ξ| ≤ π/3`. -/
theorem IsLatticeBubbleNumerator.integrableOn_cube_secondCentralDiff
    (hN : IsLatticeBubbleNumerator N N₂) {ξ : EuclideanSpace ℝ (Fin 4)} (hξ : ‖ξ‖ ≤ π / 3) :
    IntegrableOn (fun ℓ ↦ secondCentralDiff ξ (latticeBubbleIntegrand N ℓ) 0)
      (cube (Fin 4) π) := by
  have h₀ := hN.integrableOn_cube_latticeBubbleIntegrand (η := 0) (by
    rw [norm_zero]; positivity)
  simp only [secondCentralDiff_apply, zero_add, zero_sub, two_nsmul]
  exact ((hN.integrableOn_cube_latticeBubbleIntegrand hξ).add
    (hN.integrableOn_cube_latticeBubbleIntegrand (η := -ξ) (by rwa [norm_neg]))).sub (h₀.add h₀)

/-! ### The three regions -/

/-- **The outer region** (Supplement, proof of `S-lem:infrared`): on `|ℓ| ≥ π/2` in the
Brillouin zone, `s(ℓ)` and `s(ℓ + ξ)` are bounded below for `|ξ| ≤ π/16`, so that `G ∈ DC(0)`
(`SecondDiffClass.of_isCompact`), `|Δ²G| ≤ C |ξ|²`, and the region contributes `O(|ξ|²)`. -/
theorem IsLatticeBubbleNumerator.exists_norm_setIntegral_outer_le
    (hN : IsLatticeBubbleNumerator N N₂) :
    ∃ C, ∀ ξ : EuclideanSpace ℝ (Fin 4), ‖ξ‖ ≤ π / 16 →
      ‖∫ ℓ in cube (Fin 4) π ∩ {ℓ | π / 2 ≤ ‖ℓ‖},
        secondCentralDiff ξ (latticeBubbleIntegrand N ℓ) 0‖ ≤ C * ‖ξ‖ ^ 2 := by
  sorry

/-- **The inner ball** (Supplement, proof of `S-lem:infrared`): on `|ℓ| ≤ 2|ξ|`,
`|G(ℓ, η)| ≤ C (|ℓ|⁻² + |ℓ + η|⁻²)` for `η ∈ {ξ, -ξ, 0}`
(`IsLatticeBubbleNumerator.exists_norm_latticeBubbleIntegrand_le`), and
`∫_{|ℓ| < r} |ℓ|⁻² d⁴ℓ = π² r²`, so that the region contributes `O(|ξ|²)`. -/
theorem IsLatticeBubbleNumerator.exists_norm_setIntegral_closedBall_le
    (hN : IsLatticeBubbleNumerator N N₂) :
    ∃ C, ∀ ξ : EuclideanSpace ℝ (Fin 4), ‖ξ‖ ≤ π / 16 →
      ‖∫ ℓ in closedBall 0 (2 * ‖ξ‖),
        secondCentralDiff ξ (latticeBubbleIntegrand N ℓ) 0‖ ≤ C * ‖ξ‖ ^ 2 := by
  sorry

/-- **The annulus** (Supplement, proof of `S-lem:infrared`): on `2|ξ| < |ℓ| < π/2`,
`G = f + F_r` (`S-eq:annulus-split`) with `F_r ∈ DC(-1)`, `|Δ²f - 2f₂| ≤ C |ξ|⁴ |ℓ|⁻⁶`
(`S-eq:second-difference-identity`), and
`∫_{2|ξ| < |ℓ| < π/2} f₂ d⁴ℓ = ln(π/(4|ξ|)) ∫_{S³} f₂(ω, ξ) dσ(ω)`, so that the annulus
contributes `2 ln(π/(4|ξ|)) ∫_{S³} f₂(ω, ξ) dσ(ω) + O(|ξ|²)` to `∫ Δ²G`. -/
theorem IsLatticeBubbleNumerator.exists_norm_setIntegral_annulus_sub_le
    (hN : IsLatticeBubbleNumerator N N₂) :
    ∃ C, ∀ ξ : EuclideanSpace ℝ (Fin 4), 0 < ‖ξ‖ → ‖ξ‖ ≤ π / 16 →
      ‖(∫ ℓ in norm ⁻¹' Ioo (2 * ‖ξ‖) (π / 2),
          secondCentralDiff ξ (latticeBubbleIntegrand N ℓ) 0) -
        (2 * Real.log (π / (4 * ‖ξ‖))) •
          ∫ ω, N₂.quadraticPart ω ξ ∂(volume : Measure (EuclideanSpace ℝ (Fin 4))).toSphere‖ ≤
        C * ‖ξ‖ ^ 2 := by
  sorry

/-! ### The infrared lemma -/

/-- The Brillouin zone cut into the outer region `|ℓ| ≥ π/2`, the inner ball `|ℓ| ≤ r` and the
annulus `r < |ℓ| < π/2`, for `0 < r < π/2`. -/
theorem setIntegral_cube_eq_add_add {f : EuclideanSpace ℝ (Fin 4) → V}
    (hf : IntegrableOn f (cube (Fin 4) π)) {r : ℝ} (hr : r < π / 2) :
    ∫ ℓ in cube (Fin 4) π, f ℓ = (∫ ℓ in cube (Fin 4) π ∩ {ℓ | π / 2 ≤ ‖ℓ‖}, f ℓ) +
      ((∫ ℓ in closedBall 0 r, f ℓ) + ∫ ℓ in norm ⁻¹' Ioo r (π / 2), f ℓ) := by
  have hball : ∀ ℓ : EuclideanSpace ℝ (Fin 4), ‖ℓ‖ < π / 2 → ℓ ∈ cube (Fin 4) π :=
    fun ℓ h μ ↦ (PiLp.norm_apply_le ℓ μ).trans (by linarith [Real.pi_pos])
  have hcube : cube (Fin 4) π = (cube (Fin 4) π ∩ {ℓ | π / 2 ≤ ‖ℓ‖}) ∪
      (closedBall 0 r ∪ norm ⁻¹' Ioo r (π / 2)) := by
    ext ℓ
    simp only [mem_union, mem_inter_iff, mem_ofPred_eq, mem_closedBall_zero_iff, mem_preimage,
      mem_Ioo]
    constructor
    · intro h
      by_cases h₁ : π / 2 ≤ ‖ℓ‖
      · exact .inl ⟨h, h₁⟩
      · by_cases h₂ : ‖ℓ‖ ≤ r
        · exact .inr (.inl h₂)
        · exact .inr (.inr ⟨not_le.1 h₂, not_le.1 h₁⟩)
    · rintro (h | h | h)
      · exact h.1
      · exact hball ℓ (by linarith)
      · exact hball ℓ h.2
  have hdisj₁ : Disjoint (cube (Fin 4) π ∩ {ℓ | π / 2 ≤ ‖ℓ‖})
      (closedBall 0 r ∪ norm ⁻¹' Ioo r (π / 2)) := by
    refine Set.disjoint_left.2 fun ℓ h₁ h₂ ↦ ?_
    rcases h₂ with h₂ | h₂
    · have h₃ : π / 2 ≤ ‖ℓ‖ := h₁.2
      rw [mem_closedBall_zero_iff] at h₂
      linarith
    · exact (not_le.2 h₂.2) h₁.2
  have hdisj₂ : Disjoint (closedBall (0 : EuclideanSpace ℝ (Fin 4)) r) (norm ⁻¹' Ioo r (π / 2)) :=
    Set.disjoint_left.2 fun ℓ h₁ h₂ ↦ (not_le.2 h₂.1) (mem_closedBall_zero_iff.1 h₁)
  have hm : MeasurableSet (norm ⁻¹' Ioo r (π / 2) : Set (EuclideanSpace ℝ (Fin 4))) :=
    measurableSet_Ioo.preimage measurable_norm
  have hf' := hcube ▸ hf
  conv_lhs => rw [hcube]
  rw [setIntegral_union hdisj₁ (measurableSet_closedBall.union hm) (hf'.mono_set subset_union_left)
      (hf'.mono_set subset_union_right),
    setIntegral_union hdisj₂ hm (hf'.mono_set (subset_union_left.trans subset_union_right))
      (hf'.mono_set (subset_union_right.trans subset_union_right))]

/-- **The infrared lemma** (Supplement `S-lem:infrared`, `S-eq:infrared-expansion`): for a
numerator `N` with quadratic part `N₂` (`IsLatticeBubbleNumerator`), the lattice bubble is
`I(ξ) = I(0) + Σ(ξ) ln(1/|ξ|) + O(|ξ|²)` as `ξ → 0`, with the coefficient
`Σ(ξ) = (2π)⁻⁴ ∫_{S³} f₂(ω, ξ) dσ(ω)` of `N₂` (`BubbleNumerator.logCoefficient`).  The proof is
the source's: the parity (`IsLatticeBubbleNumerator.latticeBubble_sub_latticeBubble_zero`) and
the three regions.  The last assertion of the source, that a bubble with one propagator is `C^∞`
in `ξ`, is not stated here. -/
theorem IsLatticeBubbleNumerator.isBigO_latticeBubble_sub_log_smul_logCoefficient
    [CompleteSpace V] (hN : IsLatticeBubbleNumerator N N₂) :
    (fun ξ ↦ latticeBubble N ξ - latticeBubble N 0 - Real.log (1 / ‖ξ‖) • N₂.logCoefficient ξ)
      =O[𝓝 0] fun ξ ↦ ‖ξ‖ ^ 2 := by
  obtain ⟨C₁, hC₁⟩ := hN.exists_norm_setIntegral_outer_le
  obtain ⟨C₂, hC₂⟩ := hN.exists_norm_setIntegral_closedBall_le
  obtain ⟨C₃, hC₃⟩ := hN.exists_norm_setIntegral_annulus_sub_le
  set K := ((2 * π) ^ 4)⁻¹ * ((volume : Measure (EuclideanSpace ℝ (Fin 4))).toSphere.real univ *
    (5 * ‖N₂.n₀‖ + 2 * ‖N₂.n₁‖ + ‖N₂.n₂‖))
  have hπ := Real.pi_pos
  refine IsBigO.of_bound ((2 * (2 * π) ^ 4)⁻¹ * (C₁ + (C₂ + C₃)) + |Real.log (π / 4)| * K) ?_
  filter_upwards [closedBall_mem_nhds (0 : EuclideanSpace ℝ (Fin 4)) (by positivity : 0 < π / 16)]
    with ξ hξ
  rw [mem_closedBall_zero_iff] at hξ
  rcases (norm_nonneg ξ).eq_or_lt with h0 | hpos
  · obtain rfl : ξ = 0 := norm_eq_zero.1 h0.symm
    simp
  -- the parity and the three regions
  have hlog : Real.log (1 / ‖ξ‖) = Real.log (π / (4 * ‖ξ‖)) - Real.log (π / 4) := by
    rw [show π / (4 * ‖ξ‖) = π / 4 * (1 / ‖ξ‖) by field_simp, Real.log_mul (by positivity)
      (by positivity)]
    ring
  set S := ∫ ω, N₂.quadraticPart ω ξ ∂(volume : Measure (EuclideanSpace ℝ (Fin 4))).toSphere
  set L := Real.log (π / (4 * ‖ξ‖))
  have hI := hN.latticeBubble_sub_latticeBubble_zero (ξ := ξ) (by linarith)
  have hint := hN.integrableOn_cube_secondCentralDiff (ξ := ξ) (by linarith)
  rw [setIntegral_cube_eq_add_add hint (r := 2 * ‖ξ‖) (by linarith)] at hI
  -- the coefficient of the logarithm
  have hSig : N₂.logCoefficient ξ = ((2 * π) ^ 4)⁻¹ • S := by
    rw [BubbleNumerator.logCoefficient, finrank_euclideanSpace, Fintype.card_fin]
  have hkey : latticeBubble N ξ - latticeBubble N 0 - Real.log (1 / ‖ξ‖) • N₂.logCoefficient ξ =
      (2 * (2 * π) ^ 4)⁻¹ •
        ((∫ ℓ in cube (Fin 4) π ∩ {ℓ | π / 2 ≤ ‖ℓ‖},
            secondCentralDiff ξ (latticeBubbleIntegrand N ℓ) 0) +
          ((∫ ℓ in closedBall 0 (2 * ‖ξ‖), secondCentralDiff ξ (latticeBubbleIntegrand N ℓ) 0) +
            ((∫ ℓ in norm ⁻¹' Ioo (2 * ‖ξ‖) (π / 2),
              secondCentralDiff ξ (latticeBubbleIntegrand N ℓ) 0) - (2 * L) • S))) +
        Real.log (π / 4) • N₂.logCoefficient ξ := by
    rw [hI, hlog, hSig]
    module
  rw [hkey, Real.norm_of_nonneg (by positivity)]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (by positivity), Real.norm_eq_abs]
  have hSig' := N₂.norm_logCoefficient_le ξ
  rw [finrank_euclideanSpace, Fintype.card_fin] at hSig'
  have hregions := (norm_add_le _ _).trans (add_le_add (hC₁ ξ (by linarith))
    ((norm_add_le _ _).trans (add_le_add (hC₂ ξ (by linarith)) (hC₃ ξ hpos (by linarith)))))
  calc (2 * (2 * π) ^ 4)⁻¹ * ‖_‖ + |Real.log (π / 4)| * ‖N₂.logCoefficient ξ‖
      ≤ (2 * (2 * π) ^ 4)⁻¹ * (C₁ * ‖ξ‖ ^ 2 + (C₂ * ‖ξ‖ ^ 2 + C₃ * ‖ξ‖ ^ 2)) +
          |Real.log (π / 4)| * (K * ‖ξ‖ ^ 2) := by
        exact add_le_add (mul_le_mul_of_nonneg_left hregions (by positivity))
          (mul_le_mul_of_nonneg_left (hSig'.trans_eq (by simp only [K]; ring)) (abs_nonneg _))
    _ = _ := by ring

end CoreLean.WilsonLoop
