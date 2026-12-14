import CoreLean.WilsonLoop.Core.AngularCoefficient
import CoreLean.WilsonLoop.Core.BarePolarisation
import CoreLean.WilsonLoop.Core.SecondDiffClass
import CoreLean.WilsonLoop.Core.UniformInfiniteVolumeIntegrand
import CoreLean.WilsonLoop.ForMathlib.Analysis.CStarAlgebra.Matrix.Curl

/-!
# The bare polarisation from the bubbles of the Feynman gauge

Supplement `S-prop:bare-polarisation`, Step 5: `Ψ̃_0(ξ) = c ln(1/|ξ|²) · 1 + R_0(ξ)` with `R_0`
bounded on `[-π, π]^4 \ 0`, from

* the infrared lemma `S-lem:infrared`: a lattice bubble
  `I(ξ) = ∫_{[-π, π]^4} N(ℓ, ξ) / (s(ℓ) s(ℓ + ξ)) d⁴ℓ/(2π)⁴` is `I(0) + Σ(ξ) ln(1/|ξ|) + O(|ξ|²)`,
  with the coefficient `Σ = BubbleNumerator.logCoefficient` of the quadratic part `N₂` of its
  numerator (`IsLatticeBubbleNumerator.isBigO_latticeBubble_sub_log_smul_logCoefficient`,
  **sorried**);
* the reduction of `Ψ_0` to the two bubbles of the Feynman gauge functional `B_F`, the vector
  bubble with the quadratic part `4 · conv + mag` of its numerator and the ghost bubble with the
  quadratic part `conv` (`S-prop:bare-polarisation`, Step 3; `S-lem:angular-coefficient`, steps
  "Expansion" and "Traces"; `S-lem:naive-continuum`; the vanishing of the affine part of `Ψ_F`):
  `Ψ_0(ξ) = 2κ (¼ (I_v(ξ) - I_v(0)) - ½ (I_gh(ξ) - I_gh(0))) + O(|ξ|²)`
  (`exists_bareSymbol_sub_feynmanBubbles_isBigO`, **sorried**);
* the coefficient of the logarithm, `S-lem:angular-coefficient`, steps "Angular averages" and
  "Sum" (`log_smul_killingConstant_smul_feynmanLogCoefficient`, proved in
  `Core/AngularCoefficient.lean`).

Together, `Ψ_0(ξ) = c ln(1/|ξ|²) (|ξ|² δ - ξξᵀ) + O(|ξ|²)` near `0`
(`bareSymbol_sub_log_smul_transverseForm_isBigO`); `½ d̂ᴴ d̂ = |ξ|² δ - ξξᵀ + O(|ξ|³)`
(`norm_curlGram_sub_transverseForm_le`) and `|ln |ξ|| |ξ| ≤ 1` give
`Ψ_0 - c ln(1/|ξ|²) · ½ d̂ᴴ d̂ = O(|ξ|²)`; away from `0`, `Ψ_0` is bounded
(`exists_norm_bareSymbol_le`, from `S-lem:infinite-volume`); and the factor through the curl
divides by `|v(ξ)|² ≥ (4/π²) |ξ|²` (`Matrix.l2_opNorm_curlFactor_sub_smul_one_le`).

## Main definitions

* `CoreLean.WilsonLoop.latticeBubble N ξ`: the lattice bubble `I(ξ)` of `S-eq:bubble-integral`.
* `CoreLean.WilsonLoop.IsLatticeBubbleNumerator N N₂`: the hypotheses of `S-lem:infrared` on the
  numerator `N`, with quadratic part `N₂`; closed under sums and multiples, and satisfied by
  `N₂` itself (`BubbleNumerator.isLatticeBubbleNumerator`).
* `Matrix.realOuterBilin ι`: the bilinear map `(x, y) ↦ x yᵀ` with values in the complex
  matrices, through which the numerators of the symbols, contracted with `B_μν`, are bilinear
  maps of `Core/AngularCoefficient.lean`.

## Main statements

* `IsLatticeBubbleNumerator.isBigO_latticeBubble_sub_log_smul_logCoefficient`:
  `S-lem:infrared`, `S-eq:infrared-expansion`; **sorried**.
* `exists_bareSymbol_sub_feynmanBubbles_isBigO`: `Ψ_0` is the combination of the two bubbles of
  `B_F` up to `O(|ξ|²)`; **sorried**.  Given the infrared lemma it is equivalent to the next
  statement, since its numerators are only asserted to exist.
* `bareSymbol_sub_log_smul_transverseForm_isBigO`:
  `Ψ_0(ξ) = c ln(1/|ξ|²) (|ξ|² δ - ξξᵀ) + O(|ξ|²)` near `0`.
* `exists_norm_bareSymbol_le`: `Ψ_0` is bounded on compact sets of momenta `ξ ≢ 0`.
* `isBarePolarisationSymbol_bareCurlSymbol`: `S-prop:bare-polarisation`,
  `S-eq:bare-polarisation`.

## Implementation notes

* **The numerators.**  The operators of `B_F` and the one-loop integrand of the bare functional
  through the Feynman gauge determinant are formalised in `Core/BareFeynmanGaugeIntegrand.lean`
  (`bareFeynmanGaugeIntegrand`, with the sorried leaf
  `exists_isTorusSymbolOf_bareFeynmanGaugeIntegrand` for its symbol); the vertex symbols `v¹` of
  `S-eq:vertex-symbols`, whose fibre traces are the numerators of the bubbles (`S-eq:bubble`),
  are not.  The reduction `exists_bareSymbol_sub_feynmanBubbles_isBigO` therefore asserts that
  numerators with the properties used exist, with the quadratic parts of the step "Traces"; given
  the infrared lemma it is equivalent to the logarithmic asymptotics of `Ψ_0`, and it is to be
  restated with the actual numerators once they exist.  A numerator `N` of the polarisation is
  matrix-valued: the second order in a mode `b̂(ξ)` is `Σ_μν N_μν B_μν`, with
  `B_μν = ⟨b̄_μ, b_ν⟩`; the continuum numerators of `Core/AngularCoefficient.lean`, which are
  bilinear in `B`, become matrix-valued at the bilinear map `Matrix.realOuterBilin`, whose
  contraction with `B` is `B` itself.  The factor `κ = Tr(ad X ad Y)/⟨X, Y⟩` of the Lie algebra
  trace is taken out of the numerators, as in the step "Traces".
* **Factors of `2`.**  The polarisation is twice the part of second order:
  `Ψ_0 ≈ 2κ (¼ I_v - ½ I_gh)`, and its logarithmic part is
  `2κ (¼ Σ_v - ½ Σ_gh) ln(1/|ξ|) = c ln(1/|ξ|²) (|ξ|² δ - ξξᵀ)`, the form of Step 5.
* **Phases.**  `bareSymbol` is in base phases (`Core/BarePolarisation.lean`), the bubbles of the
  source in midpoint phases; the conjugation by `diag(e^{iξ_μ/2}) = 1 + O(|ξ|)` changes a symbol
  `O(|ξ|² ln(1/|ξ|))` by `O(|ξ|³ ln(1/|ξ|)) = O(|ξ|²)`, so the reduction holds in either.
* **The lattice Laplacian.**  `s(ℓ) = Σ_μ 4 sin²(ℓ_μ/2) = Σ_μ |e^{iℓ_μ} - 1|²` is upstream's
  `MomentumSymbols.Del0`, and the integral `∫ d⁴ℓ/(2π)⁴` over `[-π, π]^4` is
  `infiniteVolumeIntegral`, the limit of the momentum sums of the tori (`S-lem:infinite-volume`),
  as the source writes it.

## References

* Supplement `S-prop:bare-polarisation` (Steps 3 and 5, `S-eq:bare-polarisation`),
  `S-lem:infrared` (`S-eq:bubble-integral`, `S-eq:infrared-expansion`),
  `S-lem:angular-coefficient` (`S-eq:angular-coefficient`), `S-lem:naive-continuum`,
  `S-eq:feynman-functional`, `S-eq:bubble`.
-/

open Filter Set Asymptotics Matrix CoreLean.MomentumSymbols
open scoped Topology Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

/-! ### The lattice bubble and the infrared lemma -/

section Infrared

variable {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup V]
  [NormedSpace ℝ V]

/-- **The lattice bubble** (Supplement `S-eq:bubble-integral`):
`I(ξ) = ∫_{[-π, π]^4} N(ℓ, ξ) / (s(ℓ) s(ℓ + ξ)) d⁴ℓ/(2π)⁴`, with the symbol
`s(ℓ) = Σ_μ 4 sin²(ℓ_μ/2)` of the lattice Laplacian (`Del0`).  The integral is
`infiniteVolumeIntegral`, the limit of the momentum sums of the tori (`S-lem:infinite-volume`). -/
def latticeBubble (N : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) → V)
    (ξ : EuclideanSpace ℝ (Fin 4)) : V :=
  infiniteVolumeIntegral (fun ℓ ξ ↦ (Del0 ℓ.ofLp * Del0 (ℓ + ξ).ofLp)⁻¹ • N ℓ ξ) ξ

/-- **The numerators of the infrared lemma** (Supplement `S-lem:infrared`): `N` is three times
continuously differentiable, even, `N(-ℓ, -ξ) = N(ℓ, ξ)`, and `N = N₂ + N_r` with the quadratic
part `N₂` (a `BubbleNumerator`, homogeneous of degree `2` in `(ℓ, ξ)`) and
`|N_r| ≤ C (|ℓ| + |ξ|)³` near `0`.  The source asks `N` to be a trigonometric polynomial in
`(ℓ/2, ξ/2)`; its proof uses bounds on the derivatives of order `2` and `3` only.  `N(0, 0) = 0`,
which the source also asks, follows (`IsLatticeBubbleNumerator.apply_zero_zero`). -/
structure IsLatticeBubbleNumerator (N : E → E → V) (N₂ : BubbleNumerator E V) : Prop where
  /-- `N` is `C³`. -/
  contDiff : ContDiff ℝ 3 (Function.uncurry N)
  /-- `N` is even. -/
  apply_neg_neg : ∀ ℓ ξ, N (-ℓ) (-ξ) = N ℓ ξ
  /-- `N - N₂ = O(|(ℓ, ξ)|³)` at `0`. -/
  isBigO_sub : (fun x : E × E ↦ N x.1 x.2 - N₂ x.1 x.2) =O[𝓝 0] fun x ↦ ‖x‖ ^ 3

namespace IsLatticeBubbleNumerator

variable {N : E → E → V} {N₂ : BubbleNumerator E V}

/-- A numerator of the infrared lemma vanishes at `(0, 0)`. -/
theorem apply_zero_zero (hN : IsLatticeBubbleNumerator N N₂) : N 0 0 = 0 := by
  have h := IsBigO.eq_zero_of_norm_pow (x₀ := (0 : E × E))
    (hN.isBigO_sub.congr_right fun x ↦ by rw [sub_zero]) three_ne_zero
  simpa [BubbleNumerator.apply_eq] using h

/-- The numerators of the infrared lemma are closed under sums. -/
theorem add {M : E → E → V} {M₂ : BubbleNumerator E V} (hN : IsLatticeBubbleNumerator N N₂)
    (hM : IsLatticeBubbleNumerator M M₂) : IsLatticeBubbleNumerator (N + M) (N₂ + M₂) where
  contDiff := hN.contDiff.add hM.contDiff
  apply_neg_neg ℓ ξ := by simp only [Pi.add_apply, hN.apply_neg_neg, hM.apply_neg_neg]
  isBigO_sub := (hN.isBigO_sub.add hM.isBigO_sub).congr_left fun x ↦ by
    simp only [BubbleNumerator.coe_add, Pi.add_apply]
    abel

/-- The numerators of the infrared lemma are closed under multiplication by scalars. -/
theorem smul (hN : IsLatticeBubbleNumerator N N₂) (r : ℝ) :
    IsLatticeBubbleNumerator (r • N) (r • N₂) where
  contDiff := hN.contDiff.const_smul r
  apply_neg_neg ℓ ξ := by simp only [Pi.smul_apply, hN.apply_neg_neg]
  isBigO_sub := (hN.isBigO_sub.const_smul_left r).congr_left fun x ↦ by
    simp only [BubbleNumerator.coe_smul, Pi.smul_apply, smul_sub]

end IsLatticeBubbleNumerator

/-- **A quadratic numerator is a numerator of the infrared lemma**, with itself as quadratic
part. -/
theorem BubbleNumerator.isLatticeBubbleNumerator (N₂ : BubbleNumerator E V) :
    IsLatticeBubbleNumerator (⇑N₂) N₂ where
  contDiff := by
    simp only [Function.uncurry_def, BubbleNumerator.apply_eq]
    fun_prop
  apply_neg_neg ℓ ξ := by simp only [BubbleNumerator.apply_eq, map_neg, neg_apply, neg_neg]
  isBigO_sub := (isBigO_zero _ _).congr_left fun x ↦ (sub_self _).symm

/-- **The infrared lemma** (Supplement `S-lem:infrared`, `S-eq:infrared-expansion`): for a
numerator `N` with quadratic part `N₂` (`IsLatticeBubbleNumerator`), the lattice bubble is
`I(ξ) = I(0) + Σ(ξ) ln(1/|ξ|) + O(|ξ|²)` as `ξ → 0`, with the coefficient
`Σ(ξ) = (2π)⁻⁴ ∫_{S³} f₂(ω, ξ) dσ(ω)` of `N₂` (`BubbleNumerator.logCoefficient`).

**Sorried**: the proof of the source (the parity `I(-ξ) = I(ξ)`, the outer region, the inner
ball, and the annulus with `S-eq:annulus-split`) uses the calculus `DC(m)`
(`Core/SecondDiffClass.lean`), the identity `S-eq:second-difference-identity` and the bound
`|Δ²f - 2f₂| ≤ C |ξ|⁴ |ℓ|⁻⁶`
(`BubbleNumerator.norm_secondCentralDiff_integrand_sub_quadraticPart_le`) and the shell
integral of `f₂` (`BubbleNumerator.setIntegral_preimage_norm_Ioo_quadraticPart`); the
classes `DC(m)` of the integrands come from the bounds on the derivatives of the numerator
and from the closure of `DC(m)` under products and reciprocals (`SecondDiffClassWith.of_contDiff`,
`SecondDiffClassWith.smul`, `SecondDiffClassWith.inv`).
The last assertion of the source, that a bubble with one propagator is `C^∞` in `ξ`, is not
stated here. -/
theorem IsLatticeBubbleNumerator.isBigO_latticeBubble_sub_log_smul_logCoefficient
    [CompleteSpace V]
    {N : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) → V}
    {N₂ : BubbleNumerator (EuclideanSpace ℝ (Fin 4)) V} (hN : IsLatticeBubbleNumerator N N₂) :
    (fun ξ ↦ latticeBubble N ξ - latticeBubble N 0 - Real.log (1 / ‖ξ‖) • N₂.logCoefficient ξ)
      =O[𝓝 0] fun ξ ↦ ‖ξ‖ ^ 2 := by
  -- the tools of the proof of the source
  have _ := @SecondDiffClassWith.of_contDiff (EuclideanSpace ℝ (Fin 4))
    (EuclideanSpace ℝ (Fin 4)) V
  have _ := @SecondDiffClassWith.smul (EuclideanSpace ℝ (Fin 4))
    (EuclideanSpace ℝ (Fin 4)) V _ _ _ ℝ
  have _ := @SecondDiffClassWith.inv (EuclideanSpace ℝ (Fin 4))
    (EuclideanSpace ℝ (Fin 4)) _ _ ℝ
  have _ := @BubbleNumerator.norm_secondCentralDiff_integrand_sub_quadraticPart_le _ _ _ _ _ _ N₂
  have _ := @BubbleNumerator.setIntegral_preimage_norm_Ioo_quadraticPart _ _ _ _ _ _ N₂
  sorry

end Infrared

/-! ### The outer form -/

section OuterForm

variable (ι : Type*) [Fintype ι] [DecidableEq ι]

/-- **The real outer product as a bilinear map** `(x, y) ↦ x yᵀ` on `EuclideanSpace ℝ ι`, with
values in the complex matrices (`Matrix.realOuterBilin_apply`): the matrix-valued numerators of
the symbols of the polarisation, whose contraction `Σ_μν N_μν B_μν` with the form
`B_μν = ⟨b̄_μ, b_ν⟩` of a mode is the second order of the functional, are the numerators of
`Core/AngularCoefficient.lean` at this bilinear map.  The topology on the matrices is that of the
`L²` operator norm (`Matrix.Norms.L2Operator`), as everywhere in this file. -/
def _root_.Matrix.realOuterBilin :
    EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι →L[ℝ] Matrix ι ι ℂ :=
  Matrix.toEuclideanBilin (Matrix.of fun μ ν ↦ Matrix.single μ ν (1 : ℂ))

variable {ι}

theorem _root_.Matrix.realOuterBilin_apply (x y : EuclideanSpace ℝ ι) :
    realOuterBilin ι x y = vecMulVec (Complex.ofReal ∘ x.ofLp) (Complex.ofReal ∘ y.ofLp) := by
  ext μ ν
  rw [realOuterBilin, toEuclideanBilin_apply]
  simp [Matrix.sum_apply, Matrix.single_apply, ite_and, vecMulVec_apply]

/-- The trace of the outer product is the identity matrix, `Σ_μ e_μ e_μᵀ = 1`. -/
@[simp]
theorem _root_.Matrix.bilinTrace_realOuterBilin : (realOuterBilin ι).bilinTrace = 1 := by
  simp [realOuterBilin, Matrix.trace, Matrix.sum_single_one]

/-- **The transverse form at the outer product** is the matrix `|x|² δ - x xᵀ`. -/
theorem transverseForm_realOuterBilin_apply_self (x : EuclideanSpace ℝ ι) :
    transverseForm (realOuterBilin ι) x x = ‖x‖ ^ 2 • 1 - realOuterBilin ι x x := by
  rw [transverseForm_apply_self, bilinTrace_realOuterBilin]

/-! ### The Gram form of the curl near `0` -/

/-- **The Gram form of the curl is the transverse form up to `O(|ξ|³)`** (Supplement
`S-prop:bare-polarisation`, Step 5:
`d̂^* d̂(ξ) = |v̌|² δ - v̄̌ v̌ᵀ = |ξ|² δ - ξξ + O(|ξ|⁴)`, here in base phases):
`‖½ d̂ᴴ d̂ - (|ξ|² δ - ξξᵀ)‖ ≤ 20 |ξ|³` for `d̂ = curlMatrix v`,
`v = d1sym ξ = (e^{iξ_μ} - 1)_μ`, from `|v_μ| ≤ |ξ_μ|` and `|v_μ - iξ_μ| ≤ ξ_μ²/2`. -/
theorem norm_curlGram_sub_transverseForm_le (ξ : EuclideanSpace ℝ (Fin 4)) :
    ‖(2⁻¹ : ℂ) • ((curlMatrix (d1sym ξ.ofLp))ᴴ * curlMatrix (d1sym ξ.ofLp)) -
      transverseForm (realOuterBilin (Fin 4)) ξ ξ‖ ≤ 20 * ‖ξ‖ ^ 3 := by
  set v := d1sym ξ.ofLp
  set y : Fin 4 → ℂ := fun μ ↦ Complex.I * ξ μ
  have hξ (μ : Fin 4) : ‖ξ μ‖ ≤ ‖ξ‖ := PiLp.norm_apply_le ξ μ
  have hv (μ : Fin 4) : ‖v μ‖ ≤ ‖ξ‖ := Real.norm_exp_I_mul_ofReal_sub_one_le.trans (hξ μ)
  have hy (μ : Fin 4) : ‖y μ‖ ≤ ‖ξ‖ := by simpa [y] using hξ μ
  have hw (μ : Fin 4) : ‖v μ - y μ‖ ≤ ‖ξ‖ ^ 2 / 2 := by
    refine (Real.norm_exp_I_mul_ofReal_sub_one_sub_le _).trans ?_
    have h := pow_le_pow_left₀ (norm_nonneg _) (hξ μ) 2
    rw [Real.norm_eq_abs, sq_abs] at h
    linarith
  -- `v_a v̄_b - y_a ȳ_b = (v_a - y_a) v̄_b + y_a (v_b - y_b)‾`
  have key (a b : Fin 4) : ‖v a * star (v b) - y a * star (y b)‖ ≤ ‖ξ‖ ^ 3 := by
    rw [show v a * star (v b) - y a * star (y b) =
      (v a - y a) * star (v b) + y a * star (v b - y b) by rw [star_sub]; ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_star, norm_star]
    calc ‖v a - y a‖ * ‖v b‖ + ‖y a‖ * ‖v b - y b‖
        ≤ ‖ξ‖ ^ 2 / 2 * ‖ξ‖ + ‖ξ‖ * (‖ξ‖ ^ 2 / 2) := by gcongr <;> simp_all
      _ = ‖ξ‖ ^ 3 := by ring
  have hyy (a b : Fin 4) : y a * star (y b) = ((ξ a * ξ b : ℝ) : ℂ) := by
    simp only [y, star_mul', Complex.star_def, Complex.conj_I, Complex.conj_ofReal]
    push_cast
    ring_nf
    rw [Complex.I_sq]
    ring
  refine (l2_opNorm_le_of_apply_eq_ite_sum_sub
    (X := fun _ μ ↦ star (v μ) * v μ - star (y μ) * y μ)
    (Y := fun a b ↦ v a * star (v b) - y a * star (y b)) (fun a b ↦ ?_)
    (fun _ μ ↦ by simpa only [mul_comm (star _)] using key μ μ) key).trans_eq (by norm_num)
  have hn : ((‖ξ‖ ^ 2 : ℝ) : ℂ) = ∑ μ, star (y μ) * y μ := by
    simp only [mul_comm (star _), hyy, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
    push_cast
    simp [sq]
  rw [Matrix.sub_apply, Matrix.smul_apply, conjTranspose_curlMatrix_mul_curlMatrix_apply,
    transverseForm_realOuterBilin_apply_self, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.one_apply, realOuterBilin_apply, vecMulVec_apply, Function.comp_apply,
    Function.comp_apply, ← Complex.ofReal_mul, ← hyy]
  split_ifs with h
  · subst h
    rw [Finset.sum_sub_distrib, ← hn, ← Finset.mul_sum, smul_eq_mul, Complex.real_smul, mul_one]
    ring
  · simp only [smul_zero, zero_sub, smul_eq_mul]
    ring

end OuterForm

/-! ### The reduction to the bubbles of the Feynman gauge -/

section Bare

variable {N : ℕ} [NeZero N] (G : GaugeGroup N) [CompactSpace G.carrier]

open BubbleNumerator GaugeGroup

/-- **The bare polarisation is the combination of the bubbles of the Feynman gauge, up to
`O(|ξ|²)`** (Supplement `S-prop:bare-polarisation`, Steps 1–3: `Ψ_0 - Ψ_F = O(|ξ|²)`;
`S-lem:angular-coefficient`, steps "Expansion" and "Traces", with `S-eq:chart-change`: the part
of second order of `B_F` is `¼ Tr(G V¹_v G V¹_v) - ½ Tr(G V¹_gh G V¹_gh)` up to terms with one
propagator, which are smooth, and each trace is `κ` times a lattice bubble whose numerator has
the quadratic part `4 · conv + mag` (vector) or `conv` (ghost), `S-eq:bubble`;
`S-lem:naive-continuum`: the numerators are trigonometric polynomials, even, vanishing at `0`;
the remark after `S-lem:angular-coefficient`: the affine part of `Ψ_F` vanishes): there are
numerators `N_v`, `N_gh` with these quadratic parts (at the bilinear map `realOuterBilin`) such
that, at the momenta of the tori,
`Ψ_0(ξ) = 2κ (¼ (I_v(ξ) - I_v(0)) - ½ (I_gh(ξ) - I_gh(0))) + O(|ξ|²)` as `ξ → 0`.

The factor `2` is that of the polarisation, twice the part of second order; the constant terms
`I(0)` and the one-propagator terms make up the affine part of `Ψ_F`, which vanishes.  `Ψ_0` is in
base phases, which changes it by `O(|ξ|²)` (module docstring).

**As stated, this is the logarithmic asymptotics of `Ψ_0` in disguise.**  The numerators are only
asserted to exist, and the quadratic numerators themselves are admissible
(`BubbleNumerator.isLatticeBubbleNumerator`): given the infrared lemma
(`IsLatticeBubbleNumerator.isBigO_latticeBubble_sub_log_smul_logCoefficient`), this statement is
equivalent to `bareSymbol_sub_log_smul_transverseForm_isBigO`, with `N_v := ⇑N₂`,
`N_gh := ⇑N₂'` for the two quadratic parts.  It is to be restated with the actual numerators,
the fibre traces of the vertices `v¹`, once they are formalised.  The bare functional is
already written through the Feynman gauge determinant in `Core/BareFeynmanGaugeIntegrand.lean`:
its symbol is the sum over the fibres of `bareFeynmanGaugeIntegrand`
(`hasPlaneWaveFibreSum_bareCosetFunctional_feynmanGauge`), which has a symbol on the momenta
(`exists_isTorusSymbolOf_bareFeynmanGaugeIntegrand`, sorried); the next step states the
reduction about that symbol.

**Sorried**: the vertex symbols `v¹`, the expansion of the integrand to second order in the
mode, and the comparison of Step 3 are not formalised. -/
theorem exists_bareSymbol_sub_feynmanBubbles_isBigO [ConnectedSpace G.carrier]
    (hsimple : G.IsSimple) :
    ∃ Nv Ngh : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) → Matrix (Fin 4) (Fin 4) ℂ,
      IsLatticeBubbleNumerator Nv
          ((4 : ℝ) • convective (realOuterBilin (Fin 4)) + magnetic (realOuterBilin (Fin 4))) ∧
        IsLatticeBubbleNumerator Ngh (convective (realOuterBilin (Fin 4))) ∧
        (fun ξ : EuclideanSpace ℝ (Fin 4) ↦ bareSymbol G ξ.ofLp -
          (2 * killingConstant G.lieInput_of_compactSpace) •
            ((4 : ℝ)⁻¹ • (latticeBubble Nv ξ - latticeBubble Nv 0) -
              (2 : ℝ)⁻¹ • (latticeBubble Ngh ξ - latticeBubble Ngh 0)))
          =O[𝓝[{ξ | (torusSides {ξ}).NeBot}] 0] fun ξ ↦ ‖ξ‖ ^ 2 := by
  -- the planned proof reads `Ψ_0` through the integrand of the Feynman gauge determinant
  have _ := @hasPlaneWaveFibreSum_bareCosetFunctional_feynmanGauge N _ G
    G.lieInput_of_compactSpace
  have _ := exists_isTorusSymbolOf_bareFeynmanGaugeIntegrand G.lieInput_of_compactSpace
  sorry

/-- **The bare symbol is bounded on compact sets of momenta `ξ ≢ 0`** (Supplement
`S-prop:bare-polarisation`, Step 5: "Away from `0`, `Ψ_0` is continuous and bounded"; from
`S-lem:infinite-volume`): at the momenta of the tori in a compact set `L` of momenta `ξ ≢ 0`,
`‖Ψ_0(ξ)‖ ≤ C`.  At the momentum of a label `q₀ ≠ 0` the bare symbol is the integral of the
integrand of `exists_isInfiniteVolumeIntegrand_planeWaveSymbol_bareCosetFunctional_eq_torusMean`,
bounded by `norm_infiniteVolumeIntegral_le`; at the other momenta of the tori it is `0`. -/
theorem exists_norm_bareSymbol_le {L : Set (EuclideanSpace ℝ (Fin 4))} (hL : IsCompact L)
    (hL₀ : ∀ p ∈ L, 0 < momentumDist p) :
    ∃ C, ∀ ξ ∈ L, (torusSides {ξ}).NeBot → ‖bareSymbol G ξ.ofLp‖ ≤ C := by
  obtain ⟨M, hM, hMeq⟩ :=
    exists_isInfiniteVolumeIntegrand_planeWaveSymbol_bareCosetFunctional_eq_torusMean G
  obtain ⟨C, hC⟩ := hM.exists_norm_le L hL hL₀
  have hs : (3 : ℝ) < Fintype.card (Fin 4) := by norm_num
  refine ⟨max (C * ({-1, 0, 1} : Finset ℤ).card * (((2 * Real.pi) ^ Fintype.card (Fin 4))⁻¹ *
    ∫ q in EuclideanSpace.cube (Fin 4) Real.pi, ‖q‖ ^ (-3 : ℝ))) 0, fun ξ hξ hne ↦ ?_⟩
  set f : ∀ K : ℕ+, Site K → Matrix (Fin 4) (Fin 4) ℂ := fun K q ↦ if q = 0 then 0 else
    planeWaveSymbol (bareCosetFunctional G.lieInput_of_compactSpace q) q
  by_cases hq : ∃ (K₀ : ℕ+) (q₀ : Site K₀), q₀ ≠ 0 ∧ momentum q₀ = ξ.ofLp
  · -- at the momentum of a label, the limit is the integral of `M`
    obtain ⟨K₀, q₀, hq₀, hξq⟩ := hq
    have hξ' : ξ = torusMomentum q₀ := by rw [← toLp_momentum, hξq]
    have h1 := hM.tendsto_atMomentum_momentum (by simpa using hs) (f := f)
      (hMeq.mono fun K hK q hq ↦ (ite_eq_right hq).trans (hK q hq)) hq₀
    have := torusSides_momentum_neBot q₀
    have h2 := tendsto_nhds_unique (tendsto_bareCosetSymbol G (momentum q₀)) h1
    rw [← hξq, h2]
    refine (norm_infiniteVolumeIntegral_le hs (hC _ (hξ' ▸ hξ))).trans (le_max_left _ _)
  · -- at the other momenta of the tori, the coset sums vanish
    simp only [not_exists, not_and] at hq
    have h0 (K : ℕ+) : bareCosetSymbol G K ξ.ofLp = 0 := by
      refine Finset.sum_eq_zero fun q hq' ↦ ?_
      by_cases hq0 : q = 0
      · simp [hq0]
      · exact absurd (Finset.mem_filter.1 hq').2 (hq K q hq0)
    have h2 := tendsto_nhds_unique (tendsto_bareCosetSymbol G ξ.ofLp)
      (tendsto_const_nhds.congr fun K ↦ (h0 K).symm)
    rw [h2, norm_zero]
    exact le_max_right _ _

/-- **The logarithmic part of the bare polarisation** (Supplement `S-prop:bare-polarisation`,
Step 5: "By Lemma `S-lem:angular-coefficient`, the vanishing of the affine part, and Lemma
`S-lem:infrared`, `Ψ_F(ξ) = c ln(1/|ξ|²)(|ξ|² δ - ξξ) + O(|ξ|²)` near `0`", with Step 3): at the
momenta of the tori, `Ψ_0(ξ) = c ln(1/|ξ|²) (|ξ|² δ - ξξᵀ) + O(|ξ|²)` as `ξ → 0`.  From the
reduction to the bubbles (`exists_bareSymbol_sub_feynmanBubbles_isBigO`), the infrared lemma for
each bubble, and the coefficient of the logarithm
(`log_smul_killingConstant_smul_feynmanLogCoefficient`):
`2κ (¼ Σ_v - ½ Σ_gh) ln(1/|ξ|) = c ln(1/|ξ|²) (|ξ|² δ - ξξᵀ)`. -/
theorem bareSymbol_sub_log_smul_transverseForm_isBigO [ConnectedSpace G.carrier]
    (hsimple : G.IsSimple) :
    (fun ξ : EuclideanSpace ℝ (Fin 4) ↦ bareSymbol G ξ.ofLp -
      (G.oneLoopCoefficient * Real.log (1 / ‖ξ‖ ^ 2)) • transverseForm (realOuterBilin (Fin 4)) ξ ξ)
      =O[𝓝[{ξ | (torusSides {ξ}).NeBot}] 0] fun ξ ↦ ‖ξ‖ ^ 2 := by
  obtain ⟨Nv, Ngh, hv, hgh, h⟩ := exists_bareSymbol_sub_feynmanBubbles_isBigO G hsimple
  set S := {ξ : EuclideanSpace ℝ (Fin 4) | (torusSides {ξ}).NeBot}
  have hv' := hv.isBigO_latticeBubble_sub_log_smul_logCoefficient.mono
    (nhdsWithin_le_nhds (s := S))
  have hgh' := hgh.isBigO_latticeBubble_sub_log_smul_logCoefficient.mono
    (nhdsWithin_le_nhds (s := S))
  refine (h.add ((hv'.const_smul_left (2 * killingConstant G.lieInput_of_compactSpace * 4⁻¹)).sub
    (hgh'.const_smul_left (2 * killingConstant G.lieInput_of_compactSpace * 2⁻¹)))).congr_left
    fun ξ ↦ ?_
  have hF := log_smul_killingConstant_smul_feynmanLogCoefficient G G.lieInput_of_compactSpace
    finrank_euclideanSpace_fin (realOuterBilin (Fin 4)) ξ
  rw [feynmanLogCoefficient] at hF
  rw [show (G.oneLoopCoefficient * Real.log (1 / ‖ξ‖ ^ 2)) •
      transverseForm (realOuterBilin (Fin 4)) ξ ξ =
      (2 : ℝ) • ((G.oneLoopCoefficient * Real.log (1 / ‖ξ‖ ^ 2)) •
        ((2 : ℝ)⁻¹ • transverseForm (realOuterBilin (Fin 4)) ξ ξ)) by
      rw [smul_smul, smul_smul]; congr 1; ring, ← hF, Pi.smul_apply, Pi.smul_apply]
  module

/-- **`Ψ_0 - c ln(1/|ξ|²) · ½ d̂ᴴ d̂ = O(|ξ|²)`** (Supplement `S-prop:bare-polarisation`, Step 5:
"`d̂^* R_0 d̂ = Ψ_0 - c ln(1/|ξ|²) d̂^* d̂ = O(|ξ|²)`"): at the momenta of the tori, as `ξ → 0`,
from `bareSymbol_sub_log_smul_transverseForm_isBigO`, `½ d̂ᴴ d̂ = |ξ|² δ - ξξᵀ + O(|ξ|³)`
(`norm_curlGram_sub_transverseForm_le`) and `|ln |ξ|| |ξ| ≤ 1`. -/
theorem bareSymbol_sub_log_smul_curlGram_isBigO [ConnectedSpace G.carrier]
    (hsimple : G.IsSimple) :
    (fun ξ : EuclideanSpace ℝ (Fin 4) ↦ bareSymbol G ξ.ofLp -
      ((G.oneLoopCoefficient * Real.log (1 / ‖ξ‖ ^ 2) : ℝ) : ℂ) •
        ((2⁻¹ : ℂ) • ((curlMatrix (d1sym ξ.ofLp))ᴴ * curlMatrix (d1sym ξ.ofLp))))
      =O[𝓝[{ξ | (torusSides {ξ}).NeBot}] 0] fun ξ ↦ ‖ξ‖ ^ 2 := by
  set c := G.oneLoopCoefficient
  -- the logarithm times the difference of the Gram and transverse forms is `O(|ξ|²)`
  have hB : (fun ξ : EuclideanSpace ℝ (Fin 4) ↦ ((c * Real.log (1 / ‖ξ‖ ^ 2) : ℝ) : ℂ) •
      ((2⁻¹ : ℂ) • ((curlMatrix (d1sym ξ.ofLp))ᴴ * curlMatrix (d1sym ξ.ofLp)) -
        transverseForm (realOuterBilin (Fin 4)) ξ ξ)) =O[𝓝 0] fun ξ ↦ ‖ξ‖ ^ 2 := by
    refine IsBigO.of_bound (40 * |c|) ?_
    filter_upwards [Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin 4)) one_pos] with ξ hξ
    rw [Metric.mem_ball, dist_zero_right] at hξ
    have hlog : |Real.log ‖ξ‖| * ‖ξ‖ ≤ 1 := by
      rcases (norm_nonneg ξ).eq_or_lt with h | h
      · rw [← h]
        norm_num
      · have := Real.abs_log_mul_self_lt _ h hξ.le
        rw [abs_mul, abs_of_pos h] at this
        exact this.le
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_mul, one_div, Real.log_inv,
      Real.log_pow, abs_neg, abs_mul, Nat.cast_ofNat, abs_two, norm_pow, norm_norm]
    calc |c| * (2 * |Real.log ‖ξ‖|) *
          ‖(2⁻¹ : ℂ) • ((curlMatrix (d1sym ξ.ofLp))ᴴ * curlMatrix (d1sym ξ.ofLp)) -
            transverseForm (realOuterBilin (Fin 4)) ξ ξ‖
        ≤ |c| * (2 * |Real.log ‖ξ‖|) * (20 * ‖ξ‖ ^ 3) := by
          gcongr
          exact norm_curlGram_sub_transverseForm_le ξ
      _ = 40 * |c| * ((|Real.log ‖ξ‖| * ‖ξ‖) * ‖ξ‖ ^ 2) := by ring
      _ ≤ 40 * |c| * (1 * ‖ξ‖ ^ 2) := by gcongr
      _ = 40 * |c| * ‖ξ‖ ^ 2 := by ring
  refine ((bareSymbol_sub_log_smul_transverseForm_isBigO G hsimple).sub
    (hB.mono nhdsWithin_le_nhds)).congr_left fun ξ ↦ ?_
  have e : ((c * Real.log (1 / ‖ξ‖ ^ 2) : ℝ) : ℂ) • transverseForm (realOuterBilin (Fin 4)) ξ ξ =
      (c * Real.log (1 / ‖ξ‖ ^ 2)) • transverseForm (realOuterBilin (Fin 4)) ξ ξ :=
    Complex.coe_smul _ _
  rw [smul_sub, e]
  abel

/-- **Dividing by the curl** (Supplement `S-prop:bare-polarisation`, Step 5: "On the `1`-forms
orthogonal to `v̌`, `d̂^* d̂ = |v̌|²`"): at a momentum `ξ ≠ 0` of a torus in `[-π, π]^4`,
`‖Ψ̃_0(ξ) - a‖ · s(ξ) ≤ 20 ‖Ψ_0(ξ) - a · ½ d̂ᴴ d̂‖` for every `a`, with `s(ξ) = |v(ξ)|² = Δ₀(ξ)`
(`Matrix.l2_opNorm_curlFactor_sub_smul_one_le`). -/
theorem norm_bareCurlSymbol_sub_smul_one_mul_Del0_le {ξ : Fin 4 → ℝ}
    (hξ : (torusSides {WithLp.toLp 2 ξ}).NeBot) (hξπ : ∀ μ, |ξ μ| ≤ Real.pi) (hξ0 : ξ ≠ 0) :
    ‖bareCurlSymbol G ξ -
        ((G.oneLoopCoefficient * Real.log (1 / ∑ μ, ξ μ ^ 2) : ℝ) : ℂ) • 1‖ * Del0 ξ ≤
      20 * ‖bareSymbol G ξ - ((G.oneLoopCoefficient * Real.log (1 / ∑ μ, ξ μ ^ 2) : ℝ) : ℂ) •
        ((2⁻¹ : ℂ) • ((curlMatrix (d1sym ξ))ᴴ * curlMatrix (d1sym ξ)))‖ := by
  simp only [bareCurlSymbol, hξ, ite_true]
  refine (l2_opNorm_curlFactor_sub_smul_one_le (bareSymbol G ξ) _
    (star_d1sym_dotProduct_d1sym_ne_zero hξπ hξ0)).trans_eq ?_
  rw [Fintype.card_fin]
  norm_num

/-- **The bare polarisation** (Supplement `S-prop:bare-polarisation`, `S-eq:bare-polarisation`):
`Ψ̃_0(ξ) = c ln(1/|ξ|²) · 1 + R_0(ξ)` with `R_0` bounded on `[-π, π]^4 \ 0`, `c` the one-loop
coefficient of `G`.  Step 5 of the source: near `0`,
`Ψ_0 - c ln(1/|ξ|²) · ½ d̂ᴴ d̂ = O(|ξ|²)` (`bareSymbol_sub_log_smul_curlGram_isBigO`, from the
two sorried steps `exists_bareSymbol_sub_feynmanBubbles_isBigO` and
`IsLatticeBubbleNumerator.isBigO_latticeBubble_sub_log_smul_logCoefficient`); away from `0`,
`Ψ_0` and the logarithm are bounded (`exists_norm_bareSymbol_le`); and the factor through the
curl divides by `|v(ξ)|² ≥ (4/π²) |ξ|²` (`norm_bareCurlSymbol_sub_smul_one_mul_Del0_le`,
`Del0_bounds`).  At the momenta `ξ ∉ ⋃_K (2π/K)ℤ⁴`, `R_0 = 0` by definition. -/
theorem isBarePolarisationSymbol_bareCurlSymbol [ConnectedSpace G.carrier]
    (hsimple : G.IsSimple) :
    IsBarePolarisationSymbol G.oneLoopCoefficient (bareCurlSymbol G) := by
  -- near `0`: `‖Ψ_0 - a · ½ d̂ᴴ d̂‖ ≤ C₁ |ξ|²` for `|ξ| < δ`
  obtain ⟨C₁, hC₁, hC₁'⟩ := (bareSymbol_sub_log_smul_curlGram_isBigO G hsimple).exists_pos
  obtain ⟨δ, hδ, hnear⟩ := Metric.mem_nhdsWithin_iff.1 hC₁'.bound
  -- away from `0`: `‖Ψ_0‖ ≤ B` and `|ln(1/|ξ|²)| ≤ A` on `[-π, π]^4 ∩ {|ξ| ≥ δ}`
  set L := EuclideanSpace.cube (Fin 4) Real.pi ∩ {x | δ ≤ ‖x‖}
  have hL : IsCompact L :=
    EuclideanSpace.isCompact_cube.inter_right (isClosed_le continuous_const continuous_norm)
  have hLpos (x : EuclideanSpace ℝ (Fin 4)) (hx : x ∈ L) : 0 < ‖x‖ := hδ.trans_le hx.2
  obtain ⟨B, hB⟩ := exists_norm_bareSymbol_le G hL fun x hx ↦ by
    rw [momentumDist_of_mem_cube hx.1]
    exact hLpos x hx
  obtain ⟨A, hA⟩ := hL.exists_bound_of_continuousOn (f := fun x ↦ Real.log (1 / ‖x‖ ^ 2))
    (ContinuousOn.log
      (continuousOn_const.div (by fun_prop) fun x hx ↦ (pow_pos (hLpos x hx) 2).ne')
      fun x hx ↦ one_div_ne_zero (pow_pos (hLpos x hx) 2).ne')
  set K₁ := 5 * Real.pi ^ 2 * C₁ with hK₁
  set K₂ := 5 * Real.pi ^ 2 * B / δ ^ 2 + 400 * |G.oneLoopCoefficient| * A with hK₂
  refine ⟨max K₁ K₂, fun ξ hξ0 hξπ ↦ ?_⟩
  set x : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ξ
  have hx2 : ∑ μ, ξ μ ^ 2 = ‖x‖ ^ 2 := (EuclideanSpace.real_norm_sq_eq x).symm
  have hD := (Del0_bounds hξπ).1
  rw [hx2] at hD
  have hx0 : 0 < ‖x‖ := norm_pos_iff.2 fun h ↦ hξ0 (congrArg WithLp.ofLp h)
  have hDpos : 0 < Del0 ξ := lt_of_lt_of_le (by positivity) hD
  have hmax : 0 < max K₁ K₂ := lt_max_of_lt_left (by rw [hK₁]; positivity)
  by_cases hne : (torusSides {x}).NeBot
  swap
  · have hne' : ¬(torusSides {WithLp.toLp 2 ξ}).NeBot := hne
    simp only [bareCurlSymbol, hne', ite_false, sub_self, norm_zero]
    exact hmax.le
  refine le_of_mul_le_mul_right
    ((norm_bareCurlSymbol_sub_smul_one_mul_Del0_le G hne hξπ hξ0).trans ?_) hDpos
  rw [hx2]
  by_cases hδx : ‖x‖ < δ
  · -- near `0`
    have hb := hnear ⟨mem_ball_zero_iff.2 hδx, hne⟩
    simp only [Set.mem_ofPred_eq, norm_pow, norm_norm] at hb
    calc 20 * ‖_‖ ≤ 20 * (C₁ * ‖x‖ ^ 2) := by gcongr
      _ = K₁ * (4 / Real.pi ^ 2 * ‖x‖ ^ 2) := by
          rw [hK₁]
          field_simp
          ring
      _ ≤ max K₁ K₂ * Del0 ξ := by
          gcongr
          exact le_max_left _ _
  · -- away from `0`
    have hxL : x ∈ L := ⟨fun μ ↦ hξπ μ, not_lt.1 hδx⟩
    have hΨ := hB x hxL hne
    have hlog := hA x hxL
    have hP : ‖(2⁻¹ : ℂ) • ((curlMatrix (d1sym ξ))ᴴ * curlMatrix (d1sym ξ))‖ ≤ 20 * Del0 ξ := by
      rw [norm_smul, norm_inv, RCLike.norm_ofNat]
      have := l2_opNorm_conjTranspose_curlMatrix_mul_curlMatrix_le (d1sym ξ)
      rw [Fintype.card_fin] at this
      change _ ≤ _ * (2 * Del0 ξ) at this
      norm_num at this
      linarith
    have hB0 : 0 ≤ B := (norm_nonneg _).trans hΨ
    have hδD : 4 / Real.pi ^ 2 * δ ^ 2 ≤ Del0 ξ :=
      le_trans (by gcongr; exact not_lt.1 hδx) hD
    calc 20 * ‖bareSymbol G ξ - ((G.oneLoopCoefficient * Real.log (1 / ‖x‖ ^ 2) : ℝ) : ℂ) •
          ((2⁻¹ : ℂ) • ((curlMatrix (d1sym ξ))ᴴ * curlMatrix (d1sym ξ)))‖
        ≤ 20 * (B + |G.oneLoopCoefficient| * A * (20 * Del0 ξ)) := by
          refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add hΨ ?_))
            (by norm_num)
          rw [Real.norm_eq_abs] at hlog
          rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_mul]
          exact mul_le_mul (mul_le_mul_of_nonneg_left hlog (abs_nonneg _)) hP (norm_nonneg _)
            (mul_nonneg (abs_nonneg _) ((abs_nonneg _).trans hlog))
      _ = 5 * Real.pi ^ 2 * B / δ ^ 2 * (4 / Real.pi ^ 2 * δ ^ 2) +
          400 * |G.oneLoopCoefficient| * A * Del0 ξ := by
          field_simp
          ring
      _ ≤ K₂ * Del0 ξ := by
          rw [hK₂, add_mul]
          gcongr
      _ ≤ max K₁ K₂ * Del0 ξ := by
          gcongr
          exact le_max_right _ _

end Bare

end CoreLean.WilsonLoop
