import CoreLean.WilsonLoop.Core.BarePolarisation
import CoreLean.WilsonLoop.Core.FeynmanGaugeFactorSplitting
import CoreLean.WilsonLoop.Core.FeynmanVertexSymbols
import CoreLean.WilsonLoop.Core.OneLoopTadpoleBubble

/-!
# The polarisation of the Feynman gauge functional and of the factor `1 + S_D 𝒲`

Supplement `S-prop:bare-polarisation`, Steps 1–3: by `S-eq:one-determinant`,
`-F_0 = B_F + ½ log det(1 + S_D 𝒲)` on each coset, with the Feynman gauge functional
`B_F = -½ log det(𝐇 + D Dᵀ) + log det(Dᵀ D)` of `S-eq:feynman-functional`.  Accordingly, the
symbol `bareFeynmanGaugeIntegrandSymbol` of the one-loop integrand of `-F_0` through the Feynman
gauge determinant is the sum of the integrand of `B_F`, `feynmanGaugeIntegrandSymbol`, and of the
integrand of `½ log det(1 + S_D 𝒲)`, `feynmanGaugeFactorIntegrandSymbol`
(`bareFeynmanGaugeIntegrandSymbol_eq_add`), each an integrand of `S-lem:infinite-volume` of degree
`3`.  The polarisation `Ψ_F` of `B_F` is the integral of its integrand, `feynmanGaugeSymbol`, and
at the momenta `ξ ≢ 0` of the tori near `0` the bare polarisation is
`Ψ_0(ξ) = Ψ_F(ξ) + ∫ I(ℓ, ξ) d⁴ℓ/(2π)⁴` (`bareSymbol_eq_feynmanGaugeSymbol_add`), the source's
`Ψ_0 - Ψ_F = ∫ I(ℓ, ξ) d⁴ℓ/(2π)⁴` of Step 2.

The reduction of `Ψ_0` to the bubbles of `B_F` (`bareSymbol_sub_feynmanBubbles_isBigO`,
`Core/BarePolarisationBubbles.lean`) then splits into two named statements of the source:

* `isBigO_infiniteVolumeIntegral_feynmanGaugeFactorIntegrandSymbol` (**sorried**): Step 3,
  `Ψ_0 - Ψ_F = O(|ξ|²)`;
* `feynmanGaugeSymbol_sub_feynmanBubbles_isBigO` (**sorried**): the step "Expansion" of
  `S-lem:angular-coefficient` with `S-eq:chart-change`, `S-eq:bubble` and the vanishing of the
  affine part of `Ψ_F`: `Ψ_F(ξ) = 2κ (¼ (I_v(ξ) - I_v(0)) - ½ (I_gh(ξ) - I_gh(0))) + O(|ξ|²)`.

## Main definitions

* `feynmanGaugeIntegrandSymbol hG`: the symbol `-½ 𝓜_{𝐇 + D Dᵀ} + 𝓜_{Dᵀ D}` of the one-loop
  integrand of `B_F`.
* `feynmanGaugeFactorIntegrandSymbol hG`: the symbol `½ 𝓜_{1 + S_D 𝒲}` of the one-loop integrand
  of `½ log det(1 + S_D 𝒲)`, a representative of the source's `I(ℓ, ξ)`.
* `feynmanGaugeSymbol hG ξ`: the polarisation `Ψ_F(ξ)` of `B_F`.

## Main statements

* `bareFeynmanGaugeIntegrandSymbol_eq_add`: the integrand of `-F_0` is that of `B_F` plus that of
  the factor.
* `isInfiniteVolumeIntegrand_feynmanGaugeIntegrandSymbol`,
  `isInfiniteVolumeIntegrand_feynmanGaugeFactorIntegrandSymbol`: both are integrands of
  `S-lem:infinite-volume`.
* `bareSymbol_momentum_eq_infiniteVolumeIntegral`, `bareSymbol_eq_infiniteVolumeIntegral`: at the
  momenta `ξ ≢ 0` of the labels, `Ψ_0(ξ)` is the integral of `bareFeynmanGaugeIntegrandSymbol`.
* `bareSymbol_eq_zero_of_forall_momentum_ne`, `bareSymbol_zero`: `Ψ_0` vanishes at the momenta of
  no label `q ≠ 0`, among them `0`.
* `bareSymbol_eq_feynmanGaugeSymbol_add`: `Ψ_0 = Ψ_F + ∫ I(ℓ, ξ) d⁴ℓ/(2π)⁴`.

## References

* Supplement `S-prop:bare-polarisation` (Steps 1–3), `S-eq:one-determinant`,
  `S-eq:feynman-functional`, `S-lem:angular-coefficient`, `S-lem:infinite-volume`.
-/

open Filter Set Asymptotics CoreLean.MomentumSymbols
open scoped Topology Real Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open _root_.CoreLean.GaugeGroup

variable {N : ℕ} [NeZero N]

/-! ### The integrands of `B_F` and of the factor -/

section Integrands

variable {G : GaugeGroup N} (hG : G.LieInput)

/-- **The symbol of the one-loop integrand of the Feynman gauge functional** (Supplement
`S-eq:feynman-functional`, `B_F = -½ log det(𝐇 + D Dᵀ) + log det(Dᵀ D)`, and
`S-prop:bare-polarisation`, Step 2): `-½ 𝓜_{𝐇 + D Dᵀ} + 𝓜_{Dᵀ D}`, the trace formulas
`oneLoopSymbol` of the Feynman gauge and ghost families with the propagator `s(p')⁻¹ · 1`. -/
def feynmanGaugeIntegrandSymbol (p' p : EuclideanSpace ℝ (Fin 4)) : Matrix (Fin 4) (Fin 4) ℂ :=
  (-1 / 2 : ℝ) • oneLoopSymbol (fun p' ↦ ((Del0 p'.ofLp : ℂ))⁻¹ • 1)
      (bareFeynmanGaugeSymbols hG).s₁ (bareFeynmanGaugeSymbols hG).s₁'
      (bareFeynmanGaugeSymbols hG).s₂ p' p +
    oneLoopSymbol (fun p' ↦ ((Del0 p'.ofLp : ℂ))⁻¹ • 1) (bareGhostSymbols hG).s₁
      (bareGhostSymbols hG).s₁' (bareGhostSymbols hG).s₂ p' p

/-- **The symbol of the one-loop integrand of the factor** `½ log det(1 + S_D 𝒲)` (Supplement
`S-prop:bare-polarisation`, Step 2, `S-eq:one-determinant`): `½ 𝓜_{1 + S_D 𝒲}`, the trace formula
of the factor family with the propagator `1`.  Its integral is that of the source's integrand
`I(ℓ, ξ)` of `-F_0 - B_F`; it is read off the symmetric vertex `D²F(0)[B̄, B]`, so its
singularities sit at `p' ∈ {0, ±p}` (`bareFeynmanGaugeIntegrand`). -/
def feynmanGaugeFactorIntegrandSymbol (p' p : EuclideanSpace ℝ (Fin 4)) :
    Matrix (Fin 4) (Fin 4) ℂ :=
  (1 / 2 : ℝ) • oneLoopSymbol (fun _ ↦ 1) (bareFeynmanGaugeFactorSymbols hG).s₁
    (bareFeynmanGaugeFactorSymbols hG).s₁' (bareFeynmanGaugeFactorSymbols hG).s₂ p' p

omit [NeZero N] in
/-- **The integrand of `-F_0` is that of `B_F` plus that of the factor** (Supplement
`S-prop:bare-polarisation`, Step 1, `S-eq:one-determinant`:
`-F_0 = B_F + ½ log det(1 + S_D 𝒲)`). -/
theorem bareFeynmanGaugeIntegrandSymbol_apply (p' p : EuclideanSpace ℝ (Fin 4)) :
    bareFeynmanGaugeIntegrandSymbol hG p' p =
      feynmanGaugeIntegrandSymbol hG p' p + feynmanGaugeFactorIntegrandSymbol hG p' p := by
  rw [bareFeynmanGaugeIntegrandSymbol, feynmanGaugeIntegrandSymbol,
    feynmanGaugeFactorIntegrandSymbol]
  abel

omit [NeZero N] in
/-- The integrand of `-F_0` is that of `B_F` plus that of the factor, as functions
(`bareFeynmanGaugeIntegrandSymbol_apply`). -/
theorem bareFeynmanGaugeIntegrandSymbol_eq_add :
    bareFeynmanGaugeIntegrandSymbol hG =
      feynmanGaugeIntegrandSymbol hG + feynmanGaugeFactorIntegrandSymbol hG :=
  funext₂ (bareFeynmanGaugeIntegrandSymbol_apply hG)

omit [NeZero N] in
/-- The integrand of `B_F` as a combination of one-loop integrands, as functions. -/
theorem feynmanGaugeIntegrandSymbol_eq :
    feynmanGaugeIntegrandSymbol hG =
      (-1 / 2 : ℝ) • oneLoopSymbol (fun p' ↦ ((Del0 p'.ofLp : ℂ))⁻¹ • 1)
          (bareFeynmanGaugeSymbols hG).s₁ (bareFeynmanGaugeSymbols hG).s₁'
          (bareFeynmanGaugeSymbols hG).s₂ +
        oneLoopSymbol (fun p' ↦ ((Del0 p'.ofLp : ℂ))⁻¹ • 1) (bareGhostSymbols hG).s₁
          (bareGhostSymbols hG).s₁' (bareGhostSymbols hG).s₂ :=
  rfl

omit [NeZero N] in
/-- **The integrand of `B_F` has singularities of degree at most `3`** (in fact `2`): it is a
combination of one-loop integrands of continuous vertex symbols with the propagator `s⁻¹ · 1`
(`VertexSymbols.IsContinuous.isInfiniteVolumeIntegrand_oneLoopSymbol_inv_Del0_smul_one`). -/
theorem isInfiniteVolumeIntegrand_feynmanGaugeIntegrandSymbol :
    IsInfiniteVolumeIntegrand {-1, 0, 1} 3 (feynmanGaugeIntegrandSymbol hG) := by
  have hF := (isContinuous_bareFeynmanGaugeSymbols hG)
    |>.isInfiniteVolumeIntegrand_oneLoopSymbol_inv_Del0_smul_one
  have hΓ := (isContinuous_bareGhostSymbols hG)
    |>.isInfiniteVolumeIntegrand_oneLoopSymbol_inv_Del0_smul_one
  exact (((hF.const_smul (-1 / 2 : ℝ)).add hΓ).mono (by decide)).mono_degree (by norm_num)

/-- **The integrand of the factor has singularities of degree at most `3`** (Supplement
`S-prop:bare-polarisation`, Step 2): the integrand of `-F_0` minus that of `B_F`
(`isInfiniteVolumeIntegrand_bareFeynmanGaugeIntegrandSymbol`,
`isInfiniteVolumeIntegrand_feynmanGaugeIntegrandSymbol`). -/
theorem isInfiniteVolumeIntegrand_feynmanGaugeFactorIntegrandSymbol :
    IsInfiniteVolumeIntegrand {-1, 0, 1} 3 (feynmanGaugeFactorIntegrandSymbol hG) := by
  rw [← add_sub_cancel_left (feynmanGaugeIntegrandSymbol hG)
    (feynmanGaugeFactorIntegrandSymbol hG), ← bareFeynmanGaugeIntegrandSymbol_eq_add]
  exact (isInfiniteVolumeIntegrand_bareFeynmanGaugeIntegrandSymbol hG).sub
    (isInfiniteVolumeIntegrand_feynmanGaugeIntegrandSymbol hG)

/-- **The polarisation `Ψ_F` of the Feynman gauge functional** (Supplement
`S-eq:feynman-functional`, `S-prop:bare-polarisation`, Step 2): the integral
`∫_{[-π, π]^4} 𝓜_{B_F}(ℓ, ξ) d⁴ℓ/(2π)⁴` of the one-loop integrand of `B_F`
(`feynmanGaugeIntegrandSymbol`), the limit of its momentum sums on the tori
(`S-lem:infinite-volume`).  In base phases, as `bareSymbol`. -/
def feynmanGaugeSymbol (ξ : EuclideanSpace ℝ (Fin 4)) : Matrix (Fin 4) (Fin 4) ℂ :=
  infiniteVolumeIntegral (feynmanGaugeIntegrandSymbol hG) ξ

omit [NeZero N] in
/-- **`Ψ_F` is a combination of tadpoles and lattice bubbles** (Supplement
`S-lem:angular-coefficient`, step "Expansion", and `S-eq:bubble`): at a momentum `ξ ≢ 0`,
`Ψ_F(ξ) = -½ (T_v(ξ) - I_{N_v}(ξ)) + (T_gh(ξ) - I_{N_gh}(ξ))`, with the integrals `T` with one
propagator of the fibre traces of the vertices of second order (`latticeTadpole`,
`oneLoopTadpoleNumerator`) and the lattice bubbles `I_N` of the fibre traces of the vertices of
first order (`latticeBubble`, `oneLoopBubbleNumerator`) of the Feynman gauge family `𝐇 + D Dᵀ`
and of the ghost family `Dᵀ D`
(`VertexSymbols.IsContinuous.infiniteVolumeIntegral_oneLoopSymbol_inv_Del0_smul_one`). -/
theorem feynmanGaugeSymbol_eq_tadpole_sub_bubble {ξ : EuclideanSpace ℝ (Fin 4)}
    (hξ : 0 < momentumDist ξ) :
    feynmanGaugeSymbol hG ξ =
      (-1 / 2 : ℝ) • (latticeTadpole (oneLoopTadpoleNumerator (bareFeynmanGaugeSymbols hG).s₂) ξ -
          latticeBubble (oneLoopBubbleNumerator (bareFeynmanGaugeSymbols hG).s₁
            (bareFeynmanGaugeSymbols hG).s₁') ξ) +
        (latticeTadpole (oneLoopTadpoleNumerator (bareGhostSymbols hG).s₂) ξ -
          latticeBubble (oneLoopBubbleNumerator (bareGhostSymbols hG).s₁
            (bareGhostSymbols hG).s₁') ξ) := by
  have hs : (2 : ℝ) < Fintype.card (Fin 4) := by norm_num
  have hF := isContinuous_bareFeynmanGaugeSymbols hG
  have hΓ := isContinuous_bareGhostSymbols hG
  rw [feynmanGaugeSymbol, feynmanGaugeIntegrandSymbol_eq, infiniteVolumeIntegral_add
      ((hF.isInfiniteVolumeIntegrand_oneLoopSymbol_inv_Del0_smul_one.const_smul
        (-1 / 2 : ℝ)).integrableOn_cube hs hξ)
      (hΓ.isInfiniteVolumeIntegrand_oneLoopSymbol_inv_Del0_smul_one.integrableOn_cube hs hξ),
    infiniteVolumeIntegral_smul, hF.infiniteVolumeIntegral_oneLoopSymbol_inv_Del0_smul_one hξ,
    hΓ.infiniteVolumeIntegral_oneLoopSymbol_inv_Del0_smul_one hξ]

/-- **The integral of the integrand of `-F_0` is `Ψ_F` plus the integral of the factor** at the
momenta `ξ ≢ 0` (`bareFeynmanGaugeIntegrandSymbol_eq_add`, both integrands being integrable on the
Brillouin zone). -/
theorem infiniteVolumeIntegral_bareFeynmanGaugeIntegrandSymbol {ξ : EuclideanSpace ℝ (Fin 4)}
    (hξ : 0 < momentumDist ξ) :
    infiniteVolumeIntegral (bareFeynmanGaugeIntegrandSymbol hG) ξ =
      feynmanGaugeSymbol hG ξ +
        infiniteVolumeIntegral (feynmanGaugeFactorIntegrandSymbol hG) ξ := by
  have hs : (3 : ℝ) < Fintype.card (Fin 4) := by norm_num
  rw [bareFeynmanGaugeIntegrandSymbol_eq_add]
  exact infiniteVolumeIntegral_add
    ((isInfiniteVolumeIntegrand_feynmanGaugeIntegrandSymbol hG).integrableOn_cube hs hξ)
    ((isInfiniteVolumeIntegrand_feynmanGaugeFactorIntegrandSymbol hG).integrableOn_cube hs hξ)

end Integrands

/-! ### The bare symbol as an integral -/

section Bare

variable (G : GaugeGroup N) [CompactSpace G.carrier]

/-- **The coset sums of the bare functional are the means of the explicit integrand** (Supplement
`S-sec:symbols`, "Symbols", and `S-prop:bare-polarisation`, Step 2): on the bare tori of large
side, at every label `q ≠ 0` of momentum `p`, the coset sum `K⁻⁴ W_q^* Π_{-F_0} W_q` is the mean
`K⁻⁴ Σ_{p' ∉ ℤp} 𝓜(p', p)` of `𝓜 = bareFeynmanGaugeIntegrandSymbol`
(`isTorusSymbolOf_bareFeynmanGaugeIntegrandSymbol`,
`sum_bareFeynmanGaugeIntegrand_eq_sum_bareFibreIntegrand`). -/
theorem eventually_planeWaveSymbol_bareCosetFunctional_eq_torusMean :
    ∀ᶠ K : ℕ+ in atTop, ∀ q : Site K, q ≠ 0 →
      planeWaveSymbol (bareCosetFunctional G.lieInput_of_compactSpace q) q =
        torusMean (momentumMultiples (torusMomentum q))
          (bareFeynmanGaugeIntegrandSymbol G.lieInput_of_compactSpace · (torusMomentum q)) K :=
  (isTorusSymbolOf_bareFeynmanGaugeIntegrandSymbol G.lieInput_of_compactSpace)
    |>.eventually_torusMean_eq.mono fun K hK q hq ↦ by
      rw [planeWaveSymbol_bareCosetFunctional_eq_sum, hK q hq,
        sum_bareFeynmanGaugeIntegrand_eq_sum_bareFibreIntegrand]

/-- **The bare symbol at the momentum of a label `q₀ ≠ 0` is the integral of the explicit
integrand** (Supplement `S-prop:bare-polarisation`, Step 2, and `S-lem:infinite-volume`):
`Ψ_0(p_{q₀}) = ∫_{[-π, π]^4} 𝓜(ℓ, p_{q₀}) d⁴ℓ/(2π)⁴` for
`𝓜 = bareFeynmanGaugeIntegrandSymbol`, the limit of the coset sums
(`tendsto_bareCosetSymbol`, `IsInfiniteVolumeIntegrand.tendsto_atMomentum_momentum`). -/
theorem bareSymbol_momentum_eq_infiniteVolumeIntegral {K₀ : ℕ} [NeZero K₀] {q₀ : Site K₀}
    (hq₀ : q₀ ≠ 0) :
    bareSymbol G (momentum q₀) =
      infiniteVolumeIntegral (bareFeynmanGaugeIntegrandSymbol G.lieInput_of_compactSpace)
        (torusMomentum q₀) := by
  have := torusSides_momentum_neBot q₀
  refine tendsto_nhds_unique (tendsto_bareCosetSymbol G (momentum q₀)) ?_
  exact (isInfiniteVolumeIntegrand_bareFeynmanGaugeIntegrandSymbol _).tendsto_atMomentum_momentum
    (by norm_num) (f := fun K q ↦ if q = 0 then 0 else
      planeWaveSymbol (bareCosetFunctional G.lieInput_of_compactSpace q) q)
    ((eventually_planeWaveSymbol_bareCosetFunctional_eq_torusMean G).mono
      fun K hK q hq ↦ (ite_eq_right hq).trans (hK q hq)) hq₀

/-- **The bare symbol at the momenta of the tori near `0`** (Supplement
`S-prop:bare-polarisation`, Step 2): at a momentum `ξ ≢ 0` of a torus in `(-π, π]^4`,
`Ψ_0(ξ) = ∫_{[-π, π]^4} 𝓜(ℓ, ξ) d⁴ℓ/(2π)⁴`, `ξ` being the momentum of a label `q₀ ≠ 0`
(`mem_range_torusMomentum_iff`, `bareSymbol_momentum_eq_infiniteVolumeIntegral`). -/
theorem bareSymbol_eq_infiniteVolumeIntegral {ξ : EuclideanSpace ℝ (Fin 4)}
    (hξ : (torusSides {ξ}).NeBot) (hξπ : ∀ μ, -π < ξ μ ∧ ξ μ ≤ π) (hξ0 : ξ ≠ 0) :
    bareSymbol G ξ.ofLp =
      infiniteVolumeIntegral (bareFeynmanGaugeIntegrandSymbol G.lieInput_of_compactSpace) ξ := by
  obtain ⟨K₀, hK₀⟩ := torusSides_neBot_iff.1 hξ
  obtain ⟨q₀, rfl⟩ := mem_range_torusMomentum_iff.2 ⟨hK₀ rfl, hξπ⟩
  have hq₀ : q₀ ≠ 0 := by
    rintro rfl
    exact hξ0 (by ext; simp)
  rw [← momentum_eq_ofLp_torusMomentum, bareSymbol_momentum_eq_infiniteVolumeIntegral G hq₀]

/-- **The bare symbol vanishes at the momenta of the tori which are the momenta of no label
`q ≠ 0`**: there the coset sums vanish, no coset being formed at the label `0`.  (Off the momenta
of the tori the filter `torusSides {ξ}` is trivial and `bareSymbol` is not specified.) -/
theorem bareSymbol_eq_zero_of_forall_momentum_ne {ξ : Fin 4 → ℝ}
    (hξ : (torusSides {WithLp.toLp 2 ξ}).NeBot)
    (hξq : ∀ (K : ℕ+) (q : Site K), q ≠ 0 → momentum q ≠ ξ) :
    bareSymbol G ξ = 0 := by
  have h0 (K : ℕ+) : bareCosetSymbol G K ξ = 0 := by
    refine Finset.sum_eq_zero fun q hq' ↦ ?_
    by_cases hq0 : q = 0
    · simp [hq0]
    · exact absurd (Finset.mem_filter.1 hq').2 (hξq K q hq0)
  exact tendsto_nhds_unique (tendsto_bareCosetSymbol G ξ)
    (tendsto_const_nhds.congr fun K ↦ (h0 K).symm)

/-- **`Ψ_0(0) = 0`**: no label `q ≠ 0` has the momentum `0` (`momentum_eq_zero_iff`). -/
@[simp]
theorem bareSymbol_zero : bareSymbol G 0 = 0 :=
  bareSymbol_eq_zero_of_forall_momentum_ne G (torusSides_neBot (N₀ := 1) (by simp))
    fun _ _ hq h ↦ hq (momentum_eq_zero_iff.1 h)

/-- **The bare polarisation is that of `B_F` plus the integral of the factor** (Supplement
`S-prop:bare-polarisation`, Step 2: "`Ψ_0 - Ψ_F = ∫ I(ℓ, ξ) d⁴ℓ/(2π)⁴`"): at a momentum `ξ ≢ 0` of
a torus in `(-π, π]^4`, `Ψ_0(ξ) = Ψ_F(ξ) + ∫ ½ 𝓜_{1 + S_D 𝒲}(ℓ, ξ) d⁴ℓ/(2π)⁴`. -/
theorem bareSymbol_eq_feynmanGaugeSymbol_add {ξ : EuclideanSpace ℝ (Fin 4)}
    (hξ : (torusSides {ξ}).NeBot) (hξπ : ∀ μ, -π < ξ μ ∧ ξ μ ≤ π) (hξ0 : ξ ≠ 0) :
    bareSymbol G ξ.ofLp = feynmanGaugeSymbol G.lieInput_of_compactSpace ξ +
      infiniteVolumeIntegral (feynmanGaugeFactorIntegrandSymbol G.lieInput_of_compactSpace) ξ := by
  have hd : 0 < momentumDist ξ := by
    rw [momentumDist_of_mem_cube fun μ ↦ abs_le.2 ⟨(hξπ μ).1.le, (hξπ μ).2⟩]
    exact norm_pos_iff.2 hξ0
  rw [bareSymbol_eq_infiniteVolumeIntegral G hξ hξπ hξ0,
    infiniteVolumeIntegral_bareFeynmanGaugeIntegrandSymbol _ hd]

end Bare

/-! ### The two steps of the reduction to the bubbles -/

section Steps

variable (G : GaugeGroup N) [CompactSpace G.carrier]

open BubbleNumerator

/-- **Step 3: `Ψ_0 - Ψ_F = O(|ξ|²)`** (Supplement `S-prop:bare-polarisation`, Step 3: "So
`Ψ_0 - Ψ_F = O(|ξ|²)` for `|ξ| ≤ ξ_0`"): the integral of the integrand of the factor
`½ log det(1 + S_D 𝒲)` is `O(|ξ|²)` as `ξ → 0`, `ξ ≠ 0`.

The source bounds the five terms of `I(ℓ, ξ)` (Step 2) in the inner region `|ℓ| < 2|ξ|`, splits
the outer region into `I_quad = O(|ξ|⁴ a⁻⁶)` and `I_lin = θ₁(ℓ, ξ)[b̂, Ĵ₁]` with
`|Ĵ₁| ≤ C|ξ|²`, bounds `θ₁(ℓ, ξ) - θ₁(ℓ, 0)` by `C|ξ| a⁻⁵`, and writes `θ₁(ℓ, 0)` as a total
derivative `Σ C_μν ∂_{ℓ_μ} Φ_ν(ℓ)` whose integral over the outer region is a boundary term on the
sphere `a = 2|ξ|`, bounded.  The source's bounds `|𝐇₁| ≤ C(a + a')` and `|(DᵀD)₁| ≤ C(a + a')`
enter here.  The Lean integrand is read off the symmetric vertex, with the third singular point
`ℓ ≡ ξ` (`feynmanGaugeFactorIntegrandSymbol`), not the source's `I(ℓ, ξ)`; the two integrals agree:
both are `Ψ_0 - Ψ_F` at the momenta of the tori (`bareSymbol_eq_feynmanGaugeSymbol_add` for the
Lean integrand, Step 2 for the source's), and both are continuous off `0`
(`continuousOn_infiniteVolumeIntegral`), where the momenta of the tori are dense.  The statement
holds for every compact `G`, simple or not: Steps 2 and 3 use only `Tr ad X = 0`.

The proof is that of the source: the source's integrand has a splitting into an inner part, an
outer remainder and total derivatives with the bounds of Step 3
(`exists_quadraticInfraredSplitting_feynmanGaugeFactor`, **sorried**), and the integral of an
integrand with such a splitting is `O(|ξ|²)`
(`QuadraticInfraredSplitting.isBigO_infiniteVolumeIntegral`,
`isBigO_infiniteVolumeIntegral_oneLoopSymbol_bareFeynmanGaugeFactorSymbols`). -/
theorem isBigO_infiniteVolumeIntegral_feynmanGaugeFactorIntegrandSymbol :
    (fun ξ ↦ infiniteVolumeIntegral
        (feynmanGaugeFactorIntegrandSymbol G.lieInput_of_compactSpace) ξ)
      =O[𝓝[≠] 0] fun ξ ↦ ‖ξ‖ ^ 2 :=
  isBigO_infiniteVolumeIntegral_oneLoopSymbol_bareFeynmanGaugeFactorSymbols G

/-- **`Ψ_F` is the combination of the two bubbles of `B_F`, up to `O(|ξ|²)`** (Supplement
`S-lem:angular-coefficient`, step "Expansion", with `S-eq:chart-change`; `S-eq:bubble`; the remark
after `S-lem:angular-coefficient`: "The affine part of `Ψ_F` vanishes"): as `ξ → 0`, `ξ ≠ 0`,
`Ψ_F(ξ) = 2κ (¼ (I_v(ξ) - I_v(0)) - ½ (I_gh(ξ) - I_gh(0))) + O(|ξ|²)`, with the bubbles `I_v`,
`I_gh` of the numerators `vectorBubbleNumerator` and `ghostBubbleNumerator`.

The factor `2` is that of the polarisation, twice the part of second order
(`¼ Tr(G V¹_v G V¹_v) - ½ Tr(G V¹_gh G V¹_gh)`, step "Expansion"); the constant terms `I(0)` and
the one-propagator terms make up the affine part of `Ψ_F`, which vanishes.  `Ψ_F` is in base
phases, as `bareSymbol`, while `I_v` and `I_gh` are in the midpoint phases of the source: the
Lean bubble numerators are `D(ξ) N D(ξ)*` with `D(ξ) = diag(e^{iξ_μ/2})`, and these phases change
`Ψ_F` by `O(|ξ|²)` only: `D(ξ) - 1 = O(|ξ|)` and `I(ξ) - I(0) = O(|ξ|² ln(1/|ξ|))`, so that
conjugating `I(ξ) - I(0)` by `D(ξ)` costs `o(|ξ|²)`, while the constants `D(ξ) I(0) D(ξ)*` belong
to the affine part of `Ψ_F` in base phases, which vanishes.

The integrand of `B_F` is, for each of its two families, a tadpole minus a lattice bubble whose
numerator is the fibre trace of the vertices of first order
(`VertexSymbols.IsContinuous.infiniteVolumeIntegral_oneLoopSymbol_inv_Del0_smul_one`); the bubbles
have, after the change of chart and of phases, the quadratic parts of the vertex symbols
`vectorVertexSymbol` and `ghostVertexSymbol`, so that by the infrared lemma they give
`I(ξ) - I(0)` up to `O(|ξ|²)`; the tadpoles (smooth in `ξ`, `S-lem:infrared`, last assertion) and
the constants `I(0)` form the affine part of `Ψ_F`, which vanishes.

**Sorried**: the identification of the vertices of the Lean families with the vertex symbols, and
the vanishing of the affine part, are not formalised. -/
theorem feynmanGaugeSymbol_sub_feynmanBubbles_isBigO [ConnectedSpace G.carrier]
    (hsimple : G.IsSimple) :
    (fun ξ : EuclideanSpace ℝ (Fin 4) ↦ feynmanGaugeSymbol G.lieInput_of_compactSpace ξ -
      (2 * killingConstant G.lieInput_of_compactSpace) •
        ((4 : ℝ)⁻¹ •
            (latticeBubble vectorBubbleNumerator ξ - latticeBubble vectorBubbleNumerator 0) -
          (2 : ℝ)⁻¹ •
            (latticeBubble ghostBubbleNumerator ξ - latticeBubble ghostBubbleNumerator 0)))
      =O[𝓝[≠] 0] fun ξ ↦ ‖ξ‖ ^ 2 := by
  -- the integrand of `B_F` is a tadpole minus a lattice bubble for each of its two families
  have _ := @feynmanGaugeSymbol_eq_tadpole_sub_bubble N G G.lieInput_of_compactSpace
  sorry

end Steps

end CoreLean.WilsonLoop
