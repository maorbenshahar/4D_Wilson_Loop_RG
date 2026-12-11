import CoreLean.WilsonLoop.Core.LevelSums
import CoreLean.WilsonLoop.Core.ZeroCoupling

/-!
# The total of the Gaussian factors

Supplement `S-prop:gaussian-total`: on a torus of the chain `𝔗_∞` which admits the step `k`, the
symbol of the polarisation of `ℒ_k(B) = Σ_{j<k} log Z^{(j)}(U_k(e^{iB})) + const` is
`Φ_k Δ̂_k(p)`, `Φ_k = Σ_{j=1}^k b_j`, up to `C_G + ε_k(p)`.  The Supplement proves it in three
steps, which are here named theorems:

* **the reduction** (`S-lem:level-lift`(iv),(v)): the difference of the two polarisations is the
  sum over the levels `j ≤ k` of the forms `R_j = Π_j - b_j Π^a_j` of the levels, read on the fields
  `V_j = a_j Q_j H_k B` (`polarisationSymbol_gaussianTotal_sub_eq_sum_symbolForm`, from
  `polarisationSymbol_gaussianTotal_eq_sum_symbolForm` and
  `star_dotProduct_minimalSymbol_mulVec_eq_symbolForm`);
* **the symbols** `r_j` of the `R_j` have the relations `S-eq:level-symbols` with `α = 1/4`
  (`polarisationSymbol_levelFunction_annihilates`, `exists_norm_levelSymbol_le`);
* **the sum** over the levels (`S-lem:level-sums`, `norm_sum_symbolForm_levelField_le`).

## Main definitions

* `ZeroCouplingSetting.chainNormalisationAt P n m j`: `Z^{(j)}`, `j ≤ n`, on the torus `𝕋_m` of
  the chain for the step `n + 1`.
* `ZeroCouplingSetting.gaussianTotal P n m`: `B ↦ Σ_{j ≤ n} log Z^{(j)}(U_{n+1}(e^{iB}))`, the
  function `ℒ_{n+1}` of `S-prop:gaussian-total` up to a constant.
* `ZeroCouplingSetting.levelFunction P n m j`: `f_{j+1}(B') = log Z^{(j)}(U_{j+1}(e^{iB'}))` on
  the fields `B'` of the level `j + 1` (`S-lem:level-lift`(iv) for `F = log Z^{(j)}`).
* `ZeroCouplingSetting.levelSymbol P n m j`: the symbol
  `r_{j+1}(θ) = Π̂_{j+1}(θ) - b_{j+1} Δ̂_{j+1}(θ)` of the form `R_{j+1}` of the level `j + 1`.

## Main statements

* `polarisation_levelFunction_bondGradient`, `levelFunction_comp_translateBond`,
  `contDiffAt_levelFunction`: the polarisations of the levels vanish on the gradients (Core
  `prop:polarisation`(iii)), the functionals of the levels are invariant under the translations
  and of class `C²` (sorried).
* `polarisationSymbol_levelFunction_annihilates`: `Π̂_{j+1}(θ) v(θ) = 0 = v(θ)^* Π̂_{j+1}(θ)`, the
  first two relations `S-eq:level-symbols`, from the three (`polarisationSymbol_annihilates`).
* `exists_norm_levelSymbol_le_cube`: `‖r_{j+1}(θ)‖ ≤ C |θ|³ + ε_𝕋` (sorried), and
  `exists_norm_levelSymbol_le`: `‖r_{j+1}(θ)‖ ≤ C_R |θ|^{5/2} + ε_𝕋`, the third relation.
* `polarisationSymbol_gaussianTotal_eq_sum_symbolForm`: `S-lem:level-lift`(iv) for the Gaussian
  total, read on the symbols (sorried); `polarisationSymbol_gaussianTotal_sub_eq_sum_symbolForm`:
  the reduction, from it and `S-lem:level-lift`(v) on the symbols
  (`star_dotProduct_minimalSymbol_mulVec_eq_symbolForm`).
* `exists_gaussianTotal_symbol_sub_le`: **`S-prop:gaussian-total`**, from the three and
  `S-lem:level-sums`.

## Implementation notes

* **Indices.**  `Z^{(j)}` is the normalisation of the step from the scale `j` to `j + 1`, so that
  the source's level `j + 1` carries the functional `log Z^{(j)}(U_{j+1}(e^{iB'}))` and the
  coefficient `b_{j+1} = zeroCouplingCoeff P j`; the levels are indexed by `j : Fin (n + 1)`.
* **The family of order zero.**  The source's `Π_{j+1}` is the polarisation of the family
  `𝐄^{(j+1)}_0`; by [WL] `lem:zero-coupling-family`, `Σ_z 𝐄^{(j+1)}_0(U_{j+1}(e^{iB'}), z)` is
  `log Z^{(j)}(U_{j+1}(e^{iB'}))` up to a constant, which has the same polarisation
  (`polarisationSymbol_add_const`).  `levelFunction` is that function.
* **The action.**  The symbol of the polarisation `Π^a_{j+1}` of the action at the scale `j + 1` is
  `Δ̂_{j+1}` (Core `lem:action-coefficient`(i), `prop:momentum-space`(iv)), taken in its closed form
  `minimalSymbol`, as in the statement of `S-prop:gaussian-total`.
* **Norms.**  `‖r(θ)‖` is the operator norm of `ℂ^4` (`Matrix.Norms.L2Operator`).
* **Amplitudes.**  The source's amplitudes are `b ∈ (𝔤^c)^4` with `‖b‖² = Σ_μ tr(b_μ^* b_μ)`.  The
  symbols are matrices of trace-form coefficients (`polarisationKernel`), so the source's form is
  `Σ_a star c^a ⬝ᵥ Π̂ c^a` over the components `c^a ∈ ℂ^4` of `b` in an orthonormal basis of `𝔤`;
  the estimates for every `c ∈ ℂ^4` with `‖c‖² = Σ_μ |c_μ|²` are therefore equivalent to the
  source's.

## References

* Supplement `S-prop:gaussian-total`, `S-lem:level-lift`, `S-lem:level-sums`,
  `S-lem:alias-summability`, `S-lem:zero-order-family`, `S-eq:symbol-plane-wave`.
* [WL] `lem:zero-coupling-family`, `lem:infinite-volume`(iii).
* Core `prop:polarisation`, `lem:action-coefficient`, `lem:minimal-sums`.
-/

open Filter Matrix CoreLean.MomentumSymbols CoreLean.MomentumMinimal
open scoped Topology Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

namespace ZeroCouplingSetting

open _root_.CoreLean.GaugeGroup

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}
  (P : ZeroCouplingSetting G L)

/-- `Z^{(j)}` for `j ≤ n` on the torus `𝕋_m` of the chain for the step `n + 1`
(`gaussianNormalisation`, [WL] `eq:gaussian-normalisation`), at the numbers of the setting: the
normalisation of the step from the scale `j` to `j + 1`, at a configuration of the fine lattice of
the same torus.  At `j = n` it is `chainNormalisation` (`chainNormalisationAt_self`). -/
abbrev chainNormalisationAt (n m j : ℕ) (hj : j ≤ n) (U : Config N (P.chainScales n m).size) :
    ℝ :=
  gaussianNormalisation G.lieInput_of_compactSpace (P.chainScales n m) P.e
    Scales.le_mT_torusChain P.R P.r j (Nat.succ_le_succ hj) U

theorem chainNormalisationAt_self (n m : ℕ) :
    P.chainNormalisationAt n m n le_rfl = P.chainNormalisation n m :=
  rfl

/-- **The Gaussian total** `B ↦ Σ_{j ≤ n} log Z^{(j)}(U_{n+1}(e^{iB}))` on the torus `𝕋_m` of the
chain (Supplement `S-prop:gaussian-total`: `ℒ_k(B) = Σ_{j<k} log Z^{(j)}(U_k(e^{iB})) + const`
for `k = n + 1`; the constant does not change the polarisation, `polarisationSymbol_add_const`).
Its last term is `F_m = chainFunction` (`gaussianTotal_eq`). -/
def gaussianTotal (n m : ℕ)
    (B : Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) → LieSpace G.lieInput_of_compactSpace) :
    ℝ :=
  ∑ j : Fin (n + 1), Real.log (P.chainNormalisationAt n m j j.is_le (P.chainMinimiser n m B))

/-- The Gaussian total is the sum of the earlier steps and `F_m = log Z^{(n)}(U_{n+1}(e^{iB}))`. -/
theorem gaussianTotal_eq (n m : ℕ)
    (B : Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) → LieSpace G.lieInput_of_compactSpace) :
    P.gaussianTotal n m B =
      ∑ j : Fin n, Real.log (P.chainNormalisationAt n m j j.is_lt.le (P.chainMinimiser n m B)) +
        P.chainFunction n m B := by
  rw [gaussianTotal, Fin.sum_univ_castSucc]
  rfl

/-- **The functional of the level `j + 1`** on the torus `𝕋_m` of the chain for the step `n + 1`:
`f_{j+1}(B') = log Z^{(j)}(U_{j+1}(e^{iB'}))` for the fields `B'` of `T^{(j+1)}`
(`zeroCouplingFunction` on the same torus; Supplement `S-lem:level-lift`(iv) with
`F = log Z^{(j)}`).  Its polarisation is the source's `Π_{j+1}` (implementation notes).  At
`j = n` it is `F_m = chainFunction` (`levelFunction_last`). -/
def levelFunction (n m : ℕ) (j : Fin (n + 1)) :
    (Fin 4 × Site ((P.chainScales n m).cellNum (j + 1)) → LieSpace G.lieInput_of_compactSpace) →
      ℝ :=
  zeroCouplingFunction P.isLogRadius G.lieInput_of_compactSpace (P.chainScales n m) P.e
    Scales.le_mT_torusChain P.R P.K.a₀v P.K.a₁v j (Nat.succ_le_succ j.is_le)

theorem levelFunction_last (n m : ℕ) : P.levelFunction n m (Fin.last n) = P.chainFunction n m :=
  rfl

/-- **The symbol `r_{j+1}` of the form of the level `j + 1`** (the proof of Supplement
`S-prop:gaussian-total`, "The symbols"): `R_{j+1} = Π_{j+1} - b_{j+1} Π^a_{j+1}` has the symbol
`r_{j+1}(θ) = Π̂_{j+1}(θ) - b_{j+1} Δ̂_{j+1}(θ)` at the momenta `θ` of `T^{(j+1)}` (in its units),
with the symbol `Π̂_{j+1}` of the polarisation of the functional of the level (`levelFunction`), the
coefficient `b_{j+1} = zeroCouplingCoeff P j` and the symbol `Δ̂_{j+1}` of the action at the
scale `j + 1` (`minimalSymbol`, `2r + 1 = L^{j+1}`). -/
def levelSymbol (n m : ℕ) (j : Fin (n + 1)) (θ : Site ((P.chainScales n m).cellNum (j + 1))) :
    Matrix (Fin 4) (Fin 4) ℂ :=
  polarisationSymbol (P.levelFunction n m j) (planeWave θ) -
    (zeroCouplingCoeff P j : ℂ) • minimalSymbol (Blocks.half L (j + 1)) (momentum θ)

end ZeroCouplingSetting

open _root_.CoreLean.GaugeGroup

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}

/-! ### The symbols of the levels -/

/-- **The polarisations of the levels vanish on the gradients** (Core `prop:polarisation`(iii), for
the family `𝐄^{(j+1)}_0` of the level, which is a family of regular terms by
`S-lem:zero-order-family`; the input of the proof of Supplement `S-prop:gaussian-total`, "The
symbols"): in the regime, on every torus of the chain which admits the step `n + 1`, the
polarisation of the functional of every level `j + 1 ≤ n + 1` has `Π_{j+1}(dλ, B) = 0`. -/
theorem polarisation_levelFunction_bondGradient [ConnectedSpace G.carrier]
    (hsimple : G.IsSimple) :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ n m : ℕ,
      (P.chainScales n m).AdmitsStep (L ^ P.e) (n + 1) →
        ∀ (j : Fin (n + 1)) (l : Site ((P.chainScales n m).cellNum (j + 1)) →
          LieSpace G.lieInput_of_compactSpace) B,
          polarisation (P.levelFunction n m j) (bondGradient _ l) B = 0 := by
  sorry

/-- **The functionals of the levels are invariant under the translations** near `0` (Core
`prop:polarisation`(ii) for the translations, at every level `j + 1 ≤ n + 1` of the chain for the
step `n + 1`).  At the last level `j = n` this is `zeroCouplingFunction_comp_translateBond`; the
other levels need either the same proof at the step `j + 1` on the torus of the step `n + 1`, or
the re-indexing of the functionals between the chains (ledger row 430). -/
theorem levelFunction_comp_translateBond :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ n m : ℕ,
      (P.chainScales n m).AdmitsStep (L ^ P.e) (n + 1) →
        ∀ (j : Fin (n + 1)) (a : Site ((P.chainScales n m).cellNum (j + 1))),
          P.levelFunction n m j ∘ permField _ (translateBond a) 1 =ᶠ[𝓝 0]
            P.levelFunction n m j := by
  sorry

/-- **The functionals of the levels are of class `C²` at `0`**, in the regime, at every level
`j + 1 ≤ n + 1` of the chain for the step `n + 1`.  At the last level `j = n` this is
`contDiffAt_zeroCouplingFunction`; the other levels need the same proof at the step `j + 1` on the
torus of the step `n + 1` (or the re-indexing of ledger row 430). -/
theorem contDiffAt_levelFunction [ConnectedSpace G.carrier] :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ n m : ℕ,
      (P.chainScales n m).AdmitsStep (L ^ P.e) (n + 1) →
        ∀ j : Fin (n + 1), ContDiffAt ℝ 2 (P.levelFunction n m j) 0 := by
  sorry

/-- **The polarisations of the levels annihilate the gradients** (the proof of Supplement
`S-prop:gaussian-total`, "The symbols", the first two relations `S-eq:level-symbols` for `Π_{j+1}`):
in the regime, on every torus of the chain which admits the step `n + 1`, the symbol of the
polarisation of the functional of every level `j + 1 ≤ n + 1` has
`Π̂_{j+1}(θ) v(θ) = 0` and `v(θ)^* Π̂_{j+1}(θ) = 0`, `v(θ) = (e^{iθ_μ} - 1)_μ`: from the vanishing
on the gradients, the translation invariance and the symmetry (`polarisationSymbol_annihilates`). -/
theorem polarisationSymbol_levelFunction_annihilates [ConnectedSpace G.carrier]
    (hsimple : G.IsSimple) :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ n m : ℕ,
      (P.chainScales n m).AdmitsStep (L ^ P.e) (n + 1) →
        ∀ (j : Fin (n + 1)) (θ : Site ((P.chainScales n m).cellNum (j + 1))),
          (polarisationSymbol (P.levelFunction n m j) (planeWave θ)).Annihilates
            (d1sym (momentum θ)) := by
  filter_upwards [polarisation_levelFunction_bondGradient hsimple, levelFunction_comp_translateBond,
    contDiffAt_levelFunction] with P hgrad htr hC n m h j θ
  rw [← gradientSymbol_planeWave_eq_d1sym]
  exact polarisationSymbol_annihilates (hC n m h j) (htr n m h j) (hgrad n m h j) _

/-- **The symbols of the levels are small at small momenta** (the proof of Supplement
`S-prop:gaussian-total`, "The symbols", the third relation `S-eq:level-symbols` before its
weakening to `α = 1/4`): in the regime there are a number `C ≥ 0` and numbers `ε(m) ≥ 0`,
`ε(m) → 0` along the chain, such that on every torus `𝕋_m` of the chain which admits the step
`n + 1`, at every level `j + 1 ≤ n + 1` and every momentum `θ ≠ 0` of `T^{(j+1)}`,
`‖r_{j+1}(θ)‖ ≤ C |θ|³ + ε(m)`.  The source's `C = (16/3) C' Σ_n |n|_∞³ e^{-δ_R |n|_∞}` and
`ε_𝕋 = 4(1 + 4π + 8π²) ε'` depend on the constants of the construction only and on the side of the
torus in the units of `T^{(k)}`, which is `2L^{e+m+1}` for every step; the proof expands
`e^{iθ·n}` to the second order, with the decay of the kernels (Core `prop:polarisation`(i),
`lem:action-coefficient`(ii), `S-lem:zero-order-family`) and their moments of the orders `0, 1, 2`
(Core `eq:polarisation-moments`, `lem:action-coefficient`(iii), [WL] `lem:infinite-volume`(iii)).
The moments of the level `j + 1` on the torus of the step `n + 1` are compared with
`b_{j+1} = zeroCouplingCoeff P j`, which is defined on the chain of the step `j + 1`: this needs the
re-indexing of the functionals between the chains (ledger row 430, the same torus with
`m' = m + n - j`). -/
theorem exists_norm_levelSymbol_le_cube [ConnectedSpace G.carrier] (hsimple : G.IsSimple) :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∃ C : ℝ, 0 ≤ C ∧ ∃ ε : ℕ → ℝ,
      Tendsto ε atTop (𝓝 0) ∧ (∀ m, 0 ≤ ε m) ∧ ∀ n m : ℕ,
        (P.chainScales n m).AdmitsStep (L ^ P.e) (n + 1) →
          ∀ (j : Fin (n + 1)) (θ : Site ((P.chainScales n m).cellNum (j + 1))), θ ≠ 0 →
            ‖P.levelSymbol n m j θ‖ ≤ C * (∑ μ, momentum θ μ ^ 2) ^ (3 / 2 : ℝ) + ε m := by
  sorry

/-- `|θ|³ ≤ (2π)^{1/2} |θ|^{5/2}` on the momenta, `|θ| ≤ 2π`. -/
theorem sum_momentum_sq_rpow_three_halves_le {K : ℕ} [NeZero K] (θ : Site K) :
    (∑ μ, momentum θ μ ^ 2) ^ (3 / 2 : ℝ) ≤
      (4 * Real.pi ^ 2) ^ (1 / 4 : ℝ) * (∑ μ, momentum θ μ ^ 2) ^ (5 / 4 : ℝ) := by
  set s := ∑ μ, momentum θ μ ^ 2
  have hs : 0 ≤ s := by positivity
  have hs₁ : s ≤ 4 * Real.pi ^ 2 := by
    calc s ≤ ∑ _μ : Fin 4, Real.pi ^ 2 := Finset.sum_le_sum fun μ _ ↦ by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_momentum_le θ μ) 2
      _ = 4 * Real.pi ^ 2 := by simp
  rw [show (3 / 2 : ℝ) = 1 / 4 + 5 / 4 by norm_num, Real.rpow_add' hs (by norm_num)]
  gcongr

/-- **The third relation `S-eq:level-symbols` with `α = 1/4`** (the proof of Supplement
`S-prop:gaussian-total`, "The symbols"): `‖r_{j+1}(θ)‖ ≤ C_R |θ|^{5/2} + ε(m)` with
`C_R = (2π)^{1/2} C`, from `exists_norm_levelSymbol_le_cube` and `|θ| ≤ 2π`. -/
theorem exists_norm_levelSymbol_le [ConnectedSpace G.carrier] (hsimple : G.IsSimple) :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∃ CR : ℝ, 0 ≤ CR ∧ ∃ ε : ℕ → ℝ,
      Tendsto ε atTop (𝓝 0) ∧ (∀ m, 0 ≤ ε m) ∧ ∀ n m : ℕ,
        (P.chainScales n m).AdmitsStep (L ^ P.e) (n + 1) →
          ∀ (j : Fin (n + 1)) (θ : Site ((P.chainScales n m).cellNum (j + 1))), θ ≠ 0 →
            ‖P.levelSymbol n m j θ‖ ≤ CR * (∑ μ, momentum θ μ ^ 2) ^ (5 / 4 : ℝ) + ε m := by
  filter_upwards [exists_norm_levelSymbol_le_cube hsimple] with P hP
  obtain ⟨C, hC, ε, hε, hε₀, hbd⟩ := hP
  refine ⟨C * (4 * Real.pi ^ 2) ^ (1 / 4 : ℝ), by positivity, ε, hε, hε₀,
    fun n m h j θ hθ ↦ (hbd n m h j θ hθ).trans ?_⟩
  rw [mul_assoc]
  gcongr
  exact sum_momentum_sq_rpow_three_halves_le θ

/-- **The symbols of the levels have the relations `S-eq:level-symbols`** with `α = 1/4`, in the
regime: the first two from `polarisationSymbol_levelFunction_annihilates` and the same relations of
`Δ̂` (`minimalSymbol_annihilates`), the third from `exists_norm_levelSymbol_le`. -/
theorem exists_isLevelSymbol_levelSymbol [ConnectedSpace G.carrier] (hsimple : G.IsSimple) :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∃ CR : ℝ, 0 ≤ CR ∧ ∃ ε : ℕ → ℝ,
      Tendsto ε atTop (𝓝 0) ∧ (∀ m, 0 ≤ ε m) ∧ ∀ n m : ℕ,
        (P.chainScales n m).AdmitsStep (L ^ P.e) (n + 1) → ∀ j : Fin (n + 1),
          IsLevelSymbol (P.levelSymbol n m j) (1 / 4) CR (ε m) := by
  filter_upwards [polarisationSymbol_levelFunction_annihilates hsimple,
    exists_norm_levelSymbol_le hsimple] with P htr hbd
  obtain ⟨CR, hCR, ε, hε, hε₀, hbd⟩ := hbd
  refine ⟨CR, hCR, ε, hε, hε₀, fun n m h j ↦ ⟨fun θ ↦ ?_, fun θ hθ ↦ ?_⟩⟩
  · exact (htr n m h j θ).sub ((minimalSymbol_annihilates _ _).smul _)
  · convert hbd n m h j θ hθ using 3
    norm_num

/-! ### The reduction to the levels -/

/-- **The Gaussian total, read on the levels** (the proof of Supplement `S-prop:gaussian-total`,
"The reduction" and "The symbols", from `S-lem:level-lift`(iv)): in the regime, on every torus
`𝕋_m` of the chain which admits the step `n + 1`, for every momentum `q ≠ 0` of `T^{(n+1)}` and
every amplitude `c`, `star c ⬝ᵥ Π̂(p) c = |T^{(n+1)}|⁻¹ Σ_{j ≤ n} Π_{j+1}(V_{j+1})`, with the forms
of the symbols `Π̂_{j+1}` of the polarisations of the functionals of the levels (`symbolForm`,
`levelFunction`) and the fields `V_{j+1} = a_{j+1} Q_{j+1} H_{n+1} B` of the plane wave
`B = c e^{ip·y}` (`levelField`).

The source: `Σ_z 𝐄^{(j+1)}_0(U_{n+1}(e^{iB}), z) = 𝗌_{j+1}(B_{j+1}(B))` (`S-lem:level-lift`(i),
Core `lem:minimal-sums`), whose first derivative vanishes (the centre of `𝔤` is trivial) and whose
second derivative `Π_{j+1}` vanishes on the gradients (Core `prop:polarisation`(iii)); so
`S-lem:level-lift`(iv) gives `Π_ℒ(B₁, B₂) = Σ_j Π_{j+1}(V_{j+1}(B₁), V_{j+1}(B₂))`, and at
`B₁ = B^*`, `B₂ = B` the two sides are read on the symbols (`S-eq:symbol-plane-wave` on
`T^{(n+1)}` and on `T^{(j+1)}`; the fields of the levels have no zero mode, `levelField_zero`).
The statement composes these steps with the identification of the field
`a_{j+1} Q_{j+1} H_{n+1} B` up to a gradient with `levelField` (`S-lem:alias-summability`(ii), Core
`eq:average-symbols`); the Landau operator `H_{n+1}`, the averages `Q_{j+1}` and the maps `B_{j+1}`
of `S-lem:level-lift` are not yet defined on our lattice, which a split of this statement into the
parts of `S-lem:level-lift` needs. -/
theorem polarisationSymbol_gaussianTotal_eq_sum_symbolForm [ConnectedSpace G.carrier]
    (hsimple : G.IsSimple) :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ n m : ℕ,
      (P.chainScales n m).AdmitsStep (L ^ P.e) (n + 1) →
        ∀ q : Site ((P.chainScales n m).cellNum (n + 1)), q ≠ 0 → ∀ c : Fin 4 → ℂ,
          star c ⬝ᵥ (polarisationSymbol (P.gaussianTotal n m) (planeWave q) *ᵥ c) =
            (((P.chainScales n m).cellNum (n + 1) : ℂ) ^ 4)⁻¹ *
              ∑ j : Fin (n + 1),
                symbolForm (fun θ ↦ polarisationSymbol (P.levelFunction n m j) (planeWave θ))
                  (levelField (P.chainScales n m) (n + 1) (j + 1) q c) := by
  sorry

/-- **The reduction to the levels** (the proof of Supplement `S-prop:gaussian-total`, "The
reduction", from `S-lem:level-lift`(iv),(v)): in the regime, on every torus `𝕋_m` of the chain
which admits the step `n + 1`, for every momentum `q ≠ 0` of `T^{(n+1)}` and every amplitude `c`,
`star c ⬝ᵥ (Π̂(p) - Φ_{n+1} Δ̂_{n+1}(p)) c = |T^{(n+1)}|⁻¹ Σ_{j ≤ n} R_{j+1}(V_{j+1})`, with the
forms `R_{j+1}` of the symbols `r_{j+1}` (`symbolForm`, `levelSymbol`) and the fields `V_{j+1}` of
the plane wave `B = c e^{ip·y}` (`levelField`): the Gaussian total read on the levels
(`polarisationSymbol_gaussianTotal_eq_sum_symbolForm`, `S-lem:level-lift`(iv)) minus the action
read on the levels (`star_dotProduct_minimalSymbol_mulVec_eq_symbolForm`, `S-lem:level-lift`(v)),
the form being linear in the symbol. -/
theorem polarisationSymbol_gaussianTotal_sub_eq_sum_symbolForm [ConnectedSpace G.carrier]
    (hsimple : G.IsSimple) :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ n m : ℕ,
      (P.chainScales n m).AdmitsStep (L ^ P.e) (n + 1) →
        ∀ q : Site ((P.chainScales n m).cellNum (n + 1)), q ≠ 0 → ∀ c : Fin 4 → ℂ,
          star c ⬝ᵥ ((polarisationSymbol (P.gaussianTotal n m) (planeWave q) -
              (∑ j ∈ Finset.range (n + 1), zeroCouplingCoeff P j) •
                minimalSymbol (Blocks.half L (n + 1)) (momentum q)) *ᵥ c) =
            (((P.chainScales n m).cellNum (n + 1) : ℂ) ^ 4)⁻¹ *
              ∑ j : Fin (n + 1), symbolForm (P.levelSymbol n m j)
                (levelField (P.chainScales n m) (n + 1) (j + 1) q c) := by
  filter_upwards [polarisationSymbol_gaussianTotal_eq_sum_symbolForm hsimple]
    with P hPi n m h q hq c
  have hDelta (j : Fin (n + 1)) :
      star c ⬝ᵥ (minimalSymbol (Blocks.half L (n + 1)) (momentum q) *ᵥ c) =
      (((P.chainScales n m).cellNum (n + 1) : ℂ) ^ 4)⁻¹ *
        symbolForm (fun θ ↦ minimalSymbol (Blocks.half L (j + 1)) (momentum θ))
        (levelField (P.chainScales n m) (n + 1) (j + 1) q c) :=
    star_dotProduct_minimalSymbol_mulVec_eq_symbolForm (P.chainScales n m) (Nat.le_add_left 1 j)
      (Nat.succ_le_succ j.is_le) (Nat.le_add_left _ _) hq c
  have hr (j : Fin (n + 1)) : P.levelSymbol n m j =
      (fun θ ↦ polarisationSymbol (P.levelFunction n m j) (planeWave θ)) -
        (zeroCouplingCoeff P j : ℂ) • fun θ ↦ minimalSymbol (Blocks.half L (j + 1)) (momentum θ) :=
    rfl
  have hX : star c ⬝ᵥ (((∑ j ∈ Finset.range (n + 1), zeroCouplingCoeff P j) •
      minimalSymbol (Blocks.half L (n + 1)) (momentum q)) *ᵥ c) =
      (((P.chainScales n m).cellNum (n + 1) : ℂ) ^ 4)⁻¹ *
        ∑ j : Fin (n + 1), (zeroCouplingCoeff P j : ℂ) *
          symbolForm (fun θ ↦ minimalSymbol (Blocks.half L (j + 1)) (momentum θ))
            (levelField (P.chainScales n m) (n + 1) (j + 1) q c) := by
    rw [smul_mulVec, dotProduct_smul, ← Fin.sum_univ_eq_sum_range (fun j ↦ zeroCouplingCoeff P j),
      Finset.sum_smul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hDelta j, Complex.real_smul]
    ring
  rw [sub_mulVec, dotProduct_sub, hPi n m h q hq c, hX]
  simp only [hr, symbolForm_sub, symbolForm_smul, Finset.sum_sub_distrib, mul_sub]

/-- **(a) The Gaussian total** (Supplement `S-prop:gaussian-total`): in the regime, there are a
number `C_G ≥ 0` and numbers `ε(m) → 0` along the chain, both independent of the step, such that
for every step `n + 1`
`|star c ⬝ᵥ (Π̂(p) - Φ_{n+1} Δ̂_{n+1}(p)) c| ≤ (C_G + L^{2(n+1)} ε(m)/|p|²) |c|²`
on every torus `𝕋_m` of the chain which admits the step, for every momentum `p ≠ 0` of `T^{(n+1)}`
and every amplitude `c ∈ ℂ^4`.  Here `Π̂(p)` is the symbol of the polarisation of the Gaussian total
`Σ_{j ≤ n} log Z^{(j)}(U_{n+1}(e^{iB}))` (`gaussianTotal`, `polarisationSymbol`) at the plane wave
of `p`, `Φ_{n+1} = Σ_{j=1}^{n+1} b_j` (`zeroCouplingCoeff P j = b_{j+1}`), and `Δ̂_{n+1}` the symbol
of the action (`minimalSymbol`, `2r + 1 = L^{n+1}`).  The source's error is
`ε_k(p) = π² C(0)² L^{2k} ε_𝕋 / (4(1 - L^{-2}) |p|²)`, where `ε_𝕋 → 0` along the chain depends on
the side `ℓ_𝕋` of the torus in the units of `T^{(k)}` and not on `j` or `k` (end of the proof of
`S-prop:gaussian-total`); that side is `2L^{e+m+1}` on `𝕋_m` for every step, so
`ε(m) = π² C(0)² ε_{𝕋_m} / (4(1 - L^{-2}))` is one sequence for all steps, and the factor
`L^{2k}` is kept explicit.  By `S-eq:symbol-plane-wave` and the
trace-form decomposition the bound for every `c ∈ ℂ^4` is the source's bound for every
`b ∈ (𝔤^c)^4` (implementation notes).

The proof is the source's: the reduction to the levels
(`polarisationSymbol_gaussianTotal_sub_eq_sum_symbolForm`), the relations of the symbols of the
levels (`exists_isLevelSymbol_levelSymbol`), and the sum over the levels (`S-lem:level-sums`,
`norm_sum_symbolForm_levelField_le`), with `C_G = π² C(1/4)² C_R / (4(1 - L^{-1/2}))`. -/
theorem exists_gaussianTotal_symbol_sub_le [ConnectedSpace G.carrier] (hsimple : G.IsSimple) :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∃ CG : ℝ, 0 ≤ CG ∧ ∃ ε : ℕ → ℝ,
      Tendsto ε atTop (𝓝 0) ∧ ∀ n m : ℕ, (P.chainScales n m).AdmitsStep (L ^ P.e) (n + 1) →
        ∀ q : Site ((P.chainScales n m).cellNum (n + 1)), q ≠ 0 → ∀ c : Fin 4 → ℂ,
          ‖star c ⬝ᵥ ((polarisationSymbol (P.gaussianTotal n m) (planeWave q) -
              (∑ j ∈ Finset.range (n + 1), zeroCouplingCoeff P j) •
                minimalSymbol (Blocks.half L (n + 1)) (momentum q)) *ᵥ c)‖ ≤
            (CG + (L : ℝ) ^ (2 * (n + 1)) * ε m / ∑ i, momentum q i ^ 2) * ∑ μ, ‖c μ‖ ^ 2 := by
  filter_upwards [polarisationSymbol_gaussianTotal_sub_eq_sum_symbolForm hsimple,
    exists_isLevelSymbol_levelSymbol hsimple] with P hred hlev
  obtain ⟨CR, hCR, ε, hε, hε₀, hlev⟩ := hlev
  have hL : (1 : ℝ) < L := by exact_mod_cast (by have := P.three_le_L; omega : 1 < L)
  have h₁ : 0 < 1 - (L : ℝ) ^ (-(2 * (1 / 4 : ℝ))) :=
    sub_pos.2 (Real.rpow_lt_one_of_one_lt_of_neg hL (by norm_num))
  refine ⟨Real.pi ^ 2 * aliasConst (1 / 4) ^ 2 * CR / (4 * (1 - (L : ℝ) ^ (-(2 * (1 / 4 : ℝ))))),
    div_nonneg (by positivity) (mul_pos four_pos h₁).le,
    fun m ↦ Real.pi ^ 2 * aliasConst 0 ^ 2 * ε m / (4 * (1 - ((L : ℝ) ^ 2)⁻¹)), ?_,
    fun n m h q hq c ↦ ?_⟩
  · simpa using (hε.const_mul (Real.pi ^ 2 * aliasConst 0 ^ 2)).div_const
      (4 * (1 - ((L : ℝ) ^ 2)⁻¹))
  have hK : (0 : ℝ) < ((P.chainScales n m).cellNum (n + 1) : ℝ) ^ 4 :=
    pow_pos (Nat.cast_pos.2 (NeZero.pos _)) 4
  rw [hred n m h q hq c, norm_mul, norm_inv, norm_pow, Complex.norm_natCast, inv_mul_le_iff₀ hK]
  refine (norm_sum_symbolForm_levelField_le (P.chainScales n m) (k := n + 1)
    (Nat.le_add_left _ _) _ (by norm_num) (by norm_num) hCR (hε₀ m) (hlev n m h) hq c).trans_eq ?_
  rw [mul_assoc]
  rfl

end CoreLean.WilsonLoop
