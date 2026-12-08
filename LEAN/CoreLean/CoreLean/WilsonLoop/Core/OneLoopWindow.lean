import CoreLean.MomentumTorus
import CoreLean.WilsonLoop.Core.ZeroCoupling

/-!
# The one-loop window: the reduction to the estimates of the symbols

[WL] `thm:one-loop-window` (Supplement `S-prop:one-loop-window`) states that the partial sums of
the coefficients `b_j` at zero coupling stay within a bounded distance of `2c (n - m) ln L`.  The
Supplement proves it at one fixed momentum `p₀ ≠ 0` of the lattice `T^{(k)}` of the level `k`,
from three estimates of symbols:

* (a) **the Gaussian total** (`S-prop:gaussian-total`): the symbol of the polarisation of
  `ℒ_k(B) = Σ_{j<k} log Z^{(j)}(U_k(e^{iB})) + const` is `Φ_k Δ̂_k(p)` up to `C_G + ε_k(p)`, with
  `Φ_k = Σ_{j=1}^k b_j`, the symbol `Δ̂_k` of the action of the background, and `ε_k(p) → 0` along
  the chain `𝔗_∞`;
* (b) **the one-loop total** (`S-prop:one-loop-window`, Steps 1–3: the identity
  `S-eq:window-identity`, its limit along the chain, and `S-prop:top-level`,
  `S-prop:bare-from-top`, `S-prop:current-total`): the same symbol is `c ln(1/η_k²) Δ̂_k(p)`,
  `η_k = L^{-k}`, up to a bounded error;
* (c) **the lower bound of the symbol of the action** (`S-eq:coarse-action-bounds`, Core
  `prop:momentum-space`(iv)): `Δ̂_k(p₀)_{22} ≥ γ'_0`.

This file defines the objects of these estimates, proves (c) from upstream's bounds of the
symbols `σ_{μν}` (`MomentumSymbols.sigma_bounds`), states (a) and (b) as theorems about the defined
objects, and proves the window from them by the arithmetic of Steps 3–4
(`S-eq:window-estimate`).

## Main definitions

* `CoreLean.WilsonLoop.minimalSymbol r p`: the symbol `Δ̂_k(p)` of the minimal form
  (Core `eq:minimal-form`), `star c ⬝ᵥ Δ̂_k(p) c = ½ Σ_{μν} σ_{μν}(p) |∂¹_μ c_ν - ∂¹_ν c_μ|²`
  (`minimalSymbol_form`), with `2r + 1 = L^k`, built from the curvature vectors
  `curvatureVector p μ ν`; `curvatureNormSq p c`, the symbol of `⟨∂¹B, ∂¹B⟩`; the constants
  `γ'_0 = minimalFormLowerConst`, `γ'_1 = minimalFormUpperConst`.
* `CoreLean.WilsonLoop.ZeroCouplingSetting.chainNormalisationAt P n m j`: `Z^{(j)}`, `j ≤ n`, on
  the torus `𝕋_m` of the chain for the step `n + 1`.
* `CoreLean.WilsonLoop.ZeroCouplingSetting.gaussianTotal P n m`: the Gaussian total
  `B ↦ Σ_{j ≤ n} log Z^{(j)}(U_{n+1}(e^{iB}))`, the function `ℒ_{n+1}` of `S-prop:gaussian-total`
  up to a constant.
* `CoreLean.WilsonLoop.ZeroCouplingSetting.windowMomentum P`, `windowLabel P n m`,
  `windowAmplitude`, `windowMomenta`: the momentum `p₀ = (2πn₀/ℓ, 0, 0, 0)`, its label on the tori
  of the chain, the amplitude `b = e₂`, and the compact set `𝒦 = [π/3, 2π/3] × 0` of
  `S-prop:one-loop-window`.

## Main statements

* `minimalFormLowerConst_mul_curvatureNormSq_le`, `re_minimalSymbol_form_le`: the bounds
  `γ'_0 |∂¹b|² ≤ Δ̂_k(p)[b] ≤ γ'_1 |∂¹b|²` (`S-eq:coarse-action-bounds`), upstream's
  `MomentumSymbols.fibre_comparison`.
* `momentum_eq_pk`, `planeWave_apply_eq_ch`: on `(ℤ/K)^4` the momenta and plane waves are
  upstream's `MomentumTorus.pk` and `TorusFourier.ch`.
* `minimalFormLowerConst_le_re_windowForm`: **(c)**, `Δ̂_k(p₀)_{22} ≥ γ'_0`.
* `exists_gaussianTotal_symbol_sub_le`: **(a)**, `S-prop:gaussian-total` (sorried).
* `exists_gaussianTotal_symbol_sub_oneLoop_le`: **(b)**, Steps 1–3 of `S-prop:one-loop-window`
  (sorried).
* `abs_sub_le_of_eventually_norm_sub_le`, `abs_sum_Ico_sub_mul_le`: the arithmetic of Steps 3–4
  and of the reduction to the partial sums.
* `exists_abs_sum_zeroCouplingCoeff_sub_le`: **the one-loop window** ([WL]
  `thm:one-loop-window`), from (a), (b), (c).

## Implementation notes

* **Units and momenta.**  The fields `B` of the step `n + 1` live on the bonds of `T^{(n+1)}`,
  `(ℤ/ℓ_m)^4` with `ℓ_m = 2L^{e+m+1}`, in the units `a_{n+1} = 1`.  A momentum is a label
  `q ∈ (ℤ/ℓ_m)^4` with the momentum `p = 2πq̃/ℓ_m` (`momentum`) and the plane wave `e^{ip·y}`
  (`planeWave`); `S-eq:symbol-plane-wave` reads the polarisation at a plane wave through the
  symbol `polarisationSymbol`.
* **Amplitudes.**  The source's amplitudes are `b ∈ (𝔤^c)^4` with `‖b‖² = Σ_μ tr(b_μ^* b_μ)`.  The
  symbols are matrices of trace-form coefficients (`polarisationKernel`), so the source's form is
  `Σ_a star c^a ⬝ᵥ Π̂ c^a` over the components `c^a ∈ ℂ^4` of `b` in an orthonormal basis of `𝔤`;
  the estimates for every `c ∈ ℂ^4` with `‖c‖² = Σ_μ |c_μ|²` are therefore equivalent to the
  source's.
* **The symbol of the action.**  `Δ̂_k` is defined by its closed form, Core `eq:minimal-form`,
  which is upstream's `MomentumTorus.minimal_form` on upstream's torus `Tor (NN r K)` and
  `MomentumSymbols.fibre_minimum` on one fibre.  Its identification with the symbol of the
  polarisation of the action on our lattice (Core `lem:action-coefficient`(i),
  `prop:momentum-space`(iv) through a bridge `Site ↔ Tor`, modelled on `SFBounds.tr`) belongs to
  the proofs of (a) and (b), and is not needed for the reduction.
* **The momentum `p₀`.**  The Supplement takes `p₀ = 2πn₀/ℓ_*` on the smallest torus `𝕋_{m_*}` of
  the chain which admits the step; any torus of the chain serves, since the later sides are
  multiples of the earlier ones.  Here the torus `𝕋_0` of side `ℓ_0 = 2L^{e+1} ≥ 6` is taken,
  with `n₀ = ⌈ℓ_0/6⌉`; the label of `p₀` on `𝕋_m` is `n₀ L^m e_1` (`momentum_windowLabel`).

## References

* [WL] `thm:one-loop-window`, `eq:one-loop-coefficient`, `eq:beta-split`.
* Supplement `S-sec:k-step-total`, `S-eq:symbol-plane-wave`, `S-eq:coarse-action-bounds`,
  `S-prop:gaussian-total`, `S-prop:current-total`, `S-prop:bare-from-top`, `S-prop:top-level`,
  `S-prop:one-loop-window` (`S-eq:window-identity`, `S-eq:window-estimate`).
* Core `def:symbols`, `prop:momentum-space`(iv), `eq:minimal-form`.
-/

open Filter Matrix CoreLean.MomentumSymbols
open scoped Topology

noncomputable section

namespace CoreLean.WilsonLoop

/-! ### The symbol of the action -/

section MinimalSymbol

/-- **The curvature vector** `w^{μν}(p) = ∂¹_μ(p) e_ν - ∂¹_ν(p) e_μ`, `∂¹_μ(p) = e^{ip_μ} - 1`
(`MomentumSymbols.d1sym`): the curvature of the plane wave `c e^{ip·y}` in the plane `μν` has
the amplitude `w^{μν} ⬝ᵥ c = ∂¹_μ c_ν - ∂¹_ν c_μ` (`curvatureVector_dotProduct`). -/
def curvatureVector (p : Fin 4 → ℝ) (μ ν : Fin 4) : Fin 4 → ℂ :=
  Pi.single ν (d1sym p μ) - Pi.single μ (d1sym p ν)

@[simp]
theorem curvatureVector_dotProduct (p : Fin 4 → ℝ) (μ ν : Fin 4) (c : Fin 4 → ℂ) :
    curvatureVector p μ ν ⬝ᵥ c = d1sym p μ * c ν - d1sym p ν * c μ := by
  simp [curvatureVector, sub_dotProduct, single_dotProduct]

/-- **The symbol of `⟨∂¹B, ∂¹B⟩`** at the plane wave `c e^{ip·y}`:
`|∂¹b|² = ½ Σ_{μν} |∂¹_μ c_ν - ∂¹_ν c_μ|²` per site (upstream's `MomentumTorus.energy1`). -/
def curvatureNormSq (p : Fin 4 → ℝ) (c : Fin 4 → ℂ) : ℝ :=
  1 / 2 * ∑ μ, ∑ ν, ‖d1sym p μ * c ν - d1sym p ν * c μ‖ ^ 2

/-- At the momentum `(t, 0, 0, 0)` and the amplitude `e₂`, `|∂¹b|² = |e^{it} - 1|²`. -/
theorem curvatureNormSq_single_zero_single_one (t : ℝ) :
    curvatureNormSq (Pi.single 0 t) (Pi.single 1 1) = ‖Complex.exp (Complex.I * t) - 1‖ ^ 2 := by
  simp [curvatureNormSq, d1sym, Fin.sum_univ_four, Pi.single_apply]
  ring

/-- **The symbol `Δ̂_k(p)` of the minimal form** (Core `prop:momentum-space`(iv),
`eq:minimal-form`; Supplement `S-sec:k-step-total`): the Hermitian matrix
`½ Σ_{μν} σ_{μν}(p) w̄^{μν} (w^{μν})ᵀ` of the curvature vectors `w^{μν}` (`curvatureVector`), with
upstream's `σ_{μν}` (`MomentumSymbols.sigma r`) for `2r + 1 = L^k`, so that
`star c ⬝ᵥ Δ̂_k(p) c = ½ Σ_{μν} σ_{μν}(p) |∂¹_μ c_ν - ∂¹_ν c_μ|²` (`minimalSymbol_form`).  This is
the minimum of `MomentumSymbols.fibre_minimum` over one fibre.  That
`⟨B^*, Δ_k B⟩ = |T^{(k)}| star b ⬝ᵥ Δ̂_k(p) b` for the plane wave `B = b e^{ip·y}`, the minimal form
being that of our lattice, is owed: upstream's `MomentumTorus.minimal_form` proves Core
`eq:minimal-form` on upstream's torus `Tor (NN r K)`, and the bridge to our lattice and the
identification with the polarisation of the action (Core `lem:action-coefficient`(i)) are not yet
Lean theorems. -/
def minimalSymbol (r : ℕ) (p : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  ∑ μ, ∑ ν, (sigma r μ ν p / 2) •
    vecMulVec (star (curvatureVector p μ ν)) (curvatureVector p μ ν)

/-- **The form of the symbol of the action** (Core `eq:minimal-form` on one fibre):
`star c ⬝ᵥ Δ̂_k(p) c = ½ Σ_{μν} σ_{μν}(p) |∂¹_μ c_ν - ∂¹_ν c_μ|²`. -/
theorem minimalSymbol_form (r : ℕ) (p : Fin 4 → ℝ) (c : Fin 4 → ℂ) :
    star c ⬝ᵥ (minimalSymbol r p *ᵥ c) =
      ((1 / 2 * ∑ μ, ∑ ν, sigma r μ ν p * ‖d1sym p μ * c ν - d1sym p ν * c μ‖ ^ 2 : ℝ) : ℂ) := by
  simp only [minimalSymbol, sum_mulVec, dotProduct_sum, smul_mulVec, vecMulVec_mulVec,
    dotProduct_smul, star_dotProduct_star, curvatureVector_dotProduct, op_smul_eq_smul,
    smul_eq_mul, Complex.star_def, Complex.mul_conj', Complex.real_smul]
  push_cast [Finset.mul_sum]
  refine Finset.sum_congr rfl fun μ _ ↦ Finset.sum_congr rfl fun ν _ ↦ ?_
  ring

/-- **`γ'_0`** of Core `prop:momentum-space`(iv): `γ_0 γ_1^{-2}`, the lower bound of the symbols
`σ_{μν}` (`MomentumSymbols.sigma_bounds`). -/
def minimalFormLowerConst : ℝ :=
  (2 / Real.pi) ^ 12 / (Real.pi ^ 2 / 4 + Real.pi ^ 2 * (4 * (Real.pi ^ 2 / 3 - 1)) ^ 4) ^ 2

/-- **`γ'_1`** of Core `prop:momentum-space`(iv): `γ_1 γ_0^{-2}`, the upper bound of the symbols
`σ_{μν}` (`MomentumSymbols.sigma_bounds`). -/
def minimalFormUpperConst : ℝ :=
  (Real.pi ^ 2 / 4 + Real.pi ^ 2 * (4 * (Real.pi ^ 2 / 3 - 1)) ^ 4) / ((2 / Real.pi) ^ 12) ^ 2

theorem minimalFormLowerConst_pos : 0 < minimalFormLowerConst := by
  unfold minimalFormLowerConst
  have := Real.pi_pos
  positivity

theorem minimalFormUpperConst_pos : 0 < minimalFormUpperConst := by
  unfold minimalFormUpperConst
  have := Real.pi_pos
  positivity

/-- **The lower bound of `S-eq:coarse-action-bounds`** at one momentum:
`γ'_0 |∂¹b|² ≤ Δ̂_k(p)[b]` for `p ∈ [-π, π]^4 \ {0}` (Core `prop:momentum-space`(iv)): upstream's
`MomentumSymbols.fibre_comparison` through `minimalSymbol_form`. -/
theorem minimalFormLowerConst_mul_curvatureNormSq_le (r : ℕ) {p : Fin 4 → ℝ}
    (hp : ∀ i, |p i| ≤ Real.pi) (hp0 : p ≠ 0) (c : Fin 4 → ℂ) :
    minimalFormLowerConst * curvatureNormSq p c ≤ (star c ⬝ᵥ (minimalSymbol r p *ᵥ c)).re := by
  rw [minimalSymbol_form, Complex.ofReal_re]
  exact (fibre_comparison r hp hp0 c).1

/-- **The upper bound of `S-eq:coarse-action-bounds`** at one momentum:
`Δ̂_k(p)[b] ≤ γ'_1 |∂¹b|²` for `p ∈ [-π, π]^4 \ {0}` (Core `prop:momentum-space`(iv)): upstream's
`MomentumSymbols.fibre_comparison` through `minimalSymbol_form`. -/
theorem re_minimalSymbol_form_le (r : ℕ) {p : Fin 4 → ℝ} (hp : ∀ i, |p i| ≤ Real.pi)
    (hp0 : p ≠ 0) (c : Fin 4 → ℂ) :
    (star c ⬝ᵥ (minimalSymbol r p *ᵥ c)).re ≤ minimalFormUpperConst * curvatureNormSq p c := by
  rw [minimalSymbol_form, Complex.ofReal_re]
  exact (fibre_comparison r hp hp0 c).2

end MinimalSymbol

/-! ### The momenta and the amplitude of the window, and (c) -/

/-- A real number in `(0, 2π)` is a nonzero angle. -/
private theorem coe_angle_ne_zero {x : ℝ} (h₀ : 0 < x) (h₁ : x < 2 * Real.pi) :
    (x : Real.Angle) ≠ 0 := by
  rw [Ne, Real.Angle.coe_eq_zero_iff]
  rintro ⟨k, hk⟩
  rw [zsmul_eq_mul] at hk
  have hπ := Real.pi_pos
  have hk₀ : (0 : ℝ) < k := by nlinarith
  have hk₁ : (k : ℝ) < 1 := by nlinarith
  have : (0 : ℤ) < k := by exact_mod_cast hk₀
  have : k < (1 : ℤ) := by exact_mod_cast hk₁
  omega

/-- **The amplitude of the window** `b = e₂` (Supplement `S-prop:one-loop-window`: `b_μ = δ_{μ2} t`
with `tr(t^* t) = 1`), transverse to the window momentum. -/
def windowAmplitude : Fin 4 → ℂ :=
  Pi.single 1 1

/-- **The compact set of momenta of the window** (Supplement `S-prop:one-loop-window`, Step 3):
`𝒦 = {(p₁, 0, 0, 0) | p₁ ∈ [π/3, 2π/3]}`. -/
def windowMomenta : Set (Fin 4 → ℝ) :=
  Pi.single 0 '' Set.Icc (Real.pi / 3) (2 * Real.pi / 3)

theorem isCompact_windowMomenta : IsCompact windowMomenta :=
  isCompact_Icc.image (continuous_single (A := fun _ : Fin 4 ↦ ℝ) 0)

/-- On the window momenta `p ≢ 0` and `2p ≢ 0` modulo `2π`. -/
theorem windowMomenta_ne_zero {p : Fin 4 → ℝ} (hp : p ∈ windowMomenta) :
    (fun i ↦ (p i : Real.Angle)) ≠ 0 ∧ (fun i ↦ ((2 * p i : ℝ) : Real.Angle)) ≠ 0 := by
  obtain ⟨t, ⟨ht₁, ht₂⟩, rfl⟩ := hp
  have hπ := Real.pi_pos
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have := congrFun h 0
    simp only [Pi.single_eq_same, Pi.zero_apply] at this
    exact coe_angle_ne_zero (by linarith) (by linarith) this
  · have := congrFun h 0
    simp only [Pi.single_eq_same, Pi.zero_apply] at this
    exact coe_angle_ne_zero (by linarith) (by linarith) this

/-- **(c): the symbol of the action at the window momentum** (Supplement `S-prop:one-loop-window`,
Step 4): for `p₀ = (t, 0, 0, 0)` with `t ∈ [π/3, 2π/3]` (`windowMomenta`) and the transverse
amplitude `b = e₂` (`windowAmplitude`), `Δ̂_k(p₀)_{22} ≥ γ'_0`, since
`|∂¹b|² = |e^{it} - 1|² = 4 sin²(t/2) ≥ 1`. -/
theorem minimalFormLowerConst_le_re_windowForm (r : ℕ) {p : Fin 4 → ℝ} (hp : p ∈ windowMomenta) :
    minimalFormLowerConst ≤
      (star windowAmplitude ⬝ᵥ (minimalSymbol r p *ᵥ windowAmplitude)).re := by
  obtain ⟨t, ht, rfl⟩ := hp
  have hπ := Real.pi_pos
  have hp (i : Fin 4) : |(Pi.single 0 t : Fin 4 → ℝ) i| ≤ Real.pi := by
    rcases eq_or_ne i 0 with rfl | hi
    · rw [Pi.single_eq_same, abs_le]
      constructor <;> linarith [ht.1, ht.2]
    · rw [Pi.single_eq_of_ne hi, abs_zero]
      exact hπ.le
  have hp0 : (Pi.single 0 t : Fin 4 → ℝ) ≠ 0 :=
    Pi.single_ne_zero_iff.2 (by linarith [ht.1, hπ] : (0 : ℝ) < t).ne'
  refine le_trans ?_ (minimalFormLowerConst_mul_curvatureNormSq_le r hp hp0 _)
  rw [windowAmplitude, curvatureNormSq_single_zero_single_one]
  refine le_mul_of_one_le_right minimalFormLowerConst_pos.le ?_
  rw [Complex.norm_exp_I_mul_ofReal_sub_one, norm_mul, Real.norm_two, Real.norm_eq_abs]
  have hsin : 1 / 2 ≤ Real.sin (t / 2) := by
    rw [← Real.sin_pi_div_six]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith [ht.2])
      (by linarith [ht.1])
  rw [abs_of_pos (by linarith)]
  nlinarith

/-- On the torus `(ℤ/K)^4`, the momenta are upstream's `MomentumTorus.pk`, the momenta of
`prop:momentum-space` (`MomentumTorus.minimal_form`). -/
theorem momentum_eq_pk {K : ℕ} [NeZero K] (q : Fin 4 → ZMod K) :
    momentum q = MomentumTorus.pk K q :=
  rfl

/-- On the torus `(ℤ/K)^4`, the plane waves are upstream's characters `TorusFourier.ch`. -/
theorem planeWave_apply_eq_ch {K : ℕ} [NeZero K] (q x : Fin 4 → ZMod K) :
    planeWave q x = TorusFourier.ch q x := by
  simp [TorusFourier.ch, dotProduct, Fin.sum_univ_four, Fin.prod_univ_four,
    AddChar.map_add_eq_mul]

/-! ### The Gaussian total and the window momentum -/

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

/-- `n₀ = ⌈ℓ_0/6⌉` with `ℓ_0 = 2L^{e+1}`, the side of `T^{(n+1)}` on the torus `𝕋_0` of the chain:
the index of the window momentum (Supplement `S-prop:one-loop-window`, "the momentum"). -/
def windowIndex : ℕ :=
  (2 * L ^ (P.e + 1) + 5) / 6

/-- **The window momentum** `p₀ = (2πn₀/ℓ_0, 0, 0, 0)`, `ℓ_0 = 2L^{e+1}` (Supplement
`S-prop:one-loop-window`): `p₀₁ ∈ [π/3, 2π/3]` (`windowMomentum_zero_mem_Icc`), and `p₀` is a
momentum of `T^{(n+1)}` on every torus of the chain (`momentum_windowLabel`). -/
def windowMomentum : Fin 4 → ℝ :=
  Pi.single 0 (2 * Real.pi * P.windowIndex / (2 * L ^ (P.e + 1)))

/-- **The label of the window momentum** on the torus `𝕋_m` of the chain for the step `n + 1`:
`n₀ L^m e_1`, since `T^{(n+1)}` has the side `ℓ_m = L^m ℓ_0` there. -/
def windowLabel (n m : ℕ) : Site ((P.chainScales n m).cellNum (n + 1)) :=
  Pi.single 0 ((P.windowIndex * L ^ m : ℕ) : ZMod _)

/-- `π/3 ≤ p₀₁ ≤ 2π/3`. -/
theorem windowMomentum_zero_mem_Icc :
    P.windowMomentum 0 ∈ Set.Icc (Real.pi / 3) (2 * Real.pi / 3) := by
  have h3 : 3 ≤ L ^ (P.e + 1) :=
    P.three_le_L.trans (Nat.le_self_pow (Nat.succ_ne_zero _) L)
  have h₁ : 2 * L ^ (P.e + 1) ≤ 6 * P.windowIndex := by unfold windowIndex; omega
  have h₂ : 3 * P.windowIndex ≤ 2 * L ^ (P.e + 1) := by unfold windowIndex; omega
  have h₁' : (2 * L ^ (P.e + 1) : ℝ) ≤ 6 * P.windowIndex := by exact_mod_cast h₁
  have h₂' : (3 * P.windowIndex : ℝ) ≤ 2 * L ^ (P.e + 1) := by exact_mod_cast h₂
  have hℓ : (0 : ℝ) < 2 * L ^ (P.e + 1) := by
    have : (3 : ℝ) ≤ L ^ (P.e + 1) := by exact_mod_cast h3
    linarith
  have hπ := Real.pi_pos
  rw [windowMomentum, Pi.single_eq_same, Set.mem_Icc, div_le_div_iff₀ (by norm_num) hℓ,
    div_le_div_iff₀ hℓ (by norm_num)]
  constructor <;> nlinarith

/-- The window momentum is the momentum of its label on every torus of the chain. -/
theorem momentum_windowLabel (n m : ℕ) : momentum (P.windowLabel n m) = P.windowMomentum := by
  have hL : 0 < L := by have := P.three_le_L; omega
  have hside : (P.chainScales n m).cellNum (n + 1) = 2 * L ^ (P.e + m + 1) :=
    Scales.cellNum_succ_torusChain
  have hle : P.windowIndex * L ^ m ≤ (P.chainScales n m).cellNum (n + 1) / 2 := by
    have : P.windowIndex ≤ L ^ (P.e + 1) := by unfold windowIndex; omega
    rw [hside, Nat.mul_div_cancel_left _ two_pos, show P.e + m + 1 = P.e + 1 + m by ring,
      pow_add]
    exact Nat.mul_le_mul_right _ this
  funext i
  rcases eq_or_ne i 0 with rfl | hi
  · rw [momentum, windowLabel, Pi.single_eq_same, ZMod.valMinAbs_natCast_of_le_half hle,
      windowMomentum, Pi.single_eq_same, hside]
    have : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hL.ne'
    push_cast
    rw [show P.e + m + 1 = P.e + 1 + m by ring, pow_add]
    field_simp
  · simp [momentum, windowLabel, windowMomentum, Pi.single_eq_of_ne hi]

/-- The window label is a nonzero momentum. -/
theorem windowLabel_ne_zero (n m : ℕ) : P.windowLabel n m ≠ 0 := by
  intro h
  have h0 := congrFun (P.momentum_windowLabel n m) 0
  rw [h, (momentum_eq_zero_iff).2 rfl, Pi.zero_apply] at h0
  linarith [(P.windowMomentum_zero_mem_Icc).1, Real.pi_pos]

/-- The window momentum lies in the compact set of the window. -/
theorem windowMomentum_mem : P.windowMomentum ∈ windowMomenta :=
  ⟨_, P.windowMomentum_zero_mem_Icc, rfl⟩

end ZeroCouplingSetting

/-! ### The arithmetic of the window -/

/-- **The division of Steps 3–4** of Supplement `S-prop:one-loop-window` (`S-eq:window-estimate`):
if, along a sequence, `x_m` is within `C₁ + ε₁(m)` of `Φ δ` and within `C₂ + ε₂(m)` of `A δ`, with
`ε₁, ε₂ → 0` and `δ ≥ γ > 0`, then `|Φ - A| ≤ (C₁ + C₂)/γ`. -/
theorem abs_sub_le_of_eventually_norm_sub_le {x : ℕ → ℂ} {Φ A δ γ C₁ C₂ : ℝ}
    {ε₁ ε₂ : ℕ → ℝ} (hγ : 0 < γ) (hδ : γ ≤ δ) (hε₁ : Tendsto ε₁ atTop (𝓝 0))
    (hε₂ : Tendsto ε₂ atTop (𝓝 0)) (h₁ : ∀ᶠ m in atTop, ‖x m - ((Φ * δ : ℝ) : ℂ)‖ ≤ C₁ + ε₁ m)
    (h₂ : ∀ᶠ m in atTop, ‖x m - ((A * δ : ℝ) : ℂ)‖ ≤ C₂ + ε₂ m) :
    |Φ - A| ≤ (C₁ + C₂) / γ := by
  have key : ∀ᶠ m in atTop, |Φ - A| * δ ≤ C₁ + C₂ + (ε₁ m + ε₂ m) := by
    filter_upwards [h₁, h₂] with m hm₁ hm₂
    calc |Φ - A| * δ = ‖((Φ * δ : ℝ) : ℂ) - ((A * δ : ℝ) : ℂ)‖ := by
          rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, ← sub_mul, abs_mul,
            abs_of_pos (hγ.trans_le hδ)]
      _ ≤ ‖((Φ * δ : ℝ) : ℂ) - x m‖ + ‖x m - ((A * δ : ℝ) : ℂ)‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ C₁ + C₂ + (ε₁ m + ε₂ m) := by rw [norm_sub_rev]; linarith
  have hlim : Tendsto (fun m ↦ C₁ + C₂ + (ε₁ m + ε₂ m)) atTop (𝓝 (C₁ + C₂)) := by
    simpa using tendsto_const_nhds.add (hε₁.add hε₂)
  rw [le_div_iff₀ hγ]
  exact (mul_le_mul_of_nonneg_left hδ (abs_nonneg _)).trans (ge_of_tendsto hlim key)

/-- **The reduction to the partial sums** (Supplement `S-prop:one-loop-window`, first line): if
`|Σ_{j<k} b_j - a k| ≤ C` for every `k`, then `|Σ_{j=m}^{n-1} b_j - a (n - m)| ≤ 2C` for `m ≤ n`. -/
theorem abs_sum_Ico_sub_mul_le {b : ℕ → ℝ} {a C : ℝ}
    (h : ∀ k : ℕ, |∑ j ∈ Finset.range k, b j - a * k| ≤ C) {m n : ℕ} (hmn : m ≤ n) :
    |∑ j ∈ Finset.Ico m n, b j - a * ((n : ℝ) - m)| ≤ 2 * C := by
  rw [Finset.sum_Ico_eq_sub _ hmn]
  calc |∑ j ∈ Finset.range n, b j - ∑ j ∈ Finset.range m, b j - a * ((n : ℝ) - m)|
      = |(∑ j ∈ Finset.range n, b j - a * n) - (∑ j ∈ Finset.range m, b j - a * m)| := by
        ring_nf
    _ ≤ |∑ j ∈ Finset.range n, b j - a * n| + |∑ j ∈ Finset.range m, b j - a * m| :=
        abs_sub _ _
    _ ≤ 2 * C := by linarith [h n, h m]

/-! ### The estimates of the symbols, and the window -/

open _root_.CoreLean.GaugeGroup

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}

variable (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ))
include hconn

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
`b ∈ (𝔤^c)^4` (implementation notes). -/
theorem exists_gaussianTotal_symbol_sub_le (hsimple : G.IsSimple) :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∃ CG : ℝ, 0 ≤ CG ∧ ∃ ε : ℕ → ℝ,
      Tendsto ε atTop (𝓝 0) ∧ ∀ n m : ℕ, (P.chainScales n m).AdmitsStep (L ^ P.e) (n + 1) →
        ∀ q : Site ((P.chainScales n m).cellNum (n + 1)), q ≠ 0 → ∀ c : Fin 4 → ℂ,
          ‖star c ⬝ᵥ ((polarisationSymbol (P.gaussianTotal n m) (planeWave q) -
              (∑ j ∈ Finset.range (n + 1), zeroCouplingCoeff P j) •
                minimalSymbol (Blocks.half L (n + 1)) (momentum q)) *ᵥ c)‖ ≤
            (CG + (L : ℝ) ^ (2 * (n + 1)) * ε m / ∑ i, momentum q i ^ 2) * ∑ μ, ‖c μ‖ ^ 2 := by
  sorry

/-- **(b) The one-loop total** (Supplement `S-prop:one-loop-window`, Steps 1–3): in the regime,
for every compact set `𝒦` of momenta with `p ≢ 0` and `2p ≢ 0` modulo `2π`, there is a number
`C ≥ 0`, independent of the step, such that for every step `n + 1` and `p ∈ 𝒦` there are numbers
`ε(m) → 0` along the chain with
`|star c ⬝ᵥ (Π̂(p) - c ln(1/η_{n+1}²) Δ̂_{n+1}(p)) c| ≤ (C + ε(m)) |c|²`, `η_{n+1} = L^{-(n+1)}`,
on every torus `𝕋_m` of the chain which admits the step and on which `p` is a momentum of
`T^{(n+1)}`, for every amplitude `c ∈ ℂ^4`, with `Π̂` and `Δ̂_{n+1}` as in
`exists_gaussianTotal_symbol_sub_le` and the one-loop coefficient `c = 11κ/(48π²)`
(`GaugeGroup.oneLoopCoefficient`).

The source proves this at one momentum `p₀`, with `C = C_T(𝒦) + sup_𝒦 C_F + C_𝒥`: the identity
`S-eq:window-identity` on each torus (the cosets of `p`, `S-prop:exact-decomposition`,
`S-cor:one-step`, the terms `𝒥^{(j)}` of the current), its limit along the chain (Step 2: the block
of the cosets `ℤp` tends to `0`; the other terms tend to the alias sums, Supplement
`S-lem:infinite-volume`), and the three estimates `S-prop:top-level` (`‖Π_{F_k}(p)‖ ≤ C_T(𝒦)` on
`𝒦`), `S-prop:bare-from-top` (`-F_0` is `c ln(1/η_k²) Δ_k` up to `C_F(p)`, which depends on `p`
through `|ln |p||` only) and `S-prop:current-total` (`|Π_{𝒥_k}| ≤ C_𝒥`).  Each holds on the set of
the statement.  The statement composes these three propositions with Steps 1–2 of the window and
carries no single label of the source.  The linear algebra of Step 1, `S-prop:exact-decomposition`
and `S-cor:one-step`, is `IsLinearGaugeSetting.log_oneLoopFactor` and `sum_log_oneLoopFactor`
(`Core/ExactDecompositionProof.lean`); splitting this statement into the three propositions and
Steps 1–2 needs the functionals `F_j` and `𝒥^{(j)}` on the cosets of `p` of the tori of the chain,
which are not yet defined.  The source fixes
one compact set and one transverse amplitude `b_μ = δ_{μ2} t`; here every compact set `𝒦` and
every `c ∈ ℂ^4` are taken.  A general `c` reduces to transverse ones, since
`Π̂(p) v(p) = 0 = v(p)^* Π̂(p)` for the gauge invariant functional and `Δ̂(p) v(p) = 0`, with
`v(p) = ∂¹(p)`. -/
theorem exists_gaussianTotal_symbol_sub_oneLoop_le (hsimple : G.IsSimple) :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ 𝒦 : Set (Fin 4 → ℝ), IsCompact 𝒦 →
      (∀ p ∈ 𝒦, (fun i ↦ (p i : Real.Angle)) ≠ 0 ∧ (fun i ↦ ((2 * p i : ℝ) : Real.Angle)) ≠ 0) →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, ∀ p ∈ 𝒦, ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧
        ∀ m : ℕ, (P.chainScales n m).AdmitsStep (L ^ P.e) (n + 1) →
          ∀ q : Site ((P.chainScales n m).cellNum (n + 1)), momentum q = p → ∀ c : Fin 4 → ℂ,
            ‖star c ⬝ᵥ ((polarisationSymbol (P.gaussianTotal n m) (planeWave q) -
                (2 * G.oneLoopCoefficient * Real.log L * (n + 1)) •
                  minimalSymbol (Blocks.half L (n + 1)) p) *ᵥ c)‖ ≤
              (C + ε m) * ∑ μ, ‖c μ‖ ^ 2 := by
  sorry

/-- **The one-loop window** ([WL] `thm:one-loop-window`, Supplement `S-prop:one-loop-window`): for a
simple group there is a number `C_W ≥ 0` such that
`|Σ_{j=m+1}^{n} b_j - 2c (n - m) ln L| ≤ C_W` for all `0 ≤ m < n`, with the one-loop coefficient
`c = 11 κ / (48 π²)` of `G` ([WL] `eq:one-loop-coefficient`, `GaugeGroup.oneLoopCoefficient`), in
the regime.  [WL]'s `C_W` depends on the constants of the stages 0–5; here it is chosen after the
setting.  With the shift of the index (`zeroCouplingCoeff P j = b_{j+1}`) the sum is over
`j ∈ [m, n)`.

The proof is the Supplement's: at the window momentum `p₀` and the amplitude `e₂`, (a)
(`exists_gaussianTotal_symbol_sub_le`) and (b) (`exists_gaussianTotal_symbol_sub_oneLoop_le`)
give `|Φ_k - 2ck ln L| Δ̂_k(p₀)_{22} ≤ C_G + C` in the limit along the chain
(`S-eq:window-estimate`), (c) (`minimalFormLowerConst_le_re_windowForm`) gives
`Δ̂_k(p₀)_{22} ≥ γ'_0`, and `C_W = 2(C_G + C)/γ'_0` (`abs_sum_Ico_sub_mul_le`). -/
theorem exists_abs_sum_zeroCouplingCoeff_sub_le (hsimple : G.IsSimple) :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∃ CW : ℝ, 0 ≤ CW ∧ ∀ m n : ℕ, m < n →
      |∑ j ∈ Finset.Ico m n, zeroCouplingCoeff P j -
        2 * G.oneLoopCoefficient * Real.log L * ((n : ℝ) - m)| ≤ CW := by
  filter_upwards [exists_gaussianTotal_symbol_sub_le hconn hsimple,
    exists_gaussianTotal_symbol_sub_oneLoop_le hconn hsimple] with P ha hb
  obtain ⟨CG, hCG, ε₁, hε₁, h₁⟩ := ha
  obtain ⟨CT, hCT, hb⟩ := hb windowMomenta isCompact_windowMomenta fun _ ↦ windowMomenta_ne_zero
  have hγ := minimalFormLowerConst_pos
  have hk (k : ℕ) : |∑ j ∈ Finset.range k, zeroCouplingCoeff P j -
      2 * G.oneLoopCoefficient * Real.log L * k| ≤ (CG + CT) / minimalFormLowerConst := by
    rcases k with _ | n
    · simpa using div_nonneg (add_nonneg hCG hCT) hγ.le
    obtain ⟨ε₂, hε₂, h₂⟩ := hb n _ P.windowMomentum_mem
    -- the form of the symbol of the action at `p₀` and `e₂` is real, and at least `γ'_0`
    obtain ⟨δ, hδ, hδγ⟩ : ∃ δ : ℝ, star windowAmplitude ⬝ᵥ
        (minimalSymbol (Blocks.half L (n + 1)) P.windowMomentum *ᵥ windowAmplitude) = δ ∧
          minimalFormLowerConst ≤ δ :=
      ⟨_, by rw [minimalSymbol_form, Complex.ofReal_re],
        minimalFormLowerConst_le_re_windowForm _ P.windowMomentum_mem⟩
    have hc : ∑ μ, ‖windowAmplitude μ‖ ^ 2 = 1 := by
      simp [windowAmplitude, Fin.sum_univ_four, Pi.single_apply]
    have hform (X : Matrix (Fin 4) (Fin 4) ℂ) (a : ℝ) :
        star windowAmplitude ⬝ᵥ
            ((X - a • minimalSymbol (Blocks.half L (n + 1)) P.windowMomentum) *ᵥ
              windowAmplitude) =
          star windowAmplitude ⬝ᵥ (X *ᵥ windowAmplitude) - ((a * δ : ℝ) : ℂ) := by
      rw [sub_mulVec, dotProduct_sub, smul_mulVec, dotProduct_smul, hδ, Complex.real_smul,
        Complex.ofReal_mul]
    have hadm := Scales.eventually_admitsStep_torusChain (L := L) (hL := P.odd_L)
      (h3 := P.three_le_L) (n := n) (e := P.e)
    have hx₁ : ∀ᶠ m in atTop, ‖star windowAmplitude ⬝ᵥ (polarisationSymbol (P.gaussianTotal n m)
        (planeWave (P.windowLabel n m)) *ᵥ windowAmplitude) -
          (((∑ j ∈ Finset.range (n + 1), zeroCouplingCoeff P j) * δ : ℝ) : ℂ)‖ ≤
        CG + (L : ℝ) ^ (2 * (n + 1)) * ε₁ m / ∑ i, P.windowMomentum i ^ 2 := by
      filter_upwards [hadm] with m hm
      have := h₁ n m hm (P.windowLabel n m) (P.windowLabel_ne_zero n m) windowAmplitude
      rwa [P.momentum_windowLabel, hform, hc, mul_one] at this
    have hx₂ : ∀ᶠ m in atTop, ‖star windowAmplitude ⬝ᵥ (polarisationSymbol (P.gaussianTotal n m)
        (planeWave (P.windowLabel n m)) *ᵥ windowAmplitude) -
          (((2 * G.oneLoopCoefficient * Real.log L * (n + 1)) * δ : ℝ) : ℂ)‖ ≤ CT + ε₂ m := by
      filter_upwards [hadm] with m hm
      have := h₂ m hm (P.windowLabel n m) (P.momentum_windowLabel n m) windowAmplitude
      rwa [hform, hc, mul_one] at this
    have hε₁' : Tendsto (fun m ↦ (L : ℝ) ^ (2 * (n + 1)) * ε₁ m / ∑ i, P.windowMomentum i ^ 2)
        atTop (𝓝 0) := by
      simpa using (hε₁.const_mul ((L : ℝ) ^ (2 * (n + 1)))).div_const
        (∑ i, P.windowMomentum i ^ 2)
    have key := abs_sub_le_of_eventually_norm_sub_le hγ hδγ hε₁' hε₂ hx₁ hx₂
    rwa [Nat.cast_succ]
  refine ⟨2 * ((CG + CT) / minimalFormLowerConst), by positivity, fun m n hmn ↦ ?_⟩
  simpa [mul_assoc] using abs_sum_Ico_sub_mul_le hk hmn.le

end CoreLean.WilsonLoop
