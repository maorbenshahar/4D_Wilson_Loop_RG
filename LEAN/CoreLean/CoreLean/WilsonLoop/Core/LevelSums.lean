import CoreLean.BlockLattice
import CoreLean.MomentumPhi
import CoreLean.MomentumTorus
import CoreLean.WilsonLoop.Core.SymbolForm
import CoreLean.WilsonLoop.Core.MinimalSequence

/-!
# The minimiser at the trivial background, its lifts to the levels, and the sums over the levels

Supplement `S-sec:k-step-total` reads the polarisations of the functionals of the levels `j ≤ k`
on the fields `V_j = a_j Q_j H_k B` of the levels which a plane wave `B = b e^{ip·y}` of `T^{(k)}`
induces (`S-lem:level-lift`), and sums them over the levels (`S-lem:level-sums`).  The fine field
`H_k B` carried by the plane wave is a sum over the aliases `p + l`, `l = 2πm`, of its momentum,
with the amplitudes of the minimiser of the proof of `S-lem:alias-summability`(ii); its curvature
has the coefficients `ĉ(l)` of `S-eq:minimiser-curvature`, which are summable against
`|p + l|^α` (`S-eq:alias-summability`).  This file defines these objects in momentum space, from
upstream's symbols (`MomentumSymbols.uk`, `vs`, `dsym`, `Del`, `phi`, `d1sym`, `shift`, `box`), and
proves `S-lem:level-sums` from `S-eq:alias-summability` and the bounds of the curvatures of the
levels.

## Main definitions

* `CoreLean.WilsonLoop.aliasSigma`, `aliasAmplitude`: `σ` and `λ̂` of `S-lem:alias-summability`(ii).
* `CoreLean.WilsonLoop.aliasMinimiser r p c m`: the amplitude `â_*(l)` at the alias `p + 2πm` of
  the minimiser `A_*` of the proof of `S-lem:alias-summability`(ii), for `L^k = 2r + 1`.
* `CoreLean.WilsonLoop.aliasCurvature r p c m μ ν`: `ĉ_{μν}(l)` (`S-eq:minimiser-curvature`), and
  its norm `aliasCurvatureNorm` (`‖ĉ(l)‖² = Σ_{μ<ν} |ĉ_{μν}(l)|²`).
* `CoreLean.WilsonLoop.aliasConst α`: `C(α)` of `S-eq:alias-summability`.
* `CoreLean.WilsonLoop.aliasLabel K' q m`: the label of the alias on a lattice of side `K'`.
* `CoreLean.WilsonLoop.levelField S k i q c`: the transform `V̌_i` of the field
  `V_i = a_i Q_i A_*` of the level `i` (`S-lem:level-sums`).

## Main statements

* `aliasCurvature_eq`: `ĉ(l)` is the curvature of `â_*(l)`.
* `summable_aliasZeta`, `aliasConst_nonneg`: `Z(α)` converges for `α < 1`, and `C(α) ≥ 0`.
* `aliasLabel_eq_Phi`, `castHom_aliasLabel`: the labels of the aliases are upstream's
  `MomentumTorus.Phi`, and reduce to `q`.
* `levelField_zero`: the second assertion of `S-lem:level-sums`, `V̌_i(0) = 0`.
* `star_dotProduct_minimalSymbol_mulVec_eq_symbolForm`: `S-lem:level-lift`(v) on the symbols
  (sorried).
* `sum_rpow_mul_aliasCurvatureNorm_le`: **`S-lem:alias-summability`(iii)** (sorried).
* `sum_rpow_mul_curvatureNormSq_levelField_le`, `sum_inv_mul_curvatureNormSq_levelField_le`: the
  curvature sums of a level, "the level `j`" in the proof of `S-lem:level-sums` (sorried).
* `norm_symbolForm_levelField_le`: the bound of the form of one level, "the level `j`" in the proof
  of `S-lem:level-sums`.
* `norm_sum_symbolForm_levelField_le`: **`S-lem:level-sums`**, `S-eq:level-sums`.

## Implementation notes

* **Units.**  As in the Supplement, the momenta are in the units of `T^{(k)}` (`a_k = 1`); the
  aliases of `p` on `T^{(0)}` are `p + 2πm`, `m ∈ box r`, `2r + 1 = L^k` (upstream's
  `MomentumTorus.Phi_bij`); the level `i` has the spacing `a_i = L^{-(k-i)}` and the side
  `K_i = L^{k-i} K` (`Scales.L_pow_sub_mul_cellNum`); the field of the alias `p + 2πm` has on
  `T^{(i)}` the momentum `θ(m) = a_i(p + 2πm)` modulo `2π`, the momentum of the label `q̃ + Km` of
  the lattice `(ℤ/K_i)^4` (`aliasLabel`, upstream's `MomentumTorus.Phi` for `K_i = (2r + 1)K`).
* **The field of a level.**  The Supplement's field is `V_i = a_i Q_i H_k B`.  The Landau
  operator `H_k` at the trivial pair is not defined on our lattice; `levelField` is defined from the
  minimiser `A_*` of the proof of `S-lem:alias-summability`(ii), which has the curvature of `H_k B`
  and differs from it by a gradient (the proof of `S-lem:top-taylor`, "The gauge parameter").  The
  averages map gradients to gradients (Core `prop:momentum-space`(i)), and the forms of the levels
  are blind to gradients (`symbolForm_add_smul_d1sym`), so the forms of `S-lem:level-sums` are the
  same.  The averages `Q_i` act on the modes by their symbols `u_i v^{(i)}_μ` (Core
  `eq:average-symbols` at the level `i`, upstream's `MomentumTorus.average_symbols`).
* **Amplitudes.**  The amplitude `b ∈ (𝔤^c)^4` is one component `c ∈ ℂ^4` in an orthonormal basis
  of `𝔤`, `‖B̂‖² = Σ_μ |c_μ|² = nsq c`; the operators act on the components alike.

## References

* Supplement `S-sec:k-step-total`, `S-lem:alias-summability` (`S-eq:minimiser-curvature`,
  `S-eq:alias-summability`), `S-lem:level-sums` (`S-eq:level-sums`, `S-eq:plaquette-average`).
* Core `def:symbols`, `prop:momentum-space`, `eq:average-symbols`.
-/

open Finset Matrix CoreLean.MomentumSymbols CoreLean.MomentumMinimal

noncomputable section

namespace CoreLean.WilsonLoop

/-- The lattice `T^{(i)}` has `L^{k-i}` times as many points per side as `T^{(k)}`, for
`i ≤ k ≤ m_𝕋 + k_𝕋`: the general form of `Scales.L_mul_cellNum_succ` and
`Scales.L_pow_mul_cellNum`. -/
theorem Scales.L_pow_sub_mul_cellNum (S : Scales) {i k : ℕ} (hi : i ≤ k) (hk : k ≤ S.mT + S.k) :
    S.L ^ (k - i) * S.cellNum k = S.cellNum i := by
  unfold Scales.cellNum
  rw [mul_left_comm, ← pow_add]
  congr 2
  omega

/-! ### The minimiser at the trivial background -/

section Alias

variable (r : ℕ) (p : Fin 4 → ℝ) (c : Fin 4 → ℂ)

/-- **`σ`** of Supplement `S-lem:alias-summability`(ii):
`σ = S⁻¹ Σ_λ \overline{∂¹_λ} φ_λ⁻¹ c_λ`, `S = Σ_λ |∂¹_λ|²/φ_λ`, with upstream's `φ_λ` (`phi`) and
`∂¹_λ = e^{ip_λ} - 1` (`d1sym`), for `L^k = 2r + 1`. -/
def aliasSigma : ℂ :=
  (∑ l, starRingEnd ℂ (d1sym p l) * c l / phi r l p) / ((∑ l, ‖d1sym p l‖ ^ 2 / phi r l p : ℝ) : ℂ)

/-- **`λ̂`** of Supplement `S-lem:alias-summability`(ii): `λ̂_μ = φ_μ⁻¹(c_μ - σ ∂¹_μ)`. -/
def aliasAmplitude (μ : Fin 4) : ℂ :=
  (c μ - aliasSigma r p c * d1sym p μ) / phi r μ p

/-- **The amplitude `â_*(l)` of the minimiser** at the alias `p + l`, `l = 2πm` (the proof of
Supplement `S-lem:alias-summability`(ii)):
`â_*(l) = Δ(p + l)⁻¹ (\overline{w_μ(p + l)} λ̂_μ)_μ + s(l) ∂(p + l)`, with
`w_μ = u_k v_μ`, `s(0) = σ/u_k(p)` and `s(l) = 0` for `l ≠ 0`; `∂`, `Δ`, `u_k`, `v_μ` are upstream's
`dsym`, `Del`, `uk`, `vs` for `L^k = 2r + 1`.  The field `A_* = Σ_l â_*(l) e^{i(p+l)·x}` minimises
`⟨∂A, ∂A⟩` under `Q_k A = c e^{ip·y}`. -/
def aliasMinimiser (m : Fin 4 → ℤ) (μ : Fin 4) : ℂ :=
  starRingEnd ℂ (uk (2 * r + 1) (shift p m) * vs (2 * r + 1) (shift p m μ)) *
      aliasAmplitude r p c μ / Del (2 * r + 1) (shift p m) +
    (if m = 0 then aliasSigma r p c / uk (2 * r + 1) p else 0) * dsym (2 * r + 1) (shift p m) μ

/-- **The coefficients `ĉ_{μν}(l)` of the curvature of the minimiser** (Supplement
`S-eq:minimiser-curvature`):
`ĉ_{μν}(l) = (∂_μ(p + l) \overline{w_ν(p + l)} λ̂_ν - ∂_ν(p + l) \overline{w_μ(p + l)} λ̂_μ)
/ Δ(p + l)`, `l = 2πm`. -/
def aliasCurvature (m : Fin 4 → ℤ) (μ ν : Fin 4) : ℂ :=
  (dsym (2 * r + 1) (shift p m) μ *
        starRingEnd ℂ (uk (2 * r + 1) (shift p m) * vs (2 * r + 1) (shift p m ν)) *
        aliasAmplitude r p c ν -
      dsym (2 * r + 1) (shift p m) ν *
        starRingEnd ℂ (uk (2 * r + 1) (shift p m) * vs (2 * r + 1) (shift p m μ)) *
        aliasAmplitude r p c μ) / Del (2 * r + 1) (shift p m)

/-- **`ĉ(l)` is the curvature of the minimiser**: `ĉ_{μν}(l) = ∂_μ â_{*,ν}(l) - ∂_ν â_{*,μ}(l)`, the
gradient term `s(l) ∂` having the curvature zero (Supplement, the proof of
`S-lem:alias-summability`(ii)). -/
theorem aliasCurvature_eq (m : Fin 4 → ℤ) (μ ν : Fin 4) :
    aliasCurvature r p c m μ ν = dsym (2 * r + 1) (shift p m) μ * aliasMinimiser r p c m ν -
      dsym (2 * r + 1) (shift p m) ν * aliasMinimiser r p c m μ := by
  simp only [aliasCurvature, aliasMinimiser]
  ring

/-- **`‖ĉ(l)‖`** (Supplement `S-eq:alias-summability`): `‖ĉ(l)‖² = Σ_{μ<ν} |ĉ_{μν}(l)|²`, which is
`½ Σ_{μν}`, the coefficients being antisymmetric. -/
def aliasCurvatureNorm (m : Fin 4 → ℤ) : ℝ :=
  Real.sqrt (1 / 2 * ∑ μ, ∑ ν, ‖aliasCurvature r p c m μ ν‖ ^ 2)

end Alias

/-- `Z(α) = Σ_{n ∈ ℤ} (1 + |n|)^{-1-(1-α)/4}` of Supplement `S-lem:alias-summability`(iii). -/
def aliasZeta (α : ℝ) : ℝ :=
  ∑' n : ℤ, (1 + |(n : ℝ)|) ^ (-1 - (1 - α) / 4)

/-- **`C(α)`** of Supplement `S-eq:alias-summability`:
`C(α) = γ_0⁻¹ (π/2 (2π)^{1+α} + 2^{6-α} π^{2+α} Z(α)^4)`, with `γ_0 = (2/π)^{12}` of Core
`prop:momentum-space`(iii) (`MomentumSymbols.phi_bounds`). -/
def aliasConst (α : ℝ) : ℝ :=
  ((2 / Real.pi) ^ 12)⁻¹ * (Real.pi / 2 * (2 * Real.pi) ^ (1 + α) +
    2 ^ (6 - α) * Real.pi ^ (2 + α) * aliasZeta α ^ 4)

/-- The series `Z(α)` converges for `α < 1`. -/
theorem summable_aliasZeta {α : ℝ} (hα : α < 1) :
    Summable fun n : ℤ ↦ (1 + |(n : ℝ)|) ^ (-1 - (1 - α) / 4) := by
  have hb : 1 < 1 + (1 - α) / 4 := by linarith
  refine Summable.of_nonneg_of_le (fun n ↦ by positivity) (fun n ↦ ?_)
    ((Real.summable_abs_int_rpow hb).add (hasSum_ite_eq (0 : ℤ) (1 : ℝ)).summable)
  rw [show -1 - (1 - α) / 4 = -(1 + (1 - α) / 4) by ring]
  rcases eq_or_ne n 0 with rfl | hn
  · simp only [Int.cast_zero, abs_zero, add_zero, Real.one_rpow, ite_true]
    linarith [Real.rpow_nonneg (le_refl (0 : ℝ)) (-(1 + (1 - α) / 4))]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hn), add_zero]
    exact Real.rpow_le_rpow_of_nonpos (abs_pos.2 (Int.cast_ne_zero.2 hn)) (by linarith)
      (by linarith)

theorem aliasZeta_nonneg (α : ℝ) : 0 ≤ aliasZeta α :=
  tsum_nonneg fun n ↦ by positivity

theorem aliasConst_nonneg (α : ℝ) : 0 ≤ aliasConst α := by
  have := aliasZeta_nonneg α
  unfold aliasConst
  positivity

/-- **The curvatures at the aliases are summable** (Supplement `S-lem:alias-summability`(iii),
`S-eq:alias-summability`): for `α ∈ [0, 1)`, a momentum `p ∈ [-π, π]^4 \ {0}` and an amplitude `c`,
`Σ_l ‖ĉ(l)‖ |p + l|^α ≤ C(α) ‖c‖`, the sum over the aliases `l = 2πm`, `m ∈ box r`.  The source
takes `p` a momentum of `T^{(k)}` and `2r + 1 = L^k`; the statement holds for every `r`. -/
theorem sum_rpow_mul_aliasCurvatureNorm_le (r : ℕ) {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1)
    {p : Fin 4 → ℝ} (hp : ∀ μ, |p μ| ≤ Real.pi) (hp0 : p ≠ 0) (c : Fin 4 → ℂ) :
    ∑ m ∈ box r, (∑ μ, shift p m μ ^ 2) ^ (α / 2) * aliasCurvatureNorm r p c m ≤
      aliasConst α * Real.sqrt (nsq c) := by
  sorry

/-! ### The fields of the levels -/

/-- **The label of the alias `p + 2πm`** of the momentum of `q ∈ (ℤ/K)^4` on a lattice `(ℤ/K')^4`:
the image of `q̃ + Km`, `q̃` the representatives of `q` in `(-K/2, K/2]`.  On the lattice `T^{(i)}`,
`K' = L^{k-i}K`, its momentum is `a_i(p + 2πm)` modulo `2π`. -/
def aliasLabel {K : ℕ} (K' : ℕ) (q : Site K) (m : Fin 4 → ℤ) : Site K' :=
  fun μ ↦ (((q μ).valMinAbs + K * m μ : ℤ) : ZMod K')

/-- On the lattice `(ℤ/(2r + 1)K)^4` of upstream's `MomentumTorus` the label of the alias is
upstream's `Φ(q, m) = q̃ + Km`. -/
theorem aliasLabel_eq_Phi (r : ℕ) {K : ℕ} [NeZero K] (q : Site K) (m : Fin 4 → ℤ) :
    aliasLabel (MomentumTorus.NN r K) q m = MomentumTorus.Phi r K q m :=
  rfl

/-- **The alias reduces to its label**: on a lattice `(ℤ/K')^4` with `K ∣ K'`, the label of the
alias `p + 2πm` reduces modulo `K` to `q` (the general form of upstream's
`MomentumTorus.red_Phi`). -/
theorem castHom_aliasLabel {K K' : ℕ} (h : K ∣ K') (q : Site K) (m : Fin 4 → ℤ) (μ : Fin 4) :
    ZMod.castHom h (ZMod K) (aliasLabel K' q m μ) = q μ := by
  rw [aliasLabel, map_intCast]
  push_cast
  rw [ZMod.natCast_self, zero_mul, add_zero]

/-- **The transform `V̌_i` of the field of the level `i`** (Supplement `S-lem:level-sums`,
`V_i = a_i Q_i H_k B`) for the plane wave `B = c e^{ip·y}` of the label `q` of `T^{(k)}`, on the
lattice `T^{(i)}` of the scales `S`:
`V̌_{i,μ}(θ) = |T^{(i)}| Σ_{l : θ(l) = θ} a_i u_i(a_i(p + l)) v^{(i)}_μ(a_i(p + l)) â_{*,μ}(l)`,
with `a_i = L^{-(k-i)}`, the symbols `u_i`, `v^{(i)}` of the average `Q_i` (upstream's `uk`,
`vs` for the ratio `L^i`), and the amplitudes `â_*` of the minimiser (`aliasMinimiser`) for
`2r + 1 = L^k`.  The minimiser differs from `H_k B` by a gradient (implementation notes). -/
def levelField (S : Scales) (k i : ℕ) (q : Site (S.cellNum k)) (c : Fin 4 → ℂ)
    (θ : Site (S.cellNum i)) (μ : Fin 4) : ℂ :=
  ((S.cellNum i : ℂ) ^ 4) * ∑ m ∈ box (Blocks.half S.L k) with aliasLabel (S.cellNum i) q m = θ,
    (((S.L : ℝ) ^ (k - i))⁻¹ * uk (S.L ^ i) (((S.L : ℝ) ^ (k - i))⁻¹ • shift (momentum q) m) : ℝ) *
      vs (S.L ^ i) (((S.L : ℝ) ^ (k - i))⁻¹ * shift (momentum q) m μ) *
      aliasMinimiser (Blocks.half S.L k) (momentum q) c m μ

/-- **The action, read on the levels** (Supplement `S-lem:level-lift`(v) on the symbols): for a
level `1 ≤ i ≤ k`, the minimal form of the plane wave `B = c e^{ip·y}`, `p ≠ 0`, of `T^{(k)}` is
the minimal form at the scale `i` of the field `V_i` of the level:
`star c ⬝ᵥ Δ̂_k(p) c = |T^{(k)}|⁻¹ R^a_i(V_i)` with the form `R^a_i` of the symbol `Δ̂_i` on
`T^{(i)}` (`symbolForm`), that is `⟨B^*, Δ_k B⟩ = Π^a_i(V_i^*, V_i)` with
`⟨B^*, Δ_k B⟩ = |T^{(k)}| star c ⬝ᵥ Δ̂_k(p) c`.  The source proves (v) from the minimality of the
minimiser of the averages `Q_i H_k B` (Core `lem:minimal-sums`, `lem:action-coefficient`(i)); in
momentum space it is the minimality of `a_i Q_i A_*` among the fields of `T^{(i)}` with the
average `B`, read on the fibres of the aliases (upstream's `MomentumMinimal.fibre_min`). -/
theorem star_dotProduct_minimalSymbol_mulVec_eq_symbolForm (S : Scales) {k i : ℕ} (hi₀ : 1 ≤ i)
    (hi : i ≤ k) (hk : k ≤ S.mT + S.k) {q : Site (S.cellNum k)} (hq : q ≠ 0) (c : Fin 4 → ℂ) :
    star c ⬝ᵥ (minimalSymbol (Blocks.half S.L k) (momentum q) *ᵥ c) =
      ((S.cellNum k : ℂ) ^ 4)⁻¹ *
        symbolForm (fun θ ↦ minimalSymbol (Blocks.half S.L i) (momentum θ))
          (levelField S k i q c) := by
  sorry

/-- **The field of a level has no zero mode** (Supplement `S-lem:level-sums`, second assertion):
`V̌_i(0) = 0` for a momentum `p ≠ 0` of `T^{(k)}`, since no alias `q̃ + Km` of `q ≠ 0` is a
multiple of `K_i = L^{k-i}K`. -/
theorem levelField_zero (S : Scales) {k i : ℕ} (hi : i ≤ k) (hk : k ≤ S.mT + S.k)
    {q : Site (S.cellNum k)} (hq : q ≠ 0) (c : Fin 4 → ℂ) : levelField S k i q c 0 = 0 := by
  have hdvd : S.cellNum k ∣ S.cellNum i :=
    ⟨_, ((S.L_pow_sub_mul_cellNum hi hk).symm.trans (mul_comm _ _))⟩
  ext μ
  rw [levelField, Pi.zero_apply, Finset.filter_false_of_mem, Finset.sum_empty, mul_zero]
  intro m _ hm
  exact hq (funext fun ν ↦ by rw [← castHom_aliasLabel hdvd q m ν, hm]; simp)

/-- **The curvature of a level, against `|θ|^{2α}`** (the proof of Supplement `S-lem:level-sums`,
"The curvature of the average" and "The level `j`"): with `a_i = L^{-(k-i)}`,
`Σ_{θ ≠ 0} |θ|^{2α} ‖(dV_i)ˇ(θ)‖² ≤ |T^{(i)}|² a_i^{4+2α} (Σ_l |p + l|^α ‖ĉ(l)‖)²`.  The
curvature of `a_i Q_i A` is `a_i²` times an average of the curvature of `A`
(`S-eq:plaquette-average`), the alias `l` is seen at the momentum `θ(l)` with
`|θ(l)| ≤ a_i |p + l|`, and the aliases with the same `θ` are collected. -/
theorem sum_rpow_mul_curvatureNormSq_levelField_le (S : Scales) {k i : ℕ} (hi : i ≤ k)
    (hk : k ≤ S.mT + S.k) {q : Site (S.cellNum k)} (hq : q ≠ 0) (c : Fin 4 → ℂ) {α : ℝ}
    (hα : 0 ≤ α) :
    ∑ θ with θ ≠ 0, (∑ μ, momentum θ μ ^ 2) ^ α *
        curvatureNormSq (momentum θ) (levelField S k i q c θ) ≤
      ((S.cellNum i : ℝ) ^ 4) ^ 2 * (((S.L : ℝ) ^ (k - i))⁻¹) ^ (4 + 2 * α) *
        (∑ m ∈ box (Blocks.half S.L k), (∑ μ, shift (momentum q) m μ ^ 2) ^ (α / 2) *
          aliasCurvatureNorm (Blocks.half S.L k) (momentum q) c m) ^ 2 := by
  sorry

/-- **The curvature of a level, against `|θ|⁻²`** (the proof of Supplement `S-lem:level-sums`,
"The level `j`", "in the same way"): every momentum `θ(l)` of the field of the level `i` has
`|θ(l)| ≥ a_i |p|`, so that
`Σ_{θ ≠ 0} |θ|⁻² ‖(dV_i)ˇ(θ)‖² ≤ |T^{(i)}|² a_i² |p|⁻² (Σ_l ‖ĉ(l)‖)²`. -/
theorem sum_inv_mul_curvatureNormSq_levelField_le (S : Scales) {k i : ℕ} (hi : i ≤ k)
    (hk : k ≤ S.mT + S.k) {q : Site (S.cellNum k)} (hq : q ≠ 0) (c : Fin 4 → ℂ) :
    ∑ θ with θ ≠ 0, (∑ μ, momentum θ μ ^ 2)⁻¹ *
        curvatureNormSq (momentum θ) (levelField S k i q c θ) ≤
      ((S.cellNum i : ℝ) ^ 4) ^ 2 * (((S.L : ℝ) ^ (k - i))⁻¹) ^ 2 *
        (∑ μ, momentum q μ ^ 2)⁻¹ *
        (∑ m ∈ box (Blocks.half S.L k),
          aliasCurvatureNorm (Blocks.half S.L k) (momentum q) c m) ^ 2 := by
  sorry

/-! ### The sum over the levels -/

/-- **The form of one level** (the proof of Supplement `S-lem:level-sums`, "The sum", one level
`i`, `n = k - i`): `|R_i(V_i)| ≤ π²/4 |T^{(k)}| (C_R C(α)² L^{-2αn} + ε C(0)² L^{2n} |p|⁻²) ‖B̂‖²`,
from `S-eq:level-curvature-bound` (`IsLevelSymbol.norm_symbolForm_le_of_sum_le`), the curvature
sums of the level and `S-eq:alias-summability`, with `|T^{(i)}| = L^{4n} |T^{(k)}|`. -/
theorem norm_symbolForm_levelField_le (S : Scales) {k i : ℕ} (hi : i ≤ k) (hk : k ≤ S.mT + S.k)
    {r : Site (S.cellNum i) → Matrix (Fin 4) (Fin 4) ℂ} {α CR ε : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1)
    (hCR : 0 ≤ CR) (hε : 0 ≤ ε) (hr : IsLevelSymbol r α CR ε) {q : Site (S.cellNum k)}
    (hq : q ≠ 0) (c : Fin 4 → ℂ) :
    ‖symbolForm r (levelField S k i q c)‖ ≤ Real.pi ^ 2 / 4 * (S.cellNum k : ℝ) ^ 4 *
      (CR * aliasConst α ^ 2 * ((S.L : ℝ) ^ (-(2 * α))) ^ (k - i) +
        ε * aliasConst 0 ^ 2 * ((S.L : ℝ) ^ 2) ^ (k - i) / ∑ μ, momentum q μ ^ 2) * nsq c := by
  set K : ℝ := (S.cellNum k : ℝ)
  set Kᵢ : ℝ := (S.cellNum i : ℝ)
  set L : ℝ := (S.L : ℝ)
  set a : ℝ := (L ^ (k - i))⁻¹
  set s : ℝ := ∑ μ, momentum q μ ^ 2
  set X := ∑ m ∈ box (Blocks.half S.L k), (∑ μ, shift (momentum q) m μ ^ 2) ^ (α / 2) *
    aliasCurvatureNorm (Blocks.half S.L k) (momentum q) c m
  set X₀ := ∑ m ∈ box (Blocks.half S.L k), aliasCurvatureNorm (Blocks.half S.L k) (momentum q) c m
  have hL : 0 < L := Nat.cast_pos.2 S.L_pos
  have hK : 0 < K := Nat.cast_pos.2 (NeZero.pos _)
  have hKᵢ : Kᵢ = L ^ (k - i) * K := by
    simp only [Kᵢ, K, L]
    exact_mod_cast (S.L_pow_sub_mul_cellNum hi hk).symm
  have hs : 0 ≤ s := by positivity
  have hp : ∀ μ, |momentum q μ| ≤ Real.pi := abs_momentum_le q
  have hp0 : momentum q ≠ 0 := fun h ↦ hq (momentum_eq_zero_iff.1 h)
  have hX₀ : 0 ≤ X := sum_nonneg fun m _ ↦ mul_nonneg (by positivity) (Real.sqrt_nonneg _)
  have hX : X ≤ aliasConst α * Real.sqrt (nsq c) :=
    sum_rpow_mul_aliasCurvatureNorm_le _ hα₀ hα₁ hp hp0 c
  have hY₀ : 0 ≤ X₀ := sum_nonneg fun m _ ↦ Real.sqrt_nonneg _
  have hY : X₀ ≤ aliasConst 0 * Real.sqrt (nsq c) := by
    simpa using sum_rpow_mul_aliasCurvatureNorm_le (Blocks.half S.L k) le_rfl one_pos hp hp0 c
  have hX2 : X ^ 2 ≤ aliasConst α ^ 2 * nsq c := by
    calc X ^ 2 ≤ (aliasConst α * Real.sqrt (nsq c)) ^ 2 := pow_le_pow_left₀ hX₀ hX 2
      _ = _ := by rw [mul_pow, Real.sq_sqrt (nsq_nonneg c)]
  have hY2 : X₀ ^ 2 ≤ aliasConst 0 ^ 2 * nsq c := by
    calc X₀ ^ 2 ≤ (aliasConst 0 * Real.sqrt (nsq c)) ^ 2 := pow_le_pow_left₀ hY₀ hY 2
      _ = _ := by rw [mul_pow, Real.sq_sqrt (nsq_nonneg c)]
  -- the volumes and the spacings: `|T^{(i)}| a_i^{4+2α} = |T^{(k)}| L^{-2αn}` and
  -- `|T^{(i)}| a_i² = |T^{(k)}| L^{2n}`
  have ha : 0 < a := by positivity
  have hvol₁ :
      (Kᵢ ^ 4)⁻¹ * (Kᵢ ^ 4) ^ 2 * a ^ (4 + 2 * α) = K ^ 4 * (L ^ (-(2 * α))) ^ (k - i) := by
    have e₁ : a ^ (2 * α) = (L ^ (-(2 * α))) ^ (k - i) := by
      rw [Real.inv_rpow (by positivity), ← Real.rpow_natCast_mul hL.le,
        ← Real.rpow_mul_natCast hL.le, neg_mul, Real.rpow_neg hL.le, mul_comm]
    have e₂ : a ^ (4 + 2 * α) = a ^ 4 * a ^ (2 * α) := by
      rw [Real.rpow_add ha]
      norm_cast
    rw [e₂, e₁, hKᵢ]
    simp only [a]
    field_simp
  have hvol₂ : (Kᵢ ^ 4)⁻¹ * (Kᵢ ^ 4) ^ 2 * a ^ 2 = K ^ 4 * (L ^ 2) ^ (k - i) := by
    rw [hKᵢ]
    simp only [a]
    field_simp
    ring
  refine (hr.norm_symbolForm_le_of_sum_le hCR hε
    (sum_rpow_mul_curvatureNormSq_levelField_le S hi hk hq c hα₀)
    (sum_inv_mul_curvatureNormSq_levelField_le S hi hk hq c)).trans ?_
  calc Real.pi ^ 2 / 4 * (Kᵢ ^ 4)⁻¹ * (CR * ((Kᵢ ^ 4) ^ 2 * a ^ (4 + 2 * α) * X ^ 2) +
        ε * ((Kᵢ ^ 4) ^ 2 * a ^ 2 * s⁻¹ * X₀ ^ 2))
      = Real.pi ^ 2 / 4 * (CR * ((Kᵢ ^ 4)⁻¹ * (Kᵢ ^ 4) ^ 2 * a ^ (4 + 2 * α)) * X ^ 2 +
          ε * ((Kᵢ ^ 4)⁻¹ * (Kᵢ ^ 4) ^ 2 * a ^ 2) * s⁻¹ * X₀ ^ 2) := by ring
    _ = Real.pi ^ 2 / 4 * K ^ 4 * (CR * (L ^ (-(2 * α))) ^ (k - i) * X ^ 2 +
          ε * (L ^ 2) ^ (k - i) * s⁻¹ * X₀ ^ 2) := by rw [hvol₁, hvol₂]; ring
    _ ≤ Real.pi ^ 2 / 4 * K ^ 4 * (CR * (L ^ (-(2 * α))) ^ (k - i) * (aliasConst α ^ 2 * nsq c) +
          ε * (L ^ 2) ^ (k - i) * s⁻¹ * (aliasConst 0 ^ 2 * nsq c)) := by gcongr
    _ = _ := by simp only [div_eq_mul_inv]; ring

/-- `Σ_{j<k} x^{k-1-j} ≤ (1 - x)⁻¹` for `0 ≤ x < 1`: the sum over the levels `j + 1 ≤ k` of a
geometric factor in their depth `k - (j + 1)`. -/
theorem sum_fin_pow_sub_le_of_lt_one {x : ℝ} (hx₀ : 0 ≤ x) (hx₁ : x < 1) (k : ℕ) :
    ∑ j : Fin k, x ^ (k - (j + 1)) ≤ (1 - x)⁻¹ := by
  rw [Fin.sum_univ_eq_sum_range (fun j ↦ x ^ (k - (j + 1))) k]
  have h := sum_range_reflect (fun j ↦ x ^ j) k
  simp only [Nat.sub_sub, add_comm 1] at h
  rw [h, range_eq_Ico]
  simpa using geom_sum_Ico_le_of_lt_one hx₀ hx₁ (m := 0) (n := k)

/-- `Σ_{j<k} x^{k-1-j} ≤ x^k (1 - x⁻¹)⁻¹` for `x > 1`. -/
theorem sum_fin_pow_sub_le_of_one_lt {x : ℝ} (hx : 1 < x) (k : ℕ) :
    ∑ j : Fin k, x ^ (k - (j + 1)) ≤ x ^ k * (1 - x⁻¹)⁻¹ := by
  rw [Fin.sum_univ_eq_sum_range (fun j ↦ x ^ (k - (j + 1))) k]
  have h := sum_range_reflect (fun j ↦ x ^ j) k
  simp only [Nat.sub_sub, add_comm 1] at h
  rw [h, geom_sum_eq hx.ne']
  have hx₀ : 0 < x - 1 := sub_pos.2 hx
  have hxk : 0 < x ^ k := pow_pos (by linarith) k
  rw [div_le_iff₀ hx₀, show 1 - x⁻¹ = (x - 1) / x by field_simp, inv_div]
  rw [mul_assoc, div_mul_cancel₀ _ hx₀.ne']
  nlinarith

/-- **The sums over the levels** (Supplement `S-lem:level-sums`, `S-eq:level-sums`): for symbols
`r_{j+1}` of the levels `j + 1 ≤ k` with the relations `S-eq:level-symbols`
(`IsLevelSymbol`, `α ∈ (0, 1)`, `C_R, ε ≥ 0`) and the fields `V_{j+1}` of the plane wave
`c e^{ip·y}`, `p ≠ 0`, of `T^{(k)}` (`levelField`),
`|Σ_j R_{j+1}(V_{j+1})| ≤ |T^{(k)}| (π² C(α)² C_R / (4(1 - L^{-2α})) +
  π² C(0)² L^{2k} ε / (4(1 - L^{-2}) |p|²)) ‖B̂‖²`.
The levels are indexed by `j < k`, the level `j + 1`.  The source states the lemma for
`α ∈ (0, 1/2]`; the proof gives it for `α ∈ (0, 1)`, the range of `S-eq:alias-summability`. -/
theorem norm_sum_symbolForm_levelField_le (S : Scales) {k : ℕ} (hk : k ≤ S.mT + S.k)
    (r : ∀ j : Fin k, Site (S.cellNum (j + 1)) → Matrix (Fin 4) (Fin 4) ℂ) {α CR ε : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hCR : 0 ≤ CR) (hε : 0 ≤ ε)
    (hr : ∀ j, IsLevelSymbol (r j) α CR ε) {q : Site (S.cellNum k)} (hq : q ≠ 0)
    (c : Fin 4 → ℂ) :
    ‖∑ j : Fin k, symbolForm (r j) (levelField S k (j + 1) q c)‖ ≤
      (S.cellNum k : ℝ) ^ 4 * (Real.pi ^ 2 * aliasConst α ^ 2 * CR /
          (4 * (1 - (S.L : ℝ) ^ (-(2 * α)))) +
        (S.L : ℝ) ^ (2 * k) * (Real.pi ^ 2 * aliasConst 0 ^ 2 * ε /
          (4 * (1 - ((S.L : ℝ) ^ 2)⁻¹))) / ∑ μ, momentum q μ ^ 2) * nsq c := by
  set L : ℝ := (S.L : ℝ)
  set K : ℝ := (S.cellNum k : ℝ)
  set s : ℝ := ∑ μ, momentum q μ ^ 2
  set ρ : ℝ := L ^ (-(2 * α))
  have hL : 1 < L := by simp only [L]; exact_mod_cast (by have := S.three_le_L; omega : 1 < S.L)
  have hρ₀ : 0 ≤ ρ := by positivity
  have hρ₁ : ρ < 1 := Real.rpow_lt_one_of_one_lt_of_neg hL (by linarith)
  have hL₂ : 1 < L ^ 2 := one_lt_pow₀ hL two_ne_zero
  have hs : 0 < s := sum_momentum_sq_pos hq
  have hc := nsq_nonneg c
  have hlevel (j : Fin k) := norm_symbolForm_levelField_le S (Nat.succ_le_of_lt j.is_lt) hk
    hα₀.le hα₁ hCR hε (hr j) hq c
  have hg₁ := sum_fin_pow_sub_le_of_lt_one hρ₀ hρ₁ k
  have hg₂ := sum_fin_pow_sub_le_of_one_lt hL₂ k
  rw [← pow_mul] at hg₂
  have hπ := Real.pi_pos
  refine (norm_sum_le _ _).trans ((sum_le_sum fun j _ ↦ hlevel j).trans ?_)
  simp only [← sum_mul, ← mul_sum, sum_add_distrib, ← sum_div]
  calc Real.pi ^ 2 / 4 * K ^ 4 * (CR * aliasConst α ^ 2 * ∑ j : Fin k, ρ ^ (k - (j + 1)) +
        ε * aliasConst 0 ^ 2 * (∑ j : Fin k, (L ^ 2) ^ (k - (j + 1))) / s) * nsq c
      ≤ Real.pi ^ 2 / 4 * K ^ 4 * (CR * aliasConst α ^ 2 * (1 - ρ)⁻¹ +
        ε * aliasConst 0 ^ 2 * (L ^ (2 * k) * (1 - (L ^ 2)⁻¹)⁻¹) / s) * nsq c := by
        gcongr
    _ = _ := by
        field_simp

end CoreLean.WilsonLoop
