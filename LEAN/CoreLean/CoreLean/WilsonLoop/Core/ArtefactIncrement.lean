module

public import CoreLean.SFGaugeTransfer
public import CoreLean.WilsonLoop.Core.PlaquetteIncrement
public import CoreLean.WilsonLoop.Core.TwoRunMovedAverage

/-!
# The increment of the blocking artefact: the forms of the two lattices

The proof of Supplement, `lem:artefact-increment`, compares the change of the action of the
configuration `V` of the fine lattice `T^{(-1)}` of run B, moved by a regular form `ξ`, with the
change of the action of its average `Ũ = M(V)` on `T^{(0)}`, moved by the field
`Y = Y_V(ξ) = Q₁ξ + r₁(ξ)` of `eq:moved-average-field`.  By `eq:plaquette-increment`
(`exists_norm_actionTerm_expMul_sub_le`) the change of a plaquette is, up to `O(ϱ³(a/a_m)⁵)`, the
square of the `2`-form `𝔎` of the plaquette plus its pairing with the curvature.  The forms `𝔎^A`
of `(Ũ, Y)` on `T^{(0)}` and `𝔎^B` of `(V, ξ)` on `T^{(-1)}` agree, after the transport along the
axial paths `τ_z` of `lem:average-curvature`, up to `C ϱ (a₀/a_m)^β` (`eq:increment-forms`).

This file states `eq:increment-forms` and proves the comparison of the squares of the forms of a
pair `p ↦ p'` from it, the step "The squares" of the proof.

## Main statements

* `CoreLean.MultiscaleAverages.exists_norm_incrementForm_sub_le`: Supplement, `eq:increment-forms`
  (stated; its proof needs the differences of `r₁`).
* `CoreLean.WilsonLoop.sq_mul_abs_hs_sq_sub_hs_sq_le`: the squares of two forms which are close
  after a transport by `G`.

## Implementation notes

* **The lattices.**  Run B's finest lattice `T^{(-1)}` is `nn h m (k + 1) 0` with the spacing
  `a = a₋₁`, run A's `T^{(0)}` is `nn h m k 0 = nn h m (k + 1) 1` with the spacing `a₀ = L a`,
  `L = 2h + 1` (`nn_succ_succ`); a site `y` of the latter has the corner `up h m (k + 1) 0 y`
  on the former.  The unit is `t = a_m ≥ a₀`.
* **The region.**  The source has `V`, `ξ` on the bonds within `4a₀` of the cube of the weight,
  and `Y` on the bonds of `T^{(0)}` within `4a₀` of it.  For one plaquette `p'` the proof reads them
  near `p'` only; the hypotheses are stated on the sites within the `ℓ^∞`-distance `4a₀` of the
  corner `y₀` of `p'`, which lie within `4a₀` of the cube when `y₀` does.  The Hölder condition is
  stated for the pairs of sites of this region and every shortest path between them.
* **The average** is the holomorphic one of `MovedAverageAt`, which agrees with the block average
  on small fields (`Core/MultiscaleBridge.lean`).

## References

* Supplement (`BALABAN_SUPPLEMENT.tex`), `lem:artefact-increment` and its proof,
  `eq:increment-forms`, `eq:plaquette-increment`, `lem:average-curvature`, `lem:moved-average`,
  `eq:moved-average-field`.
-/

@[expose] public section

open Matrix Complex
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

namespace WilsonLoop

variable {G : GaugeGroup N}

/-- **The squares of the forms of a pair** (Supplement, the proof of `lem:artefact-increment`, "The
squares"): if `t² ‖𝔎‖, t² ‖𝔎'‖ ≤ 4ϱ` and `t² ‖𝔎 - Ad_g 𝔎'‖ ≤ ε` for some `g ∈ G`, then
`t⁴ ||𝔎|² - |𝔎'|²| ≤ 8 ϱ ε`: the norm `|·|` is invariant under the adjoint action of `G`. -/
theorem sq_mul_abs_hs_sq_sub_hs_sq_le [NeZero N] {K K' : Mat} {g : GLN} (hg : g ∈ G.carrier)
    {t ρ ε : ℝ} (hK : t ^ 2 * ‖K‖ ≤ 4 * ρ) (hK' : t ^ 2 * ‖K'‖ ≤ 4 * ρ)
    (hε : t ^ 2 * ‖K - Ad g K'‖ ≤ ε) :
    t ^ 4 * |hs K ^ 2 - hs K' ^ 2| ≤ 8 * ρ * ε := by
  have hN := NeZero.pos N
  rw [← SFBounds.hs_Ad_unitary (G.unitary g hg) K']
  have hd : |hs K - hs (Ad g K')| ≤ ‖K - Ad g K'‖ := by
    have h₁ := hs_add_le (K - Ad g K') (Ad g K')
    have h₂ := hs_add_le (Ad g K' - K) K
    rw [sub_add_cancel] at h₁
    rw [sub_add_cancel, SupportCont.hs_sub_comm] at h₂
    exact (abs_sub_le_iff.2 ⟨by linarith, by linarith⟩).trans (hs_le_opNorm hN _)
  have hs₁ : t ^ 2 * hs K ≤ 4 * ρ := (mul_le_mul_of_nonneg_left (hs_le_opNorm hN K)
    (sq_nonneg t)).trans hK
  have hs₂ : t ^ 2 * hs (Ad g K') ≤ 4 * ρ := by
    rw [SFBounds.hs_Ad_unitary (G.unitary g hg)]
    exact (mul_le_mul_of_nonneg_left (hs_le_opNorm hN K') (sq_nonneg t)).trans hK'
  have h0 : 0 ≤ t ^ 2 * ‖K - Ad g K'‖ := by positivity
  rw [sq_sub_sq, abs_mul, show t ^ 4 = t ^ 2 * t ^ 2 by ring]
  calc t ^ 2 * t ^ 2 * (|hs K + hs (Ad g K')| * |hs K - hs (Ad g K')|) =
        (t ^ 2 * hs K + t ^ 2 * hs (Ad g K')) * (t ^ 2 * |hs K - hs (Ad g K')|) := by
        rw [abs_of_nonneg (add_nonneg (hs_nonneg _) (hs_nonneg _))]
        ring
    _ ≤ (4 * ρ + 4 * ρ) * ε :=
        mul_le_mul (add_le_add hs₁ hs₂) ((mul_le_mul_of_nonneg_left hd (sq_nonneg t)).trans hε)
          (by positivity) (by nlinarith [mul_nonneg (sq_nonneg t) (hs_nonneg K)])
    _ = 8 * ρ * ε := by ring

end WilsonLoop

namespace MultiscaleAverages

open WilsonLoop Blocks Transports RegularAverages LatticePaths

local notation "toRunA" => Site.cast (nn_succ_succ _ _ _ 0)

/-- **The forms of the two lattices** (Supplement, `eq:increment-forms`, in the proof of
`lem:artefact-increment`): for every `0 < β < 1` there are numbers `c > 0` and `C`, which depend on
`L = 2h + 1`, `G` and `β` only, with the following property.  Let `V` be a gauge field with values
in `G` on the lattice `T^{(-1)}` of the spacing `a`, `ξ` a `𝔤`-valued form, `a₀ = L a ≤ t` and
`ϱ ≤ c`.  Let `p' = p_{μν}(y)` be a plaquette of `T^{(0)}` with the corner `y₀ = up y` on
`T^{(-1)}`, and suppose that at the sites within the `ℓ^∞`-distance `4L` of `y₀`
the plaquettes of `V` are at most `ϱ (a/t)²`, `t ‖ξ‖ + t² ‖∇_V ξ‖ ≤ ϱ`, the differences
`D_{V,κ} ξ_λ` are Hölder continuous of the exponent `β` with the constant `ϱ` in the unit `t` along
every shortest path, and that at the sites of `T^{(0)}` within the distance `4` of `y`
`t ‖Y‖ + t² ‖∇_Ũ Y‖ ≤ ϱ`, with `Ũ = M(V)` and `Y = Y_V(ξ)` of `eq:moved-average-field`.  Then for
every parallel plaquette `p = p_{μν}(z)` of `T^{(-1)}` whose first corner `z` lies in the box
`Δ(p')`, with the axial path `τ_z` from `y₀` to `z` of `lem:average-curvature`,
`t² ‖𝔎^A(p') - Ad_{V(τ_z)} 𝔎^B(p)‖ ≤ C ϱ (a₀/t)^β`, where `𝔎^A` is the form `incrementForm` of
`(Ũ, Y)` at the spacing `a₀` and `𝔎^B` that of `(V, ξ)` at the spacing `a`.

The proof (Supplement, l.3082–3097) needs the bound of the derivative of the remainder `r₁`
(`lem:moved-average`(iii)) and `lem:curl-average` at `V`; it is not formalised yet. -/
theorem exists_norm_incrementForm_sub_le [NeZero N] (G : GaugeGroup N) (hG : G.LieInput) (h : ℕ)
    (hh : 1 ≤ h) {β : ℝ} (hβ : 0 < β) (hβ₁ : β < 1) :
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ {m k : ℕ}, 1 ≤ m + k →
      ∀ (V : Config N (nn h m (k + 1) 0)), LatticeKappa.IsGField G V →
      ∀ (ξ : Form1 N (nn h m (k + 1) 0)), (∀ κ z, ξ κ z ∈ G.lie) →
      ∀ {a t ρ : ℝ}, 0 < a → ((2 * h + 1 : ℕ) : ℝ) * a ≤ t → ρ ≤ c →
      ∀ (y : Site (nn h m (k + 1) 1)) (μ ν : Fin 4),
      (∀ κ κ' z, dinf z (up h m (k + 1) 0 y) ≤ 4 * (2 * h + 1) →
        hs (((plaq V κ κ' z : GLN) : Mat) - 1) ≤ ρ * (a / t) ^ 2) →
      (∀ κ κ' z z', dinf z (up h m (k + 1) 0 y) ≤ 4 * (2 * h + 1) →
        dinf z' (up h m (k + 1) 0 y) ≤ 4 * (2 * h + 1) →
        t * ‖ξ κ z‖ + t ^ 2 * ‖Dfw (a : ℂ) V κ' (ξ κ) z'‖ ≤ ρ) →
      (∀ κ κ' x x'' γ, dinf x (up h m (k + 1) 0 y) ≤ 4 * (2 * h + 1) →
        dinf x'' (up h m (k + 1) 0 y) ≤ 4 * (2 * h + 1) → IsShortest x x'' γ →
        a * d1 x x'' ≤ t →
        t ^ 2 * ‖Ad (V.hol γ) (Dfw (a : ℂ) V κ (ξ κ') x'') - Dfw (a : ℂ) V κ (ξ κ') x‖ ≤
          ρ * (a * d1 x x'' / t) ^ β) →
      (∀ κ κ' y' y'', dinf y' (toRunA y) ≤ 4 → dinf y'' (toRunA y) ≤ 4 →
        t * ‖firstMovedField V a ξ κ y'‖ +
          t ^ 2 * ‖Dfw ((((2 * h + 1 : ℕ) : ℝ) * a : ℝ) : ℂ)
            (firstAverage (fun _ ↦ True) (fun W ↦ LogM (W : Mat)) V) κ'
            (firstMovedField V a ξ κ) y''‖ ≤ ρ) →
      ∀ z ∈ boxR (up h m (k + 1) 0 y) (loD h) (hiD h μ ν),
        t ^ 2 * ‖incrementForm ((((2 * h + 1 : ℕ) : ℝ) * a : ℝ) : ℂ)
            (firstAverage (fun _ ↦ True) (fun W ↦ LogM (W : Mat)) V) (firstMovedField V a ξ)
            μ ν (toRunA y) -
          Ad (uG V (up h m (k + 1) 0 y) h z) (incrementForm (a : ℂ) V ξ μ ν z)‖ ≤
        C * ρ * (((2 * h + 1 : ℕ) : ℝ) * a / t) ^ β := by
  sorry

end MultiscaleAverages

end CoreLean
