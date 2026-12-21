import CoreLean.P3B10
import CoreLean.WilsonLoop.Core.AverageOrderMoved
import CoreLean.WilsonLoop.Core.DeviationTest
import CoreLean.WilsonLoop.Core.FieldAverageDomain
import CoreLean.WilsonLoop.Core.MinimalSequence
import CoreLean.WilsonLoop.Core.RegularFieldsMove

/-!
# The average of a moved field at a bond — `prop:relative-average-order`(vi)

Core `prop:relative-average-order`(vi) (`Continuum Limit Drafts/BALABAN_CORE.tex`) bounds the
deviation of the average `M^n` of a moved field from the average of the field at a bond `c` of
`T^{(j)}`: `‖M^n(e^{ia_iA}𝐔)(c) M^n(𝐔)(c)⁻¹ - 1‖ ≤ C'_3 ‖a_j A‖_{∞,𝖡^n_c}`, for a field whose
plaquettes with corners in `B^n(c)` are at most `α₀ (a_i/a_j)²` and a form with
`‖a_j A‖_{∞,𝖡^n_c} < c'_4`.  This file states it for the averages `fieldAverage` of the fields of
the fine lattice (the scales `i = 0` and `j = n`) and the forms with values in `𝔤`, in the local
form of the Core: the hypotheses read the field and the form on the blocks `B^n(b)` of the bond.

## Main statements

* `CoreLean.WilsonLoop.exists_bondDeviation_fieldAverage_move_move_le`:
  `prop:relative-average-order`(vi) for `fieldAverage` (`sorry`).
* `CoreLean.WilsonLoop.exists_bondDeviation_fieldAverage_move_le`: its case `A' = 0`.

## Implementation notes

* Upstream proves the proposition for its averages of the levels `Mpow` on the lattices `ℤ⁴`
  with the hypotheses on a region of the bond
  (`RetainedRegionalRegularAverages.levels_moved_deviation`,
  `RetainedVariational.supported_deviation`), and `Core/AverageOrderMoved.lean` reads it with the
  hypotheses on the whole torus (`MultiscaleAverages.exists_Mpow_LogM_moveC_eq_expU_mul`).  The
  statement here is their local form for `fieldAverage`; its proof is to transport upstream's
  region of the bond to `Scales.bondCells`.
* The plaquettes are measured by `plaqDev` (the norm of `regularFields`).

## References

* Core, `prop:relative-average-order`(vi), `def:average`, `lem:average-domain`.
-/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ} [NeZero N]

/-- **`prop:relative-average-order`(vi) for the averages of the fields of the fine lattice**
(Core, with the scales `i = 0`, `j = n`, and forms `A' = 𝓗'`, `A = 𝓗` with values in `𝔤`): there
are numbers `c > 0` (the Core's `c'_4`) and `C ≥ 0` (the Core's `C'_3`), depending on `G`, `r_G`
and `L` only, such that for a bond `b` of `T^{(n)}`, a gauge field `U` of the fine lattice whose
plaquettes with corners in `B^n(b)` (`Scales.bondCells`) are at most `α₀ (a₀/a_n)²`, and forms
`𝓗'`, `𝓗` with values in `𝔤` with `‖a_n 𝓗'‖ ≤ α₁` and `‖a_n 𝓗‖ ≤ ρ < c` on the bonds `𝖡^n_b` of
`B^n(b)`, where `α₀, α₁ ≤ c`, the field `𝐔 = e^{ia₀𝓗'}U` has
`‖M^n(e^{ia₀𝓗}𝐔)(b) M^n(𝐔)(b)⁻¹ - 1‖ ≤ C ρ`.

The scales `i ≤ j` of the Core are the scales `0` and `n` of the torus whose fine lattice is
`T^{(i)}`: the statement reads the spacings through `a₀/a_n` and `a_n 𝓗` only.  The forms with
values in `𝔤^c` of the Core are outside `fieldAverage`, the average of the fields with values in
`G`.

Upstream proves the proposition for its averages of the levels on a region of the bond
(`RetainedRegionalRegularAverages.levels_moved_deviation`,
`RetainedVariational.supported_deviation`), read on the torus in
`MultiscaleAverages.exists_Mpow_LogM_moveC_eq_expU_mul`; the transport of the local form to
`fieldAverage` and `Scales.bondCells` is not done. -/
theorem exists_bondDeviation_fieldAverage_move_move_le {G : GaugeGroup N}
    [CompactSpace G.carrier] (hG : G.LieInput) {r : ℝ} (hr : G.IsLogRadius r) (L : ℕ) :
    ∃ c > (0 : ℝ), ∃ C ≥ (0 : ℝ), ∀ {S : Scales}, S.L = L → ∀ {n : ℕ} (hn : n ≤ S.k)
      (U : GField G S.size) (b : Fin 4 × Site (S.cellNum n)) {α₀ α₁ : ℝ}, α₀ ≤ c → α₁ ≤ c →
      (∀ p ∈ plaquettesIn (S.bondCells hn b),
        (plaqDev U p : ℝ) ≤ α₀ * (S.spacing 0 / S.spacing n) ^ 2) →
      ∀ (H' : Form1 N S.size) (hH' : ∀ μ x, H' μ x ∈ G.lie),
        (∀ μ x, x ∈ S.bondCells hn b → x + unit _ μ ∈ S.bondCells hn b →
          S.spacing n * ‖H' μ x‖ ≤ α₁) →
        ∀ (H : Form1 N S.size) (hH : ∀ μ x, H μ x ∈ G.lie) {ρ : ℝ},
          (∀ μ x, x ∈ S.bondCells hn b → x + unit _ μ ∈ S.bondCells hn b →
            S.spacing n * ‖H μ x‖ ≤ ρ) → ρ < c →
          bondDeviation
              (fieldAverage S hr n hn
                ((U.move ((S.spacing 0 : ℂ) • H') (smul_mem_lie_of_forall hH' _)).move
                  ((S.spacing 0 : ℂ) • H) (smul_mem_lie_of_forall hH _)))
              (fieldAverage S hr n hn
                (U.move ((S.spacing 0 : ℂ) • H') (smul_mem_lie_of_forall hH' _))) b ≤
            ENNReal.ofReal (C * ρ) := by
  have _ := @RetainedRegionalRegularAverages.levels_moved_deviation
  have _ := @RetainedVariational.supported_deviation
  have _ := @MultiscaleAverages.exists_Mpow_LogM_moveC_eq_expU_mul
  sorry

/-- **`prop:relative-average-order`(vi) at a gauge field** (Core, with `A' = 0`): for a bond `b`
of `T^{(n)}`, a gauge field `U` of the fine lattice whose plaquettes with corners in `B^n(b)` are
at most `α (a₀/a_n)²`, `α ≤ c`, and a form `𝓗` with values in `𝔤` with `‖a_n 𝓗‖ ≤ ρ < c` on the
bonds `𝖡^n_b` of `B^n(b)`, `‖M^n(e^{ia₀𝓗}U)(b) M^n(U)(b)⁻¹ - 1‖ ≤ C ρ`. -/
theorem exists_bondDeviation_fieldAverage_move_le {G : GaugeGroup N} [CompactSpace G.carrier]
    (hG : G.LieInput) {r : ℝ} (hr : G.IsLogRadius r) (L : ℕ) :
    ∃ c > (0 : ℝ), ∃ C ≥ (0 : ℝ), ∀ {S : Scales}, S.L = L → ∀ {n : ℕ} (hn : n ≤ S.k)
      (U : GField G S.size) (b : Fin 4 × Site (S.cellNum n)) {α : ℝ}, α ≤ c →
      (∀ p ∈ plaquettesIn (S.bondCells hn b),
        (plaqDev U p : ℝ) ≤ α * (S.spacing 0 / S.spacing n) ^ 2) →
      ∀ (H : Form1 N S.size) (hH : ∀ μ x, H μ x ∈ G.lie) {ρ : ℝ},
        (∀ μ x, x ∈ S.bondCells hn b → x + unit _ μ ∈ S.bondCells hn b →
          S.spacing n * ‖H μ x‖ ≤ ρ) → ρ < c →
        bondDeviation
            (fieldAverage S hr n hn (U.move ((S.spacing 0 : ℂ) • H) (smul_mem_lie_of_forall hH _)))
            (fieldAverage S hr n hn U) b ≤ ENNReal.ofReal (C * ρ) := by
  obtain ⟨c, hc, C, hC, h⟩ := exists_bondDeviation_fieldAverage_move_move_le hG hr L
  refine ⟨c, hc, C, hC, fun {S} hL {n} hn U b {α} hα hU H hH {ρ} hHρ hρ ↦ ?_⟩
  have h₀ : ∀ μ x, (0 : Form1 N S.size) μ x ∈ G.lie := fun _ _ ↦ G.zero_mem_lie
  have e : U.move ((S.spacing 0 : ℂ) • (0 : Form1 N S.size)) (smul_mem_lie_of_forall h₀ _) = U :=
    (U.move_congr (smul_zero _) _ (fun _ _ ↦ G.zero_mem_lie)).trans (U.move_zero _)
  have := h hL hn U b hα (α₁ := 0) hc.le hU 0 h₀ (fun μ x _ _ ↦ by simp) H hH hHρ hρ
  rwa [e] at this

end WilsonLoop

end CoreLean

end
