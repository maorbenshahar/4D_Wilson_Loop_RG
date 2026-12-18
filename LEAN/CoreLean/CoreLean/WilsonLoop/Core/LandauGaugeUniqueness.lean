import CoreLean.WilsonLoop.Core.CurvaturePairing
import CoreLean.WilsonLoop.Core.FineMinimiser
import CoreLean.WilsonLoop.Core.LandauGaugeComponents
import CoreLean.WilsonLoop.Core.SeqDomBridge
import CoreLean.WilsonLoop.Core.SequenceTruncate

/-!
# The linearised Landau gauge fixes the critical fields of the average at the trivial configuration

On the torus sequence `𝕋 = Ω_1 = ⋯ = Ω_p` (`DomainSeq.torus`), a field `X` of the fine lattice with
values in `𝔤` which the average `Q_p` annihilates, which is critical for `⟨∂A, ∂A⟩` under the
constraint `Q_p A = 0` (`⟨∂X, ∂δ⟩ = 0` for every `δ` with `Q_p δ = 0`), and which is in the
linearised Landau gauge `R(1) D^*(1) X = 0` (`RetainedGauge.InLandauGauge` at `U₀ = 1`), vanishes
(`DomainSeq.eq_zero_of_inLandauGauge_oneC`).  So the linearisation `H = D𝓗(0)` of the Landau-gauge
field at the trivial base is the only solution of the three conditions it satisfies (the
constraint, the Landau gauge, the criticality), which act on the components alike; this is how
Supplement `S-lem:level-lift`(ii) reads `H_k` as `A ⊗ id_𝔤` without the simplicity of `G`.

The criticality with `δ = X` makes the curvature of `X` vanish, and `Q_p X = 0` its sums, so `X` is
a gradient `dω` (the discrete Poincaré lemma, `exists_eq_bondGradient_of_bondCurvature_eq_zero`).
That the Landau gauge leaves no gradient with `Q_p dω = 0` but `0` is
`DomainSeq.bondGradient_eq_zero_of_inLandauGauge_oneC`, **sorried**.

## Main statements

* `curvaturePairing_comp_left`: `⟨∂(φ ∘ A), ∂A'⟩ = ⟨∂A, ∂(φ^* ∘ A')⟩` for a linear map `φ` of the
  values and its adjoint.
* `DomainSeq.bondGradient_eq_zero_of_inLandauGauge_oneC` (**sorried**): the gradients `dω` with
  `Q_p dω = 0` in the Landau gauge of `1` vanish.
* `DomainSeq.eq_zero_of_inLandauGauge_oneC`: the uniqueness above.

## References

* Supplement `S-lem:level-lift`(ii), `S-lem:alias-summability`(i).
* Core `thm:background-field`(ii), `def:operators`(iii), `prop:relative-average-order`(v).
-/

open Finset LinearMap
open scoped InnerProductSpace

noncomputable section

namespace CoreLean.WilsonLoop

variable {d n : ℕ} [NeZero n] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- **A linear map of the values moves across `⟨∂A, ∂A'⟩` as its adjoint**:
`⟨∂(φ ∘ A), ∂A'⟩ = ⟨∂A, ∂(φ^* ∘ A')⟩` (`bondCurvature_comp`, `LinearMap.adjoint_inner_right`). -/
theorem curvaturePairing_comp_left (φ : E →ₗ[ℝ] E) (A A' : Fin d × (Fin d → ZMod n) → E) :
    curvaturePairing E (fun b ↦ φ (A b)) A' =
      curvaturePairing E A (fun b ↦ LinearMap.adjoint φ (A' b)) := by
  simp only [curvaturePairing_apply, bondCurvature_comp, LinearMap.adjoint_inner_right]

namespace DomainSeq

open RetainedGauge GaugeGroup

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {S : Scales} {e : ℕ}
  {he : e ≤ S.mT} {R : ℕ} [NeZero R] {p : ℕ}

/-- **The Landau gauge at `1` fixes the gradients of the average `0`** (Core `def:operators`(iii),
`prop:relative-average-order`(v); the uniqueness of Supplement `S-lem:level-lift`(ii)): on the
torus sequence of the scale `p`, a gradient `dω` of a function `ω` of the sites of the fine lattice
with values in `𝔤`, which `Q_p` annihilates and which is in the Landau gauge of `1`,
`R(1) D^*(1) dω = 0`, vanishes.

**Sorried.**  The planned proof: at `U = 1`, `Q(1)D = DQ'(1)` (Core
`prop:relative-average-order`(v)), so `D Q'(1)ω = 0` on the single layer `T^{(p)}` and `Q'(1)ω = c`
is constant.  If `P = G'Q'^*(Q'G'^2Q'^*)^{-1}Q'G'` vanishes (a degenerate compressed inverse),
`R(1) = π` and `D^*Dω = 0`.  Otherwise `D^*Dω = P D^*Dω ∈ G' ran Q'^*`, and applying
`Δ' = D^*D + Q'^*𝖺Q'` gives `(D^*D)^2ω = Q'^*μ`; pairing with `ω` gives
`‖D^*Dω‖^2 = ⟨c, Σ_y μ(y)⟩` (the weights of `QpseqStar`), and pairing with the constants
(`Q'(1)1 = 1`, `D(1)1 = 0`) gives `Σ_y μ(y) = 0`.  So `D^*Dω = 0`, and `‖Dω‖^2 = ⟨ω, D^*Dω⟩ = 0`. -/
theorem bondGradient_eq_zero_of_inLandauGauge_oneC (hp : p ≤ S.k)
    (ω : Site S.size → LieSpace hG)
    (hQ : S.levelAverage (LieSpace hG) p (hp.trans (Nat.le_add_left _ _))
      (bondGradient (LieSpace hG) ω) = 0)
    (hL : InLandauGauge (torus S e he R p hp).toSeqDom hG Set.univ RelativeAverage.oneC
      fun μ x ↦ LieSpace.val
        (bondGradient (LieSpace hG) ω (μ, x.cast (torus S e he R p hp).size_eq_N0.symm))) :
    bondGradient (LieSpace hG) ω = 0 := by
  sorry

/-- **The critical fields of the average `0` in the Landau gauge of `1` vanish** (the uniqueness
of Supplement `S-lem:level-lift`(ii), with Core `thm:background-field`(ii)): on the torus sequence
of the scale `p`, a field `X` of the fine lattice with values in `𝔤` with

* `Q_p X = 0`,
* `⟨∂X, ∂δ⟩ = 0` for every `δ` with `Q_p δ = 0`,
* `R(1) D^*(1) X = 0` (`RetainedGauge.InLandauGauge` at `U₀ = 1`),

vanishes.  The criticality at `δ = X` makes the curvature of `X` vanish
(`curvatureEnergy_eq_zero_iff`), and `Q_p X = 0` its sums
(`Scales.sum_eq_zero_of_levelAverage_eq_zero`), so `X = dω`
(`exists_eq_bondGradient_of_bondCurvature_eq_zero`), and the Landau gauge leaves `dω = 0`
(`bondGradient_eq_zero_of_inLandauGauge_oneC`). -/
theorem eq_zero_of_inLandauGauge_oneC (hp : p ≤ S.k) {X : Fin 4 × Site S.size → LieSpace hG}
    (hQ : S.levelAverage (LieSpace hG) p (hp.trans (Nat.le_add_left _ _)) X = 0)
    (hcrit : ∀ δ, S.levelAverage (LieSpace hG) p (hp.trans (Nat.le_add_left _ _)) δ = 0 →
      curvaturePairing (LieSpace hG) X δ = 0)
    (hL : InLandauGauge (torus S e he R p hp).toSeqDom hG Set.univ RelativeAverage.oneC
      fun μ x ↦ LieSpace.val (X (μ, x.cast (torus S e he R p hp).size_eq_N0.symm))) :
    X = 0 := by
  have hc : bondCurvature X = 0 := by
    rw [← curvatureEnergy_eq_zero_iff, ← curvaturePairing_self]
    exact hcrit X hQ
  obtain ⟨ω, rfl⟩ := exists_eq_bondGradient_of_bondCurvature_eq_zero hc
    (S.sum_eq_zero_of_levelAverage_eq_zero _ hQ)
  exact bondGradient_eq_zero_of_inLandauGauge_oneC hp ω hQ hL

end DomainSeq

end CoreLean.WilsonLoop
