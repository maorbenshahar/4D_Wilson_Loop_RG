module

public import CoreLean.WilsonLoop.Core.ComplexAverage

/-!
# The domain and the holomorphy of the averages of complex configurations

The average `M^n(𝐔)` of a configuration `𝐔` with values in `GL_N(ℂ)` at a bond `c` of `T^{(n)}`
(`CoreLean.WilsonLoop.Scales.complexAverage`) is total in Lean.  It is the iterated average of the
Core (`Continuum Limit Drafts/BALABAN_CORE.tex`, `def:average`) where the transports and the loops
which enter it on every scale are in the open charts of the group mean, upstream's condition
`SFCov.QGood1`, and there it is a holomorphic function of `𝐔`.  As the average reads `𝐔` on the
bonds of the two blocks of `c` only, the condition is stated for the configuration `𝐔` on these
bonds, continued by `1`.

## Main definitions

* `CoreLean.Config.restrictOn`: a configuration on the bonds in a set, continued by `1`.
* `CoreLean.WilsonLoop.Scales.IsAverageDefined`: the average at a bond is defined.

## Main statements

* `CoreLean.WilsonLoop.Scales.IsAverageDefined.analyticAt`: the average is holomorphic in the values
  on the bonds of the two blocks.

## References

* Core, `def:average`, `lem:average-domain`, `prop:relative-average`(i).
-/

@[expose] public section

open Finset CoreLean.MultiscaleAverages

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- The configuration `U` on the bonds with both ends in `X`, continued by `1`. -/
def _root_.CoreLean.Config.restrictOn {n : ℕ} [NeZero n] (X : Finset (Site n))
    (U : Config N n) : Config N n :=
  fun μ x ↦ if (μ, x) ∈ bondsIn X then U μ x else 1

/-- The restriction agrees with the configuration on the bonds in `X`. -/
theorem _root_.CoreLean.Config.eqOnBondsIn_restrictOn {n : ℕ} [NeZero n] (X : Finset (Site n))
    (U : Config N n) : EqOnBondsIn X (U.restrictOn X) U :=
  fun _ hb ↦ ite_eq_left hb

namespace Scales

variable {S : Scales} {n : ℕ}

/-- **The average `M^n(𝐔)` is defined at the bond `c` of `T^{(n)}`** (Core, `def:average`,
`lem:average-domain`): on every scale the transports and the loops of the averages which enter it
are in the open charts of the group mean (`SFCov.QGood1`), for the configuration on the two blocks
of `c`. -/
def IsAverageDefined (S : Scales) (n : ℕ) (hn : n ≤ S.k) (U : Config N S.size)
    (c : Fin 4 × Site (S.cellNum n)) : Prop :=
  SFCov.QGood1 S.blockRadius S.mT S.k ((U.restrictOn (S.bondCells hn c)).cast S.size_eq_nn) n c.1
    (c.2.cast (cellNum_eq_nn hn))

/-- **The average is holomorphic in the configuration on the two blocks of the bond**, where it is
defined. -/
theorem IsAverageDefined.analyticAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {hn : n ≤ S.k} {U : E → Config N S.size} {e₀ : E} {c : Fin 4 × Site (S.cellNum n)}
    (h : S.IsAverageDefined n hn (U e₀) c)
    (hU : ∀ b ∈ bondsIn (S.bondCells hn c), AnalyticAt ℂ (fun e ↦ (U e b.1 b.2 : Mat)) e₀) :
    AnalyticAt ℂ (fun e ↦ (S.complexAverage n hn (U e) c.1 c.2 : Mat)) e₀ := by
  have hsize : ∀ l, l < S.k → 4 * S.blockRadius + 4 ≤ nn S.blockRadius S.mT S.k l := fun l hl ↦ by
    have h := S.two_mul_L_add_two_le (i := l + 1) hl
    have := S.L_pos
    rw [cellNum_eq_nn hl, S.L_eq_two_mul_blockRadius_add_one] at h
    rw [nn_succ _ _ _ _ hl]
    nlinarith
  have hU' : ∀ μ z, AnalyticAt ℂ
      (fun e ↦ ((((U e).restrictOn (S.bondCells hn c)).cast S.size_eq_nn μ z : GLN) : Mat)) e₀ := by
    intro μ z
    simp only [Config.cast_apply, Config.restrictOn]
    split_ifs with hb
    · exact hU _ hb
    · exact analyticAt_const
  refine (SFAnalytic.Mpow_analyticAt_active _ hU' hsize n hn c.1 _ h).congr (.of_forall fun e ↦ ?_)
  exact congrArg Units.val (complexAverage_congr (Config.eqOnBondsIn_restrictOn _ (U e)))

end Scales

end CoreLean.WilsonLoop
