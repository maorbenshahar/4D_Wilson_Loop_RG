import CoreLean.WilsonLoop.Core.CoarsePlaneWave
import CoreLean.WilsonLoop.Core.TowerChart

/-!
# The translations of the top lattice in integer coordinates

## Main statements

* `ZeroCouplingSetting.towerTranslationHom_intCast`: the translations of `T^{(n+1)}` on the level
  `j` of the tower multiply the integer coordinates by `L^{n+1-j}`.

## References

* Supplement `S-sec:symbols` ("Cosets").
-/

noncomputable section

namespace CoreLean.WilsonLoop.ZeroCouplingSetting

open _root_.CoreLean.GaugeGroup

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}
  (P : ZeroCouplingSetting G L)

/-- **The translations of `T^{(n+1)}` on the level `j` of the tower in integer coordinates**:
`ψ_j` multiplies the integer coordinates by `L^{n+1-j}` (`Scales.cellCentreHom_apply`,
`blockCtr_eq_intCast`). -/
theorem towerTranslationHom_intCast {n m j : ℕ} (hj : j ≤ n + 1) (z : Fin 4 → ℤ) :
    P.towerTranslationHom n m j (fun μ ↦ (z μ : ZMod ((P.chainScales n m).cellNum (n + 1)))) =
      fun μ ↦ ((L ^ (n + 1 - j) * z μ : ℤ) : ZMod (P.levelSize n m j)) := by
  have hk := P.succ_le_chainScales_k m (Fin.last n)
  rw [P.towerTranslationHom_apply hj, ← Site.cast_intCast
    (Scales.cellNum_eq_nn (P.le_chainScales_k m hj))]
  congr 1
  funext μ
  rw [Scales.cellCentreHom_apply]
  exact_mod_cast blockCtr_eq_intCast
    ((P.chainScales n m).L_pow_sub_mul_cellNum hj (hk.trans (Nat.le_add_left _ _))) rfl

end CoreLean.WilsonLoop.ZeroCouplingSetting
