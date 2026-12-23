import CoreLean.WilsonLoop.Core.BondLocalMapOffsets
import CoreLean.WilsonLoop.Core.FibreSymbolUnique
import CoreLean.WilsonLoop.Core.LevelCoordinateCharts

/-!
# Operators of a level given by one local formula have a fibre symbol

Supplement `S-sec:symbols`, "Symbols": at `U = 1` the fibres of the local operators of a step are
their infinite-volume symbols.  The local operators of the level `j` of the step `n + 1` at `U = 1`
(the projection `C(1)`, the gauge-fixing map `A(1)`) are, on every torus of the chain, given by one
formula: at a point `y` of the target, the value is a fixed linear map `A_i` of the values of the
form on the bonds at the integer offsets `b` of a box from a point `g(y)` of the fine lattice, the
same on every torus.  If the points `g(y)` of the points `y` of the cell at the origin of the
target chart have integer coordinates which do not depend on the torus, the operator is a decimated
stencil (`eq_funLeft_comp_stencilOp_of_dependsOn`) and its fibres in the charts of the bonds by the
cells of `T^{(n+1)}` (`levelBondChart`) have a continuous periodic symbol
(`exists_hasFibreSymbol_funLeft_comp_stencilOp`).

## Main statements

* `ZeroCouplingSetting.exists_hasFibreSymbol_of_dependsOn`: an operator of the level given by one
  local formula on every torus has a continuous periodic fibre symbol along the chain.

## References

* Supplement (`BALABAN_SUPPLEMENT.tex`) `S-sec:symbols` ("Symbols").
-/

open AddAction Filter

noncomputable section

namespace CoreLean.WilsonLoop.ZeroCouplingSetting

open GaugeGroup
open scoped LevelAction LinearMap.ModuleTopology

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}
  (P : ZeroCouplingSetting G L)

/-- **An operator of the level given by one local formula has a fibre symbol** (Supplement
`S-sec:symbols`, "Symbols"): let `T_m` be maps from the forms of the fine lattice of the level `j`
of the step `n + 1` on the torus `m` of the chain to the functions on a space `Y_m` with a chart
`c_m` by the sites of `T^{(n+1)}` and the cell `D`, such that at every `y`, `T_m f (y)` is a fixed
linear map `A_i` of the values of `f` at the integer offsets of a box `[-R, R]⁴` from a point of
the fine lattice (`g_m y = (i, x)`, the same `A_i` on every torus).  If the points `g_m` of the
points of the cell at the origin have integer coordinates `o d` and labels `r d` which do not depend
on the torus, the fibres of `T_m` in the charts of the bonds by the cells of `T^{(n+1)}`
(`levelBondChart`) and `c_m` are on the tori of the chain of large side a continuous periodic
function of the momentum alone (`exists_hasFibreSymbol_funLeft_comp_stencilOp`,
`eq_funLeft_comp_stencilOp_of_dependsOn`). -/
theorem exists_hasFibreSymbol_of_dependsOn (n j : ℕ) (hj : j ≤ n) {V W : Type}
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [AddCommGroup W] [Module ℂ W]
    [FiniteDimensional ℂ W] {ι D : Type} [Finite D] {R : ℕ}
    {A : ι → (Fin 4 × (Fin 4 → ℤ) → V) →ₗ[ℂ] W} (hA : ∀ i, DependsOn (A i) (offsetBox (Fin 4) R))
    {Y : ℕ → Type} [∀ m, AddAction (Site ((P.chainScales n m).cellNum (n + 1))) (Y m)]
    {c : ∀ m, FundamentalChart (Site ((P.chainScales n m).cellNum (n + 1))) D (Y m)}
    (g : ∀ m, Y m → ι × Site (P.levelFineSize n m j)) {r : D → ι} {o : D → Fin 4 → ℤ}
    (hg : ∀ m d, g m ((c m).equiv (0, d)) =
      (r d, fun μ ↦ ((o d μ : ℤ) : ZMod (P.levelFineSize n m j))))
    {T : ∀ m, (Fin 4 × Site (P.levelFineSize n m j) → V) →ₗ[ℂ] (Y m → W)}
    (hT : ∀ m f y, T m f y = A (g m y).1 fun b ↦
      f (b.1, (g m y).2 + fun μ ↦ (b.2 μ : ZMod (P.levelFineSize n m j)))) :
    ∃ σ : EuclideanSpace ℝ (Fin 4) → (Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - j))) → V) →ₗ[ℂ] (D → W),
      Continuous σ ∧ MomentumPeriodic σ ∧
      HasFibreSymbol atTop (fun m ↦ P.levelBondChart n m j hj) c T σ := by
  let _ (m : ℕ) := P.levelFineSiteAction n m j
  obtain ⟨σ, hσ, hσp, hs⟩ := exists_hasFibreSymbol_funLeft_comp_stencilOp
    (P.tendsto_chainScales_cellNum n (n + 1))
    (fun m ↦ (P.chainScales n m).L_pow_sub_mul_cellNum (hj.trans n.le_succ)
      ((P.succ_le_chainScales_k m (Fin.last n)).trans (Nat.le_add_left _ _))
      |>.trans ((P.chainScales n m).L_mul_cellNum_succ
        ((P.le_chainScales_k m (Nat.succ_le_succ hj)).trans (Nat.le_add_left _ _))).symm)
    (fun m ↦ P.levelFineSiteChart_isAffineIntChart n m j hj) g hg (Set.toFinite _)
    (fun p : Site (2 * R + 1) ↦ ZMod.piValMinAbs p)
    fun p i i' ↦
      A i ∘ₗ LinearMap.single ℂ (fun _ : Fin 4 × (Fin 4 → ℤ) ↦ V) (i', ZMod.piValMinAbs p)
  refine ⟨σ, hσ, hσp, hs.mono fun m hm q ↦ ?_⟩
  rw [← hm q]
  congr 1
  exact eq_funLeft_comp_stencilOp_of_dependsOn hA _ (hT m)

end CoreLean.WilsonLoop.ZeroCouplingSetting
