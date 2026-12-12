import CoreLean.WilsonLoop.Core.StepBlockField

/-!
# The field `B'(A)` of a fluctuation, and the configuration of integration as a block field

The field `eq:step-field` of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`,
`thm:step-identity`) is `exp(i[g_nCA - hD̃(g_nCA)]) V^{(n)}` on `𝖻(Ω_{n+1})` and `V^{out}_n` off
it: the coordinates `Ψ(W, g_nA) = e^{iB'_W(g_nA)}V^{ref}_W` of `thm:fluctuation-coordinates`
(`eq:fluctuation-coordinates`), with `B'_W(B̃) = C_WB̃ - h_WD̃_W(C_WB̃)`.  This file names the
field `B' = B'_W(g_nA)` of a fluctuation `A`, read on the bonds of `T^{(n)}`, and shows that the
field `eq:step-field` is the moved field `e^{iB'}V^{(n)}_W` on `𝖻(Ω_{n+1})`, glued to `V^{out}_n`.
At the data of a step (`HistoryTests.BoundaryChangeStep`) this identifies the field
`eq:step-field` with the block field `e^{iB'}V^{(n)}` of Core `prop:action-fluctuation`
(`HistoryTests.BoundaryChangeStep.blockField`), and the configuration of integration `U_n(A)`
with the minimal configuration at that block field, at which [WL] (`sec:localisation-expansion`)
expands the words of the dressed loop.

## Main definitions

* `HistoryTests.stepMoveField`: the field `B'_W(g_nA)` of a fluctuation `A` on `𝖻^*(Ω_{n+1})`, at
  the field `W` on `𝖼(Ω_{n+1})` and `V^{out}_n`, as a `1`-form of `T^{(n)}` with values in `𝔤`
  carried by `𝖻(Ω_{n+1})`.
* `HistoryTests.BoundaryChangeStep.moveField`: the field `B'(A)` at the data of a step,
  `W = M(V_n)` and `V^{out}_n = V_n`.

## Main statements

* `HistoryTests.stepMoveField_mem_lie`, `stepMoveField_apply_of_notMem`,
  `stepMoveField_apply_of_mem_regionUnitBonds`: `B'` has values in `𝔤`, vanishes off
  `𝖻(Ω_{n+1})` and is `g_nA` on `𝖻^*(Ω_{n+1})`.
* `HistoryTests.stepMoveField_eq_cast_linearisedForm`: in the setting of
  `thm:fluctuation-coordinates`, for `‖g_nA‖_∞ ≤ a_8`, `B'` is the form
  `g_nCA - hD̃(g_nCA)` of `eq:fluctuation-coordinates` (`linearisedForm`) itself.
* `HistoryTests.stepField_eq_glue_move`: the field `eq:step-field` is `e^{iB'}V^{(n)}_W` on
  `𝖻(Ω_{n+1})`, glued to `V^{out}_n`.
* `HistoryTests.BoundaryChangeStep.stepField_eq_blockField`: at a step, the field `eq:step-field`
  of `A` is the block field of `B'(A)`.
* `HistoryTests.BoundaryChangeStep.oldBackground_eq_blockBackground`: the configuration
  of integration `U_n(A)` is the minimal configuration at the block field of `B'(A)`.

## Implementation notes

* **The name.**  In the Lean, as in the Core, "fluctuation" is `A`; `B'(A)` is the field by which
  `V^{(n)}` is moved, hence `moveField`.
* **Values in `𝔤`.**  The coordinates `fluctCoord` move the reference field by the projection onto
  `𝔤` of the form `B'_W(B̃)` (`linearisedField`), so that they are a gauge field by definition;
  `stepMoveField` is that projected field, extended by zero, and has values in `𝔤` with no
  hypothesis.  Where the Core defines `B'_W(B̃)`, in the setting of `thm:fluctuation-coordinates`
  with `‖B̃‖_∞ ≤ a_8`, the projection changes nothing (`stepMoveField_eq_cast_linearisedForm`).
  The identification `stepField_eq_glue_move` holds for every `A`.
* **Lattices.**  The coordinates live on the unit lattice of `T^{(n+1)}`, with `L · cellNum (n+1)`
  points per side; `stepMoveField` is transported to `T^{(n)}` along
  `CubeSystem.L_mul_cellNum_succ`, as the field `eq:step-field` is (`HistoryTests.stepField`).

## References

* Core, `thm:step-identity` (`eq:step-field`), `thm:fluctuation-coordinates`
  (`eq:fluctuation-coordinates`), `def:step-setting`, `prop:action-fluctuation`.
* [WL] (`WILSON_LOOPS_CONTINUUM_LIMIT.tex`), `sec:localisation-expansion`.
-/

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace WilsonLoop

open Cubes CubeGrid GaugeGroup GaugeGroup.LieSpace

variable {N : ℕ}

/-! ### The field `B'_W(g_nA)` of a fluctuation -/

namespace HistoryTests

variable {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} (H : HistoryTests C G)
  {n : ℕ} (ℓ : Label C n) {hk : n < C.k} (hLR : 27 < 8 * C.L * C.R (n + 1))
  (Ω : ℓ.newRegions hk) (W : Finset (Site C.size)) (V : Data G C.toScales)

/-- **The field `B' = g_nCA - hD̃(g_nCA)` of a fluctuation** (Core, `eq:step-field`,
`eq:fluctuation-coordinates`): the field `B'_W(g_nA)` of the coordinates of the step at the
reference field `V^{ref}_W` (`stepReference`), for the coupling `g = g_n`, a fluctuation `A` on
`𝖻^*(Ω_{n+1})`, the field `w = W` on `𝖼(Ω_{n+1})` and the field `Vo = V^{out}_n`, as a `1`-form of
`T^{(n)}`: the function `linearisedField` on `𝖻(Ω_{n+1})`, with values in `𝔤`, extended by zero
and read on `T^{(n)}`.  It is the move of the field `eq:step-field` (`stepField_eq_glue_move`), and
in the setting of `thm:fluctuation-coordinates` the form `B'_W(g_nA)` itself
(`stepMoveField_eq_cast_linearisedForm`). -/
def stepMoveField (g : ℝ) (A : ℓ.regionUnitBonds Ω → LieSpace H.cubeTest.hG)
    (w : (ℓ.stepCoordinateSets hLR Ω).coarse → G.carrier) (Vo : GField G (C.cellNum n)) :
    Form1 N (C.cellNum n) :=
  Form1.cast (C.L_mul_cellNum_succ (by omega))
    (lieForm H.cubeTest.hG (ℓ.stepCoordinateSets hLR Ω).fine
      (linearisedField H.cubeTest.hG H.cubeTest.r C.L (ℓ.stepCoordinateSets hLR Ω)
        (H.stepReference ℓ hLR Ω W V w Vo).toConfig (H.stepScaledFluct ℓ hLR Ω g A)))

variable {ℓ hLR Ω W V} {g : ℝ} {A : ℓ.regionUnitBonds Ω → LieSpace H.cubeTest.hG}
  {w : (ℓ.stepCoordinateSets hLR Ω).coarse → G.carrier} {Vo : GField G (C.cellNum n)}
  {μ : Fin 4} {x : Site (C.cellNum n)}

variable (ℓ hLR Ω W V g A w Vo) in
/-- **`B'` has values in `𝔤`.** -/
theorem stepMoveField_mem_lie (μ : Fin 4) (x : Site (C.cellNum n)) :
    H.stepMoveField ℓ hLR Ω W V g A w Vo μ x ∈ G.lie := by
  rw [stepMoveField, Form1.cast_apply_eq]
  exact lieForm_apply_mem _ _ _

/-- **On `𝖻(Ω_{n+1})`, `B'` is the function `B'_W(g_nA)` of the coordinates** (`linearisedField`)
at the bond of the unit lattice of `T^{(n+1)}`. -/
theorem stepMoveField_apply_of_mem (hb : (μ, x) ∈ C.stepBonds hk Ω) :
    H.stepMoveField ℓ hLR Ω W V g A w Vo μ x =
      val (linearisedField H.cubeTest.hG H.cubeTest.r C.L (ℓ.stepCoordinateSets hLR Ω)
        (H.stepReference ℓ hLR Ω W V w Vo).toConfig (H.stepScaledFluct ℓ hLR Ω g A)
        ⟨C.unitBond n hk (μ, x), (ℓ.unitBond_mem_fine_stepCoordinateSets_iff hLR Ω).2 hb⟩) := by
  have hfine := (ℓ.unitBond_mem_fine_stepCoordinateSets_iff hLR Ω).2 hb
  rw [C.unitBond_apply] at hfine
  rw [stepMoveField, Form1.cast_apply_eq, lieForm_apply_of_mem _ hfine]
  rfl

/-- **`B'` vanishes off `𝖻(Ω_{n+1})`.** -/
theorem stepMoveField_apply_of_notMem (hb : (μ, x) ∉ C.stepBonds hk Ω) :
    H.stepMoveField ℓ hLR Ω W V g A w Vo μ x = 0 := by
  have hfine := (ℓ.unitBond_mem_fine_stepCoordinateSets_iff hLR Ω).not.2 hb
  rw [C.unitBond_apply] at hfine
  rw [stepMoveField, Form1.cast_apply_eq, lieForm_apply_of_notMem _ hfine]

/-- **`B'` is `g_nA` on `𝖻^*(Ω_{n+1})`** (Core, after `thm:fluctuation-coordinates`: off the
central bonds `C_WB̃ = B̃` and `h_W` vanishes). -/
theorem stepMoveField_apply_of_mem_regionUnitBonds
    (hb : C.unitBond n hk (μ, x) ∈ ℓ.regionUnitBonds Ω) :
    H.stepMoveField ℓ hLR Ω W V g A w Vo μ x = val (g • A ⟨_, hb⟩) := by
  have hstar : C.unitBond n hk (μ, x) ∈ (ℓ.stepCoordinateSets hLR Ω).starBonds :=
    ℓ.starBonds_stepCoordinateSets hLR Ω ▸ hb
  rw [H.stepMoveField_apply_of_mem (ℓ.mem_stepBonds_of_unitBond_mem_regionUnitBonds hb),
    linearisedField_apply_of_mem_starBonds _ _ _ hstar, stepScaledFluct_apply]

/-- **`B'` is the form `g_nCA - hD̃(g_nCA)` of `eq:fluctuation-coordinates`** (Core,
`thm:fluctuation-coordinates`, the case of a step): for a field `W` of the set `𝒲` of a reference
family of the step (`IsStepReferenceFamily`), under the first condition
`(2 + 4L³C_ul)a_8 ≤ a_7` of `eq:coordinates-constant` and for `‖g_nA‖_∞ ≤ a_8`, the field `B'` is
the form `B'_W(g_nA)` (`linearisedForm`) transported to `T^{(n)}`: its values lie in `𝔤`
(`IsRealCoordinateSetting.lieForm_linearisedField`), so the projection onto `𝔤` changes nothing. -/
theorem stepMoveField_eq_cast_linearisedForm {ε a₈ : ℝ}
    (hfam : H.IsStepReferenceFamily ℓ hLR Ω W V ε Vo) (hw : w ∈ H.stepRegularSet ℓ hLR Ω W V ε Vo)
    (ha₈ : (2 + 4 * C.L ^ 3 * unitConst H.cubeTest.r C.L) * a₈ ≤
      unitFixedRadius H.cubeTest.r C.L)
    (hA : ‖lieForm H.cubeTest.hG _ (H.stepScaledFluct ℓ hLR Ω g A)‖ ≤ a₈) :
    H.stepMoveField ℓ hLR Ω W V g A w Vo =
      Form1.cast (C.L_mul_cellNum_succ (by omega))
        (linearisedForm H.cubeTest.hG H.cubeTest.r C.L (ℓ.stepCoordinateSets hLR Ω)
          (H.stepReference ℓ hLR Ω W V w Vo).toConfig (H.stepScaledFluct ℓ hLR Ω g A)) := by
  have hm := C.three_le_cellNum_succ hk
  have hS := hfam.isCoordinateSetting w hw
  have hC := hS.norm_unitProj_le_unitFixedRadius_div_two H.cubeTest.hr C.odd_L (by omega) ha₈ hA
  have hpos := (unitFixedRadius_pos H.cubeTest.hr.pos C.odd_L.pos).le
  rw [stepMoveField, (IsRealCoordinateSetting.of_gField hS).lieForm_linearisedField
    H.cubeTest.hr C.odd_L (by omega) (hC.trans (half_le_self hpos))]

/-- **The field `eq:step-field` is `e^{iB'}V^{(n)}_W` on `𝖻(Ω_{n+1})`, glued to `V^{out}_n`**
(Core, `thm:step-identity`): the coordinates `Ψ(W, g_nA) = e^{iB'_W(g_nA)}V^{ref}_W` of the step
(`fluctCoord`) are the field `V^{(n)}_W` (`stepEvaluationFieldAt`) moved by `B'`
(`stepMoveField`, `GField.move`) on `𝖻(Ω_{n+1})`, where `V^{ref}_W = V^{(n)}_W`. -/
theorem stepField_eq_glue_move :
    H.stepField ℓ hLR Ω W V g A w Vo =
      GField.glue (C.stepBonds hk Ω)
        (GField.restrict _ ((H.stepEvaluationFieldAt ℓ hLR Ω W V w Vo).move
          (H.stepMoveField ℓ hLR Ω W V g A w Vo) (H.stepMoveField_mem_lie ℓ hLR Ω W V g A w Vo)))
        Vo := by
  funext μ x
  by_cases hb : (μ, x) ∈ C.stepBonds hk Ω
  · have hfine := (ℓ.unitBond_mem_fine_stepCoordinateSets_iff hLR Ω).2 hb
    rw [C.unitBond_apply] at hfine
    rw [GField.glue_of_mem hb, GField.restrict_apply, stepField, GField.cast_apply_eq,
      GField.glue_of_mem hfine]
    ext1
    rw [GField.coe_move_apply, H.stepMoveField_apply_of_mem hb, fluctCoord_apply,
      Subgroup.coe_mul, coe_expChart, H.stepReference_apply_of_mem_fine hfine, GField.cast_apply_eq,
      Site.cast_symm_cast]
    rfl
  · rw [GField.glue_of_notMem hb]
    exact H.stepField_apply_of_notMem (b := (μ, x)) hb

end HistoryTests

/-! ### The field `B'(A)` at a step -/

namespace HistoryTests.BoundaryChangeStep

variable {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} {H : HistoryTests C G}
  {eM₁ R₂ : ℕ} {n : ℕ} {ℓ : Label C n} {hk : n < C.k} {σ : ℓ.StepChoice hk}
  (S : H.BoundaryChangeStep eM₁ R₂ σ)

/-- **The field `B'(A) = g_nCA - hD̃(g_nCA)` of a fluctuation at a step** (Core, `eq:step-field`,
`prop:action-fluctuation`): the field `B'_W(g_nA)` of the coordinates
(`HistoryTests.stepMoveField`) at the data of the step, `W = M(V_n)` on `𝖼(Ω_{n+1})`
(`coarseField`) and `V^{out}_n = V_n`: a `1`-form of `T^{(n)}` with values in `𝔤`
(`moveField_mem_lie`), carried by `𝖻(Ω_{n+1})` (`moveField_apply_of_notMem`), whose block field
is the field `eq:step-field` of `A` (`stepField_eq_blockField`). -/
def moveField (A : S.unitBonds → LieSpace S.P.hG) : Form1 N (C.cellNum n) :=
  H.stepMoveField ℓ S.hLR σ.region S.W.sites S.V S.g A S.coarseField S.Vn

/-- **`B'(A)` has values in `𝔤`.** -/
theorem moveField_mem_lie (A : S.unitBonds → LieSpace S.P.hG) (μ : Fin 4)
    (x : Site (C.cellNum n)) : S.moveField A μ x ∈ G.lie :=
  H.stepMoveField_mem_lie ..

variable {A : S.unitBonds → LieSpace S.P.hG} {μ : Fin 4} {x : Site (C.cellNum n)}

/-- **`B'(A)` vanishes off `𝖻(Ω_{n+1})`.** -/
theorem moveField_apply_of_notMem (hb : (μ, x) ∉ C.stepBonds hk σ.region) :
    S.moveField A μ x = 0 :=
  H.stepMoveField_apply_of_notMem hb

/-- **`B'(A)` is `g_nA` on `𝖻^*(Ω_{n+1})`.** -/
theorem moveField_apply_of_mem_unitBonds (hb : C.unitBond n hk (μ, x) ∈ S.unitBonds) :
    S.moveField A μ x = val (S.g • A ⟨_, hb⟩) :=
  H.stepMoveField_apply_of_mem_regionUnitBonds hb

/-- **`B'(A)` at `A = 0` vanishes on `𝖻^*(Ω_{n+1})`.** -/
theorem moveField_zero_apply_of_mem_unitBonds (hb : C.unitBond n hk (μ, x) ∈ S.unitBonds) :
    S.moveField 0 μ x = 0 := by
  rw [S.moveField_apply_of_mem_unitBonds hb, Pi.zero_apply, smul_zero, map_zero]

variable (A)

/-- **The field `eq:step-field` of a fluctuation is the block field of `B'(A)`** (Core,
`thm:step-identity` and `prop:action-fluctuation`: `V_n = e^{iB'}V^{(n)}` on `𝖻(Ω_{n+1})`): at the
data of the step, `W = M(V_n)` and `V^{out}_n = V_n`, the field `V^{(n)}_W` is the field
`V^{(n)}` of the step (`HistoryTests.stepEvaluationFieldAt_restrict_stepAverage`), and the field
`eq:step-field` is `e^{iB'(A)}V^{(n)}` on `𝖻(Ω_{n+1})`, `V_n` off it
(`HistoryTests.stepField_eq_glue_move`). -/
theorem stepField_eq_blockField :
    S.stepField A = S.blockField (S.moveField A) (S.moveField_mem_lie A) := by
  rw [stepField, HistoryTests.stepField_eq_glue_move, blockField, coarseField,
    HistoryTests.stepEvaluationFieldAt_restrict_stepAverage]
  rfl

/-- **The configuration of integration is the minimal configuration at the block field of
`B'(A)`** (Core, the proof of `lem:step-term` and `prop:action-fluctuation`; [WL]
`sec:localisation-expansion`): `U_n(A)` (`oldBackground`) is the minimal configuration of the old
sequence at the data with the block field `e^{iB'(A)}V^{(n)}` (`blockBackground`). -/
theorem oldBackground_eq_blockBackground :
    S.oldBackground A = S.blockBackground (S.moveField A) (S.moveField_mem_lie A) :=
  S.oldBackground_eq_blockBackground_of_stepField_eq (S.stepField_eq_blockField A)

end HistoryTests.BoundaryChangeStep

end WilsonLoop

end CoreLean
