import CoreLean.RetainedBlockSize
import CoreLean.WilsonLoop.Core.LabelNoLargeFields
import CoreLean.WilsonLoop.Core.LayerCubes
import CoreLean.WilsonLoop.Core.MinimiserSetting
import CoreLean.WilsonLoop.Core.StepCoordinatePoint
import CoreLean.WilsonLoop.Core.StepPoint
import CoreLean.WilsonLoop.Core.WordExpansionStep

/-!
# The field of the localisation expansion at the step `n`

[WL] (`WILSON_LOOPS_CONTINUUM_LIMIT.tex`, `sec:localisation-expansion`) expands the words of the
step `k ≥ 1` on the term without large-field regions in parameters `s(Δ)` on the cubes `Δ` of the
grid `π_k`, through the field `𝐇(s, B') = 𝓗_k(s; 𝔟) - 𝓗_k(s; 0)` of Core `lem:step-field`, formed
with the operators with parameters of Core `def:parameter-operators` at the background
`(U_{k+1}, J(U_{k+1}))`, at the constraint field `𝔟 = a_k⁻¹B'` on `𝖻(Ω_{k+1})`.  Its properties
(a)–(c) are Core `prop:parameter-field` and `lem:step-field`, and the identification of the moved
background with the minimal configuration at the block field is Core `prop:action-fluctuation`
and `thm:background-field`(iii): the minimal configuration at the block field `e^{iB'}V^{(k)}` is a
gauge transform of `e^{iη𝐇(1, B')}U_{k+1}`, `η = L^{-k}`.

This file states the existence of such a field, as the Core states it, with its numbers, and derives
[WL] `lem:word-expansion` for the empty family at the step from it.

## Main definitions

* `summationC1 L α δ`: the number `c₁(α, δ) = 2²¹L⁸e^{2αδ}(αδ)⁻⁴` of Core `lem:summation`
  (`summationC1_eq_c1`).
* `HistoryTests.BoundaryChangeStep.IsLocalisationField S R ε C_𝐇 𝐇`: `𝐇` is a field of the
  localisation expansion of the step `S`, with the radii `R`, `ε` and the constant `C_𝐇`, the
  locality (b) for the walls of `π_n`, reading `B'` on `𝖻(Ω_{n+1})` only, with the bound
  `|∇_{U_{n+1}}𝐇| ≤ C_𝐇|B'|` of (c), and (a′): at `‖B'‖ < ε` the moved background
  `e^{iη𝐇(1, B')}U_{n+1}` is a gauge transform of the minimal configuration at the block field.
* `HistoryTests.BoundaryChangeStep.IsLocalisationSetting`: the hypotheses of Core
  `prop:parameter-field` and `prop:action-fluctuation` at the step, on the term without large-field
  regions, with the mean transports; `IsLocalisationSetting.mono` in the threshold.

## Main statements

* `HistoryTests.BoundaryChangeStep.evaluationField_apply_of_notMem`: `V^{(n)} = V_n` off
  `𝖻(Ω_{n+1})` (Core, the remark after `def:step-setting`, and `thm:minimiser`).
* `exists_stepLocalisationField`: Core `prop:parameter-field`, `lem:step-field` and
  `prop:action-fluctuation`, in the form [WL] uses them (cited, `sorry`).
* `exists_isCoordinateStep_of_isLocalisationSetting`: in the setting of the localisation expansion
  a step is in the coordinate setting (`IsCoordinateStep`) for `ε₁ ≤ ε' ≤ c`, with `c` depending on
  the numbers of `thm:minimiser` only; `exists_stepLocalisationField_isCoordinateStep` gives the
  field of the localisation expansion and the coordinate setting at one threshold.
* `HistoryTests.BoundaryChangeStep.IsLocalisationField.prod_ntrL_hol_eq_sum`: [WL]
  `lem:word-expansion` for the empty family at the step: the product of the leading words of
  closed loops at the minimal configuration at the block field is `Σ_𝔜 w(∅, 𝔜)`.
* `HistoryTests.BoundaryChangeStep.IsLocalisationField.prod_ntrL_hol_oldBackground_eq_sum`: the
  same at the configuration of integration `U_n(A)` of a fluctuation `A`, the minimal
  configuration at the block field of `B'(A)` (`oldBackground_eq_blockBackground`).
  `prod_ntrL_hol_oldBackground_eq_sum_of_mem_fluctDomain` takes the bound `g_n‖A‖_∞ ≤ a` in place
  of `‖B'(A)‖_∞ < ε`, and `exists_stepLocalisationField_prod_ntrL_hol_oldBackground_eq_sum` states
  it in the setting of the localisation expansion, at any step.
* `HistoryTests.StepIdentitySetting.prod_ntrL_hol_oldBackground_fibreStep_eq_sum`: the same in the
  setting of `thm:step-identity`, at the step of a fibre `(W, V^{out}_n)` with `W ∈ 𝒲` and on the
  domain `g_n‖A‖_∞ ≤ (π/2)C₁₂ε_n` of the integral over `A`, the coordinate setting of the step
  discharged (`StepIdentitySetting.isCoordinateStep_fibreStep`).
* `HistoryTests.BoundaryChangeStep.IsLocalisationField.norm_Dfw_le_norm_cubeIndicator`: the local
  bound `|∇_{U_{n+1}}𝐇_Y(s, B')| ≤ C_𝐇|B'|_Y` of `eq:localised-h-bound`.

## Implementation notes

* **The numbers.**  The rates `δ_D`, `δ₅` and the other numbers of Core `def:block-size` are not
  located in the Lean; they enter through upstream's `RetainedSmallField.BlockSizeData`, whose
  rates are parameters, and are existential in `exists_stepLocalisationField`, with
  `δ₅ = 2⁻²¹δ_D` (Core `prop:parameter-field`) and the number `M_c = L^{eMc}` of the cube tests.
  As in the Core, the rates and the numbers `c₁₂`, `C₁₉` depend on the group and `L` only, and come
  before the numbers `K` of `thm:minimiser` and `M_c`; the other data of the block size and the
  threshold `c` of the setting may depend on `K` and `M_c`.  The exponent `β = β_d` of Core
  `def:block-bounds` is fixed by the Core and does not appear.  The scale factor is `L ≥ 28`, which
  the Core assumes from `def:walk-cubes` on and `lem:parameter-walks` uses; for `L < 3` there are no
  data of the block size at all.
* **The support.**  The step is taken with the numbers `M₁`, `R₂` of `thm:minimiser` for its
  support, those for which the Core's minimiser on the support is the minimal configuration
  (`HistoryTests.MinimiserSetting.axialMinimiser_mem`).
* **The setting.**  Core `prop:parameter-field` is stated "in the setting of
  `lem:second-operator-walks`(ii)", for an admissible quadruple and `γ ≤ c₁₂e^{-112κ₁}`, and Core
  `lem:step-field` and `prop:action-fluctuation` apply it at the background quadruple
  `(U_{n+1}, 0, 0, J)`.  At the step the walk families of these lemmata are those built by the
  Core from the setting of the step (Core `thm:walk-structure`, `lem:minimiser-walks`,
  `lem:second-operator-walks`), the conditions of `lem:perturbed-block-inverse` and the
  hypotheses on the block size follow from `M ≥ M_*(κ₁)` (Core `def:block-size`), and the
  background quadruple is admissible for a number `γ` with `L³B₃ε₁ < γ` under
  `eq:background-admissible` (Core `lem:background-admissible`).  So `IsLocalisationSetting` asks
  the setting of the step, `M ≥ M_*(κ₁)` and the smallness of `ε₁`: `M ε₁ ≤ c` (for
  `eq:background-admissible` and `thm:background-field`) and `ε₁ ≤ c e^{-112κ₁}` (for
  `L³B₃ε₁ < γ ≤ c₁₂e^{-112κ₁}`), with a threshold `c` given by the theorem.  The walk families and
  `γ` are internal to the proof.  The Core uses the mean transports `𝔱 = m` throughout the section
  of the step (`sec:fluctuation-field`, where `def:step-setting` and `prop:action-fluctuation`
  stand), so the setting asks them (`UsesMeanTransports`), as `exists_isStepReferenceFamily`
  does: this is a standing condition of the Core, not a new hypothesis.
* **The ball.**  The source's condition `e^{112κ₁}|B'|_∞ ≤ c₁₂` is closed and the field's domain
  `‖B'‖ < ε` open.  Nothing is lost: `c₁₂` is existential, and the conclusion for `c₁₂` follows
  from the Core's for any larger number.  The number `a₈` of `prop:action-fluctuation`
  (`‖B'‖_∞ ≤ a₈`) depends on `L` and `G` only and is absorbed into `c₁₂`.
* **The field `B'`** is a `1`-form on all the bonds of `T^{(n)}`; the Core's constraint field
  `𝔟` is `a_n⁻¹B'` on `𝖻(Ω_{n+1})` and `0` on the other bonds of the layers, so that `𝐇` and the
  block field (`HistoryTests.BoundaryChangeStep.blockField`) read `B'` on `𝖻(Ω_{n+1})` only.
  Off `𝖻(Ω_{n+1})` the block field is `V_n`, which is `V^{(n)}` there
  (`HistoryTests.BoundaryChangeStep.evaluationField_apply_of_notMem`).
* **What is not stated.**  Two properties of [WL] (a), (c) are not fields of `IsLocalisationField`,
  for want of the objects: the Hölder bound of the differences, `5C_𝐇|B'|_Y`, needs the exponent
  `β_d` of Core `def:block-bounds`, which is not located in the Lean (upstream's `holderNorm` takes
  the exponent as a parameter); and the Landau condition `RD^*𝐇(1, B') = 0` needs the operator `R`
  of the step, which upstream has only on its own sequences (`PairConcrete`, `RealPreimage`), with
  no bridge to the step's sequence of domains.  Neither enters the expansion of the words of the
  empty family.

## References

* [WL], `sec:localisation-expansion`: (a)–(c), "The expansion of a word", `lem:word-expansion`.
* Core (`BALABAN_CORE.tex`): `def:step-setting`, `def:block-size`, `lem:summation`,
  `lem:minimiser-walks`, `lem:second-operator-walks`, `prop:parameter-field`, `lem:step-field`,
  `lem:background-admissible`, `prop:action-fluctuation`, `thm:background-field`.
-/

open Finset PiTensorProduct

open scoped TensorProduct Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace WilsonLoop

open Cubes CubeGrid GaugeGroup CyclicArc

/-! ### The summation constant -/

/-- **The number `c₁(α, δ) = 2²¹L⁸e^{2αδ}(αδ)⁻⁴` of Core `lem:summation`** (`eq:summation`), for
the scale factor `L`: the number `Summation.ContSeq.c1` of every sequence with this `L`
(`summationC1_eq_c1`). -/
def summationC1 (L : ℕ) (α δ : ℝ) : ℝ :=
  2 ^ 21 * (L : ℝ) ^ 8 * Real.exp (2 * (α * δ)) * (α * δ)⁻¹ ^ 4

/-- `summationC1` is the number `c₁` of `lem:summation` (`Summation.ContSeq.c1`) for every sequence
with this `L`. -/
theorem summationC1_eq_c1 {p : ℝ} [Fact (0 < p)] (S : Summation.ContSeq p) (α δ : ℝ) :
    summationC1 S.L α δ = S.c1 α δ :=
  rfl

/-- `c₁(α, δ) > 0` for `αδ > 0` and `L ≥ 1`. -/
theorem summationC1_pos {L : ℕ} (hL : 1 ≤ L) {α δ : ℝ} (h : 0 < α * δ) :
    0 < summationC1 L α δ := by
  have : (0 : ℝ) < L := by exact_mod_cast hL
  unfold summationC1
  positivity

variable {N : ℕ} {C : CubeSystem} {G : GaugeGroup N} [CompactSpace G.carrier]

namespace HistoryTests.BoundaryChangeStep

variable {H : HistoryTests C G} {eM₁ R₂ : ℕ}
  {n : ℕ} {ℓ : Label C n} {hk : n < C.k} {σ : ℓ.StepChoice hk} (S : H.BoundaryChangeStep eM₁ R₂ σ)


/-! ### The field of the localisation expansion of a step -/

/-- **`F` is a field of the localisation expansion of the step `S`** ([WL]
`sec:localisation-expansion`, (a)–(c); Core `prop:parameter-field`, `lem:step-field`,
`prop:action-fluctuation`): a field `F(s, B')` (in [WL] `𝐇(s, B')`) of the fine lattice, of the
parameters on the cubes of the grid `π_n` (side `M L^n`) and of a field `B'` of `T^{(n)}`, with
* the radius `R` of the parameters, the radius `ε` of the fields and the constant `C_𝐇` of its
  bound ([WL] (c), `eq:localised-h-bound`; in [WL] `R = e^{κ₁}`, `ε = c₁₂e^{-112κ₁}`,
  `C_𝐇 = 4C₁₉c₁(½, δ₅)e^{112κ₁}`);
* the locality (b) for the walls of `π_n`, with the cube of the initial site of each fine bond and
  the cube `CubeSystem.cellCube` of the initial site of each bond of `T^{(n)}`;
* `𝐇` reads `B'` on the bonds of `𝖻(Ω_{n+1})` only: the constraint field `𝔟` of [WL] is `a_n⁻¹B'`
  there and `0` on the other bonds of the layers;
* the second bound of `eq:localised-h-bound`, `|∇_{U_{n+1}}𝐇| ≤ C_𝐇|B'|`, in the units of the step:
  the covariant forward differences (`CoreLean.Dfw`) at the background `U_{n+1}` with the spacing
  `η = L^{-n}` of the fine lattice in these units;
* (a′): for every field `B'` with values in `𝔤` and `‖B'‖ < ε`, the move `η𝐇(1, B')` has values in
  `𝔤`, and the background `U_{n+1}` of the step moved by it is a gauge transform of the minimal
  configuration at the block field `e^{iB'}V^{(n)}`
  (`HistoryTests.BoundaryChangeStep.blockBackground`) ([WL] "The expansion of a word": "a gauge
  transform of the minimal configuration by (a) and Core, Theorem `thm:background-field`(iii)";
  Core `prop:action-fluctuation`).

The bounds are stated at `Y` the whole torus, as `LocalisationField.norm_le`; at a set `Y` of
cubes they follow by the locality (`IsLocalisationField.norm_Dfw_le_norm_cubeIndicator`).  The
Hölder bound of the differences in (c) and the Landau condition `RD^*𝐇(1, B') = 0` of (a) are not
stated: see the implementation notes of the module. -/
structure IsLocalisationField (R ε CH : ℝ)
    (F : LocalisationField G C.size (C.cellNum n) (C.pi n hk.le).Idx) : Prop where
  /-- The radius of the parameters is `R`. -/
  paramRadius_eq : F.paramRadius = R
  /-- The radius of the fields is `ε`. -/
  fieldRadius_eq : F.fieldRadius = ε
  /-- The constant of the bound is `C_𝐇`. -/
  normConst_eq : F.normConst = CH
  /-- The locality (b) for the walls of `π_n`. -/
  isLocal : F.IsLocal (wallGraph (ZMod (C.pi n hk.le).num)) (fun _ x ↦ (C.pi n hk.le).cubeOf x)
    (fun _ y ↦ C.cellCube n hk.le y)
  /-- `𝐇` reads `B'` on `𝖻(Ω_{n+1})` only. -/
  toFun_eq_of_eqOn_stepBonds : ∀ ⦃s : (C.pi n hk.le).Idx → ℂ⦄
    ⦃B₁ B₂ : Fin 4 → Site (C.cellNum n) → Matrix (Fin N) (Fin N) ℂ⦄,
    (s, B₁) ∈ F.domain → (s, B₂) ∈ F.domain →
    (∀ μ x, (μ, x) ∈ C.stepBonds hk σ.region → B₁ μ x = B₂ μ x) → F s B₁ = F s B₂
  /-- The bound `|∇_{U_{n+1}}𝐇(s, B')| ≤ C_𝐇|B'|` of the covariant differences, in the units of
  the step. -/
  norm_Dfw_le : ∀ ⦃s : (C.pi n hk.le).Idx → ℂ⦄
    ⦃B' : Fin 4 → Site (C.cellNum n) → Matrix (Fin N) (Fin N) ℂ⦄, (s, B') ∈ F.domain →
    ∀ μ ν x, ‖Dfw ((C.L : ℂ) ^ n)⁻¹ S.background.toConfig ν (F s B' μ) x‖ ≤ CH * ‖B'‖
  /-- (a′): at `‖B'‖ < ε` the moved background is a gauge transform of the minimal configuration
  at the block field. -/
  exists_move_eq_smul : ∀ (B' : Fin 4 → Site (C.cellNum n) → Matrix (Fin N) (Fin N) ℂ)
    (hB' : ∀ μ x, B' μ x ∈ G.lie), ‖B'‖ < ε →
      ∃ (hmem : ∀ μ x, (((C.L : ℂ) ^ n)⁻¹ • F 1 B') μ x ∈ G.lie)
        (u : GaugeTransform G.carrier C.size),
        S.background.move (((C.L : ℂ) ^ n)⁻¹ • F 1 B') hmem = u • S.blockBackground B' hB'

variable [NeZero N] {r : ℝ} {L : ℕ}

/-- **The setting of the localisation expansion at the step `S`** (Core `prop:parameter-field`,
`lem:step-field`, `prop:action-fluctuation`, on [WL]'s term without large-field regions), for the
numbers `K` of `thm:minimiser` with the block size `M_c = L^{eMc}` of the cubes, the data `D` of
the block size, a threshold `c`, the parameter `κ₁` of Core `def:block-size` and the constant `ε₁`
of the regularity of the data:
* the setting of `thm:minimiser` for the tests (`HistoryTests.MinimiserSetting`);
* the mean transports, `𝔱 = m` (`HistoryTests.UsesMeanTransports`), which the Core uses throughout
  the section of the step (`sec:fluctuation-field`, before `def:step-setting`);
* [WL]'s term: the label of the step has no large-field regions (`Label.NoLargeFields`);
* the setting of the step (Core `def:step-setting`, `DomainSeq.IsStepSetting`) for the new
  sequence and the data of the step after it, with the numbers of the tests and `B₃` of `K`:
  `M ≥ M_c`, the data regular with the constant `ε₁`, `4B₃ε₁ ≤ a^v_1`;
* `κ₁ ≥ 1` and the block size `M ≥ M_*(κ₁)` (Core `def:block-size`, `BlockSizeData.IsBlockSize`);
* the smallness of `ε₁`: `M ε₁ ≤ c` and `ε₁ ≤ c e^{-112κ₁}` (see the implementation notes of the
  module: `eq:background-admissible`, `thm:background-field` and `L³B₃ε₁ < γ ≤ c₁₂e^{-112κ₁}`). -/
structure IsLocalisationSetting (K : MinimiserConstants G r L) (hr : G.IsLogRadius r)
    (hG : G.LieInput) (eMc : ℕ) (D : RetainedSmallField.BlockSizeData) (c κ₁ ε₁ : ℝ) : Prop where
  /-- The setting of `thm:minimiser` for the tests. -/
  minimiserSetting : H.MinimiserSetting K hr hG eMc
  /-- The tests use the mean transports (Core, `sec:fluctuation-field`: "the mean transports are
  used, `𝔱 = m`"). -/
  usesMeanTransports : H.UsesMeanTransports
  /-- The label of the step has no large-field regions. -/
  noLargeFields : ℓ.NoLargeFields
  /-- The setting of the step (Core `def:step-setting`). -/
  isStepSetting : (ℓ.step σ S.hLR).toDomainSeq.IsStepSetting H.cubeTest.hr H.cubeTest.hG
    H.cubeTest.a₀v H.cubeTest.a₁v K.B₃ (C.L ^ eMc) n
    (Data.afterStep H.cubeTest.hr n hk S.V S.Vn) ε₁
  /-- `κ₁ ≥ 1` (Core `def:block-size`). -/
  one_le_κ₁ : 1 ≤ κ₁
  /-- The block size is at least `M_*(κ₁)` (Core `def:block-size`). -/
  isBlockSize : D.IsBlockSize κ₁ C.M
  /-- `M ε₁ ≤ c`. -/
  M_mul_le : (C.M : ℝ) * ε₁ ≤ c
  /-- `ε₁ ≤ c e^{-112κ₁}`. -/
  le_mul_exp : ε₁ ≤ c * Real.exp (-(112 * κ₁))

variable {S} {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput} {eMc : ℕ}
  {D : RetainedSmallField.BlockSizeData} {c c' κ₁ ε₁ : ℝ}

/-- **The setting of the localisation expansion is monotone in the threshold**: the setting with
the threshold `c'` is the setting with every `c ≥ c'`, the threshold entering through the upper
bounds `M ε₁ ≤ c` and `ε₁ ≤ c e^{-112κ₁}` only. -/
theorem IsLocalisationSetting.mono (h : S.IsLocalisationSetting K hr hG eMc D c' κ₁ ε₁)
    (hc : c' ≤ c) : S.IsLocalisationSetting K hr hG eMc D c κ₁ ε₁ :=
  { h with
    M_mul_le := h.M_mul_le.trans hc
    le_mul_exp := h.le_mul_exp.trans (mul_le_mul_of_nonneg_right hc (Real.exp_pos _).le) }

end HistoryTests.BoundaryChangeStep

/-! ### The field `V^{(n)}` off `𝖻(Ω_{n+1})` -/

namespace HistoryTests.BoundaryChangeStep

variable [NeZero N] {r : ℝ} {L : ℕ} {H : HistoryTests C G} {K : MinimiserConstants G r L}
  {hr : G.IsLogRadius r} {hG : G.LieInput} {eMc Mc n : ℕ} {ℓ : Label C n} {hk : n < C.k}
  {σ : ℓ.StepChoice hk} {ε₁ : ℝ}

/-- **`V^{(n)} = V_n` off `𝖻(Ω_{n+1})`** (Core, the remark after `def:step-setting`: off `𝖻(𝒪)`
the field `V^{(n)}` "is given by `V`"; `thm:minimiser`: the minimal configuration `U_{n+1}` has
the data as averages): in the setting of `thm:minimiser` for the tests, on a label without
large-field regions and in the setting of the step, for a step whose support has the numbers `M₁`,
`R₂` of `thm:minimiser`, the field `V^{(n)} = M^n(U_{n+1})` is the field `V_n` of the step at the
bonds of `T^{(n)}` outside `𝖻(Ω_{n+1})`.  These are bonds of the layer `Γ_n` of the new sequence
(`Ω_n = 𝕋`), and the minimiser has the data `V_n` as averages there (`fieldsWithData`), at the
bonds with both ends in the support; at `n = 0` the other bonds carry the datum `V₀ = V_n` of the
continuation.  So the block field (`blockField`) is `e^{iB'}V^{(n)}` with the field `V^{(n)}` of
`prop:action-fluctuation`, which is `V_n` off `𝖻(Ω_{n+1})`. -/
theorem evaluationField_apply_of_notMem (S : H.BoundaryChangeStep K.eM₁ K.R₂ σ)
    (hS : H.MinimiserSetting K hr hG eMc) (hℓ : ℓ.NoLargeFields)
    (hset : (ℓ.step σ S.hLR).toDomainSeq.IsStepSetting H.cubeTest.hr H.cubeTest.hG
      H.cubeTest.a₀v H.cubeTest.a₁v K.B₃ Mc n (Data.afterStep H.cubeTest.hr n hk S.V S.Vn) ε₁)
    {μ : Fin 4} {x : Site (C.cellNum n)} (hb : (μ, x) ∉ C.stepBonds hk σ.region) :
    S.evaluationField μ x = S.Vn μ x := by
  have hε₁ : ε₁ ≤ H.cubeTest.a₁v := hset.le_a₁v_of_one_le K.one_le_B₃
  have hU := (hS.axialMinimiser_mem _ S.W H.𝔱 hε₁
    fun j hj p hp _ ↦ hset.isRegularData j hj p hp (subset_univ _)).2
  rw [CubeSystem.mem_stepBonds, not_or] at hb
  by_cases hW : (C.cells n hk.le).centre x ∈ S.W.sites ∧
      (C.cells n hk.le).centre (x + unit _ μ) ∈ S.W.sites
  · have hlayer : (μ, x) ∈ (ℓ.step σ S.hLR).toDomainSeq.layerBonds n hk.le := by
      rw [DomainSeq.mem_layerBonds, Label.toDomainSeq_step_Ω, Function.update_self,
        Function.update_of_ne (Nat.succ_ne_self n).symm, hℓ.Ω_eq_univ le_rfl]
      exact ⟨Or.inl (mem_univ _), hb⟩
    exact (hU n hk.le (μ, x) hlayer hW.1 hW.2).trans (by rw [Data.afterStep_self])
  · obtain rfl : n = 0 := by
      by_contra hn
      have h1 : (ℓ.step σ S.hLR).toDomainSeq.Ω 1 = univ := by
        rw [Label.toDomainSeq_step_Ω, Function.update_of_ne (by omega), hℓ.Ω_eq_univ (by omega)]
      exact hW ⟨S.W.Ω_one_subset (h1 ▸ mem_univ _), S.W.Ω_one_subset (h1 ▸ mem_univ _)⟩
    obtain ⟨y, rfl⟩ : ∃ y : Site C.size, y.cast C.cellNum_zero.symm = x :=
      ⟨x.cast C.cellNum_zero, Site.cast_symm_cast _ _⟩
    have hy : (μ, y) ∉ bondsIn S.W.sites := by
      have h₁ : (C.cells 0 hk.le).centre (y.cast C.cellNum_zero.symm) = y :=
        C.centre_cells_zero_cast y
      have h₂ : (C.cells 0 hk.le).centre (y.cast C.cellNum_zero.symm + unit _ μ) = y + unit _ μ :=
        C.centre_cells_zero_cast_add_unit y μ
      rw [mem_bondsIn]
      exact fun h ↦ hW ⟨(congrArg (· ∈ S.W.sites) h₁).mpr h.1,
        (congrArg (· ∈ S.W.sites) h₂).mpr h.2⟩
    have h₀ : fieldAverage C.toScales H.cubeTest.hr 0 hk.le S.background μ
        (y.cast C.cellNum_zero.symm) = S.background μ ((y.cast C.cellNum_zero.symm).cast
          C.cellNum_zero) :=
      GField.cast_apply_eq (C.fineSize_cellNum (j := 0) (by omega)) _ μ _
    rw [evaluationField_eq, h₀, Site.cast_cast_symm, background, stepMinimiser,
      stepBackgroundField, SupportField.extend_of_notMem _ _ hy, Data.background_apply,
      Data.afterStep_self]

end HistoryTests.BoundaryChangeStep

/-! ### The existence of the field -/

/-- **The field of the localisation expansion of a step exists** (Core `prop:parameter-field`,
`lem:step-field`, `prop:action-fluctuation` and `thm:background-field`(iii), in the form of [WL]
`sec:localisation-expansion` (a)–(c)).  For the scale factor `L ≥ 28` (Core `def:walk-cubes`, used
by `lem:parameter-walks`) there are rates `ρ` of Core `def:block-size` with `δ₅ = 2⁻²¹δ_D` and
numbers `c₁₂ > 0`, `C₁₉ ≥ 0` (Core `prop:parameter-field`), which depend on `L` and the group
only, such that for the numbers `K` of `thm:minimiser` and the block size `M_c = L^{eMc}` of the
cube tests there are data `D` of the block size with these rates (the numbers of the theorems which
`def:block-size` cites, with `M_c = L^{eMc}`) and a threshold `c > 0` for which, in the setting of
the localisation expansion at any step `S` of the order `n` whose support has the numbers `M₁`,
`R₂` of `K` (`HistoryTests.BoundaryChangeStep.IsLocalisationSetting`), there is a field `F` (in
[WL] `𝐇`) of the localisation expansion of the step with the radii `R = e^{κ₁}`,
`ε = c₁₂e^{-112κ₁}` and the constant `C_𝐇 = 4C₁₉c₁(½, δ₅)e^{112κ₁}`
(`HistoryTests.BoundaryChangeStep.IsLocalisationField`).

The proof is cited from the Core: (b) is `prop:parameter-field`(iii), (iv); (c) and the bounds are
`lem:step-field`(i), (ii) at the top layer, applied by (b) to the restriction of `𝔟` to a
component; the field reads `B'` through `𝔟` only; (a′) is (a), `prop:action-fluctuation` and
`thm:background-field`(iii), with `V^{(n)} = V_n` off `𝖻(Ω_{n+1})`
(`HistoryTests.BoundaryChangeStep.evaluationField_apply_of_notMem`).  At `n = 0`,
`lem:step-field`(ii) does not apply (it asks points of scale `j(y) ≥ 1`): there the field is
[WL]'s order-zero field `s(Δ_b)B'(b)` restricted to `𝖻(Ω_1)`, whose bounds are elementary
(`C_𝐇 ≥ 2e^{κ₁}`, i.e. `C₁₉ ≥ ½`), with `u = 1` in (a′); [WL] drops the difference bounds at
`k = 0`. -/
theorem exists_stepLocalisationField [NeZero N] [ConnectedSpace G.carrier] {r : ℝ}
    (hr : G.IsLogRadius r) (hG : G.LieInput) {L : ℕ} (hL : 28 ≤ L) :
    ∃ (ρ : RetainedSmallField.BlockSizeRates) (c₁₂ C₁₉ : ℝ),
      ρ.δ₅ = 2⁻¹ ^ 21 * ρ.δD ∧ 0 < c₁₂ ∧ 0 ≤ C₁₉ ∧
      ∀ (K : MinimiserConstants G r L) (eMc : ℕ),
        ∃ (D : RetainedSmallField.BlockSizeData) (c : ℝ),
          D.rates = ρ ∧ D.L = L ∧ D.Mc = (L : ℝ) ^ eMc ∧ 0 < c ∧
          ∀ {C : CubeSystem} {H : HistoryTests C G} {n : ℕ} {ℓ : Label C n} {hk : n < C.k}
            {σ : ℓ.StepChoice hk} (S : H.BoundaryChangeStep K.eM₁ K.R₂ σ) {κ₁ ε₁ : ℝ},
            S.IsLocalisationSetting K hr hG eMc D c κ₁ ε₁ →
            ∃ F, S.IsLocalisationField (Real.exp κ₁) (c₁₂ * Real.exp (-(112 * κ₁)))
              (4 * C₁₉ * summationC1 L (1 / 2) ρ.δ₅ * Real.exp (112 * κ₁)) F := by
  sorry

/-- **In the setting of the localisation expansion a step is in the coordinate setting** (Core,
`def:step-setting`(iii) and `thm:fluctuation-coordinates`, the case of a step, at `W = M(V_n)` and
`V^{out}_n = V_n`): for the numbers `K` of `thm:minimiser` there is a number `c > 0`, depending on
`K` only (that of `exists_isCoordinateStep`), such that in the setting of the localisation
expansion at a step whose support has the numbers `M₁`, `R₂` of `K`
(`HistoryTests.BoundaryChangeStep.IsLocalisationSetting`, with any threshold), the step is in the
coordinate setting at `a_8` for every number `ε̂` with `ε₁ ≤ ε' = 2L²(1 + κ_s)ε̂ ≤ c` and every
`a_8` with `(2 + 4L³C_ul)a_8 ≤ a_7` (`HistoryTests.BoundaryChangeStep.IsCoordinateStep`).  The
setting has the setting of `thm:minimiser` and the mean transports, which give the case of a step
(`exists_isCoordinateStep`), and the data after the step are regular with the constant `ε₁`
(`def:step-setting`(iii)), hence `M(V_n) ∈ 𝒲`
(`HistoryTests.BoundaryChangeStep.coarseField_mem_stepRegularSet_of_isStepSetting`). -/
theorem exists_isCoordinateStep_of_isLocalisationSetting [NeZero N] [ConnectedSpace G.carrier]
    {r : ℝ} {L : ℕ} (K : MinimiserConstants G r L) (hr : G.IsLogRadius r) (hG : G.LieInput) :
    ∃ c > (0 : ℝ), ∀ {eMc : ℕ} {D : RetainedSmallField.BlockSizeData} {C : CubeSystem}
      {H : HistoryTests C G} {n : ℕ} {ℓ : Label C n} {hk : n < C.k} {σ : ℓ.StepChoice hk}
      (S : H.BoundaryChangeStep K.eM₁ K.R₂ σ) {c' κ₁ ε₁ : ℝ},
      S.IsLocalisationSetting K hr hG eMc D c' κ₁ ε₁ → ∀ ⦃ε a₈ : ℝ⦄, ε₁ ≤ H.newDataConstant ε →
        H.newDataConstant ε ≤ c →
        (2 + 4 * C.L ^ 3 * unitConst H.cubeTest.r C.L) * a₈ ≤ unitFixedRadius H.cubeTest.r C.L →
        S.IsCoordinateStep ε a₈ := by
  obtain ⟨c, hc, hS⟩ := HistoryTests.exists_isCoordinateStep K hr hG
  refine ⟨c, hc, fun {eMc _ C H n _ _ _} S _ _ _ hset ε a₈ hε₁ hε ha₈ ↦ ?_⟩
  exact hS H hset.minimiserSetting hset.usesMeanTransports S hε
    (S.coarseField_mem_stepRegularSet_iff.1
      (S.coarseField_mem_stepRegularSet_of_isStepSetting hset.isStepSetting hε₁)) ha₈

/-- **The field of the localisation expansion of a step exists, and the step is in the coordinate
setting** (`exists_stepLocalisationField` and `exists_isCoordinateStep_of_isLocalisationSetting`
together, with the smaller of their two thresholds; Core `prop:parameter-field`,
`lem:step-field`, `prop:action-fluctuation`, `def:step-setting`(iii) and
`thm:fluctuation-coordinates`): with the numbers of `exists_stepLocalisationField`, in the setting
of the localisation expansion at the threshold `c` there is a field `F` of the localisation
expansion of the step, and the step is in the coordinate setting at `a_8` for every `ε̂` with
`ε₁ ≤ 2L²(1 + κ_s)ε̂ ≤ c` and every `a_8` with `(2 + 4L³C_ul)a_8 ≤ a_7`.  These are the two
hypotheses of the expansion of the words at the configuration of integration
(`IsLocalisationField.prod_ntrL_hol_oldBackground_eq_sum_of_mem_fluctDomain`). -/
theorem exists_stepLocalisationField_isCoordinateStep [NeZero N] [ConnectedSpace G.carrier]
    {r : ℝ} (hr : G.IsLogRadius r) (hG : G.LieInput) {L : ℕ} (hL : 28 ≤ L) :
    ∃ (ρ : RetainedSmallField.BlockSizeRates) (c₁₂ C₁₉ : ℝ),
      ρ.δ₅ = 2⁻¹ ^ 21 * ρ.δD ∧ 0 < c₁₂ ∧ 0 ≤ C₁₉ ∧
      ∀ (K : MinimiserConstants G r L) (eMc : ℕ),
        ∃ (D : RetainedSmallField.BlockSizeData) (c : ℝ),
          D.rates = ρ ∧ D.L = L ∧ D.Mc = (L : ℝ) ^ eMc ∧ 0 < c ∧
          ∀ {C : CubeSystem} {H : HistoryTests C G} {n : ℕ} {ℓ : Label C n} {hk : n < C.k}
            {σ : ℓ.StepChoice hk} (S : H.BoundaryChangeStep K.eM₁ K.R₂ σ) {κ₁ ε₁ : ℝ},
            S.IsLocalisationSetting K hr hG eMc D c κ₁ ε₁ →
            ∃ F, S.IsLocalisationField (Real.exp κ₁) (c₁₂ * Real.exp (-(112 * κ₁)))
              (4 * C₁₉ * summationC1 L (1 / 2) ρ.δ₅ * Real.exp (112 * κ₁)) F ∧
              ∀ ⦃ε a₈ : ℝ⦄, ε₁ ≤ H.newDataConstant ε → H.newDataConstant ε ≤ c →
                (2 + 4 * C.L ^ 3 * unitConst H.cubeTest.r C.L) * a₈ ≤
                  unitFixedRadius H.cubeTest.r C.L → S.IsCoordinateStep ε a₈ := by
  obtain ⟨ρ, c₁₂, C₁₉, hρ, hc₁₂, hC₁₉, hF⟩ := exists_stepLocalisationField hr hG hL
  refine ⟨ρ, c₁₂, C₁₉, hρ, hc₁₂, hC₁₉, fun K eMc ↦ ?_⟩
  obtain ⟨D, c₀, hD, hDL, hDM, hc₀, hF⟩ := hF K eMc
  obtain ⟨c₁, hc₁, hcoord⟩ := exists_isCoordinateStep_of_isLocalisationSetting K hr hG
  refine ⟨D, min c₀ c₁, hD, hDL, hDM, lt_min hc₀ hc₁, fun S κ₁ ε₁ hS ↦ ?_⟩
  obtain ⟨F, hF⟩ := hF S (hS.mono (min_le_left _ _))
  exact ⟨F, hF, fun ε a₈ hε₁ hε ha₈ ↦ hcoord S hS hε₁ (hε.trans (min_le_right _ _)) ha₈⟩

/-! ### The expansion of the words at the step -/

namespace HistoryTests.BoundaryChangeStep

variable {H : HistoryTests C G} {eM₁ R₂ : ℕ}
  {n : ℕ} {ℓ : Label C n} {hk : n < C.k} {σ : ℓ.StepChoice hk} {S : H.BoundaryChangeStep eM₁ R₂ σ}
  {R ε CH : ℝ} {F : LocalisationField G C.size (C.cellNum n) (C.pi n hk.le).Idx}

/-- **[WL] `lem:word-expansion` for the empty family at the step `n`** ([WL]
`sec:localisation-expansion`, "The expansion of a word", `eq:word-expansion` with `𝔅 = ∅`): for a
field `𝐇` of the localisation expansion of the step (`IsLocalisationField`, given by
`exists_stepLocalisationField`), closed loops `γ_c` of the fine lattice with representations `π_c`
and a field `B'` with values in `𝔤` and `‖B'‖ < ε`, the product `Π_c ntr π_c(U(γ_c))` of the
leading words at the minimal configuration `U` at the block field `e^{iB'}V^{(n)}` is
`Σ_𝔜 w(∅, 𝔜)`, the sum over the families `𝔜` of connected, pairwise separated unions of cubes of
`π_n` each of which contains the initial site of the positive bond carrying a fine bond of a loop
([WL]'s range), of the terms formed with the transports `π_c(e^{iη𝐇(s, B')}U_{n+1}(b))`,
`η = L^{-n}`.  The words of closed loops are gauge invariant, and (a′) identifies the minimal
configuration with `e^{iη𝐇(1, B')}U_{n+1}` up to a gauge transformation
(`IsArcFamily.prod_ntrL_hol_eq_sum_of_move_eq_smul`).  Its term of `𝔜 = ∅` is the product of the
leading words at `U_{n+1}`, those of the step `n + 1`
(`IsArcFamily.expansionTerm_moveTransport_empty_eq_prod`). -/
theorem IsLocalisationField.prod_ntrL_hol_eq_sum (hF : S.IsLocalisationField R ε CH F)
    (hG : G.LieInput) [DecidablePred (wallGraph (ZMod (C.pi n hk.le).num)).IsComponentFamily]
    {κ : Type*} [Fintype κ] [DecidableEq κ] {d : κ → ℕ} (π : ∀ c, UnitaryRep G (d c))
    {γ : κ → List (Bond C.size)} {x : κ → Site C.size} (hγ : ∀ c, IsPathFromTo (x c) (γ c) (x c))
    {Q : Type*} [DecidableEq Q] {ints : Q → Finset (Σ c, CyclicArc (γ c).length)}
    (h : IsArcFamily ints (∅ : Finset Q))
    (B' : Fin 4 → Site (C.cellNum n) → Matrix (Fin N) (Fin N) ℂ) (hB' : ∀ μ x, B' μ x ∈ G.lie)
    (hB'ε : ‖B'‖ < ε) :
    ∏ c, ntrL (π c ((S.blockBackground B' hB').hol (γ c)) : Matrix (Fin (d c)) (Fin (d c)) ℂ) =
      ∑ 𝔜 ∈ (C.pi n hk.le).activeFamilies ints ∅
          (fun b ↦ {(C.pi n hk.le).cubeOf b.posCoord.2}) (fun _ ↦ ∅),
        h.expansionTerm (C.pi n hk.le) (fun b ↦ {(C.pi n hk.le).cubeOf b.posCoord.2}) (fun _ ↦ ∅)
          (fun _ ↦ ntrL) (F.moveTransport hG ((C.L : ℂ) ^ n)⁻¹ S.background B' π)
          (fun _ W ↦ isEmptyElim W) 𝔜 := by
  obtain ⟨hmem, u, hu⟩ := hF.exists_move_eq_smul B' hB' hB'ε
  exact h.prod_ntrL_hol_eq_sum_of_move_eq_smul hG (C.pi n hk.le) _ S.background π _
    hF.isLocal (hF.fieldRadius_eq ▸ hB'ε) (fun _ ↦ mem_singleton_self _) hγ hmem hu

/-- **[WL] `lem:word-expansion` for the empty family at the configuration of integration** ([WL]
`sec:localisation-expansion`, "The expansion of a word", with `𝔅 = ∅`): for a field `𝐇` of the
localisation expansion of the step, closed loops `γ_c` of the fine lattice with representations
`π_c` and a fluctuation `A` of the step whose field `B'(A) = g_nCA - hD̃(g_nCA)` (`moveField`) has
`‖B'(A)‖ < ε`, the product `Π_c ntr π_c(U_n(A)(γ_c))` of the leading words at the configuration of
integration `U_n(A)` (`oldBackground`) is `Σ_𝔜 w(∅, 𝔜)`, with the transports
`π_c(e^{iη𝐇(s, B'(A))}U_{n+1}(b))`.  The configuration of integration is the minimal configuration
at the block field of `B'(A)` (`oldBackground_eq_blockBackground`), at which
`prod_ntrL_hol_eq_sum` expands the words. -/
theorem IsLocalisationField.prod_ntrL_hol_oldBackground_eq_sum
    (hF : S.IsLocalisationField R ε CH F) (hG : G.LieInput)
    [DecidablePred (wallGraph (ZMod (C.pi n hk.le).num)).IsComponentFamily]
    {κ : Type*} [Fintype κ] [DecidableEq κ] {d : κ → ℕ} (π : ∀ c, UnitaryRep G (d c))
    {γ : κ → List (Bond C.size)} {x : κ → Site C.size} (hγ : ∀ c, IsPathFromTo (x c) (γ c) (x c))
    {Q : Type*} [DecidableEq Q] {ints : Q → Finset (Σ c, CyclicArc (γ c).length)}
    (h : IsArcFamily ints (∅ : Finset Q)) (A : S.unitBonds → GaugeGroup.LieSpace S.P.hG)
    (hA : ‖S.moveField A‖ < ε) :
    ∏ c, ntrL (π c ((S.oldBackground A).hol (γ c)) : Matrix (Fin (d c)) (Fin (d c)) ℂ) =
      ∑ 𝔜 ∈ (C.pi n hk.le).activeFamilies ints ∅
          (fun b ↦ {(C.pi n hk.le).cubeOf b.posCoord.2}) (fun _ ↦ ∅),
        h.expansionTerm (C.pi n hk.le) (fun b ↦ {(C.pi n hk.le).cubeOf b.posCoord.2}) (fun _ ↦ ∅)
          (fun _ ↦ ntrL) (F.moveTransport hG ((C.L : ℂ) ^ n)⁻¹ S.background (S.moveField A) π)
          (fun _ W ↦ isEmptyElim W) 𝔜 := by
  rw [S.oldBackground_eq_blockBackground A]
  exact hF.prod_ntrL_hol_eq_sum hG π hγ h _ (S.moveField_mem_lie A) hA

/-- **[WL] `lem:word-expansion` for the empty family at the configuration of integration, on the
fluctuations with `g_n‖A‖_∞ ≤ a`** ([WL] `sec:localisation-expansion`: `g_n‖A‖_∞` small enough
that `‖B'(A)‖_∞ < ε`): for a step in the coordinate setting at `a_8` (`IsCoordinateStep`: a
reference family of the step whose set `𝒲` contains `W = M(V_n)`, and the first condition
`(2 + 4L³C_ul)a_8 ≤ a_7` of `eq:coordinates-constant`), for `g_n ≥ 0`,
`0 ≤ a ≤ a_8` with `(7/6)(1 + 2L³C_ul)a < ε` and a fluctuation `A` with `g_n‖A‖_∞ ≤ a`, the bound
`‖B'(A)‖_∞ ≤ (7/6)(1 + 2L³C_ul)a` (`norm_moveField_le`) gives the hypothesis of
`prod_ntrL_hol_oldBackground_eq_sum`. -/
theorem IsLocalisationField.prod_ntrL_hol_oldBackground_eq_sum_of_mem_fluctDomain
    (hF : S.IsLocalisationField R ε CH F) (hG : G.LieInput)
    [DecidablePred (wallGraph (ZMod (C.pi n hk.le).num)).IsComponentFamily]
    {κ : Type*} [Fintype κ] [DecidableEq κ] {d : κ → ℕ} (π : ∀ c, UnitaryRep G (d c))
    {γ : κ → List (Bond C.size)} {x : κ → Site C.size} (hγ : ∀ c, IsPathFromTo (x c) (γ c) (x c))
    {Q : Type*} [DecidableEq Q] {ints : Q → Finset (Σ c, CyclicArc (γ c).length)}
    (h : IsArcFamily ints (∅ : Finset Q)) {ε' a a₈ : ℝ} (hS : S.IsCoordinateStep ε' a₈)
    (hg : 0 ≤ S.g) (ha : 0 ≤ a) (haa₈ : a ≤ a₈)
    (haε : 7 / 6 * (1 + 2 * C.L ^ 3 * unitConst H.cubeTest.r C.L) * a < ε)
    {A : S.unitBonds → GaugeGroup.LieSpace S.P.hG} (hA : A ∈ fluctDomain S.P.hG S.g a) :
    ∏ c, ntrL (π c ((S.oldBackground A).hol (γ c)) : Matrix (Fin (d c)) (Fin (d c)) ℂ) =
      ∑ 𝔜 ∈ (C.pi n hk.le).activeFamilies ints ∅
          (fun b ↦ {(C.pi n hk.le).cubeOf b.posCoord.2}) (fun _ ↦ ∅),
        h.expansionTerm (C.pi n hk.le) (fun b ↦ {(C.pi n hk.le).cubeOf b.posCoord.2}) (fun _ ↦ ∅)
          (fun _ ↦ ntrL) (F.moveTransport hG ((C.L : ℂ) ^ n)⁻¹ S.background (S.moveField A) π)
          (fun _ W ↦ isEmptyElim W) 𝔜 :=
  hF.prod_ntrL_hol_oldBackground_eq_sum hG π hγ h A
    ((S.norm_moveField_le hS hg ha haa₈ hA).trans_lt haε)

/-- **The local bound of the covariant differences** ([WL] `sec:localisation-expansion`(c), the
second bound of `eq:localised-h-bound`: `|∇_{U_{n+1}}𝐇_Y(s, B')| ≤ C_𝐇|B'|_Y`): on the polydisc,
for parameters vanishing outside a set `Y` of cubes, the covariant differences of `𝐇(s, B')` at
`U_{n+1}`, in the units of the step, are at most `C_𝐇‖B'_Y‖`, with the restriction `B'_Y` of `B'` to
the bonds whose cube lies in `Y` (`cubeIndicator`), whose norm is `|B'|_Y`.  The field at `B'` is
the field at `B'_Y` (`LocalisationField.IsLocal.toFun_congr_right`), to which the bound
`IsLocalisationField.norm_Dfw_le` applies; the field `𝐇_Y` of [WL] at the parameters `s` on a
component `Y` of `𝔖` and `0` elsewhere is such a field. -/
theorem IsLocalisationField.norm_Dfw_le_norm_cubeIndicator (hF : S.IsLocalisationField R ε CH F)
    {s : (C.pi n hk.le).Idx → ℂ} {B' : Fin 4 → Site (C.cellNum n) → Matrix (Fin N) (Fin N) ℂ}
    (hp : (s, B') ∈ F.domain) {Y : Finset (C.pi n hk.le).Idx} (hs : ∀ i ∉ Y, s i = 0)
    (μ ν : Fin 4) (x : Site C.size) :
    ‖Dfw ((C.L : ℂ) ^ n)⁻¹ S.background.toConfig ν (F s B' μ) x‖ ≤
      CH * ‖cubeIndicator (fun _ y ↦ C.cellCube n hk.le y) (Y : Set (C.pi n hk.le).Idx) B'‖ := by
  have hpY : (s, cubeIndicator (fun _ y ↦ C.cellCube n hk.le y) (Y : Set _) B') ∈ F.domain :=
    F.mem_domain_of_norm_le hp le_rfl norm_cubeIndicator_le
  rw [hF.isLocal.toFun_congr_right hp hpY hs
    fun μ x h ↦ (cubeIndicator_of_mem (Finset.mem_coe.2 h)).symm]
  exact hF.norm_Dfw_le hpY μ ν x

end HistoryTests.BoundaryChangeStep

/-! ### The expansion of the words in the setting of the localisation expansion -/

/-- **[WL] `lem:word-expansion` for the empty family at the configuration of integration, in the
setting of the localisation expansion** ([WL] `sec:localisation-expansion`, "The expansion of a
word", with `𝔅 = ∅`; Core `prop:parameter-field`, `lem:step-field`, `prop:action-fluctuation`,
`thm:fluctuation-coordinates`): with the numbers of `exists_stepLocalisationField`, in the setting
of the localisation expansion at the threshold `c` at any step of the order `n` (not only the step
of a fibre of `thm:step-identity`) there is a field `𝐇` of the localisation expansion of the step
such that for every `ε̂` with `ε₁ ≤ 2L²(1 + κ_s)ε̂ ≤ c`, every `a ≥ 0` with
`(2 + 4L³C_ul)a ≤ a_7` and `(7/6)(1 + 2L³C_ul)a < c₁₂e^{-112κ₁}`, `g_n ≥ 0`, closed loops `γ_c` of
the fine lattice with representations `π_c` and every fluctuation `A` with `g_n‖A‖_∞ ≤ a`, the
product `Π_c ntr π_c(U_n(A)(γ_c))` of the leading words at the configuration of integration is
`Σ_𝔜 w(∅, 𝔜)`, with the transports `π_c(e^{iη𝐇(s, B'(A))}U_{n+1}(b))`.  The step is in the
coordinate setting at `a` (`exists_stepLocalisationField_isCoordinateStep`), and
`IsLocalisationField.prod_ntrL_hol_oldBackground_eq_sum_of_mem_fluctDomain` applies. -/
theorem exists_stepLocalisationField_prod_ntrL_hol_oldBackground_eq_sum [NeZero N]
    [ConnectedSpace G.carrier] {r : ℝ} (hr : G.IsLogRadius r) (hG : G.LieInput) {L : ℕ}
    (hL : 28 ≤ L) :
    ∃ (ρ : RetainedSmallField.BlockSizeRates) (c₁₂ C₁₉ : ℝ),
      ρ.δ₅ = 2⁻¹ ^ 21 * ρ.δD ∧ 0 < c₁₂ ∧ 0 ≤ C₁₉ ∧
      ∀ (K : MinimiserConstants G r L) (eMc : ℕ),
        ∃ (D : RetainedSmallField.BlockSizeData) (c : ℝ),
          D.rates = ρ ∧ D.L = L ∧ D.Mc = (L : ℝ) ^ eMc ∧ 0 < c ∧
          ∀ {C : CubeSystem} {H : HistoryTests C G} {n : ℕ} {ℓ : Label C n} {hk : n < C.k}
            {σ : ℓ.StepChoice hk} (S : H.BoundaryChangeStep K.eM₁ K.R₂ σ) {κ₁ ε₁ : ℝ},
            S.IsLocalisationSetting K hr hG eMc D c κ₁ ε₁ →
            ∃ F, S.IsLocalisationField (Real.exp κ₁) (c₁₂ * Real.exp (-(112 * κ₁)))
              (4 * C₁₉ * summationC1 L (1 / 2) ρ.δ₅ * Real.exp (112 * κ₁)) F ∧
              ∀ ⦃ε a : ℝ⦄, ε₁ ≤ H.newDataConstant ε → H.newDataConstant ε ≤ c → 0 ≤ a →
                (2 + 4 * C.L ^ 3 * unitConst H.cubeTest.r C.L) * a ≤
                  unitFixedRadius H.cubeTest.r C.L →
                7 / 6 * (1 + 2 * C.L ^ 3 * unitConst H.cubeTest.r C.L) * a <
                  c₁₂ * Real.exp (-(112 * κ₁)) → 0 ≤ S.g →
                ∀ [DecidablePred (wallGraph (ZMod (C.pi n hk.le).num)).IsComponentFamily]
                  {κ : Type*} [Fintype κ] [DecidableEq κ] {d : κ → ℕ}
                  (π : ∀ c, UnitaryRep G (d c)) {γ : κ → List (Bond C.size)}
                  {x : κ → Site C.size}, (∀ c, IsPathFromTo (x c) (γ c) (x c)) →
                ∀ {Q : Type*} [DecidableEq Q] {ints : Q → Finset (Σ c, CyclicArc (γ c).length)}
                  (h : IsArcFamily ints (∅ : Finset Q))
                  {A : S.unitBonds → GaugeGroup.LieSpace S.P.hG},
                  A ∈ fluctDomain S.P.hG S.g a →
                  ∏ c, ntrL (π c ((S.oldBackground A).hol (γ c)) :
                      Matrix (Fin (d c)) (Fin (d c)) ℂ) =
                    ∑ 𝔜 ∈ (C.pi n hk.le).activeFamilies ints ∅
                        (fun b ↦ {(C.pi n hk.le).cubeOf b.posCoord.2}) (fun _ ↦ ∅),
                      h.expansionTerm (C.pi n hk.le) (fun b ↦ {(C.pi n hk.le).cubeOf b.posCoord.2})
                        (fun _ ↦ ∅) (fun _ ↦ ntrL)
                        (F.moveTransport hG ((C.L : ℂ) ^ n)⁻¹ S.background (S.moveField A) π)
                        (fun _ W ↦ isEmptyElim W) 𝔜 := by
  obtain ⟨ρ, c₁₂, C₁₉, hρ, hc₁₂, hC₁₉, hF⟩ := exists_stepLocalisationField_isCoordinateStep hr hG hL
  refine ⟨ρ, c₁₂, C₁₉, hρ, hc₁₂, hC₁₉, fun K eMc ↦ ?_⟩
  obtain ⟨D, c, hD, hDL, hDM, hc, hF⟩ := hF K eMc
  refine ⟨D, c, hD, hDL, hDM, hc, fun S κ₁ ε₁ hS ↦ ?_⟩
  obtain ⟨F, hF, hcoord⟩ := hF S hS
  exact ⟨F, hF, fun ε a hε₁ hε ha ha₇ haε hg _ _ _ _ _ π _ _ hγ _ _ _ h _ hA ↦
    hF.prod_ntrL_hol_oldBackground_eq_sum_of_mem_fluctDomain hG π hγ h (hcoord hε₁ hε ha₇) hg ha
      le_rfl haε hA⟩

/-! ### The expansion of the words in the setting of the step identity -/

namespace HistoryTests.StepIdentitySetting

variable [NeZero N] {r : ℝ} {L : ℕ} {H : HistoryTests C G} {O : OldTestsConstants}
  {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput} {eMc n : ℕ}
  {ℓ : Label C n} {hk : n < C.k} (T : H.StepIdentitySetting O K hr hG eMc ℓ hk)
  {σ : ℓ.StepChoice hk} {Vout : ℓ.stepOutBonds σ.region → G.carrier}
  {w : (ℓ.stepCoordinateSets T.hLR σ.region).coarse → G.carrier}
  {R ε CH : ℝ} {F : LocalisationField G C.size (C.cellNum n) (C.pi n hk.le).Idx}

/-- **[WL] `lem:word-expansion` for the empty family at the configuration of integration, in the
setting of `thm:step-identity`** ([WL] `sec:localisation-expansion`; Core, the proof of
`lem:step-term`): at the step of a fibre `(W, V^{out}_n)` with `W ∈ 𝒲` (`fibreStep`), for a field
`𝐇` of the localisation expansion of that step and a fluctuation `A` of the domain of the integral
over `A` of `eq:step-identity`, `g_n‖A‖_∞ ≤ (π/2)C₁₂ε_n`, the product of the leading words at the
configuration of integration `U_n(A)` is `Σ_𝔜 w(∅, 𝔜)`, if `(7/6)(1 + 2L³C_ul)(π/2)C₁₂ε_n < ε`.
The step is in the coordinate setting (`isCoordinateStep_fibreStep`) at the radius `(π/2)C₁₂ε_n`
(`FluctuationScaleHyp.mul_stepRadius_le`), and
`IsLocalisationField.prod_ntrL_hol_oldBackground_eq_sum_of_mem_fluctDomain` applies. -/
theorem prod_ntrL_hol_oldBackground_fibreStep_eq_sum (hw : w ∈ T.regularSet σ.region Vout)
    (hF : (T.fibreStep σ w Vout).IsLocalisationField R ε CH F) (hG' : G.LieInput)
    [DecidablePred (wallGraph (ZMod (C.pi n hk.le).num)).IsComponentFamily]
    {κ : Type*} [Fintype κ] [DecidableEq κ] {d : κ → ℕ} (π : ∀ c, UnitaryRep G (d c))
    {γ : κ → List (Bond C.size)} {x : κ → Site C.size} (hγ : ∀ c, IsPathFromTo (x c) (γ c) (x c))
    {Q : Type*} [DecidableEq Q] {ints : Q → Finset (Σ c, CyclicArc (γ c).length)}
    (h : IsArcFamily ints (∅ : Finset Q))
    (hε : 7 / 6 * (1 + 2 * C.L ^ 3 * unitConst H.cubeTest.r C.L) * H.stepRadius O n < ε)
    {A : ℓ.regionUnitBonds σ.region → GaugeGroup.LieSpace H.cubeTest.hG}
    (hA : A ∈ fluctDomain H.cubeTest.hG T.g (H.stepRadius O n)) :
    ∏ c, ntrL (π c (((T.fibreStep σ w Vout).oldBackground A).hol (γ c)) :
        Matrix (Fin (d c)) (Fin (d c)) ℂ) =
      ∑ 𝔜 ∈ (C.pi n hk.le).activeFamilies ints ∅
          (fun b ↦ {(C.pi n hk.le).cubeOf b.posCoord.2}) (fun _ ↦ ∅),
        h.expansionTerm (C.pi n hk.le) (fun b ↦ {(C.pi n hk.le).cubeOf b.posCoord.2}) (fun _ ↦ ∅)
          (fun _ ↦ ntrL) (F.moveTransport hG' ((C.L : ℂ) ^ n)⁻¹ (T.fibreStep σ w Vout).background
            ((T.fibreStep σ w Vout).moveField A) π)
          (fun _ W ↦ isEmptyElim W) 𝔜 :=
  have hS := T.isCoordinateStep_fibreStep hw
  hF.prod_ntrL_hol_oldBackground_eq_sum_of_mem_fluctDomain hG' π hγ h
    ⟨hS.isStepReferenceFamily, hS.mem_stepRegularSet, T.hyp.mul_stepRadius_le⟩ T.hyp.g_pos.le
    (H.stepRadius_nonneg O n) le_rfl hε hA

end HistoryTests.StepIdentitySetting

end WilsonLoop

end CoreLean
