import CoreLean.WilsonLoop.Core.CompressedDrazinAnalytic
import CoreLean.WilsonLoop.Core.CompressedInverseAnalytic
import CoreLean.WilsonLoop.Core.LandauOperatorsAnalytic
import CoreLean.WilsonLoop.Core.LevelCurrents
import CoreLean.WilsonLoop.Core.LevelLandauInvertible
import CoreLean.WilsonLoop.Core.LevelStepTranslation

/-!
# The three terms of the form of the step are real analytic on the Bloch cosets

Supplement `S-sec:symbols` ("Cosets") and `S-prop:current-terms`(c).  On the torus `𝕋_m` of the
chain for the step `n + 1`, at the level `j ≤ n`, the form `Δ^{(j)}(U, c)` of the step
(`stepUnitForm`, `S-eq:step-form`) is the symmetrisation of the sum of three terms
(`unitFormWith`):

`⟨B, ((Q G₁(U, c) Q^*)ᴰ - 𝖺) B'⟩ - 2 ⟨H₁(U, J(U)) h C̃^{(2)}(B, B'), c⟩ + 𝐆^{(2)}(B, B')`.

The analyticity of the form on the chart of the Bloch block of a coset `𝒪 ≠ ℤp`, along continuous
linear families of fields and invariant currents near `(U, c) = (1, 0)`, is a property of a family
of forms of the steps (`ZeroCouplingSetting.IsCosetAnalyticForm`) which is stable under sums, real
multiples and transposition.  This file names it, proves these closure properties, and reduces
the analyticity of the form of the step to that of its three terms, which are of different
natures:

* the first term reads `G₁(U, c)` on the block of `𝒪` only, through compressed Drazin inverses,
  analytic where the compressed operators are injective on the block, as at `U = 1`
  (`eventually_isCosetAnalyticForm_stepBlockForm`, sorried);
* the second term leaves the block (`C̃^{(2)}` of two vectors of the block of `𝒪` has a component on
  the coset `ℤp`) and reads the operator `H₁(U, J(U)) = H₁(U)` of the pair on the whole space,
  built from the global inverses of Core `def:landau-operators`, analytic near `U = 1`
  (`eventually_isCosetAnalyticForm_stepCurrentForm`, sorried);
* the third term `𝐆^{(2)}` is an explicit analytic function of the average of the configuration
  (`eventually_isCosetAnalyticForm_unitGaugeForm`, sorried).

## Main definitions

* `CoreLean.WilsonLoop.ZeroCouplingSetting.IsCosetAnalyticForm P β`: along every continuous linear
  family of fields `ℓ` and of currents `κ` invariant under the kernel `T_p` of a character, the real
  parts of the values of the forms `β(U(ℓ x), κ x)` of the data of the levels on the chart of two
  vectors of a Bloch block of a coset `𝒪 ≠ ℤp` are real analytic at `x = 0`.

## Main statements

* `IsCosetAnalyticForm.add`, `sub`, `ofReal_smul`, `flip`, `congr`: closure properties.
* `eventually_isCosetAnalyticForm_stepUnitForm`: the form of the step has the property, from its
  three terms.

## References

* Supplement (`BALABAN_SUPPLEMENT.tex`), `S-sec:symbols` ("Cosets"), `S-prop:current-terms`(b),
  (c), `S-eq:step-form`.
* Core `def:landau-operators`(iv), `def:unit-form`.
-/

open Filter Representation
open scoped Topology

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ}

open _root_.CoreLean.GaugeGroup

variable [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}

namespace ZeroCouplingSetting

universe u v

/-- **A family of forms of the steps is analytic on the Bloch cosets** (Supplement
`S-sec:symbols`, "Cosets"; `S-prop:current-terms`(c): "On `X_𝒪`, `𝓕` is real-analytic in `(t, j)`
near `(0, 0)`"): on every torus of the chain which admits the step `n + 1`, for continuous linear
maps `ℓ` into the fields of `T^{(n+1)}` and `κ` into the currents of the level `j ≤ n`, a finite
group `H` acting on `T^{(n+1)}` by the translations `θ` and a character `ψ₀` of `H` whose kernel
`T_p` fixes every `ℓ x` and every `κ x`, every block `O = {𝒪, -𝒪}` with `𝒪 ≠ ℤp` and `v`, `w` in
the block on `O`, `x ↦ Re β(U(ℓ x), κ x)(C v, C w)` is real analytic at `0`.  Here `β(U, c)` is the
form `β` at the data of the level at `U` (`levelUnitData`) and the current `c`, `U(ℓ x)` is the
Landau configuration of the chain (`chainLandauConfig`), and `C = P ∘ lieForm` is the chart of the
data (`UnitFormData.proj`). -/
def IsCosetAnalyticForm (P : ZeroCouplingSetting G L)
    (β : ∀ {L m : ℕ} [NeZero (L * m)] (d : UnitFormData N L m),
      Form1 N (SequenceAverages.N0 d.S) → LinearMap.BilinForm ℂ (Form1 N (L * m))) : Prop :=
  ∀ n m : ℕ, (P.chainScales n m).AdmitsStep (L ^ P.e) (n + 1) →
    ∀ {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F]
      (ℓ : F →L[ℝ] (Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) →
        LieSpace G.lieInput_of_compactSpace))
      {H : Type v} [AddCommGroup H] [Fintype H]
      (θ : H →+ Site ((P.chainScales n m).cellNum (n + 1))) (ψ₀ : AddChar H ℂ),
      (∀ x, ∀ y ∈ ψ₀.ker, (LatticeSymm.translation (θ y)).fieldEquiv _ (ℓ x) = ℓ x) →
        ∀ O ∈ ψ₀.nonzeroBlochPairs, ∀ j (hj : j ≤ n) (κ : F →L[ℝ] P.LevelCurrents n m j hj),
          (∀ x, ∀ y ∈ ψ₀.ker, ∀ μ z,
            (κ x).ofLp (μ, P.levelFineTranslationHom n m j hj (θ y) + z) = (κ x).ofLp (μ, z)) →
          ∀ v ∈ ((P.levelSets n m j hj).starRep (P.isTranslationInvariant_levelSets n m j hj)
              ((P.levelTranslationHom n m j).comp θ)
              (LieSpace G.lieInput_of_compactSpace)).blochBlock ψ₀ O,
          ∀ w ∈ ((P.levelSets n m j hj).starRep (P.isTranslationInvariant_levelSets n m j hj)
              ((P.levelTranslationHom n m j).comp θ)
              (LieSpace G.lieInput_of_compactSpace)).blochBlock ψ₀ O,
          AnalyticAt ℝ (fun x ↦ (β (P.levelUnitData n m j hj (P.chainLandauConfig n m (ℓ x)))
            (LieSpace.valForm1L2 G.lieInput_of_compactSpace _ (κ x))
            ((P.levelUnitData n m j hj (P.chainLandauConfig n m (ℓ x))).proj
              (lieForm G.lieInput_of_compactSpace _ (WithLp.ofLp v)))
            ((P.levelUnitData n m j hj (P.chainLandauConfig n m (ℓ x))).proj
              (lieForm G.lieInput_of_compactSpace _ (WithLp.ofLp w)))).re) 0

namespace IsCosetAnalyticForm

variable {P : ZeroCouplingSetting G L}
  {β β' : ∀ {L m : ℕ} [NeZero (L * m)] (d : UnitFormData N L m),
    Form1 N (SequenceAverages.N0 d.S) → LinearMap.BilinForm ℂ (Form1 N (L * m))}

/-- The property depends on the forms only. -/
theorem congr (h : P.IsCosetAnalyticForm.{u, v} β)
    (hβ : ∀ {L m : ℕ} [NeZero (L * m)] (d : UnitFormData N L m) c, β d c = β' d c) :
    P.IsCosetAnalyticForm.{u, v} β' := by
  intro n m hm F _ _ ℓ H _ _ θ ψ₀ hℓ O hO j hj κ hκ v hv w hw
  simpa only [hβ] using h n m hm ℓ θ ψ₀ hℓ O hO j hj κ hκ v hv w hw

/-- The sum of two families analytic on the cosets is analytic on the cosets. -/
theorem add (h : P.IsCosetAnalyticForm.{u, v} β) (h' : P.IsCosetAnalyticForm.{u, v} β') :
    P.IsCosetAnalyticForm.{u, v} fun d c ↦ β d c + β' d c := by
  intro n m hm F _ _ ℓ H _ _ θ ψ₀ hℓ O hO j hj κ hκ v hv w hw
  simpa only [LinearMap.add_apply, Complex.add_re] using
    (h n m hm ℓ θ ψ₀ hℓ O hO j hj κ hκ v hv w hw).fun_add
      (h' n m hm ℓ θ ψ₀ hℓ O hO j hj κ hκ v hv w hw)

/-- The difference of two families analytic on the cosets is analytic on the cosets. -/
theorem sub (h : P.IsCosetAnalyticForm.{u, v} β) (h' : P.IsCosetAnalyticForm.{u, v} β') :
    P.IsCosetAnalyticForm.{u, v} fun d c ↦ β d c - β' d c := by
  intro n m hm F _ _ ℓ H _ _ θ ψ₀ hℓ O hO j hj κ hκ v hv w hw
  simpa only [LinearMap.sub_apply, Complex.sub_re] using
    (h n m hm ℓ θ ψ₀ hℓ O hO j hj κ hκ v hv w hw).fun_sub
      (h' n m hm ℓ θ ψ₀ hℓ O hO j hj κ hκ v hv w hw)

/-- A real multiple of a family analytic on the cosets is analytic on the cosets. -/
theorem ofReal_smul (h : P.IsCosetAnalyticForm.{u, v} β) (r : ℝ) :
    P.IsCosetAnalyticForm.{u, v} fun d c ↦ (r : ℂ) • β d c := by
  intro n m hm F _ _ ℓ H _ _ θ ψ₀ hℓ O hO j hj κ hκ v hv w hw
  simpa only [LinearMap.smul_apply, smul_eq_mul, Complex.re_ofReal_mul] using
    analyticAt_const.fun_mul (h n m hm ℓ θ ψ₀ hℓ O hO j hj κ hκ v hv w hw)

/-- The transposes of a family analytic on the cosets are analytic on the cosets: the two vectors
range over the same block. -/
theorem flip (h : P.IsCosetAnalyticForm.{u, v} β) :
    P.IsCosetAnalyticForm.{u, v} fun d c ↦ (β d c).flip := by
  intro n m hm F _ _ ℓ H _ _ θ ψ₀ hℓ O hO j hj κ hκ v hv w hw
  simpa only [LinearMap.BilinForm.flip_apply] using h n m hm ℓ θ ψ₀ hℓ O hO j hj κ hκ w hw v hv

end IsCosetAnalyticForm

/-! ### The three terms of the form of the step -/

variable (G L) in
/-- **The first term of the form of the step is analytic on the cosets** (Supplement
`S-sec:symbols`, "Cosets"; `S-prop:current-terms`(c)), in the regime:
`(B, B') ↦ ⟨B, ((Q G₁(U, c) Q^*)ᴰ - 𝖺) B'⟩` (`unitFormBlockWith` at `blockOperatorOf` of
`G₁(U, c)`, `PairConcrete.Data.stepG1`).

**Proof sketch (not formalised).**  The configuration `U(ℓ x)` is analytic in `x`, `1` at `0`
(`eventually_analyticAt_chainLandauConfig`), and invariant under the lifts of `T_p`; the current
`κ x` is invariant under `T_p`.  The operators of the step commute with `T_p`
(`stepG1_levelUnitData_commute`, `blockOperatorOf_stepG1_levelUnitData_commute`) and preserve the
finite-dimensional blocks of the characters of `𝒪`, on which the embedding of the chart lands.  On
these blocks `D`, `Q`, `h`, `R` and `X(U, c)` are analytic; `D(U(ℓ x))` is injective near `0`
(`eventually_injOn_chainLevelGaugeAction_blochBlock_chainLandauConfig`), so that `φ = (D^* D)ᴰ D^*`
is analytic there (`AnalyticAtMapsTo.cdrazin`); the global inverses in `R` are inverses of
operators invertible at `U = 1`; and the compressions of `G₁(1, 0)⁻¹ = G(1)⁻¹` and of `Q G(1) Q^*`
are injective on the blocks, both being positive definite, so that `G₁(U, c)` and
`(Q G₁(U, c) Q^*)ᴰ` are analytic on the blocks (`AnalyticAtMapsTo.cdrazin`). -/
theorem eventually_isCosetAnalyticForm_stepBlockForm [ConnectedSpace G.carrier] :
    ∀ᶠ P in regime G L, P.IsCosetAnalyticForm.{u, v} fun d c ↦
      unitFormBlockWith d (PairConcrete.blockOperatorOf G.lieInput_of_compactSpace d.S d.pair
        (d.pair.stepG1 G.lieInput_of_compactSpace c)) := by
  have _ := @eventually_analyticAt_chainLandauConfig
  have _ := @eventually_injOn_chainLevelGaugeAction_blochBlock_chainLandauConfig.{0}
  have _ := @AnalyticAtMapsTo.cdrazin.{0, 0, 0}
  -- the global inverses of the pair (`G'`, `R`, `G_π`) are analytic near `U = 1`
  have _ := @CompressedInverse.analyticAt_cinv_apply.{0, 0}
  have _ := @CompressedInverse.analyticAt_rop_apply.{0, 0, 0}
  have _ := @PairConcrete.analyticAt_symOp_apply.{0, 0}
  sorry

variable (G L) in
/-- **The second term of the form of the step is analytic on the cosets** (Supplement
`S-prop:current-terms`(b), (c)), in the regime: `(B, B') ↦ ⟨H₁(U, J(U)) h C̃^{(2)}(B, B'), c⟩`
(`unitFormCurrentWith` at `PairConcrete.Data.stepH1` at the current of the pair).

**Proof sketch (not formalised).**  The term is not read on the block of `𝒪`: `C̃^{(2)}(C v, C w)`
has a component on the coset `ℤp`.  But its operator is that of the pair,
`H₁(U, J(U)) = H₁(U)` (`PairConcrete.Data.stepH1_current_eq_H1`), where the inverses of Core
`def:landau-operators`(iv) exist, as they do near `U = 1`
(`eventually_landauInvertible_levelUnitData_chainLandauConfig`); these are global inverses of
operators analytic in the configuration, so `H₁(U(ℓ x))` is analytic in `x` on the whole space
(`PairConcrete.Data.InputsAnalyticAt.analyticAt_g1_apply`,
`CompressedInverse.analyticAt_hop_apply`).  The chart, the embedding, `h` and `C̃^{(2)}` are
explicit analytic functions of the average `V^{(j)}` of the configuration, and the current `κ x`
is linear in `x`. -/
theorem eventually_isCosetAnalyticForm_stepCurrentForm [ConnectedSpace G.carrier] :
    ∀ᶠ P in regime G L, P.IsCosetAnalyticForm.{u, v} fun d c ↦
      unitFormCurrentWith d (d.pair.stepH1 G.lieInput_of_compactSpace d.J) c := by
  have _ := @eventually_landauInvertible_levelUnitData_chainLandauConfig
  have _ := @PairConcrete.Data.stepH1_current_eq_H1
  have _ := @PairConcrete.Data.InputsAnalyticAt.analyticAt_g1_apply.{0}
  have _ := @CompressedInverse.analyticAt_hop_apply.{0, 0, 0}
  sorry

variable (G L) in
/-- **The gauge-fixing term of the form of the step is analytic on the cosets** (Core
`def:unit-form`(ii)), in the regime: `𝐆^{(2)}` (`unitGaugeForm`), whose transports are explicit
analytic functions of the average `V^{(j)}` of the configuration, as is the chart. -/
theorem eventually_isCosetAnalyticForm_unitGaugeForm [ConnectedSpace G.carrier] :
    ∀ᶠ P in regime G L, P.IsCosetAnalyticForm.{u, v} fun {L _} _ d _ ↦
      unitGaugeForm L d.config d.gaugeSites := by
  have _ := @eventually_analyticAt_chainLandauConfig
  sorry

variable (G L) in
/-- **The form of the step is analytic on the cosets** (Supplement `S-sec:symbols`, "Cosets";
`S-prop:current-terms`(c)), in the regime: for `v`, `w` in the block of a coset `𝒪 ≠ ℤp`,
`x ↦ Re Δ^{(j)}(U(ℓ x), κ x)(C v, C w)` is real analytic at `0`.  These are the matrix elements
`⟪Γ^{(j)}(U(ℓ x), κ x) v, w⟫` (`UnitFormData.inner_starGammaOf_toLp`), so the statement is the
analytic core of `eventually_analyticAt_levelStepGamma_chainLandauConfig`, and equivalent to it:
near `0` the operator preserves the block (`isKerIntertwining_levelStepGamma`), and a family in a
finite-dimensional subspace is analytic iff its matrix elements are
(`AnalyticAt.of_inner_of_eventually_mem`).

The form is the symmetrisation of the sum of its three terms (`unitFormWith`), each analytic on
the cosets (`eventually_isCosetAnalyticForm_stepBlockForm`,
`eventually_isCosetAnalyticForm_stepCurrentForm`,
`eventually_isCosetAnalyticForm_unitGaugeForm`).

**The current term (tentative source error, corrected).**  The Supplement's `Δ^{(k)}(U, j)` reads
`H₁(U, j)` in the second term; on the coset `ℤp`, where the gauge parameter `φ` jumps at `U = 1`
("Cosets", the constant `0`-forms), the part `h + K(U, c) = 𝐇 + K(U, c - J(U))` of `G₁(U, c)⁻¹`
jumps for `c ≠ J(U)`, and this statement would fail for `c ≠ 0` (checked numerically on an `SU(2)`
model).  `stepUnitForm` keeps `H₁` at `(U, J(U))`, which leaves the form at `c = 0` and at
`c = J(U)` unchanged; see its docstring. -/
theorem eventually_isCosetAnalyticForm_stepUnitForm [ConnectedSpace G.carrier] :
    ∀ᶠ P in regime G L, P.IsCosetAnalyticForm.{u, v} fun d c ↦
      stepUnitForm G.lieInput_of_compactSpace d c := by
  filter_upwards [eventually_isCosetAnalyticForm_stepBlockForm.{u, v} G L,
    eventually_isCosetAnalyticForm_stepCurrentForm.{u, v} G L,
    eventually_isCosetAnalyticForm_unitGaugeForm.{u, v} G L] with P hB hC hG
  have hS := (hB.sub (hC.ofReal_smul 2)).add hG
  refine ((hS.add hS.flip).ofReal_smul 2⁻¹).congr fun d c ↦ ?_
  simp only [stepUnitForm, unitFormWith, unitFormSumWith, Complex.ofReal_inv,
    Complex.ofReal_ofNat]

end ZeroCouplingSetting

end CoreLean.WilsonLoop
