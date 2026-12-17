import CoreLean.WilsonLoop.Core.CompressedDrazinAnalytic
import CoreLean.WilsonLoop.Core.CompressedInverseAnalytic
import CoreLean.WilsonLoop.Core.LandauOperatorsAnalytic
import CoreLean.WilsonLoop.Core.LevelCurrents
import CoreLean.WilsonLoop.Core.LevelLandauInvertible
import CoreLean.WilsonLoop.Core.LevelStepTranslation
import CoreLean.WilsonLoop.Core.UnitMapsAnalytic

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
  built from the global inverses of Core `def:landau-operators`, analytic in the configuration
  near `U = 1` (`eventually_analyticAt_stepH1_levelUnitData`, sorried), applied to
  `h C̃^{(2)}(C B, C B')`, an explicit analytic function of the average of the configuration
  (`analyticAt_unitH_unitC2Bilin_unitProj_unitConfig`):
  `eventually_analyticAt_currentForm_levelUnitData`, hence
  `eventually_isCosetAnalyticForm_stepCurrentForm`;
* the third term `𝐆^{(2)}` is an explicit analytic function of the average of the configuration
  (`analyticAt_unitGaugeForm_unitProj_unitConfig`): `analyticAt_unitGaugeForm_levelUnitData`, hence
  `eventually_isCosetAnalyticForm_unitGaugeForm`.

The second and third terms are analytic for all forms, not only on the blocks, along every
analytic family of configurations through `1`, and so analytic on the cosets
(`eventually_isCosetAnalyticForm_of_analyticAt`): the Landau configurations `U(ℓ x)` are such a
family (`eventually_analyticAt_chainLandauConfig_comp`).

## Main definitions

* `CoreLean.WilsonLoop.ZeroCouplingSetting.IsCosetAnalyticForm P β`: along every continuous linear
  family of fields `ℓ` and of currents `κ` invariant under the kernel `T_p` of a character, the real
  parts of the values of the forms `β(U(ℓ x), κ x)` of the data of the levels on the chart of two
  vectors of a Bloch block of a coset `𝒪 ≠ ℤp` are real analytic at `x = 0`.

## Main statements

* `IsCosetAnalyticForm.add`, `sub`, `ofReal_smul`, `flip`, `congr`: closure properties.
* `eventually_isCosetAnalyticForm_of_analyticAt`: a family of forms analytic along the analytic
  families of configurations through `1`, for all forms, is analytic on the cosets.
* `eventually_analyticAt_stepH1_levelUnitData` (sorried),
  `eventually_analyticAt_currentForm_levelUnitData`, `analyticAt_unitGaugeForm_levelUnitData`: the
  operator `H₁` of the pair, the current term and the gauge-fixing term of the data of a level are
  real analytic along the analytic families of configurations through `1`, for all forms.
* `eventually_isCosetAnalyticForm_stepBlockForm` (sorried),
  `eventually_isCosetAnalyticForm_stepCurrentForm`, `eventually_isCosetAnalyticForm_unitGaugeForm`:
  the three terms have the property.
* `eventually_isCosetAnalyticForm_stepUnitForm`: the form of the step has the property, from its
  three terms.

## References

* Supplement (`BALABAN_SUPPLEMENT.tex`), `S-sec:symbols` ("Cosets"), `S-prop:current-terms`(b),
  (c), `S-eq:step-form`.
* Core `def:landau-operators`(iv), `def:unit-form`.
-/

open Filter Representation
open scoped Topology Matrix.Norms.L2Operator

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

/-- **The Landau configurations along an analytic family of fields through `0` form an analytic
family through `1`**, in the regime, on every torus of the chain: for a family `f` of fields of
`T^{(n+1)}` real analytic at `x₀` with `f x₀ = 0`, `U(f x₀) = 1` and the values of `U(f x)` on the
positive bonds are real analytic at `x₀` (`eventually_analyticAt_chainLandauConfig`).  These are
the hypotheses of the statements on the data of the levels along families of configurations below,
and the families `f` of `IsCosetAnalyticForm` are continuous linear maps. -/
theorem eventually_analyticAt_chainLandauConfig_comp [ConnectedSpace G.carrier] :
    ∀ᶠ P in regime G L, ∀ n m : ℕ, ∀ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
      {f : F → Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) →
        LieSpace G.lieInput_of_compactSpace} {x₀ : F},
      AnalyticAt ℝ f x₀ → f x₀ = 0 →
        P.chainLandauConfig n m (f x₀) = 1 ∧ ∀ σ w, AnalyticAt ℝ (fun x ↦
          ((P.chainLandauConfig n m (f x) σ w : (Matrix (Fin N) (Fin N) ℂ)ˣ) :
            Matrix (Fin N) (Fin N) ℂ)) x₀ := by
  filter_upwards [eventually_analyticAt_chainLandauConfig] with P hU n m F _ _ f x₀ hf h0
  exact ⟨by rw [h0, (hU n m).1], fun σ w ↦ ((hU n m).2 σ w).comp_of_eq hf h0⟩

/-- **A family of forms analytic along the analytic families of configurations through `1` is
analytic on the cosets**, in the regime: if, on every torus of the chain which admits the step
`n + 1` and at every level `j ≤ n`, along every family `U(p)` of configurations of the torus whose
values on the positive bonds are real analytic at `0` with `U(0) = 1` and every family `c(p)` of
currents real analytic at `0`, the values `β(U(p), c(p))(C B, C B')` of the forms at the data of the
level are real analytic at `0` for all forms `B`, `B'` of the unit lattice, then `β` is analytic on
the cosets.  The Landau configurations `U(ℓ x)` are such a family
(`eventually_analyticAt_chainLandauConfig_comp`), and the currents `κ x` are linear in `x`; no
invariance and no Bloch block is used. -/
theorem eventually_isCosetAnalyticForm_of_analyticAt [ConnectedSpace G.carrier] :
    ∀ᶠ P in regime G L, ∀ β : ∀ {L m : ℕ} [NeZero (L * m)] (d : UnitFormData N L m),
        Form1 N (SequenceAverages.N0 d.S) → LinearMap.BilinForm ℂ (Form1 N (L * m)),
      (∀ n m : ℕ, (P.chainScales n m).AdmitsStep (L ^ P.e) (n + 1) → ∀ j (hj : j ≤ n)
        {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
        {U : E → Config N (P.chainScales n m).size},
        (∀ σ w, AnalyticAt ℝ (fun p ↦ ((U p σ w : (Matrix (Fin N) (Fin N) ℂ)ˣ) :
          Matrix (Fin N) (Fin N) ℂ)) 0) → U 0 = 1 →
        ∀ {c : E → Form1 N (SequenceAverages.N0 (P.levelSeq n m j hj))}, AnalyticAt ℝ c 0 →
        ∀ B B' : Form1 N ((P.chainScales n m).L * (P.chainScales n m).cellNum (j + 1)),
          AnalyticAt ℝ (fun p ↦ β (P.levelUnitData n m j hj (U p)) (c p)
            ((P.levelUnitData n m j hj (U p)).proj B)
            ((P.levelUnitData n m j hj (U p)).proj B')) 0) →
      P.IsCosetAnalyticForm.{u, v} β := by
  filter_upwards [eventually_analyticAt_chainLandauConfig_comp] with P hU β hβ
  intro n m hm F _ _ ℓ H _ _ θ ψ₀ hℓ O hO j hj κ hκ v hv w hw
  obtain ⟨h1, hA⟩ := hU n m (ℓ.analyticAt 0) (map_zero ℓ)
  have hc : AnalyticAt ℝ (fun x ↦ LieSpace.valForm1L2 G.lieInput_of_compactSpace
      (SequenceAverages.N0 (P.levelSeq n m j hj)) (κ x)) 0 :=
    ((LieSpace.valForm1L2 G.lieInput_of_compactSpace
      (SequenceAverages.N0 (P.levelSeq n m j hj))).toContinuousLinearMap.analyticAt _).comp
        (κ.analyticAt 0)
  exact (Complex.reCLM.analyticAt _).comp (hβ n m hm j hj hA h1 hc _ _)

variable (G L) in
/-- **The operator `H₁` of the pair of a level is real analytic in the configuration near `1`**
(Core `def:landau-operators`(iv), `thm:landau-operators`(i); Supplement `S-prop:current-terms`(d):
"the analyticity of these operators in a small complex field on the trivial gauge field"), in the
regime, on every torus of the chain which admits the step `n + 1`: at every level `j ≤ n`, along a
family `U(p)` of configurations of the torus whose values on the positive bonds are real analytic
at `p₀`, with `U(p₀) = 1`, the operator `H₁(U, J(U))` of the pair of the data of the level at
`U = U(p)` (`PairConcrete.Data.stepH1` at the current of the pair), applied to any function on the
bonds of the layers, is real analytic at `p₀`.  The family need not have its values in `G` (or
`G^c`): the operators are given by formulas analytic on a neighbourhood of `1` in `GL(N, ℂ)`, and
the inverses exist near `1` (`eventually_landauInvertible_levelUnitData_of_tendsto`).  This is
more general than the source, which states the holomorphy at the complex pairs `e^{ia₀A'}U`.

**Proof sketch (not formalised).**  Near `p₀` the inverses of Core `def:landau-operators`(iv)
exist (`eventually_landauInvertible_levelUnitData_of_tendsto`, along `U(p) → 1`), so that
`H₁(U, J(U)) = H₁(U)` (`PairConcrete.Data.stepH1_current_eq_H1`), a composite of global inverses
of operators analytic in the pair along `p ↦ (U(p), J(U(p)))`
(`PairConcrete.Data.InputsAnalyticAt.analyticAt_g1_apply`, `CompressedInverse.analyticAt_hop_apply`,
the inputs being the analyticity of the configuration, of the current
(`Config.AnalyticFamilyAt.analyticAt_current`) and of the averages `Q`, `Q'` and `𝖢^{(2)}` of the
pair near the trivial configuration). -/
theorem eventually_analyticAt_stepH1_levelUnitData [ConnectedSpace G.carrier] :
    ∀ᶠ P in regime G L, ∀ n m : ℕ, (P.chainScales n m).AdmitsStep (L ^ P.e) (n + 1) →
      ∀ j (hj : j ≤ n) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
        {U : E → Config N (P.chainScales n m).size} {p₀ : E},
        (∀ σ w, AnalyticAt ℝ (fun p ↦ ((U p σ w : (Matrix (Fin N) (Fin N) ℂ)ˣ) :
          Matrix (Fin N) (Fin N) ℂ)) p₀) → U p₀ = 1 →
        ∀ A : SequenceIndex.LBond (P.levelSeq n m j hj) → Matrix (Fin N) (Fin N) ℂ,
          AnalyticAt ℝ (fun p ↦
            ((P.levelUnitData n m j hj (U p)).pair.stepH1 G.lieInput_of_compactSpace
              (P.levelUnitData n m j hj (U p)).J A :
                Form1 N (SequenceAverages.N0 (P.levelSeq n m j hj)))) p₀ := by
  have _ := @ZeroCouplingSetting.eventually_landauInvertible_levelUnitData_of_tendsto.{0}
  have _ := @PairConcrete.Data.stepH1_current_eq_H1
  have _ := @PairConcrete.Data.InputsAnalyticAt.analyticAt_g1_apply.{0}
  have _ := @CompressedInverse.analyticAt_hop_apply.{0, 0, 0}
  have _ := @Config.AnalyticFamilyAt.analyticAt_current.{0}
  sorry

/-- **The gauge-fixing term of the form of a level is real analytic in the configuration near
`1`** (Core `def:unit-form`(ii), `lem:unit-average-bond`(i), `lem:group-mean`; Supplement
`S-prop:current-terms`(d): `𝐆^{(2)}` and `𝒫` are "fixed analytic functions of the bond variables of
`V^{(k)}`"): for every setting, on every torus of the chain and at every level `j ≤ n`, along a
family `U(p)` of configurations of the torus whose values on the positive bonds are real analytic
at `p₀`, with `U(p₀) = 1`, the value `𝐆^{(2)}(C B, C B')` of the gauge-fixing form of the data of
the level at `U(p)` on the chart `C` of any two forms `B`, `B'` of the unit lattice is real analytic
at `p₀`.  The data read `U(p)` through the average `V^{(j)}`
(`levelUnitData_config_eq_unitConfig`), and `analyticAt_unitGaugeForm_unitProj_unitConfig`
applies. -/
theorem analyticAt_unitGaugeForm_levelUnitData (P : ZeroCouplingSetting G L) (n m j : ℕ)
    (hj : j ≤ n) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : E → Config N (P.chainScales n m).size} {p₀ : E}
    (hU : ∀ σ w, AnalyticAt ℝ (fun p ↦ ((U p σ w : (Matrix (Fin N) (Fin N) ℂ)ˣ) :
      Matrix (Fin N) (Fin N) ℂ)) p₀) (h1 : U p₀ = 1)
    (B B' : Form1 N ((P.chainScales n m).L * (P.chainScales n m).cellNum (j + 1))) :
    AnalyticAt ℝ (fun p ↦ unitGaugeForm (P.chainScales n m).L
      (P.levelUnitData n m j hj (U p)).config (P.levelUnitData n m j hj (U p)).gaugeSites
      ((P.levelUnitData n m j hj (U p)).proj B) ((P.levelUnitData n m j hj (U p)).proj B')) p₀ := by
  simp only [UnitFormData.proj_apply, levelUnitData_config_eq_unitConfig, levelUnitData_r,
    levelUnitData_sets]
  exact analyticAt_unitGaugeForm_unitProj_unitConfig (P.chainScales n m).odd_L
    (Nat.le_of_succ_le ((P.chainScales n m).three_le_cellNum_succ (Nat.succ_le_succ hj)))
    P.isLogRadius.pos P.isLogRadius.lt_one.le (Nat.le_succ_of_le hj)
    (U := fun p ↦ (U p).cast (P.size_eq_N0_levelSeq n m j hj))
    (Config.AnalyticFamilyAt.cast hU _) (by rw [h1, Config.cast_one]) _ _ _ _

variable (G L) in
/-- **The current term of the form of a level is real analytic in the configuration and the current
near `(1, 0)`** (Supplement `S-prop:current-terms`(b), (c), (d)), in the regime, on every torus of
the chain which admits the step `n + 1`: at every level `j ≤ n`, along a family `U(p)` of
configurations of the torus whose values on the positive bonds are real analytic at `p₀`, with
`U(p₀) = 1`, and a family `c(p)` of currents real analytic at `p₀`,
`⟨H₁(U, J(U)) h C̃^{(2)}(C B, C B'), c⟩` (`unitFormCurrentWith` at `PairConcrete.Data.stepH1` at
the current of the pair) of the data of the level at `U(p)` is real analytic at `p₀`, for any two
forms `B`, `B'` of the unit lattice.

The term is not read on a Bloch block: `C̃^{(2)}(C B, C B')` has a component on the coset `ℤp`.  But
its operator is that of the pair, `H₁(U, J(U))`, analytic on the whole space
(`eventually_analyticAt_stepH1_levelUnitData`); `h C̃^{(2)}(C B, C B')` is an explicit analytic
function of the average `V^{(j)}` of the configuration
(`analyticAt_unitH_unitC2Bilin_unitProj_unitConfig`), and the embedding does not depend on the
configuration (`levelUnitData_embed`). -/
theorem eventually_analyticAt_currentForm_levelUnitData [ConnectedSpace G.carrier] :
    ∀ᶠ P in regime G L, ∀ n m : ℕ, (P.chainScales n m).AdmitsStep (L ^ P.e) (n + 1) →
      ∀ j (hj : j ≤ n) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
        {U : E → Config N (P.chainScales n m).size} {p₀ : E},
        (∀ σ w, AnalyticAt ℝ (fun p ↦ ((U p σ w : (Matrix (Fin N) (Fin N) ℂ)ˣ) :
          Matrix (Fin N) (Fin N) ℂ)) p₀) → U p₀ = 1 →
        ∀ {c : E → Form1 N (SequenceAverages.N0 (P.levelSeq n m j hj))}, AnalyticAt ℝ c p₀ →
        ∀ B B' : Form1 N ((P.chainScales n m).L * (P.chainScales n m).cellNum (j + 1)),
          AnalyticAt ℝ (fun p ↦ unitFormCurrentWith (P.levelUnitData n m j hj (U p))
            ((P.levelUnitData n m j hj (U p)).pair.stepH1 G.lieInput_of_compactSpace
              (P.levelUnitData n m j hj (U p)).J) (c p)
            ((P.levelUnitData n m j hj (U p)).proj B)
            ((P.levelUnitData n m j hj (U p)).proj B')) p₀ := by
  filter_upwards [eventually_analyticAt_stepH1_levelUnitData G L] with P hH
  intro n m hm j hj E _ _ U p₀ hU h1 c hc B B'
  have hA := analyticAt_unitH_unitC2Bilin_unitProj_unitConfig (n := j)
    (e := (DomainSeq.torus (P.chainScales n m) P.e Scales.le_mT_torusChain P.R (j + 1)
      (Nat.succ_le_succ hj)).nn_toSeqDom_eq_L_mul_cellNum (Nat.succ_le_succ hj))
    (P.chainScales n m).odd_L
    (Nat.le_of_succ_le ((P.chainScales n m).three_le_cellNum_succ (Nat.succ_le_succ hj)))
    P.isLogRadius.pos P.isLogRadius.lt_one.le (Nat.le_succ_of_le hj)
    (U := fun p ↦ (U p).cast (P.size_eq_N0_levelSeq n m j hj))
    (Config.AnalyticFamilyAt.cast hU _) (by rw [h1]; exact Config.cast_one _)
    (P.levelSets n m j hj).coarse B B'
  have hE := (((layerEmbed (P.levelSeq n m j hj) j
      ((DomainSeq.torus (P.chainScales n m) P.e Scales.le_mT_torusChain P.R (j + 1)
        (Nat.succ_le_succ hj)).nn_toSeqDom_eq_L_mul_cellNum
          (Nat.succ_le_succ hj))).toContinuousLinearMap).restrictScalars ℝ).analyticAt _ |>.comp hA
  have hpair := AnalyticAt.linearMap_apply_apply₂
    (β := fun _ ↦ ConcretePairing.pairForm1 (PairConcrete.aC (P.levelSeq n m j hj)))
    (fun _ _ ↦ analyticAt_const)
    (AnalyticAt.linearMap_apply_apply (hH n m hm j hj hU h1) hE) hc
  simp only [UnitFormData.proj_apply, levelUnitData_config_eq_unitConfig, levelUnitData_r,
    levelUnitData_sets]
  exact hpair

variable (G L) in
/-- **The second term of the form of the step is analytic on the cosets** (Supplement
`S-prop:current-terms`(b), (c)), in the regime: `(B, B') ↦ ⟨H₁(U, J(U)) h C̃^{(2)}(B, B'), c⟩`
(`unitFormCurrentWith` at `PairConcrete.Data.stepH1` at the current of the pair).  It is the case
of `eventually_analyticAt_currentForm_levelUnitData` at the Landau configurations `U(ℓ x)`, which
holds for all forms, not only on the blocks. -/
theorem eventually_isCosetAnalyticForm_stepCurrentForm [ConnectedSpace G.carrier] :
    ∀ᶠ P in regime G L, P.IsCosetAnalyticForm.{u, v} fun d c ↦
      unitFormCurrentWith d (d.pair.stepH1 G.lieInput_of_compactSpace d.J) c := by
  filter_upwards [eventually_isCosetAnalyticForm_of_analyticAt,
    eventually_analyticAt_currentForm_levelUnitData G L] with P hP hC
  exact hP _ fun n m hm j hj _ _ _ _ hU h1 _ hc ↦ hC n m hm j hj hU h1 hc

variable (G L) in
/-- **The gauge-fixing term of the form of the step is analytic on the cosets** (Core
`def:unit-form`(ii)), in the regime: `𝐆^{(2)}` (`unitGaugeForm`).  It is the case of
`analyticAt_unitGaugeForm_levelUnitData` at the Landau configurations `U(ℓ x)`, which holds for
all forms, not only on the blocks. -/
theorem eventually_isCosetAnalyticForm_unitGaugeForm [ConnectedSpace G.carrier] :
    ∀ᶠ P in regime G L, P.IsCosetAnalyticForm.{u, v} fun {L _} _ d _ ↦
      unitGaugeForm L d.config d.gaugeSites := by
  filter_upwards [eventually_isCosetAnalyticForm_of_analyticAt] with P hP
  exact hP _ fun n m _ j hj _ _ _ _ hU h1 _ _ ↦
    P.analyticAt_unitGaugeForm_levelUnitData n m j hj hU h1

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
