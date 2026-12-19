import CoreLean.WilsonLoop.Core.LevelFibreIntegrand
import CoreLean.WilsonLoop.Core.LevelGaugeVertexFamilies
import CoreLean.WilsonLoop.Core.LevelSplitFormSymbol
import CoreLean.WilsonLoop.ForMathlib.RepresentationTheory.BlochComponent

/-!
# The covariance and the ghost operator of the cosets of a level are vertex families

Supplement `S-eq:two-brackets`, `S-prop:top-level` (b)–(d), `S-lem:top-taylor`, `S-sec:symbols`
("Cosets", "Symbols"): along the configuration `U(B)` in the Landau gauge of the top level of the
chain, the covariance of the cosets `S̃_j = Q_j Δ̃⁻¹ Q_jᵀ` (`levelCovarianceFamily`) and the ghost
operator of the cosets `Γ̃_j = D̄_jᵀ S̃_j⁻¹ D̄_j + P₀` (`levelGhostFamily`) of the level `j ≤ n + 1`
are vertex families along the chain (`IsVertexFamilyAlong`), built by the rules of the vertex
families from four families:

* the composite `Q_j(U(B))` of the averages of the levels (`levelAverageFamily`) and the Feynman
  operator of the cosets `Δ̃(U(B))` on the fine lattice (`chainCosetFeynmanFamily`), whose vertices
  have symbols by the sorried leaves below;
* the transpose `Q_j(U(B))ᵀ`, by the adjoint rule (`IsVertexFamilyAlong.adjoint`);
* the coarse gauge action `D̄_j(U(B))` and its transpose
  (`eventually_exists_isVertexFamilyAlong_levelGaugeActionFamily`).

The inverses `Δ̃⁻¹` and `S̃_j⁻¹` are vertex families by the rule for inverses with the inverse
symbol at `0` (`IsVertexFamilyAlong.ringInverse_of_isUnit`): the symbols at `0` are the symbol
`F(p')` of `Δ̃(1)`, positive definite off `p' ≡ 0` (`levelFeynmanSymbol`), and the symbol `s(p')`
of `S̃_j(1)`, positive definite there too (`exists_isTorusSymbolAlong_cosetLevelCovariance_one`).

## Main definitions

* `ZeroCouplingSetting.levelAverageFamily`: `B ↦ Q_j(U(B))`.
* `ZeroCouplingSetting.chainCosetFeynmanFamily`: `B ↦ Δ̃(U(B))`.

## Main statements

* `ZeroCouplingSetting.eventually_exists_isVertexFamilyAlong_levelAverageFamily`,
  `ZeroCouplingSetting.eventually_exists_isVertexFamilyAlong_chainCosetFeynmanFamily`: the two
  basic families are vertex families.
* `ZeroCouplingSetting.eventually_exists_isVertexFamilyAlong_levelCovarianceFamily`: **`S̃_j(U(B))`
  is a vertex family**, with a symbol at `0` positive definite off `p' ≡ 0`; its vertices have
  symbols (`eventually_exists_hasVertexSymbolsAlong_cosetLevelCovarianceFamily`).
* `ZeroCouplingSetting.eventually_exists_isVertexFamilyAlong_levelGhostFamily`: **`Γ̃_j(U(B))` is a
  vertex family**, with a symbol at `0` invertible off `p' ≡ 0`.

## The gaps (sorried)

* `eventually_exists_hasVertexSymbolsAlong_levelAverageFamily`: the symbols of the vertices of
  `Q_j(U(B))`.
* `eventually_exists_hasVertexSymbolsAlong_chainCosetFeynmanFamily`: those of `Δ̃(U(B))`.

## References

* Supplement (`BALABAN_SUPPLEMENT.tex`) `S-eq:two-brackets`, `S-prop:top-level` (b)–(d),
  `S-eq:top-vertices`, `S-lem:top-taylor`, `S-sec:symbols` ("Cosets", "Symbols").
-/

open Filter Representation
open scoped Topology Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

namespace ZeroCouplingSetting

open GaugeGroup MultiscaleAverages
open scoped TowerAction LinearMap.ModuleTopology

attribute [local instance] AddAction.prodSnd

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}
  (P : ZeroCouplingSetting G L)

/-- The real form `PiLp 2 (D → 𝔤)` of the `𝔤^c`-valued functions on `D`. -/
local notation "cellForm" D =>
  RealForm.piLp (fun _ : D ↦ LieSpace.realForm G.lieInput_of_compactSpace) 2

/-- The complexified Lie algebra `𝔤^c`, the values of the complex fields. -/
local notation "𝔤ᶜ" => G.lieCSubmodule G.lieInput_of_compactSpace

/-! ### The families -/

/-- **The family of the averages of the level `j`** (Supplement `S-eq:two-brackets`, the average
`Q_j` of the covariance `S = Q_j (h + D Dᵀ)⁻¹ Q_jᵀ`; `S-prop:top-level` (b)): `B ↦ Q_j(U(B))`, the
composite of the steps of the levels at the configuration `U(B)` in the Landau gauge, from the
`1`-forms of the fine lattice to those of the level `j`. -/
abbrev levelAverageFamily (n m j : ℕ) :
    (Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) → LieSpace G.lieInput_of_compactSpace) →
      LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelSize n m 0)) →L[ℝ]
        LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelSize n m j)) :=
  configFamily (P.chainLandauConfig n m) fun U ↦ seqComp (P.chainLevelStep n m U) j

/-- **The family of the Feynman operator of the cosets at `q`** (Supplement `S-eq:two-brackets`,
`S-sec:symbols`, "Cosets"): `B ↦ Δ̃(U(B))` on the `1`-forms of the fine lattice
(`chainCosetFeynmanOperator`), for the cosets of the plane wave of `q`. -/
abbrev chainCosetFeynmanFamily (n m : ℕ) (q : Site ((P.chainScales n m).cellNum (n + 1))) :
    (Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) → LieSpace G.lieInput_of_compactSpace) →
      LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelSize n m 0)) →L[ℝ]
        LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelSize n m 0)) :=
  configFamily (P.chainLandauConfig n m)
    (P.chainCosetFeynmanOperator n m (AddMonoidHom.id _) (planeWave q))

/-! ### The gaps -/

/-- **The vertices of `Q_j(U(B))` have symbols along the chain** (Supplement `S-prop:top-level`
(b), `S-eq:top-vertices`, with the Taylor coefficients of `S-lem:top-taylor` (i), (ii);
`S-sec:symbols`, "Symbols"): in the regime, for every step `n + 1` and level `j ≤ n + 1`, the
vertices of first and second order of `B ↦ Q_j(U(B))` at the plane waves of the labels have fibres
on the cells of `T^{(n+1)}` which are, on the tori of the chain of large side, functions of the
momenta alone, periodic and continuous off their singular points (`HasVertexSymbolsAlong`).

The planned proof, as for `D̄_j(U(B))`
(`eventually_exists_hasVertexSymbolsAlong_levelGaugeActionFamily`): each step `Q̃_i(V)` is a local
operator in the logarithms of the averaged configurations `M^i(V)`, which are analytic in `B` with
local translation covariant derivatives at `0`; this needs the chain rule for the symbols of the
vertices of a stencil composed with a covariant analytic map of `B`, which the library lacks.

**Sorried**: the Taylor coefficients of `U(B)` along the chain and the chain rule. -/
theorem eventually_exists_hasVertexSymbolsAlong_levelAverageFamily [ConnectedSpace G.carrier] :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ n j : ℕ, ∀ hj : j ≤ n + 1,
      ∃ s₁ s₁' s₂, HasVertexSymbolsAlong atTop (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _))
        (fun m ↦ P.towerBondChart n m j hj) (fun m ↦ cellForm (Fin 4 × Site (P.levelSize n m 0)))
        (fun m ↦ cellForm (Fin 4 × Site (P.levelSize n m j)))
        (fun m _ ↦ P.levelAverageFamily n m j) s₁ s₁' s₂ := by
  -- candidate inputs: the fibres of the steps of the levels at `U = 1` and their composites
  have _ := @ZeroCouplingSetting.exists_hasFibreSymbol_chainLevelStep_one
  have _ := @ZeroCouplingSetting.exists_hasFibreSymbol_adjoint_chainLevelStep_one
  have _ := @ZeroCouplingSetting.isIntertwiningMap_extendHom_chainLevelStep_one.{0}
  have _ := @ZeroCouplingSetting.isIntertwiningMap_translation_complexChainLevelStep_one
  have _ := @HasFibreSymbol.comp.{0, 0, 0, 0, 0, 0, 0, 0, 0, 0}
  sorry

/-- **The vertices of the Feynman operator of the cosets `Δ̃(U(B))` have symbols along the chain**
(Supplement `S-eq:two-brackets`, `S-eq:top-vertices`, `S-lem:top-taylor` (i), (ii);
`S-sec:symbols`, "Symbols"): in the regime, for every step `n + 1`, the vertices of first and
second order of `B ↦ Δ̃(U(B))` (`chainCosetFeynmanFamily`) at the plane waves of the labels `q`
have fibres on the cells of `T^{(n+1)}` which are, on the tori of the chain of large side,
functions of the momenta alone, periodic and continuous off their singular points.

The planned proof: `Δ̃ = (1 - Π̃)ᵀ 𝐇 (1 - Π̃) + D Dᵀ + Q₀` with `Π̃ = D Γ̃⁻¹ Dᵀ`, a composite of the
families of the covariant derivative `D_U` and of the Hessian `𝐇(U)` of the fine lattice along
`U(B)`, by the rules of the vertex families as on the bare torus (`Core/BareSchurHessianVertices`);
the vertices of `D_{U(B)}` and `𝐇(U(B))` need the chain rule of
`eventually_exists_hasVertexSymbolsAlong_levelAverageFamily`.

**Sorried**, with that chain rule. -/
theorem eventually_exists_hasVertexSymbolsAlong_chainCosetFeynmanFamily
    [ConnectedSpace G.carrier] :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ n : ℕ,
      ∃ s₁ s₁' s₂, HasVertexSymbolsAlong atTop (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _))
        (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _))
        (fun m ↦ cellForm (Fin 4 × Site (P.levelSize n m 0)))
        (fun m ↦ cellForm (Fin 4 × Site (P.levelSize n m 0)))
        (fun m q ↦ P.chainCosetFeynmanFamily n m q) s₁ s₁' s₂ := by
  -- candidate inputs: the fibres of the Hessian and of the gauge action at `U = 1`, and the
  -- calculus of the fibre symbols
  have _ := @AddAction.FundamentalChart.ofFree.{0, 0}
  have _ := @Representation.IsIntertwiningMap.blochFibre_comp.{0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0}
  have _ := @ZeroCouplingSetting.exists_hasFibreSymbol_chainGaugeInvariantHessian_one
  have _ := @ZeroCouplingSetting.isIntertwiningMap_extendHom_chainLevelGaugeAction_one.{0}
  have _ := @ZeroCouplingSetting.isIntertwiningMap_extend_chainGaugeInvariantHessian_one.{0}
  have _ := @ZeroCouplingSetting.isIntertwiningMap_translation_complexChainGaugeInvariantHessian_one
  have _ := @HasFibreSymbol.add.{0, 0, 0, 0, 0, 0, 0}
  have _ := @HasFibreSymbol.smul.{0, 0, 0, 0, 0, 0, 0}
  have _ := @HasFibreSymbol.ringInverse.{0, 0, 0, 0}
  have _ := @continuous_kernelSymbol.{0, 0, 0, 0}
  have _ := @Representation.IsKerIntertwining.blochComponent_of_ne.{0, 0, 0, 0, 0, 0, 0}
  sorry

/-! ### The basic vertex families -/

section Analytic

variable {P} {n m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {V : E → Config N (P.chainScales n m).size} {p₀ : E}

/-- **The averages of the levels are analytic** along analytic families of configurations of the
chain through `1` (`analyticAt_seqComp_levelStep_apply`). -/
theorem analyticAt_seqComp_chainLevelStep_apply
    (hV : ∀ σ w, AnalyticAt ℝ (fun p ↦ ((V p σ w : (Matrix (Fin N) (Fin N) ℂ)ˣ) :
      Matrix (Fin N) (Fin N) ℂ)) p₀) (h1 : V p₀ = 1) {j : ℕ} (hj : j ≤ n + 1)
    (f : LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelSize n m 0))) :
    AnalyticAt ℝ (fun p ↦ seqComp (P.chainLevelStep n m (V p)) j f) p₀ :=
  analyticAt_seqComp_levelStep_apply G.lieInput_of_compactSpace P.isLogRadius.pos
    P.isLogRadius.lt_one.le (P.analyticAt_towerConfig_apply hV)
    (by rw [h1, towerConfig, Config.cast_one]) (P.le_chainScales_k m hj) f

end Analytic

/-- **`Q_j(U(B))` is a vertex family along the chain** (Supplement `S-sec:symbols`, "Symbols";
`S-prop:top-level` (b)), with a symbol at `0` onto at every momentum: the symbol `q(p')` of
`Q_j(1)` (`exists_hasFibreSymbol_seqComp_chainLevelStep_one`); it is analytic at `0`
(`analyticAt_seqComp_chainLevelStep_apply`), covariant
(`isTranslationCovariant_seqComp_chainLevelStep`, `eventually_isCovariantNear_chainConfigFamily`),
and its vertices have symbols
(`eventually_exists_hasVertexSymbolsAlong_levelAverageFamily`). -/
theorem eventually_exists_isVertexFamilyAlong_levelAverageFamily [ConnectedSpace G.carrier] :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ n j : ℕ, ∀ hj : j ≤ n + 1,
      ∃ s : VertexSymbols (LieSpace G.lieInput_of_compactSpace)
          (Fin 4 × (Fin 4 → Fin (L ^ (n + 1)))) 𝔤ᶜ (Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - j)))) 𝔤ᶜ,
        (∀ p, Function.Surjective (s.f₀ p)) ∧
        IsVertexFamilyAlong atTop (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _))
          (fun m ↦ P.towerBondChart n m j hj) (fun m ↦ cellForm (Fin 4 × Site (P.levelSize n m 0)))
          (fun m ↦ cellForm (Fin 4 × Site (P.levelSize n m j)))
          (fun m ↦ bondTranslationRep (P.towerTranslationHom n m 0) G.lieInput_of_compactSpace)
          (fun m ↦ bondTranslationRep (P.towerTranslationHom n m j) G.lieInput_of_compactSpace)
          (fun m _ ↦ P.levelAverageFamily n m j) s := by
  filter_upwards [eventually_isCovariantNear_chainConfigFamily,
    eventually_exists_hasVertexSymbolsAlong_levelAverageFamily,
    eventually_analyticAt_chainLandauConfig] with P hcov hvert hA n j hj
  obtain ⟨s₁, s₁', s₂, hv⟩ := hvert n j hj
  obtain ⟨q, hq, hc, hper, hsurj⟩ := P.exists_hasFibreSymbol_seqComp_chainLevelStep_one n j hj
  refine ⟨⟨q, s₁, s₁', s₂⟩, hsurj,
    fun _ ↦ isComplexification_bondTranslationRep _ _,
    fun _ ↦ isComplexification_bondTranslationRep _ _, fun m _ ↦ ?_, fun m _ ↦ ?_, ?_, hv⟩
  · have h := hcov n m (P.isTranslationCovariant_seqComp_chainLevelStep (AddMonoidHom.id _) hj)
    simp only [levelBondRep, AddMonoidHom.comp_id] at h
    exact h
  · exact (analyticAt_configFamily fun v ↦ analyticAt_seqComp_chainLevelStep_apply
      (hA n m).2 (hA n m).1 hj v).contDiffAt
  · refine (hq.isTorusSymbolAlong (K := fun m ↦ (P.chainScales n m).cellNum (n + 1)) hper
      hc.continuousOn).congr (fun m q' q ↦ ?_) fun _ _ ↦ rfl
    simp only [coe_configFamily, (hA n m).1]

/-- **`Δ̃(U(B))` is a vertex family along the chain** (Supplement `S-sec:symbols`, "Cosets",
"Symbols"), with the symbol `F(p')` at `0` (`levelFeynmanSymbol`,
`isTorusSymbolAlong_blochFibre_extend_chainCosetFeynmanOperator_one`); it is analytic at `0`
(`analyticAt_chainCosetFeynmanOperator_apply`), covariant
(`isTranslationCovariant_chainCosetFeynmanOperator`), and its vertices have symbols
(`eventually_exists_hasVertexSymbolsAlong_chainCosetFeynmanFamily`). -/
theorem eventually_exists_isVertexFamilyAlong_chainCosetFeynmanFamily [ConnectedSpace G.carrier] :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ n : ℕ,
      ∃ s : VertexSymbols (LieSpace G.lieInput_of_compactSpace)
          (Fin 4 × (Fin 4 → Fin (L ^ (n + 1)))) 𝔤ᶜ (Fin 4 × (Fin 4 → Fin (L ^ (n + 1)))) 𝔤ᶜ,
        s.f₀ = P.levelFeynmanSymbol n ∧
        IsVertexFamilyAlong atTop (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _))
          (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _))
          (fun m ↦ cellForm (Fin 4 × Site (P.levelSize n m 0)))
          (fun m ↦ cellForm (Fin 4 × Site (P.levelSize n m 0)))
          (fun m ↦ bondTranslationRep (P.towerTranslationHom n m 0) G.lieInput_of_compactSpace)
          (fun m ↦ bondTranslationRep (P.towerTranslationHom n m 0) G.lieInput_of_compactSpace)
          (fun m q ↦ P.chainCosetFeynmanFamily n m q) s := by
  filter_upwards [eventually_isCovariantNear_chainConfigFamily,
    eventually_exists_hasVertexSymbolsAlong_chainCosetFeynmanFamily,
    eventually_analyticAt_chainLandauConfig] with P hcov hvert hA n
  obtain ⟨s₁, s₁', s₂, hv⟩ := hvert n
  refine ⟨⟨P.levelFeynmanSymbol n, s₁, s₁', s₂⟩, rfl,
    fun _ ↦ isComplexification_bondTranslationRep _ _,
    fun _ ↦ isComplexification_bondTranslationRep _ _, fun m q ↦ ?_, fun m q ↦ ?_, ?_, hv⟩
  · have h := hcov n m (P.isTranslationCovariant_chainCosetFeynmanOperator (AddMonoidHom.id _)
      (planeWave q))
    simp only [levelBondRep, AddMonoidHom.comp_id] at h
    exact h
  · exact (analyticAt_configFamily fun v ↦ analyticAt_chainCosetFeynmanOperator_apply
      (AddMonoidHom.id _) (planeWave q) (hA n m).2 (hA n m).1 v).contDiffAt
  · refine (P.isTorusSymbolAlong_blochFibre_extend_chainCosetFeynmanOperator_one n).congr
      (fun m q' q ↦ ?_) fun _ _ ↦ rfl
    simp only [RealForm.extendHom_self, coe_configFamily, (hA n m).1]

/-! ### The covariance and the ghost operator of the cosets -/

/-- **The family of the covariance of the cosets is `B ↦ Q_j Δ̃⁻¹ Q_jᵀ`**
(`cosetLevelCovariance`, `coe_ringInverse_configFamily`). -/
theorem levelCovarianceFamily_eq_comp (n m : ℕ) (q : Site ((P.chainScales n m).cellNum (n + 1)))
    (j : ℕ) (b : Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) →
      LieSpace G.lieInput_of_compactSpace) :
    P.levelCovarianceFamily n m q j b = (P.levelAverageFamily n m j b).comp
      ((Ring.inverse (P.chainCosetFeynmanFamily n m q b)).comp
        (ContinuousLinearMap.adjoint (P.levelAverageFamily n m j b))) := by
  refine ContinuousLinearMap.coe_injective ?_
  rw [ContinuousLinearMap.toLinearMap_comp, ContinuousLinearMap.toLinearMap_comp,
    ← ContinuousLinearMap.adjoint_toLinearMap, coe_ringInverse_configFamily]
  rfl

/-- **The covariance of the cosets `S̃_j(U(B)) = Q_j Δ̃⁻¹ Q_jᵀ` is a vertex family along the
chain** (Supplement `S-eq:two-brackets`, `S-sec:symbols`, "Symbols"), with a symbol at `0`
positive definite off `p' ≡ 0` (`exists_isTorusSymbolAlong_cosetLevelCovariance_one`): the
families of `Q_j(U(B))` and `Δ̃(U(B))` are vertex families
(`eventually_exists_isVertexFamilyAlong_levelAverageFamily`,
`eventually_exists_isVertexFamilyAlong_chainCosetFeynmanFamily`), so are the transpose of the
first (`IsVertexFamilyAlong.adjoint`), the inverse of the second, whose symbol at `0` is positive
definite off `p' ≡ 0` (`isPosDef_levelFeynmanSymbol`, `IsVertexFamilyAlong.ringInverse_of_isUnit`),
and their composite (`IsVertexFamilyAlong.comp`). -/
theorem eventually_exists_isVertexFamilyAlong_levelCovarianceFamily [ConnectedSpace G.carrier] :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ n j : ℕ, ∀ hj : j ≤ n + 1,
      ∃ s : VertexSymbols (LieSpace G.lieInput_of_compactSpace)
          (Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - j)))) 𝔤ᶜ (Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - j)))) 𝔤ᶜ,
        (∀ p, 0 < momentumDist p →
          (cellForm (Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - j))))).IsPosDef (s.f₀ p)) ∧
        IsVertexFamilyAlong atTop (fun m ↦ P.towerBondChart n m j hj)
          (fun m ↦ P.towerBondChart n m j hj) (fun m ↦ cellForm (Fin 4 × Site (P.levelSize n m j)))
          (fun m ↦ cellForm (Fin 4 × Site (P.levelSize n m j)))
          (fun m ↦ bondTranslationRep (P.towerTranslationHom n m j) G.lieInput_of_compactSpace)
          (fun m ↦ bondTranslationRep (P.towerTranslationHom n m j) G.lieInput_of_compactSpace)
          (fun m q ↦ P.levelCovarianceFamily n m q j) s := by
  filter_upwards [eventually_exists_isVertexFamilyAlong_levelAverageFamily,
    eventually_exists_isVertexFamilyAlong_chainCosetFeynmanFamily,
    eventually_analyticAt_chainLandauConfig] with P hQ hF hA n j hj
  obtain ⟨t, -, hvQ⟩ := hQ n j hj
  obtain ⟨u, hu, hvF⟩ := hF n
  obtain ⟨s, hs, hpos⟩ := P.exists_isTorusSymbolAlong_cosetLevelCovariance_one n j hj
  -- the inverse of the Feynman operator of the cosets
  have hvFi := hvF.ringInverse_of_isUnit (fun m q ↦ isUnit_configFamily_iff.2 <| by
      rw [(hA n m).1]
      exact isUnit_chainCosetFeynmanOperator_one _ _)
    fun p hp ↦ by
      rw [hu]
      exact P.isUnit_levelFeynmanSymbol n hp
  have hvQt := hvQ.adjoint (fun _ ↦ isUnitary_bondTranslationRep)
    fun _ ↦ isUnitary_bondTranslationRep
  have hv₁ := hvFi.comp (U' := 𝔤ᶜ) hvQt
  have hv := hvQ.comp (U' := 𝔤ᶜ) hv₁
  simp only [← levelCovarianceFamily_eq_comp] at hv
  have hs' : IsTorusSymbolAlong atTop (fun m ↦ (P.chainScales n m).cellNum (n + 1)) {0}
      (fun m q' q ↦ blochFibre (P.towerBondChart n m j hj) (P.towerBondChart n m j hj)
        (planeWave q') ((cellForm (Fin 4 × Site (P.levelSize n m j))).extendHom
          (cellForm (Fin 4 × Site (P.levelSize n m j)))
          (P.levelCovarianceFamily n m q j 0 : _ →ₗ[ℝ] _))) fun p' _ ↦ s p' :=
    hs.congr (fun m q' q ↦ by simp only [RealForm.extendHom_self, coe_configFamily, (hA n m).1])
      fun _ _ ↦ rfl
  exact ⟨_, fun p hp ↦ by rw [VertexSymbols.withSymbolZero_f₀]; exact hpos p hp,
    hv.withSymbolZero hs'⟩

/-- **The vertices of the covariance of the cosets `S̃_j(U(B))` have symbols along the chain**
(Supplement `S-eq:two-brackets`, `S-prop:top-level` (b), `S-sec:symbols`, "Symbols"): the vertex
part of `eventually_exists_isVertexFamilyAlong_levelCovarianceFamily`. -/
theorem eventually_exists_hasVertexSymbolsAlong_cosetLevelCovarianceFamily
    [ConnectedSpace G.carrier] :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ n j : ℕ, ∀ hj : j ≤ n + 1,
      ∃ s₁ s₁' s₂, HasVertexSymbolsAlong atTop (fun m ↦ P.towerBondChart n m j hj)
        (fun m ↦ P.towerBondChart n m j hj) (fun m ↦ cellForm (Fin 4 × Site (P.levelSize n m j)))
        (fun m ↦ cellForm (Fin 4 × Site (P.levelSize n m j)))
        (fun m q ↦ P.levelCovarianceFamily n m q j) s₁ s₁' s₂ := by
  filter_upwards [eventually_exists_isVertexFamilyAlong_levelCovarianceFamily] with P h n j hj
  obtain ⟨s, -, hv⟩ := h n j hj
  exact ⟨_, _, _, hv.hasVertexSymbols⟩

/-- **The family of the ghost operator of the cosets is `B ↦ D̄_jᵀ S̃_j⁻¹ D̄_j + P₀`**
(`cosetLevelGhostOperator`, `coe_ringInverse_configFamily`). -/
theorem levelGhostFamily_eq_comp (n m : ℕ) (q : Site ((P.chainScales n m).cellNum (n + 1)))
    (j : ℕ) (b : Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) →
      LieSpace G.lieInput_of_compactSpace) :
    P.levelGhostFamily n m q j b = (P.levelAdjointGaugeActionFamily n m j b).comp
      ((Ring.inverse (P.levelCovarianceFamily n m q j b)).comp (P.levelGaugeActionFamily n m j b)) +
      LinearMap.toContinuousLinearMap ((siteTranslationRep (P.towerTranslationHom n m j)
        G.lieInput_of_compactSpace).realBlochProj (planeWave q) ((planeWave q).blochPair 0)) := by
  refine ContinuousLinearMap.coe_injective ?_
  rw [ContinuousLinearMap.toLinearMap_add, ContinuousLinearMap.toLinearMap_comp,
    ContinuousLinearMap.toLinearMap_comp, coe_ringInverse_configFamily]
  simp only [coe_configFamily, cosetLevelGhostOperator, levelSiteRep, AddMonoidHom.comp_id,
    LinearMap.coe_toContinuousLinearMap]

/-- **The ghost operator of the cosets `Γ̃_j(U(B)) = D̄_jᵀ S̃_j⁻¹ D̄_j + P₀` is a vertex family
along the chain** (Supplement `S-eq:two-brackets`, `S-sec:symbols`, "Symbols"), with a symbol at `0`
invertible off `p' ≡ 0`, `σ^* s⁻¹ σ`: `S̃_j(U(B))` is a vertex family whose symbol at `0` is
positive definite there (`eventually_exists_isVertexFamilyAlong_levelCovarianceFamily`), so is its
inverse (`IsVertexFamilyAlong.ringInverse_of_isUnit`), its composite with `D̄_j(U(B))` and the
transpose (`IsVertexFamilyAlong.comp`), and the regularisation `P₀` keeps the symbols
(`IsVertexFamilyAlong.add_realBlochProj`); `σ(p')` is injective at `p' ≢ 0`
(`levelGaugeSymbol_injective`). -/
theorem eventually_exists_isVertexFamilyAlong_levelGhostFamily [ConnectedSpace G.carrier] :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ n j : ℕ, ∀ hj : j ≤ n + 1,
      ∃ s : VertexSymbols (LieSpace G.lieInput_of_compactSpace) (Fin 4 → Fin (L ^ (n + 1 - j))) 𝔤ᶜ
          (Fin 4 → Fin (L ^ (n + 1 - j))) 𝔤ᶜ,
        (∀ p, 0 < momentumDist p → IsUnit (s.f₀ p)) ∧
        IsVertexFamilyAlong atTop (fun m ↦ P.towerChart n m j hj)
          (fun m ↦ P.towerChart n m j hj) (fun m ↦ cellForm (Site (P.levelSize n m j)))
          (fun m ↦ cellForm (Site (P.levelSize n m j)))
          (fun m ↦ siteTranslationRep (P.towerTranslationHom n m j) G.lieInput_of_compactSpace)
          (fun m ↦ siteTranslationRep (P.towerTranslationHom n m j) G.lieInput_of_compactSpace)
          (fun m q ↦ P.levelGhostFamily n m q j) s := by
  filter_upwards [eventually_exists_isVertexFamilyAlong_levelCovarianceFamily,
    eventually_exists_isVertexFamilyAlong_levelGaugeActionFamily,
    eventually_exists_isVertexFamilyAlong_levelAdjointGaugeActionFamily,
    eventually_analyticAt_chainLandauConfig] with P hS hD hDa hA n j hj
  obtain ⟨s, hpos, hvS⟩ := hS n j hj
  obtain ⟨d, hd, hvD⟩ := hD n j hj
  obtain ⟨da, hda, hvDa⟩ := hDa n j hj
  have hvSi := hvS.ringInverse_of_isUnit (fun m q ↦ isUnit_configFamily_iff.2 <| by
      rw [(hA n m).1]
      exact isUnit_cosetLevelCovariance_one _ _ hj)
    fun p hp ↦ (hpos p hp).isUnit
  have hv := (hvDa.comp (U' := 𝔤ᶜ) (hvSi.comp (U' := 𝔤ᶜ) hvD)).add_realBlochProj
  simp only [← levelGhostFamily_eq_comp] at hv
  refine ⟨_, fun p hp ↦ ?_, hv⟩
  simp only [VertexSymbols.comp_f₀, VertexSymbols.inverse_f₀, hd, hda]
  exact ((hpos p hp).ringInverse.adjoint_comp_comp (e := cellForm (Fin 4 → Fin (L ^ (n + 1 - j))))
    (P.levelGaugeSymbol_injective n j (momentumDist_pos_iff.1 hp))).isUnit

end ZeroCouplingSetting

end CoreLean.WilsonLoop
