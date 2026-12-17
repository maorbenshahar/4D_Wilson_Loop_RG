import CoreLean.WilsonLoop.Core.LevelBlochTranslations
import CoreLean.WilsonLoop.Core.LevelCurrents
import CoreLean.WilsonLoop.Core.TorusUnitDataTranslation

/-!
# The operators of the steps of the chain commute with the translations of the top lattice

On the torus `𝕋_m` of the chain for the step `n + 1`, a translation `a` of the top lattice
`T^{(n+1)}` acts on the fine lattice of the level `j ≤ n` by the centre of its cell
(`levelFineTranslationHom`), an isometry of the old sequence of the level
(`isoData_levelFineTranslationHom`).  At a configuration `U` invariant under the lift of `a`
(`IsTopTranslationInvariant`) and a current `c` of the level invariant under `a`, the operators
`G₁(U, c)`, `H₁(U, c)` and `(Q G₁(U, c) Q^*)ᴰ - 𝖺` of the step of the level (Supplement
`S-eq:g-one-inverse`, `S-eq:step-form`) commute with the translation by `a`
(`stepG1_levelUnitData_commute`, `stepH1_levelUnitData_eq_arrowCongr`,
`blockOperatorOf_stepG1_levelUnitData_commute`): Supplement `S-sec:symbols` ("Cosets": "a
`T_p`-invariant background preserves them").  So does the operator `Γ^{(j)}(U, c)` of the form of
the step, on the star bonds (`levelStepGamma_commute_starRep`, **sorried**).  This is the
hypothesis of the analyticity of the operator of the step on the Bloch blocks
(`eventually_analyticAt_levelStepGamma_chainLandauConfig`).

## Main statements

* `ZeroCouplingSetting.IsTopTranslationInvariant.translate_centre`: an invariant configuration
  is fixed by the translation by the centre.
* `ZeroCouplingSetting.isoData_levelFineTranslationHom`: the translation by the centre is an
  isometry of the old sequence of the level in upstream's sense.
* `ZeroCouplingSetting.stepG1_levelUnitData_eq_conj`, `stepG1_levelUnitData_commute`,
  `stepH1_levelUnitData_eq_arrowCongr`, `blockOperatorOf_stepG1_levelUnitData_eq_conj`,
  `blockOperatorOf_stepG1_levelUnitData_commute`.
* `GaugeGroup.LieSpace.translateForm_valForm1L2_eq_self`: a current of `ℓ²` invariant under a
  translation gives an invariant `1`-form.
* `ZeroCouplingSetting.levelStepGamma_commute_starRep`: `Γ^{(j)}(U, c)` commutes with the
  translations of the star bonds; sorried.

## References

* Supplement `S-sec:symbols` ("Cosets"), `S-eq:g-one-inverse`, `S-eq:step-form`.
* Core `def:landau-operators`, `def:grid-maps`(iii).
-/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open StraightExtension PairConcrete RetainedSmallField SignedPerm _root_.CoreLean.GaugeGroup

variable {N : ℕ}

/-- **A current of `ℓ²` invariant under a translation `t` gives a `1`-form invariant under `t`**:
if `f(μ, t + z) = f(μ, z)` for every bond, then `θ_t (val f) = val f`. -/
theorem _root_.CoreLean.GaugeGroup.LieSpace.translateForm_valForm1L2_eq_self {G : GaugeGroup N}
    {hG : G.LieInput} {n : ℕ} {t : Site n} {f : LieSpace.L2 hG (Fin 4 × Site n)}
    (hf : ∀ μ z, f.ofLp (μ, t + z) = f.ofLp (μ, z)) :
    translateForm t (LieSpace.valForm1L2 hG n f) = LieSpace.valForm1L2 hG n f := by
  funext μ z
  rw [translateForm_apply, LieSpace.valForm1L2_apply, LieSpace.valForm1L2_apply, ← hf μ (z - t),
    add_sub_cancel]

variable [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}

namespace ZeroCouplingSetting

variable (P : ZeroCouplingSetting G L) {n m : ℕ}

/-- **A configuration invariant under the lift of a translation `a` of the top lattice is fixed by
the translation by the centre of `a`**: the inverse of the lift is the translate by the centre
(`CubeGrid.act_liftSymm_translation_inv`). -/
theorem IsTopTranslationInvariant.translate_centre {P : ZeroCouplingSetting G L}
    {U : Config N (P.chainScales n m).size} {a : Site ((P.chainScales n m).cellNum (n + 1))}
    (h : P.IsTopTranslationInvariant n m U a) :
    translate U (((P.chainScales n m).cells (n + 1)
      (P.succ_le_chainScales_k m (Fin.last n))).centre a) = U :=
  (CubeGrid.act_liftSymm_translation_inv
    ((P.chainScales n m).cells (n + 1) (P.succ_le_chainScales_k m (Fin.last n))) a U).symm.trans
    ((LatticeSymm.act_inv_eq_self_iff _ _).2 h)

/-- **The translation of the fine lattice of a level by the centre of a cell of the top lattice is
an isometry of the old sequence of the level** in upstream's sense (`SignedPerm.IsoData` for
`idPerm`): the centre lies in `T^{(n+1)} ⊆ T^{(j+1)}` (`isoData_torusOldSeq`). -/
theorem isoData_levelFineTranslationHom {j : ℕ} (hj : j ≤ n)
    (a : Site ((P.chainScales n m).cellNum (n + 1))) :
    idPerm.IsoData (P.levelSeq n m j hj) j (P.levelFineTranslationHom n m j hj a) :=
  isoData_torusOldSeq _ _ _ _ _ _ idPerm <| by
    rw [levelFineTranslationHom_apply]
    exact TL_anti _ (Nat.succ_le_succ hj)
      (DomainSeq.ef_cast_centre_mem_TL _ (P.succ_le_chainScales_k m (Fin.last n)) a)

/-- At a configuration invariant under the lift of `a`, the translation by `a` read on the fine
lattice of a level fixes the configuration. -/
theorem IsTopTranslationInvariant.translate_levelFineTranslationHom {P : ZeroCouplingSetting G L}
    {j : ℕ} (hj : j ≤ n) {U : Config N (P.chainScales n m).size}
    {a : Site ((P.chainScales n m).cellNum (n + 1))} (h : P.IsTopTranslationInvariant n m U a) :
    translate U ((P.levelFineTranslationHom n m j hj a).cast
      ((DomainSeq.torus (P.chainScales n m) P.e Scales.le_mT_torusChain P.R (j + 1)
        (Nat.succ_le_succ hj)).size_eq_N0_oldSeq j).symm) = U := by
  rw [levelFineTranslationHom_apply, Site.cast_cast, Site.cast_rfl]
  exact h.translate_centre

variable {P}

/-- **`G₁(U, c)` of a level commutes with the translations of the top lattice which fix `U` and
`c`** (Supplement `S-eq:g-one-inverse`, `S-sec:symbols`, "Cosets"): at a configuration invariant
under the lift of `a` and a current of the level `j ≤ n` invariant under the translation by `a`,
`G₁(U, c) = θ G₁(U, c) θ⁻¹`, `θ` the translation of the `1`-forms of the fine lattice of the level
(`stepG1_torusUnitData_translate_of_eq`). -/
theorem stepG1_levelUnitData_eq_conj {j : ℕ} (hj : j ≤ n) {U : Config N (P.chainScales n m).size}
    {a : Site ((P.chainScales n m).cellNum (n + 1))} (hU : P.IsTopTranslationInvariant n m U a)
    {c : Form1 N (SequenceAverages.N0 (P.levelSeq n m j hj))}
    (hc : translateForm (P.levelFineTranslationHom n m j hj a) c = c) :
    (P.levelUnitData n m j hj U).pair.stepG1 G.lieInput_of_compactSpace c =
      (translateForm (P.levelFineTranslationHom n m j hj a)).toLinearEquiv.conj
        ((P.levelUnitData n m j hj U).pair.stepG1 G.lieInput_of_compactSpace c) :=
  stepG1_torusUnitData_translate_of_eq (P.isoData_levelFineTranslationHom hj a)
    (hU.translate_levelFineTranslationHom hj) hc

/-- **`G₁(U, c)` of a level commutes with the translations of the top lattice which fix `U` and
`c`**, as a commutation of linear maps (`stepG1_levelUnitData_eq_conj`). -/
theorem stepG1_levelUnitData_commute {j : ℕ} (hj : j ≤ n) {U : Config N (P.chainScales n m).size}
    {a : Site ((P.chainScales n m).cellNum (n + 1))} (hU : P.IsTopTranslationInvariant n m U a)
    {c : Form1 N (SequenceAverages.N0 (P.levelSeq n m j hj))}
    (hc : translateForm (P.levelFineTranslationHom n m j hj a) c = c) :
    Commute ((P.levelUnitData n m j hj U).pair.stepG1 G.lieInput_of_compactSpace c)
      (translateForm (P.levelFineTranslationHom n m j hj a)).toLinearEquiv.toLinearMap :=
  LinearEquiv.commute_of_eq_conj (stepG1_levelUnitData_eq_conj hj hU hc)

/-- **`H₁(U, c)` of a level intertwines the translations of the top lattice which fix `U` and
`c`** (Supplement `S-prop:current-terms`, `S-sec:symbols`, "Cosets"): `H₁(U, c) θ = θ H₁(U, c)`,
`θ` acting on the functions on the bonds of the layers of the level (`rowsTranslate`) and on the
`1`-forms (`stepH1_torusUnitData_translate_of_eq`). -/
theorem stepH1_levelUnitData_eq_arrowCongr {j : ℕ} (hj : j ≤ n)
    {U : Config N (P.chainScales n m).size} {a : Site ((P.chainScales n m).cellNum (n + 1))}
    (hU : P.IsTopTranslationInvariant n m U a)
    {c : Form1 N (SequenceAverages.N0 (P.levelSeq n m j hj))}
    (hc : translateForm (P.levelFineTranslationHom n m j hj a) c = c) :
    (P.levelUnitData n m j hj U).pair.stepH1 G.lieInput_of_compactSpace c =
      (rowsTranslate (P.isoData_levelFineTranslationHom hj a)).toLinearEquiv.arrowCongr
        (translateForm (P.levelFineTranslationHom n m j hj a)).toLinearEquiv
        ((P.levelUnitData n m j hj U).pair.stepH1 G.lieInput_of_compactSpace c) :=
  stepH1_torusUnitData_translate_of_eq (P.isoData_levelFineTranslationHom hj a)
    (hU.translate_levelFineTranslationHom hj) hc

/-- **`(Q G₁(U, c) Q^*)ᴰ - 𝖺` of a level commutes with the translations of the top lattice which
fix `U` and `c`** (Supplement `S-eq:step-form`, `S-sec:symbols`, "Cosets"), on the functions on the
bonds of the layers of the level (`blockOperatorOf_stepG1_torusUnitData_translate_of_eq`). -/
theorem blockOperatorOf_stepG1_levelUnitData_eq_conj {j : ℕ} (hj : j ≤ n)
    {U : Config N (P.chainScales n m).size} {a : Site ((P.chainScales n m).cellNum (n + 1))}
    (hU : P.IsTopTranslationInvariant n m U a)
    {c : Form1 N (SequenceAverages.N0 (P.levelSeq n m j hj))}
    (hc : translateForm (P.levelFineTranslationHom n m j hj a) c = c) :
    blockOperatorOf G.lieInput_of_compactSpace _ (P.levelUnitData n m j hj U).pair
        ((P.levelUnitData n m j hj U).pair.stepG1 G.lieInput_of_compactSpace c) =
      (rowsTranslate (P.isoData_levelFineTranslationHom hj a)).toLinearEquiv.conj
        (blockOperatorOf G.lieInput_of_compactSpace _ (P.levelUnitData n m j hj U).pair
          ((P.levelUnitData n m j hj U).pair.stepG1 G.lieInput_of_compactSpace c)) :=
  blockOperatorOf_stepG1_torusUnitData_translate_of_eq (P.isoData_levelFineTranslationHom hj a)
    (hU.translate_levelFineTranslationHom hj) hc

/-- **`(Q G₁(U, c) Q^*)ᴰ - 𝖺` of a level commutes with the translations of the top lattice which
fix `U` and `c`**, as a commutation of linear maps
(`blockOperatorOf_stepG1_levelUnitData_eq_conj`). -/
theorem blockOperatorOf_stepG1_levelUnitData_commute {j : ℕ} (hj : j ≤ n)
    {U : Config N (P.chainScales n m).size} {a : Site ((P.chainScales n m).cellNum (n + 1))}
    (hU : P.IsTopTranslationInvariant n m U a)
    {c : Form1 N (SequenceAverages.N0 (P.levelSeq n m j hj))}
    (hc : translateForm (P.levelFineTranslationHom n m j hj a) c = c) :
    Commute (blockOperatorOf G.lieInput_of_compactSpace _ (P.levelUnitData n m j hj U).pair
        ((P.levelUnitData n m j hj U).pair.stepG1 G.lieInput_of_compactSpace c))
      (rowsTranslate (P.isoData_levelFineTranslationHom hj a)).toLinearEquiv.toLinearMap :=
  LinearEquiv.commute_of_eq_conj (blockOperatorOf_stepG1_levelUnitData_eq_conj hj hU hc)

/-- **`Γ^{(j)}(U, c)` commutes with the translations of the top lattice which fix `U` and `c`**
(Supplement `S-sec:symbols`, "Cosets": "a `T_p`-invariant background preserves them"; the form of
the step `S-eq:step-form`): at a configuration invariant under the lift of `a` and a current of the
level `j ≤ n` invariant under the translation by `a`, the operator `Γ^{(j)}(U, c) = C^* Δ C` of the
form of the step commutes with the translation `ψ_j a` of the star bonds (`starRep`, at every `g`
with `φ g = ψ_j a`).

**Proof sketch (not formalised).**  The operators `G₁(U, c)`, `H₁(U, c)` and
`(Q G₁(U, c) Q^*)ᴰ - 𝖺` of the step commute with the translation `θ` by the centre of `a`
(`stepG1_levelUnitData_commute`, `stepH1_levelUnitData_eq_arrowCongr`,
`blockOperatorOf_stepG1_levelUnitData_commute`), so the form `Δ^{(j)}(U, c)` of the step is
invariant under `θ`; the chart `C` of the star bonds commutes with the translations of a
translation-invariant configuration (as `unitProjLie_translate` for the global unit form), and
`Γ = C^* Δ C` is then invariant as `inner_starGamma_starRep`; a symmetric operator whose form is
invariant under an orthogonal representation commutes with it. -/
theorem levelStepGamma_commute_starRep {j : ℕ} (hj : j ≤ n) {U : Config N (P.chainScales n m).size}
    {a : Site ((P.chainScales n m).cellNum (n + 1))} (hU : P.IsTopTranslationInvariant n m U a)
    {c : P.LevelCurrents n m j hj}
    (hc : translateForm (P.levelFineTranslationHom n m j hj a)
      (LieSpace.valForm1L2 G.lieInput_of_compactSpace _ c) =
        LieSpace.valForm1L2 G.lieInput_of_compactSpace _ c)
    {H : Type*} [AddCommGroup H] (φ : H →+ Site ((P.chainScales n m).cellNum (j + 1)))
    {g : Multiplicative H} (hg : φ g.toAdd = P.levelTranslationHom n m j a) :
    Commute (P.levelStepGamma n m j hj U c)
      ((P.levelSets n m j hj).starRep (P.isTranslationInvariant_levelSets n m j hj) φ
        (LieSpace G.lieInput_of_compactSpace) g) := by
  have _hG₁ := stepG1_levelUnitData_commute hj hU hc
  have _hH₁ := stepH1_levelUnitData_eq_arrowCongr hj hU hc
  have _hB := blockOperatorOf_stepG1_levelUnitData_commute hj hU hc
  sorry

end ZeroCouplingSetting

end CoreLean.WilsonLoop
