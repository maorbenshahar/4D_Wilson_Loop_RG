import CoreLean.WilsonLoop.Core.LevelBlochTranslations
import CoreLean.WilsonLoop.Core.LevelCurrents
import CoreLean.WilsonLoop.Core.TorusUnitDataTranslation

/-!
# The operators of the steps of the chain commute with the translations of the top lattice

On the torus `𝕋_m` of the chain for the step `n + 1`, a translation `a` of the top lattice
`T^{(n+1)}` acts on the fine lattice of the level `j ≤ n` by the centre of its cell
(`levelFineTranslationHom`), which is the centre of the cell of `T^{(j+1)}` of its reading
`levelTranslationHom` on the level.  At a configuration `U` invariant under the lift of `a`
(`IsTopTranslationInvariant`) and a current `c` of the level invariant under `a`, the operators
`G₁(U, c)`, `H₁(U, c)` and `(Q G₁(U, c) Q^*)ᴰ - 𝖺` of the step of the level (Supplement
`S-eq:g-one-inverse`, `S-eq:step-form`) commute with the translation by `a`
(`stepG1_levelUnitData_eq_conj`, `stepH1_levelUnitData_eq_arrowCongr`,
`blockOperatorOf_stepG1_levelUnitData_eq_conj`): Supplement `S-sec:symbols` ("Cosets": "a
`T_p`-invariant background preserves them").  These are the hypotheses of the analyticity of the
operator of the step on the Bloch blocks (`eventually_analyticAt_levelStepGamma_chainLandauConfig`).

## Main statements

* `ZeroCouplingSetting.translate_centre_of_isTopTranslationInvariant`: an invariant configuration
  is fixed by the translation by the centre.
* `ZeroCouplingSetting.torusCentreShift_levelTranslationHom`: the two readings of the translation
  on the fine lattice of the level agree.
* `ZeroCouplingSetting.stepG1_levelUnitData_eq_conj`, `stepH1_levelUnitData_eq_arrowCongr`,
  `blockOperatorOf_stepG1_levelUnitData_eq_conj`.

## References

* Supplement `S-sec:symbols` ("Cosets"), `S-eq:g-one-inverse`, `S-eq:step-form`.
* Core `def:landau-operators`, `def:grid-maps`(iii).
-/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open StraightExtension PairConcrete RetainedSmallField SignedPerm

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}

namespace ZeroCouplingSetting

variable (P : ZeroCouplingSetting G L) {n m : ℕ}

/-- **A configuration invariant under the lift of a translation `a` of the top lattice is fixed by
the translation by the centre of `a`**: the inverse of the lift is the translate by the centre
(`CubeGrid.act_liftSymm_translation_inv`). -/
theorem translate_centre_of_isTopTranslationInvariant {U : Config N (P.chainScales n m).size}
    {a : Site ((P.chainScales n m).cellNum (n + 1))} (h : P.IsTopTranslationInvariant n m U a) :
    translate U (((P.chainScales n m).cells (n + 1)
      (P.succ_le_chainScales_k m (Fin.last n))).centre a) = U := by
  exact (CubeGrid.act_liftSymm_translation_inv
    ((P.chainScales n m).cells (n + 1) (P.succ_le_chainScales_k m (Fin.last n))) a U).symm.trans
    ((LatticeSymm.act_inv_eq_self_iff _ _).2 h)

/-- **The two readings of a translation of the top lattice on the fine lattice of a level agree**:
the centre of the cell of `levelTranslationHom a`, read on the old sequence of the level
(`torusCentreShift`), is `levelFineTranslationHom a`. -/
theorem torusCentreShift_levelTranslationHom {j : ℕ} (hj : j ≤ n)
    (a : Site ((P.chainScales n m).cellNum (n + 1))) :
    torusCentreShift (P.chainScales n m) P.e Scales.le_mT_torusChain P.R j (Nat.succ_le_succ hj)
        (P.levelTranslationHom n m j a) =
      P.levelFineTranslationHom n m j hj a := by
  rw [levelFineTranslationHom_apply, ← P.centre_levelTranslationHom m ⟨j, Nat.lt_succ_of_le hj⟩ a]

/-- At a configuration invariant under the lift of `a`, the translation of its reading on a level
fixes the configuration. -/
theorem translate_levelCentre_of_isTopTranslationInvariant {j : ℕ} (hj : j ≤ n)
    {U : Config N (P.chainScales n m).size} {a : Site ((P.chainScales n m).cellNum (n + 1))}
    (h : P.IsTopTranslationInvariant n m U a) :
    translate U (((P.chainScales n m).cells (j + 1) (Nat.succ_le_succ hj)).centre
      (P.levelTranslationHom n m j a)) = U := by
  rw [P.centre_levelTranslationHom m ⟨j, Nat.lt_succ_of_le hj⟩ a]
  exact P.translate_centre_of_isTopTranslationInvariant h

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
        ((P.levelUnitData n m j hj U).pair.stepG1 G.lieInput_of_compactSpace c) := by
  rw [← P.torusCentreShift_levelTranslationHom hj a] at hc ⊢
  exact stepG1_torusUnitData_translate_of_eq
    (P.translate_levelCentre_of_isTopTranslationInvariant hj hU) hc

/-- **`H₁(U, c)` of a level intertwines the translations of the top lattice which fix `U` and
`c`** (Supplement `S-prop:current-terms`, `S-sec:symbols`, "Cosets"): `H₁(U, c) θ = θ H₁(U, c)`,
`θ` acting on the functions on the bonds of the layers of the level (upstream's transport along
the translation) and on the `1`-forms (`stepH1_torusUnitData_translate_of_eq`). -/
theorem stepH1_levelUnitData_eq_arrowCongr {j : ℕ} (hj : j ≤ n)
    {U : Config N (P.chainScales n m).size} {a : Site ((P.chainScales n m).cellNum (n + 1))}
    (hU : P.IsTopTranslationInvariant n m U a)
    {c : Form1 N (SequenceAverages.N0 (P.levelSeq n m j hj))}
    (hc : translateForm (P.levelFineTranslationHom n m j hj a) c = c)
    (V : ∀ i, Config N (MultiscaleAverages.nn (SequenceAverages.hS (P.levelSeq n m j hj))
      (P.levelSeq n m j hj).mT (P.levelSeq n m j hj).k i)) :
    (P.levelUnitData n m j hj U).pair.stepH1 G.lieInput_of_compactSpace c =
      (idPerm.lbTransport _ (isoData_torusCentreShift _ _ _ _ _ _
          (P.levelTranslationHom n m j a)) V).arrowCongr
        (translateForm (P.levelFineTranslationHom n m j hj a)).toLinearEquiv
        ((P.levelUnitData n m j hj U).pair.stepH1 G.lieInput_of_compactSpace c) := by
  rw [← P.torusCentreShift_levelTranslationHom hj a] at hc ⊢
  exact stepH1_torusUnitData_translate_of_eq
    (P.translate_levelCentre_of_isTopTranslationInvariant hj hU) hc V

/-- **`(Q G₁(U, c) Q^*)ᴰ - 𝖺` of a level commutes with the translations of the top lattice which
fix `U` and `c`** (Supplement `S-eq:step-form`, `S-sec:symbols`, "Cosets"), on the functions on the
bonds of the layers of the level (`blockOperatorOf_stepG1_torusUnitData_translate_of_eq`). -/
theorem blockOperatorOf_stepG1_levelUnitData_eq_conj {j : ℕ} (hj : j ≤ n)
    {U : Config N (P.chainScales n m).size} {a : Site ((P.chainScales n m).cellNum (n + 1))}
    (hU : P.IsTopTranslationInvariant n m U a)
    {c : Form1 N (SequenceAverages.N0 (P.levelSeq n m j hj))}
    (hc : translateForm (P.levelFineTranslationHom n m j hj a) c = c)
    (V : ∀ i, Config N (MultiscaleAverages.nn (SequenceAverages.hS (P.levelSeq n m j hj))
      (P.levelSeq n m j hj).mT (P.levelSeq n m j hj).k i)) :
    blockOperatorOf G.lieInput_of_compactSpace _ (P.levelUnitData n m j hj U).pair
        ((P.levelUnitData n m j hj U).pair.stepG1 G.lieInput_of_compactSpace c) =
      (idPerm.lbTransport _ (isoData_torusCentreShift _ _ _ _ _ _
          (P.levelTranslationHom n m j a)) V).conj
        (blockOperatorOf G.lieInput_of_compactSpace _ (P.levelUnitData n m j hj U).pair
          ((P.levelUnitData n m j hj U).pair.stepG1 G.lieInput_of_compactSpace c)) := by
  rw [← P.torusCentreShift_levelTranslationHom hj a] at hc
  exact blockOperatorOf_stepG1_torusUnitData_translate_of_eq
    (P.translate_levelCentre_of_isTopTranslationInvariant hj hU) hc V

end ZeroCouplingSetting

end CoreLean.WilsonLoop
