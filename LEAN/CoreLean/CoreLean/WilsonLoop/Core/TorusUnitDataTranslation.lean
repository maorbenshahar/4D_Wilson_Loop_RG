import CoreLean.WilsonLoop.Core.SequenceTranslationTransport
import CoreLean.WilsonLoop.Core.StepOperatorsTransport
import CoreLean.WilsonLoop.Core.TorusUnitDataLatticeSymm

/-!
# The operators of a step of the torus commute with the translations of the block lattice

On the torus, the data of the step `n` at a configuration `U` (`torusUnitData`) and at its
translate `θU` by the centre `ā` of a cell `a` of `T^{(n+1)}` are carried into each other by the
translations by `ā` of the `0`-forms, of the `1`-forms, of the functions on `𝐁` and of the
functions on the bonds of the layers of the old sequence, at every configuration
(`transport_torusUnitData_translate`, from `SignedPerm.dataTransport_translate`).  Unlike the
covariance under the other symmetries of `T^{(n+1)}` (`transport_torusUnitData_act`), no condition
on the configuration is needed.

So the operators of the step with a current `c` (Supplement `S-eq:g-one-inverse`; Core
`def:landau-operators`) at `θU` and `θc` are the conjugates of those at `U` and `c`: `G₁(U, c)`
(`stepG1_torusUnitData_translate`), `H₁(U, c)` (`stepH1_torusUnitData_translate`) and
`(Q G₁ Q^*)ᴰ - 𝖺` (`blockOperatorOf_stepG1_torusUnitData_translate`).  At a configuration and a
current fixed by the translation, they commute with it: this is the commutation of Supplement
`S-sec:symbols` ("Cosets": "a `T_p`-invariant background preserves them").

## Main definitions

* `CoreLean.WilsonLoop.torusCentreShift`: the centre of the cell `a`, read on upstream's fine
  lattice of the old sequence.

## Main statements

* `CoreLean.WilsonLoop.isoData_torusCentreShift`: the translation by a centre is an isometry of
  the old sequence in upstream's sense.
* `CoreLean.WilsonLoop.transport_torusUnitData_translate`.
* `CoreLean.WilsonLoop.stepG1_torusUnitData_translate`, `stepH1_torusUnitData_translate`,
  `blockOperatorOf_stepG1_torusUnitData_translate`, and their forms at a fixed configuration and
  current, `stepG1_torusUnitData_translate_of_eq`, `stepH1_torusUnitData_translate_of_eq`,
  `blockOperatorOf_stepG1_torusUnitData_translate_of_eq`.

## References

* Core `def:landau-operators`, `def:grid-maps`(iii), the proof of `thm:unit-lattice`(iv)(b).
* Supplement `S-sec:symbols` ("Cosets"), `S-eq:g-one-inverse`, `S-prop:current-terms`.
-/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open StraightExtension Lattices SequenceIndex SequenceAverages MultiscaleAverages PairConcrete
  RetainedSmallField SignedPerm

variable {N : ℕ}

/-- The transport of the sites along an equality of sizes commutes with the translations of the
`1`-forms. -/
theorem Form1.cast_translateForm {n n' : ℕ} (h : n = n') (t : Site n) (A : Form1 N n) :
    Form1.cast h (translateForm t A) = translateForm (t.cast h) (Form1.cast h A) := by
  subst h
  rfl

section Torus

variable (S : Scales) (e : ℕ) (he : e ≤ S.mT) (R : ℕ) [NeZero R] (n : ℕ) (hn : n + 1 ≤ S.k)

/-- **The centre of the cell `a` of `T^{(n+1)}`**, read on upstream's fine lattice of the old
sequence of the step `n` of the torus sequence: the translation of the fine lattice which lifts
the translation by `a` of `T^{(n+1)}` (`CubeGrid.act_liftSymm_translation_inv`). -/
abbrev torusCentreShift (a : Site (S.cellNum (n + 1))) :
    Site (SequenceAverages.N0 (torusOldSeq S e he R n hn)) :=
  ((S.cells (n + 1) hn).centre a).cast
    ((DomainSeq.torus S e he R (n + 1) hn).size_eq_N0_oldSeq n)

/-- **The translation by the centre of a cell of `T^{(n+1)}` is an isometry of the old sequence**
in upstream's sense (`SignedPerm.IsoData` for `idPerm`; Core `thm:unit-lattice`(iv)(b)): the
centre lies in `T^{(n+1)}`, and the translation preserves the domains of the torus sequence, `𝕋`
and `∅` (upstream's `RetainedUnit.isoData_old`). -/
theorem isoData_torusCentreShift (a : Site (S.cellNum (n + 1))) :
    idPerm.IsoData (torusOldSeq S e he R n hn) n (torusCentreShift S e he R n hn a) := by
  set D := DomainSeq.torus S e he R (n + 1) hn
  refine RetainedUnit.isoData_old D.toSeqDom hn _ ?_ fun i z ↦ ?_
  · erw [DomainSeq.ef_eq_emb D, Site.cast_cast, Site.cast_rfl]
    exact Scales.emb_mem_T_iff.2 (CubeGrid.inLat_centre rfl _)
  · rw [DomainSeq.torus_mem_Ω_iff, DomainSeq.torus_mem_Ω_iff]

variable [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (r : ℝ)

omit [NeZero N] in
variable {S e he R n hn} in
/-- The pairs of the torus have the averages of the Core, on the ball of radius `r`. -/
theorem pair_inN_torusUnitData (U : Config N S.size) :
    (torusUnitData hG S e he R r n hn U).pair.inN = Average.InBall r :=
  rfl

omit [NeZero N] in
variable {S e he R n hn} in
/-- The pairs of the torus have the averages of the Core, with the logarithm `logU`. -/
theorem pair_log_torusUnitData (U : Config N S.size) :
    (torusUnitData hG S e he R r n hn U).pair.log = Average.logU :=
  rfl

/-- **The translations of `T^{(n+1)}` carry the inputs of the operators of the pairs of the
torus** (Core `def:landau-operators`, `def:grid-maps`(iii), the proof of
`thm:unit-lattice`(iv)(b)): at every configuration `U`, the translations by the centre `ā` of a
cell `a` of `T^{(n+1)}` of the `0`-forms, of the `1`-forms, of the functions on `𝐁` and of the
functions on the bonds of the layers of the old sequence intertwine the inputs of the operators of
the pairs at `U` and at `θU = U(· - ā)` (`SignedPerm.dataTransport_translate`): the current of
`θU` is `θJ(U)` (`WilsonLoop.current_translate`), and the domain of the compressions is the whole
torus. -/
theorem transport_torusUnitData_translate {U U' : Config N S.size}
    {a : Site (S.cellNum (n + 1))} (hU : translate U ((S.cells (n + 1) hn).centre a) = U')
    (V : ∀ j, Config N (nn (hS (torusOldSeq S e he R n hn)) (torusOldSeq S e he R n hn).mT
      (torusOldSeq S e he R n hn).k j)) :
    -- `S` explicit, as in `transport_torusUnitData_act` (kernel timeout otherwise).
    Data.Transport (S := torusOldSeq S e he R n hn) hG (torusUnitData hG S e he R r n hn U).pair
      (torusUnitData hG S e he R r n hn U').pair
      (idPerm.iso0LE (torusCentreShift S e he R n hn a))
      (translateForm (torusCentreShift S e he R n hn a)).toLinearEquiv
      (idPerm.isoBLE _ (isoData_torusCentreShift S e he R n hn a))
      (idPerm.lbTransport _ (isoData_torusCentreShift S e he R n hn a) V) := by
  subst hU
  refine dataTransport_translate (S := torusOldSeq S e he R n hn)
    (d := (torusUnitData hG S e he R r n hn U).pair)
    (d' := (torusUnitData hG S e he R r n hn (translate U ((S.cells (n + 1) hn).centre a))).pair)
    (isoData_torusCentreShift S e he R n hn a) hG ((pair_inN_torusUnitData hG r _).trans
      (pair_inN_torusUnitData hG r U).symm) ((pair_log_torusUnitData hG r _).trans
      (pair_log_torusUnitData hG r U).symm) (Config.cast_translate _ U _) ?_ ?_ ?_ ?_ V
  · change Form1.cast _ (current _ hG (translate U _)) = translateForm _ (Form1.cast _ _)
    rw [current_translate, Form1.cast_translateForm]
  · rw [UnitFormData.pair_aa, UnitFormData.pair_aa, aa_torusUnitData, aa_torusUnitData]
  · rw [UnitFormData.pair_ΩD, UnitFormData.pair_ΩD]
    rfl
  · intro x
    rw [UnitFormData.pair_ΩD]
    exact ⟨fun _ ↦ Set.mem_univ _, fun _ ↦ Set.mem_univ _⟩

variable {S e he R n hn hG r}

/-- The Hessians of the pairs at `U` and at `θU` are intertwined by the translation of the
`1`-forms (`WilsonLoop.hessLin_translate`). -/
private theorem hessLin_torusUnitData_translate {U U' : Config N S.size}
    {a : Site (S.cellNum (n + 1))} (hU : translate U ((S.cells (n + 1) hn).centre a) = U')
    (A : Form1 N (SequenceAverages.N0 (torusOldSeq S e he R n hn))) :
    hessLin (aC (torusOldSeq S e he R n hn)) hG (aC_ne _)
        (torusUnitData hG S e he R r n hn U').pair.U
        (translateForm (torusCentreShift S e he R n hn a) A) =
      translateForm (torusCentreShift S e he R n hn a)
        (hessLin (aC (torusOldSeq S e he R n hn)) hG (aC_ne _)
          (torusUnitData hG S e he R r n hn U).pair.U A) := by
  subst hU
  exact (congrArg (fun V ↦ hessLin _ hG _ V _) (Config.cast_translate _ U _)).trans
    (hessLin_translate _ hG _ _ _ A)

/-- **`G₁(U, c)` is covariant under the translations of `T^{(n+1)}`** (Supplement
`S-eq:g-one-inverse`, `S-sec:symbols`): `G₁(θU, θc) = θ G₁(U, c) θ⁻¹`, at every configuration and
every current (`Data.Transport.stepG1_eq` along `transport_torusUnitData_translate`; the Hessian
is intertwined before compression, `hessLin_translate`). -/
theorem stepG1_torusUnitData_translate {U U' : Config N S.size} {a : Site (S.cellNum (n + 1))}
    (hU : translate U ((S.cells (n + 1) hn).centre a) = U')
    (c : Form1 N (SequenceAverages.N0 (torusOldSeq S e he R n hn))) :
    (torusUnitData hG S e he R r n hn U').pair.stepG1 hG
        (translateForm (torusCentreShift S e he R n hn a) c) =
      (translateForm (torusCentreShift S e he R n hn a)).toLinearEquiv.conj
        ((torusUnitData hG S e he R r n hn U).pair.stepG1 hG c) := by
  have ht := transport_torusUnitData_translate S e he R n hn hG r hU fun _ ↦ 1
  exact ht.stepG1_eq (ht.compress_gaugeInvariantHessian_map_of_map
    (ht.gaugeInvariantHessian_map (hessLin_torusUnitData_translate hU))) c

/-- **`H₁(U, c)` is covariant under the translations of `T^{(n+1)}`** (Supplement
`S-prop:current-terms`, `S-sec:symbols`): `H₁(θU, θc) θ = θ H₁(U, c)`, the translation acting on
the functions on the bonds of the layers by `θ` (`Data.Transport.stepH1_eq`). -/
theorem stepH1_torusUnitData_translate {U U' : Config N S.size} {a : Site (S.cellNum (n + 1))}
    (hU : translate U ((S.cells (n + 1) hn).centre a) = U')
    (c : Form1 N (SequenceAverages.N0 (torusOldSeq S e he R n hn)))
    (V : ∀ j, Config N (nn (hS (torusOldSeq S e he R n hn)) (torusOldSeq S e he R n hn).mT
      (torusOldSeq S e he R n hn).k j)) :
    (torusUnitData hG S e he R r n hn U').pair.stepH1 hG
        (translateForm (torusCentreShift S e he R n hn a) c) =
      (idPerm.lbTransport _ (isoData_torusCentreShift S e he R n hn a) V).arrowCongr
        (translateForm (torusCentreShift S e he R n hn a)).toLinearEquiv
        ((torusUnitData hG S e he R r n hn U).pair.stepH1 hG c) := by
  have ht := transport_torusUnitData_translate S e he R n hn hG r hU V
  exact ht.stepH1_eq (ht.compress_gaugeInvariantHessian_map_of_map
    (ht.gaugeInvariantHessian_map (hessLin_torusUnitData_translate hU))) c

/-- **`(Q G₁(U, c) Q^*)ᴰ - 𝖺` is covariant under the translations of `T^{(n+1)}`** (Supplement
`S-eq:step-form`, `S-sec:symbols`): the operator of the first term of the form of the step at
`(θU, θc)` is that at `(U, c)` conjugated by the translation of the functions on the bonds of the
layers (`Data.Transport.blockOperatorOf_eq`). -/
theorem blockOperatorOf_stepG1_torusUnitData_translate {U U' : Config N S.size}
    {a : Site (S.cellNum (n + 1))} (hU : translate U ((S.cells (n + 1) hn).centre a) = U')
    (c : Form1 N (SequenceAverages.N0 (torusOldSeq S e he R n hn)))
    (V : ∀ j, Config N (nn (hS (torusOldSeq S e he R n hn)) (torusOldSeq S e he R n hn).mT
      (torusOldSeq S e he R n hn).k j)) :
    blockOperatorOf hG _ (torusUnitData hG S e he R r n hn U').pair
        ((torusUnitData hG S e he R r n hn U').pair.stepG1 hG
          (translateForm (torusCentreShift S e he R n hn a) c)) =
      (idPerm.lbTransport _ (isoData_torusCentreShift S e he R n hn a) V).conj
        (blockOperatorOf hG _ (torusUnitData hG S e he R r n hn U).pair
          ((torusUnitData hG S e he R r n hn U).pair.stepG1 hG c)) :=
  (transport_torusUnitData_translate S e he R n hn hG r hU V).blockOperatorOf_eq
    (stepG1_torusUnitData_translate hU c)

/-! ### At a configuration and a current fixed by the translation -/

/-- **`G₁(U, c)` commutes with the translations which fix `U` and `c`** (Supplement
`S-sec:symbols`, "Cosets"): `G₁(U, c) = θ G₁(U, c) θ⁻¹`. -/
theorem stepG1_torusUnitData_translate_of_eq {U : Config N S.size} {a : Site (S.cellNum (n + 1))}
    (hU : translate U ((S.cells (n + 1) hn).centre a) = U)
    {c : Form1 N (SequenceAverages.N0 (torusOldSeq S e he R n hn))}
    (hc : translateForm (torusCentreShift S e he R n hn a) c = c) :
    (torusUnitData hG S e he R r n hn U).pair.stepG1 hG c =
      (translateForm (torusCentreShift S e he R n hn a)).toLinearEquiv.conj
        ((torusUnitData hG S e he R r n hn U).pair.stepG1 hG c) := by
  have h := stepG1_torusUnitData_translate (hG := hG) (r := r) hU c
  rwa [hc] at h

/-- **`H₁(U, c)` intertwines the translations which fix `U` and `c`** (Supplement
`S-sec:symbols`, "Cosets"): `H₁(U, c) θ = θ H₁(U, c)`, `θ` acting on the functions on the bonds of
the layers and on the `1`-forms. -/
theorem stepH1_torusUnitData_translate_of_eq {U : Config N S.size}
    {a : Site (S.cellNum (n + 1))} (hU : translate U ((S.cells (n + 1) hn).centre a) = U)
    {c : Form1 N (SequenceAverages.N0 (torusOldSeq S e he R n hn))}
    (hc : translateForm (torusCentreShift S e he R n hn a) c = c)
    (V : ∀ j, Config N (nn (hS (torusOldSeq S e he R n hn)) (torusOldSeq S e he R n hn).mT
      (torusOldSeq S e he R n hn).k j)) :
    (torusUnitData hG S e he R r n hn U).pair.stepH1 hG c =
      (idPerm.lbTransport _ (isoData_torusCentreShift S e he R n hn a) V).arrowCongr
        (translateForm (torusCentreShift S e he R n hn a)).toLinearEquiv
        ((torusUnitData hG S e he R r n hn U).pair.stepH1 hG c) := by
  have h := stepH1_torusUnitData_translate (hG := hG) (r := r) hU c V
  rwa [hc] at h

/-- **`(Q G₁(U, c) Q^*)ᴰ - 𝖺` commutes with the translations which fix `U` and `c`** (Supplement
`S-sec:symbols`, "Cosets"), on the functions on the bonds of the layers. -/
theorem blockOperatorOf_stepG1_torusUnitData_translate_of_eq {U : Config N S.size}
    {a : Site (S.cellNum (n + 1))} (hU : translate U ((S.cells (n + 1) hn).centre a) = U)
    {c : Form1 N (SequenceAverages.N0 (torusOldSeq S e he R n hn))}
    (hc : translateForm (torusCentreShift S e he R n hn a) c = c)
    (V : ∀ j, Config N (nn (hS (torusOldSeq S e he R n hn)) (torusOldSeq S e he R n hn).mT
      (torusOldSeq S e he R n hn).k j)) :
    blockOperatorOf hG _ (torusUnitData hG S e he R r n hn U).pair
        ((torusUnitData hG S e he R r n hn U).pair.stepG1 hG c) =
      (idPerm.lbTransport _ (isoData_torusCentreShift S e he R n hn a) V).conj
        (blockOperatorOf hG _ (torusUnitData hG S e he R r n hn U).pair
          ((torusUnitData hG S e he R r n hn U).pair.stepG1 hG c)) := by
  have h := blockOperatorOf_stepG1_torusUnitData_translate (hG := hG) (r := r) hU c V
  rwa [hc] at h

end Torus

end CoreLean.WilsonLoop
