import CoreLean.WilsonLoop.Core.TorusUnitDataTranslation

/-!
# The form of a step of the torus is invariant under the translations which fix its data

On the torus, the pull-backs along the lift `ĥ` of a translation `h` of `T^{(n+1)}`, of the
`1`-forms of the fine lattice (`torusFinePullback`) and of the functions on the bonds of the
layers of the old sequence (`torusLayerPullback`), are the plain translations `translateForm` and
`rowsTranslate` by the shift of `ĥ⁻¹` (`torusFinePullback_translation`,
`torusLayerPullback_translation`): `ĥ⁻¹` is a translation, an isometry with the trivial signed
permutation.

So, at a configuration `U` fixed by `ĥ` and a current `c` fixed by the translation, the operators
of the step commute with these translations (`Core/TorusUnitDataTranslation.lean`), and the form
`Δ^{(n)}(U, c)` of the step with the current `c` (Supplement `S-prop:current-terms`(b),
`S-eq:step-form`; `stepUnitForm`) is invariant under the pull-back `k^*_V` of the forms of the unit
lattice, `k = h.scale L` (`stepUnitForm_torusUnitData_formPullback_translation`): each of the three
terms of the form is carried to itself (`unitFormWith_apply_map`), as for the form of the unit
lattice under the symmetries of the block lattice (`unitForm_torusUnitData_act`).  This is
Supplement `S-sec:symbols`, "Cosets": "every operator above is a translation-covariant function of
the background".

## Main statements

* `CoreLean.ConcretePairing.pairForm1_translateForm`: the translations preserve the pairing of the
  `1`-forms.
* `CoreLean.StraightExtension.translateForm_neg_eq_symm`: the translation by `-t` is the inverse
  of that by `t`.
* `CoreLean.WilsonLoop.isoData_torusFineSymm_translation`, `torusFinePullback_translation`,
  `torusLayerPullback_translation`, `translate_shift_inv_torusFineSymm_translation`: the lift of a
  translation acts by plain translations.
* `CoreLean.WilsonLoop.stepUnitForm_torusUnitData_formPullback_translation`: the form of the step
  is invariant.

## References

* Supplement `S-sec:symbols` ("Cosets"), `S-prop:current-terms`(b), `S-eq:step-form`.
* Core `def:unit-form`, `def:grid-maps`(iii), `lem:permuted-grid-maps`.
-/

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

variable {N : ℕ}

/-- **The translations preserve the pairing of the `1`-forms** (Core `eq:pairing`):
`⟨θA, θB⟩ = ⟨A, B⟩` (upstream's `SignedPerm.pairForm1_isoForm` at `idPerm`). -/
theorem ConcretePairing.pairForm1_translateForm {n : ℕ} [NeZero n] (a : ℂ) (t : Site n)
    (A B : Form1 N n) :
    pairForm1 a (StraightExtension.translateForm t A) (StraightExtension.translateForm t B) =
      pairForm1 a A B := by
  rw [← RetainedSmallField.SignedPerm.isoForm_idPerm t 1 A,
    ← RetainedSmallField.SignedPerm.isoForm_idPerm t 1 B]
  exact RetainedSmallField.SignedPerm.idPerm.pairForm1_isoForm t 1 a A B

/-- The translation of the `1`-forms by `-t` is the inverse of that by `t` (pointwise:
`translateForm_neg`, `translateForm_symm_apply`). -/
theorem StraightExtension.translateForm_neg_eq_symm {n : ℕ} (t : Site n) :
    StraightExtension.translateForm (N := N) (-t) = (StraightExtension.translateForm t).symm := by
  ext B μ z
  rw [StraightExtension.translateForm_apply, StraightExtension.translateForm_symm_apply,
    sub_neg_eq_add]

namespace WilsonLoop

open StraightExtension Lattices SequenceIndex SequenceAverages MultiscaleAverages PairConcrete
  ConcretePairing RetainedSmallField SignedPerm

section Torus

variable {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R] {r : ℝ} {n : ℕ}
  {hn : n + 1 ≤ S.k}

/-! ### The lift of a translation acts by translations -/

variable (S e he R n hn) in
/-- **The inverse of the lift of a translation is an isometry of the old sequence with the trivial
signed permutation** (`isoData_torusFineSymm`): the lift of the translation by `b` is the
translation by the centre of `b`. -/
theorem isoData_torusFineSymm_translation (b : Site (S.cellNum (n + 1))) :
    idPerm.IsoData (torusOldSeq S e he R n hn) n
      (torusFineSymm S e he R n hn (LatticeSymm.translation b))⁻¹.shift :=
  isoData_torusFineSymm S e he R n hn (LatticeSymm.translation b)

/-- **The pull-back of the `1`-forms along the lift of a translation is a translation**: the
translation by the shift of the inverse of the lift (`LatticeSymm.formPullbackCLE_eq_isoFormCLE`,
`SignedPerm.isoFormCLE_idPerm`).  This is `LatticeSymm.formPullback_translation` for the lift, which
is a translation of the fine lattice. -/
theorem torusFinePullback_translation (b : Site (S.cellNum (n + 1))) (U : Config N S.size) :
    torusFinePullback S e he R n hn (LatticeSymm.translation b) U =
      translateForm (torusFineSymm S e he R n hn (LatticeSymm.translation b))⁻¹.shift := by
  rw [torusFinePullback, LatticeSymm.formPullbackCLE_eq_isoFormCLE]
  exact isoFormCLE_idPerm _ _

/-- **The pull-back of the functions on the bonds of the layers along the lift of a translation is
the translation of the rows** (`SignedPerm.lbTransport_idPerm`), at every configuration. -/
theorem torusLayerPullback_translation (b : Site (S.cellNum (n + 1))) (U : Config N S.size) :
    torusLayerPullback S e he R r n hn (LatticeSymm.translation b) U =
      (rowsTranslate (isoData_torusFineSymm_translation S e he R n hn b)).toLinearEquiv :=
  lbTransport_idPerm _ _

/-- **The pull-back along the lift of a translation is the translation by the shift of its
inverse**, read on the fine lattice of the torus (`LatticeSymm.act_bond_eq_config`). -/
theorem translate_shift_inv_torusFineSymm_translation_eq_act (b : Site (S.cellNum (n + 1)))
    (U : Config N S.size) :
    translate U (((torusFineSymm S e he R n hn (LatticeSymm.translation b))⁻¹.shift).cast
      ((DomainSeq.torus S e he R (n + 1) hn).size_eq_N0_oldSeq n).symm) =
      AverageHolo.act ((S.cells (n + 1) hn).liftSymm
        (LatticeSymm.translation b : LatticeSymm (S.cellNum (n + 1)))).bond U := by
  rw [torusFineSymm, LatticeSymm.cast_symm_inv_shift, LatticeSymm.act_bond_eq_config]
  exact (idPerm_config_eq_translate _ U).symm

/-- **A configuration fixed by the lift of a translation is fixed by the translation by the shift of
its inverse**, read on the fine lattice of the torus
(`translate_shift_inv_torusFineSymm_translation_eq_act`). -/
theorem translate_shift_inv_torusFineSymm_translation {b : Site (S.cellNum (n + 1))}
    {U : Config N S.size}
    (hinv : AverageHolo.act ((S.cells (n + 1) hn).liftSymm
      (LatticeSymm.translation b : LatticeSymm (S.cellNum (n + 1)))).bond U = U) :
    translate U (((torusFineSymm S e he R n hn (LatticeSymm.translation b))⁻¹.shift).cast
      ((DomainSeq.torus S e he R (n + 1) hn).size_eq_N0_oldSeq n).symm) = U :=
  (translate_shift_inv_torusFineSymm_translation_eq_act b U).trans hinv

/-! ### The form of the step -/

variable [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] (hG : G.LieInput)

/-- **The form of the step is invariant under the translations which fix the configuration and
the current** (Supplement `S-sec:symbols`, "Cosets"; `S-prop:current-terms`(b), `S-eq:step-form`;
Core `def:unit-form`, `lem:permuted-grid-maps`): at a gauge field `U` with values in `G` whose
average `V = V^{(n)}(U)` has its loops strictly inside the ball and whose transports read by the
form are means, fixed by the lift of the translation `h` by `b ∈ T^{(n+1)}`, and a current `c`
fixed by the pull-back of the `1`-forms along the lift, the form `Δ^{(n)}(U, c)` is invariant under
the pull-back `k^*_V`, `k = h.scale L`: `Δ(U, c)(k^*_V X, k^*_V X') = Δ(U, c)(X, X')`.

The three terms of `S-eq:step-form` are carried to themselves (`unitFormWith_apply_map`) by `k^*_V`,
the translation of the rows of the layers and the translation of the fine `1`-forms
(`torusLayerPullback_translation`, `torusFinePullback_translation`): the operators
`(Q G₁(U, c) Q^*)ᴰ - 𝖺` and `H₁(U, J(U))` commute with the translations, `J(U)` being fixed with `U`
(`blockOperatorOf_stepG1_torusUnitData_translate_of_eq`, `J_torusUnitData_act`,
`stepH1_torusUnitData_translate_of_eq`),
the embedding and `h C̃^{(2)}` are covariant (`embed_torusUnitData_act`,
`unitC2H_torusUnitData_act`), the pairings are invariant, and so is `𝐆^{(2)}`
(`unitGaugeForm_pullback`). -/
theorem stepUnitForm_torusUnitData_formPullback_translation (hr : G.IsLogRadius r)
    {U : Config N S.size} (hU : LatticeKappa.IsGField G U)
    (hl : (torusUnitData hG S e he R r n hn U).config.AvgLoopsLtIn r S.L)
    (hd : (torusUnitData hG S e he R r n hn U).HasMeanTransports) {b : Site (S.cellNum (n + 1))}
    (hinv : AverageHolo.act ((S.cells (n + 1) hn).liftSymm
      (LatticeSymm.translation b : LatticeSymm (S.cellNum (n + 1)))).bond U = U)
    {c : Form1 N (SequenceAverages.N0 (torusOldSeq S e he R n hn))}
    (hc : torusFinePullback S e he R n hn (LatticeSymm.translation b) U c = c)
    (X X' : Form1 N (S.L * S.cellNum (n + 1))) :
    stepUnitForm hG (torusUnitData hG S e he R r n hn U) c
        (((LatticeSymm.translation b).scale S.L).formPullback
          (torusUnitData hG S e he R r n hn U).config X)
        (((LatticeSymm.translation b).scale S.L).formPullback
          (torusUnitData hG S e he R r n hn U).config X') =
      stepUnitForm hG (torusUnitData hG S e he R r n hn U) c X X' := by
  have hd₀ := isoData_torusFineSymm_translation S e he R n hn b
  have hU₀ := translate_shift_inv_torusFineSymm_translation (e := e) (he := he) (R := R) hinv
  rw [torusFinePullback_translation] at hc
  have hB := blockOperatorOf_stepG1_torusUnitData_translate_of_eq (hG := hG) (r := r) hd₀ hU₀ hc
  have hJ := J_torusUnitData_act (S := S) (e := e) (he := he) (R := R) (r := r) (n := n) (hn := hn)
    hG hU (LatticeSymm.translation b)
  rw [hinv, torusFinePullback_translation] at hJ
  have hH := stepH1_torusUnitData_translate_of_eq (hG := hG) (r := r) hd₀ hU₀ hJ.symm
  rw [← torusLayerPullback_translation (r := r) b U] at hB hH
  rw [← torusFinePullback_translation b U] at hH hc
  have hcfg := config_torusUnitData_act (e := e) (he := he) (R := R) (hn := hn) hG hr hU
    (LatticeSymm.translation b)
  rw [hinv] at hcfg
  set d := torusUnitData hG S e he R r n hn U
  set φ := ((LatticeSymm.translation b).scale S.L).formPullback d.config
  unfold stepUnitForm
  refine unitFormWith_apply_map (d := d) (d' := d) φ (fun B B' ↦ ?_) (fun B B' ↦ ?_)
    (fun B B' ↦ ?_) X X'
  · -- the first term: the pairing, the operator and the embedding are carried by the translations
    refine unitFormBlockWith_apply_map (d := d) (d' := d) φ
      (torusLayerPullback S e he R r n hn (LatticeSymm.translation b) U) (c₁ := 1) (c₂ := 1)
      (c₃ := 1) (fun f g ↦ ?_) ?_ (fun B ↦ ?_) (by norm_num) B B'
    · rw [one_mul]
      exact pairLB_torusLayerPullback (LatticeSymm.translation b) U f g
    · rw [one_smul]
      exact hB
    · rw [one_smul]
      have hE := embed_torusUnitData_act (e := e) (he := he) (R := R) (r := r) (hn := hn) hG
        (LatticeSymm.translation b) U B
      rwa [hinv] at hE
  · -- the second term: the current pairing, `H₁` and `h C̃^{(2)}` are carried by the translations
    refine unitFormCurrentWith_apply_map (d := d) (d' := d) φ
      (torusLayerPullback S e he R r n hn (LatticeSymm.translation b) U)
      (torusFinePullback S e he R n hn (LatticeSymm.translation b) U).toLinearEquiv
      (c₁ := 1) (c₂ := 1) (fun A ↦ ?_) ?_ (fun B B' ↦ ?_) (by norm_num) B B'
    · rw [one_mul]
      change pairForm1 (aC (torusOldSeq S e he R n hn))
        (torusFinePullback S e he R n hn (LatticeSymm.translation b) U A) c =
          pairForm1 (aC (torusOldSeq S e he R n hn)) A c
      conv_lhs => rw [← hc]
      rw [torusFinePullback_translation]
      exact pairForm1_translateForm _ _ A c
    · exact hH
    · rw [one_smul]
      have hC := unitC2H_torusUnitData_act (e := e) (he := he) (R := R) (hn := hn) hG hr hU hl
        (LatticeSymm.translation b) B B'
      rw [hinv] at hC
      rwa [show d.sets.coarse = univ from coarse_torusUnitData hG _]
  · -- the third term: `𝐆^{(2)}` is invariant, the transports being means at `U`
    have hgs := hd.gaugeSites
    rw [show d.gaugeSites = univ from gaugeSites_torusUnitData hG _] at hgs
    rw [show d.gaugeSites = univ from gaugeSites_torusUnitData hG _]
    conv_lhs => rw [hcfg]
    exact unitGaugeForm_pullback (LatticeSymm.translation b) (fun _ ↦ by simp only [mem_univ])
      hgs B B'

end Torus

end WilsonLoop

end CoreLean
