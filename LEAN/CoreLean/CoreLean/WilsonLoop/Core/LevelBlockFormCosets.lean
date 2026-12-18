import CoreLean.WilsonLoop.Core.LevelStepTranslation
import CoreLean.WilsonLoop.Core.RegularGaugeParameterCosets
import CoreLean.WilsonLoop.ForMathlib.RepresentationTheory.BlochInvariants

/-!
# On the Bloch cosets, the first term of the form of a level does not see the regularisation

Supplement `S-sec:symbols` ("Cosets").  On the torus `𝕋_m` of the chain for the step `n + 1`, at
the level `j ≤ n`, let a finite group `K` of translations `τ k` of the top lattice fix the
configuration `U` and the current `c`.  The lifts of the translations are transports of the pair
of the level to itself (`transport_torusUnitData_translate`) which intertwine its Hessian
(`hessLin_torusUnitData_translate`) and `Σ` (`SequenceOperators.sumConst_translateForm0`), on whose
`0`-forms of zero sum `Σ` vanishes
(`SequenceOperators.sumConst_eq_zero_of_sum_translateForm0_eq_zero`).
So on the functions on the bonds of the layers whose sum over the translations vanishes,
`(Q G₁(U, c) Q^*)ᴰ - 𝖺` built with the regular gauge parameter `φ̃` is the operator of the step
(`blockOperatorOf_stepG1Reg_torusUnitData_apply_eq` on the tori, for any finite group of
isometric translations; `ZeroCouplingSetting.blockOperatorOf_stepG1Reg_levelUnitData_apply_eq` at
the levels; both from `PairConcrete.Data.blockOperatorOf_stepG1With_gaugeParameterReg_apply_eq`).

The embedding of the chart `C v` of a vector `v` of a Bloch block of a coset `𝒪 ≠ ℤp` is such a
function, for `K = T_p = ker ψ₀`: the chart and the embedding are covariant
(`UnitFormData.proj_lieForm_starRep`, `embed_torusUnitData_act`), and the sum over `T_p` of the
translates of `v` vanishes (`Representation.sum_ker_apply_eq_zero_of_mem_blochBlock`):
`embed_proj_lieForm_mem_sumKer_of_mem_blochBlock`.

## Main statements

* `SequenceOperators.sumConst_translateForm0`,
  `SequenceOperators.sumConst_eq_zero_of_sum_translateForm0_eq_zero`: `Σ` commutes with the
  translations, and vanishes on the `0`-forms whose sum over a finite family of translations
  vanishes.
* `UnitFormData.proj_lieForm_starRep`: the chart intertwines the translations of the star bonds
  with the pull-back of the forms along the translations.
* `blockOperatorOf_stepG1Reg_torusUnitData_apply_eq`,
  `ZeroCouplingSetting.blockOperatorOf_stepG1Reg_levelUnitData_apply_eq`: on the functions of
  zero sum over a finite group of translations fixing `U` and `c`, the first terms built with `φ̃`
  and with `φ` agree.
* `ZeroCouplingSetting.embed_proj_lieForm_starRep`: the embedded chart of a level intertwines the
  translations of the star bonds with those of the functions on the bonds of the layers.
* `ZeroCouplingSetting.embed_proj_lieForm_mem_sumKer_of_mem_blochBlock`: the embedded charts of
  the vectors of the Bloch blocks of the cosets `𝒪 ≠ ℤp` have zero sum over `T_p`.

## References

* Supplement `S-sec:symbols` ("Cosets"), `S-prop:current-terms`(b), (c), `S-eq:g-one-inverse`.
-/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-! ### The translations as a group action, and `Σ` -/

namespace StraightExtension

variable {n : ℕ}

/-- The translations of the `0`-forms compose as the sites add. -/
theorem translateForm0_add (t t' : Site n) (l : Form0 N n) :
    translateForm0 (t + t') l = translateForm0 t (translateForm0 t' l) := by
  funext z
  simp only [translateForm0_apply, sub_add_eq_sub_sub_swap, sub_right_comm]

/-- The translations of the `1`-forms compose as the sites add. -/
theorem translateForm_add (t t' : Site n) (B : Form1 N n) :
    translateForm (t + t') B = translateForm t (translateForm t' B) := by
  funext ρ z
  simp only [translateForm_apply, sub_add_eq_sub_sub_swap, sub_right_comm]

end StraightExtension

namespace SequenceOperators

open StraightExtension

variable {n : ℕ} [NeZero n]

/-- **`Σ` commutes with the translations of the `0`-forms**: the sum is invariant. -/
theorem sumConst_translateForm0 (t : Site n) (l : Form0 N n) :
    sumConst (translateForm0 t l) = translateForm0 t (sumConst l) := by
  funext y
  simp only [sumConst_apply, translateForm0_apply]
  exact Equiv.sum_comp (Equiv.subRight t) l

/-- **`Σ` vanishes on the `0`-forms whose sum over a finite family of translations vanishes**:
`|K| Σ_x λ(x) = Σ_x Σ_k λ(x - t_k) = 0` (Supplement `S-sec:symbols`, "Cosets"). -/
theorem sumConst_eq_zero_of_sum_translateForm0_eq_zero {K : Type*} [Fintype K] [Nonempty K]
    (t : K → Site n) {l : Form0 N n} (hl : ∑ k, translateForm0 (t k) l = 0) :
    sumConst l = 0 := by
  have h : ∑ _k : K, ∑ x, l x = 0 := by
    calc ∑ _k : K, ∑ x, l x = ∑ k, ∑ x, translateForm0 (t k) l x := Finset.sum_congr rfl
          fun k _ ↦ (Equiv.sum_comp (Equiv.subRight (t k)) l).symm
      _ = ∑ x, (∑ k, translateForm0 (t k) l) x := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun x _ ↦ (Finset.sum_apply _ _ _).symm
      _ = 0 := by rw [hl]; exact Finset.sum_const_zero
  rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ] at h
  funext y
  rw [sumConst_apply, (smul_eq_zero.1 h).resolve_left (Nat.cast_ne_zero.2 Fintype.card_ne_zero)]
  rfl

end SequenceOperators

namespace WilsonLoop

open StraightExtension Lattices SequenceIndex SequenceAverages PairConcrete CompressedInverse
  SequenceOperators RetainedSmallField SignedPerm _root_.CoreLean.GaugeGroup

/-- The translation of the functions on the bonds of the layers depends on the translation only,
not on the proof that it is an isometry of the sequence. -/
theorem _root_.CoreLean.RetainedSmallField.SignedPerm.rowsTranslate_congr {S : SeqDom} {n : ℕ}
    {t t' : Site (SequenceAverages.N0 S)} (hd : idPerm.IsoData S n t)
    (hd' : idPerm.IsoData S n t') (h : t = t') :
    rowsTranslate (N := N) hd = rowsTranslate hd' := by
  subst h
  rfl

/-! ### The chart and the translations -/

namespace UnitFormData

variable [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {L m : ℕ} [NeZero m] [NeZero (L * m)]
  {d : UnitFormData N L m}

/-- **The chart intertwines the translations of the star bonds with the pull-back of the forms
along the translations under which the data are invariant**, in a real setting:
`C(B̃(· + L a)) = k^*_V (C B̃)`, `k = (translation a).scale L` (`unitProjLie_translate`,
`lieForm_unitProjLie`, `LatticeSymm.lieForm_lieFormPullback`). -/
theorem proj_lieForm_starRep (hS : d.sets.IsTranslationInvariant) (hr : G.IsLogRadius d.r)
    (hVG : LatticeKappa.IsGField G d.config) (hl : d.config.AvgLoopsLtIn d.r L) {a : Site m}
    (ha : d.IsInvariant hG (LatticeSymm.translation a)) (hL : Odd L) (hm : 3 ≤ m)
    (hV : IsRealUnitAverage G d.r L d.config d.sets.coarse) {H : Type*} [AddCommGroup H]
    (φ : H →+ Site m) {g : Multiplicative H} (hg : φ g.toAdd = a)
    (f : PiLp 2 fun _ : d.sets.starBonds ↦ LieSpace hG) :
    d.proj (lieForm hG _ (d.sets.starRep hS φ _ g f).ofLp) =
      ((LatticeSymm.translation a).scale L).formPullback d.config
        (d.proj (lieForm hG _ f.ofLp)) := by
  subst hg
  rw [show (d.sets.starRep hS φ _ g f).ofLp = fun b ↦ f.ofLp
      ⟨(b.1.1, b.1.2 + scaleSite L (φ g.toAdd)), (hS.add_mem_starBonds_iff _ b.1).2 b.2⟩ from rfl,
    ← lieForm_unitProjLie hV, ← lieForm_unitProjLie hV,
    unitProjLie_translate hS hr hVG hl ha hL hm hV, LatticeSymm.lieForm_lieFormPullback]

end UnitFormData

/-! ### The first term of the form of a level off the invariant functions -/

section Torus

variable [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {r : ℝ} {S : Scales} {e : ℕ}
  {he : e ≤ S.mT} {R : ℕ} [NeZero R] {n : ℕ} {hn : n + 1 ≤ S.k}

/-- **On the functions on the bonds of the layers of zero sum over a finite group of translations
fixing `U` and `c`, `(Q G₁(U, c) Q^*)ᴰ - 𝖺` of a pair of the torus built with the regular gauge
parameter is the operator of the step** (Supplement `S-sec:symbols`, "Cosets"), where the
compressed `D^*D + Σ`, `G₁(U, c)⁻¹` and `Q G₁(U, c) Q^*` built with `φ̃` are invertible: the
translations are transports of the pair to itself (`transport_torusUnitData_translate`), which
intertwine the Hessian (`hessLin_torusUnitData_translate`) and `Σ` (`sumConst_translateForm0`),
fix `c`, and on whose `0`-forms of zero sum `Σ` vanishes
(`sumConst_eq_zero_of_sum_translateForm0_eq_zero`;
`Data.blockOperatorOf_stepG1With_gaugeParameterReg_apply_eq`). -/
theorem blockOperatorOf_stepG1Reg_torusUnitData_apply_eq {U : Config N S.size} {K : Type*}
    [AddCommGroup K] [Fintype K] {τ : K →+ Site (SequenceAverages.N0 (torusOldSeq S e he R n hn))}
    (hd : ∀ k, idPerm.IsoData (torusOldSeq S e he R n hn) n (τ k))
    (hU : ∀ k, translate U ((τ k).cast
      ((DomainSeq.torus S e he R (n + 1) hn).size_eq_N0_oldSeq n).symm) = U)
    {c : Form1 N (SequenceAverages.N0 (torusOldSeq S e he R n hn))}
    (hc : ∀ k, translateForm (τ k) c = c)
    (hK0 : IsUnit (ckern (piF0 hG (torusUnitData hG S e he R r n hn U).pair.ΩD)
      (Ds1L (aC (torusOldSeq S e he R n hn)) (torusUnitData hG S e he R r n hn U).pair.U ∘ₗ
        D0L (aC (torusOldSeq S e he R n hn)) (torusUnitData hG S e he R r n hn U).pair.U +
          sumConst)))
    (hK1 : IsUnit (ckern (piF1 hG (torusUnitData hG S e he R r n hn U).pair.ΩD)
      ((torusUnitData hG S e he R r n hn U).pair.stepG1InvWith hG
        ((torusUnitData hG S e he R r n hn U).pair.gaugeParameterReg hG) c)))
    (hKL : IsUnit (ckern (piFun hG (LBond (torusOldSeq S e he R n hn)))
      (Qseq (torusOldSeq S e he R n hn) (torusUnitData hG S e he R r n hn U).pair.inN
          (torusUnitData hG S e he R r n hn U).pair.log
          (torusUnitData hG S e he R r n hn U).pair.U ∘ₗ
        (torusUnitData hG S e he R r n hn U).pair.stepG1With hG
          ((torusUnitData hG S e he R r n hn U).pair.gaugeParameterReg hG) c ∘ₗ
        QseqStar (torusOldSeq S e he R n hn) (torusUnitData hG S e he R r n hn U).pair.inN
          (torusUnitData hG S e he R r n hn U).pair.log
          (torusUnitData hG S e he R r n hn U).pair.U)))
    {μ : LBond (torusOldSeq S e he R n hn) → Mat}
    (hμ : μ ∈ sumKer (R := ℂ) fun k ↦ (rowsTranslate (hd k)).toLinearEquiv.toLinearMap) :
    blockOperatorOf hG (torusOldSeq S e he R n hn) (torusUnitData hG S e he R r n hn U).pair
        ((torusUnitData hG S e he R r n hn U).pair.stepG1With hG
          ((torusUnitData hG S e he R r n hn U).pair.gaugeParameterReg hG) c) μ =
      blockOperatorOf hG (torusOldSeq S e he R n hn) (torusUnitData hG S e he R r n hn U).pair
        ((torusUnitData hG S e he R r n hn U).pair.stepG1 hG c) μ :=
  Data.blockOperatorOf_stepG1With_gaugeParameterReg_apply_eq (S := torusOldSeq S e he R n hn)
    (fun k ↦ transport_torusUnitData_translate hG r (hd k) (hU k))
    (fun k k' A ↦ by
      simp only [ContinuousLinearEquiv.coe_toLinearEquiv, map_add, translateForm_add])
    (fun k A ↦ hessLin_torusUnitData_translate (hU k) A)
    (fun k l ↦ sumConst_translateForm0 _ l)
    (fun l hl ↦ sumConst_eq_zero_of_sum_translateForm0_eq_zero _ (mem_sumKer.1 hl)) hK0 hc hK1
    hKL hμ

end Torus

namespace ZeroCouplingSetting

variable [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}
  {P : ZeroCouplingSetting G L} {n m : ℕ}

/-- **On the functions on the bonds of the layers of zero sum over a finite group of translations
of the top lattice fixing `U` and `c`, `(Q G₁(U, c) Q^*)ᴰ - 𝖺` of a level built with the regular
gauge parameter is the operator of the step** (Supplement `S-sec:symbols`, "Cosets"), where the
compressed `D^*D + Σ`, `G₁(U, c)⁻¹` and `Q G₁(U, c) Q^*` built with `φ̃` are invertible
(`blockOperatorOf_stepG1Reg_torusUnitData_apply_eq`). -/
theorem blockOperatorOf_stepG1Reg_levelUnitData_apply_eq {j : ℕ} (hj : j ≤ n)
    {U : Config N (P.chainScales n m).size} {K : Type*} [AddCommGroup K] [Fintype K]
    {τ : K →+ Site ((P.chainScales n m).cellNum (n + 1))}
    (hU : ∀ k, P.IsTopTranslationInvariant n m U (τ k))
    {c : Form1 N (SequenceAverages.N0 (P.levelSeq n m j hj))}
    (hc : ∀ k, translateForm (P.levelFineTranslationHom n m j hj (τ k)) c = c)
    (hK0 : IsUnit (ckern (piF0 G.lieInput_of_compactSpace (P.levelUnitData n m j hj U).pair.ΩD)
      (Ds1L (aC (P.levelUnitData n m j hj U).S) (P.levelUnitData n m j hj U).pair.U ∘ₗ
        D0L (aC (P.levelUnitData n m j hj U).S) (P.levelUnitData n m j hj U).pair.U + sumConst)))
    (hK1 : IsUnit (ckern (piF1 G.lieInput_of_compactSpace (P.levelUnitData n m j hj U).pair.ΩD)
      ((P.levelUnitData n m j hj U).pair.stepG1InvWith G.lieInput_of_compactSpace
        ((P.levelUnitData n m j hj U).pair.gaugeParameterReg G.lieInput_of_compactSpace) c)))
    (hKL : IsUnit (ckern (piFun G.lieInput_of_compactSpace (LBond (P.levelUnitData n m j hj U).S))
      (Qseq (P.levelUnitData n m j hj U).S (P.levelUnitData n m j hj U).pair.inN
          (P.levelUnitData n m j hj U).pair.log (P.levelUnitData n m j hj U).pair.U ∘ₗ
        (P.levelUnitData n m j hj U).pair.stepG1With G.lieInput_of_compactSpace
          ((P.levelUnitData n m j hj U).pair.gaugeParameterReg G.lieInput_of_compactSpace) c ∘ₗ
        QseqStar (P.levelUnitData n m j hj U).S (P.levelUnitData n m j hj U).pair.inN
          (P.levelUnitData n m j hj U).pair.log (P.levelUnitData n m j hj U).pair.U)))
    {μ : LBond (P.levelUnitData n m j hj U).S → Mat}
    (hμ : μ ∈ sumKer (R := ℂ) fun k ↦
      (rowsTranslate (P.isoData_levelFineTranslationHom hj (τ k))).toLinearEquiv.toLinearMap) :
    blockOperatorOf G.lieInput_of_compactSpace _ (P.levelUnitData n m j hj U).pair
        ((P.levelUnitData n m j hj U).pair.stepG1With G.lieInput_of_compactSpace
          ((P.levelUnitData n m j hj U).pair.gaugeParameterReg G.lieInput_of_compactSpace) c) μ =
      blockOperatorOf G.lieInput_of_compactSpace _ (P.levelUnitData n m j hj U).pair
        ((P.levelUnitData n m j hj U).pair.stepG1 G.lieInput_of_compactSpace c) μ := by
  have key := blockOperatorOf_stepG1Reg_torusUnitData_apply_eq
    (hG := G.lieInput_of_compactSpace) (r := P.r) (τ := (P.levelFineTranslationHom n m j hj).comp τ)
    (fun k ↦ P.isoData_levelFineTranslationHom hj (τ k))
    (fun k ↦ (hU k).translate_levelFineTranslationHom hj) hc hK0 hK1 hKL (μ := μ) hμ
  -- `exact` unfolds the data of the level (maximum recursion); `convert` matches the parts
  dsimp only [levelUnitData_S]
  convert key using 2

/-- **The embedded chart of a level intertwines the translations of the star bonds with those of
the functions on the bonds of the layers** (Supplement `S-sec:symbols`, "Cosets"), at a
configuration invariant under the lift of `a`, in the conditions of the real regime which the
covariance uses: `ι C(g • f) = θ_{-a} (ι C f)` for `φ g = ψ_j a`, `θ_{-a}` the translation by `-a`
of the fine lattice of the level (`UnitFormData.proj_lieForm_starRep`, `embed_torusUnitData_act`,
`torusLayerPullback_translation`). -/
theorem embed_proj_lieForm_starRep {j : ℕ} (hj : j ≤ n) {U : Config N (P.chainScales n m).size}
    (hUG : LatticeKappa.IsGField G U) (hR : (P.levelUnitData n m j hj U).IsCovariantRegime G)
    {a : Site ((P.chainScales n m).cellNum (n + 1))} (hU : P.IsTopTranslationInvariant n m U a)
    {H : Type*} [AddCommGroup H] (φ : H →+ Site ((P.chainScales n m).cellNum (j + 1)))
    {g : Multiplicative H} (hg : φ g.toAdd = P.levelTranslationHom n m j a)
    (f : PiLp 2 fun _ : (P.levelSets n m j hj).starBonds ↦ LieSpace G.lieInput_of_compactSpace) :
    (P.levelUnitData n m j hj U).embed ((P.levelUnitData n m j hj U).proj
      (lieForm G.lieInput_of_compactSpace _ ((P.levelSets n m j hj).starRep
        (P.isTranslationInvariant_levelSets n m j hj) φ _ g f).ofLp)) =
      rowsTranslate (P.isoData_levelFineTranslationHom hj (-a))
        ((P.levelUnitData n m j hj U).embed ((P.levelUnitData n m j hj U).proj
          (lieForm G.lieInput_of_compactSpace _ f.ofLp))) := by
  have hp : (P.levelUnitData n m j hj U).proj (lieForm G.lieInput_of_compactSpace _
      ((P.levelSets n m j hj).starRep (P.isTranslationInvariant_levelSets n m j hj) φ _ g f).ofLp) =
      ((LatticeSymm.translation (P.levelTranslationHom n m j a)).scale
        (P.chainScales n m).L).formPullback (P.levelUnitData n m j hj U).config
        ((P.levelUnitData n m j hj U).proj (lieForm G.lieInput_of_compactSpace _ f.ofLp)) :=
    UnitFormData.proj_lieForm_starRep (P.isTranslationInvariant_levelSets n m j hj)
      P.isLogRadius (isGField_config_torusUnitData G.lieInput_of_compactSpace P.isLogRadius hUG)
      hR.avgLoopsLtIn (hU.isInvariant_levelUnitData hj hUG hR.avgLoopsLtIn hR.hasMeanTransports)
      (P.chainScales n m).odd_L ((P.chainScales n m).three_le_cellNum_succ (Nat.succ_le_succ hj))
      hR.isRealUnitAverage φ hg f
  have e := embed_torusUnitData_act G.lieInput_of_compactSpace (S := P.chainScales n m)
    (e := P.e) (he := Scales.le_mT_torusChain) (R := P.R) (r := P.r) (n := j)
    (hn := Nat.succ_le_succ hj) (LatticeSymm.translation (P.levelTranslationHom n m j a)) U
    ((P.levelUnitData n m j hj U).proj (lieForm G.lieInput_of_compactSpace _ f.ofLp))
  rw [hU.act_levelTranslationHom hj] at e
  refine (congrArg _ hp).trans (e.trans ((DFunLike.congr_fun (torusLayerPullback_translation
    (S := P.chainScales n m) (e := P.e) (he := Scales.le_mT_torusChain) (R := P.R) (r := P.r)
    (n := j) (hn := Nat.succ_le_succ hj) _ U) _).trans
      (DFunLike.congr_fun (rowsTranslate_congr _ _ ?_) _)))
  rw [P.shift_inv_torusFineSymm_levelTranslationHom hj a, map_neg]

/-- **The embedded charts of the vectors of the Bloch blocks of the cosets `𝒪 ≠ ℤp` have zero sum
over the translations of `T_p = ker ψ₀`** (Supplement `S-sec:symbols`, "Cosets"), at a
configuration invariant under the lifts of `T_p`, in the conditions of the real regime which the
covariance uses: the embedded chart intertwines the translations
(`embed_proj_lieForm_starRep`), and the sum over `T_p` of the translates of a vector of the block
vanishes (`Representation.sum_ker_apply_eq_zero_of_mem_blochBlock`). -/
theorem embed_proj_lieForm_mem_sumKer_of_mem_blochBlock {j : ℕ} (hj : j ≤ n)
    {U : Config N (P.chainScales n m).size} (hUG : LatticeKappa.IsGField G U)
    (hR : (P.levelUnitData n m j hj U).IsCovariantRegime G) {H : Type*} [AddCommGroup H]
    [Fintype H] {θ : H →+ Site ((P.chainScales n m).cellNum (n + 1))} {ψ₀ : AddChar H ℂ}
    [Fintype ψ₀.ker] (hU : ∀ y ∈ ψ₀.ker, P.IsTopTranslationInvariant n m U (θ y))
    {O : Finset (AddChar H ℂ ⧸ AddSubgroup.zmultiples ψ₀)} (hO : O ≠ ψ₀.blochPair 0)
    {w : PiLp 2 fun _ : (P.levelSets n m j hj).starBonds ↦ LieSpace G.lieInput_of_compactSpace}
    (hw : w ∈ ((P.levelSets n m j hj).starRep (P.isTranslationInvariant_levelSets n m j hj)
      ((P.levelTranslationHom n m j).comp θ) (LieSpace G.lieInput_of_compactSpace)).blochBlock
        ψ₀ O) :
    (P.levelUnitData n m j hj U).embed ((P.levelUnitData n m j hj U).proj
        (lieForm G.lieInput_of_compactSpace _ w.ofLp)) ∈
      sumKer (R := ℂ) fun y : ψ₀.ker ↦
        (rowsTranslate (P.isoData_levelFineTranslationHom hj (θ y))).toLinearEquiv.toLinearMap := by
  dsimp only [levelUnitData_S]
  rw [mem_sumKer]
  -- reindex by `y ↦ -y`, and read each translate of the chart as the chart of a translate
  rw [← Fintype.sum_equiv (Equiv.neg ψ₀.ker) _ _ fun _ ↦ rfl]
  have h (y : ψ₀.ker) := embed_proj_lieForm_starRep hj hUG hR (hU y y.2)
    ((P.levelTranslationHom n m j).comp θ) (g := Multiplicative.ofAdd (y : H)) rfl w
  refine (Finset.sum_congr rfl fun y _ ↦ (DFunLike.congr_fun (rowsTranslate_congr _ _ ?_) _).trans
    (h y).symm).trans ?_
  · rw [Equiv.neg_apply, AddSubgroup.coe_neg, map_neg, map_neg]
  have hz : (P.levelUnitData n m j hj U).embed ((P.levelUnitData n m j hj U).proj
      (lieForm G.lieInput_of_compactSpace _ (∑ y : ψ₀.ker, (P.levelSets n m j hj).starRep
        (P.isTranslationInvariant_levelSets n m j hj) ((P.levelTranslationHom n m j).comp θ) _
          (Multiplicative.ofAdd (y : H)) w).ofLp)) =
      ∑ y : ψ₀.ker, (P.levelUnitData n m j hj U).embed ((P.levelUnitData n m j hj U).proj
        (lieForm G.lieInput_of_compactSpace _ ((P.levelSets n m j hj).starRep
          (P.isTranslationInvariant_levelSets n m j hj) ((P.levelTranslationHom n m j).comp θ) _
            (Multiplicative.ofAdd (y : H)) w).ofLp)) := by
    simp only [WithLp.ofLp_sum, map_sum]
  refine hz.symm.trans ?_
  rw [Representation.sum_ker_apply_eq_zero_of_mem_blochBlock hO hw, WithLp.ofLp_zero, map_zero,
    map_zero, map_zero]
  rfl

end ZeroCouplingSetting

end WilsonLoop

end CoreLean
