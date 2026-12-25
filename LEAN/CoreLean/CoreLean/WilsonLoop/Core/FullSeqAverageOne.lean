module

public import CoreLean.WilsonLoop.Core.FullSeqLayers
public import CoreLean.WilsonLoop.Core.LevelAverageComposite
public import CoreLean.WilsonLoop.Core.LevelGaugeAverageComposite
public import CoreLean.WilsonLoop.Core.SequenceOperatorsOneLie
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Normed.Lp.PiLpCongrLeft

/-!
# The averages of a full sequence at `U = 1` are the composites of the steps of the levels

On a full sequence of the order `p` (`Lattices.SeqDom.IsFull`, the old sequence of the step `p`
on the torus) the average `Q` of the `1`-forms is the composite average `Q_p(U)`, read on the
bonds of `T^{(p)}` (`IsFull.Qseq_eq`).  At `U = 1`, for a logarithm with `log 1 = 0`, the
composite `Q̃_{p-1}(1) ⋯ Q̃_0(1)` of the steps of the levels (`levelStep`, normalised by `L²`) is
the compression of `L^{2p} Q_p(1)` (`seqComp_levelStep`).  So the real compression of `Q(1)` to
the `𝔤`-valued `ℓ²` functions is `L^{-2p}` times the composite of the steps of the levels, read on
the bonds of the layers (`IsFull.compressL2_Qseq_one`).  In the same way the average `Q'(1)` of the
`0`-forms is `L^{-2p}` times the composite `P̃_{p-1}(1) ⋯ P̃_0(1)` of the coarse gauge averages of
the levels (`levelGaugeAverage`), read on the points of the layers.  The transposes of the averages
for the weighted pairings are in `Core/FullSeqTranspose.lean`, at every configuration.

## Main definitions

* `Lattices.SeqDom.IsFull.lbondL2`, `Lattices.SeqDom.IsFull.bptL2`: the `𝔤`-valued `ℓ²` functions
  on the bonds and the points of the layers of a full sequence of the order `p` as those on the
  bonds and the sites of `T^{(p)}`.

## Main statements

* `Lattices.SeqDom.IsFull.compressL2_Qseq_one`: **`Q(1) = L^{-2p} Q̃_{p-1}(1) ⋯ Q̃_0(1)`** on the
  `𝔤`-valued `ℓ²` functions.
* `Lattices.SeqDom.IsFull.compressL2_Qpseq_one`: **`Q'(1) = L^{-2p} P̃_{p-1}(1) ⋯ P̃_0(1)`** on the
  `𝔤`-valued `ℓ²` functions.
* `GaugeGroup.LieSpace.compressL2_restrictScalars_funLeft_comp`: the compression commutes with the
  reindexings.

## References

* Core `def:operators`(i), `eq:composite-linear-part`, `eq:block-average`;
  Supplement `S-sec:symbols` ("The operators").
-/

@[expose] public section

noncomputable section

namespace CoreLean

open SequenceIndex SequenceAverages MultiscaleAverages GaugeGroup LieSpace WilsonLoop

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

namespace GaugeGroup.LieSpace

variable {G : GaugeGroup N} (hG : G.LieInput) {ι κ κ' : Type*}

/-- **The compression commutes with the reindexings**: reading the values of `T` along an
equivalence `e : κ' ≃ κ` (`LinearMap.funLeft`) reads the values of the compression along `e`
(`LinearIsometryEquiv.piLpCongrLeft`). -/
theorem compressL2_restrictScalars_funLeft_comp [Fintype κ] [Fintype κ'] (e : κ' ≃ κ)
    (T : (ι → Matrix (Fin N) (Fin N) ℂ) →ₗ[ℂ] (κ → Matrix (Fin N) (Fin N) ℂ)) :
    compressL2 hG ((LinearMap.funLeft ℂ Mat e ∘ₗ T).restrictScalars ℝ) =
      (LinearIsometryEquiv.piLpCongrLeft 2 ℝ (LieSpace hG) e).symm.toLinearEquiv.toLinearMap ∘ₗ
        compressL2 hG (T.restrictScalars ℝ) :=
  LinearMap.ext fun f ↦ WithLp.ofLp_injective 2 <| funext fun c ↦ by
    simp only [LinearMap.comp_apply, compressL2_apply, LinearEquiv.coe_coe,
      LinearIsometryEquiv.coe_toLinearEquiv, LinearIsometryEquiv.ofLp_piLpCongrLeft_symm_apply,
      ofLp_projL2_apply]
    rfl

end GaugeGroup.LieSpace

namespace Lattices.SeqDom.IsFull

variable {G : GaugeGroup N} (hG : G.LieInput) {S : SeqDom} {p : ℕ} [NeZero N] (h : S.IsFull p)

omit [NeZero N] in
/-- **The `𝔤`-valued `ℓ²` functions on the bonds of the layers of a full sequence of the order
`p` are those on the bonds of `T^{(p)}`** (`lbondEquiv`), a linear isometry. -/
abbrev lbondL2 :
    LieSpace.L2 hG (LBond S) ≃ₗᵢ[ℝ] LieSpace.L2 hG (Fin 4 × Site (nn (hS S) S.mT S.k p)) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ (LieSpace hG) h.lbondEquiv

omit [NeZero N] in
/-- **The `𝔤`-valued `ℓ²` functions on the points of the layers of a full sequence of the order
`p` are those on the sites of `T^{(p)}`** (`bptEquiv`), a linear isometry. -/
abbrev bptL2 : LieSpace.L2 hG (BPt S) ≃ₗᵢ[ℝ] LieSpace.L2 hG (Site (nn (hS S) S.mT S.k p)) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ (LieSpace hG) h.bptEquiv

variable {inN : (Matrix (Fin N) (Fin N) ℂ)ˣ → Prop}
  {log : (Matrix (Fin N) (Fin N) ℂ)ˣ → Matrix (Fin N) (Fin N) ℂ}

omit [NeZero N] in
include h in
/-- **The average `Q(1)` of a full sequence of the order `p` is `L^{-2p}` times the composite of
the steps of the levels** (Core `def:operators`(i), `eq:composite-linear-part`): on the `𝔤`-valued
`ℓ²` functions, for a logarithm with `log 1 = 0`, the real compression of `Q(1)` (the `1`-forms read
through the currying) is `L^{-2p} Q̃_{p-1}(1) ⋯ Q̃_0(1)` read on the bonds of the layers
(`lbondL2`): `Q = Q_p(1)` (`Qseq_eq`) and `Q̃_{p-1}(1) ⋯ Q̃_0(1)` is the compression of
`L^{2p} Q_p(1)` (`seqComp_levelStep`), the steps at `M^i(1) = 1` preserving `𝔤`. -/
theorem compressL2_Qseq_one (hlog : log 1 = 0) :
    compressL2 hG ((Qseq S inN log 1 ∘ₗ
        (LinearEquiv.curry ℂ Mat (Fin 4)
          (Site (SequenceAverages.N0 S))).toLinearMap).restrictScalars ℝ) =
      ((S.L : ℝ) ^ (2 * p))⁻¹ •
        ((h.lbondL2 hG).symm.toLinearEquiv.toLinearMap ∘ₗ
          seqComp (levelStep hG (hS S) S.mT S.k inN log 1) p) := by
  rw [seqComp_levelStep hG _ _ _ _ _ _ fun i _ B hB μ y ↦ by
    rw [Mpow_one hlog]
    exact Qstep_one_mem_lie hG hB μ y, h.Qseq_eq, LinearMap.comp_assoc,
    compressL2_restrictScalars_funLeft_comp, ← L_eq, ← Nat.cast_pow, ← Nat.cast_pow,
    ← Complex.ofReal_natCast, compressForm1L2_restrictScalars_ofReal_smul, LinearMap.comp_smul,
    smul_smul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.2 (pow_ne_zero _ S.Lpos.ne')), one_smul]
  rfl

omit [NeZero N] in
include h in
/-- **The average `Q'(1)` of the `0`-forms of a full sequence of the order `p` is `L^{-2p}` times
the composite of the coarse gauge averages of the levels** (Core `def:operators`(iii),
`eq:block-average`): on the `𝔤`-valued `ℓ²` functions, for a logarithm with `log 1 = 0`, the real
compression of `Q'(1)` is `L^{-2p} P̃_{p-1}(1) ⋯ P̃_0(1)` read on the points of the layers
(`bptL2`): `Q' = Q'_p(1)` (`Qpseq_eq`) and `P̃_{p-1}(1) ⋯ P̃_0(1)` is the compression of
`L^{2p} Q'_p(1)` (`seqComp_levelGaugeAverage_one`), the transports of `M^i(1) = 1` being `1`. -/
theorem compressL2_Qpseq_one (hlog : log 1 = 0) :
    compressL2 hG ((SequenceOperators.Qpseq S inN log 1).restrictScalars ℝ) =
      ((S.L : ℝ) ^ (2 * p))⁻¹ •
        ((h.bptL2 hG).symm.toLinearEquiv.toLinearMap ∘ₗ
          seqComp (levelGaugeAverage hG (hS S) S.mT S.k inN log 1) p) := by
  rw [seqComp_levelGaugeAverage_one hG _ _ _ _ _ hlog, h.Qpseq_eq,
    compressL2_restrictScalars_funLeft_comp, ← L_eq, ← Nat.cast_pow, ← Nat.cast_pow,
    ← Complex.ofReal_natCast, compressL2_restrictScalars_ofReal_smul, LinearMap.comp_smul,
    smul_smul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.2 (pow_ne_zero _ S.Lpos.ne')), one_smul]

end Lattices.SeqDom.IsFull

end CoreLean
