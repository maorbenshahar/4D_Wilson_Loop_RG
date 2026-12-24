module

public import CoreLean.WilsonLoop.Core.FullSeqAverageOne
public import CoreLean.WilsonLoop.Core.LevelOperatorsSpacing
public import CoreLean.WilsonLoop.ForMathlib.Analysis.InnerProductSpace.Adjoint
public import CoreLean.WilsonLoop.ForMathlib.Analysis.InnerProductSpace.AverageInverseSq
public import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.RingInverseSmulConj

/-!
# The operators of a full sequence at `U = 1` in terms of the operators of the levels

The operators `Δ'_𝖺`, `G' = (Δ'_𝖺)⁻¹`, `R` and `Δ_𝖺` of a sequence of domains (Core
`def:operators`(ii)–(iv)) at the trivial configuration and on the torus (the Dirichlet domain the
whole lattice) preserve the `𝔤`-valued forms (`Core/SequenceOperatorsOneLie.lean`), so their real
compressions to the `𝔤`-valued `ℓ²` forms are the same composites of the real compressions of
their pieces, the compressed inverses becoming inverses
(`GaugeGroup.LieSpace.compressL2_Rop_piFun`):

* `Δ'_𝖺(1) = a₀⁻² DᵀD + (Q'^*𝖺Q')_ℝ` and `G'(1) = Δ'_𝖺(1)⁻¹`, with `D = D_1` the covariant
  derivative at the spacing `1` (`covariantDerivative`): `D^*_1 D_1` at the spacing `a₀` is
  `a₀⁻² DᵀD` (`compressL2_Ds1L_comp_D0L`);
* `R(1) = 1 - G'Q'^*(Q'G'²Q'^*)⁻¹Q'G'` of the real compressions;
* `Δ_𝖺(1) = a₀⁻² 𝐇(1) + a₀⁻² D R(1) Dᵀ + (Q^*𝖺Q)_ℝ`, with the Hessian `𝐇` at the spacing `1`
  (`levelHessian`).

On a full sequence of the order `p` (`Lattices.SeqDom.IsFull`, the old sequence of the step `p` on
the torus) the averages are those of the levels, `Q(1) = L^{-2p} Q̃` and `Q'(1) = L^{-2p} P̃` with
the composites `Q̃ = Q̃_{p-1}(1) ⋯ Q̃_0(1)` and `P̃ = P̃_{p-1}(1) ⋯ P̃_0(1)`, and their transposes
are `(a_p / a_0)⁴` times their adjoints (`Core/FullSeqAverageOne.lean`).  Since `a_p / a_0 = L^p`,
the constraint operators are `Q'^*𝖺Q' = 𝖺_p a_p⁻² P̃ᵀP̃` and `Q^*𝖺Q = 𝖺 a_p⁻² Q̃ᵀQ̃`, and the
scalars cancel in `R`: `R(1) = 1 - G'P̃ᵀ(P̃G'²P̃ᵀ)⁻¹P̃G'`.  So all these operators are composites of
the operators of the levels at `U = 1` (`D`, `𝐇`, `P̃`, `Q̃`), of their adjoints and of inverses.

## Main statements

* `SequenceOperators.compressL2_DeltaP_one`, `SequenceOperators.compressL2_Gp_one`,
  `SequenceOperators.compressL2_Rs_one`, `SequenceOperators.compressL2_DeltaA_one`: the real
  compressions of `Δ'_𝖺(1)`, `G'(1)`, `R(1)`, `Δ_𝖺(1)` on the torus, for every sequence.
* `Lattices.SeqDom.IsFull.compressL2_constraintOp0_one`,
  `Lattices.SeqDom.IsFull.compressL2_constraintOp_one`: **`Q'^*𝖺Q' = 𝖺_p a_p⁻² P̃ᵀP̃` and
  `Q^*𝖺Q = 𝖺 a_p⁻² Q̃ᵀQ̃`** on a full sequence.
* `Lattices.SeqDom.IsFull.compressL2_DeltaP_one_eq_levels`:
  **`Δ'_𝖺(1) = a₀⁻² DᵀD + 𝖺_p a_p⁻² P̃ᵀP̃`**.
* `Lattices.SeqDom.IsFull.compressL2_Rs_one_eq_levels`: **`R(1) = 1 - G'P̃ᵀ(P̃G'²P̃ᵀ)⁻¹P̃G'`**.
* `Lattices.SeqDom.IsFull.compressL2_DeltaA_one_eq_levels`:
  **`Δ_𝖺(1) = a₀⁻² 𝐇(1) + a₀⁻² D R(1) Dᵀ + 𝖺 a_p⁻² Q̃ᵀQ̃`**.
* `Lattices.SeqDom.IsFull.compressL2_QseqStar_one_eq_smul_adjoint_comp`,
  `Lattices.SeqDom.IsFull.compressL2_QpseqStar_one_eq_smul_adjoint_comp`: **`Q(1)^* = L^{2p} Q̃ᵀ`
  and `Q'(1)^* = L^{2p} P̃ᵀ`** on a full sequence of the order `p`.
* `GaugeGroup.LieSpace.compressL2_comp_mulW_const_comp`: the real compression of `T' ∘ c ∘ T` for
  a constant real weight `c`.
* `SequenceAverages.sp_div_a0`: `a_p / a_0 = L^p`.
* `CompressedInverse.Mop_ringInverse_adjoint`: upstream's `Q'G'²Q'^*` is
  `LinearMap.averageInverseSq`.

## References

* Core `def:operators`(i)–(iv), `def:differences`, `def:hessian`, `def:landau-operators`(ii);
  Supplement `S-sec:symbols` ("The operators", "Symbols").
-/

@[expose] public section

noncomputable section

namespace CoreLean

open Lattices SequenceIndex SequenceAverages SequenceOperators CompressedInverse GaugeGroup
  GaugeGroup.LieSpace WilsonLoop MultiscaleAverages

variable {N : ℕ}

/-- The currying `Fin 4 × Site n → M_N(ℂ) ≃ Form1 N n` of the `1`-forms. -/
local notation "curryF" n => LinearEquiv.curry ℂ (Matrix (Fin N) (Fin N) ℂ) (Fin 4) (Site n)

/-- **Upstream's `Q'G'²Q'^*` is the average of the squared inverse** (Core `def:operators`(iii)):
`CompressedInverse.Mop` at `G' = T⁻¹` and the adjoint `Q'^* = Q^*` is
`LinearMap.averageInverseSq T Q`. -/
theorem CompressedInverse.Mop_ringInverse_adjoint {V W : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] [NormedAddCommGroup W]
    [InnerProductSpace ℂ W] [FiniteDimensional ℂ W] (T : Module.End ℂ V) (Q : V →ₗ[ℂ] W) :
    Mop (Ring.inverse T) Q Q.adjoint = T.averageInverseSq Q :=
  rfl

namespace SequenceOperators

variable [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (S : SeqDom)
  {inN : (Matrix (Fin N) (Fin N) ℂ)ˣ → Prop}
  {log : (Matrix (Fin N) (Fin N) ℂ)ˣ → Matrix (Fin N) (Fin N) ℂ}

omit [NeZero N] in
/-- **`Δ'_𝖺(1) = a₀⁻² DᵀD + (Q'^*𝖺Q')_ℝ`** on the `𝔤`-valued `0`-forms (Core `def:operators`(ii)):
the Laplacian `D^*_1 D_1` at the spacing `a₀` is `a₀⁻²` times `DᵀD` at the spacing `1`
(`compressL2_Ds1L_comp_D0L`). -/
theorem compressL2_DeltaP_one (aa : ℝ) :
    compressL2 hG ((DeltaP S inN log 1 aa).restrictScalars ℝ) =
      (a0 S ^ 2)⁻¹ • ((covariantDerivative hG 1 (1 : Config N (SequenceAverages.N0 S))).adjoint ∘ₗ
          covariantDerivative hG 1 (1 : Config N (SequenceAverages.N0 S))) +
        compressL2 hG ((constraintOp0 S inN log 1 aa).restrictScalars ℝ) := by
  rw [DeltaP, LinearMap.restrictScalars_add, compressL2_add,
    compressL2_Ds1L_comp_D0L hG (U := (1 : Config N (SequenceAverages.N0 S)))
      fun _ _ ↦ G.carrier.one_mem]

/-- **`G'(1) = Δ'_𝖺(1)⁻¹`** on the `𝔤`-valued `0`-forms (Core `def:operators`(ii)), on the torus:
the compressed inverse of a map preserving `𝔤` is the inverse of its real compression
(`compressL2_cinv_piFun`). -/
theorem compressL2_Gp_one (hlog : log 1 = 0) (aa : ℝ) :
    compressL2 hG ((Gp S hG inN log 1 aa Set.univ).restrictScalars ℝ) =
      Ring.inverse (compressL2 hG ((DeltaP S inN log 1 aa).restrictScalars ℝ)) := by
  rw [Gp, piF0_univ_eq_piFun, compressL2_cinv_piFun hG (preservesLie_DeltaP_one hG S hlog aa)]

/-- **`R(1) = 1 - G'Q'^*(Q'G'²Q'^*)⁻¹Q'G'`** of the real compressions on the `𝔤`-valued
`0`-forms (Core `def:operators`(iii)), on the torus, with `G' = Δ'_𝖺(1)⁻¹`
(`compressL2_Rop_piFun`). -/
theorem compressL2_Rs_one (hlog : log 1 = 0) (aa : ℝ) :
    compressL2 hG ((Rs S hG inN log 1 aa Set.univ).restrictScalars ℝ) =
      LinearMap.id - Ring.inverse (compressL2 hG ((DeltaP S inN log 1 aa).restrictScalars ℝ)) ∘ₗ
        compressL2 hG ((QpseqStar S inN log 1).restrictScalars ℝ) ∘ₗ
        Ring.inverse (compressL2 hG ((Qpseq S inN log 1).restrictScalars ℝ) ∘ₗ
          Ring.inverse (compressL2 hG ((DeltaP S inN log 1 aa).restrictScalars ℝ)) ∘ₗ
          Ring.inverse (compressL2 hG ((DeltaP S inN log 1 aa).restrictScalars ℝ)) ∘ₗ
          compressL2 hG ((QpseqStar S inN log 1).restrictScalars ℝ)) ∘ₗ
        compressL2 hG ((Qpseq S inN log 1).restrictScalars ℝ) ∘ₗ
          Ring.inverse (compressL2 hG ((DeltaP S inN log 1 aa).restrictScalars ℝ)) := by
  rw [Rs, Gp, piF0_univ_eq_piFun, compressL2_Rop_piFun hG (preservesLie_DeltaP_one hG S hlog aa)
    (preservesLie_Qpseq_one hG S hlog) (preservesLie_QpseqStar_one hG S hlog)]

/-- **`Δ_𝖺(1) = a₀⁻² 𝐇(1) + a₀⁻² D R(1) Dᵀ + (Q^*𝖺Q)_ℝ`** on the `𝔤`-valued `1`-forms (Core
`def:operators`(iv)), on the torus, the `1`-forms read through the currying: the Hessian at the
spacing `a₀` is `a₀⁻²` times `𝐇` at the spacing `1` (`compressForm1L2_hessLin_ofReal`), and
`D_1`, `D^*_1` at the spacing `a₀` are `a₀⁻¹ D`, `a₀⁻¹ Dᵀ`
(`covariantDerivative_ofReal_eq_inv_smul`, `covariantDivergence_ofReal_eq_inv_smul`); `R(1)` and
`D^*_1` preserve `𝔤` (`preservesLie_Rs_one`, `preservesLie_Ds1L_one`). -/
theorem compressL2_DeltaA_one (hlog : log 1 = 0) (aa : ℝ) (ha : ((a0 S : ℝ) : ℂ) ≠ 0) :
    compressL2 hG (((curryF (SequenceAverages.N0 S)).symm.conj
        (DeltaA S hG inN log 1 aa Set.univ ha)).restrictScalars ℝ) =
      (a0 S ^ 2)⁻¹ • levelHessian hG (1 : Config N (SequenceAverages.N0 S)) +
        (a0 S ^ 2)⁻¹ • (covariantDerivative hG 1 (1 : Config N (SequenceAverages.N0 S)) ∘ₗ
          compressL2 hG ((Rs S hG inN log 1 aa Set.univ).restrictScalars ℝ) ∘ₗ
          (covariantDerivative hG 1 (1 : Config N (SequenceAverages.N0 S))).adjoint) +
        compressL2 hG (((curryF (SequenceAverages.N0 S)).symm.conj
          (constraintOp S inN log 1 (aa : ℂ))).restrictScalars ℝ) := by
  have hDs := preservesLie_Ds1L_one hG (n := SequenceAverages.N0 S) (a0 S)
  have hRDs : PreservesLie G (Rs S hG inN log 1 aa Set.univ ∘ₗ
      Ds1L ((a0 S : ℝ) : ℂ) 1 ∘ₗ (curryF (SequenceAverages.N0 S)).toLinearMap) :=
    (preservesLie_Rs_one hG S hlog aa).comp hDs
  have hD : compressL2 hG (((curryF (SequenceAverages.N0 S)).symm.toLinearMap ∘ₗ
      D0L ((a0 S : ℝ) : ℂ) (1 : Config N (SequenceAverages.N0 S))).restrictScalars ℝ) =
      covariantDerivative hG ((a0 S : ℝ) : ℂ) 1 := rfl
  have hDs' : compressL2 hG ((Ds1L ((a0 S : ℝ) : ℂ) (1 : Config N (SequenceAverages.N0 S)) ∘ₗ
      (curryF (SequenceAverages.N0 S)).toLinearMap).restrictScalars ℝ) =
      covariantDivergence hG 1 ((a0 S : ℝ) : ℂ) := rfl
  have hH : compressL2 hG (((curryF (SequenceAverages.N0 S)).symm.conj
      (hessLin ((a0 S : ℝ) : ℂ) hG ha (1 : Config N (SequenceAverages.N0 S)))).restrictScalars ℝ) =
      compressForm1L2 hG ((hessLin ((a0 S : ℝ) : ℂ) hG ha 1).restrictScalars ℝ) := rfl
  have hDRD : (curryF (SequenceAverages.N0 S)).symm.conj (D0L ((a0 S : ℝ) : ℂ) 1 ∘ₗ
      Rs S hG inN log 1 aa Set.univ ∘ₗ Ds1L ((a0 S : ℝ) : ℂ) 1) =
      ((curryF (SequenceAverages.N0 S)).symm.toLinearMap ∘ₗ D0L ((a0 S : ℝ) : ℂ) 1) ∘ₗ
        Rs S hG inN log 1 aa Set.univ ∘ₗ Ds1L ((a0 S : ℝ) : ℂ) 1 ∘ₗ
        (curryF (SequenceAverages.N0 S)).toLinearMap := by
    rw [LinearEquiv.conj_apply]
    rfl
  rw [DeltaA, map_add, map_add, LinearMap.restrictScalars_add, LinearMap.restrictScalars_add,
    compressL2_add, compressL2_add, hH, compressForm1L2_hessLin_ofReal, hDRD,
    compressL2_restrictScalars_comp hG _ hRDs, compressL2_restrictScalars_comp hG _ hDs, hD, hDs',
    covariantDerivative_ofReal_eq_inv_smul, covariantDivergence_ofReal_eq_inv_smul,
    LinearMap.smul_comp, LinearMap.comp_smul, LinearMap.comp_smul, smul_smul, ← mul_inv, ← sq]

end SequenceOperators

namespace GaugeGroup.LieSpace

variable {G : GaugeGroup N} (hG : G.LieInput)

/-- **The real compression of `T' ∘ c ∘ T` for a constant real weight `c`** (the constraint
operators of Core `def:operators`(i) on a sequence whose layers have one scale): `c` times the
composite of the real compressions, if `T` preserves `𝔤`. -/
theorem compressL2_comp_mulW_const_comp {ι κ : Type*}
    {T : (ι → Matrix (Fin N) (Fin N) ℂ) →ₗ[ℂ] (κ → Matrix (Fin N) (Fin N) ℂ)}
    (T' : (κ → Matrix (Fin N) (Fin N) ℂ) →ₗ[ℂ] (ι → Matrix (Fin N) (Fin N) ℂ))
    (hT : PreservesLie G T) (c : ℝ) :
    compressL2 hG ((T' ∘ₗ ConcretePairing.mulW (fun _ : κ ↦ (c : ℂ)) ∘ₗ T).restrictScalars ℝ) =
      c • (compressL2 hG (T'.restrictScalars ℝ) ∘ₗ compressL2 hG (T.restrictScalars ℝ)) := by
  have e : T' ∘ₗ ConcretePairing.mulW (fun _ : κ ↦ (c : ℂ)) ∘ₗ T = (c : ℂ) • (T' ∘ₗ T) :=
    LinearMap.ext fun A ↦ by
      change T' ((c : ℂ) • T A) = _
      rw [map_smul]
      rfl
  rw [e, compressL2_restrictScalars_ofReal_smul, compressL2_restrictScalars_comp hG _ hT]

end GaugeGroup.LieSpace

namespace SequenceAverages

/-- **`a_p / a_0 = L^p`**: the spacing of `T^{(p)}` in the units of the fine lattice. -/
theorem sp_div_a0 (S : SeqDom) (p : ℕ) : sp S.L S.k p / a0 S = (S.L : ℝ) ^ p := by
  rw [show sp S.L S.k p = (S.L : ℝ) ^ p * a0 S by simp [sp, a0], mul_div_assoc,
    div_self (a0_pos S).ne', mul_one]

/-- **The powers of the side `L` of the blocks do not vanish.** -/
theorem L_pow_ne_zero (S : SeqDom) (n : ℕ) : (S.L : ℝ) ^ n ≠ 0 :=
  pow_ne_zero _ (Nat.cast_ne_zero.2 S.Lpos.ne')

end SequenceAverages

namespace Lattices.SeqDom.IsFull

variable [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) {S : SeqDom} {p : ℕ} (h : S.IsFull p)
  {inN : (Matrix (Fin N) (Fin N) ℂ)ˣ → Prop}
  {log : (Matrix (Fin N) (Fin N) ℂ)ˣ → Matrix (Fin N) (Fin N) ℂ}

include h

omit h in
/-- The scalar of the transposes of the averages: `(a_p / a_0)⁴ L^{-2p} = L^{2p}`. -/
private theorem sp_div_a0_pow_mul : (sp S.L S.k p / a0 S) ^ 4 * ((S.L : ℝ) ^ (2 * p))⁻¹ =
    (S.L : ℝ) ^ (2 * p) := by
  have hL : (S.L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 S.Lpos.ne'
  rw [sp_div_a0 S p]
  field_simp
  ring

/-- **`Q(1)^* = L^{2p} Q̃ᵀ`** on a full sequence of the order `p` (Core `def:landau-operators`(ii)),
read on the bonds of the layers (`lbondL2`), with the composite `Q̃ = Q̃_{p-1}(1) ⋯ Q̃_0(1)` of
the steps of the levels: `Q(1)^* = (a_p / a_0)⁴ Q(1)ᵀ` and `Q(1) = L^{-2p} Q̃`
(`compressL2_QseqStar_one`, `compressL2_Qseq_one`), with `a_p / a_0 = L^p`. -/
theorem compressL2_QseqStar_one_eq_smul_adjoint_comp (hlog : log 1 = 0) :
    compressL2 hG (((curryF (SequenceAverages.N0 S)).symm.toLinearMap ∘ₗ
        QseqStar S inN log 1).restrictScalars ℝ) =
      ((S.L : ℝ) ^ (2 * p)) • ((seqComp (levelStep hG (hS S) S.mT S.k inN log 1) p).adjoint ∘ₗ
        (h.lbondL2 hG).toLinearEquiv.toLinearMap) := by
  rw [h.compressL2_QseqStar_one hG hlog, h.compressL2_Qseq_one hG hlog,
    LinearIsometryEquiv.adjoint_smul_comp, smul_smul, sp_div_a0_pow_mul]
  rfl

/-- **`Q'(1)^* = L^{2p} P̃ᵀ`** on a full sequence of the order `p` (Core `def:operators`(iii)),
read on the points of the layers (`bptL2`), with the composite `P̃ = P̃_{p-1}(1) ⋯ P̃_0(1)` of
the coarse gauge averages of the levels: `Q'(1)^* = (a_p / a_0)⁴ Q'(1)ᵀ` and `Q'(1) = L^{-2p} P̃`
(`compressL2_QpseqStar_one`, `compressL2_Qpseq_one`), with `a_p / a_0 = L^p`. -/
theorem compressL2_QpseqStar_one_eq_smul_adjoint_comp (hlog : log 1 = 0) :
    compressL2 hG ((QpseqStar S inN log 1).restrictScalars ℝ) =
      ((S.L : ℝ) ^ (2 * p)) •
        ((seqComp (levelGaugeAverage hG (hS S) S.mT S.k inN log 1) p).adjoint ∘ₗ
          (h.bptL2 hG).toLinearEquiv.toLinearMap) := by
  rw [h.compressL2_QpseqStar_one hG hlog, h.compressL2_Qpseq_one hG hlog,
    LinearIsometryEquiv.adjoint_smul_comp, smul_smul, sp_div_a0_pow_mul]
  rfl

omit [NeZero N] in
/-- The weights of `Q'^*𝖺Q'` on a full sequence are the constant `𝖺_p a_p⁻²`. -/
private theorem constraintOp0_weight_eq (aa : ℝ) :
    (fun y : BPt S ↦ ((aseq aa S.L y.1.1 : ℝ) : ℂ) * (((y.ay : ℝ) : ℂ) ^ 2)⁻¹) =
      fun _ ↦ ((aseq aa S.L p / sp S.L S.k p ^ 2 : ℝ) : ℂ) := by
  funext y
  rw [h.bpt_scale y, h.ay_eq y]
  push_cast
  rfl

omit [NeZero N] in
/-- The weights of `Q^*𝖺Q` on a full sequence are the constant `𝖺 a_p⁻²`. -/
private theorem constraintOp_weight_eq (aa : ℝ) :
    (fun c : LBond S ↦ (aa : ℂ) * (((c.ac : ℝ) : ℂ) ^ 2)⁻¹) =
      fun _ ↦ ((aa / sp S.L S.k p ^ 2 : ℝ) : ℂ) := by
  funext c
  rw [h.ac_eq c]
  push_cast
  rfl

/-- **`Q'^*𝖺Q' = 𝖺_p a_p⁻² P̃ᵀP̃`** at `U = 1` on a full sequence of the order `p` (Core
`def:operators`(i), the second constraint form), with the composite
`P̃ = P̃_{p-1}(1) ⋯ P̃_0(1)` of the coarse gauge averages of the levels: the weights are constant,
`Q'(1) = L^{-2p} P̃` and `Q'(1)^* = L^{2p} P̃ᵀ` read on the points of the layers
(`compressL2_Qpseq_one`, `compressL2_QpseqStar_one_eq_smul_adjoint_comp`). -/
theorem compressL2_constraintOp0_one (hlog : log 1 = 0) (aa : ℝ) :
    compressL2 hG ((constraintOp0 S inN log 1 aa).restrictScalars ℝ) =
      (aseq aa S.L p / sp S.L S.k p ^ 2) •
        ((seqComp (levelGaugeAverage hG (hS S) S.mT S.k inN log 1) p).adjoint ∘ₗ
          seqComp (levelGaugeAverage hG (hS S) S.mT S.k inN log 1) p) := by
  rw [constraintOp0, h.constraintOp0_weight_eq,
    compressL2_comp_mulW_const_comp hG _ (preservesLie_Qpseq_one hG S hlog),
    h.compressL2_QpseqStar_one_eq_smul_adjoint_comp hG hlog, h.compressL2_Qpseq_one hG hlog,
    LinearIsometryEquiv.toLinearEquiv_symm, LinearMap.smul_adjoint_comp_comp_smul_symm_comp,
    mul_inv_cancel₀ (L_pow_ne_zero S _), one_smul]

/-- **`Q^*𝖺Q = 𝖺 a_p⁻² Q̃ᵀQ̃`** at `U = 1` on a full sequence of the order `p` (Core
`def:operators`(i), the first constraint form), the `1`-forms read through the currying, with the
composite `Q̃ = Q̃_{p-1}(1) ⋯ Q̃_0(1)` of the steps of the levels: the weights are constant,
`Q(1) = L^{-2p} Q̃` and `Q(1)^* = L^{2p} Q̃ᵀ` read on the bonds of the layers
(`compressL2_Qseq_one`, `compressL2_QseqStar_one_eq_smul_adjoint_comp`). -/
theorem compressL2_constraintOp_one (hlog : log 1 = 0) (aa : ℝ) :
    compressL2 hG (((curryF (SequenceAverages.N0 S)).symm.conj
        (constraintOp S inN log 1 (aa : ℂ))).restrictScalars ℝ) =
      (aa / sp S.L S.k p ^ 2) •
        ((seqComp (levelStep hG (hS S) S.mT S.k inN log 1) p).adjoint ∘ₗ
          seqComp (levelStep hG (hS S) S.mT S.k inN log 1) p) := by
  have e : (curryF (SequenceAverages.N0 S)).symm.conj (constraintOp S inN log 1 (aa : ℂ)) =
      ((curryF (SequenceAverages.N0 S)).symm.toLinearMap ∘ₗ QseqStar S inN log 1) ∘ₗ
        ConcretePairing.mulW (fun _ : LBond S ↦ ((aa / sp S.L S.k p ^ 2 : ℝ) : ℂ)) ∘ₗ
          (Qseq S inN log 1 ∘ₗ (curryF (SequenceAverages.N0 S)).toLinearMap) := by
    rw [LinearEquiv.conj_apply, constraintOp, h.constraintOp_weight_eq]
    rfl
  rw [e, compressL2_comp_mulW_const_comp hG _ (SequenceAverages.preservesLie_Qseq_one hG S hlog),
    h.compressL2_QseqStar_one_eq_smul_adjoint_comp hG hlog, h.compressL2_Qseq_one hG hlog,
    LinearIsometryEquiv.toLinearEquiv_symm, LinearMap.smul_adjoint_comp_comp_smul_symm_comp,
    mul_inv_cancel₀ (L_pow_ne_zero S _), one_smul]

/-- **`Δ'_𝖺(1) = a₀⁻² DᵀD + 𝖺_p a_p⁻² P̃ᵀP̃`** on a full sequence of the order `p` (Core
`def:operators`(ii); `SequenceOperators.compressL2_DeltaP_one`, `compressL2_constraintOp0_one`),
with `D = D_1` the covariant derivative at the spacing `1` and `P̃ = P̃_{p-1}(1) ⋯ P̃_0(1)`. -/
theorem compressL2_DeltaP_one_eq_levels (hlog : log 1 = 0) (aa : ℝ) :
    compressL2 hG ((DeltaP S inN log 1 aa).restrictScalars ℝ) =
      (a0 S ^ 2)⁻¹ • ((covariantDerivative hG 1 (1 : Config N (SequenceAverages.N0 S))).adjoint ∘ₗ
          covariantDerivative hG 1 (1 : Config N (SequenceAverages.N0 S))) +
        (aseq aa S.L p / sp S.L S.k p ^ 2) •
          ((seqComp (levelGaugeAverage hG (hS S) S.mT S.k inN log 1) p).adjoint ∘ₗ
            seqComp (levelGaugeAverage hG (hS S) S.mT S.k inN log 1) p) := by
  rw [SequenceOperators.compressL2_DeltaP_one, h.compressL2_constraintOp0_one hG hlog]

/-- **`R(1) = 1 - G'P̃ᵀ(P̃G'²P̃ᵀ)⁻¹P̃G'`** on a full sequence of the order `p` (Core
`def:operators`(iii): `R` is the orthogonal projection onto `Δ(ker Q')`), with
`G' = Δ'_𝖺(1)⁻¹` (`compressL2_DeltaP_one_eq_levels`) and `P̃ = P̃_{p-1}(1) ⋯ P̃_0(1)`: in
`SequenceOperators.compressL2_Rs_one`, `Q'(1) = L^{-2p} P̃` read on the points of the layers and
`Q'(1)^* = (a_p / a_0)⁴ Q'(1)ᵀ` (`compressL2_Qpseq_one`, `compressL2_QpseqStar_one`), and the
isometry and the scalars cancel (`LinearMap.comp_smul_comp_ringInverse_comp_smul_comp`). -/
theorem compressL2_Rs_one_eq_levels (hlog : log 1 = 0) (aa : ℝ) :
    compressL2 hG ((Rs S hG inN log 1 aa Set.univ).restrictScalars ℝ) =
      LinearMap.id - Ring.inverse (compressL2 hG ((DeltaP S inN log 1 aa).restrictScalars ℝ)) ∘ₗ
        (seqComp (levelGaugeAverage hG (hS S) S.mT S.k inN log 1) p).adjoint ∘ₗ
        Ring.inverse (LinearMap.averageInverseSq
          (compressL2 hG ((DeltaP S inN log 1 aa).restrictScalars ℝ))
          (seqComp (levelGaugeAverage hG (hS S) S.mT S.k inN log 1) p)) ∘ₗ
        seqComp (levelGaugeAverage hG (hS S) S.mT S.k inN log 1) p ∘ₗ
          Ring.inverse (compressL2 hG ((DeltaP S inN log 1 aa).restrictScalars ℝ)) := by
  have hL := L_pow_ne_zero S (2 * p)
  rw [SequenceOperators.compressL2_Rs_one hG S hlog aa,
    h.compressL2_QpseqStar_one_eq_smul_adjoint_comp hG hlog, h.compressL2_Qpseq_one hG hlog]
  exact congrArg (LinearMap.id - ·) (LinearMap.comp_smul_comp_ringInverse_comp_smul_comp _ _ _
    (h.bptL2 hG).symm.toLinearEquiv hL (inv_ne_zero hL))

/-- **`Δ_𝖺(1) = a₀⁻² 𝐇(1) + a₀⁻² D R(1) Dᵀ + 𝖺 a_p⁻² Q̃ᵀQ̃`** on a full sequence of the order `p`
(Core `def:operators`(iv); `SequenceOperators.compressL2_DeltaA_one`,
`compressL2_constraintOp_one`), the `1`-forms read through the currying, with `𝐇` the Hessian and
`D` the covariant derivative at the spacing `1`, `R(1)` as in `compressL2_Rs_one_eq_levels`, and
`Q̃ = Q̃_{p-1}(1) ⋯ Q̃_0(1)`. -/
theorem compressL2_DeltaA_one_eq_levels (hlog : log 1 = 0) (aa : ℝ) (ha : ((a0 S : ℝ) : ℂ) ≠ 0) :
    compressL2 hG (((curryF (SequenceAverages.N0 S)).symm.conj
        (DeltaA S hG inN log 1 aa Set.univ ha)).restrictScalars ℝ) =
      (a0 S ^ 2)⁻¹ • levelHessian hG (1 : Config N (SequenceAverages.N0 S)) +
        (a0 S ^ 2)⁻¹ • (covariantDerivative hG 1 (1 : Config N (SequenceAverages.N0 S)) ∘ₗ
          compressL2 hG ((Rs S hG inN log 1 aa Set.univ).restrictScalars ℝ) ∘ₗ
          (covariantDerivative hG 1 (1 : Config N (SequenceAverages.N0 S))).adjoint) +
        (aa / sp S.L S.k p ^ 2) •
          ((seqComp (levelStep hG (hS S) S.mT S.k inN log 1) p).adjoint ∘ₗ
            seqComp (levelStep hG (hS S) S.mT S.k inN log 1) p) := by
  rw [SequenceOperators.compressL2_DeltaA_one hG S hlog aa ha,
    h.compressL2_constraintOp_one hG hlog]

end Lattices.SeqDom.IsFull

end CoreLean
