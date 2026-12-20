import CoreLean.CriticalSequence
import CoreLean.RetainedUnitForm
import CoreLean.WilsonLoop.Core.LieCCompression
import CoreLean.WilsonLoop.Core.SequenceBondAverageOne

/-!
# The operators of a sequence at the trivial configuration preserve the `𝔤`-valued functions

At the trivial configuration `U = 1` the averages `Q'(1)`, `Q(1)`, the differences `D(1)`, `D^*(1)`
and the Hessian `Δ(1)` of a sequence (Core `def:operators`, `def:landau-operators`) act on the
values only through real coefficients: they commute with the pointwise real linear maps
(`Qpseq_one_map`, `Qseq_one_map`, `D0L_one_map`, `Ds1L_one_map`, `hessLin_one_map`).  So they
preserve the `𝔤`-valued functions (`GaugeGroup.preservesLie_of_comp_comm`), the `1`-forms being
read through the currying `Form1 N n = Fin 4 → Site n → M_N(ℂ) ≃ (Fin 4 × Site n → M_N(ℂ))`
(`LinearEquiv.curry`).

Their transposes for the real trace pairings commute with `π` (`π` is symmetric for the pairings,
`ConcretePairing.transpose_map_of_symm`) and with the conjugate transpose
(`ConcretePairing.transpose_star`), so they preserve `𝔤` too
(`GaugeGroup.LieSpace.preservesLie_of_piFun_star`: `𝔤` is the set of the Hermitian elements of
`𝔤^c`).  The operators of the old sequence on the torus, `Δ'_𝖺(1)`, `G'(1) = (Δ'_𝖺(1))⁻¹`,
`R(1)`, `Δ_𝖺(1)` and `G(1) = (Δ_𝖺(1))⁻¹`, are formed from these by sums, composites and compressed
inverses for `π`, under which the property is closed (`GaugeGroup.PreservesLie.cinv_piFun`,
`GaugeGroup.PreservesLie.rop`).  This is the hypothesis under which the compressed inverses are
the inverses of the real compressions (`GaugeGroup.LieSpace.compressL2_cinv_piFun`).

## Main statements

* `ConcretePairing.transpose_map_of_symm`: the transpose of a map intertwining two symmetric maps
  intertwines them.
* `SequenceOperators.preservesLie_Qpseq_one`, `SequenceOperators.preservesLie_QpseqStar_one`,
  `SequenceAverages.preservesLie_Qseq_one`, `SequenceAverages.preservesLie_QseqStar_one`: the
  averages `Q'(1)`, `Q(1)` and their transposes preserve `𝔤`.
* `SequenceOperators.preservesLie_D0L_one`, `SequenceOperators.preservesLie_Ds1L_one`,
  `SequenceOperators.preservesLie_hessLin_one`: so do the differences and the Hessian at a real
  spacing.
* `SequenceOperators.preservesLie_DeltaP_one`, `preservesLie_Gp_one`, `preservesLie_Rs_one`,
  `preservesLie_DeltaA_one`: so do the operators of the sequence on the torus at `U = 1`; so does
  `G(1)`, the compressed inverse of `Δ_𝖺(1)` for `π` through the currying
  (`SequenceOperators.cinv_piF1_univ`, `GaugeGroup.PreservesLie.cinv_piFun`).

## References

* Core `def:operators`, `def:landau-operators`.
-/

noncomputable section

namespace CoreLean

open Lattices SequenceIndex GaugeGroup ConcretePairing

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- The currying `Fin 4 × Site n → M_N(ℂ) ≃ Form1 N n` of the `1`-forms. -/
local notation "curryF" n => LinearEquiv.curry ℂ (Matrix (Fin N) (Fin N) ℂ) (Fin 4) (Site n)

/-! ### The transposes -/

namespace ConcretePairing

variable {E F : Type*} [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]
  [FiniteDimensional ℂ E] [FiniteDimensional ℂ F]

/-- **The transpose of a map intertwining two symmetric maps intertwines them**: if `P_E`, `P_F`
are symmetric for `B_E`, `B_F` and `T P_E = P_F T`, then `T^T P_F = P_E T^T`. -/
theorem transpose_map_of_symm {BE : LinearMap.BilinForm ℂ E} {BF : LinearMap.BilinForm ℂ F}
    (hE : BE.Nondegenerate) {PE : Module.End ℂ E} {PF : Module.End ℂ F}
    (hPE : ∀ x y, BE (PE x) y = BE x (PE y)) (hPF : ∀ x y, BF (PF x) y = BF x (PF y))
    {T : E →ₗ[ℂ] F} (hT : ∀ x, T (PE x) = PF (T x)) (μ : F) :
    transpose BE BF hE T (PF μ) = PE (transpose BE BF hE T μ) := by
  rw [← sub_eq_zero]
  refine hE.1 _ fun y ↦ ?_
  rw [map_sub, LinearMap.sub_apply, transpose_spec, hPF, ← hT, ← transpose_spec BE BF hE, hPE,
    sub_self]

end ConcretePairing

variable {G : GaugeGroup N} (hG : G.LieInput)

include hG in
/-- **The multiplication by real weights preserves the `𝔤`-valued functions.** -/
theorem preservesLie_mulW {ι : Type*} {v : ι → ℂ} (hv : ∀ i, star (v i) = v i) :
    PreservesLie G (mulW (N := N) v) :=
  preservesLie_of_comp_comm hG fun f A ↦ funext fun i ↦ by
    change v i • f (A i) = f (v i • A i)
    rw [← Complex.conj_eq_iff_re.1 (hv i), Complex.coe_smul, Complex.coe_smul, map_smul]

namespace SequenceOperators

variable (S : SeqDom) {inN : (Matrix (Fin N) (Fin N) ℂ)ˣ → Prop}
  {log : (Matrix (Fin N) (Fin N) ℂ)ˣ → Matrix (Fin N) (Fin N) ℂ}

/-! ### The averages and the differences -/

include hG in
/-- **`Q'(1)` preserves the `𝔤`-valued `0`-forms** (`Qpseq_one_map`). -/
theorem preservesLie_Qpseq_one (hlog : log 1 = 0) : PreservesLie G (Qpseq S inN log 1) :=
  preservesLie_of_comp_comm hG fun f l ↦ Qpseq_one_map S hlog f l

variable {n : ℕ}

include hG in
/-- **`D(1)` preserves the `𝔤`-valued forms** at a real spacing (`D0L_one_map`), the `1`-forms
read through the currying. -/
theorem preservesLie_D0L_one (a : ℝ) :
    PreservesLie G ((curryF n).symm.toLinearMap ∘ₗ D0L (N := N) (a : ℂ) 1) :=
  preservesLie_of_comp_comm hG fun f l ↦ by
    change Function.uncurry (D0L (a : ℂ) 1 fun x ↦ f (l x)) = _
    rw [D0L_one_map]
    rfl

include hG in
/-- **`D^*(1)` preserves the `𝔤`-valued forms** at a real spacing (`Ds1L_one_map`), the `1`-forms
read through the currying. -/
theorem preservesLie_Ds1L_one (a : ℝ) :
    PreservesLie G (Ds1L (N := N) (a : ℂ) 1 ∘ₗ (curryF n).toLinearMap) :=
  preservesLie_of_comp_comm hG fun f A ↦ by
    change Ds1L (a : ℂ) 1 (fun μ x ↦ f (A (μ, x))) = _
    rw [Ds1L_one_map]
    rfl

/-! ### The Hessian -/

/-- **The forward difference at `U = 1` commutes with the pointwise real linear maps** at a real
spacing. -/
theorem Dfw_one_map (a : ℝ) (f : Mat →ₗ[ℝ] Mat) (μ : Fin 4) (l : Form0 N n) (x : Site n) :
    Dfw (a : ℂ) (1 : Config N n) μ (fun x ↦ f (l x)) x = f (Dfw (a : ℂ) 1 μ l x) := by
  simp only [Dfw, Pi.one_apply, Ad_one, ← map_sub, ← Complex.ofReal_inv, Complex.coe_smul,
    map_smul]

/-- **The backward difference at `U = 1` commutes with the pointwise real linear maps** at a real
spacing. -/
theorem Dbw_one_map (a : ℝ) (f : Mat →ₗ[ℝ] Mat) (μ : Fin 4) (l : Form0 N n) (x : Site n) :
    Dbw (a : ℂ) (1 : Config N n) μ (fun x ↦ f (l x)) x = f (Dbw (a : ℂ) 1 μ l x) := by
  simp only [Dbw, Config.val, Pi.one_apply, Bool.false_eq_true, ↓reduceIte, _root_.inv_one,
    Ad_one, ← map_sub, ← Complex.ofReal_inv, Complex.coe_smul, map_smul]

/-- **The Hessian at `U = 1` commutes with the pointwise real linear maps** at a real spacing:
`Δ(1) = D^*(1)D(1)` on the `1`-forms (upstream's `RetainedUnit.hessLin_oneC`), the differences of
the `1`- and `2`-forms having real coefficients (`Dfw_one_map`, `Dbw_one_map`). -/
theorem hessLin_one_map [NeZero N] [NeZero n] (a : ℝ) (ha : (a : ℂ) ≠ 0)
    (f : Mat →ₗ[ℝ] Mat) (A : Form1 N n) :
    hessLin (a : ℂ) hG ha (1 : Config N n) (fun μ x ↦ f (A μ x)) =
      fun μ x ↦ f (hessLin (a : ℂ) hG ha 1 A μ x) := by
  have h1 : (1 : Config N n) = RelativeAverage.oneC := rfl
  rw [h1, RetainedUnit.hessLin_oneC hG ha, RetainedUnit.hessLin_oneC hG ha, ← h1]
  have hD1 : D1 (a : ℂ) 1 (fun μ x ↦ f (A μ x)) = fun μ ν x ↦ f (D1 (a : ℂ) 1 A μ ν x) := by
    funext μ ν x
    simp only [CoreLean.D1, Dfw_one_map, map_sub]
  funext μ x
  simp only [Ds2, hD1, Dbw_one_map, map_sum]
  refine Finset.sum_congr rfl fun ν _ ↦ ?_
  split_ifs
  · rfl
  · rw [map_zero]

/-- **`Δ(1)` preserves the `𝔤`-valued `1`-forms** at a real spacing (`hessLin_one_map`), read
through the currying. -/
theorem preservesLie_hessLin_one [NeZero N] [NeZero n] (a : ℝ) (ha : (a : ℂ) ≠ 0) :
    PreservesLie G ((curryF n).symm.conj (hessLin (a : ℂ) hG ha (1 : Config N n))) :=
  preservesLie_uncurry_of_comp_comm hG fun f A ↦ hessLin_one_map hG a ha f A

/-! ### The transposes of the averages -/

/-- **`Q'(1)^*` commutes with `π`**: `Q'(1)` does (`Qpseq_one_piF0`) and `π` is symmetric for the
pairings (`SequenceSymmetry.piF0_symm`, `CriticalSequence.piFun_symm`). -/
theorem QpseqStar_one_piFun [NeZero N] (hlog : log 1 = 0) (μ : BPt S → Mat) :
    QpseqStar S inN log 1 (piFun hG (BPt S) μ) =
      piFun hG (Site (SequenceAverages.N0 S)) (QpseqStar S inN log 1 μ) := by
  rw [← piF0_univ_eq_piFun]
  exact transpose_map_of_symm _ (SequenceSymmetry.piF0_symm hG Set.univ _)
    (CriticalSequence.piFun_symm hG _) (Qpseq_one_piF0 S hG hlog) μ

include hG in
/-- **`Q'(1)^*` preserves the `𝔤`-valued functions**: it commutes with `π` (`QpseqStar_one_piFun`)
and with the conjugate transpose (`QpseqStar_one_star`). -/
theorem preservesLie_QpseqStar_one [NeZero N] (hlog : log 1 = 0) :
    PreservesLie G (QpseqStar S inN log 1) :=
  LieSpace.preservesLie_of_piFun_star hG (QpseqStar_one_piFun hG S hlog)
    (QpseqStar_one_star S hlog)

/-! ### The operators of the `0`-forms -/

include hG in
/-- **`Q'^*𝖺Q'` at `U = 1` preserves the `𝔤`-valued `0`-forms**: the weights `𝖺_{j(y)} a_y^{-2}`
are real (`preservesLie_mulW`). -/
theorem preservesLie_constraintOp0_one [NeZero N] (hlog : log 1 = 0) (aa : ℝ) :
    PreservesLie G (constraintOp0 S inN log 1 aa) :=
  (preservesLie_QpseqStar_one hG S hlog).comp <|
    (preservesLie_mulW hG fun _ ↦ by simp).comp
      (preservesLie_Qpseq_one hG S hlog)

include hG in
/-- **`Δ'_𝖺(1) = D^*(1)D(1) + Q'^*𝖺Q'` preserves the `𝔤`-valued `0`-forms.** -/
theorem preservesLie_DeltaP_one [NeZero N] (hlog : log 1 = 0) (aa : ℝ) :
    PreservesLie G (DeltaP S inN log 1 aa) :=
  ((preservesLie_Ds1L_one hG _).comp (preservesLie_D0L_one hG _)).add hG
    (preservesLie_constraintOp0_one hG S hlog aa)

/-- **`G'(1) = (Δ'_𝖺(1))⁻¹` preserves the `𝔤`-valued `0`-forms** on the torus: on the torus the
compression is `π` (`piF0_univ_eq_piFun`), and the compressed inverse of a map preserving `𝔤`
does too (`PreservesLie.cinv_piFun`). -/
theorem preservesLie_Gp_one [NeZero N] (hlog : log 1 = 0) (aa : ℝ) :
    PreservesLie G (Gp S hG inN log 1 aa Set.univ) := by
  rw [Gp, piF0_univ_eq_piFun]
  exact (preservesLie_DeltaP_one hG S hlog aa).cinv_piFun hG

/-- **`R(1) = 1 - P(1)` preserves the `𝔤`-valued `0`-forms** on the torus
(`PreservesLie.rop`). -/
theorem preservesLie_Rs_one [NeZero N] (hlog : log 1 = 0) (aa : ℝ) :
    PreservesLie G (Rs S hG inN log 1 aa Set.univ) := by
  rw [Rs, piF0_univ_eq_piFun]
  exact (preservesLie_Gp_one hG S hlog aa).rop hG (preservesLie_Qpseq_one hG S hlog)
    (preservesLie_QpseqStar_one hG S hlog)

end SequenceOperators

namespace SequenceAverages

open SequenceOperators

variable (S : SeqDom) {inN : (Matrix (Fin N) (Fin N) ℂ)ˣ → Prop}
  {log : (Matrix (Fin N) (Fin N) ℂ)ˣ → Matrix (Fin N) (Fin N) ℂ}

include hG in
/-- **`Q(1)` preserves the `𝔤`-valued `1`-forms** (`Qseq_one_map`), read through the currying. -/
theorem preservesLie_Qseq_one (hlog : log 1 = 0) :
    PreservesLie G (Qseq S inN log 1 ∘ₗ (curryF (N0 S)).toLinearMap) :=
  preservesLie_of_comp_comm hG fun f A ↦ by
    change Qseq S inN log 1 (fun μ x ↦ f (A (μ, x))) = _
    rw [Qseq_one_map S hlog]
    rfl

/-- **`Q(1)^*` commutes with `π`**: `Q(1)` does (`Qseq_one_piF1`) and `π` is symmetric for the
pairings (`CriticalSequence.piF1_symm`, `CriticalSequence.piFun_symm`). -/
theorem QseqStar_one_piFun [NeZero N] (hlog : log 1 = 0) (μ : LBond S → Mat) :
    QseqStar S inN log 1 (piFun hG (LBond S) μ) =
      piF1 hG Set.univ (QseqStar S inN log 1 μ) :=
  transpose_map_of_symm _ (CriticalSequence.piF1_symm hG Set.univ _)
    (CriticalSequence.piFun_symm hG _) (Qseq_one_piF1 S hG hlog) μ

include hG in
/-- **`Q(1)^*` preserves the `𝔤`-valued functions**, read through the currying: it commutes with
`π` (`QseqStar_one_piFun`) and with the conjugate transpose (`QseqStar_one_star`). -/
theorem preservesLie_QseqStar_one [NeZero N] (hlog : log 1 = 0) :
    PreservesLie G ((curryF (N0 S)).symm.toLinearMap ∘ₗ QseqStar S inN log 1) :=
  LieSpace.preservesLie_of_piFun_star hG
    (fun μ ↦ by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, QseqStar_one_piFun hG S hlog,
        piF1_univ_eq_conj, LinearEquiv.conj_apply_apply, LinearEquiv.coe_coe,
        LinearEquiv.symm_apply_apply])
    (fun μ ↦ by
      rw [LinearMap.comp_apply, QseqStar_one_star S hlog]
      rfl)


include hG in
/-- **`Q^*𝖺Q` at `U = 1` preserves the `𝔤`-valued `1`-forms**, read through the currying: the
weights `𝖺 a_c^{-2}` are real (`preservesLie_mulW`). -/
theorem preservesLie_constraintOp_one [NeZero N] (hlog : log 1 = 0) (aa : ℝ) :
    PreservesLie G ((curryF (N0 S)).symm.conj (constraintOp S inN log 1 (aa : ℂ))) :=
  (preservesLie_QseqStar_one hG S hlog).comp <|
    (preservesLie_mulW hG fun _ ↦ by simp).comp
      (preservesLie_Qseq_one hG S hlog)

end SequenceAverages

namespace SequenceOperators

open SequenceAverages

variable (S : SeqDom) {inN : (Matrix (Fin N) (Fin N) ℂ)ˣ → Prop}
  {log : (Matrix (Fin N) (Fin N) ℂ)ˣ → Matrix (Fin N) (Fin N) ℂ}

/-! ### The operators of the `1`-forms -/

/-- **`Δ_𝖺(1) = Δ(1) + D(1)R(1)D^*(1) + Q^*𝖺Q` preserves the `𝔤`-valued `1`-forms** on the torus,
read through the currying. -/
theorem preservesLie_DeltaA_one [NeZero N] (hlog : log 1 = 0) (aa : ℝ)
    (ha : ((SequenceAverages.a0 S : ℝ) : ℂ) ≠ 0) :
    PreservesLie G
      ((curryF (SequenceAverages.N0 S)).symm.conj (DeltaA S hG inN log 1 aa Set.univ ha)) := by
  rw [DeltaA, map_add, map_add]
  exact ((preservesLie_hessLin_one hG _ ha).add hG ((preservesLie_D0L_one hG _).comp
    ((preservesLie_Rs_one hG S hlog aa).comp (preservesLie_Ds1L_one hG _)))).add hG
    (preservesLie_constraintOp_one hG S hlog aa)

end SequenceOperators

end CoreLean
