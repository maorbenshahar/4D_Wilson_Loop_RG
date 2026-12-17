import CoreLean.WilsonLoop.Core.SequenceOperatorsStar

/-!
# The block operator `Q'G'²Q'^*` of a sequence at the trivial configuration

At the trivial configuration the operators of a sequence (Core `def:operators`) commute with the
pointwise conjugate transpose (`SequenceOperatorsStar`), and so do their transposes for the real
trace pairings (`ConcretePairing.transpose_star`) and the compressed inverse
`G'(1) = (Δ'_𝖺(1))^{-1}` (`CompressedInverse.cinv_commutes`).  The pairing of `Q'G'(1)²Q'^*`
on `(μ^*, μ)` is then `⟨(G'Q'^*μ)^*, G'Q'^*μ⟩ ≥ 0`, which vanishes only when `G'Q'^*μ = 0`, that
is when `πQ'^*μ = 0`.  As `Q'(1)` commutes with `π` and is onto (`surjective_Qpseq_one`, the
blocks of the points of `𝐁` being disjoint), this forces `μ = 0` for `μ` with values in `𝔤^c`, so
that the compressed `Q'G'(1)²Q'^*` is invertible (Core `def:operators`(iii)).

## Main statements

* `CoreLean.SequenceOperators.Qpseq_one_piF0`: `Q'(1)π = πQ'(1)`.
* `CoreLean.SequenceOperators.QpseqStar_one_star`, `DeltaP_one_star`, `Gp_one_star`: `Q'(1)^*`,
  `Δ'_𝖺(1)` and `G'(1)` commute with the conjugate transpose.
* `CoreLean.SequenceOperators.surjective_Qpseq_one`: `Q'(1)` is onto (**sorried**).
* `CoreLean.SequenceOperators.eq_zero_of_pairB_star_Mop_one`: `Q'G'(1)²Q'^*` is definite on the
  functions with values in `𝔤^c`.

## References

* Core `def:operators`(ii)–(iii), `eq:cells`.
-/

open scoped ComplexOrder

noncomputable section

namespace CoreLean

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

open Lattices SequenceIndex CompressedInverse ConcretePairing

namespace SequenceOperators

open MultiscaleAverages SequenceAverages

/-! ### `Q'(1)` and the pointwise linear maps -/

/-- **`Q'(1)` commutes with the pointwise linear maps**: it is a mean over the blocks. -/
theorem QpStep_one_map {h m k j : ℕ} (f : Mat →ₗ[ℂ] Mat) (lam : Form0 N (nn h m k j)) :
    QpStep h m k j 1 (fun x ↦ f (lam x)) = fun y ↦ f (QpStep h m k j 1 lam y) := by
  funext y
  rw [QpStep_one_apply, QpStep_one_apply, map_smul, map_sum]

variable {inN : (Matrix (Fin N) (Fin N) ℂ)ˣ → Prop}
  {log : (Matrix (Fin N) (Fin N) ℂ)ˣ → Matrix (Fin N) (Fin N) ℂ}

/-- **`Q'_j(1)` commutes with the pointwise linear maps**, for `log 1 = 0`. -/
theorem Qpcomp_one_map {h m k : ℕ} (hlog : log 1 = 0) (f : Mat →ₗ[ℂ] Mat)
    (lam : Form0 N (nn h m k 0)) :
    ∀ j, Qpcomp h m k inN log 1 j (fun x ↦ f (lam x)) = fun y ↦ f (Qpcomp h m k inN log 1 j lam y)
  | 0 => rfl
  | j + 1 => by
    rw [Qpcomp_succ, LinearMap.comp_apply, LinearMap.comp_apply, Mpow_one hlog,
      Qpcomp_one_map hlog f lam j, QpStep_one_map]

variable (S : SeqDom)

/-- **`Q'(1)` of a sequence commutes with the pointwise linear maps**, for `log 1 = 0`. -/
theorem Qpseq_one_map (hlog : log 1 = 0) (f : Mat →ₗ[ℂ] Mat)
    (lam : Form0 N (SequenceAverages.N0 S)) :
    Qpseq S inN log 1 (fun x ↦ f (lam x)) = fun y ↦ f (Qpseq S inN log 1 lam y) := by
  funext y
  rw [Qpseq_apply, Qpcomp_one_map hlog]
  rfl

/-- **`Q'(1)` of a sequence is onto** (Core `def:operators`(iii), `eq:cells`): at `U = 1`,
`(Q'λ)(y)` is the mean of `λ` over the block of the fine sites in the cell `Δ(y)` of `y ∈ 𝐁`, and
these blocks are nonempty and pairwise disjoint.  **Sorried.** -/
theorem surjective_Qpseq_one (hlog : log 1 = 0) : Function.Surjective (Qpseq S inN log 1) := by
  sorry

/-! ### The conjugate transpose -/

/-- The pairing of `0`-forms is real for a real spacing. -/
theorem pairForm0_star_star {n : ℕ} [NeZero n] (a : ℝ) (l l' : Form0 N n) :
    pairForm0 (a : ℂ) (star l) (star l') = star (pairForm0 (a : ℂ) l l') :=
  wpair_star_star (fun _ ↦ by rw [← Complex.ofReal_pow, Complex.star_def, Complex.conj_ofReal])
    _ _

/-- The pairing of the functions on `𝐁` is real. -/
theorem pairB_star_star (μ ν : BPt S → Mat) :
    pairB S N (star μ) (star ν) = star (pairB S N μ ν) :=
  wpair_star_star (fun _ ↦ by rw [Complex.star_def, Complex.conj_ofReal]) _ _

/-- **`Q'(1)^*` commutes with the conjugate transpose**, for `log 1 = 0`
(`ConcretePairing.transpose_star`). -/
theorem QpseqStar_one_star (hlog : log 1 = 0) (μ : BPt S → Mat) :
    QpseqStar S inN log 1 (star μ) = star (QpseqStar S inN log 1 μ) :=
  transpose_star _ (pairForm0_star_star _) (pairB_star_star S) (Qpseq_one_star S hlog) μ

/-- **`D_1^*` commutes with the conjugate transpose** at a real spacing. -/
theorem Ds1L_one_star {n : ℕ} (a : ℝ) (A : Form1 N n) :
    Ds1L (a : ℂ) 1 (star A) = star (Ds1L (a : ℂ) 1 A) := by
  funext x
  change Ds1 (a : ℂ) 1 (star A) x = star (Ds1 (a : ℂ) 1 A x)
  simp only [Ds1, Dbw, Config.val, Pi.one_apply, Bool.false_eq_true, ↓reduceIte, inv_one, Ad_one,
    Pi.star_apply, star_sum, star_smul, star_sub, star_inv₀, Complex.star_def, Complex.conj_ofReal]

/-- **`Δ'_𝖺(1)` commutes with the conjugate transpose**, for `log 1 = 0`. -/
theorem DeltaP_one_star (hlog : log 1 = 0) (aa : ℝ) (l : Form0 N (SequenceAverages.N0 S)) :
    DeltaP S inN log 1 aa (star l) = star (DeltaP S inN log 1 aa l) := by
  change Ds1L _ 1 (D0L _ 1 (star l)) + QpseqStar S inN log 1 (mulW _ (Qpseq S inN log 1 (star l))) =
    star (Ds1L _ 1 (D0L _ 1 l) + QpseqStar S inN log 1 (mulW _ (Qpseq S inN log 1 l)))
  rw [D0L_one_star, Ds1L_one_star, Qpseq_one_star S hlog, star_add, ← QpseqStar_one_star S hlog]
  congr 2
  funext y
  simp only [mulW, LinearMap.coe_mk, AddHom.coe_mk, Pi.star_apply, star_smul, star_mul',
    star_inv₀, star_pow, Complex.star_def, Complex.conj_ofReal]

/-- **`Δ'_𝖺` is symmetric** for the pairing of `0`-forms (Core `def:operators`(ii)). -/
theorem DeltaP_symm (U : Config N (SequenceAverages.N0 S)) (aa : ℝ)
    (l l' : Form0 N (SequenceAverages.N0 S)) :
    pairForm0 ((a0 S : ℝ) : ℂ) (DeltaP S inN log U aa l) l' =
      pairForm0 ((a0 S : ℝ) : ℂ) l (DeltaP S inN log U aa l') := by
  have hc : pairForm0 (PairConcrete.aC S) (constraintOp0 S inN log U aa l) l' =
      pairForm0 (PairConcrete.aC S) l (constraintOp0 S inN log U aa l') :=
    SequenceSymmetry.QsWQ_symm (pairForm0 (PairConcrete.aC S)) (pairB S N)
      (SequenceSymmetry.pairForm0_symm _) (wpair_symm _) (Qpseq S inN log U)
      (QpseqStar S inN log U) (QpseqStar_spec S inN log U) _ (SequenceSymmetry.mulW_symm _ _) l l'
  simp only [DeltaP, LinearMap.add_apply, LinearMap.comp_apply, map_add]
  rw [SequenceSymmetry.Lap_symm, hc]

variable [NeZero N] {G : GaugeGroup N} (hG : G.LieInput)

/-- The projection `π` onto `𝔤^c` as a linear map. -/
private def piProjL : Mat →ₗ[ℂ] Mat where
  toFun := piProj hG
  map_add' := proj_add hG
  map_smul' := proj_smul hG

omit [NeZero N] in
/-- **`Q'(1)` commutes with the compressions**, on the whole torus (`Qpseq_one_map`). -/
theorem Qpseq_one_piF0 (hlog : log 1 = 0) (l : Form0 N (SequenceAverages.N0 S)) :
    Qpseq S inN log 1 (piF0 hG Set.univ l) = piFun hG (BPt S) (Qpseq S inN log 1 l) := by
  have e : piF0 hG Set.univ l = fun x ↦ piProjL hG (l x) := by
    funext x
    simp [piF0, piProjL]
  rw [e, Qpseq_one_map S hlog]
  rfl

/-- **The compression of functions commutes with the conjugate transpose**
(`proj_conjTranspose`). -/
theorem piFun_star (ι : Type*) (f : ι → Mat) : piFun hG ι (star f) = star (piFun hG ι f) := by
  funext i
  simp [piFun, Matrix.star_eq_conjTranspose, proj_conjTranspose]

variable {aa : ℝ}

/-- **`G'(1)` commutes with the conjugate transpose**, when `Δ'_𝖺(1)` is invertible on the
compressed forms (`CompressedInverse.cinv_commutes`). -/
theorem Gp_one_star (hlog : log 1 = 0)
    (hK : IsUnit (ckern (piF0 hG Set.univ) (DeltaP S inN log 1 aa)))
    (l : Form0 N (SequenceAverages.N0 S)) :
    Gp S hG inN log 1 aa Set.univ (star l) = star (Gp S hG inN log 1 aa Set.univ l) :=
  cinv_commutes _ _ star (piF0_idem hG _) hK (piF0_star hG _) (DeltaP_one_star S hlog aa) l

/-- **`G'` is symmetric** when `Δ'_𝖺` is invertible on the compressed forms
(`CompressedInverse.cinv_symm`). -/
theorem Gp_symm' {U : Config N (SequenceAverages.N0 S)}
    {ΩD : Set (Site (SequenceAverages.N0 S))}
    (hK : IsUnit (ckern (piF0 hG ΩD) (DeltaP S inN log U aa)))
    (l l' : Form0 N (SequenceAverages.N0 S)) :
    pairForm0 ((a0 S : ℝ) : ℂ) (Gp S hG inN log U aa ΩD l) l' =
      pairForm0 ((a0 S : ℝ) : ℂ) l (Gp S hG inN log U aa ΩD l') :=
  cinv_symm _ (piF0_idem hG ΩD) (SequenceSymmetry.piF0_symm hG ΩD _)
    (fun a b _ _ ↦ DeltaP_symm S U aa a b) hK l l'

omit [NeZero N] in
/-- **`G'` vanishes only on the forms killed by the compression**, when `Δ'_𝖺` is invertible on
the compressed forms: `G' = (ΠΔ'Π + 1 - Π)^{-1}Π`. -/
theorem piF0_eq_zero_of_Gp_eq_zero {U : Config N (SequenceAverages.N0 S)}
    {ΩD : Set (Site (SequenceAverages.N0 S))}
    (hK : IsUnit (ckern (piF0 hG ΩD) (DeltaP S inN log U aa)))
    {l : Form0 N (SequenceAverages.N0 S)}
    (h : Gp S hG inN log U aa ΩD l = 0) : piF0 hG ΩD l = 0 := by
  rw [Gp, cinv_apply, P_inv_comm (piF0_idem hG ΩD)] at h
  have hc := LinearMap.congr_fun (Ring.mul_inverse_cancel _ hK) (piF0 hG ΩD l)
  rw [mul_apply_eq_comp, h, map_zero, one_apply_eq_self] at hc
  exact hc.symm

/-- **`Q'G'(1)²Q'^*` is definite on the functions with values in `𝔤^c`** (Core
`def:operators`(iii)), for `log 1 = 0` and `Δ'_𝖺(1)` invertible on the compressed forms:
`(μ^*, Q'G'²Q'^*μ) = ⟨(G'Q'^*μ)^*, G'Q'^*μ⟩` vanishes only when `πQ'^*μ = 0`, and then
`(μ^*, μ) = (μ, Q'πλ) = ⟨πQ'^*μ, λ⟩ = 0` for `Q'λ = μ^*` (`surjective_Qpseq_one`). -/
theorem eq_zero_of_pairB_star_Mop_one (hlog : log 1 = 0)
    (hK : IsUnit (ckern (piF0 hG Set.univ) (DeltaP S inN log 1 aa))) {μ : BPt S → Mat}
    (hμ : piFun hG (BPt S) μ = μ)
    (h : pairB S N (star μ) (Mop (Gp S hG inN log 1 aa Set.univ) (Qpseq S inN log 1)
      (QpseqStar S inN log 1) μ) = 0) : μ = 0 := by
  have hw0 : ∀ _ : Site (SequenceAverages.N0 S), (0 : ℂ) < ((a0 S : ℝ) : ℂ) ^ 4 := fun _ ↦ by
    exact_mod_cast pow_pos (a0_pos S) 4
  have hwB : ∀ y : BPt S, (0 : ℂ) < ((y.ay ^ 4 : ℝ) : ℂ) := fun y ↦ by
    have := BPt.ay_pos y
    exact_mod_cast pow_pos this 4
  -- `G'Q'^*μ = 0`
  have h1 : Gp S hG inN log 1 aa Set.univ (QpseqStar S inN log 1 μ) = 0 := by
    refine (wpair_star_self_eq_zero_iff hw0).1 ?_
    change pairB S N (star μ) (Qpseq S inN log 1 (Gp S hG inN log 1 aa Set.univ
      (Gp S hG inN log 1 aa Set.univ (QpseqStar S inN log 1 μ)))) = 0 at h
    rw [← QpseqStar_spec, QpseqStar_one_star S hlog, ← Gp_symm' S hG hK,
      Gp_one_star S hG hlog hK] at h
    exact h
  have h2 : piF0 hG Set.univ (QpseqStar S inN log 1 μ) = 0 :=
    piF0_eq_zero_of_Gp_eq_zero S hG hK h1
  -- `(μ^*, μ) = 0`
  obtain ⟨l, hl⟩ := surjective_Qpseq_one S (inN := inN) hlog (star μ)
  have h3 : Qpseq S inN log 1 (piF0 hG Set.univ l) = star μ := by
    rw [Qpseq_one_piF0 S hG hlog, hl, piFun_star, hμ]
  refine (wpair_star_self_eq_zero_iff hwB).1 ?_
  change pairB S N (star μ) μ = 0
  rw [wpair_symm, ← h3, ← QpseqStar_spec, ← SequenceSymmetry.piF0_symm, h2, map_zero,
    LinearMap.zero_apply]

end SequenceOperators

end CoreLean
