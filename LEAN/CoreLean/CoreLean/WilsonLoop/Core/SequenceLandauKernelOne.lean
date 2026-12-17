import CoreLean.WilsonLoop.Core.SequenceLandauFormOne
import CoreLean.WilsonLoop.Core.SequenceAverageGradientOne
import CoreLean.WilsonLoop.Core.SequenceBlockOperatorOne
import CoreLean.WilsonLoop.Lattice.ClosedForms

/-!
# The common kernel of the terms of `Δ_𝖺(1)` of a sequence

The three terms of `Δ_𝖺(1) = 𝐇(1) + DRD^* + Q^*𝖺Q` (Core `def:operators`(iv)) are nonnegative on
`(A^*, A)` (`SequenceOperators.pairForm1_star_DeltaA_one`); here their common kernel on the
compressed `1`-forms is shown to be trivial, for every sequence of domains: a `1`-form `A` with
`D_1A = 0`, `Q(1)A = 0` and `R(1)D^*A = 0` vanishes.

The closed forms are the gradients plus the constants (`ClosedForms.D1_one_eq_zero_iff`);
`Q(1)` of a gradient plus a constant vanishes only when the constant does and `Q'(1)` of the
potential is constant on `𝐁`; and `R(1)` fixes `Δ'_𝖺(1)μ` for the compressed `μ` in the kernel of
`Q'(1)`.

## Main statements

* `CoreLean.CompressedInverse.Rop_cinv_T_of_Q_eq_zero`: `R` fixes the image of the compressed
  kernel of `Q'`.
* `CoreLean.SequenceOperators.eq_zero_and_exists_Qpseq_eq_const_of_layer_slopes`: block
  averages with the slope `-c` along the layer bonds are constant on `𝐁`, and `c = 0`
  (**sorried**).
* `CoreLean.SequenceOperators.eq_zero_and_exists_Qpseq_eq_const_of_Qseq_eq_zero`: the step
  "`QA = 0`".
* `CoreLean.SequenceOperators.eq_zero_of_D1_Qseq_Rs_eq_zero`: the common kernel is trivial.

## References

* Core `def:operators`(iv), `thm:landau-operators`(iv).
* Supplement `S-prop:current-terms`(c), `S-lem:coercive-step`.
-/

noncomputable section

namespace CoreLean

variable {N : ℕ}

open Lattices SequenceIndex CompressedInverse ConcretePairing

namespace CompressedInverse

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {P0 T : Module.End ℂ V} {PB : Module.End ℂ W} {Q : V →ₗ[ℂ] W} {Qs : W →ₗ[ℂ] V}

/-- **`R = I - G'Q'^*(Q'G'²Q'^*)⁻¹Q'G'` fixes the image under `T` of the compressed kernel of
`Q'`**, for `G'` the compressed inverse of `T`: if `Π₀y = y`, `Q'y = 0` and `Π₀Ty = Ty`, then
`R(Ty) = Ty` (`G'Ty = y`, `cinv_T_P`). -/
theorem Rop_cinv_T_of_Q_eq_zero (hP0 : ∀ x, P0 (P0 x) = P0 x) (hK : IsUnit (ckern P0 T))
    {y : V} (hy : P0 y = y) (hQ : Q y = 0) (hTy : P0 (T y) = T y) :
    Rop P0 PB (cinv P0 T) Q Qs (T y) = T y := by
  have hG : cinv P0 T (T y) = y := by
    conv_lhs => rw [← hy]
    rw [cinv_T_P hP0 hK, hy]
  rw [Rop, LinearMap.sub_apply, Xop_apply, hG, hQ, map_zero, map_zero, map_zero, hTy, sub_zero]

end CompressedInverse

namespace SequenceOperators

variable [NeZero N] (S : SeqDom) {G : GaugeGroup N} (hG : G.LieInput)
  {inN : (Matrix (Fin N) (Fin N) ℂ)ˣ → Prop}
  {log : (Matrix (Fin N) (Fin N) ℂ)ˣ → Matrix (Fin N) (Fin N) ℂ} {aa : ℝ}

/-- **Block averages changing by `-a_jc` along the layer bonds are constant on `𝐁`, and `c = 0`**
(the geometric step of the proof of the definiteness of `Δ_𝖺(1)`, Supplement
`S-prop:current-terms`(c)), for every sequence and `log 1 = 0`: if along every positive bond
`(y, y + a_je_μ)` of a layer `Γ_j` the block average `ψ_j = Q'_j(1)λ` of the level `j` has the slope
`a_j⁻¹(ψ_j(y + a_je_μ) - ψ_j(y)) = -c_μ`, then `c = 0` and `Q'(1)λ` is constant on `𝐁`.

Along the bonds of `T^{(j)}` with both ends outside `Ω_{j+1}` the slope of `ψ_j` is `-c`, by
induction on `j`: such a bond with an end in `Ω_j` is a layer bond, and one with both ends outside
`Ω_j` (so `j ≥ 1`) joins two blocks of the level `j` outside `Ω_j` (a union of cells of the level
`j`), on whose bonds of the level `j - 1` the slope of `ψ_{j-1}` is `-c`, and `ψ_j` is the block
mean of `ψ_{j-1}`.  At the top level `k` these are all the bonds of the torus `T^{(k)}`, and the
sum of the slopes around a line of the torus vanishes: `c = 0`, and `ψ_k` is a constant `X`.  By a
downward induction `ψ_j = X` on `T^{(j)} \ Ω_{j+1}`: a point `y` there lies in the block of a point
`w ∈ T^{(j+1)} \ Ω_{j+1}`, on which `ψ_j` is constant (its bonds lie outside `Ω_{j+1}`) with the
mean `ψ_{j+1}(w) = X`.  The Supplement only asserts that `G(1)⁻¹` is positive; this argument
along the layers is ours.  **Sorried.** -/
theorem eq_zero_and_exists_Qpseq_eq_const_of_layer_slopes (hlog : log 1 = 0)
    {l : Form0 N (SequenceAverages.N0 S)} {c : Fin 4 → Matrix (Fin N) (Fin N) ℂ}
    (h : ∀ q : LBond S, D0L (((SequenceAverages.a0 S : ℝ) : ℂ) * (2 * SequenceAverages.hS S + 1 : ℕ)
      ^ q.1.1) 1 (Qpcomp (SequenceAverages.hS S) S.mT S.k inN log 1 q.1.1 l) q.1.2.2
        (SequenceAverages.crd S q.1.1 q.1.2.1) + c q.1.2.2 = 0) :
    c = 0 ∧ ∃ X, Qpseq S inN log 1 l = fun _ ↦ X := by
  sorry

/-- **The average of a gradient plus a constant vanishes only for a vanishing constant and an
average `Q'λ` constant on `𝐁`** (the step "`QA = 0`" of the proof of the definiteness of
`Δ_𝖺(1)`, Supplement `S-prop:current-terms`(c)), for every sequence and `log 1 = 0`:
`Q(1)(D_1λ + c) = 0` forces `c = 0` and `Q'(1)λ = X` for a constant `X`.  At `U = 1`,
`Q_j(1)(D_1λ + c) = D_1Q'_j(1)λ + c` at the spacing `a_j` of the level `j`
(`MultiscaleAverages.Qcomp_one_D0L_add_const`), so that the block averages have the slope `-c`
along the layer bonds (`eq_zero_and_exists_Qpseq_eq_const_of_layer_slopes`). -/
theorem eq_zero_and_exists_Qpseq_eq_const_of_Qseq_eq_zero (hlog : log 1 = 0)
    {l : Form0 N (SequenceAverages.N0 S)} {c : Fin 4 → Matrix (Fin N) (Fin N) ℂ}
    (h : SequenceAverages.Qseq S inN log 1
      (D0L ((SequenceAverages.a0 S : ℝ) : ℂ) 1 l + fun μ _ ↦ c μ) = 0) :
    c = 0 ∧ ∃ X, Qpseq S inN log 1 l = fun _ ↦ X := by
  refine eq_zero_and_exists_Qpseq_eq_const_of_layer_slopes S hlog fun q ↦ ?_
  have e := congrFun h q
  rw [SequenceAverages.Qseq_apply,
    MultiscaleAverages.Qcomp_one_D0L_add_const hlog _ l c _ q.2.1] at e
  exact e

/-- **The terms of `Δ_𝖺(1)` have no common kernel on the compressed `1`-forms** (Supplement
`S-prop:current-terms`(c), `S-lem:coercive-step`; Core `thm:landau-operators`(iv)), for every
sequence, a logarithm with `log 1 = 0`, when `G'(1)` exists: `D_1A = 0`, `Q(1)A = 0` and
`R(1)D^*A = 0` force `A = 0`.

`D_1A = 0` gives `A = D_1λ + c` with a constant `c` (`ClosedForms.D1_one_eq_zero_iff`), and `λ`,
`c` may be taken compressed; `Q(1)A = 0` gives `c = 0` and `Q'λ = X` on `𝐁`
(`eq_zero_and_exists_Qpseq_eq_const_of_Qseq_eq_zero`); then `μ = λ - X` has `Q'μ = 0`, so that
`R(1)` fixes `D^*Dμ = Δ'_𝖺(1)μ` (`CompressedInverse.Rop_cinv_T_of_Q_eq_zero`), and
`R(1)D^*A = D^*Dμ = 0` gives `D_1μ = A = 0`. -/
theorem eq_zero_of_D1_Qseq_Rs_eq_zero (hlog : log 1 = 0)
    (hK : IsUnit (ckern (piF0 hG Set.univ) (DeltaP S inN log 1 aa)))
    {A : Form1 N (SequenceAverages.N0 S)} (hA : piF1 hG Set.univ A = A)
    (hD : D1 ((SequenceAverages.a0 S : ℝ) : ℂ) 1 A = 0)
    (hQ : SequenceAverages.Qseq S inN log 1 A = 0)
    (hR : Rs S hG inN log 1 aa Set.univ (Ds1L ((SequenceAverages.a0 S : ℝ) : ℂ) 1 A) = 0) :
    A = 0 := by
  set a : ℝ := SequenceAverages.a0 S
  set π := (piProjL hG).restrictScalars ℝ
  have hπ0 (l : Form0 N (SequenceAverages.N0 S)) : piF0 hG Set.univ l = fun x ↦ π (l x) := by
    funext x
    simp [piF0, π, piProjL]
  have hπ1 (B : Form1 N (SequenceAverages.N0 S)) : piF1 hG Set.univ B = fun μ x ↦ π (B μ x) := by
    funext μ x
    simp [piF1, bondsOf, π, piProjL]
  obtain ⟨l₀, c₀, rfl⟩ := (ClosedForms.D1_one_eq_zero_iff (PairConcrete.aC_ne S)).1 hD
  -- the compressed potential and constant
  set l := piF0 hG Set.univ l₀
  set c : Fin 4 → Matrix (Fin N) (Fin N) ℂ := fun μ ↦ π (c₀ μ)
  have hAl : D0 (a : ℂ) 1 l₀ + (fun μ _ ↦ c₀ μ) = D0L (a : ℂ) 1 l + fun μ _ ↦ c μ := by
    rw [← hA, hπ1, show l = fun x ↦ π (l₀ x) from hπ0 l₀, D0L_one_map]
    funext μ x
    simp only [Pi.add_apply, map_add, c]
    rfl
  rw [hAl] at hQ hR ⊢
  obtain ⟨hc, X, hX⟩ := eq_zero_and_exists_Qpseq_eq_const_of_Qseq_eq_zero S hlog hQ
  have hc0 : (fun (μ : Fin 4) (_ : Site (SequenceAverages.N0 S)) ↦ c μ) = 0 := by
    rw [hc]
    rfl
  rw [hc0, add_zero] at hR ⊢
  -- `μ = λ - X` is compressed, with `Q'μ = 0`
  set m : Form0 N (SequenceAverages.N0 S) := l - fun _ ↦ X
  have hlπ : piF0 hG Set.univ l = l := piF0_idem hG _ _
  have hXπ : π X = X := by
    have e := Qpseq_one_piF0 S hG hlog l (inN := inN)
    rw [hlπ, hX] at e
    exact (congrFun e (Classical.arbitrary _)).symm
  have hm : piF0 hG Set.univ m = m := by
    rw [map_sub, hlπ, hπ0]
    simp only [hXπ]
    rfl
  have hQm : Qpseq S inN log 1 m = 0 := by
    rw [map_sub, hX, Qpseq_one_const S hlog, sub_self]
  have hDm : D0L (a : ℂ) 1 m = D0L (a : ℂ) 1 l := by
    rw [map_sub, D0L_one_const, sub_zero]
  -- `D^*Dμ = Δ'_𝖺(1)μ` is fixed by `R(1)`
  have hΔ : DeltaP S inN log 1 aa m = Ds1L (a : ℂ) 1 (D0L (a : ℂ) 1 m) := by
    change Ds1L (a : ℂ) 1 (D0L (a : ℂ) 1 m) +
      QpseqStar S inN log 1 (mulW _ (Qpseq S inN log 1 m)) = _
    rw [hQm, map_zero, map_zero, add_zero]
  have hΔπ : piF0 hG Set.univ (DeltaP S inN log 1 aa m) = DeltaP S inN log 1 aa m := by
    rw [hΔ, hπ0, ← Ds1L_one_map, ← D0L_one_map, ← hπ0, hm]
  have hRm := CompressedInverse.Rop_cinv_T_of_Q_eq_zero (PB := piFun hG (BPt S))
    (Qs := QpseqStar S inN log 1) (piF0_idem hG _) hK hm hQm hΔπ
  change Rs S hG inN log 1 aa Set.univ (DeltaP S inN log 1 aa m) = _ at hRm
  rw [← hDm, ← hΔ, hRm] at hR
  -- `⟨μ^*, D^*Dμ⟩ = ⟨(Dμ)^*, Dμ⟩ = 0`
  have h2 : pairForm1 (a : ℂ) (star (D0L (a : ℂ) 1 m)) (D0L (a : ℂ) 1 m) = 0 := by
    rw [← D0L_one_star, D0L_transpose, ← hΔ, hR, map_zero]
  rw [← hDm]
  exact (pairForm1_star_self_eq_zero_iff (SequenceAverages.a0_pos S)).1 h2

end SequenceOperators

end CoreLean
