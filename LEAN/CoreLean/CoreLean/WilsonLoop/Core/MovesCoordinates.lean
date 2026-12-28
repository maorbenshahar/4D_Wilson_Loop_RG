module

public import CoreLean.WilsonLoop.Core.EvaluationPairs
public import CoreLean.WilsonLoop.Core.SeveralFields

/-!
# Moves in the coordinates at the trivial pair

## Main definitions and statements

* `Quint.IsPair` identifies the pair of a quintuple on a domain.
* `Quint.IsPair.move` gives the coordinates after one move, with arbitrary divergence term.
* `moveCorrection` sums the changes of covariant differences for a sequence of moves.
* `moves_coordinates` identifies the quadruple and bounds its last two coordinates.

## Implementation notes

We use `RetainedSmallField.PairOn` and `RetainedSmallField.movedPair` on a `SeqDom`.
In the finite-set convention the corresponding operations are `WilsonLoop.PairOn` and
`PairOn.move`. In either convention the configuration agrees on all bonds of the domain
and the second entry is compared only at interior bonds. This allows arbitrary extensions
of the fields outside the domain.

## References

Core `def:trivial-coordinates`, `lem:trivial-coordinates`(iv), `eq:moved-pair-current`,
`lem:moves-coordinates`, `eq:moves-coordinates`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceOperators RetainedSmallField RetainedVariational
  PairConcrete LatticePaths

variable {N : ℕ} {G : GaugeGroup N} {S : SeqDom} {X : Set (Tor (ellT S.L S.mT))}

/-- The pair of a quintuple in `eq:trivial-coordinates`, on the bonds and the interior
bonds respectively. -/
structure Quint.IsPair (hG : G.LieInput) (P : Quint N (SequenceAverages.N0 S))
    (q : RetainedSmallField.PairOn (N := N) S X) : Prop where
  cfg : ∀ ν, ∀ x ∈ bondsOf (fineSet S X) ν, pairConfig S q ν x = P.cfg (aC S) ν x
  second : ∀ μ x, IsInteriorBond S (fineSet S X) μ x →
    formValue S X q.2 μ x = P.second (aC S) hG μ x

variable {hG : G.LieInput} {P : Quint N (SequenceAverages.N0 S)}
  {q : RetainedSmallField.PairOn (N := N) S X}

/-- **One move in the coordinates** (Core `lem:trivial-coordinates`(iv)). The current
increments telescope by `eq:moved-pair-current`. Only the change of the covariant
difference acting on the new function enters the last coordinate. -/
theorem Quint.IsPair.move [NeZero N] (h : P.IsPair hG q)
    {A A' : Form1 N (SequenceAverages.N0 S)}
    (he : ∀ ν, ∀ x ∈ bondsOf (fineSet S X) ν,
      expU ((Complex.I * aC S) • A' ν x) =
        expU ((Complex.I * aC S) • A ν x) * expU ((Complex.I * aC S) • P.A ν x))
    (ψ : Form0 N (SequenceAverages.N0 S)) :
    Quint.IsPair hG
      { P with
        A := A'
        ψ := P.ψ + ψ
        p := P.p + (D0 (aC S) (P.cfg (aC S)) ψ - D0 (aC S) (P.base (aC S)) ψ) }
      (movedPair S hG q A ψ) := by
  have hcfg : ∀ ν, ∀ x ∈ bondsOf (fineSet S X) ν,
      expMul (aC S) A (pairConfig S q) ν x =
        expMul (aC S) A' (P.base (aC S)) ν x := by
    intro ν x hx
    rw [expMul, h.cfg ν x hx, Quint.cfg, expMul, expMul, he ν x hx, mul_assoc]
  constructor
  · intro ν x hx
    refine (configValue_on S _ hx).trans ?_
    change MovedPlaquette.move (pairConfig S q) A (a0 S) ν x =
      expMul (aC S) A' (P.base (aC S)) ν x
    rw [MovedPlaquette.move, ← mul_smul]
    exact hcfg ν x hx
  · intro μ x hx
    refine (formValue_on S _ hx.1).trans ?_
    change movedSecond S hG (pairConfig S q) (formValue S X q.2) A ψ μ x = _
    have hd : D0 (aC S) (pairConfig S q) ψ μ x = D0 (aC S) (P.cfg (aC S)) ψ μ x := by
      simp only [D0, Dfw, h.cfg μ x hx.1]
    rw [WilsonLoop.movedSecond_eq, h.second μ x hx, current_congr_interior hG hcfg hx,
      current_congr_interior hG h.cfg hx, hd]
    simp only [Quint.second, Quint.cfg, Quint.base, Pi.add_apply, Pi.sub_apply,
      RetainedSmallField.D0_add]
    abel

/-- The last entry of `eq:trivial-coordinates` can be changed off the interior bonds. -/
theorem Quint.IsPair.congr_p (h : P.IsPair hG q) {p : Form1 N (SequenceAverages.N0 S)}
    (hp : ∀ μ x, IsInteriorBond S (fineSet S X) μ x → P.p μ x = p μ x) :
    Quint.IsPair hG { P with p := p } q := by
  refine ⟨h.cfg, fun μ x hx ↦ ?_⟩
  rw [h.second μ x hx, Quint.second, hp μ x hx]
  rfl

/-- The starting pair of `lem:moves-coordinates`, with zero move and zero divergence. -/
theorem Quint.isPair_base (hG : G.LieInput) (X : Set (Tor (ellT S.L S.mT)))
    (B J : Form1 N (SequenceAverages.N0 S)) :
    Quint.IsPair hG ⟨0, B, 0, 0, J⟩ (restrictPair S X (expMul (aC S) B 1) J) := by
  constructor
  · intro ν x hx
    refine (configValue_on S _ hx).trans ?_
    simp only [restrictPair, restrictSupport, Quint.cfg, Quint.base, expMul_zero_left]
  · intro μ x hx
    refine (formValue_on S _ hx.1).trans ?_
    simp [restrictPair, restrictForm, Quint.second, Quint.cfg, Quint.base, Ds2, Dbw, D0, Dfw, Ad]

variable {ι : Type*}

/-- The sum of the changes of covariant differences in `eq:moves-coordinates`.
The product over the tail of the list is precisely the multiplier of the configuration
`V` just before the move at the head. -/
@[simp] def moveCorrection {m : ℕ} [NeZero m] (a : ℂ) (V : Config N m)
    (F : ι → Form1 N m) (ψ : ι → Form0 N m) : List ι → Form1 N m
  | [] => 0
  | i :: l => moveCorrection a V F ψ l +
      (D0 a (fun ν x ↦ (l.map fun k ↦ expU ((Complex.I * a) • F k ν x)).prod * V ν x) (ψ i) -
        D0 a V (ψ i))

variable {B A : Form1 N (SequenceAverages.N0 S)} {n : ℕ} {β r s : ℝ}

/-- The summand in `eq:moves-coordinates`. The adjoint action of the base costs at most
two and the difference of adjoint actions costs at most eight times the field. -/
private theorem norm_D0_sub_le [NeZero N] {ψ : Form0 N (SequenceAverages.N0 S)}
    {μ : Fin 4} {x : Site (SequenceAverages.N0 S)}
    (hb : a0 S * ‖B μ x‖ ≤ 1 / 8)
    (ha : a0 S * ‖A μ x‖ ≤ 1 / 32)
    (hA : sp S.L S.k n * ‖A μ x‖ ≤ r)
    (hψ : sp S.L S.k n ^ 2 * ‖ψ (x + unit _ μ)‖ ≤ s) :
    sp S.L S.k n ^ 3 * ‖D0 (aC S) (expMul (aC S) A (expMul (aC S) B 1)) ψ μ x -
      D0 (aC S) (expMul (aC S) B 1) ψ μ x‖ ≤ 16 * r * s := by
  have h₀ := a0_pos S
  have hn := Lattices.sp_pos (k := S.k) S.Lpos n
  have hV (Z : Matrix (Fin N) (Fin N) ℂ) :
      ‖Ad (expMul (aC S) B 1 μ x) Z‖ ≤ 2 * ‖Z‖ := by
    rw [expMul_aC, Pi.one_apply, Pi.one_apply, mul_one]
    exact norm_AdE_apply_le ((norm_aC_smul (S := S) _).trans_le (hb.trans (by norm_num))) Z
  rw [D0, D0, Dfw, Dfw, expMul, Dfw_moved _ h₀, add_sub_cancel_left]
  have h := (SpaceStability.efun_bound h₀ ha _).trans
    (mul_le_mul_of_nonneg_left (hV (ψ (x + unit _ μ))) (by positivity))
  refine (mul_le_mul_of_nonneg_left h (by positivity)).trans ?_
  linarith only [mul_le_mul hA hψ (by positivity) ((by positivity :
    0 ≤ sp S.L S.k n * ‖A μ x‖).trans hA)]

/-- **Several moves in the coordinates** (Core `lem:moves-coordinates`). The moves are
listed last to first, as for `factorField`. The last coordinate is `J + moveCorrection`,
with the correction bounded by `32 t² aₙ⁻³` at interior bonds by `semP_le_iff`.
The three numbers and Lie membership of the first coordinate follow from
`several_fields`. The identity and the bounds allow arbitrary matrix values of
`B`, `ψ` and `J`. For Lie-valued data the sum and correction are Lie-valued too. -/
theorem moves_coordinates [NeZero N] (hG : G.LieInput) (hn : n ≤ S.k) (hβ : β ≤ 1)
    (J : Form1 N (SequenceAverages.N0 S))
    (hB : ∀ μ, ∀ x ∈ bondsOf (fineSet S X) μ, a0 S * ‖B μ x‖ ≤ 1 / 8)
    {l : List ι} {t : ι → ℝ} {F : ι → Form1 N (SequenceAverages.N0 S)}
    {ψ : ι → Form0 N (SequenceAverages.N0 S)}
    (hF : ∀ i ∈ l, sem1 S X n β (F i) ≤ t i)
    (hC : ∀ i ∈ l, ∀ ν, ∀ x ∈ bondsOf (fineSet S X) ν, F i ν x ∈ G.lieC)
    (hψ : ∀ i ∈ l, sem0 S X n β (ψ i) ≤ t i)
    (ht : (l.map t).sum ≤ 1 / 256) :
    Quint.IsPair hG
      ⟨factorField (a0 S) F l, B, 0, (l.map ψ).sum,
        J + moveCorrection (aC S) (expMul (aC S) B 1) F ψ l⟩
      (l.foldr (fun i q ↦ movedPair S hG q (F i) (ψ i))
        (restrictPair S X (expMul (aC S) B 1) J)) ∧
    sem0 S X n β (l.map ψ).sum ≤ (l.map t).sum ∧
    semP S X n (moveCorrection (aC S) (expMul (aC S) B 1) F ψ l) ≤
      32 * (l.map t).sum ^ 2 ∧
    ((∀ μ, ∀ x ∈ bondsOf (fineSet S X) μ, B μ x ∈ G.lieC) →
      (∀ i ∈ l, ∀ x ∈ fineSet S X, ψ i x ∈ G.lieC) →
      (∀ x ∈ fineSet S X, (l.map ψ).sum x ∈ G.lieC) ∧
      ∀ μ x, IsInteriorBond S (fineSet S X) μ x →
        moveCorrection (aC S) (expMul (aC S) B 1) F ψ l μ x ∈ G.lieC) := by
  induction l with
  | nil =>
    refine ⟨by simpa using Quint.isPair_base hG X B J, by simp, by simp, fun _ _ ↦ ?_⟩
    exact ⟨fun _ _ ↦ (G.lieCSubmodule hG).zero_mem,
      fun _ _ _ ↦ (G.lieCSubmodule hG).zero_mem⟩
  | cons i l ih =>
    have hprod := (several_fields hG hn hβ hF hC ht).2.2
    simp only [List.forall_mem_cons, List.map_cons, List.sum_cons] at hF hC hψ ht
    have hi := (apply_nonneg _ _).trans hF.1
    have hl := (le_add_of_nonneg_left hi).trans ht
    obtain ⟨hpair, hfun, hcorr, hmem⟩ := ih hF.2 hC.2 hψ.2 hl
    obtain ⟨h₂, -, he⟩ := several_fields hG hn hβ hF.2 hC.2 hl
    have hs := (apply_nonneg _ _).trans hfun
    let V := expMul (aC S) B 1
    let U := expMul (aC S) (factorField (a0 S) F l) V
    let D := D0 (aC S) U (ψ i) - D0 (aC S) V (ψ i)
    have hstep (μ x) (hx : IsInteriorBond S (fineSet S X) μ x) :
        moveCorrection (aC S) V F ψ (i :: l) μ x =
          moveCorrection (aC S) V F ψ l μ x + D μ x := by
      simp only [moveCorrection, Pi.add_apply, Pi.sub_apply, D, U, D0, Dfw, expMul,
        (he μ x hx.1).2]
    refine ⟨?_, ?_, ?_, ?_⟩
    · have hm := hpair.move (A := F i) (A' := factorField (a0 S) F (i :: l))
        (fun ν x hx ↦ by
          change _ = _ * expU ((Complex.I * aC S) • factorField (a0 S) F l ν x)
          rw [(hprod ν x hx).2, (he ν x hx).2, List.map_cons, List.prod_cons]) (ψ i)
      rw [List.map_cons, List.sum_cons, add_comm (ψ i)]
      refine hm.congr_p ?_
      intro μ x hx
      change (J + moveCorrection (aC S) V F ψ l + D) μ x =
        (J + moveCorrection (aC S) V F ψ (i :: l)) μ x
      simp only [Pi.add_apply, hstep μ x hx, add_assoc]
    · rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons]
      exact (map_add_le_add _ _ _).trans (add_le_add hψ.1 hfun)
    · rw [List.map_cons, List.sum_cons, semP_le_iff (by positivity)]
      intro μ x hx
      have hA := (semB_le_iff (by positivity)).1 h₂
      have hd : sp S.L S.k n ^ 3 * ‖D μ x‖ ≤ 16 * (2 * (l.map t).sum) * t i :=
        norm_D0_sub_le (hB μ x hx.1) ((hA.a0_mul_norm_le hx.1).trans (by linarith))
          (hA.sup μ x hx.1) (((sem0_le_iff hi).1 hψ.1).sup _ hx.1.2)
      have hc := (semP_le_iff (by positivity)).1 hcorr μ x hx
      have ha := Lattices.sp_pos (k := S.k) S.Lpos n
      rw [hstep μ x hx]
      refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)).trans ?_
      linarith only [hc, hd, sq_nonneg (t i), mul_nonneg hi hs]
    · intro hb hψc
      rw [List.forall_mem_cons] at hψc
      obtain ⟨hψs, hcs⟩ := hmem hb hψc.2
      refine ⟨fun x hx ↦ ?_, fun μ x hx ↦ ?_⟩
      · rw [List.map_cons, List.sum_cons, Pi.add_apply]
        exact (G.lieCSubmodule hG).add_mem (hψc.1 x hx) (hψs x hx)
      rw [hstep μ x hx]
      refine (G.lieCSubmodule hG).add_mem (hcs μ x hx) ?_
      have hV : Ad (V μ x) (ψ i (x + unit _ μ)) ∈ G.lieC := by
        unfold V
        rw [expMul_aC, Pi.one_apply, Pi.one_apply, mul_one]
        exact GaugeGroup.Ad_expU_mem hG ((G.lieCSubmodule hG).smul_mem _ (hb μ x hx.1))
          (hψc.1 _ hx.1.2)
      have hU : Ad (U μ x) (ψ i (x + unit _ μ)) ∈ G.lieC := by
        unfold U
        rw [expMul_aC, Ad_mul]
        exact GaugeGroup.Ad_expU_mem hG ((G.lieCSubmodule hG).smul_mem _ (he μ x hx.1).1) hV
      simp only [D, Pi.sub_apply, D0, Dfw, ← smul_sub, sub_sub_sub_cancel_right]
      exact (G.lieCSubmodule hG).smul_mem _ ((G.lieCSubmodule hG).sub_mem hU hV)

end CoreLean.WilsonLoop

end
