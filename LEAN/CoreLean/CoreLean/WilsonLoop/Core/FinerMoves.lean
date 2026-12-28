module

public import CoreLean.WilsonLoop.Core.FinerBackground
public import CoreLean.WilsonLoop.Core.RealForms
public import CoreLean.LAIII33

/-!
# A finer term at a base followed by several moves

## Definitions and statements

* `moveSequence` applies a list of moves to a pair, with the last move at the head.
* `movesQuint` gives its coordinates in the gauge of the background.
* `TrivTerm.finer_moves` gives both bounds of Core `eq:finer-derivative`.

## Implementation notes

We include the last move in the ordered product. Its size contributes to the same sum
as the preceding moves. We use the real-point and analytic family hypotheses of
`TrivTerm.family_norm_sub_le`, with the coordinates specified by the data.

## References

Core `lem:gauge-numbers`, `lem:several-fields`, `lem:moves-coordinates`,
`cor:finer-derivative`, `prop:finer-moves`.
-/

@[expose] public section

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceOperators RetainedSmallField RetainedVariational
  PairConcrete LatticePaths

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N} {hG : G.LieInput}
  {X : Set (Tor (ellT S.L S.mT))} {j n : ℕ} {δ : ℝ} {x₀ : Site (SequenceAverages.N0 S)}
  {crd : Site (SequenceAverages.N0 S) → Fin 4 → ℤ}
  {U : Config N (SequenceAverages.N0 S)} {A : Form1 N (SequenceAverages.N0 S)}
  {v : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ}

local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Fns" => Form0 N (SequenceAverages.N0 S)
local notation "FullPair" => Config N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S)

variable {κ : Type*} {l : List κ} {Q : PairSetting hG S} {tA tS : ℝ}

/-- Successive applications of Core `eq:moved-pair` to torus representatives.
The order is that of `factorField`, so the head acts after the tail. -/
@[simp] def moveSequence (hG : G.LieInput) (q : FullPair) (F : κ → Forms) (ψ : κ → Fns) :
    List κ → (FullPair)
  | [] => q
  | i :: l =>
    let p := moveSequence hG q F ψ l
    (expMul (aC S) (F i) p.1, movedSecond S hG p.1 p.2 (F i) (ψ i))

omit [NeZero N] in
/-- In Core `prop:finer-moves` the additional function contributes just a covariant
difference to the move with function zero. -/
private theorem movedSecond_add (hG : G.LieInput) (V : Config N (SequenceAverages.N0 S))
    (J F : Forms) (ψ : Fns) (μ : Fin 4) (x : Fine) :
    movedSecond S hG V J F ψ μ x =
      movedSecond S hG V J F 0 μ x + D0 (aC S) V ψ μ x := by
  rw [WilsonLoop.movedSecond_eq, movedSecond_zero]
  abel

/-- Moves over the transformed base in the gauge step of Core `prop:finer-moves`. -/
def gaugeMoves (hG : G.LieInput) (X : Set (Tor (ellT S.L S.mT)))
    (v : Fine → (Matrix (Fin N) (Fin N) ℂ)ˣ)
    (V : Config N (SequenceAverages.N0 S)) (J : Forms)
    (F : κ → Forms) (ψ : κ → Fns) (l : List κ) : RetainedSmallField.PairOn (N := N) S X :=
  l.foldr (fun i p ↦ movedPair S hG p (AdF1 v (F i)) (AdF0 v (ψ i)))
    (restrictPair S X V (AdF1 v J))

/-- Gauge covariance in Core `prop:finer-moves`. Starting from a representative of
the transformed pair on the domain suffices for all the moves. -/
theorem moveSequence_gauge (hG : G.LieInput) (hv : ∀ x, v x ∈ G.carrier)
    {V : Config N (SequenceAverages.N0 S)} {q : FullPair}
    (he : ∀ μ, ∀ x ∈ bondsOf (fineSet S X) μ, V μ x = q.1.gauge v μ x)
    (F : κ → Forms) (ψ : κ → Fns) (l : List κ) :
    (∀ μ, ∀ x ∈ bondsOf (fineSet S X) μ,
      pairConfig S (gaugeMoves hG X v V q.2 F ψ l) μ x =
        (moveSequence hG q F ψ l).1.gauge v μ x) ∧
    ∀ μ x, IsInteriorBond S (fineSet S X) μ x →
      formValue S X (gaugeMoves hG X v V q.2 F ψ l).2 μ x =
        Ad (v x) ((moveSequence hG q F ψ l).2 μ x) := by
  unfold gaugeMoves
  induction l with
  | nil =>
    exact ⟨fun μ x hx ↦ (configValue_on S _ hx).trans (he μ x hx),
      fun _ _ hx ↦ formValue_on S _ hx.1⟩
  | cons i l ih =>
    let p := l.foldr (fun i p ↦ movedPair S hG p (AdF1 v (F i)) (AdF0 v (ψ i)))
      (restrictPair S X V (AdF1 v q.2))
    let a := moveSequence hG q F ψ l
    let b := (pairConfig S p, formValue S X p.2)
    obtain ⟨hc, hs⟩ := pairMove_gauge (hG := hG) (q := a) (q' := b) hv ih.1 ih.2 (F i)
    constructor
    · intro μ x hx
      refine (configValue_on S _ hx).trans ?_
      change MovedPlaquette.move b.1 (AdF1 v (F i)) (a0 S) μ x = _
      rw [DirectAction.move_eq_expMul]
      exact hc μ x hx
    · intro μ x hx
      refine (formValue_on S _ hx.1).trans ?_
      change movedSecond S hG b.1 b.2 (AdF1 v (F i)) (AdF0 v (ψ i)) μ x =
        Ad (v x) (movedSecond S hG a.1 a.2 (F i) (ψ i) μ x)
      have hd : D0 (aC S) b.1 (AdF0 v (ψ i)) μ x =
          Ad (v x) (D0 (aC S) a.1 (ψ i) μ x) := by
        change _ = AdF1 v (D0 (aC S) a.1 (ψ i)) μ x
        rw [← D0_gauge]
        have e : b.1 μ x = a.1.gauge v μ x := ih.1 μ x hx.1
        simp only [D0, Dfw, e]
      rw [movedSecond_add, movedSecond_add hG a.1, hd, Ad_add]
      exact congrArg (· + _) (hs μ x hx)

lemma IsMoveField.nonneg {F : Forms} {ψ : Fns} {s : ℝ} (h : IsMoveField Q n X U s F ψ) :
    0 ≤ s :=
  (mul_nonneg (sq_nonneg _) (supOn_nonneg fun _ ↦ norm_nonneg _)).trans h.fun_sup

/-- Core `lem:gauge-numbers` for the two numbers of the function of a move. -/
theorem IsMoveField.flat0 {F : Forms} {ψ : Fns} {s : ℝ} (h : IsMoveField Q n X U s F ψ)
    (hv : GaugeOn G S X n tA U v A) (hn : n ≤ S.k) :
    Flat0 S X n Q.βd (2 * s) (AdF0 v ψ) := by
  have h₂ := pow_pos (Lattices.sp_pos (k := S.k) S.Lpos n) 2
  have hs := h.nonneg
  have hb (x : Fine) (hx : x ∈ fineSet S X) : sp S.L S.k n ^ 2 * ‖ψ x‖ ≤ s :=
    (le_div_iff₀' h₂).1 ((supOn_le_iff (div_nonneg hs h₂.le)).1
      ((le_div_iff₀' h₂).2 h.fun_sup) x hx)
  constructor
  · intro x hx
    rw [AdF0, SmallPlaquettes.norm_Ad_unitary G (hv.hv x)]
    exact (hb x hx).trans (by linarith)
  · refine hv.holderF hn Q.βd_lt_one.le _ (by simp [siteOffsets]) (t := s)
      (by linarith only [mul_le_mul_of_nonneg_right hv.small hs, hs]) ?_ ?_
    · intro x x' hb' hd
      apply hb
      have h' := (mem_of_box hn siteOffsets_nonempty (o := 0) (by simp [siteOffsets]) hb' hd).2
      rwa [cast_zero_offset] at h'
    · intro x x' γ hb' hne hd hγ
      exact (le_div_iff₀' h₂).1 ((holderNormOn_le_iff (div_nonneg hs h₂.le)).1
        ((le_div_iff₀' h₂).2 h.fun_holder) () x x' γ hb' hne hd hγ)

open Classical in
/-- The quintuple of Core `prop:finer-moves`. The product logarithm is extended by zero
off the bonds, and the correction to the last coordinate off the interior bonds. -/
def movesQuint (X : Set (Tor (ellT S.L S.mT)))
    (v : Fine → (Matrix (Fin N) (Fin N) ℂ)ˣ) (A H J : Forms)
    (F : κ → Forms) (ψ : κ → Fns) (l : List κ) : Quint N (SequenceAverages.N0 S) :=
  let B := liftB X v A H
  let F' := fun i ↦ AdF1 v (F i)
  let ψ' := fun i ↦ AdF0 v (ψ i)
  let D := moveCorrection (aC S) (expMul (aC S) B 1) F' ψ' l
  { A := restrictH X (factorField (a0 S) F' l)
    B := B
    K := 0
    ψ := (l.map ψ').sum
    p := AdF1 v J + fun μ x ↦ if IsInteriorBond S (fineSet S X) μ x then D μ x else 0 }

/-- Off-domain changes of the first coordinate do not affect the pair in
Core `eq:trivial-coordinates`. The current is local at interior bonds. -/
theorem Quint.IsPair.congr_A {P : Quint N (SequenceAverages.N0 S)}
    {q : RetainedSmallField.PairOn (N := N) S X} (h : P.IsPair hG q)
    (he : ∀ μ, ∀ x ∈ bondsOf (fineSet S X) μ, P.A μ x = A μ x) :
    Quint.IsPair hG { P with A := A } q := by
  have hc (μ) (x) (hx : x ∈ bondsOf (fineSet S X) μ) :
      P.cfg (aC S) μ x = ({ P with A := A } : Quint N _).cfg (aC S) μ x := by
    simp only [Quint.cfg, Quint.base, expMul, he μ x hx]
  refine ⟨fun μ x hx ↦ (h.cfg μ x hx).trans (hc μ x hx), fun μ x hx ↦ ?_⟩
  rw [h.second μ x hx, Quint.second, current_congr_interior hG hc hx]
  rfl

variable {H J : Form1 N (SequenceAverages.N0 S)} {t : κ → ℝ}
  {F : κ → Form1 N (SequenceAverages.N0 S)} {ψ : κ → Form0 N (SequenceAverages.N0 S)}

/-- The size of the base and the sum of the sizes of the moves in
Core `eq:finer-moves-condition`, with the final move already included. -/
abbrev movesSize (tA tS : ℝ) (t : κ → ℝ) (l : List κ) : ℝ :=
  8 * (tA + tS + (l.map t).sum)

/-- The coordinates of Core `prop:finer-moves` have the required numbers and describe
the gauge transform of the iterated pair. The base data are `(H,0,0,J)` in `BaseNums`,
so precisely the three bounds of `eq:finer-moves-base` enter. -/
theorem movesQuint_spec (hv : GaugeOn G S X n tA U v A) (hn : n ≤ S.k)
    (hH : BaseNums G S X n Q.βd tS U ⟨H, 0, 0, J⟩)
    (hm : ∀ i ∈ l, IsMoveField Q n X U (t i) (F i) (ψ i))
    (ht : movesSize tA tS t l ≤ 1 / 64) :
    (movesQuint X v A H J F ψ l).InLie G ∧
    (movesQuint X v A H J F ψ l).Num X n Q.βd (movesSize tA tS t l) (movesSize tA tS t l) ∧
    (∀ μ, ∀ x ∈ bondsOf (fineSet S X) μ, (movesQuint X v A H J F ψ l).cfg (aC S) μ x =
      (moveSequence hG (expMul (aC S) H U, J) F ψ l).1.gauge v μ x) ∧
    ∀ μ x, IsInteriorBond S (fineSet S X) μ x →
      (movesQuint X v A H J F ψ l).second (aC S) hG μ x =
        Ad (v x) ((moveSequence hG (expMul (aC S) H U, J) F ψ l).2 μ x) := by
  classical
  let T := movesSize tA tS t l
  have hs := hH.nonneg
  have ha := hv.nonneg
  have hl : 0 ≤ (l.map t).sum := List.sum_nonneg fun x hx ↦ by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
    exact (hm i hi).nonneg
  have eT : T = 8 * (tA + tS + (l.map t).sum) := rfl
  change T ≤ _ at ht
  have hT : 0 ≤ T := by linarith only [hl, ha, hs, eT, ht]
  have hS : tS ≤ 1 / 256 := by linarith only [hl, ha, hs, eT, ht]
  have hA : tA ≤ 1 / 256 := by linarith only [hl, ha, hs, eT, ht]
  let B := liftB X v A H
  have hb := hH.num hv hS hA hn Q.βd_lt_one.le
    (fieldBounds_zero S X n U Q.βd (le_refl 0)) (T := T) (by simpa only [mul_zero] using hT)
    (by linarith only [eT, ha, hs, hl])
  have hB : Lip1 S X n T B := ⟨hb.B_sup, hb.B_grad⟩
  have hBl := liftB_mem hG hH hv hS hA
  let F' := fun i ↦ AdF1 v (F i)
  let ψ' := fun i ↦ AdF0 v (ψ i)
  let s := fun i ↦ 2 * t i
  have hsum : (l.map s).sum = 2 * (l.map t).sum := List.sum_map_mul_left _ _ _
  have hsmall : (l.map s).sum ≤ 1 / 256 := by linarith only [hsum, eT, ht, ha, hs]
  have hf (i) (hi : i ∈ l) : sem1 S X n Q.βd (F' i) ≤ s i :=
    (sem1_le_iff (mul_nonneg (by norm_num) (hm i hi).nonneg)).2
      (hv.flat1 hn Q.βd_lt_one.le (hm i hi).form)
  have hψ (i) (hi : i ∈ l) : sem0 S X n Q.βd (ψ' i) ≤ s i :=
    (sem0_le_iff (mul_nonneg (by norm_num) (hm i hi).nonneg)).2 ((hm i hi).flat0 hv hn)
  have had (x : Fine) {M : Matrix (Fin N) (Fin N) ℂ} (h : M ∈ G.lieC) :
      Ad (v x) M ∈ G.lieC :=
    GaugeGroup.Ad_mem_lieC_of_mem_lieCStabilizer
      (GaugeGroup.carrier_le_lieCStabilizer (hv.hv x)) h
  have hc (i) (hi : i ∈ l) (ν) (x) (_ : x ∈ bondsOf (fineSet S X) ν) :
      F' i ν x ∈ G.lieC := had x ((hm i hi).form_mem ν x)
  obtain ⟨-, hF, hprod⟩ := several_fields hG hn Q.βd_lt_one.le hf hc hsmall
  obtain ⟨hp, hfun, hcorr, hmem⟩ := moves_coordinates hG hn Q.βd_lt_one.le (AdF1 v J)
    (B := B) (fun _ _ hx ↦ (hB.a0_mul_norm_le hx).trans (ht.trans (by norm_num)))
    hf hc hψ hsmall
  obtain ⟨-, hcorr'⟩ := hmem (fun μ x _ ↦ hBl μ x)
    (fun i hi x _ ↦ had x ((hm i hi).fun_mem x))
  let P := movesQuint X v A H J F ψ l
  refine ⟨?_, ?_, ?_⟩
  · have hz := (G.lieCSubmodule hG).zero_mem
    refine ⟨fun μ x ↦ ?_, hBl, fun _ _ _ ↦ hz, fun x ↦ ?_, fun μ x ↦ ?_,
      fun _ _ _ ↦ neg_zero.symm⟩
    · by_cases hx : x ∈ bondsOf (fineSet S X) μ
      · change restrictH X (factorField (a0 S) F' l) μ x ∈ G.lieC
        rw [restrictH_eq _ hx]
        exact (hprod μ x hx).1
      · unfold movesQuint restrictH formValue
        simp only [dite_eq_right (show (μ, x) ∉ supportBondSet S (fineSet S X) from hx)]
        exact hz
    · change (l.map ψ').sum x ∈ G.lieC
      clear * - hm had hz
      induction l with
      | nil => exact hz
      | cons i l ih =>
        rw [List.map_cons, List.sum_cons, Pi.add_apply]
        exact (G.lieCSubmodule hG).add_mem
          (had x ((hm i List.mem_cons_self).fun_mem x)) (ih (fun k hk ↦ hm k (by simp [hk])))
    · refine (G.lieCSubmodule hG).add_mem (had x (hH.p_mem μ x)) ?_
      dsimp only
      split_ifs with hx
      · exact hcorr' μ x hx
      · exact hz
  · have ha' : Flat1 S X n Q.βd T P.A :=
      ((sem1_le_iff hT).1 (hF.trans (by linarith only [hsum, hl, hs, ha, eT]))).congr hn
        (fun _ _ hx ↦ restrictH_eq _ hx)
    refine ⟨ha'.sup, ha'.grad, ha'.holder, hB.sup, hB.grad, flat2_zero hT,
      (sem0_le_iff hT).1 (hfun.trans (by linarith only [hsum, hl, hs, ha, eT])), fun μ x hx ↦ ?_⟩
    have hj := hH.p_sup μ x hx
    have hd := (semP_le_iff (by positivity)).1 hcorr μ x hx
    have hquad : 32 * (l.map s).sum ^ 2 ≤ (l.map s).sum := by
      nlinarith only [hsmall, (apply_nonneg _ _).trans hfun]
    simp only [movesQuint, Pi.add_apply, ite_eq_left hx, AdF1]
    have hsp := Lattices.sp_pos (k := S.k) S.Lpos n
    refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)).trans ?_
    rw [mul_add, SmallPlaquettes.norm_Ad_unitary G (hv.hv x)]
    exact (add_le_add hj hd).trans (by linarith only [hquad, hsum, hl, hs, ha, eT])
  · have hp' : P.IsPair hG _ :=
      (hp.congr_A (A := P.A) (fun _ _ hx ↦ (restrictH_eq _ hx).symm)).congr_p
        (p := P.p) (fun μ x hx ↦ by
          simp only [P, movesQuint, B, F', ψ', Pi.add_apply, ite_eq_left hx])
    have hg := moveSequence_gauge hG hv.hv (q := (expMul (aC S) H U, J))
      (V := expMul (aC S) B 1) (X := X) (fun _ _ hx ↦ expMul_liftB hH hv hS hA hx) F ψ l
    exact ⟨fun μ x hx ↦ (hp'.cfg μ x hx).symm.trans (hg.1 μ x hx),
      fun μ x hx ↦ (hp'.second μ x hx).symm.trans (hg.2 μ x hx)⟩

/-- Uniform base and move data on the parameter set of Core `prop:finer-moves`.
`MovesFamily.IsAnalytic` records the analytic hypotheses on the resulting coordinates. -/
structure MovesFamily (Q : PairSetting hG S) (n : ℕ) (X : Set (Tor (ellT S.L S.mT)))
    (U : Config N (SequenceAverages.N0 S)) (κ : Type*) (ι : Type*) [Fintype ι] where
  Ω : Set (ι → ℂ)
  isOpen : IsOpen Ω
  convex : Convex ℝ Ω
  conj : ∀ z ∈ Ω, star z ∈ Ω
  H : (ι → ℂ) → Forms
  J : (ι → ℂ) → Forms
  tS : ℝ
  base : ∀ z ∈ Ω, BaseNums G S X n Q.βd tS U ⟨H z, 0, 0, J z⟩
  l : List κ
  F : (ι → ℂ) → κ → Forms
  ψ : (ι → ℂ) → κ → Fns
  t : κ → ℝ
  moves : ∀ z ∈ Ω, ∀ i ∈ l, IsMoveField Q n X U (t i) (F z i) (ψ z i)

variable {ι : Type*} [Fintype ι]

namespace MovesFamily

variable (M : MovesFamily Q n X U κ ι)

/-- The explicit coordinates in the gauge step of Core `prop:finer-moves`. -/
def coords (v : Fine → (Matrix (Fin N) (Fin N) ℂ)ˣ) (A : Forms) (z : ι → ℂ) :=
  movesQuint X v A (M.H z) (M.J z) (M.F z) (M.ψ z) M.l

/-- The pair over `(W, J_W)` at a parameter of Core `prop:finer-moves`. -/
def pair (z : ι → ℂ) :=
  moveSequence hG (expMul (aC S) (M.H z) U, M.J z) (M.F z) (M.ψ z) M.l

/-- The family hypotheses of `prop:finer-second-order` for Core `prop:finer-moves`,
on the explicit coordinates of the gauged moves and the original pair. -/
structure IsAnalytic (v : Fine → (Matrix (Fin N) (Fin N) ℂ)ˣ) (A : Forms) (x₀ : Fine)
    (𝔇 : Set (FullPair)) (f : (FullPair) → ℂ) : Prop where
  analytic : ∀ z ∈ M.Ω, AnQuint (M.coords v A) z
  real : ∀ z ∈ M.Ω, star z = z → ∀ ν,
    (M.coords v A z).A ν x₀ ∈ G.lie ∧ (M.coords v A z).B ν x₀ ∈ G.lie
  value : AnalyticOnNhd ℂ (fun z ↦ f (M.pair z)) M.Ω
  mem : ∀ z ∈ M.Ω, star z = z → M.pair z ∈ 𝔇 ∧ IsRealPair G (M.pair z)

end MovesFamily

/-- The common squared factor of the two bounds in Core `eq:finer-derivative`. -/
abbrev movesBound (L j n : ℕ) (Λ δ T : ℝ) : ℝ :=
  (Λ * δ * T) ^ 2 / ((L : ℝ) ^ (n - j)) ^ 4

variable {w : QWeights} {CJ ρ₂ : ℝ} {ϱ : ℝ}
  {𝔇 : Set (Config N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S))}
  {f : Config N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S) → ℂ}

/-- Core `prop:finer-moves` along any analytic disc in the family, including the
last move in the list. Both bounds of `eq:finer-derivative` hold. -/
theorem TrivTerm.finer_moves (hsimple : G.IsSimple) (hjn : j ≤ n) (hn : n ≤ S.k)
    (hw : w.Le N (finerWeight N S.L CJ ρ₂))
    (hf : TrivTerm hG X j Q.βd w 𝔇 f ϱ) (hg : BoxGeom S X j δ x₀ crd)
    (hv : GaugeOn G S X n tA U v A) (M : MovesFamily Q n X U κ ι)
    (ht : movesSize tA M.tS M.t M.l ≤ 1 / 64)
    (ht' : FinerScaleCond S j n δ (finerWeight N S.L CJ ρ₂) (movesSize tA M.tS M.t M.l))
    (ha : M.IsAnalytic v A x₀ 𝔇 f) {r : ℝ} (hr : 0 < r) {p : ℂ → ι → ℂ}
    (hpa : ∀ τ, ‖τ‖ < r → AnalyticAt ℂ p τ) (hp : ∀ τ, ‖τ‖ < r → p τ ∈ M.Ω) :
    (∀ τ, ‖τ‖ < r → AnalyticAt ℂ (fun τ ↦ f (M.pair (p τ))) τ) ∧
    (∀ τ, ‖τ‖ < r → ‖f (M.pair (p τ)) - f (1, 0)‖ ≤ 32 * ϱ *
      movesBound S.L j n (finerWeight N S.L CJ ρ₂) δ (movesSize tA M.tS M.t M.l)) ∧
    ‖deriv (fun τ ↦ f (M.pair (p τ))) 0‖ ≤ 32 * ϱ / r *
      movesBound S.L j n (finerWeight N S.L CJ ρ₂) δ (movesSize tA M.tS M.t M.l) := by
  have hspec (z) (hz : z ∈ M.Ω) := movesQuint_spec hv hn (M.base z hz) (M.moves z hz) ht
  have han (τ) (hτ : ‖τ‖ < r) : AnalyticAt ℂ (fun τ ↦ f (M.pair (p τ))) τ :=
    (ha.value _ (hp τ hτ)).comp (hpa τ hτ)
  let C := movesBound S.L j n (finerWeight N S.L CJ ρ₂) δ (movesSize tA M.tS M.t M.l)
  have hb (τ) (hτ : ‖τ‖ < r) : ‖f (M.pair (p τ)) - f (1, 0)‖ ≤ 32 * ϱ * C := by
    refine (hf.family_scale_le_of_size hsimple hjn hn Q.βd_pos.le Q.βd_lt_one.le hw hg ht'
      M.isOpen M.convex M.conj (Q := M.coords v A) (q := M.pair) ha.analytic
      (fun z hz ↦ (hspec z hz).1) (fun z hz ↦ (hspec z hz).2.1) ha.real ha.value ha.mem hv.hv
      (fun z hz _ ↦ (hspec z hz).2.2.1) (fun z hz _ ↦ (hspec z hz).2.2.2)
      (hp τ hτ)).trans_eq ?_
    exact mul_div_assoc _ _ _
  refine ⟨han, hb, ?_⟩
  have hd := norm_deriv_le_of_disc (F := fun τ ↦ f (M.pair (p τ)) - f (1, 0)) hr
    (fun τ hτ ↦ (han τ hτ).sub analyticAt_const) hb
  rw [deriv_sub_const] at hd
  exact hd.trans_eq (div_mul_eq_mul_div _ _ _).symm

/-- The final affine move over the base and preceding moves of Core `prop:finer-moves`. -/
structure AffineMoves (Q : PairSetting hG S) (n : ℕ) (X : Set (Tor (ellT S.L S.mT)))
    (U : Config N (SequenceAverages.N0 S)) (κ : Type*) (ι : Type*) [Fintype ι] where
  M : MovesFamily Q n X U κ ι
  r : ℝ
  pos : 0 < r
  A₀ : (ι → ℂ) → Forms
  dA : (ι → ℂ) → Forms
  ψ₀ : (ι → ℂ) → Fns
  dψ : (ι → ℂ) → Fns
  ts : ℝ
  last : ∀ z ∈ M.Ω, ∀ τ : ℂ, ‖τ‖ < r →
    IsMoveField Q n X U ts (A₀ z + τ • dA z) (ψ₀ z + τ • dψ z)

namespace AffineMoves

variable (D : AffineMoves Q n X U κ ι)

/-- The joint family of Core `prop:finer-moves` on the product with the disc.
`none` is the new parameter and indexes the last move. -/
def joint : MovesFamily Q n X U (Option κ) (Option ι) :=
  let pr := fun (z : Option ι → ℂ) i ↦ z (some i)
  { Ω := {z | pr z ∈ D.M.Ω ∧ ‖z none‖ < D.r}
    isOpen := (D.M.isOpen.preimage
      (show Continuous pr from continuous_pi fun i ↦ continuous_apply (some i))).inter
        (isOpen_lt (continuous_apply none).norm continuous_const)
    convex := by
      intro z hz y hy a b ha hb hab
      refine ⟨D.M.convex hz.1 hy.1 ha hb hab, mem_ball_zero_iff.1 ?_⟩
      exact convex_ball (0 : ℂ) D.r (mem_ball_zero_iff.2 hz.2) (mem_ball_zero_iff.2 hy.2)
        ha hb hab
    conj := by
      intro z hz
      refine ⟨D.M.conj _ hz.1, ?_⟩
      change ‖star (z none)‖ < D.r
      rw [norm_star]
      exact hz.2
    H := D.M.H ∘ pr
    J := D.M.J ∘ pr
    tS := D.M.tS
    base := fun _ hz ↦ D.M.base _ hz.1
    l := none :: D.M.l.map some
    F := fun z i ↦ i.elim (D.A₀ (pr z) + z none • D.dA (pr z)) (D.M.F (pr z))
    ψ := fun z i ↦ i.elim (D.ψ₀ (pr z) + z none • D.dψ (pr z)) (D.M.ψ (pr z))
    t := fun i ↦ i.elim D.ts D.M.t
    moves := by
      intro z hz i hi
      rcases List.mem_cons.1 hi with rfl | hi
      · exact D.last _ hz.1 _ hz.2
      · obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hi
        exact D.M.moves _ hz.1 k hk }

/-- The size with the last move separated, Core `eq:finer-moves-condition`. -/
abbrev size (tA : ℝ) := 8 * (tA + D.M.tS + (D.M.l.map D.M.t).sum + D.ts)

/-- The pair `Q_τ` in Core `prop:finer-moves` at a fixed preceding parameter. -/
def pair (s : ι → ℂ) (τ : ℂ) := D.joint.pair (fun i ↦ i.elim τ s)

end AffineMoves

/-- **Core `prop:finer-moves`.** At each parameter `s` the final move is
`(A₀ + τ • dA, ψ₀ + τ • dψ)`. The size is exactly `eq:finer-moves-condition`. -/
theorem TrivTerm.finer_moves_affine (hsimple : G.IsSimple) (hjn : j ≤ n) (hn : n ≤ S.k)
    (hw : w.Le N (finerWeight N S.L CJ ρ₂))
    (hf : TrivTerm hG X j Q.βd w 𝔇 f ϱ) (hg : BoxGeom S X j δ x₀ crd)
    (hv : GaugeOn G S X n tA U v A) (D : AffineMoves Q n X U κ ι)
    (ht : D.size tA ≤ 1 / 64)
    (ht' : FinerScaleCond S j n δ (finerWeight N S.L CJ ρ₂) (D.size tA))
    (ha : D.joint.IsAnalytic v A x₀ 𝔇 f) {s : ι → ℂ} (hs : s ∈ D.M.Ω) :
    (∀ τ, ‖τ‖ < D.r → AnalyticAt ℂ (fun τ ↦ f (D.pair s τ)) τ) ∧
    (∀ τ, ‖τ‖ < D.r → ‖f (D.pair s τ) - f (1, 0)‖ ≤
      32 * ϱ * movesBound S.L j n (finerWeight N S.L CJ ρ₂) δ (D.size tA)) ∧
    ‖deriv (fun τ ↦ f (D.pair s τ)) 0‖ ≤
      32 * ϱ / D.r * movesBound S.L j n (finerWeight N S.L CJ ρ₂) δ (D.size tA) := by
  let p := fun (τ : ℂ) (i : Option ι) ↦ i.elim τ s
  have hpa (τ : ℂ) (_ : ‖τ‖ < D.r) : AnalyticAt ℂ p τ := by
    refine analyticAt_pi_iff.2 ?_
    rintro (_ | i)
    · exact analyticAt_id
    · exact analyticAt_const
  have e : movesSize tA D.joint.tS D.joint.t D.joint.l = D.size tA := by
    simp only [movesSize, AffineMoves.joint, List.map_cons, List.map_map, List.sum_cons]
    change 8 * (tA + D.M.tS + (D.ts + (D.M.l.map D.M.t).sum)) = _
    unfold AffineMoves.size
    ring
  have h := hf.finer_moves hsimple hjn hn hw hg hv D.joint (e.trans_le ht)
    (e.symm ▸ ht') ha D.pos hpa (fun _ hτ ↦ ⟨hs, hτ⟩)
  rw [e] at h
  exact h

end CoreLean.WilsonLoop

end
