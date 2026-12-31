module

public import CoreLean.KindsSources
public import CoreLean.RetainedTripleSetStatement
public import CoreLean.WilsonLoop.Core.DivergenceForm
public import CoreLean.WilsonLoop.Core.L1Dist
public import CoreLean.WilsonLoop.Core.SequenceOperatorsCast

/-!
# The Hölder norm on a set, for a sequence with a single layer

The norm `retainedTripleSetHolder` of a family of functions on a set `Y` (the norms of the sources
in Core `def:divergence-kinds`(iv)) is a supremum over the enlarged blocks `Δ̃(y)`, each with the
unit of its layer.  If all sites have the scale `n`, there is one unit `a_n`, and the norm is
compared here with bounds at the sites and at the pairs of sites of `Y`:

* a pair at a distance less than `a_n` in every direction lies in one enlarged block
  (`exists_detB_dinf_lt`), so the norm bounds its Hölder quotient;
* among the pairs of the Hölder quotient, those with `0 < |x - x'|₁ ≤ a_n`, a pair which lies in no
  common block has the `ℓ¹`-distance `a_n`; for a gauge field the transport is unitary, and the
  transported difference is at most twice the bound of the values.

## Main statements

* `mul_norm_apply_le_retainedTripleSetHolder`: the norm bounds the values on `Y`.
* `mul_norm_Ad_hol_sub_le_retainedTripleSetHolder`: the norm bounds the Hölder quotients in `Y`.
* `holderBoundOn_of_retainedTripleSetHolder`: the Hölder bound `HolderBoundOn` from the norm.
* `retainedTripleSetHolder_le_of_forall`: the norm from bounds of the values and of the quotients.

## References

* Core `def:divergence-kinds`(iv), `eq:local-holder-norm`, `def:local-divergence-form`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

/-! ### Two sites in one enlarged block -/

namespace Blocks

variable {N : ℕ} [NeZero N]

/-- Two residues at a distance less than `L^j` have a multiple of `L^j` at a distance less than
`L^j` from both. -/
theorem exists_isMul_cd_lt {L : ℕ} (hL : Odd L) (j : ℕ) {v v' : ZMod N}
    (h : cd (v - v') < L ^ j) :
    ∃ c : ZMod N, IsMul (L ^ j) c ∧ cd (c - v) < L ^ j ∧ cd (c - v') < L ^ j := by
  have hs := two_half_add_one hL j
  have ha : (v - cen1 L j v).valMinAbs.natAbs ≤ half L j := cd_sub_cen1_le hL j v
  have hd : (v' - v).valMinAbs.natAbs < L ^ j := by rwa [cd_sub_comm] at h
  obtain ⟨r, hr⟩ := cen1_isMul (N := N) (L := L) j v
  set a := (v - cen1 L j v).valMinAbs with ha'
  set d := (v' - v).valMinAbs with hd'
  -- the multiple is the nearest one of `v`, or its neighbour on the side of `v'`
  obtain ⟨t, h₁, h₂⟩ : ∃ t : ℤ, (((L ^ j : ℕ) : ℤ) * t - a).natAbs < L ^ j ∧
      (((L ^ j : ℕ) : ℤ) * t - a - d).natAbs < L ^ j := by
    rcases lt_or_ge (a + d).natAbs (L ^ j) with h | h
    · exact ⟨0, by omega, by omega⟩
    · rcases le_total 0 (a + d) with h' | h'
      · exact ⟨1, by omega, by omega⟩
      · exact ⟨-1, by omega, by omega⟩
  have hv : v = cen1 L j v + (a : ZMod N) := by rw [ha', ZMod.coe_valMinAbs]; ring
  have hv' : v' = v + (d : ZMod N) := by rw [hd', ZMod.coe_valMinAbs]; ring
  refine ⟨cen1 L j v + ((((L ^ j : ℕ) : ℤ) * t : ℤ) : ZMod N), ⟨r + t, ?_⟩, ?_, ?_⟩
  · rw [hr, ← Int.cast_add, mul_add]
  · refine lt_of_eq_of_lt (congrArg cd ?_) ((cd_intCast_le _).trans_lt h₁)
    rw [Int.cast_sub]
    linear_combination -hv
  · refine lt_of_eq_of_lt (congrArg cd ?_) ((cd_intCast_le _).trans_lt h₂)
    rw [Int.cast_sub, Int.cast_sub]
    linear_combination -hv - hv'

end Blocks

namespace WalkLocal

open Lattices SeqDom SequenceAverages Transports LatticePaths WilsonLoop

variable {N : ℕ} {S : SeqDom} {ι : Type} {Y : Set (Tor (ellT S.L S.mT))} {n : ℕ}

/-- The Hölder norm on a set is nonnegative, for a nonnegative weight. -/
theorem retainedTripleSetHolder_nonneg {V : Config N (SequenceAverages.N0 S)} {w : Bp S → ℝ}
    {β σ : ℝ} {f : ι → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ}
    (hw : ∀ y, 0 ≤ w y) : 0 ≤ retainedTripleSetHolder Y V w β σ f := by
  refine Real.iSup_nonneg fun y ↦ mul_nonneg (mul_nonneg (hw y) (Real.rpow_nonneg
    (mul_pos (a0_pos S) (aB_pos S y)).le _)) (add_nonneg (Real.sSup_nonneg ?_)
      (Real.sSup_nonneg ?_))
  · rintro _ ⟨i, x, -, rfl⟩
    exact norm_nonneg _
  · rintro _ ⟨i, x, x', path, -, -, -, -, -, rfl⟩
    positivity

/-- **A pair of sites in one enlarged block**: on a single layer `n`, two sites at a distance less
than `a_n` in every direction lie in the enlarged block of a point of the determining set. -/
theorem exists_detB_dinf_lt (hsc : ∀ x, S.toDomSeq.sc x = n) {x x' : Site (SequenceAverages.N0 S)}
    (h : Blocks.dinf x x' < S.L ^ n) :
    ∃ y : Bp S, Blocks.dinf y.1 x < S.L ^ n ∧ Blocks.dinf y.1 x' < S.L ^ n := by
  have hs : 0 < S.L ^ n := pow_pos S.Lpos n
  choose c hc h₁ h₂ using fun ν ↦
    Blocks.exists_isMul_cd_lt S.L_odd n ((Blocks.cd_le_dinf x x' ν).trans_lt h)
  refine ⟨⟨c, (S.mem_detB_iff_inLat c).2 ?_⟩, (Blocks.dinf_lt_iff hs).2 h₁,
    (Blocks.dinf_lt_iff hs).2 h₂⟩
  rw [hsc]
  exact hc

/-! ### From the norm to the sites and the pairs -/

section Bounds

variable [Finite ι] {V : Config N (SequenceAverages.N0 S)} {β σ : ℝ}
  {f : ι → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ}

private theorem values_bddAbove (Z : Set (Site (SequenceAverages.N0 S))) :
    BddAbove {t | ∃ i x, x ∈ Z ∧ t = ‖f i x‖} := by
  refine ((Set.finite_range fun p : ι × Site (SequenceAverages.N0 S) ↦ ‖f p.1 p.2‖).subset
    ?_).bddAbove
  rintro _ ⟨i, x, -, rfl⟩
  exact ⟨(i, x), rfl⟩

/-- **The norm bounds the values**: `a_n^{-σ} ‖f_i(x)‖ ≤ ‖f‖` at the sites of `Y`. -/
theorem mul_norm_apply_le_retainedTripleSetHolder (hsc : ∀ x, S.toDomSeq.sc x = n) (i : ι)
    {x : Site (SequenceAverages.N0 S)} (hx : S.ef x ∈ Y) :
    (a0 S * (S.L : ℝ) ^ n) ^ (-σ) * ‖f i x‖ ≤
      retainedTripleSetHolder Y V (fun _ ↦ 1) β σ f := by
  obtain ⟨y, hy, -⟩ := exists_detB_dinf_lt hsc (x := x) (x' := x)
    (by rw [Blocks.dinf_self]; exact pow_pos S.Lpos n)
  refine le_trans ?_ (le_ciSup (Set.finite_range _).bddAbove y)
  simp only [aB, hsc, one_mul]
  have := a0_pos S
  gcongr
  refine le_add_of_le_of_nonneg (le_csSup (values_bddAbove _) ⟨i, x, ⟨hx, hy⟩, rfl⟩)
    (Real.sSup_nonneg ?_)
  rintro _ ⟨-, x, x', path, -, -, -, -, -, rfl⟩
  positivity

/-- **The norm bounds the Hölder quotients** at the pairs of `Y` in one enlarged block. -/
theorem mul_norm_Ad_hol_sub_le_of_dinf_lt (hsc : ∀ x, S.toDomSeq.sc x = n) (i : ι)
    {x x' : Site (SequenceAverages.N0 S)} {γ : List (Bond (SequenceAverages.N0 S))}
    (hx : S.ef x ∈ Y) (hx' : S.ef x' ∈ Y) (hγ : IsShortest x x' γ) (h₀ : 0 < Blocks.d1 x x')
    (h : Blocks.d1 x x' ≤ S.L ^ n) (h' : Blocks.dinf x x' < S.L ^ n) :
    (a0 S * (S.L : ℝ) ^ n) ^ (-σ) * ‖Ad (V.hol γ) (f i x') - f i x‖ ≤
      retainedTripleSetHolder Y V (fun _ ↦ 1) β σ f *
        ((Blocks.d1 x x' : ℝ) / (S.L : ℝ) ^ n) ^ β := by
  obtain ⟨y, hy, hy'⟩ := exists_detB_dinf_lt hsc h'
  have hne : x ≠ x' := by
    rintro rfl
    simp [d1_self] at h₀
  have hr : 0 < (Blocks.d1 x x' : ℝ) / (S.L : ℝ) ^ n :=
    div_pos (by exact_mod_cast h₀) (pow_pos (by exact_mod_cast S.Lpos) n)
  rw [← mul_inv_le_iff₀ (Real.rpow_pos_of_pos hr β), ← Real.rpow_neg hr.le, mul_assoc,
    mul_comm ‖_‖]
  cases nonempty_fintype ι
  have hm := le_csSup (WalkFamilies.tripleModulus_bdd Y V β f y) ⟨i, x, x', γ, ⟨hx, by rwa [hsc]⟩,
    ⟨hx', by rwa [hsc]⟩, hne, by rwa [hsc], hγ, rfl⟩
  refine le_trans ?_ (le_ciSup (Set.finite_range _).bddAbove y)
  simp only [aB, hsc, one_mul] at hm ⊢
  have := a0_pos S
  gcongr
  refine le_add_of_nonneg_of_le (Real.sSup_nonneg ?_) hm
  rintro _ ⟨-, x, -, rfl⟩
  exact norm_nonneg _

/-- **The norm bounds the Hölder quotients in `Y`**, for a gauge field `V`:
`a_n^{-σ} ‖Ad_{V(γ)} f_i(x') - f_i(x)‖ ≤ 2 ‖f‖ (|x - x'|₁ / a_n)^β` for `0 < |x - x'|₁ ≤ a_n`.  The
factor `2` is for the pairs in no common enlarged block, at the distance `a_n`. -/
theorem mul_norm_Ad_hol_sub_le_retainedTripleSetHolder (hsc : ∀ x, S.toDomSeq.sc x = n)
    (hV : V.IsGaugeField) (i : ι) {x x' : Site (SequenceAverages.N0 S)}
    {γ : List (Bond (SequenceAverages.N0 S))} (hx : S.ef x ∈ Y) (hx' : S.ef x' ∈ Y)
    (hγ : IsShortest x x' γ) (h₀ : 0 < Blocks.d1 x x') (h : Blocks.d1 x x' ≤ S.L ^ n) :
    (a0 S * (S.L : ℝ) ^ n) ^ (-σ) * ‖Ad (V.hol γ) (f i x') - f i x‖ ≤
      2 * retainedTripleSetHolder Y V (fun _ ↦ 1) β σ f *
        ((Blocks.d1 x x' : ℝ) / (S.L : ℝ) ^ n) ^ β := by
  have hs : (0 : ℝ) < (S.L : ℝ) ^ n := pow_pos (by exact_mod_cast S.Lpos) n
  have hP : 0 < (a0 S * (S.L : ℝ) ^ n) ^ (-σ) := Real.rpow_pos_of_pos (mul_pos (a0_pos S) hs) _
  have h₁ := mul_norm_apply_le_retainedTripleSetHolder (V := V) (β := β) (σ := σ) (f := f) hsc i hx
  have h₂ := mul_norm_apply_le_retainedTripleSetHolder (V := V) (β := β) (σ := σ) (f := f) hsc i hx'
  have hH := (mul_nonneg hP.le (norm_nonneg _)).trans h₁
  rcases lt_or_ge (Blocks.dinf x x') (S.L ^ n) with h' | h'
  · refine (mul_norm_Ad_hol_sub_le_of_dinf_lt (β := β) hsc i hx hx' hγ h₀ h h').trans ?_
    gcongr
    linarith
  · have hd : (Blocks.d1 x x' : ℝ) = (S.L : ℝ) ^ n := by
      exact_mod_cast h.antisymm (h'.trans (Blocks.dinf_le_d1 x x'))
    rw [hd, div_self hs.ne', Real.one_rpow, mul_one]
    calc _ ≤ (a0 S * (S.L : ℝ) ^ n) ^ (-σ) * (‖f i x'‖ + ‖f i x‖) := by
          gcongr
          refine (norm_sub_le _ _).trans_eq ?_
          rw [SupportCont.opNorm_Ad_unitary (hol_isU hV _)]
      _ ≤ _ := by linarith

/-- **The Hölder bound on a set of sites from the norm**, for any cells: the bound `HolderBoundOn`
at the scale `L^n`, with the constant `2 a_n^σ ‖f‖`. -/
theorem holderBoundOn_of_retainedTripleSetHolder (hsc : ∀ x, S.toDomSeq.sc x = n)
    (hV : V.IsGaugeField) {X : Finset (Site (SequenceAverages.N0 S))} (hX : ∀ x ∈ X, S.ef x ∈ Y)
    (cell : ι → Set (Fin 4 → ℤ)) :
    HolderBoundOn V X X (S.L ^ n) cell f
      (2 * (retainedTripleSetHolder Y V (fun _ ↦ 1) β σ f / (a0 S * (S.L : ℝ) ^ n) ^ (-σ))) β := by
  intro i x x' γ hx hx' hγ h₀ h _
  have hP : 0 < (a0 S * (S.L : ℝ) ^ n) ^ (-σ) := Real.rpow_pos_of_pos
    (mul_pos (a0_pos S) (pow_pos (by exact_mod_cast S.Lpos) n)) _
  have := mul_norm_Ad_hol_sub_le_retainedTripleSetHolder (β := β) (σ := σ) (f := f) hsc hV i
    (hX x hx) (hX x' hx') hγ h₀ h
  rw [← le_div_iff₀' hP] at this
  refine this.trans_eq ?_
  push_cast
  ring

end Bounds

/-! ### From the sites and the pairs to the norm -/

/-- **The norm from bounds of the values and of the Hölder quotients** at the sites of `Y`, on a
single layer `n`: `‖f‖ ≤ a_n^{-σ} (M + c)`.  The bound of the quotients is asked for the pairs at a
distance of at most `2 (L^n - 1)` in every direction, which holds in an enlarged block; there are no
such pairs for `n = 0`.  The functions and the configuration are given on a lattice with the same
number `m` of sites per side, as those which an average gives. -/
theorem retainedTripleSetHolder_le_of_forall (hsc : ∀ x, S.toDomSeq.sc x = n) {m : ℕ} [NeZero m]
    (e : m = SequenceAverages.N0 S) {V : Config N m} {β σ M c : ℝ} (hM : 0 ≤ M) (hc : 0 ≤ c)
    {f : ι → Form0 N m} (hf : ∀ i x, S.ef (x.cast e) ∈ Y → ‖f i x‖ ≤ M)
    (hh : ∀ i (x x' : Site m) γ, S.ef (x.cast e) ∈ Y → S.ef (x'.cast e) ∈ Y →
      Blocks.dinf x x' ≤ 2 * (S.L ^ n - 1) → IsShortest x x' γ → 0 < Blocks.d1 x x' →
      Blocks.d1 x x' ≤ S.L ^ n →
        ‖Ad (V.hol γ) (f i x') - f i x‖ ≤ c * ((Blocks.d1 x x' : ℝ) / (S.L : ℝ) ^ n) ^ β) :
    retainedTripleSetHolder Y (V.cast e) (fun _ ↦ 1) β σ (fun i ↦ Form0.castₗ e (f i)) ≤
      (a0 S * (S.L : ℝ) ^ n) ^ (-σ) * (M + c) := by
  subst e
  have ha := a0_pos S
  have hs : (0 : ℝ) < (S.L : ℝ) ^ n := pow_pos (by exact_mod_cast S.Lpos) n
  refine Real.iSup_le (fun y ↦ ?_) (by positivity)
  simp only [aB, hsc, one_mul]
  gcongr
  · refine Real.sSup_le ?_ hM
    rintro _ ⟨i, x, hx, rfl⟩
    exact hf i x hx.1
  · refine Real.sSup_le ?_ hc
    rintro _ ⟨i, x, x', γ, hx, hx', hne, hd, hγ, rfl⟩
    have h₀ : 0 < Blocks.d1 x x' := d1_pos hne
    have hr : 0 < (Blocks.d1 x x' : ℝ) / (S.L : ℝ) ^ n := div_pos (by exact_mod_cast h₀) hs
    rw [Real.rpow_neg hr.le, inv_mul_le_iff₀ (Real.rpow_pos_of_pos hr β), mul_comm _ c]
    have h₁ : Blocks.dinf y.1 x < S.L ^ n := hsc y.1 ▸ hx.2
    have h₂ : Blocks.dinf y.1 x' < S.L ^ n := hsc y.1 ▸ hx'.2
    have h₃ := Blocks.dinf_triangle x y.1 x'
    rw [Blocks.dinf_comm x y.1] at h₃
    exact hh i x x' γ hx.1 hx'.1 (by omega) hγ h₀ hd

end WalkLocal

end CoreLean
