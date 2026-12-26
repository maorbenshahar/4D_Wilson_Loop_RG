module

public import CoreLean.WilsonLoop.Core.EvalPairAgree
public import CoreLean.WilsonLoop.Core.EvalPairBridge

/-!
# The moved pairs of the constructions as upstream's moved data

A moved pair of the constructions (`IsConstructionPair.moved`, Core `def:evaluation-pairs`(iii))
is the move of the restriction `q'|_X` of a pair `q'` on `X' ⊇ X`, with the gauge field of the
base restricted to `X`.  Upstream's moved datum (`PairData.move`, `eq:moved-pair`) moves the
whole datum of `q'` and keeps its gauge field.  The two agree on `X` (`PairData.Agree`):

* the datum of a moved pair is upstream's move of the datum of the pair
  (`PairOn.toPairData_move_agree`), at every bond of `X`;
* the datum of a restriction agrees on `X` with the datum of the pair
  (`PairOn.toPairData_restrict_eqOn`), and the moves read the datum on `X` only
  (`PairData.move_agree`).

So the datum of a moved pair of the constructions agrees with upstream's move of the datum of its
parent (`PairOn.toPairData_move_restrict_agree`), and, since upstream's conditions read the data
on `X` only (`PairData.IsExplicit.congr`, `IsMoveField.congr_config`), it inherits the kind of
upstream's moved data (`EvalKind.moved`) from the parent (`EvalKind.move_of_agree`).

## Main statements

* `CoreLean.WilsonLoop.PairOn.toPairData_move_agree`: the datum of a moved pair is upstream's move
  of the datum.
* `CoreLean.WilsonLoop.PairOn.toPairData_move_restrict_agree`: the datum of a moved restriction
  agrees with upstream's move of the datum of the pair.
* `CoreLean.WilsonLoop.EvalKind.move_of_agree`: the move of a datum with a kind, agreeing with a
  datum of the large set, has a kind and agrees with the move of that datum.
* `CoreLean.WilsonLoop.PairOn.evalKind_move_of_agree`: the inductive step, along a moved pair of
  the constructions, of the map from the formations to upstream's kinds: a datum with a kind which
  agrees with the parent gives one which agrees with the moved pair.

## Implementation notes

* Our radii `ρ_{2,i}` are free (`EvaluationRadii.ρ₂`), upstream's are `c ρ_{0,i}`
  (`StepRadii.ρ₂`): the step assumes `ρ_{2,i} ≤ c ρ_{0,i}`.
* Upstream's congruence of the bounds of a field in the gauge field (`FieldBounds.congr_config`)
  asks `4(L^i + 2) < N₀`, which holds for `L ≥ 7`
  (`CoreLean.WilsonLoop.Scales.four_mul_pow_add_two_lt_size`).

## References

* Core `def:evaluation-pairs`, `eq:moved-pair`, `eq:shift-domain`.
-/

@[expose] public section

open Finset Complex

noncomputable section

namespace CoreLean

variable {N : ℕ}

namespace WilsonLoop

open Lattices SeqDom SequenceAverages SequenceOperators RetainedSmallField Transports LatticePaths
  Blocks

variable [NeZero N] {C : CubeSystem} {G : GaugeGroup N}

/-- `4(L^j + 2) < ℓ_𝕋` for `j ≤ k` and `L ≥ 7`: the room for upstream's boxes of the pairs of the
cells of scale `j` (`FieldBounds.congr_config`). -/
theorem Scales.four_mul_pow_add_two_lt_size (S : Scales) (hL : 7 ≤ S.L) {j : ℕ} (hj : j ≤ S.k) :
    4 * (S.L ^ j + 2) < S.size := by
  have h1 : S.L ^ (j + 1) ≤ S.L ^ (S.mT + S.k) :=
    Nat.pow_le_pow_right S.L_pos (by have := S.one_le_mT; omega)
  have h2 : 7 * S.L ^ j ≤ S.L ^ (j + 1) := by
    rw [pow_succ, mul_comm 7]
    exact Nat.mul_le_mul_left _ hL
  have h3 : 0 < S.L ^ j := pow_pos S.L_pos j
  unfold Scales.size
  omega

namespace PairOn

variable {X X' : Finset (Site C.size)}

omit [NeZero N] in
/-- **The datum of a moved pair is upstream's move of the datum** (Core `eq:moved-pair`): the
datum of the move of `q` by `(𝐀, ψ')` at the spacing `a₀` agrees, at every bond of `X`, with
upstream's move of the datum of `q` by the transported field and function, for any scale and
label of the datum of `q`. -/
theorem toPairData_move_agree (hG : G.LieInput) (q : PairOn N X) (V : SupportField G X)
    (Ω Ω' : ℕ → Finset (Site C.size)) (j i : ℕ) (A : Form1 N C.size) (ψ : Form0 N C.size) :
    ((q.move (C.spacing 0) hG A ψ).toPairData Ω j V).Agree
      ((q.toPairData Ω' i V).move hG j (fun l ↦ C.toTorus (Ω l)) (C.toTorus X)
        (Form1.cast C.size_eq_N0 A) (Form0.castₗ C.size_eq_N0 ψ)) := by
  have ha : SequenceAverages.a0 C.seqDom = C.spacing 0 :=
    (DomainSeq.torus C.toScales C.eM C.eM_le_mT 1 0 (Nat.zero_le _)).a0_toSeqDom
  have haC : PairConcrete.aC C.seqDom = (C.spacing 0 : ℂ) := by rw [PairConcrete.aC, ha]
  refine ⟨rfl, rfl, rfl, fun ν y hy ↦ ?_, fun ν y hy ↦ ?_, fun _ _ _ ↦ rfl⟩
  · obtain ⟨x, rfl⟩ := Site.cast_surjective C.size_eq_N0 y
    have hb := (cast_mem_bondsOf_fineSet_iff (C.fineSet_toTorus X)).1 hy
    simp only [toPairData_Ub, PairData.move, MovedPlaquette.move, Config.cast_apply_cast,
      Form1.cast_apply_cast]
    rw [toConfig_of_mem _ hb, toConfig_of_mem _ hb, move_U, ha, mul_smul]
  · obtain ⟨x, rfl⟩ := Site.cast_surjective C.size_eq_N0 y
    have hb := (isInteriorBond_fineSet_cast_iff (C.fineSet_toTorus X)).1 hy
    have hb' := innerBondsIn_subset_bondsIn X hb
    simp only [PairData.move]
    rw [movedSecond_eq]
    dsimp only [toPairData]
    rw [Form1.cast_apply_cast, Form1.cast_apply_cast, toForm_of_mem _ hb', toForm_of_mem _ hb',
      move_J_eq_current, haC, ← expMul_cast, current_cast, current_cast, D0_castₗ_apply_cast]
    abel

omit [NeZero N] in
/-- **The datum of a restriction agrees on `X` with the datum of the pair**: the configurations
on the bonds of `X`, the second entries at every bond of `X`, and the gauge fields of the base,
the second restricted to `X` and continued by `1`. -/
theorem toPairData_restrict_eqOn (hXX' : X ⊆ X') (q' : PairOn N X') (U' : SupportField G X')
    (Ω Ω' : ℕ → Finset (Site C.size)) (j i : ℕ) :
    (∀ ν, ∀ y ∈ bondsOf (fineSet C.seqDom (C.toTorus X)) ν,
      ((q'.restrict hXX').toPairData Ω j (SupportField.restrict X (U'.extend 1))).Ub ν y =
        (q'.toPairData Ω' i U').Ub ν y) ∧
    (∀ ν, ∀ y ∈ bondsOf (fineSet C.seqDom (C.toTorus X)) ν,
      ((q'.restrict hXX').toPairData Ω j (SupportField.restrict X (U'.extend 1))).J ν y =
        (q'.toPairData Ω' i U').J ν y) ∧
    (∀ ν, ∀ y ∈ bondsOf (fineSet C.seqDom (C.toTorus X)) ν,
      ((q'.restrict hXX').toPairData Ω j (SupportField.restrict X (U'.extend 1))).U ν y =
        (q'.toPairData Ω' i U').U ν y) := by
  have hX := C.fineSet_toTorus X
  refine ⟨fun ν y hy ↦ ?_, fun ν y hy ↦ ?_, fun ν y hy ↦ ?_⟩ <;>
    obtain ⟨x, rfl⟩ := Site.cast_surjective C.size_eq_N0 y <;>
    have hb := (cast_mem_bondsOf_fineSet_iff hX).1 hy
  · simp only [toPairData_Ub, Config.cast_apply_cast]
    exact toConfig_restrict hXX' q' _ hb
  · simp only [toPairData_J, Form1.cast_apply_cast]
    exact toForm_restrict hXX' q' _ hb
  · simp only [toPairData_U, Config.cast_apply_cast]
    exact SupportField.toConfig_extend_restrict_of_mem U' hb

/-- **The datum of a moved restriction agrees with upstream's move of the datum of the pair**
(Core `def:evaluation-pairs`(iii), `eq:moved-pair`): the datum of the move of `q'|_X` by
`(𝐀, ψ')`, with the gauge field `U'|_X` continued by `1`, agrees with upstream's move to `X` of the
datum of `q'` with the gauge field `U'`, for any scale and label of the datum of `q'`. -/
theorem toPairData_move_restrict_agree (hG : G.LieInput) (hXX' : X ⊆ X') (q' : PairOn N X')
    (U' : SupportField G X') (Ω Ω' : ℕ → Finset (Site C.size)) (j i : ℕ) (A : Form1 N C.size)
    (ψ : Form0 N C.size) :
    (((q'.restrict hXX').move (C.spacing 0) hG A ψ).toPairData Ω j
        (SupportField.restrict X (U'.extend 1))).Agree
      ((q'.toPairData Ω' i U').move hG j (fun l ↦ C.toTorus (Ω l)) (C.toTorus X)
        (Form1.cast C.size_eq_N0 A) (Form0.castₗ C.size_eq_N0 ψ)) :=
  have h := toPairData_restrict_eqOn hXX' q' U' Ω Ω' j i
  (toPairData_move_agree hG _ _ Ω Ω j j A ψ).trans
    (PairData.move_agree hG j _ _ _ h.1 (fun ν y hy ↦ h.2.1 ν y hy.1) h.2.2)

end PairOn

/-! ### Upstream's kinds along agreeing data -/

section Kind

variable {S : SeqDom} {hG : G.LieInput} {Q : PairSetting hG S} {ρ : StepRadii}
  {𝓡 : Set (PairData S N)}

local notation "Torus" => Tor (ellT S.L S.mT)

omit [NeZero N] in
/-- **The configuration of upstream's moved datum lies in `G^c`** if that of the datum does and
the field lies in `𝔤^c`. -/
theorem PairData.move_Ub_mem {P : PairData S N} (hP : ∀ μ x, P.Ub μ x ∈ G.complexified) (j : ℕ)
    (Ω : ℕ → Set Torus) (X : Set Torus) {A : Form1 N (SequenceAverages.N0 S)}
    (hA : ∀ μ x, A μ x ∈ G.lieC) (ψ' : Form0 N (SequenceAverages.N0 S)) (μ : Fin 4)
    (x : Site (SequenceAverages.N0 S)) : (P.move hG j Ω X A ψ').Ub μ x ∈ G.complexified := by
  refine mul_mem ?_ (hP μ x)
  rw [← mul_smul]
  exact expU_I_mul_smul_mem_complexified hG _ (hA μ x)

/-- **The kind of upstream's moved data passes to agreeing data** (Core
`def:evaluation-pairs`(iii)): if `P` has a kind and agrees with a datum `P₀` of the large set at
the scale `n + 1`, then the move of `P` by a field of a move over `P₀` has a kind, and agrees with
the move of `P₀`; the gauge field of `P` lies in `G` and its configuration in `G^c` on the whole
lattice, and `4(L^{n+1} + 2) < N₀`. -/
theorem EvalKind.move_of_agree {P P₀ : PairData S N} (hk : EvalKind Q ρ 𝓡 P) (hP : P.Agree P₀)
    (hE : P₀.IsExplicit Q ρ .large) (hN : 4 * (S.L ^ P₀.j + 2) < SequenceAverages.N0 S)
    (hreal : ∀ μ x, P.U μ x ∈ G.carrier) (hpair : ∀ μ x, P.Ub μ x ∈ G.complexified) {n j : ℕ}
    {Ω : ℕ → Set Torus} {X : Set Torus} {A : Form1 N (SequenceAverages.N0 S)}
    {ψ' : Form0 N (SequenceAverages.N0 S)} (hPj : P₀.j = n + 1) (hjn : j ≤ n)
    (hΩ : ∀ i ≤ j, Ω i ⊆ P₀.Ω i) (hX : X ⊆ P₀.X) (hm : IsMoveField Q n X P₀.U (ρ.ρ₂ n) A ψ') :
    EvalKind Q ρ 𝓡 (P.move hG j Ω X A ψ') ∧
      (P.move hG j Ω X A ψ').Agree (P₀.move hG j Ω X A ψ') := by
  have hX' : X ⊆ P.X := hP.X_eq ▸ hX
  have hn : 4 * (S.L ^ n + 2) < SequenceAverages.N0 S := by
    have := Nat.pow_le_pow_right S.Lpos (show n ≤ P₀.j by omega)
    omega
  refine ⟨.moved hk (hE.congr hP.symm (by omega) hreal hpair) (hP.j_eq.trans hPj) hjn
    (by rw [hP.Ω_eq]; exact hΩ) hX'
    (hm.congr_config hn fun ν y hy ↦ (hP.U ν y ⟨hX' hy.1, hX' hy.2⟩).symm), hP.move hG j Ω hX' A ψ'⟩

end Kind

/-! ### The moved pairs of the constructions -/

/-- **The inductive step of upstream's kinds along the moved pairs of the constructions** (Core
`def:evaluation-pairs`(iii)): let `q'` be a complex pair on `X'` with the explicit conditions with
the radii `ρ⁺` at the scale `i + 1`, and `P` a datum with a kind of upstream's, agreeing with the
datum of `q'`, whose gauge field lies in `G` and whose configuration lies in `G^c`.  For a move `q`
of `q'|_X` by `(𝐀, ψ')` of the size `ρ_{2,i} ≤ c ρ_{0,i}`, upstream's move of `P` to `X` has a
kind, agrees with the datum of `q` (with the gauge field `U'|_X`), and has its gauge field in `G`
and its configuration in `G^c`: the invariant of the recursion along the formations. -/
theorem PairOn.evalKind_move_of_agree {P : PairSpaceParams N C G} {R : EvaluationRadii}
    {Cα c : ℝ} {𝓡 : Set (PairData C.seqDom N)} {X X' : Finset (Site C.size)} {q' : PairOn N X'}
    {U' : SupportField G X'} {Ω Ω' : ℕ → Finset (Site C.size)} {i j : ℕ} {q : PairOn N X}
    {A : Form1 N C.size} {ψ : Form0 N C.size} {Pd : PairData C.seqDom N} (hL : 7 ≤ C.L)
    (hi : i + 1 ≤ C.k) (hk : EvalKind P.setting.pair (R.toStepRadii P.β Cα c) 𝓡 Pd)
    (hPd : Pd.Agree (q'.toPairData Ω' (i + 1) U')) (hreal : ∀ μ x, Pd.U μ x ∈ G.carrier)
    (hpair : ∀ μ x, Pd.Ub μ x ∈ G.complexified)
    (hE : HasExplicitConditions P Ω' (R.plusBounds P.β (i + 1)) (i + 1) q' U')
    (hq : ∀ b, q'.U b ∈ G.complexified) (hJ : ∀ b, q'.J b ∈ G.lieC) (hij : j ≤ i)
    (hXX' : X ⊆ X') (hΩ : ∀ l ≤ j, Ω l ⊆ Ω' l)
    (hm : (q'.restrict hXX').IsMoveBy C P.setting.hG P.βd (R.ρ₂ i) i
      (SupportField.restrict X (U'.extend 1)) q A ψ)
    (hρ₂ : R.ρ₂ i ≤ c * R.ρ₀ i) :
    EvalKind P.setting.pair (R.toStepRadii P.β Cα c) 𝓡
        (Pd.move P.setting.hG j (fun l ↦ C.toTorus (Ω l)) (C.toTorus X)
          (Form1.cast C.size_eq_N0 A) (Form0.castₗ C.size_eq_N0 ψ)) ∧
      (Pd.move P.setting.hG j (fun l ↦ C.toTorus (Ω l)) (C.toTorus X)
          (Form1.cast C.size_eq_N0 A) (Form0.castₗ C.size_eq_N0 ψ)).Agree
        (q.toPairData Ω j (SupportField.restrict X (U'.extend 1))) ∧
      (∀ μ x, (Pd.move P.setting.hG j (fun l ↦ C.toTorus (Ω l)) (C.toTorus X)
          (Form1.cast C.size_eq_N0 A) (Form0.castₗ C.size_eq_N0 ψ)).U μ x ∈ G.carrier) ∧
      ∀ μ x, (Pd.move P.setting.hG j (fun l ↦ C.toTorus (Ω l)) (C.toTorus X)
          (Form1.cast C.size_eq_N0 A) (Form0.castₗ C.size_eq_N0 ψ)).Ub μ x ∈ G.complexified := by
  have hN : 4 * (C.seqDom.L ^ (i + 1) + 2) < SequenceAverages.N0 C.seqDom :=
    C.size_eq_N0 ▸ C.four_mul_pow_add_two_lt_size hL hi
  have hNi : 4 * (C.seqDom.L ^ i + 2) < SequenceAverages.N0 C.seqDom :=
    (Nat.mul_le_mul_left 4 (Nat.add_le_add_right
      (Nat.pow_le_pow_right C.seqDom.Lpos (Nat.le_succ i)) 2)).trans_lt hN
  have hE₀ := (PairOn.isExplicit_large_toPairData_iff (Ω := Ω') (j := i + 1) (U := U') (R := R)
    (Cα := Cα) (c := c) hq hJ).2 hE
  have hm₀ : IsMoveField P.setting.pair i (C.toTorus X)
      (((SupportField.restrict X (U'.extend 1)).extend 1).toConfig.cast C.size_eq_N0) (R.ρ₂ i)
      (Form1.cast C.size_eq_N0 A) (Form0.castₗ C.size_eq_N0 ψ) :=
    hm.isMoveField (DomainSeq.torus C.toScales C.eM C.eM_le_mT 1 0 (Nat.zero_le _))
      P.setting.pair (R.ρ₂_pos i).le
  have hm₁ := (hm₀.congr_config hNi
    (PairOn.toPairData_restrict_eqOn hXX' q' U' Ω Ω' j (i + 1)).2.2).mono hρ₂
  obtain ⟨hk', hag⟩ := hk.move_of_agree hPd hE₀ hN hreal hpair rfl hij
    (fun l hl ↦ Scales.toTorus_mono (hΩ l hl)) (Scales.toTorus_mono hXX') hm₁
  refine ⟨hk', hag.trans ?_, hreal, PairData.move_Ub_mem hpair _ _ _ hm₁.form_mem _⟩
  rw [hm.eq]
  exact (PairOn.toPairData_move_restrict_agree P.setting.hG hXX' q' U' Ω Ω' j (i + 1) A ψ).symm

end WilsonLoop

end CoreLean
