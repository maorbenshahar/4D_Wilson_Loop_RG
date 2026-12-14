import CoreLean.USE0
import CoreLean.WilsonLoop.Core.StepWalks
import CoreLean.BlockExtensionFinal
import CoreLean.MW4c0
import CoreLean.SBW64

/-!
# The numbers and the steps of the walk families, and upstream's hypotheses

The lemmas of the Core which give the walk families of a step (`lem:unit-form-walks`,
`lem:unit-second-entry`, `lem:unit-inverse-walks`, `thm:unit-lattice`(v)) require the numbers of
the local domains and of `thm:walks` small and the step as in the Core.  This file fixes these
conditions in the form of `Core/StepWalksExistence.lean` (`WalkNumbers.IsSmall`, `IsWalkStep`) and
derives from them the hypotheses in which upstream's statements of these lemmas
(`WalkFamilies.setting_exists`, `WalkFamilies.UnitFormWalksStatementT2`,
`WalkFamilies.UnitSecondEntryStatementT''`, `WalkFamilies.UnitLatticeVStatementT'`) take the step:
the walk sequence `retainedBaseReblock (oldSeq S n) m_w …` (upstream's `walkSeq`) with its
separation, upstream's `WalkSetting`, and the conditions on the sizes of the lattices.  It also
moves the families to smaller local domains and a smaller number `a_w`, so that a family given at
numbers chosen by upstream serves all numbers below them.

## Main definitions

* `CoreLean.WilsonLoop.WalkNumbers`, `WalkNumbers.IsSmall`: the numbers of the local domains and
  of `thm:walks`, and their smallness; `WalkNumbers.qGam`, `WalkNumbers.qGamX`: the local domains
  `𝔔_Γ`, `𝔔_{ΓX}` with these numbers.
* `CoreLean.WilsonLoop.IsWalkStep`: the conditions of the Core on a step.

## Main statements

* `IsWalkStep.walkBlock_le_walkR`, `IsWalkStep.le_walkR`,
  `IsWalkStep.four_mul_hS_add_four_le_nn`, `IsWalkStep.exists_walkSetting`: upstream's hypotheses
  on the walk sequence of a step.
* `WalkFamilies.qY_subset_of_le`, `WalkFamilies.qGam_subset_of_le`: `𝔔_Y` and `𝔔_Γ` are monotone
  in their numbers.
* `WalkNumbers.qGamX_subset_qGam'`: `𝔔_{ΓX} ⊆ 𝔔'_Γ`.
* `isStepCoord_iff`, `isWalkQuad_iff`: our settings and quadruples are upstream's `goodσ` and
  `good`.
* `IsDataFamilyOn.of_isWalkFamily`, `IsUnitFormWalks.of_isWalkFamily`: upstream's families of walk
  terms `(ω, b, K)`, with the conclusions of upstream's statements, as our families.
* `IsWalkQuad.mono`, `IsDataFamilyOn.mono`, `IsUnitFormWalks.mono`: the families on smaller local
  domains and with a smaller `a_w`.

## References

* Core, `def:step-setting`, `def:parameter-operators`(i), `def:unit-walks`, `lem:block-extension`,
  `thm:walks`, `lem:unit-form-walks`.
-/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal WalkFamilies RetainedUnit
  MultiscaleAverages

/-! ### The numbers of the walk families and the steps -/

/-- **The numbers of the local domains and of `thm:walks`** (Core, `def:unit-walks`,
`lem:block-extension`, `thm:walks`): `c_cube`, `c_E`, `c_Γ`, `c'_Γ` and `a_w`. -/
structure WalkNumbers where
  /-- `c_cube` of the local domains `𝔔_u`. -/
  ccube : ℝ
  /-- `c_E` of `𝔔_Y` (`lem:block-extension`). -/
  cE : ℝ
  /-- `c_Γ` of `𝔔_Γ` (`def:unit-walks`(i)). -/
  cGam : ℝ
  /-- `c'_Γ` of `𝔔'_Γ` (`def:unit-walks`(ii)). -/
  cGam' : ℝ
  /-- `a_w` of `thm:walks`. -/
  aw : ℝ

namespace WalkNumbers

/-- **The numbers are small**: `0 < c'_Γ ≤ c_Γ ≤ c_E ≤ c_cube ≤ c` and `0 < a_w ≤ a`. -/
structure IsSmall (d : WalkNumbers) (c a : ℝ) : Prop where
  /-- `0 < c'_Γ`. -/
  cGam'_pos : 0 < d.cGam'
  /-- `c'_Γ ≤ c_Γ`. -/
  cGam'_le : d.cGam' ≤ d.cGam
  /-- `c_Γ ≤ c_E`. -/
  cGam_le : d.cGam ≤ d.cE
  /-- `c_E ≤ c_cube`. -/
  cE_le : d.cE ≤ d.ccube
  /-- `c_cube ≤ c`. -/
  ccube_le : d.ccube ≤ c
  /-- `0 < a_w`. -/
  aw_pos : 0 < d.aw
  /-- `a_w ≤ a`. -/
  aw_le : d.aw ≤ a

/-- The numbers `c_cube = c_E = c_Γ = c'_Γ = c` and `a_w = a`. -/
def const (c a : ℝ) : WalkNumbers := ⟨c, c, c, c, a⟩

theorem isSmall_const {c a c' a' : ℝ} (hc : 0 < c) (hcc : c ≤ c') (ha : 0 < a) (haa : a ≤ a') :
    (const c a).IsSmall c' a' :=
  ⟨hc, le_rfl, le_rfl, le_rfl, hcc, ha, haa⟩

namespace IsSmall

variable {d : WalkNumbers} {c a : ℝ}

theorem mono (h : d.IsSmall c a) {c' a' : ℝ} (hc : c ≤ c') (ha : a ≤ a') : d.IsSmall c' a' :=
  { h with ccube_le := h.ccube_le.trans hc, aw_le := h.aw_le.trans ha }

theorem cE_le_of_le (h : d.IsSmall c a) : d.cE ≤ c :=
  h.cE_le.trans h.ccube_le

theorem cGam_le_of_le (h : d.IsSmall c a) : d.cGam ≤ c :=
  h.cGam_le.trans h.cE_le_of_le

end IsSmall

section Domains

variable {N : ℕ} {T : SeqDom}

/-- **`𝔔_Γ` with the numbers `d`** (upstream's `QGam`, `def:unit-walks`(i)), with `R_X = 50L`. -/
abbrev qGam (d : WalkNumbers) (G : GaugeGroup N) (hM : 12 ≤ T.L ^ T.mM) (hR : 12 * T.L ≤ T.R) :
    DomFamily (S := T) (hM := hM) (hR := hR) (N := N) :=
  QGam G d.ccube d.cE (50 * T.L) d.cGam

/-- **`𝔔_{ΓX}` with the numbers `d`** (upstream's `QGamXT`, `lem:unit-second-entry`), with
`R_X = 50L`, `R_W = 200L`, the scale `n` of the cubes `𝒟_n` and the numbers `γ`, `β` of
`𝔔^γ_v`.  The domains `𝔔^γ_v(□)` are upstream's `QvT`, which read the second entry on `□̃⁹` as
the Core's `lem:vertex-walks` does (upstream's `QGamX` is formed with `Qv`, which does not). -/
abbrev qGamX (d : WalkNumbers) (G : GaugeGroup N) (hM : 12 ≤ T.L ^ T.mM) (hR : 12 * T.L ≤ T.R)
    (n : ℕ) (γ β : ℝ) : DomFamily (S := T) (hM := hM) (hR := hR) (N := N) :=
  QGamXT G d.ccube d.cE (50 * T.L) d.cGam (200 * T.L) n d.cGam' γ β

/-- `𝔔_{ΓX} ⊆ 𝔔'_Γ`: with `IsWalkQuad.pair_qGam_of_subset_qGam'`, a quadruple of `𝔔_{ΓX}` gives
a pair `(𝐔, 0)` of `𝔔_Γ`. -/
theorem qGamX_subset_qGam' (d : WalkNumbers) (G : GaugeGroup N) (hM : 12 ≤ T.L ^ T.mM)
    (hR : 12 * T.L ≤ T.R) (n : ℕ) (γ β : ℝ) (q : Cube T hM hR) (r : ℕ) :
    d.qGamX G hM hR n γ β q r ⊆
      QGam' (hM := hM) (hR := hR) G d.ccube d.cE (50 * T.L) d.cGam (200 * T.L) n d.cGam' q r :=
  Set.inter_subset_left

end Domains

end WalkNumbers

/-- **The conditions of the Core on a step** (`def:step-setting`, `def:parameter-operators`(i),
`def:unit-walks`), for the walks with the block size `M_w = L^{m_w}`: the new sequence `S` has the
size `L`, the scale `n` is below `k` and `Ω_{n+2} = ∅`, the separation is `R ≥ 27`, the block size
`M = L^{m_M}` is at least `(20 + 2R_W)LM_w` with `R_W = 200L` and at least `ϱ`, and the separation
`27M/M_w` of the sequence of the walks is at least `R_w`.  (The Core's `20 M_w a_k < ℓ_𝕋` follows
from the bound on `M` and `m_M ≤ m_𝕋`.) -/
structure IsWalkStep (L mw : ℕ) (ϱ : ℝ) (Rw : ℕ) (S : SeqDom) (n : ℕ) : Prop where
  /-- The size of the sequence is `L`. -/
  L_eq : S.L = L
  /-- The scale is below `k`. -/
  lt_k : n < S.k
  /-- `Ω_{n+2} = ∅` (`def:step-setting`). -/
  Ω_eq_empty : S.Ω (n + 2) = ∅
  /-- The separation `R ≥ 27` (`def:step-setting`). -/
  le_R : 27 ≤ S.R
  /-- `M ≥ (20 + 2R_W)LM_w` (`def:parameter-operators`(i)). -/
  walkBlock_le : (20 + 2 * (200 * L)) * L * L ^ mw ≤ L ^ S.mM
  /-- `M ≥ ϱ`. -/
  le_blockSize : ϱ ≤ ((L ^ S.mM : ℕ) : ℝ)
  /-- The separation `27M/M_w` of the sequence of the walks is at least `R_w`. -/
  separation : Rw * L ^ mw ≤ 27 * L ^ S.mM

/-! ### Upstream's hypotheses on the walk sequence of a step -/

namespace IsWalkStep

variable {L mw : ℕ} {ϱ : ℝ} {Rw : ℕ} {S : SeqDom} {n : ℕ}

theorem mono (h : IsWalkStep L mw ϱ Rw S n) {ϱ' : ℝ} {Rw' : ℕ} (hϱ : ϱ' ≤ ϱ) (hRw : Rw' ≤ Rw) :
    IsWalkStep L mw ϱ' Rw' S n :=
  { h with
    le_blockSize := hϱ.trans h.le_blockSize
    separation := (Nat.mul_le_mul_right _ hRw).trans h.separation }

theorem three_le_L (h : IsWalkStep L mw ϱ Rw S n) : 3 ≤ L :=
  h.L_eq ▸ S.three_le_L

/-- The block size `M_w = L^{m_w}` of the walks is at most `M/L²`. -/
theorem add_two_le_mM (h : IsWalkStep L mw ϱ Rw S n) : mw + 2 ≤ S.mM := by
  have hL := h.three_le_L
  refine (Nat.pow_le_pow_iff_right (by omega : 1 < L)).1 (le_trans ?_ h.walkBlock_le)
  calc L ^ (mw + 2) = L * L * L ^ mw := by ring
    _ ≤ (20 + 2 * (200 * L)) * L * L ^ mw := by gcongr; omega

theorem mw_le_mM (h : IsWalkStep L mw ϱ Rw S n) : mw ≤ S.mM :=
  (Nat.le_add_right _ _).trans h.add_two_le_mM

theorem two_le_mT (h : IsWalkStep L mw ϱ Rw S n) : 2 ≤ S.mT :=
  ((Nat.le_add_left _ _).trans h.add_two_le_mM).trans S.mM_le

/-- `h_S = (L - 1)/2`, the half size of the blocks of the unit lattice. -/
theorem hS_eq (h : IsWalkStep L mw ϱ Rw S n) : hS S = (L - 1) / 2 := by
  rw [hS, h.L_eq]

/-- **The sizes `n_l = 2L^{m_𝕋 + k - l}` of the lattices are at least `4h + 4`** (upstream's
hypothesis `∀ l, 4 hS + 4 ≤ nn hS m_𝕋 k l` of the unit lattice; upstream's `WalkLocal.nn_ge_of`). -/
theorem four_mul_hS_add_four_le_nn (h : IsWalkStep L mw ϱ Rw S n) (l : ℕ) :
    4 * hS S + 4 ≤ nn (hS S) S.mT S.k l :=
  WalkLocal.nn_ge_of S S.three_le_L h.two_le_mT l

/-- `(20 + 2R_W)L ≤ M/M_w` with `R_W = 200L`. -/
theorem walkBlock_le_pow_sub (h : IsWalkStep L mw ϱ Rw S n) :
    (20 + 2 * (200 * L)) * L ≤ L ^ (S.mM - mw) := by
  have hL := h.three_le_L
  refine Nat.le_of_mul_le_mul_right ?_ (pow_pos (by omega : 0 < L) mw)
  rw [← pow_add, Nat.sub_add_cancel h.mw_le_mM]
  exact h.walkBlock_le

variable (hmw : mw ≤ (oldSeq S n).mM) (hC : RetainedBaseCells (oldSeq S n) mw)

/-- **The separation of the walk sequence** (upstream's hypothesis `27(20 + 2R_W)L ≤ R` of the
walks, `R_W = 200L`): the walk sequence `retainedBaseReblock (oldSeq S n) m_w …` has the separation
`R M/M_w ≥ 27(20 + 2R_W)L`. -/
theorem walkBlock_le_walkR (h : IsWalkStep L mw ϱ Rw S n) :
    27 * ((20 + 2 * (200 * L)) * L) ≤ (retainedBaseReblock (oldSeq S n) mw hmw hC).R := by
  change _ ≤ S.R * S.L ^ (S.mM - mw)
  rw [h.L_eq]
  exact Nat.mul_le_mul h.le_R h.walkBlock_le_pow_sub

/-- **The separation of the walk sequence is at least `R_w`.** -/
theorem le_walkR (h : IsWalkStep L mw ϱ Rw S n) :
    Rw ≤ (retainedBaseReblock (oldSeq S n) mw hmw hC).R := by
  change _ ≤ S.R * S.L ^ (S.mM - mw)
  have hL := h.three_le_L
  refine Nat.le_of_mul_le_mul_right ?_ (pow_pos (by omega : 0 < L) mw)
  rw [h.L_eq, mul_assoc, ← pow_add, Nat.sub_add_cancel h.mw_le_mM]
  exact h.separation.trans (Nat.mul_le_mul_right _ h.le_R)

/-- **The walk sequence of a step is in upstream's `WalkSetting`** (the setting of `thm:walks` as
upstream formalises it): for every reference sequence `R₀` of size `L` and all thresholds
`m₀, e₀, m_w, M⋆` of upstream's statements, there is a threshold of the exponent `m_w` of the walks
beyond which the walk sequence of every step as in the Core has numbers `m' + 1 ≤ e < m_w` with
`WalkSetting R₀ m₀ e₀ m_w M⋆`. -/
theorem exists_walkSetting (R₀ : SeqDom) (m₀ e₀ mwu : ℕ) (Mst : ℝ) :
    ∃ mw₀ : ℕ, ∀ {mw : ℕ} {ϱ : ℝ} {Rw : ℕ} {S : SeqDom} {n : ℕ}, mw₀ ≤ mw →
      IsWalkStep R₀.L mw ϱ Rw S n → ∀ (hmw : mw ≤ (oldSeq S n).mM)
      (hC : RetainedBaseCells (oldSeq S n) mw), ∃ e m' : ℕ, m' + 1 ≤ e ∧ e + 1 ≤ mw ∧
        WalkSetting R₀ m₀ e₀ mwu Mst (retainedBaseReblock (oldSeq S n) mw hmw hC) e m' := by
  have hL3 := R₀.three_le_L
  obtain ⟨k₀, hk₀⟩ := pow_unbounded_of_one_lt Mst
    (show (1 : ℝ) < R₀.L by exact_mod_cast (by omega : 1 < R₀.L))
  refine ⟨max (max e₀ (m₀ + 4) + 1) (max mwu k₀), fun {mw ϱ Rw S n} hmw₀ h hmw hC ↦ ?_⟩
  have hLpos : 0 < R₀.L := by omega
  refine ⟨max e₀ (m₀ + 4), m₀, by omega, by omega, h.L_eq, ?_, by omega, le_rfl, le_max_left _ _,
    by change mwu ≤ mw; omega, ?_, h.four_mul_hS_add_four_le_nn, ?_, ?_⟩
  · -- `10 M_w < L^{m_𝕋}`
    change 10 * S.L ^ mw < S.L ^ S.mT
    rw [h.L_eq]
    refine lt_of_lt_of_le ?_ (h.walkBlock_le.trans (Nat.pow_le_pow_right hLpos S.mM_le))
    have : 10 < (20 + 2 * (200 * R₀.L)) * R₀.L := by nlinarith only [hL3]
    exact Nat.mul_lt_mul_of_pos_right this (pow_pos hLpos mw)
  · -- `21L ≤ L^{e - m'}`
    change 21 * R₀.L ≤ S.L ^ (max e₀ (m₀ + 4) - m₀)
    rw [h.L_eq]
    calc 21 * R₀.L ≤ R₀.L ^ 3 * R₀.L := by
          have : 27 ≤ R₀.L ^ 3 := by
            calc 27 = 3 ^ 3 := by norm_num
              _ ≤ R₀.L ^ 3 := Nat.pow_le_pow_left hL3 3
          nlinarith only [this]
      _ = R₀.L ^ 4 := by ring
      _ ≤ R₀.L ^ (max e₀ (m₀ + 4) - m₀) := Nat.pow_le_pow_right hLpos (by omega)
  · -- `21 L M_w ≤ R M`
    have h21 : 21 * R₀.L ≤ (retainedBaseReblock (oldSeq S n) mw hmw hC).R :=
      le_trans (by nlinarith only [hL3]) (h.walkBlock_le_walkR hmw hC)
    change 21 * (S.L : ℝ) * (S.L : ℝ) ^ mw ≤
      (((retainedBaseReblock (oldSeq S n) mw hmw hC).R * S.L ^ mw : ℕ) : ℝ)
    rw [h.L_eq]
    exact_mod_cast Nat.mul_le_mul_right _ h21
  · -- `M⋆ ≤ M_w`
    change Mst ≤ (S.L : ℝ) ^ mw
    rw [h.L_eq]
    exact hk₀.le.trans (pow_le_pow_right₀ (by exact_mod_cast hLpos) (by omega))

end IsWalkStep

end CoreLean.WilsonLoop

/-! ### The local domains are monotone in their numbers -/

namespace CoreLean.WalkFamilies

open Lattices SeqDom SequenceAverages WalkBridge

variable {N : ℕ} {T : SeqDom} {hM : 12 ≤ T.L ^ T.mM} {hR : 12 * T.L ≤ T.R} (G : GaugeGroup N)

variable {ccube cE cGam ccube' cE' cGam' : ℝ}

/-- **`𝔔_Y` is monotone in its numbers** `c_cube` and `c_E` (`lem:block-extension`); upstream's
`QY_mono_cE` is the case of `c_E`. -/
theorem qY_subset_of_le (hc : ccube ≤ ccube') (hE : cE ≤ cE') (RX : ℕ) (q : Cube T hM hR)
    (r : ℕ) : QY (N := N) G ccube cE RX q r ⊆ QY G ccube' cE' RX q r := by
  intro Φ hΦ
  unfold QY at hΦ ⊢
  split_ifs at hΦ ⊢
  · exact ⟨qSmall_mono_c hc hΦ.1, qSmall_mono_c hE hΦ.2⟩
  · exact qSmall_mono_c hE hΦ
  · trivial

/-- **`𝔔_Γ` is monotone in its numbers** `c_cube`, `c_E` and `c_Γ` (`def:unit-walks`(i));
upstream's `qGam_mono` is the case of `c_E` and `c_Γ`. -/
theorem qGam_subset_of_le (hc : ccube ≤ ccube') (hE : cE ≤ cE') (hΓ : cGam ≤ cGam') (RX : ℕ)
    (q : Cube T hM hR) (r : ℕ) :
    QGam (N := N) G ccube cE RX cGam q r ⊆ QGam G ccube' cE' RX cGam' q r := by
  intro Φ hΦ
  unfold QGam at hΦ ⊢
  split_ifs at hΦ ⊢
  · exact ⟨qY_subset_of_le G hc hE RX q 0 hΦ.1, qSmall_mono_c hΓ hΦ.2⟩
  · exact qY_subset_of_le G hc hE RX q r hΦ

end CoreLean.WalkFamilies

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal WalkFamilies RetainedUnit
  MultiscaleAverages

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) {S : SeqDom} {n mw : ℕ}
  {hmw : mw ≤ S.mM} {hC : RetainedBaseCells (oldSeq S n) mw}
  {hM : 12 ≤ (retainedBaseReblock (oldSeq S n) mw hmw hC).L ^
    (retainedBaseReblock (oldSeq S n) mw hmw hC).mM}
  {hR : 12 * (retainedBaseReblock (oldSeq S n) mw hmw hC).L ≤
    (retainedBaseReblock (oldSeq S n) mw hmw hC).R}
  {hD : GridDirichlet (retainedBaseReblock (oldSeq S n) mw hmw hC) hM hR Set.univ} {RW : ℕ}
  {𝔔 𝔔' : DomFamily (S := retainedBaseReblock (oldSeq S n) mw hmw hC) (hM := hM) (hR := hR)
    (N := N)} {aw aw' : ℝ}

/-! ### Upstream's families of walk terms as our families -/

omit [NeZero N] in
/-- **A coordinate setting of the step is upstream's setting of `Γ_S`** (the condition `goodσ` of
upstream's statements, `WalkFamilies.UnitFormWalksStatementT2`, `WalkFamilies.setting_exists`). -/
theorem isStepCoord_iff {rM : ℝ} {U : Config N (nn (hS S) S.mT S.k 0)}
    {σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n} :
    IsStepCoord S n rM U σ ↔ σ.Vref = Vq (hS S) S.mT S.k U n ∧ (∀ c, c ∈ σ.cset ↔ c ∈ cO S n) ∧
      ∀ b, b ∈ σ.bset ↔ b ∈ bOext S n :=
  Iff.rfl

omit [NeZero N] in
/-- **A quadruple as in `thm:walks` is upstream's good quadruple** (the condition `good` of
upstream's statements: admissible for `𝔔` on the torus, with the configuration as in
`thm:walks`). -/
theorem isWalkQuad_iff {Φ : Quad (retainedBaseReblock (oldSeq S n) mw hmw hC) N} :
    IsWalkQuad G hD RW 𝔔 aw Φ ↔ WalkFamilies.Admissible hD RW 𝔔 Set.univ Φ ∧
      WalkConfig G (retainedBaseReblock (oldSeq S n) mw hmw hC) Set.univ aw Φ.U :=
  Iff.rfl

/-- **The data projection `π` takes its values in the data with values in `𝔤^c`.** -/
theorem projD_mem_lieCData (T : SeqDom) (μ : LBond T → Matrix (Fin N) (Fin N) ℂ) :
    projD hG T μ ∈ lieCData hG T :=
  mem_lieCData.2 fun c ↦ by rw [projD_apply]; exact proj_mem hG (μ c)

variable {Sb : Set (Fin 4 × Site (nn (hS S) S.mT S.k n))} {I : Type}
  {ω : I → RWalk hD RW} {b : I → ℝ}
  {K : I → Quad (retainedBaseReblock (oldSeq S n) mw hmw hC) N →
    (LBond (retainedBaseReblock (oldSeq S n) mw hmw hC) → Matrix (Fin N) (Fin N) ℂ) →L[ℂ]
      (LBond (retainedBaseReblock (oldSeq S n) mw hmw hC) → Matrix (Fin N) (Fin N) ℂ)}

/-- **Upstream's family of walk terms on the data on `S`** (the form of the conclusions of
upstream's `lem:unit-form-walks`, `WalkFamilies.UnitFormWalksStatementT2`(i)): a family `(ω, b, K)`
on `𝔔` from data to data with the constants `(B, 0, δ)`, compressed by `1_S`, whose terms are fixed
by the data projection `π`, is a family on the data on `S` (`IsDataFamilyOn`): `π` takes its values
in the data with values in `𝔤^c`. -/
theorem IsDataFamilyOn.of_isWalkFamily {B δ : ℝ}
    (hF : IsWalkFamily G (dataKind _) (dataKind _) 𝔔 B 0 δ ω b K)
    (hR : ∀ ι Φ, (restrS S n Sb).comp (K ι Φ) = K ι Φ ∧ (K ι Φ).comp (restrS S n Sb) = K ι Φ)
    (hπ : ∀ ι Φ, (projD hG _).comp (K ι Φ) = K ι Φ) :
    IsDataFamilyOn hG Sb 𝔔 B δ (⟨I, ω, b, K⟩ : DataFamily hD RW N) where
  isFamily := hF
  mapsToOn ι Φ _ μ _ := by
    have h := projD_mem_lieCData hG _ (K ι Φ μ)
    rw [← ContinuousLinearMap.comp_apply, hπ ι Φ] at h
    exact mem_lieCData.2 (mem_lieCData.1 h)
  isCompressedBy := hR

/-- **Upstream's family of `Γ_S(𝐔, 0)` is a family of `lem:unit-form-walks`(i)** (the conclusions
(i) of upstream's `WalkFamilies.UnitFormWalksStatementT2`, with the radii `0` and `R_X` of the
Core): a family on the data on `S` (`IsDataFamilyOn.of_isWalkFamily`) whose terms do not depend on
the second entry, whose walks have the radii `0` and `R_X`, which is an expansion of `Γ_S(𝐔, 0)` at
the good quadruples and settings, and whose entries are bounded as in the Core. -/
theorem IsUnitFormWalks.of_isWalkFamily {RX : ℕ} {rM CU δU : ℝ}
    (hF : IsWalkFamily G (dataKind _) (dataKind _) 𝔔 CU 0 δU ω b K)
    (hind : ∀ ι Φ Φ', Φ.U = Φ'.U → K ι Φ = K ι Φ')
    (hrad : ∀ ι, ∀ q ∈ (ω ι).cubes, q.2 = 0 ∨ q.2 = RX)
    (hR : ∀ ι Φ, (restrS S n Sb).comp (K ι Φ) = K ι Φ ∧ (K ι Φ).comp (restrS S n Sb) = K ι Φ)
    (hπ : ∀ ι Φ, (projD hG _).comp (K ι Φ) = K ι Φ)
    (hexp : ∀ Φ, IsWalkQuad G hD RW 𝔔 aw Φ → ∀ σ, IsStepCoord S n rM Φ.U σ →
      IsWalkExpansion K Φ (GammaS hG S n Set.univ Φ.U 0 σ Sb))
    (hent : ∀ ι Φ, WalkFamilies.Admissible hD RW 𝔔 (ω ι).X Φ → ∀ c c' Z,
      ‖entry (K ι Φ) c c' Z‖ ≤ b ι * Real.exp (-(δU * (ω ι).dist (cm c) (cm c'))) * ‖Z‖) :
    IsUnitFormWalks hG Sb RX 𝔔 aw rM CU δU (⟨I, ω, b, K⟩ : DataFamily hD RW N) where
  toIsDataFamilyOn := .of_isWalkFamily hG hF hR hπ
  term_eq := hind
  radius := hrad
  isExpansion _ hU σ hσ := hexp _ hU σ hσ
  entry_le ι Φ hΦ c c' Z _ := hent ι Φ hΦ c c' Z

/-! ### Smaller local domains and a smaller `a_w` -/

omit [NeZero N] in
/-- **A quadruple as in `thm:walks` for smaller local domains and a smaller `a_w`** is one for the
larger ones. -/
theorem IsWalkQuad.mono {Φ : Quad (retainedBaseReblock (oldSeq S n) mw hmw hC) N}
    (h : IsWalkQuad G hD RW 𝔔 aw Φ) (h𝔔 : ∀ q r, 𝔔 q r ⊆ 𝔔' q r) (haw : aw ≤ aw') :
    IsWalkQuad G hD RW 𝔔' aw' Φ :=
  ⟨h.1.of_sub h𝔔, walkConfig_mono haw h.2⟩

variable {F : DataFamily hD RW N}

omit [NeZero N] in
/-- **A family on the data on `S` is one on smaller local domains**, with the same constants
(upstream's `IsWalkFamily.mono_dom`). -/
theorem IsDataFamilyOn.mono {B δ : ℝ} (h : IsDataFamilyOn hG Sb 𝔔' B δ F)
    (h𝔔 : ∀ q r, 𝔔 q r ⊆ 𝔔' q r) : IsDataFamilyOn hG Sb 𝔔 B δ F where
  isFamily := IsWalkFamily.mono_dom h.isFamily h𝔔
  mapsToOn ι Φ hΦ := h.mapsToOn ι Φ (hΦ.of_sub h𝔔)
  isCompressedBy := h.isCompressedBy

/-- **A family of `lem:unit-form-walks`(i) is one on smaller local domains and with a smaller
`a_w`**, with the same constants: its expansion is required at fewer pairs. -/
theorem IsUnitFormWalks.mono {RX : ℕ} {rM CU δU : ℝ}
    (h : IsUnitFormWalks hG Sb RX 𝔔' aw' rM CU δU F) (h𝔔 : ∀ q r, 𝔔 q r ⊆ 𝔔' q r)
    (haw : aw ≤ aw') : IsUnitFormWalks hG Sb RX 𝔔 aw rM CU δU F where
  toIsDataFamilyOn := h.toIsDataFamilyOn.mono hG h𝔔
  term_eq := h.term_eq
  radius := h.radius
  isExpansion U hU := h.isExpansion U (hU.mono h𝔔 haw)
  entry_le ι Φ hΦ := h.entry_le ι Φ (hΦ.of_sub h𝔔)

end CoreLean.WilsonLoop
