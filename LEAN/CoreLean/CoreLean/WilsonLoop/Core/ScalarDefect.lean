module

public import CoreLean.WilsonLoop.Core.TwoLocalSequences
public import CoreLean.WilsonLoop.Core.SmallFieldNormGauge
public import CoreLean.CubeGeometry
public import CoreLean.SFFarTerm
public import CoreLean.WalkSmall
public import CoreLean.WalkHloc

/-!
# The averaging part of the scalar defect

## Main definitions and statements

* `shellSource` puts arbitrary scalar coefficients on the layers of the constraint form.
* `averagingDefect_eq` identifies the source of the difference of the two constraint forms.
* `shellNorm` uses the covariant Hölder number, already scaled by the shell spacing.
* `cubeShift_dir` identifies the cutoff of a walk cube. The full
  `exists_scalarDefect_sources` remains open.

## Implementation notes and references

Supplement `prop:scalar-defect`, [WL] `eq:shell-norm`, `eq:defect-sources`.
We index the estimates by B, so that the extra shell is zero and A's shell zero is one.
The averages use the concrete logarithm of the Core's fine model.
-/

@[expose] public section

noncomputable section

open scoped Matrix.Norms.L2Operator

namespace CoreLean

open Lattices SequenceAverages SequenceIndex MultiscaleAverages ConcretePairing PairConcrete
  SFBounds SmallFieldBlocks SmallFieldDecay RetainedSmallField

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "logM" => fun W : (Matrix (Fin N) (Fin N) ℂ)ˣ ↦ LogM (W : Mat)

namespace SequenceOperators

variable (S : SeqDom) (inN : (Matrix (Fin N) (Fin N) ℂ)ˣ → Prop)
  (log : (Matrix (Fin N) (Fin N) ℂ)ˣ → Matrix (Fin N) (Fin N) ℂ)
  (U : Config N (SequenceAverages.N0 S)) (w : ℕ → ℝ)

/-- The source `Q'ᵀ (w ℓ⁻²) Q' v` for layer coefficients `w` (Supplement `prop:scalar-defect`). -/
def shellSource (v : Form0 N (SequenceAverages.N0 S)) : Form0 N (SequenceAverages.N0 S) :=
  QpseqStar S inN log U fun y ↦
    ((w y.1.1 : ℂ) * ((y.ay : ℂ) ^ 2)⁻¹) • Qpseq S inN log U v y

/-- Core `eq:constraint-forms` with arbitrary coefficients and two arguments. -/
theorem pairForm0_shellSource (f v : Form0 N (SequenceAverages.N0 S)) :
    pairForm0 (aC S) f (shellSource S inN log U w v) =
      ∑ y : BPt S, (w y.1.1 : ℂ) * (y.ay : ℂ) ^ 2 *
        ntr (Qpseq S inN log U f y * Qpseq S inN log U v y) := by
  rw [wpair_symm, shellSource, QpseqStar_spec]
  simp only [pairB, CriticalConcrete.pairF, wpair_apply, smul_mul_assoc, ntr_smul]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  have hy := Complex.ofReal_ne_zero.mpr y.ay_pos.ne'
  rw [ntr_mul_comm]
  push_cast
  field_simp

/-- The scalar bilinear constraint form, Core `eq:constraint-forms`. -/
theorem constraintOp0_bilinear (aa : ℝ) (f v : Form0 N (SequenceAverages.N0 S)) :
    pairForm0 (aC S) f (constraintOp0 S inN log U aa v) =
      ∑ y : BPt S, (aseq aa S.L y.1.1 : ℂ) * (y.ay : ℂ) ^ 2 *
        ntr (Qpseq S inN log U f y * Qpseq S inN log U v y) := by
  exact pairForm0_shellSource S inN log U (aseq aa S.L) f v

/-- The signed coefficients in B's indices (Supplement `prop:scalar-defect`). -/
def averagingCoeff (aa : ℝ) (L : ℕ) : ℕ → ℝ
  | 0 => -aa
  | n + 1 => aseq aa L n - aseq aa L (n + 1)

end SequenceOperators

open SequenceOperators

namespace Lattices.SeqDom.IsLocalShift

variable {A : SeqDom} (s : A.IsLocalShift) (U : Config N (SequenceAverages.N0 s.fine))

/-- The first scalar average with A's Dirichlet cutoff (Supplement `def:two-local-sequences`). -/
def restrictQp (v : Form0 N (SequenceAverages.N0 s.fine)) : Form0 N (SequenceAverages.N0 A) :=
  s.dir.indicator (firstQp U v)

/-- A's unused points on its zeroth layer give no terms (Supplement `prop:scalar-defect`). -/
theorem Qpseq_restrictQp_eq_zero (v : Form0 N (SequenceAverages.N0 s.fine))
    (y : BPt A) (hy : y.1.2 ∉ s.E) :
    Qpseq A (fun _ ↦ True) logM (firstAverage (fun _ ↦ True) logM U)
      (s.restrictQp U v) y = 0 := by
  have h : y.1.1 = 0 := Nat.eq_zero_of_not_pos fun hp ↦
    hy (s.sub (A.Ω_anti hp y.2.2.1.1))
  rw [Qpseq_scale_zero _ _ _ _ _ _ h, restrictQp]
  apply Set.indicator_of_notMem
  change A.ef (crd A 0 y.1.2) ∉ s.E
  rwa [show A.ef (crd A 0 y.1.2) = y.1.2 from
    RetainedGauge.levelPoint_crd A (Nat.zero_le _) (T_zero_of_mem A y.2.2.1.2)]

/-- The averaging part of Supplement `prop:scalar-defect`, as an identity on all forms. -/
theorem averagingDefect_eq (aa : ℝ) (f v : Form0 N (SequenceAverages.N0 s.fine)) :
    pairForm0 (aC A) (s.restrictQp U f)
        (constraintOp0 A (fun _ ↦ True) logM (firstAverage (fun _ ↦ True) logM U)
          aa (s.restrictQp U v)) -
      pairForm0 (aC s.fine) f (constraintOp0 s.fine (fun _ ↦ True) logM U aa v) =
      pairForm0 (aC s.fine) f
        (shellSource s.fine (fun _ ↦ True) logM U (averagingCoeff aa A.L) v) := by
  rw [constraintOp0_bilinear, constraintOp0_bilinear, pairForm0_shellSource,
    sub_eq_iff_eq_add, ← Finset.sum_add_distrib]
  apply s.sum_shift
  · intro y hy
    simp [s.Qpseq_restrictQp_eq_zero U f y hy, ntr]
  · intro y hy
    simp [hy, averagingCoeff, aseq]
  · intro y hy
    rw [s.Qpseq_shift U f y hy, s.Qpseq_shift U v y hy, s.ay_shift]
    simp only [shift, averagingCoeff, fine, restrictQp, Complex.ofReal_sub]
    ring

end Lattices.SeqDom.IsLocalShift

namespace SequenceOperators

variable (S : SeqDom) (U : Config N (SequenceAverages.N0 S)) (β : ℝ)
  (v : Form0 N (SequenceAverages.N0 S)) (j : ℕ)

/-- [WL] `eq:shell-norm` on any set of sites. The weight in Core `eq:holder` includes the spacing to
the power β, since the distance is divided by the spacing before taking the quotient. -/
def shellNorm (X : Set (Site (SequenceAverages.N0 S))) : ℝ :=
  supOn (fun p : Fin 4 × Site (SequenceAverages.N0 S) ↦ p.2 ∈ X)
    (fun p ↦ (sp S.L S.k j)⁻¹ * ‖v p.2‖ + ‖D0 (aC S) U v p.1 p.2‖) +
  holderNormOn S.L j U β (D0 (aC S) U v) (fun _ x z ↦ x ∈ X ∧ z ∈ X)

variable {X Y : Set (Site (SequenceAverages.N0 S))}

/-- Nonnegativity of [WL] `eq:shell-norm`. -/
theorem shellNorm_nonneg : 0 ≤ shellNorm S U β v j X := by
  have := sp_pos (k := S.k) S.Lpos j
  exact add_nonneg (supOn_nonneg fun _ ↦ by positivity) holderNormOn_nonneg

/-- Enlarging the set of blocks increases the norm of [WL] `eq:shell-norm`. -/
theorem shellNorm_mono (h : X ⊆ Y) : shellNorm S U β v j X ≤ shellNorm S U β v j Y := by
  have := sp_pos (k := S.k) S.Lpos j
  apply add_le_add
  · refine (supOn_le_iff (supOn_nonneg fun _ ↦ by positivity)).mpr fun p hp ↦ ?_
    apply le_supOn (a := p)
    exact h hp
  · refine (holderNormOn_le_iff holderNormOn_nonneg).mpr fun i x z γ hx ↦ ?_
    exact (holderNormOn_le_iff holderNormOn_nonneg).mp le_rfl i x z γ ⟨h hx.1, h hx.2⟩

/-- Invariance of [WL] `eq:shell-norm` under a unitary gauge. -/
theorem shellNorm_gauge (X : Set (Site (SequenceAverages.N0 S)))
    (u : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ)
    (hu : ∀ x, (u x : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ) :
    shellNorm S (U.gauge u) β (AdF0 u v) j X = shellNorm S U β v j X := by
  rw [shellNorm, shellNorm, D0_gauge]
  simp only [AdF0, AdF1, SupportCont.opNorm_Ad_unitary (hu _)]
  exact congrArg (_ + ·) (holderNormOn_gauge_of_unitary S.L j U β (D0 (aC S) U v)
    (u := u) (P := fun _ x z ↦ x ∈ X ∧ z ∈ X) fun _ x _ _ ↦ hu x)

/-- Blocks within weighted distance `8L` in [WL] `eq:shell-norm`. -/
def shellSites (y : Site (SequenceAverages.N0 S)) : Set (Site (SequenceAverages.N0 S)) :=
  {x | ∃ z ∈ detB S.toDomSeq, S.dF y z ≤ 8 * S.L ∧ x ∈ Blk S.toDomSeq (S.toDomSeq.sc z) z}

/-- The zeroth order estimate from [WL] `eq:shell-norm`. -/
theorem norm_le_mul_shellNorm {x : Site (SequenceAverages.N0 S)} (hx : x ∈ X) :
    ‖v x‖ ≤ sp S.L S.k j * shellNorm S U β v j X := by
  rw [← inv_mul_le_iff₀ (sp_pos S.Lpos j), shellNorm]
  refine le_add_of_le_of_nonneg ?_ holderNormOn_nonneg
  generalize h : (fun p : Fin 4 × Site (SequenceAverages.N0 S) ↦
    (sp S.L S.k j)⁻¹ * ‖v p.2‖ + ‖D0 (aC S) U v p.1 p.2‖) = F
  refine le_trans ?_ (le_supOn (a := ((0 : Fin 4), x)) (f := F) (P := fun p ↦ p.2 ∈ X) hx)
  rw [← h]
  exact le_add_of_nonneg_right (norm_nonneg _)

/-- The block mean contracts the supremum for isometric transports
(Supplement `prop:scalar-defect`). -/
theorem norm_avgW_le_of_unitary {y : Site (SequenceAverages.N0 S)} (hy : y ∈ detB S.toDomSeq)
    (hW : ∀ z ∈ Blk S.toDomSeq (S.toDomSeq.sc y) y,
      (Wf S U y z : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ)
    {b : ℝ} (hb : ∀ z ∈ Blk S.toDomSeq (S.toDomSeq.sc y) y, ‖v z‖ ≤ b) :
    ‖avgW S.toDomSeq (Wf S U) y v‖ ≤ b := by
  have hL : (0 : ℝ) < S.L := by exact_mod_cast S.Lpos
  rw [avgW_blk _ _ hy, norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    SeqDom.toDomSeq_L, abs_of_pos (by positivity), inv_mul_le_iff₀ (by positivity)]
  rw [← card_Blk S hy, ← nsmul_eq_mul, ← Finset.sum_const]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun z hz ↦ ?_)
  rw [SupportCont.opNorm_Ad_unitary (hW z hz)]
  exact hb z hz

/-- Averaging and lifting cost no factor for unitary transports on the block
(Supplement `prop:scalar-defect`, averaging part). -/
theorem norm_shellSource_le [NeZero N] (w : ℕ → ℝ) {y x : Site (SequenceAverages.N0 S)}
    (hy : y ∈ detB S.toDomSeq) (hx : x ∈ Blk S.toDomSeq (S.toDomSeq.sc y) y)
    (hW : ∀ z ∈ Blk S.toDomSeq (S.toDomSeq.sc y) y,
      (Wf S U y z : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ) :
    (toBP S y hy).ay * ‖shellSource S (fun _ ↦ True) logM U w v x‖ ≤
      |w (S.toDomSeq.sc y)| * shellNorm S U β v (S.toDomSeq.sc y) (shellSites S y) := by
  have he := (toBP S y hy).ay_pos
  have havg : ‖avgW S.toDomSeq (Wf S U) y v‖ ≤
      (toBP S y hy).ay * shellNorm S U β v (S.toDomSeq.sc y) (shellSites S y) := by
    refine norm_avgW_le_of_unitary S U v hy hW fun z hz ↦ ?_
    exact norm_le_mul_shellNorm S U β v _ (X := shellSites S y)
      ⟨y, hy, by rw [S.dF_self]; positivity, hz⟩
  rw [shellSource, QpseqStar_eq, QpStar, (sc_mem_blk _ hy hx).2, extB, dite_eq_left hy,
    SupportCont.opNorm_Ad_unitary (SupportCont.unitary_inv (hW x hx)), norm_smul,
    Qpseq_toBP S U v hy, norm_mul, norm_inv, norm_pow, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos he]
  change _ ≤ |w (toBP S y hy).1.1| * _
  apply le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left havg
    (by positivity)) he.le)
  exact le_of_eq (by field_simp)

/-- Sharp shell factor of Supplement `prop:scalar-defect` for the averaging part. -/
def averagingRate (L : ℕ) : ℕ → ℝ
  | 0 => 1
  | 1 => 0
  | n + 2 => ((L : ℝ) ^ (2 * (n + 1)))⁻¹

/-- The coefficient estimate of Supplement `lem:two-run-averages`(iv), in B's indices. -/
theorem abs_averagingCoeff_le {aa : ℝ} (ha : 0 < aa) (L n : ℕ) :
    |averagingCoeff aa L n| ≤ aa * averagingRate L n := by
  match n with
  | 0 => simp [averagingCoeff, averagingRate, abs_of_pos ha]
  | 1 => simp [averagingCoeff, averagingRate, aseq]
  | n + 2 =>
    rw [averagingCoeff, abs_of_nonneg (sub_nonneg.mpr (aseq_succ_le ha _ _)), averagingRate]
    exact (aseq_sub_aseq_succ_le ha L _).trans
      (mul_le_mul_of_nonneg_right (aseq_le ha _ _) (by positivity))

/-- Supplement `prop:scalar-defect`, the bound for the source in `averagingDefect_eq`. -/
theorem norm_averagingSource_le [NeZero N] {aa : ℝ} (ha : 0 < aa)
    {y x : Site (SequenceAverages.N0 S)} (hy : y ∈ detB S.toDomSeq)
    (hx : x ∈ Blk S.toDomSeq (S.toDomSeq.sc y) y)
    (hW : ∀ z ∈ Blk S.toDomSeq (S.toDomSeq.sc y) y,
      (Wf S U y z : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ) :
    (toBP S y hy).ay * ‖shellSource S (fun _ ↦ True) logM U (averagingCoeff aa S.L) v x‖ ≤
      aa * averagingRate S.L (S.toDomSeq.sc y) *
        shellNorm S U β v (S.toDomSeq.sc y) (shellSites S y) := by
  exact (norm_shellSource_le S U β v _ hy hx hW).trans
    (mul_le_mul_of_nonneg_right (abs_averagingCoeff_le ha _ _) (shellNorm_nonneg ..))

end SequenceOperators

open WalkLocal

namespace Lattices.SeqDom.IsLocalShift

variable {S : SeqDom} (s : S.IsLocalShift) {e m' : ℕ} (r : ℕ) (hme : m' + 1 ≤ e)
  (heM : e + 1 ≤ S.mM) {j : ℕ} (hj : j ≤ S.k) (c : Tor (ellT S.L S.mT))

local notation "LA" => cubeSpec S e m' r hme heM j hj c
local notation "LB" => cubeSpec s.fine e m' r hme heM (j + 1) (Nat.succ_le_succ hj) c

/-- The radii of the two sequences agree ([WL] `eq:local-sequence`). -/
theorem cubeSpec_ρ_succ (n : ℕ) : (LB).ρ (n + 1) = (LA).ρ n := by
  simp only [cubeSpec, sM, fine, ← Finset.sum_Ico_add' _ n j 1, S.sp_shift]

/-- The grid sides of the local sequences agree (Supplement `def:two-local-sequences`). -/
theorem cubeSpec_sl_succ (n : ℕ) : (LB).sl (n + 1) = (LA).sl n := by
  simp only [LocalSpec.sl, cubeSpec, fine, S.sp_shift]

/-- Positive domains of the same cube in both runs ([WL] `eq:shared-shells`). -/
theorem cubeSpec_Ω_succ (hj₀ : 0 < j) {n : ℕ} (hn : 0 < n) :
    (LB).Ωl (n + 1) = (LA).Ωl n := by
  rw [LocalSpec.Ωl_of_ne _ (Nat.succ_ne_zero _), LocalSpec.Ωl_of_ne _ hn.ne',
    s.cubeSpec_sl_succ r hme heM hj c n]
  have hρ₁ : (LB).ρ1 = (LA).ρ1 := by simp only [cubeSpec, sM, fine, S.sp_shift]
  congr 1
  rw [LocalSpec.tgt, LocalSpec.tgt, show (LB).j = j + 1 from rfl, show (LA).j = j from rfl,
    s.cubeSpec_ρ_succ r hme heM hj c n, s.cubeSpec_ρ_succ r hme heM hj c j, hρ₁,
    s.Ω_succ hj₀, s.Ω_succ (Nat.succ_pos j)]
  simp only [Nat.succ_eq_add_one, Nat.add_lt_add_iff_right, Nat.add_right_cancel_iff]
  rfl

/-- Shift of the local sequences of a shared cube (Supplement `def:two-local-sequences`(i)).
`cubeLoc` is `cubeSpec` with the centre of a walk cube. -/
def cubeShift (hj₀ : 0 < j) : (LA).toSeqDom.IsLocalShift where
  E := (LB).Ωl 1
  sub := by
    change (LA).Ωl 1 ⊆ _
    rw [← s.cubeSpec_Ω_succ r hme heM hj c hj₀ one_pos]
    exact (LB).toSeqDom.Ω_succ 1
  cells := by
    have h := (LB).toSeqDom.cubes 1 le_rfl (Nat.succ_pos _)
    simpa only [LocalSpec.toSeqDom, fine, S.sp_shift, cubeSpec] using h
  sep := by
    intro hk
    change 0 < S.k at hk
    have h := (LB).toSeqDom.sep 1 le_rfl (Nat.succ_lt_succ hk)
    change _ → ((LA).Ωl 1).Nonempty → _ < setDist _ ((LA).Ωl 1)
    rw [← s.cubeSpec_Ω_succ r hme heM hj c hj₀ one_pos]
    simpa only [LocalSpec.toSeqDom, fine, S.sp_shift, cubeSpec] using h

/-- Run B really is the `cubeSpec` of the same centre at the next scale. -/
theorem cubeShift_fine (hj₀ : 0 < j) :
    (s.cubeShift r hme heM hj c hj₀).fine = (LB).toSeqDom := by
  refine (SeqDom.mk.injEq ..).mpr ⟨rfl, rfl, rfl, rfl, rfl, heq_of_eq ?_⟩
  funext n
  match n with
  | 0 => rfl
  | 1 => rfl
  | n + 2 => exact (s.cubeSpec_Ω_succ r hme heM hj c hj₀ (Nat.succ_pos n)).symm

/-- A closed cube centred at a grid corner with integral radius is a union of grid cells
([WL] `eq:local-sequence`). -/
theorem _root_.CoreLean.WalkLocal.cellUnion_ball_corner {p a : ℝ} (ha : 0 < a) {z : Tor p}
    (hz : ∀ ν, CubeGeometry.IsCornerC p a (z ν)) (R : ℕ) :
    cellUnion a (Metric.closedBall z ((R + 1) * a)) =
      Metric.closedBall z ((R + 1) * a) := by
  refine Set.Subset.antisymm (cellUnion_subset _ _) fun x hx ↦ ?_
  rw [Metric.mem_closedBall, dist_eq_norm] at hx
  choose g hg hxg hgz using fun ν ↦ CubeGeometry.coord_cover ha (hz ν) R
    (t := x ν) ((coord_le (x - z) ν).trans hx)
  refine Set.mem_iUnion₂.mpr ⟨g, ⟨hg, ?_⟩, mem_cell.mpr
    ((pi_norm_le_iff_of_nonneg (by positivity)).mpr hxg)⟩
  intro y hy
  rw [Metric.mem_closedBall, dist_eq_norm]
  have h : ‖g - z‖ ≤ (R + 1 / 2) * a := (pi_norm_le_iff_of_nonneg (by positivity)).mpr hgz
  exact (norm_sub_le_norm_sub_add_norm_sub y g z).trans (by linarith [mem_cell.mp hy])

/-- The index one domain of B restricted to A's sites is `cubeDir` ([WL] `eq:shared-shells`).
The faces are at half-odd multiples of the cell side, so no site is on one. -/
theorem cubeShift_dir (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
    {q : (WalkBridge.toScales S hM hR).Idx} (hq : (WalkBridge.toDomains S hM hR).InD q)
    (hq₀ : 0 < q.1.val) :
    (s.cubeShift r hme heM (isWalkCube_of_InD hM hR hq).hj
      (cubeC (S := S) hM hR (q := q)) hq₀).dir =
      cubeDir hM hR hme heM (r := r) hq := by
  let j := q.1.val
  let z := cubeC hM hR (q := q)
  let l := cubeLoc hM hR hme heM (r := r) hq
  let K := S.L ^ (S.mM - m' + j)
  have hside : sM S j = (K : ℝ) * l.sl 0 := by
    have hpow : (S.L : ℝ) ^ (S.mM - m' + j) * S.L ^ m' =
        (S.L : ℝ) ^ S.mM * S.L ^ j := by rw [← pow_add, ← pow_add]; congr 1; omega
    simp only [sM, K, l, LocalSpec.sl, cubeLoc, cubeSpec, sp, pow_zero, Nat.cast_pow]
    linear_combination -eta S.L S.k * hpow
  have hz (ν) : CubeGeometry.IsCornerC (ellT S.L S.mT) (l.sl 0) (z ν) := by
    obtain ⟨d, hd⟩ : Odd K := S.L_odd.pow
    refine ⟨((q.2 ν).val * K + d + 1 : ℕ), ?_⟩
    change ((sM S j * (((q.2 ν).val : ℝ) + 1 / 2) : ℝ) : AddCircle (ellT S.L S.mT)) + _ = _
    rw [← AddCircle.coe_add, hside, hd]
    congr 1
    push_cast
    ring
  let R := (5 + r) * K + 2 * S.L ^ (e - m') * ∑ i ∈ Finset.Ico 0 j, S.L ^ i
  have hr : l.ρ 0 = (R : ℝ) * l.sl 0 := by
    change (5 + r : ℝ) * sM S j + 2 * ((S.L ^ e : ℕ) : ℝ) *
      ∑ i ∈ Finset.Ico 0 j, sp S.L S.k i = _
    rw [hside]
    have hpow : (S.L : ℝ) ^ (e - m') * S.L ^ m' = (S.L : ℝ) ^ e := by
      rw [← pow_add, Nat.sub_add_cancel (by omega)]
    simp only [R, l, LocalSpec.sl, cubeLoc, cubeSpec, sp, pow_zero, ← Finset.sum_mul]
    push_cast
    linear_combination -2 * (∑ i ∈ Finset.Ico 0 j, (S.L : ℝ) ^ i) * eta S.L S.k * hpow
  have hR' : 0 < R := by unfold R K; have := S.Lpos; positivity
  obtain ⟨a, ha⟩ := Nat.exists_eq_succ_of_ne_zero hR'.ne'
  rw [ha, Nat.cast_succ] at hr
  let b := cubeSpec s.fine e m' r hme heM (j + 1) (Nat.succ_le_succ l.hj) z
  change S.ef ⁻¹' b.Ωl 1 = S.ef ⁻¹' Metric.closedBall z (l.ρ 0)
  rw [b.Ωl_of_ne one_ne_zero, b.tgt_lt (show 1 < j + 1 from Nat.succ_lt_succ hq₀),
    show b.sl 1 = l.sl 0 from s.cubeSpec_sl_succ r hme heM l.hj z 0,
    show b.ρ 1 = l.ρ 0 from s.cubeSpec_ρ_succ r hme heM l.hj z 0, hr]
  exact congrArg (Set.preimage S.ef) (cellUnion_ball_corner (l.sl_pos 0) hz a)

/-- [WL] `eq:defect-form`, `eq:defect-sources` for the scalar operators, with B's indices.
The exponent is zero on the extra shell and the first shared shell. -/
def HasScalarDefectSources (U : Config N (SequenceAverages.N0 s.fine))
    (D : Set (Site (SequenceAverages.N0 s.fine))) (aa β C : ℝ) : Prop :=
  ∀ v : Form0 N (SequenceAverages.N0 s.fine), Function.support v ⊆ D →
    ∃ (s₁ : Form1 N (SequenceAverages.N0 s.fine)) (s₀ : Form0 N (SequenceAverages.N0 s.fine)),
      (∀ f : Form0 N (SequenceAverages.N0 s.fine), Function.support f ⊆ D →
        pairForm0 (aC S) (s.restrictQp U f)
            (DeltaP S (fun _ ↦ True) logM (firstAverage (fun _ ↦ True) logM U)
              aa (s.restrictQp U v)) -
          pairForm0 (aC s.fine) f (DeltaP s.fine (fun _ ↦ True) logM U aa v) =
        pairForm1 (aC s.fine) (D0L (aC s.fine) U f) s₁ + pairForm0 (aC s.fine) f s₀) ∧
      ∀ y ∈ detB s.fine.toDomSeq, ∀ x ∈ Blk s.fine.toDomSeq (s.fine.toDomSeq.sc y) y,
        ∀ μ, ‖s₁ μ x‖ + sp S.L s.fine.k (s.fine.toDomSeq.sc y) * ‖s₀ x‖ ≤
          C * (S.L : ℝ) ^ (-β * ((s.fine.toDomSeq.sc y - 1 : ℕ) : ℝ)) *
            shellNorm s.fine U β v (s.fine.toDomSeq.sc y) (shellSites s.fine y)

end Lattices.SeqDom.IsLocalShift

/-- Supplement `prop:scalar-defect`, with the smallness threshold chosen uniformly in the
walk regime before the fields, and the constant independent of both sequences and the cube.
The centre of B's cube is given directly, avoiding a cast of the partition index. -/
theorem exists_scalarDefect_sources [NeZero N] (G : GaugeGroup N) (L : ℕ) (hL : 28 ≤ L) :
    ∃ α : ℝ, 0 < α ∧ ∀ aa β : ℝ, 0 < aa → β ∈ Set.Ioo 0 1 → ∃ C : ℝ, 0 < C ∧
      ∀ (S : SeqDom) (_ : S.L = L) (s : S.IsLocalShift)
        (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R) (e m' : ℕ)
        (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM) (q : (WalkBridge.toScales S hM hR).Idx)
        (hq : (WalkBridge.toDomains S hM hR).InD q) (hj : 0 < q.1.val)
        (U : Config N (SequenceAverages.N0 s.fine)),
        SmallOn G s.fine (q.1.val + 1)
          (tcube s.fine (q.1.val + 1) (cubeC (S := S) hM hR (q := q)) 9) U α 0 →
        SmallOn G S q.1 (tcube S q.1 (cubeC (S := S) hM hR (q := q)) 9)
          (firstAverage (fun _ ↦ True) logM U) α 0 →
        (s.cubeShift 0 hme heM (isWalkCube_of_InD hM hR hq).hj
          (cubeC (S := S) hM hR (q := q)) hj).HasScalarDefectSources U
          {x | dist (s.fine.ef x) (cubeC (S := S) hM hR (q := q)) ≤
            (cubeSpec s.fine e m' 0 hme heM (q.1.val + 1)
              (Nat.succ_le_succ (isWalkCube_of_InD hM hR hq).hj)
              (cubeC (S := S) hM hR (q := q))).ρ 0}
          aa β C := by
  -- The remaining steps are unitarity of the cube transports and the difference part.
  have _ := @SeqDom.IsLocalShift.cubeShift_fine
  have _ := @SeqDom.IsLocalShift.cubeShift_dir
  have _ := @SeqDom.IsLocalShift.averagingDefect_eq
  have _ := @norm_averagingSource_le
  have _ := @shellNorm_gauge
  have _ := @shellNorm_mono
  sorry

/-- The global example of Supplement `def:equal-data` has an empty extra shell. -/
theorem Lattices.SeqDom.exists_isLocalShift_univ (S : SeqDom) :
    ∃ s : S.IsLocalShift, s.E = Set.univ := by
  refine ⟨⟨Set.univ, Set.subset_univ _, ?_, ?_⟩, rfl⟩
  · refine ⟨_, Set.Subset.rfl, (Set.univ_subset_iff.mp ?_).symm⟩
    intro z _
    obtain ⟨y, hy, hz⟩ := cells_cover (sM_pos (S := S) 0) z
    exact Set.mem_iUnion₂.mpr ⟨y, hy, hz⟩
  · simp

end CoreLean
