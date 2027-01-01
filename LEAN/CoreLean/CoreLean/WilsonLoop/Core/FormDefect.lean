module

public import CoreLean.WilsonLoop.Core.FormDefectAveraging
public import CoreLean.WilsonLoop.Core.FormDefectCurl
public import CoreLean.WilsonLoop.Core.FormGalerkin
import CoreLean.GWB2c
import CoreLean.WilsonLoop.Core.CurvatureTerm
import CoreLean.WilsonLoop.Core.GaugeFixingDefect

/-!
# The defect of the one-form operator

## Main definitions and statements

* `shellNorm1` measures a one-form and its covariant gradient on a set of sites.
* `formDefect_eq` splits the defect into the four terms of the operator.
* `exists_formDefect_sources` collects the four estimates on compressed one-forms.

## Implementation notes and references

Supplement `prop:form-defect`, `def:two-local-sequences`, [WL] `eq:defect-sources`.
Run B supplies the blocks. Run A supplies the extended distance in the gauge-fixing norm.
-/

@[expose] public section

noncomputable section

open scoped Matrix.Norms.L2Operator
open Finset

namespace CoreLean

open Lattices SequenceAverages SequenceIndex SequenceOperators MultiscaleAverages
  ConcretePairing PairConcrete SFBounds SmallFieldBlocks SmallFieldDecay RetainedSmallField
  Blocks Transports WilsonLoop LatticePaths WalkLocal

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "logM" => fun W : (Matrix (Fin N) (Fin N) ℂ)ˣ ↦ LogM (W : Mat)

namespace SequenceOperators

variable (S : SeqDom) (U : Config N (SequenceAverages.N0 S)) (β : ℝ)
  (A : Form1 N (SequenceAverages.N0 S))

/-- [WL] `eq:shell-norm` for one-forms. The distance in `holderNormOn` is already scaled. -/
def shellNorm1 (j : ℕ) (X : Set (Site (SequenceAverages.N0 S))) : ℝ :=
  supOn (fun p : Fin 4 × (Fin 4 × Fin 4) × Site (SequenceAverages.N0 S) ↦ p.2.2 ∈ X)
    (fun p ↦ (sp S.L S.k j)⁻¹ * ‖A p.1 p.2.2‖ + ‖gradU (aC S) U A p.2.1 p.2.2‖) +
  holderNormOn S.L j U β (gradU (aC S) U A) (fun _ x z ↦ x ∈ X ∧ z ∈ X)

variable (j : ℕ) {X : Set (Site (SequenceAverages.N0 S))}
  {x z : Site (SequenceAverages.N0 S)}

/-- The value term of [WL] `eq:shell-norm` for one-forms. -/
theorem norm_le_mul_shellNorm1 (hx : x ∈ X) (μ : Fin 4) :
    ‖A μ x‖ ≤ sp S.L S.k j * shellNorm1 S U β A j X := by
  rw [← inv_mul_le_iff₀ (SeqDom.sp_pos S.Lpos j), shellNorm1]
  refine le_add_of_le_of_nonneg ?_ holderNormOn_nonneg
  refine le_trans ?_ (le_supOn (a := (μ, (μ, μ), x)) hx)
  exact le_add_of_nonneg_right (norm_nonneg _)

/-- The gradient term of [WL] `eq:shell-norm` for one-forms. -/
theorem norm_gradU_le_shellNorm1 (hx : x ∈ X) (q : Fin 4 × Fin 4) :
    ‖gradU (aC S) U A q x‖ ≤ shellNorm1 S U β A j X := by
  have := SeqDom.sp_pos (k := S.k) S.Lpos j
  rw [shellNorm1]
  refine le_add_of_le_of_nonneg ?_ holderNormOn_nonneg
  refine le_trans ?_ (le_supOn (a := (q.1, q, x)) hx)
  exact le_add_of_nonneg_left (by positivity)

/-- The Hölder term of [WL] `eq:shell-norm` along a shortest comparison path. -/
theorem norm_sub_le_shellNorm1 (hx : x ∈ X) (hz : z ∈ X) (q : Fin 4 × Fin 4)
    (hne : x ≠ z) (hd : d1 x z ≤ S.L ^ j) {γ : List (Bond (SequenceAverages.N0 S))}
    (hg : IsShortest x z γ) :
    ‖Ad (U.hol γ) (gradU (aC S) U A q z) - gradU (aC S) U A q x‖ ≤
      shellNorm1 S U β A j X * ((d1 x z : ℝ) * eta S.L S.k / sp S.L S.k j) ^ β := by
  have := SeqDom.sp_pos (k := S.k) S.Lpos j
  have hL : 0 < (S.L : ℝ) := by exact_mod_cast S.Lpos
  have hpos : 0 < (d1 x z : ℝ) := by exact_mod_cast d1_pos hne
  rw [sp, mul_div_mul_right _ _ (eta_pos S.Lpos).ne', mul_comm, ← inv_mul_le_iff₀
    (by positivity), ← Real.rpow_neg (by positivity), shellNorm1]
  refine le_add_of_nonneg_of_le (supOn_nonneg fun _ ↦ by positivity) ?_
  exact (holderNormOn_le_iff holderNormOn_nonneg).mp le_rfl q x z γ ⟨hx, hz⟩ hne hd hg

local notation "BlocksB" => (detB S.toDomSeq)

/-- The local majorant in Supplement `prop:form-defect`, before multiplication by ϖ. -/
def localFormNorm (y : BlocksB) : ℝ :=
  shellNorm1 S U β A (S.toDomSeq.sc y) (shellSites S y)

theorem localFormNorm_nonneg (y : BlocksB) : 0 ≤ localFormNorm S U β A y := by
  have := SeqDom.sp_pos (k := S.k) S.Lpos (S.toDomSeq.sc y)
  exact add_nonneg (supOn_nonneg fun _ ↦ by positivity) holderNormOn_nonneg

/-- The gauge-fixing majorant of Supplement `prop:form-defect`. Use the extended
distance of A on the determining blocks of B, as in [WL] `lem:shell-reduction`. -/
def gaugeFormNorm {T : SeqDom} (s : T.IsLocalShift) (V : Config N (SequenceAverages.N0 s.fine))
    (β : ℝ) (F : Form1 N (SequenceAverages.N0 s.fine)) (δ₀ : ℝ)
    (y : detB s.fine.toDomSeq) : ℝ :=
  weightedShellNorm s.formDist s.formSpacing (δ₀ / 81) (localFormNorm s.fine V β F) y

/-- Decreasing the rate increases the majorant in [WL] `eq:weighted-shell-norm`. -/
theorem gaugeFormNorm_anti {T : SeqDom} (s : T.IsLocalShift)
    (V : Config N (SequenceAverages.N0 s.fine))
    (β : ℝ) (F : Form1 N (SequenceAverages.N0 s.fine)) {δ δ' : ℝ} (h : δ' ≤ δ)
    (y : detB s.fine.toDomSeq) : gaugeFormNorm s V β F δ y ≤ gaugeFormNorm s V β F δ' y := by
  unfold gaugeFormNorm weightedShellNorm
  refine ciSup_mono (Set.finite_range _).bddAbove fun v ↦ ?_
  have hd := s.isShellDist_form.nonneg y v
  have hu := localFormNorm_nonneg s.fine V β F v
  have hℓ (w) : 0 < s.formSpacing w := SeqDom.sp_pos T.Lpos _
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right h (by norm_num)) hd))) (div_nonneg (hℓ y).le (hℓ v).le)) hu

/-- The gradient and value terms in Supplement `prop:form-defect`. -/
def actionPair (F : Form1 N (SequenceAverages.N0 S)) (t : Form2 N (SequenceAverages.N0 S))
    (v : Form1 N (SequenceAverages.N0 S)) : ℂ :=
  (∑ μ, ∑ ν, pair0 (aC S) (gradU (aC S) U F (μ, ν)) (t μ ν)) + pairForm1 (aC S) F v

/-- Pointwise version of the sum under the supremum in [WL] `eq:defect-sources`. -/
def SourceBound (C : ℝ) (M : BlocksB → ℝ) (w : Form0 N (SequenceAverages.N0 S))
    (t : Form2 N (SequenceAverages.N0 S)) (v : Form1 N (SequenceAverages.N0 S)) : Prop :=
  ∀ y : BlocksB, ∀ x ∈ Blk S.toDomSeq (S.toDomSeq.sc y) y, ∀ μ ν ρ,
    ‖w x‖ + ‖t μ ν x‖ + sp S.L S.k (S.toDomSeq.sc y) * ‖v ρ x‖ ≤
      C * shellWeight S.L β ((S.toDomSeq.sc y : ℤ) - 1) * M y

private theorem actionPair_add (F : Form1 N (SequenceAverages.N0 S))
    (t t' : Form2 N (SequenceAverages.N0 S)) (v v' : Form1 N (SequenceAverages.N0 S)) :
    actionPair S U F (t + t') (v + v') =
      actionPair S U F t v + actionPair S U F t' v' := by
  simp only [actionPair, Pi.add_apply, pair0, mul_add, ntr_add', sum_add_distrib, map_add]
  abel

private theorem SourceBound.mono {C C' : ℝ} {M : BlocksB → ℝ} {w t v}
    (h : SourceBound (N := N) S β C M w t v) (hC : C ≤ C') (hM : ∀ y, 0 ≤ M y) :
    SourceBound S β C' M w t v := by
  intro y x hx μ ν ρ
  exact (h y x hx μ ν ρ).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hC (shellWeight_nonneg (by positivity))) (hM y))

private theorem SourceBound.add_action {C C' : ℝ} {M : BlocksB → ℝ} {t t' v v'}
    (hb : SourceBound (N := N) S β C M 0 t v) (hb' : SourceBound S β C' M 0 t' v') :
    SourceBound S β (C + C') M 0 (t + t') (v + v') := by
  intro y x hx μ ν ρ
  have hsum := add_le_add (hb y x hx μ ν ρ) (hb' y x hx μ ν ρ)
  rw [add_mul, add_mul]
  refine le_trans ?_ hsum
  simp only [Pi.zero_apply, norm_zero, zero_add, Pi.add_apply]
  rw [add_add_add_comm, ← mul_add]
  exact add_le_add (norm_add_le _ _) (mul_le_mul_of_nonneg_left (norm_add_le _ _)
    (SeqDom.sp_pos S.Lpos _).le)

end SequenceOperators

namespace Lattices.SeqDom.IsLocalShift

variable {S : SeqDom} (s : S.IsLocalShift) (U : Config N (SequenceAverages.N0 s.fine))
  (D : Set (Site (SequenceAverages.N0 s.fine))) [NeZero N] {G : GaugeGroup N} (hG : G.LieInput)
  (aa β δ₀ C : ℝ)

local notation "B₁" => Form1 N (SequenceAverages.N0 s.fine)
local notation "V" => firstAverage (fun _ ↦ True) logM U
local notation "a" => aC s.fine

/-- The bilinear defect β of Supplement `prop:form-defect`. -/
def formDefect (F A : B₁) : ℂ :=
  pairForm1 (aC S) (s.restrictQ U F)
      (DeltaA S hG (fun _ ↦ True) logM V aa s.dir (aC_ne S) (s.restrictQ U A)) -
    pairForm1 a F (DeltaA s.fine hG (fun _ ↦ True) logM U aa D (aC_ne s.fine) A)

/-- The two source fields for an action or averaging term in Supplement `prop:form-defect`. -/
def HasActionSources (B : B₁ → B₁ → ℂ) : Prop :=
  ∀ A ∈ Form1.supportedOn (N := N) (· ∈ D),
    ∃ t v, (∀ F ∈ Form1.supportedOn (· ∈ D), B F A = actionPair s.fine U F t v) ∧
      SourceBound s.fine β C (localFormNorm s.fine U β A) 0 t v

omit [NeZero N] in
private theorem supported_of_piF1 {A : B₁} (h : piF1 hG D A = A) :
    A ∈ Form1.supportedOn (· ∈ D) := by
  rw [← h]
  apply Form1.mem_supportedOn_iff_forall.mpr
  intro μ x hx
  simp [piF1, show x ∉ bondsOf D μ from hx]

/-- The two parts of the three sources of Supplement `prop:form-defect` on the
range of the Dirichlet compression, as in `HasCompressedFormSources`. -/
def HasFormDefectSources : Prop :=
  ∀ A : B₁, piF1 hG D A = A →
    ∃ t v w t' v', (∀ F, piF1 hG D F = F →
      s.formDefect U D hG aa F A = pairForm0 a (Ds1 a U F) w +
        actionPair s.fine U F (t + t') (v + v')) ∧
      SourceBound s.fine β C (localFormNorm s.fine U β A) 0 t v ∧
      SourceBound s.fine β C (gaugeFormNorm s U β A δ₀) w t' v'

/-- The part coming from the covariant curl, Supplement `prop:form-defect`. -/
def curlPart (F A : B₁) : ℂ :=
  pair2 (aC S) (D1 (aC S) V (s.restrictQ U F)) (D1 (aC S) V (s.restrictQ U A)) -
    pair2 a (D1 a U F) (D1 a U A)

/-- The curvature part, using the projected operator of Core `lem:hessian`(ii). -/
def curvaturePart (F A : B₁) : ℂ :=
  pairForm1 (aC S) (s.restrictQ U F) (hessOp' (aC S) hG V (s.restrictQ U A)) -
    pairForm1 a F (hessOp' a hG U A)

/-- The gauge-fixing term of Supplement `eq:gauge-fixing-split-core`. -/
def gaugeFixingPart (F A : B₁) : ℂ :=
  pairForm0 (aC S) (Ds1 (aC S) V (s.restrictQ U F))
      (Rs S hG (fun _ ↦ True) logM V aa s.dir (Ds1 (aC S) V (s.restrictQ U A))) -
    pairForm0 a (Ds1 a U F) (Rs s.fine hG (fun _ ↦ True) logM U aa D (Ds1 a U A))

private theorem pair_DeltaA (T : SeqDom) (W : Config N (SequenceAverages.N0 T))
    (E : Set (Site (SequenceAverages.N0 T))) (F A : Form1 N (SequenceAverages.N0 T)) :
    pairForm1 (aC T) F (DeltaA T hG (fun _ ↦ True) logM W aa E (aC_ne T) A) =
      pair2 (aC T) (D1 (aC T) W F) (D1 (aC T) W A) +
      pairForm1 (aC T) F (hessOp' (aC T) hG W A) +
      pairForm0 (aC T) (Ds1 (aC T) W F)
        (Rs T hG (fun _ ↦ True) logM W aa E (Ds1 (aC T) W A)) +
      pairForm1 (aC T) F (constraintOp T (fun _ ↦ True) logM W aa A) := by
  rw [DeltaA, LinearMap.add_apply, LinearMap.add_apply, map_add, map_add,
    LinearMap.comp_apply, pairForm1_symm _ F (D0L _ _ _), D0L_transpose, wpair_symm]
  change pairForm1 (aC T) F (Ds2 _ W (D1 _ W A) + hessOp' _ hG W A) + _ + _ = _
  rw [map_add, pairForm1_apply, ← pair2_D1 _ _ _ _ (fun μ ν _ ↦ D1_antisymm _ _ _ μ ν)]
  rfl

/-- The four contributions to Supplement `prop:form-defect`. -/
theorem formDefect_eq (F A : B₁) :
    s.formDefect U D hG aa F A =
      s.averagingPart U aa F A + s.curlPart U F A + s.curvaturePart U hG F A +
        s.gaugeFixingPart U D hG aa F A := by
  rw [formDefect, pair_DeltaA, pair_DeltaA, averagingPart, curlPart, curvaturePart, gaugeFixingPart,
    add_sub_add_comm, add_sub_add_comm, add_sub_add_comm, add_comm]
  simp only [add_assoc]
  rfl

/-- The gradient and value sources for the curvature term on the compressed one-forms
of Supplement `prop:form-defect`. -/
def HasCurvatureSources : Prop :=
  ∀ A : B₁, piF1 hG D A = A → ∃ t v,
    (∀ F, piF1 hG D F = F → s.curvaturePart U hG F A = actionPair s.fine U F t v) ∧
    SourceBound s.fine β C (localFormNorm s.fine U β A) 0 t v

/-- The three gauge-fixing sources in Supplement `prop:form-defect`. -/
def HasGaugeFixingSources : Prop :=
  ∀ A : B₁, piF1 hG D A = A →
    ∃ w t v, (∀ F, piF1 hG D F = F →
      s.gaugeFixingPart U D hG aa F A =
        pairForm0 a (Ds1 a U F) w + actionPair s.fine U F t v) ∧
      SourceBound s.fine β C (gaugeFormNorm s U β A δ₀) w t v

end Lattices.SeqDom.IsLocalShift

open Lattices.SeqDom.IsLocalShift

variable [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (L : ℕ)

/-- Uniform quantification over the cubes of Supplement `def:two-local-sequences`,
including `eq:data-operator-conditions` with local separation product `L ^ e`. -/
def OnFormCubes (G : GaugeGroup N) (L : ℕ) (α δ₀ : ℝ)
    (P : ∀ {T : SeqDom} (t : T.IsLocalShift), Config N (SequenceAverages.N0 t.fine) →
      Set (Site (SequenceAverages.N0 t.fine)) → Prop) : Prop :=
  ∀ (S : SeqDom) (_ : S.L = L) (s : S.IsLocalShift)
    (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R) (e m' r : ℕ)
    (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM) (q : (WalkBridge.toScales S hM hR).Idx)
    (hq : (WalkBridge.toDomains S hM hR).InD q) (hj : 0 < q.1.val)
    (U : Config N (SequenceAverages.N0 s.fine)),
    max (L : ℝ) (S.toContSeq.r1 (1 / 3) (δ₀ / 81)) ≤ (L : ℝ) ^ e →
    2 ^ 10 * Real.log L ≤ δ₀ * (L : ℝ) ^ e → s.IsCubePair r hM hR G q U α →
    P (s.walkCubeShift r hme heM hM hR hq hj) U (s.walkCubeDomB r hme heM hM hR hq)

omit [NeZero N] in
/-- Shrinking the rate strengthens the cube conditions of Supplement
`eq:data-operator-conditions`, so a uniform result still applies. -/
theorem OnFormCubes.mono_rate {L : ℕ} {α δ δ' : ℝ}
    (h0 : 0 < δ') (h : δ' ≤ δ) {P} (H : OnFormCubes G L α δ P) :
    OnFormCubes G L α δ' P := by
  intro S hS s hM hR e m' r hme heM q hq hj U hw hd hp
  refine H S hS s hM hR e m' r hme heM q hq hj U (le_trans ?_ hw) (hd.trans ?_) hp
  · refine max_le_max le_rfl ?_
    unfold Summation.ContSeq.r1
    refine max_le_max le_rfl ?_
    have : 0 ≤ Real.log S.toContSeq.L := Real.log_natCast_nonneg _
    gcongr
  · gcongr

/-- Supplement `prop:form-defect`. The duality estimate of `lem:average-square` on
the two exceptional layers remains open. `M` is any local upper bound. -/
theorem exists_norm_averagingSource_le (G : GaugeGroup N) (L : ℕ) :
    ∃ α : ℝ, 0 < α ∧ ∀ aa δ₀ : ℝ, 0 < aa → 0 < δ₀ →
      OnFormCubes G L α δ₀ fun {T} t U D ↦
        ∀ A ∈ Form1.supportedOn (N := N) (· ∈ D),
        ∀ y : detB t.fine.toDomSeq, t.fine.toDomSeq.sc y ≤ 1 → ∀ M : ℝ, 0 ≤ M →
          (∀ μ z, z ∈ shellSites t.fine y → ‖A μ z‖ ≤ M) →
          ∀ x ∈ Blk t.fine.toDomSeq (t.fine.toDomSeq.sc y) y, ∀ μ,
          sp T.L t.fine.k (t.fine.toDomSeq.sc y) * ‖t.averagingSource U aa A μ x‖ ≤
            32 * N * (L : ℝ) ^ 4 * aa * ((sp T.L t.fine.k (t.fine.toDomSeq.sc y))⁻¹ * M) := by
  have _ := @mem_shellSites_of_dinf
  have _ := @norm_QstepT_sub_QstepT_one_le
  sorry

/-- The averaging part of Supplement `prop:form-defect` in the local shell norm. -/
theorem exists_formDefect_averaging_sources (G : GaugeGroup N) (L : ℕ) :
    ∃ α : ℝ, 0 < α ∧ ∀ aa β : ℝ, 0 < aa → β ∈ Set.Ioo 0 1 →
      ∀ δ₀ : ℝ, 0 < δ₀ → OnFormCubes G L α δ₀ fun t U D ↦
        t.HasActionSources U D β (32 * N * (L : ℝ) ^ 4 * aa) (t.averagingPart U aa) := by
  obtain ⟨α, hα, H⟩ := exists_norm_averagingSource_le G L
  refine ⟨α, hα, ?_⟩
  intro aa β ha _ δ hδ S hSL s hM hR e m' r hme heM q hq hj U hw hd hp A hA
  let t := s.walkCubeShift r hme heM hM hR hq hj
  have hb := H aa δ ha hδ S hSL s hM hR e m' r hme heM q hq hj U hw hd hp A hA
  refine ⟨0, t.averagingSource U aa A, fun F _ ↦ ?_, ?_⟩
  · refine (s.averagingPart_eq_walkCube U r hme heM hM hR hq hj aa F A).trans ?_
    simp [actionPair, pair0, ntr, t]
    rfl
  intro y x hx μ ν ρ
  let l := sp t.fine.L t.fine.k (t.fine.toDomSeq.sc y)
  have hl : 0 < l := SeqDom.sp_pos t.fine.Lpos _
  have hn := localFormNorm_nonneg t.fine U β A y
  have hval (i z) (hz : z ∈ shellSites t.fine y) :
      ‖A i z‖ ≤ l * localFormNorm t.fine U β A y :=
    norm_le_mul_shellNorm1 t.fine U β A _ hz i
  simp only [Pi.zero_apply, norm_zero, zero_add]
  by_cases hy : t.fine.toDomSeq.sc y ≤ 1
  · refine (hb y hy _ (mul_nonneg hl.le hn) hval x hx ρ).trans ?_
    rw [shellWeight_of_nonpos (show (t.fine.toDomSeq.sc y : ℤ) - 1 ≤ 0 by omega), mul_one]
    exact le_of_eq (congrArg (_ * ·) (inv_mul_cancel_left₀ hl.ne' _))
  have hsep : S.L ≤ S.L ^ (e - m') * S.L ^ m' := by
    rw [← pow_add, Nat.sub_add_cancel (by omega)]
    exact Nat.le_self_pow (by omega) _
  have hi : 2 ≤ t.fine.toDomSeq.sc x := by
    rw [sc_of_mem_blk t.fine y.2 hx]
    omega
  rw [t.averagingSource_eq_zero U hsep aa A ρ hi, norm_zero, mul_zero]
  exact mul_nonneg (mul_nonneg (by positivity) (shellWeight_nonneg (by positivity))) hn

/-- Supplement `prop:form-defect`. The interior Hölder estimate and the shell bounds
for the transposed remainder and boundary source remain open. -/
theorem exists_formDefect_curl_sources (G : GaugeGroup N) (L : ℕ) :
    ∃ α : ℝ, 0 < α ∧ ∀ β : ℝ, β ∈ Set.Ioo 0 1 → ∃ C : ℝ, 0 < C ∧
      ∀ δ₀ : ℝ, 0 < δ₀ → OnFormCubes G L α δ₀ fun t U D ↦
        t.HasActionSources U D β C (t.curlPart U) := by
  have _ := @curlPart_eq
  have _ := @norm_curlSources_le
  have _ := @curl_spacing_le
  have _ := @norm_gradU_le_shellNorm1
  have _ := @norm_sub_le_shellNorm1
  have _ := @pair2_eq_sum_gradU
  have _ := @exists_norm_QstepT_Ds2_sub_Ds2_Q2stepT_le
  sorry

/-- Supplement `lem:curvature-term`. Passing to the projected Hessian on cut bonds
for the 𝔤ᶜ-valued tests and fields of `prop:form-defect` remains open. -/
theorem exists_formDefect_curvature_sources :
    ∃ α : ℝ, 0 < α ∧ ∀ β : ℝ, β ∈ Set.Ioo 0 1 → ∃ C : ℝ, 0 < C ∧
      ∀ δ₀ : ℝ, 0 < δ₀ → OnFormCubes G L α δ₀ fun t U D ↦
        t.HasCurvatureSources U D hG β C := by
  have _ := @pair1_hessOp'
  have _ := @hessBil_defect_on_eq
  have _ := @exists_curvatureTerm_sources
  sorry

/-- Supplement `prop:form-defect`. The gauge-fixing sources for 𝔤ᶜ-valued tests and
fields and their bound in [WL] `eq:weighted-shell-norm` at rate δ₀/81 remain open. -/
theorem exists_formDefect_gaugeFixing_sources :
    ∃ α : ℝ, 0 < α ∧ ∀ aa β : ℝ, 0 < aa → β ∈ Set.Ioo 0 1 →
      ∃ δ₀ C : ℝ, δ₀ ∈ Set.Ioc 0 1 ∧ 0 < C ∧ OnFormCubes G L α δ₀ fun t U D ↦
        t.HasGaugeFixingSources U D hG aa β δ₀ C := by
  have _ := @GaugeFixing.pairing_sub_pairing_eq_add.{0, 0, 0, 0}
  have _ := @GaugeFixing.residual_sub_map_residual_eq.{0, 0, 0, 0, 0}
  sorry

/-- Supplement `prop:form-defect`. The source takes `aa = 1`. Both the decay rate and
the constant are uniform over the sequences and the walk cubes. The four estimates
above remain open. -/
theorem exists_formDefect_sources :
    ∃ α : ℝ, 0 < α ∧ ∀ aa β : ℝ, 0 < aa → β ∈ Set.Ioo 0 1 →
      ∃ δ₀ C : ℝ, δ₀ ∈ Set.Ioc 0 1 ∧ 0 < C ∧ OnFormCubes G L α δ₀ fun t U D ↦
        t.HasFormDefectSources U D hG aa β δ₀ C := by
  obtain ⟨α₁, h₁, av⟩ := exists_formDefect_averaging_sources G L
  obtain ⟨α₂, h₂, cu⟩ := exists_formDefect_curl_sources G L
  obtain ⟨α₃, h₃, ct⟩ := exists_formDefect_curvature_sources hG L
  obtain ⟨α₄, h₄, gf⟩ := exists_formDefect_gaugeFixing_sources hG L
  let α := min (min α₁ α₂) (min α₃ α₄)
  refine ⟨α, by unfold α; positivity, ?_⟩
  intro aa β ha hβ
  obtain ⟨K, hK, hcu⟩ := cu β hβ
  obtain ⟨J, hJ, hct⟩ := ct β hβ
  obtain ⟨δ, H, hδ, hH, hgf⟩ := gf aa β ha hβ
  refine ⟨δ, 32 * N * (L : ℝ) ^ 4 * aa + K + J + H, hδ, by positivity, ?_⟩
  intro S hSL s hM hR e m' r hme heM q hq hj U hw hd hp
  have small {u : ℝ} (hu : α ≤ u) : s.IsCubePair r hM hR G q U u :=
    ⟨hp.1.le_params hu le_rfl, hp.2.le_params hu le_rfl⟩
  have hav := av aa β ha hβ δ hδ.1 S hSL s hM hR e m' r hme heM q hq hj U hw hd
    (small ((min_le_left _ _).trans (min_le_left _ _)))
  have hcu' := hcu δ hδ.1 S hSL s hM hR e m' r hme heM q hq hj U hw hd
    (small ((min_le_left _ _).trans (min_le_right _ _)))
  have hct' := hct δ hδ.1 S hSL s hM hR e m' r hme heM q hq hj U hw hd
    (small ((min_le_right _ _).trans (min_le_left _ _)))
  have hgf' := hgf S hSL s hM hR e m' r hme heM q hq hj U hw hd
    (small ((min_le_right _ _).trans (min_le_right _ _)))
  intro A hA
  have hs := supported_of_piF1 _ _ hG hA
  obtain ⟨ta, va, ea, ba⟩ := hav A hs
  obtain ⟨tc, vc, ec, bc⟩ := hcu' A hs
  obtain ⟨th, vh, eh, bh⟩ := hct' A hA
  obtain ⟨w, tg, vg, eg, bg⟩ := hgf' A hA
  refine ⟨ta + tc + th, va + vc + vh, w, tg, vg, fun F hF ↦ ?_, ?_, ?_⟩
  · have hsF := supported_of_piF1 _ _ hG hF
    refine (formDefect_eq (s.walkCubeShift r hme heM hM hR hq hj) U _ hG aa F A).trans ?_
    have hsum := actionPair_add (s.walkCubeShift r hme heM hM hR hq hj).fine U F
    rw [ea F hsF, ec F hsF, eh F hF, eg F hF, hsum, hsum, hsum, add_left_comm]
  · have hb := (ba.add_action _ _ bc).add_action _ _ bh
    exact hb.mono _ _ (le_add_of_nonneg_right hH.le) (fun y ↦ localFormNorm_nonneg _ _ _ _ y)
  refine bg.mono _ _ (le_add_of_nonneg_left (by positivity)) fun y ↦ ?_
  unfold gaugeFormNorm
  refine le_trans ?_ (le_weightedShellNorm _ _ _ _ _ y)
  exact mul_nonneg (by unfold formSpacing sp eta; positivity) (localFormNorm_nonneg ..)

/-- The same sources work with any smaller positive rate in Supplement
`prop:form-defect`, with no change of constant. -/
theorem OnFormCubes.formDefect_mono_rate {L : ℕ} {α aa β δ δ' C : ℝ} (hC : 0 ≤ C)
    (h0 : 0 < δ') (h : δ' ≤ δ)
    (H : OnFormCubes G L α δ fun t U D ↦ t.HasFormDefectSources U D hG aa β δ C) :
    OnFormCubes G L α δ' fun t U D ↦ t.HasFormDefectSources U D hG aa β δ' C := by
  intro S hS s hM hR e m' r hme heM q hq hj U hw hd hp A hA
  obtain ⟨t, v, w, t', v', he, ha, hg⟩ :=
    H.mono_rate h0 h S hS s hM hR e m' r hme heM q hq hj U hw hd hp A hA
  refine ⟨t, v, w, t', v', he, ha, ?_⟩
  intro y x hx μ ν ρ
  exact (hg y x hx μ ν ρ).trans (mul_le_mul_of_nonneg_left (gaugeFormNorm_anti
    (s.walkCubeShift r hme heM hM hR hq hj) U β A h y)
      (mul_nonneg hC (shellWeight_nonneg (by positivity))))

end CoreLean
