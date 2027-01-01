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
* `exists_formDefect_sources` collects the four estimates at a common rate.
* `exists_formDefect_sources_for_galerkin` permits a smaller common rate at unit penalty.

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

/-- The exceptional-layer estimate in Supplement `prop:form-defect` with arbitrary
local majorant `M` and coefficient `C`. -/
def AveragingSourceBound : Prop :=
  ∀ A ∈ Form1.supportedOn (N := N) (· ∈ D),
  ∀ y : detB s.fine.toDomSeq, s.fine.toDomSeq.sc y ≤ 1 → ∀ M : ℝ, 0 ≤ M →
    (∀ μ z, z ∈ shellSites s.fine y → ‖A μ z‖ ≤ M) →
    ∀ x ∈ Blk s.fine.toDomSeq (s.fine.toDomSeq.sc y) y, ∀ μ,
    sp S.L s.fine.k (s.fine.toDomSeq.sc y) * ‖s.averagingSource U aa A μ x‖ ≤
      C * ((sp S.L s.fine.k (s.fine.toDomSeq.sc y))⁻¹ * M)

/-- Supplement `prop:form-defect` on any shift with the averaging identity. -/
theorem hasActionSources_averaging (hC : 0 ≤ C) (hsep : S.L ≤ S.R * S.L ^ S.mM)
    (heq : ∀ F A, s.averagingPart U aa F A = pairForm1 a F (s.averagingSource U aa A))
    (hbound : s.AveragingSourceBound U D aa C) :
    s.HasActionSources U D β C (s.averagingPart U aa) := by
  intro A hA
  have hb := hbound A hA
  refine ⟨0, s.averagingSource U aa A, fun F _ ↦ ?_, ?_⟩
  · refine (heq F A).trans ?_
    simp [actionPair, pair0, ntr]
  intro y x hx μ ν ρ
  let l := sp s.fine.L s.fine.k (s.fine.toDomSeq.sc y)
  have hl : 0 < l := SeqDom.sp_pos s.fine.Lpos _
  have hn := localFormNorm_nonneg s.fine U β A y
  have hval (i z) (hz : z ∈ shellSites s.fine y) :
      ‖A i z‖ ≤ l * localFormNorm s.fine U β A y :=
    norm_le_mul_shellNorm1 s.fine U β A _ hz i
  simp only [Pi.zero_apply, norm_zero, zero_add]
  by_cases hy : s.fine.toDomSeq.sc y ≤ 1
  · refine (hb y hy _ (mul_nonneg hl.le hn) hval x hx ρ).trans ?_
    rw [shellWeight_of_nonpos (show (s.fine.toDomSeq.sc y : ℤ) - 1 ≤ 0 by omega), mul_one]
    exact le_of_eq (congrArg (_ * ·) (inv_mul_cancel_left₀ hl.ne' _))
  have hi : 2 ≤ s.fine.toDomSeq.sc x := by
    rw [sc_of_mem_blk s.fine y.2 hx]
    omega
  rw [s.averagingSource_eq_zero U hsep aa A ρ hi, norm_zero, mul_zero]
  exact mul_nonneg (mul_nonneg hC (shellWeight_nonneg (by positivity))) hn

/-- Combine the four estimates of Supplement `prop:form-defect` on one local sequence. -/
theorem hasFormDefectSources_of_parts {Cav Ccu Cct Cgf : ℝ}
    (hav : s.HasActionSources U D β Cav (s.averagingPart U aa))
    (hcu : s.HasActionSources U D β Ccu (s.curlPart U))
    (hct : s.HasCurvatureSources U D hG β Cct)
    (hgf : s.HasGaugeFixingSources U D hG aa β δ₀ Cgf)
    (hact : 0 ≤ Cav + Ccu + Cct) (hg : 0 ≤ Cgf) :
    s.HasFormDefectSources U D hG aa β δ₀ (Cav + Ccu + Cct + Cgf) := by
  intro A hA
  have hs := supported_of_piF1 _ _ hG hA
  obtain ⟨ta, va, ea, ba⟩ := hav A hs
  obtain ⟨tc, vc, ec, bc⟩ := hcu A hs
  obtain ⟨th, vh, eh, bh⟩ := hct A hA
  obtain ⟨w, tg, vg, eg, bg⟩ := hgf A hA
  refine ⟨ta + tc + th, va + vc + vh, w, tg, vg, fun F hF ↦ ?_, ?_, ?_⟩
  · have hsF := supported_of_piF1 _ _ hG hF
    refine (formDefect_eq s U _ hG aa F A).trans ?_
    have hsum := actionPair_add s.fine U F
    rw [ea F hsF, ec F hsF, eh F hF, eg F hF, hsum, hsum, hsum, add_left_comm]
  · have hb := (ba.add_action _ _ bc).add_action _ _ bh
    exact hb.mono _ _ (le_add_of_nonneg_right hg) (fun y ↦ localFormNorm_nonneg _ _ _ _ y)
  refine bg.mono _ _ (le_add_of_nonneg_left hact) fun y ↦ ?_
  unfold gaugeFormNorm
  refine le_trans ?_ (le_weightedShellNorm _ _ _ _ _ y)
  exact mul_nonneg (by unfold formSpacing sp eta; positivity) (localFormNorm_nonneg ..)

/-- Lowering the gauge rate in Supplement `prop:form-defect` preserves all three sources. -/
theorem HasFormDefectSources.mono_rate {aa β δ δ' C : ℝ} (hC : 0 ≤ C) (h : δ' ≤ δ)
    (H : s.HasFormDefectSources U D hG aa β δ C) :
    s.HasFormDefectSources U D hG aa β δ' C := by
  intro A hA
  obtain ⟨t, v, w, t', v', he, ha, hg⟩ := H A hA
  refine ⟨t, v, w, t', v', he, ha, ?_⟩
  intro y x hx μ ν ρ
  exact (hg y x hx μ ν ρ).trans (mul_le_mul_of_nonneg_left (gaugeFormNorm_anti s U β A h y)
    (mul_nonneg hC (shellWeight_nonneg (by positivity))))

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

/-! ### Walk cubes without size thresholds

The following extension of Supplement `prop:form-defect` asks for estimates even
at block size one. These stronger walk-cube estimates remain open separately.
The result under the thresholds of Core `thm:walks` below uses none of them. -/

/-- Extension of the averaging estimate of Supplement `prop:form-defect` to all walk cubes. -/
theorem exists_norm_averagingSource_le_unrestricted (G : GaugeGroup N) (L : ℕ) :
    ∃ α : ℝ, 0 < α ∧ ∀ aa δ₀ : ℝ, 0 < aa → 0 < δ₀ →
      OnFormCubes G L α δ₀ fun t U D ↦
        t.AveragingSourceBound U D aa (32 * N * (L : ℝ) ^ 4 * aa) := by
  sorry

/-- The averaging part of Supplement `prop:form-defect` in the local shell norm. -/
theorem exists_formDefect_averaging_sources (G : GaugeGroup N) (L : ℕ) :
    ∃ α : ℝ, 0 < α ∧ ∀ aa β : ℝ, 0 < aa → β ∈ Set.Ioo 0 1 →
      ∀ δ₀ : ℝ, 0 < δ₀ → OnFormCubes G L α δ₀ fun t U D ↦
        t.HasActionSources U D β (32 * N * (L : ℝ) ^ 4 * aa) (t.averagingPart U aa) := by
  obtain ⟨α, hα, H⟩ := exists_norm_averagingSource_le_unrestricted G L
  refine ⟨α, hα, ?_⟩
  intro aa β ha _ δ hδ S hSL s hM hR e m' r hme heM q hq hj U hw hd hp
  have hsep : S.L ≤ S.L ^ (e - m') * S.L ^ m' := by
    rw [← pow_add, Nat.sub_add_cancel (by omega)]
    exact Nat.le_self_pow (by omega) _
  exact hasActionSources_averaging _ _ _ _ β _ (by positivity) hsep
    (s.averagingPart_eq_walkCube U r hme heM hM hR hq hj aa)
    (H aa δ ha hδ S hSL s hM hR e m' r hme heM q hq hj U hw hd hp)

/-- Extension of the curl estimate of Supplement `prop:form-defect` to all walk cubes. -/
theorem exists_formDefect_curl_sources_unrestricted (G : GaugeGroup N) (L : ℕ) :
    ∃ α : ℝ, 0 < α ∧ ∀ β : ℝ, β ∈ Set.Ioo 0 1 → ∃ C : ℝ, 0 < C ∧
      ∀ δ₀ : ℝ, 0 < δ₀ → OnFormCubes G L α δ₀ fun t U D ↦
        t.HasActionSources U D β C (t.curlPart U) := by
  sorry

/-- Extension of the curvature estimate of Supplement `prop:form-defect` to all walk cubes. -/
theorem exists_formDefect_curvature_sources_unrestricted :
    ∃ α : ℝ, 0 < α ∧ ∀ β : ℝ, β ∈ Set.Ioo 0 1 → ∃ C : ℝ, 0 < C ∧
      ∀ δ₀ : ℝ, 0 < δ₀ → OnFormCubes G L α δ₀ fun t U D ↦
        t.HasCurvatureSources U D hG β C := by
  sorry

/-- Extension of the gauge-fixing estimate of Supplement `prop:form-defect` to all walk
cubes, allowing the rate to depend on the coefficient and exponent. -/
theorem exists_formDefect_gaugeFixing_sources_unrestricted :
    ∃ α : ℝ, 0 < α ∧ ∀ aa β : ℝ, 0 < aa → β ∈ Set.Ioo 0 1 →
      ∃ δ₀ C : ℝ, δ₀ ∈ Set.Ioc 0 1 ∧ 0 < C ∧ OnFormCubes G L α δ₀ fun t U D ↦
        t.HasGaugeFixingSources U D hG aa β δ₀ C := by
  sorry

/-- Extension of Supplement `prop:form-defect` to unrestricted walk cubes.
Here the rate may depend on the coefficient and exponent. -/
theorem exists_formDefect_sources_unrestricted :
    ∃ α : ℝ, 0 < α ∧ ∀ aa β : ℝ, 0 < aa → β ∈ Set.Ioo 0 1 →
      ∃ δ₀ C : ℝ, δ₀ ∈ Set.Ioc 0 1 ∧ 0 < C ∧ OnFormCubes G L α δ₀ fun t U D ↦
        t.HasFormDefectSources U D hG aa β δ₀ C := by
  obtain ⟨α₁, h₁, av⟩ := exists_formDefect_averaging_sources G L
  obtain ⟨α₂, h₂, cu⟩ := exists_formDefect_curl_sources_unrestricted G L
  obtain ⟨α₃, h₃, ct⟩ := exists_formDefect_curvature_sources_unrestricted hG L
  obtain ⟨α₄, h₄, gf⟩ := exists_formDefect_gaugeFixing_sources_unrestricted hG L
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
  exact hasFormDefectSources_of_parts _ _ _ hG _ _ _ hav hcu' hct' hgf' (by positivity) hH.le

/-- The same sources work with any smaller positive rate in Supplement
`prop:form-defect`, with no change of constant. -/
theorem OnFormCubes.formDefect_mono_rate {L : ℕ} {α aa β δ δ' C : ℝ} (hC : 0 ≤ C)
    (h0 : 0 < δ') (h : δ' ≤ δ)
    (H : OnFormCubes G L α δ fun t U D ↦ t.HasFormDefectSources U D hG aa β δ C) :
    OnFormCubes G L α δ' fun t U D ↦ t.HasFormDefectSources U D hG aa β δ' C := by
  intro S hS s hM hR e m' r hme heM q hq hj U hw hd hp
  exact HasFormDefectSources.mono_rate _ _ _ hG hC h
    (H.mono_rate h0 h S hS s hM hR e m' r hme heM q hq hj U hw hd hp)

/-! ### Local cubes under the thresholds of Core `thm:walks`

As in `OnGalerkinCubes`, the centre is arbitrary. We use the enlargements
`b ≤ 4` of Core `def:walk-cubes`(ii) with smallness through `b + 9`.
Supplement `def:two-local-sequences` uses `b = 0`. The local block exponent
is at least `m₀ + 1`, so that the local separation product is at least `L ^ 2`.
For `L ≥ 28`, the torus inequality with factor ten forces `S.mM < S.mT`, hence
also the factor twenty of Core `thm:walks`. As in `OnGalerkinCubes`, we impose
no extra lower bound on the ambient separation `S.R`. -/

/-- Supplement `prop:form-defect`. The duality estimate of `lem:average-square` on
the two exceptional layers remains open. `M` is any local upper bound. -/
theorem exists_norm_averagingSource_le (G : GaugeGroup N) (L : ℕ)
    (hodd : Odd L) (hL : 28 ≤ L) :
    ∃ (m₀ e₀ d₀ : ℕ) (α : ℝ), 0 < α ∧ ∀ aa δ₀ : ℝ, 0 < aa → 0 < δ₀ →
      OnLocalCubes G L (m₀ + 1) e₀ d₀ α δ₀ fun b t U D ↦ b ≤ 4 →
        t.AveragingSourceBound U D aa (32 * N * (L : ℝ) ^ 4 * aa) := by
  have _ := @mem_shellSites_of_dinf
  have _ := @norm_QstepT_sub_QstepT_one_le
  sorry

/-- Supplement `prop:form-defect`. The interior Hölder estimate and the shell bounds
for the transposed remainder and boundary source remain open. -/
theorem exists_formDefect_curl_sources (G : GaugeGroup N) (L : ℕ)
    (hodd : Odd L) (hL : 28 ≤ L) :
    ∃ (m₀ e₀ d₀ : ℕ) (α : ℝ), 0 < α ∧ ∀ β : ℝ, β ∈ Set.Ioo 0 1 → ∃ C : ℝ, 0 < C ∧
      ∀ δ₀ : ℝ, 0 < δ₀ → OnLocalCubes G L (m₀ + 1) e₀ d₀ α δ₀ fun b t U D ↦ b ≤ 4 →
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
theorem exists_formDefect_curvature_sources
    (hodd : Odd L) (hL : 28 ≤ L) :
    ∃ (m₀ e₀ d₀ : ℕ) (α : ℝ), 0 < α ∧ ∀ β : ℝ, β ∈ Set.Ioo 0 1 → ∃ C : ℝ, 0 < C ∧
      ∀ δ₀ : ℝ, 0 < δ₀ → OnLocalCubes G L (m₀ + 1) e₀ d₀ α δ₀ fun b t U D ↦ b ≤ 4 →
        t.HasCurvatureSources U D hG β C := by
  have _ := @pair1_hessOp'
  have _ := @hessBil_defect_on_eq
  have _ := @exists_curvatureTerm_sources
  sorry

/-- The open gauge-fixing estimate in Supplement `prop:form-defect`.
In `eq:projection-defect-core` the kernels have rate at least δ₀/27 independently
of β. Reserving a third for the weight leaves the same δ₀/81 for every β.
For general `aa > 0` we expect the same projection as at `aa = 1`. Changing
the penalty by an operator of the form Q′*aQ′ should preserve the range of G′Q′*.
This independence is also open. -/
theorem exists_formDefect_gaugeFixing_sources
    (hodd : Odd L) (hL : 28 ≤ L) :
    ∃ (m₀ e₀ d₀ : ℕ) (α δ₀ : ℝ), 0 < α ∧ δ₀ ∈ Set.Ioc 0 1 ∧
      ∀ aa β : ℝ, 0 < aa → β ∈ Set.Ioo 0 1 → ∃ C : ℝ, 0 < C ∧
      OnLocalCubes G L (m₀ + 1) e₀ d₀ α δ₀ fun b t U D ↦ b ≤ 4 →
        t.HasGaugeFixingSources U D hG aa β δ₀ C := by
  have _ := @GaugeFixing.pairing_sub_pairing_eq_add.{0, 0, 0, 0}
  have _ := @GaugeFixing.residual_sub_map_residual_eq.{0, 0, 0, 0, 0}
  sorry

/-- Supplement `prop:form-defect` from the four open estimates. The thresholds,
smallness and rate are uniform in the positive penalty and the Hölder exponent.
The source uses `aa = 1`. -/
theorem exists_formDefect_sources
    (hodd : Odd L) (hL : 28 ≤ L) :
    ∃ (m₀ e₀ d₀ : ℕ) (α δ₀ : ℝ), 0 < α ∧ δ₀ ∈ Set.Ioc 0 1 ∧
      ∀ aa β : ℝ, 0 < aa → β ∈ Set.Ioo 0 1 → ∃ C : ℝ, 0 < C ∧
      OnLocalCubes G L (m₀ + 1) e₀ d₀ α δ₀ fun b t U D ↦ b ≤ 4 →
        t.HasFormDefectSources U D hG aa β δ₀ C := by
  obtain ⟨m₁, e₁, d₁, α₁, h₁, av⟩ := exists_norm_averagingSource_le G L hodd hL
  obtain ⟨m₂, e₂, d₂, α₂, h₂, cu⟩ := exists_formDefect_curl_sources G L hodd hL
  obtain ⟨m₃, e₃, d₃, α₃, h₃, ct⟩ := exists_formDefect_curvature_sources hG L hodd hL
  obtain ⟨m₄, e₄, d₄, α₄, δ, h₄, hδ, gf⟩ := exists_formDefect_gaugeFixing_sources hG L hodd hL
  let α := min (min α₁ α₂) (min α₃ α₄)
  refine ⟨max (max m₁ m₂) (max m₃ m₄), max (max e₁ e₂) (max e₃ e₄),
    max (max d₁ d₂) (max d₃ d₄), α, δ, by unfold α; positivity, hδ, ?_⟩
  intro aa β ha hβ
  obtain ⟨K, hK, hcu⟩ := cu β hβ
  obtain ⟨J, hJ, hct⟩ := ct β hβ
  obtain ⟨H, hH, hgf⟩ := gf aa β ha hβ
  refine ⟨32 * N * (L : ℝ) ^ 4 * aa + K + J + H, by positivity, ?_⟩
  intro S hSL s e m b hme heM j hj hj₀ c U hm he hd ht hw hl hu hv hb
  rw [Nat.add_one_le_iff, max_lt_iff, max_lt_iff, max_lt_iff] at hm
  simp only [max_le_iff] at he hd
  have apply_bound {m' e' d' : ℕ} {u : ℝ} {P}
      (h : OnLocalCubes G L (m' + 1) e' d' u δ P)
      (hm' : m' < m) (he' : e' ≤ e) (hd' : d' ≤ S.mM) (hu' : α ≤ u) :=
    h S hSL s e m b hme heM j hj hj₀ c U hm' he' hd' ht hw hl
      (hu.le_params hu' le_rfl) (hv.le_params hu' le_rfl)
  have hav := apply_bound (av aa δ ha hδ.1) hm.1.1 he.1.1 hd.1.1
    ((min_le_left _ _).trans (min_le_left _ _)) hb
  have hc := apply_bound (hcu δ hδ.1) hm.1.2 he.1.2 hd.1.2
    ((min_le_left _ _).trans (min_le_right _ _)) hb
  have ht' := apply_bound (hct δ hδ.1) hm.2.1 he.2.1 hd.2.1
    ((min_le_right _ _).trans (min_le_left _ _)) hb
  have hg := apply_bound hgf hm.2.2 he.2.2 hd.2.2
    ((min_le_right _ _).trans (min_le_right _ _)) hb
  let T := (cubeSpec S e m b hme heM j hj c).toSeqDom
  let t := s.cubeShift b hme heM hj c hj₀
  have hsep : 2 * T.L ≤ T.R * T.L ^ T.mM := by
    change 2 * S.L ≤ S.L ^ (e - m) * S.L ^ m
    rw [← pow_add, Nat.sub_add_cancel (by omega)]
    have h₂ := S.three_le_L
    calc
      _ ≤ S.L ^ 2 := by rw [sq]; gcongr; omega
      _ ≤ _ := Nat.pow_le_pow_right S.Lpos (by omega)
  have ha' := hasActionSources_averaging t U _ aa β _ (by positivity)
    ((Nat.le_mul_of_pos_left _ (by norm_num : 0 < 2)).trans hsep) (t.averagingPart_eq U hsep aa) hav
  exact hasFormDefectSources_of_parts t U _ hG aa β δ ha' hc ht' hg (by positivity) hH.le

/-- The defect input at `aa = 1` for Supplement `prop:form-galerkin`, valid
at any smaller positive common rate. The compressed pairing and the propagator
estimates in `exists_formGalerkin_inputs` still need to be supplied. -/
theorem exists_formDefect_sources_for_galerkin
    (hodd : Odd L) (hL : 28 ≤ L) :
    ∃ (m₀ e₀ d₀ : ℕ) (α δ₀ : ℝ), 0 < α ∧ δ₀ ∈ Set.Ioc 0 1 ∧
      ∀ β ∈ Set.Ioo (0 : ℝ) 1, ∃ C : ℝ, 0 < C ∧ ∀ δ ∈ Set.Ioc 0 δ₀,
      OnLocalCubes G L (m₀ + 1) e₀ d₀ α δ fun b t U D ↦ b ≤ 4 →
        t.HasFormDefectSources U D hG 1 β δ C := by
  obtain ⟨m₀, e₀, d₀, α, δ₀, hα, hδ₀, H⟩ := exists_formDefect_sources hG L hodd hL
  refine ⟨m₀, e₀, d₀, α, δ₀, hα, hδ₀, ?_⟩
  intro β hβ
  obtain ⟨C, hC, hc⟩ := H 1 β one_pos hβ
  refine ⟨C, hC, ?_⟩
  intro δ hδ S hSL s e m b hme heM j hj hj₀ c U hm he hd ht hw hl hu hv hb
  have hr := summationR1_anti_of_mul_le (L := L) (by omega)
    (α := 1 / 3) (δ := δ / 81) (α' := 1 / 3) (δ' := δ₀ / 81)
    (by have := hδ.1; positivity) (by gcongr; exact hδ.2)
  exact HasFormDefectSources.mono_rate _ _ _ hG hC.le hδ.2
    (hc S hSL s e m b hme heM j hj hj₀ c U hm he hd ht ((max_le_max le_rfl hr).trans hw)
      (hl.trans (mul_le_mul_of_nonneg_right hδ.2 (by positivity))) hu hv hb)

end CoreLean
