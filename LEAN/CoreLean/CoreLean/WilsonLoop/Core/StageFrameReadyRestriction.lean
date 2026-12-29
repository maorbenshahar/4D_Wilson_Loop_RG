module

public import CoreLean.WilsonLoop.Core.MinimiserRestriction
public import CoreLean.WilsonLoop.Core.NestedMinimisers
public import CoreLean.WilsonLoop.Core.StageFrameInductionLink

/-!
# Restricting a complex axial minimiser to the support of a stage

## Main statements

`exists_restrict_complexAxialMinimiser` identifies the restriction with the
minimiser at its own averages in the chart of the restricted real solution.

## Implementation notes

Use `exists_averageRows_complexAxialMinimiser` for the change of rows and for
definedness in the second chart. Real uniqueness on the smaller support and
analytic continuation give the identity on the whole polydisc. Only the
uniform small-row case of the weighted hypothesis is needed here.

## References

Core `lem:minimiser-function` (ii), `lem:stage-frame` (b), `prop:comparison` (i).
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open RetainedVariational SequenceIndex AverageHolo SupportField

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]
  {r : ℝ} {L : ℕ} {K : MinimiserConstants G r L} {hr : G.IsLogRadius r}
  {hG : G.LieInput} {Kd : BackgroundFieldNumbers} {S : Scales}
  {e e' R R' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT} [NeZero R] [NeZero R']
  {D : DomainSeq S e he R} {D' : DomainSeq S e' he' R'}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

omit [NeZero N] [CompactSpace G.carrier] in
private theorem toLayer_averageRows {Y : Finset (Site S.size)} {U V : Config N S.size}
    {F : Data G S}
    (hF : ∀ j hj, ∀ b ∈ D.layerBonds j hj, b ∈ S.bondsWithin j hj Y →
      F.toComplex j b.1 b.2 = S.complexAverages V j b.1 b.2)
    (hU : ∀ j hj, ∀ b ∈ D.layerBonds j hj, b ∈ S.bondsWithin j hj Y →
      S.complexAverages U j b.1 b.2 = expU (Complex.I •
        bondRows (S.complexAverages U j) (S.complexAverages V j) b) *
          S.complexAverages V j b.1 b.2) :
    (ComplexData.piecewise (fun i hi ↦ S.bondsWithin i hi Y)
      (S.complexAverages U) F.toComplex).toLayer D =
      retainedBackgroundMovedData (F.toLayer D) (D.averageRows Y U V) := by
  funext c
  let b := (c.1.2.2, D.lbondSite c)
  have hb := D.mem_layerBonds_lbondSite c
  change ComplexData.piecewise _ _ _ c.val.1 b.1 b.2 =
    expU (Complex.I • D.averageRows Y U V c) * F.toComplex c.val.1 b.1 b.2
  by_cases h : b ∈ S.bondsWithin c.scale c.2.1 Y
  · rw [ComplexData.piecewise_apply_of_mem c.2.1 (b := b) h, hF c.val.1 _ b hb h,
      DomainSeq.averageRows, ite_eq_left h]
    exact hU _ _ _ hb h
  rw [ComplexData.piecewise_apply_of_notMem c.2.1 (b := b) h, DomainSeq.averageRows, ite_eq_right h,
    smul_zero, expU_zero, one_mul]

/-- The regular centre of the smaller support in `lem:minimiser-function` (ii).
The extension by one fixes the continuation used to take the real averages. -/
def MinimiserCentre.restrictedCentre (Z : MinimiserCentre G S) (hr : G.IsLogRadius r)
    (W : Finset (Site S.size)) (Kd : BackgroundFieldNumbers) (ε : ℝ) : MinimiserCentre G S :=
  ⟨Data.averages hr ((restrict W Z.field).extend 1), (restrict W Z.field).extend 1,
    Kd.Cd * ε, Kd.B₆⟩

/-- Restriction in the uniform small-row case of Core `lem:minimiser-function` (ii).
The constant `A` covers regularity of the real averages and growth of the complex
rows under restriction. It is independent of both sequences and of the supports. -/
theorem HasSupportMovedMinimiser.exists_restrict_complexAxialMinimiser
    (hS : HasSupportMovedMinimiser K hr hG Kd) (hK : K.IsMinimalOrbit hr hG) :
    ∃ c A : ℝ, 0 < c ∧ 1 ≤ A ∧ ∀ {S : Scales}, 2 ≤ S.mT →
      ∀ {e R : ℕ} {he : e ≤ S.mT} [NeZero R] {D : DomainSeq S e he R}, K.Fits D →
      ∀ {e' R' : ℕ} {he' : e' ≤ S.mT} [NeZero R'] {D' : DomainSeq S e' he' R'},
      K.Fits D' → L * K.R₂ * K.M₁ ≤ S.L ^ e' → 27 ≤ R' → (∀ j, D'.Ω j ⊆ D.Ω j) →
      ∀ {h₁ : K.eM₁ ≤ S.mT + S.k} (W : D.Support K.eM₁ h₁ K.R₂)
        (Y : D'.Support K.eM₁ h₁ K.R₂), Y.sites ⊆ W.sites →
      ∀ {Z : MinimiserCentre G S}, D.IsRegularCentre hr hG W.sites K.a₀v K.a₁v Z →
      Z.bound = Kd.B₆ → ∀ {a s ε : ℝ}, 0 ≤ a → a ≤ c → 0 ≤ s → s ≤ c → s ≤ Z.radius →
      A * a ≤ ε → A * s ≤ Kd.Cd * ε → Kd.Cd' * ε ≤ K.a₁v →
      IsRegularData hr D W.sites Z.data a →
      D'.IsRegularCentre hr hG Y.sites K.a₀v K.a₁v (Z.restrictedCentre hr W.sites Kd ε) ∧
      ∀ {V : ComplexData N S},
      (∀ j hj, G.IsMoveOn (D.layerBonds j hj) (Z.data.toComplex j) s (V j)) →
      D'.IsMinimiserAtDefined hG Y.sites K.a₀v (Z.restrictedCentre hr W.sites Kd ε)
        (S.complexAverages (D.complexAxialMinimiser hG W.sites Z.data Z.field Z.radius
          Z.bound (V.toLayer D))) ∧
      EqOnBondsIn Y.sites
        (D.complexAxialMinimiser hG W.sites Z.data Z.field Z.radius Z.bound (V.toLayer D))
        (D'.minimiserAt hG Y.sites (Z.restrictedCentre hr W.sites Kd ε)
          (S.complexAverages (D.complexAxialMinimiser hG W.sites Z.data Z.field Z.radius
            Z.bound (V.toLayer D)))) := by
  obtain ⟨cr, Kh, hcr, hKh, hrows⟩ :=
    DomainSeq.exists_averageRows_complexAxialMinimiser hG L Kd.B₆_nonneg
  obtain ⟨ca, B, hca, hB, hBa, hreal⟩ := hK.exists_data_of_mem_rowPolydisc
  have hreg := regAvgSmallConst_pos G hr.pos K.L_pos
  obtain ⟨c, hc, hcr₁, hca₁, hb, hk, hp, hq, hlog⟩ :
      ∃ c > (0 : ℝ), c ≤ cr ∧ c ≤ ca ∧ K.B₃ * B * c ≤ cr ∧ Kh * c ≤ cr ∧
        (L : ℝ) ^ 2 * K.B₃ * B * c ≤ regAvgSmallConst G r L ∧
        2 * (L : ℝ) ^ 2 * K.B₃ * B * c ≤ K.a₁v ∧ c ≤ 1 / 4 := by
    simpa using exists_pos_forall_mul_le [(1, cr), (1, ca), (K.B₃ * B, cr), (Kh, cr),
      ((L : ℝ) ^ 2 * K.B₃ * B, regAvgSmallConst G r L),
      (2 * (L : ℝ) ^ 2 * K.B₃ * B, K.a₁v), (1, 1 / 4)]
      (by simp [hcr, hca, hreg, K.a₁v_pos])
  let A := max (max 1 Kh) (2 * (L : ℝ) ^ 2 * K.B₃ * B)
  have hA : 1 ≤ A := (le_max_left _ _).trans (le_max_left _ _)
  refine ⟨c, A, hc, hA, ?_⟩
  intro S hmT e R he _ D hD e' R' he' _ D' hD' hMc hR hΩ h₁ W Y hYW Z hZ hbd
    a s ε ha hac hs hsc hsr haε hsε hε hZa
  obtain rfl := hD.L_eq
  have H := hK.minimiserHyp hD W
  have H' := hK.minimiserHyp hD' Y
  have hB₃ := K.B₃_pos
  have hB₀ : 0 < B := one_pos.trans_le hB
  let t := B * max a s
  have ht : 0 ≤ t := by unfold t; positivity
  have htc : t ≤ B * c := mul_le_mul_of_nonneg_left (max_le hac hsc) hB₀.le
  have hta := htc.trans ((mul_le_mul_of_nonneg_left hca₁ hB₀.le).trans hBa)
  have hat : a ≤ t := (le_max_left a s).trans (le_mul_of_one_le_left (by positivity) hB)
  have hbt : K.B₃ * t ≤ K.B₃ * B * c :=
    (mul_le_mul_of_nonneg_left htc hB₃.le).trans_eq (mul_assoc ..).symm
  have hpt : (S.L : ℝ) ^ 2 * (K.B₃ * t) ≤ (S.L : ℝ) ^ 2 * K.B₃ * B * c :=
    (mul_le_mul_of_nonneg_left hbt (sq_nonneg _)).trans_eq (by ring)
  have hqt : 2 * ((S.L : ℝ) ^ 2 * (K.B₃ * t)) ≤ K.a₁v := by
    exact (mul_le_mul_of_nonneg_left hpt zero_le_two).trans (by ring_nf at hq ⊢; exact hq)
  have havg {V : Data G S} (hv : IsRegularData hr D W.sites V t) :=
    isRegularData_averages_extend_of_mem_regularFields hr D' H'.two_mul_L_le H'.hasCollar
      D hΩ hYW hG (mul_nonneg hB₃.le ht) (hpt.trans hp)
      (H.axialMinimiser_mem_regularFields (TransportRule.mean S hr hG) ht hta hv) 1
  have hZreg := H.axialMinimiser_mem_regularFields (TransportRule.mean S hr hG) ha
    (hat.trans hta) hZa
  let U := (restrict W.sites Z.field).extend 1
  let Z' := Z.restrictedCentre hr W.sites Kd ε
  have hu : restrict W.sites U = axialMinimiser hr D W.sites hG (TransportRule.mean S hr hG)
      K.a₀v K.a₁v Z.data := (restrict_extend _ _).trans hZ.restrict_field
  have hε₀ : 0 ≤ ε := (mul_nonneg (zero_le_one.trans hA) ha).trans haε
  have hreg' : IsRegularData hr D' Y.sites Z'.data ε := by
    change IsRegularData _ _ _ (Data.averages hr U) _
    unfold U
    rw [hZ.restrict_field]
    refine (isRegularData_averages_extend_of_mem_regularFields hr D' H'.two_mul_L_le H'.hasCollar
      D hΩ hYW hG (mul_nonneg hB₃.le ha) ?_ hZreg 1).mono ?_
    · exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hat hB₃.le)
        (sq_nonneg _)).trans (hpt.trans hp)
    · refine le_trans ?_ haε
      calc _ = 2 * (S.L : ℝ) ^ 2 * K.B₃ * a := by ring
           _ ≤ A * a := mul_le_mul_of_nonneg_right
             ((le_mul_of_one_le_right (by positivity) hB).trans (le_max_right _ _)) ha
  have hmin := H.toMinimiserUniquenessHyp.restrict_eq_axialMinimiser_averages H.hasCollar
    H'.toMinimiserUniquenessHyp H'.hasCollar hYW hΩ hZ.isRegularData hu
    (hreg'.mono (Kd.le_of_Cd'_mul_le hε₀ hε))
  have hZ' := hS.isRegularCentre hK hD' hMc hR Y hε₀ hε (Z := Z') hreg' hmin rfl rfl
  refine ⟨hZ', ?_⟩
  intro V hV
  have hbase := hZ.isBase
  rw [hbd] at hbase ⊢
  have hU := hZreg
  rw [← hZ.restrict_field] at hU
  have hU' := (restrict_mem_regularFields_of_inter_subset
    (D := D) (D' := D') (hG := hG) (α := K.B₃ * a) hYW
    (fun j ↦ inter_subset_left.trans (hΩ j)) (F := U)
    (by rw [hu]; exact hZreg))
  have hα := mul_nonneg hB₃.le ha
  have hαc := (mul_le_mul_of_nonneg_left hat hB₃.le).trans (hbt.trans hb)
  have hrow := hrows rfl hmT D H.two_mul_L_le H.hasCollar hbase hα hαc hU
    D' hΩ hYW H'.containsLayerBlocks hsr (hsc.trans hcr₁)
  obtain ⟨hzero, hdata⟩ := hreal hD W ha (hac.trans hca₁) (hsc.trans hca₁) hZ hZa hsr
  rw [hbd] at hdata
  let M := fun b ↦ D.complexAxialMinimiser hG W.sites Z.data Z.field Z.radius Kd.B₆
    (retainedBackgroundMovedData (Z.data.toLayer D) b)
  let P := fun b ↦ D'.averageRows Y.sites (M b) Z.field.toConfig
  let T := fun b ↦ retainedBackgroundMovedData (Z'.data.toLayer D') (P b)
  have he (b) (hb : b ∈ rowPolydiscC G (LBond D.toSeqDom) s) :
      (ComplexData.piecewise (fun i hi ↦ S.bondsWithin i hi Y.sites)
        (S.complexAverages (M b)) Z'.data.toComplex).toLayer D' = T b := by
    refine toLayer_averageRows (fun j hj d hd hy ↦ hzero j hj d ?_ ?_) (hrow b hb).2.2.2
    · exact Scales.mem_bondsMeeting.2 ((D'.mem_layerBonds.1 hd).1.imp (hΩ j ·) (hΩ j ·))
    · obtain ⟨h₁, h₂⟩ := Scales.mem_bondsWithin.1 hy
      exact (H'.containsLayerBlocks j hj d hd h₁ h₂).trans hYW
  have hdef (b) (hb : b ∈ rowPolydiscC G (LBond D.toSeqDom) s) :
      D'.IsComplexAxialMinimiserDefined hG Y.sites K.a₀v Z'.data Z'.field Z'.radius Z'.bound
        (T b) := by
    have h₁ := mul_le_mul_of_nonneg_left hb.2 hKh
    have h₂ := h₁.trans ((mul_le_mul_of_nonneg_right
      ((le_max_right 1 Kh).trans (le_max_left _ _)) hs).trans hsε)
    exact (hrows rfl hmT D' H'.two_mul_L_le H'.hasCollar hZ'.isBase hα hαc hU'
      D' (fun _ ↦ Subset.rfl) Subset.rfl H'.containsLayerBlocks h₂
      (h₁.trans ((mul_le_mul_of_nonneg_left hsc hKh).trans hk)) _ (hrow b hb).2.1).1
  let b := layerRows (V.toLayer D) (Z.data.toComplex.toLayer D)
  have hb := ComplexData.layerRows_toLayer_mem_rowPolydiscC hs
    (show s < Real.log 2 by linarith [Real.log_two_gt_d9]) hV
  have heq : retainedBackgroundMovedData (Z.data.toLayer D) b = V.toLayer D :=
    funext fun d ↦ expU_I_smul_layerRows_mul
      (((hV _ d.2.1).norm_mul_inv_sub_one_le (by linarith)
        (D.mem_layerBonds_lbondSite d)).trans_lt (by linarith))
  rw [← heq]
  change D'.IsMinimiserAtDefined hG Y.sites K.a₀v Z' (S.complexAverages (M b)) ∧
    EqOnBondsIn Y.sites (M b) (D'.minimiserAt hG Y.sites Z' (S.complexAverages (M b)))
  constructor
  · rw [DomainSeq.IsMinimiserAtDefined, he b hb]
    exact hdef b hb
  intro d hd
  rw [DomainSeq.minimiserAt, he b hb]
  refine Units.ext (eqOn_rowPolydiscC_of_eqOn_rowPolydisc hG
    (f := fun u ↦ (M u d.1 d.2 : Mat))
    (g := fun u ↦ (D'.complexAxialMinimiser hG Y.sites Z'.data Z'.field Z'.radius
      Z'.bound (T u) d.1 d.2 : Mat)) (fun u hu ↦ ?_) (fun u hu ↦ ?_) (fun u hu ↦ ?_) hb)
  · exact (hrow u hu).1.analyticAt H.hasCollar.Ω_one_subset
      (retained_background_moved_data_analyticAt _ u) (bondsIn_mono hYW hd)
  · exact (hdef u hu).analyticAt H'.hasCollar.Ω_one_subset
      (fun c ↦ (retained_background_moved_data_analyticAt _ (P u) c).comp_of_eq
        (hrow u hu).2.2.1 rfl) hd
  · have hu' := rowPolydisc_subset_rowPolydiscC hu
    obtain ⟨V₁, -, hV₁, hM, hrealAvg, -⟩ := hdata u hu (hrow u hu').1
    have hreg₁ := (havg hV₁).mono hqt
    have hmin₁ := H.toMinimiserUniquenessHyp.restrict_eq_axialMinimiser_averages H.hasCollar
      H'.toMinimiserUniquenessHyp H'.hasCollar hYW hΩ (hV₁.mono hta)
      (restrict_extend _ _) hreg₁
    have hd' : D'.IsMinimiserAtDefined hG Y.sites K.a₀v Z' (S.complexAverages (M u)) := by
      rw [DomainSeq.IsMinimiserAtDefined, he u hu']
      exact hdef u hu'
    obtain ⟨F, hF, hFr⟩ := hZ'.exists_centredMinimiser_eq H'.toMinimiserUniquenessHyp H'.hasCollar
      (fun j hj d hd hy ↦ (hrealAvg j hj d
        (Scales.mem_bondsMeeting.2 ((D'.mem_layerBonds.1 hd).1.imp (hΩ j ·) (hΩ j ·)))
        ((H'.containsLayerBlocks j hj d hd (Scales.mem_bondsWithin.1 hy).1
          (Scales.mem_bondsWithin.1 hy).2).trans hYW)).symm) hreg₁ hd'
    change D'.minimiserAt _ _ _ _ = _ at hF
    rw [DomainSeq.minimiserAt, he u hu'] at hF
    dsimp only
    rw [hF]
    exact congrArg Units.val ((hM d (bondsIn_mono hYW hd)).trans
      (congrArg Subtype.val (congrFun (hmin₁.trans hFr.symm) ⟨d, hd⟩)))

end CoreLean.WilsonLoop
