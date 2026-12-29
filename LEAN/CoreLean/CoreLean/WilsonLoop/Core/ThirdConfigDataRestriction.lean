module

public import CoreLean.WilsonLoop.Core.ThirdConfigDataBoundary
public import CoreLean.WilsonLoop.Core.ThirdExistsData
public import CoreLean.WilsonLoop.Core.MinimiserRestriction
public import CoreLean.WilsonLoop.Core.NestedMinimisers
public import CoreLean.WilsonLoop.Core.CentredMinimiserReal

/-!
# Restriction of the third minimiser to the refinement

## Main statements

* `MinimiserConstants.IsMinimalOrbit.exists_restrict_minimiserAt` restricts complex
  minimisers to smaller supports and smaller domains at their actual averages.
* `Label.AreSmallOld.third_restriction` applies this to the two sequences of the third link.
* `Label.AreSmallOld.third_link_centre` builds the link centre from the real row estimates.

## Implementation notes

Use real uniqueness for the restricted minimiser and extend the identity
on the polydisc of radius equal to the norm of the given rows. This allows
the smaller radius to be compared with the rows at the given point.

## References

Core `prop:third-configuration` (b), “The form of the data”,
`lem:minimiser-function` (ii), `prop:comparison` (i), `prop:third-inside`.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open RetainedVariational SequenceIndex AverageHolo

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]
  {r : ℝ} {L : ℕ} {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

omit [NeZero N] in
private theorem moved_averageRows {S : Scales} {e R : ℕ} {he : e ≤ S.mT} [NeZero R]
    {D : DomainSeq S e he R} {W : Finset (Site S.size)} {U V : Config N S.size}
    {F : GField G S.size}
    (hF : ∀ j (hj : j ≤ S.k), ∀ b ∈ D.layerBonds j hj, b ∈ S.bondsWithin j hj W →
      ((Data.averages hr F j b.1 b.2 : G.carrier) : GLN) = S.complexAverages V j b.1 b.2)
    (hU : ∀ j (hj : j ≤ S.k), ∀ b ∈ D.layerBonds j hj, b ∈ S.bondsWithin j hj W →
      S.complexAverages U j b.1 b.2 = expU (Complex.I • bondRows (S.complexAverages U j)
        (S.complexAverages V j) b) * S.complexAverages V j b.1 b.2) :
    retainedBackgroundMovedData ((Data.averages hr F).toLayer D) (D.averageRows W U V) =
      (ComplexData.piecewise (fun i hi ↦ S.bondsWithin i hi W) (S.complexAverages U)
        (Data.averages hr F).toComplex).toLayer D := by
  funext c
  obtain ⟨⟨⟨j, hj⟩, b, hb⟩, rfl⟩ := D.layerBondEquiv.surjective c
  rw [DomainSeq.layerBondEquiv_apply, retainedBackgroundMovedData, Data.toLayer_toLBond,
    ComplexData.toLayer_toLBond]
  have hj' : j ≤ S.k := Nat.le_of_lt_succ hj
  by_cases hw : b ∈ S.bondsWithin j hj' W
  · rw [DomainSeq.averageRows_toLBond hj' hb hw, ComplexData.piecewise_apply_of_mem hj' hw,
      hF j hj' b hb hw, ← hU j hj' b hb hw]
  rw [DomainSeq.averageRows_toLBond_of_notMem hj' hb hw, smul_zero, expU_zero, one_mul,
    ComplexData.piecewise_apply_of_notMem hj' hw]
  rfl

open SupportField in
/-- Restrict a minimiser to a refinement at the averages of the minimiser
itself (Core `prop:third-configuration`, “The form of the data”). The constant
`Kh` is that of the average rows. Only the actual norm of the input rows has
to fit in the new radius after multiplication by `Kh`. -/
theorem MinimiserConstants.IsMinimalOrbit.exists_restrict_minimiserAt
    (hK : K.IsMinimalOrbit hr hG) {B₆ : ℝ} (hB₆ : 0 ≤ B₆) :
    ∃ c Kh : ℝ, 0 < c ∧ 0 ≤ Kh ∧ ∀ ⦃S : Scales⦄, 2 ≤ S.mT →
      ∀ ⦃e : ℕ⦄ ⦃he : e ≤ S.mT⦄ ⦃R : ℕ⦄ [NeZero R] ⦃D : DomainSeq S e he R⦄, K.Fits D →
      ∀ ⦃e' : ℕ⦄ ⦃he' : e' ≤ S.mT⦄ ⦃R' : ℕ⦄ [NeZero R'] ⦃D' : DomainSeq S e' he' R'⦄,
      K.Fits D' → (∀ j, D'.Ω j ⊆ D.Ω j) →
      ∀ ⦃heM heM' : K.eM₁ ≤ S.mT + S.k⦄ (W : D.Support K.eM₁ heM K.R₂)
        (W' : D'.Support K.eM₁ heM' K.R₂), W'.sites ⊆ W.sites →
      ∀ ⦃a : ℝ⦄, 0 ≤ a → a ≤ c → ∀ ⦃Z : MinimiserCentre G S⦄,
      D.IsRegularCentre hr hG W.sites K.a₀v K.a₁v Z → IsRegularData hr D W.sites Z.data a →
      Z.bound = B₆ → ∀ ⦃ρ : ℝ⦄, D'.IsRegularCentre hr hG W'.sites K.a₀v K.a₁v
        ⟨Data.averages hr Z.field, Z.field, ρ, B₆⟩ →
      ∀ b ∈ rowPolydiscC G (LBond D.toSeqDom) c, ‖b‖ ≤ Z.radius → Kh * ‖b‖ ≤ ρ →
      ∀ U, U = D.complexAxialMinimiser hG W.sites Z.data Z.field Z.radius B₆
        (retainedBackgroundMovedData (Z.data.toLayer D) b) →
      D'.IsMinimiserAtDefined hG W'.sites K.a₀v ⟨Data.averages hr Z.field, Z.field, ρ, B₆⟩
        (S.complexAverages U) ∧
      EqOnBondsIn W'.sites U (D'.minimiserAt hG W'.sites
        ⟨Data.averages hr Z.field, Z.field, ρ, B₆⟩ (S.complexAverages U)) := by
  obtain ⟨cr, Kh, hcr, hKh, hrows⟩ := DomainSeq.exists_averageRows_complexAxialMinimiser hG L hB₆
  obtain ⟨ca, A, hca, hA, hac, hdata⟩ := hK.exists_data_of_mem_rowPolydisc
  obtain ⟨c, hc, h₁, h₂, h₃, h₄, h₅⟩ : ∃ c > (0 : ℝ), c ≤ ca ∧ Kh * c ≤ cr ∧
      K.B₃ * A * c ≤ cr ∧ (L : ℝ) ^ 2 * (K.B₃ * A) * c ≤ regAvgSmallConst G r L ∧
      2 * ((L : ℝ) ^ 2 * (K.B₃ * A)) * c ≤ K.a₁v := by
    simpa using exists_pos_forall_mul_le [(1, ca), (Kh, cr), (K.B₃ * A, cr),
      ((L : ℝ) ^ 2 * (K.B₃ * A), regAvgSmallConst G r L),
      (2 * ((L : ℝ) ^ 2 * (K.B₃ * A)), K.a₁v)]
      (by simp [hca, hcr, regAvgSmallConst_pos G hr.pos K.L_pos, K.a₁v_pos])
  refine ⟨min c cr, Kh, by positivity, hKh, ?_⟩
  intro S hm e he R _ D hD e' he' R' _ D' hD' hΩ heM heM' W W' hw a ha ha' Z hZ hreg hbd ρ hZ'
    b hb hbρ hρ U hU
  obtain rfl := hD.L_eq
  subst B₆ U
  have H := hK.minimiserHyp hD W
  have H' := hK.minimiserHyp hD' W'
  have hM := H.toMinimiserUniquenessHyp
  have hM' := H'.toMinimiserUniquenessHyp
  have hm₀ := K.B₃_nonneg
  have hA₀ : 0 ≤ A := by linarith
  have hb' := (le_min_iff.mp hb.2)
  have hmax := max_le (le_min_iff.mp ha').1 hb'.1
  have hsize : A * max a ‖b‖ ≤ K.a₁v :=
    (mul_le_mul_of_nonneg_left (hmax.trans h₁) hA₀).trans hac
  have hα : 0 ≤ K.B₃ * (A * max a ‖b‖) := by positivity
  have hαc : K.B₃ * (A * max a ‖b‖) ≤ K.B₃ * A * c := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_left hmax (by positivity)
  have hL := (mul_le_mul_of_nonneg_left hαc (sq_nonneg (S.L : ℝ))).trans_eq
    (mul_assoc _ _ _).symm
  have hL' := (mul_le_mul_of_nonneg_left hL zero_le_two).trans_eq (mul_assoc _ _ _).symm
  have hfields := H.axialMinimiser_mem_regularFields (TransportRule.mean S hr hG)
    (mul_nonneg hA₀ (le_max_of_le_left ha)) hsize
    (hreg.mono ((le_max_left _ ‖b‖).trans (le_mul_of_one_le_left (by positivity) hA)))
  rw [← hZ.restrict_field] at hfields
  have hf' := restrict_mem_regularFields_of_inter_subset (D' := D') hw
    (fun j ↦ inter_subset_left.trans (hΩ j)) hfields
  -- Both polydiscs are centred at the same field.
  have hrows₁ := hrows rfl hm D hD.two_mul_L_le H.hasCollar hZ.isBase hα (hαc.trans h₃)
    hfields D' hΩ hw H'.containsLayerBlocks hbρ hb'.2
  have hrows₂ := hrows rfl hm D' hD'.two_mul_L_le H'.hasCollar hZ'.isBase hα (hαc.trans h₃)
    hf' D' (fun _ ↦ Subset.rfl) Subset.rfl H'.containsLayerBlocks hρ
    ((mul_le_mul_of_nonneg_left hb'.1 hKh).trans h₂)
  obtain ⟨hav, hreal⟩ := hdata hD W ha ((le_min_iff.mp ha').1.trans h₁) (hb'.1.trans h₁)
    hZ hreg hbρ
  have hcell (j) (hj : j ≤ S.k) (d) (hd : d ∈ D'.layerBonds j hj)
      (hw' : d ∈ S.bondsWithin j hj W'.sites) :
      d ∈ S.bondsMeeting j hj (D.Ω j) ∧ S.bondCells hj d ⊆ W.sites :=
    ⟨Scales.mem_bondsMeeting.2 ((D'.mem_layerBonds.1 hd).1.imp (hΩ j ·) (hΩ j ·)),
      (H'.containsLayerBlocks j hj d hd (Scales.mem_bondsWithin.1 hw').1
        (Scales.mem_bondsWithin.1 hw').2).trans hw⟩
  have hav' (j) (hj : j ≤ S.k) (d) (hd : d ∈ D'.layerBonds j hj)
      (hw' : d ∈ S.bondsWithin j hj W'.sites) :
      ((Data.averages hr Z.field j d.1 d.2 : G.carrier) : GLN) =
        S.complexAverages Z.field.toConfig j d.1 d.2 := by
    obtain ⟨hm, hsub⟩ := hcell j hj d hd hw'
    rw [← Data.averages_apply_congr_of_restrict_eq
      (restrict_extend 1 (SupportField.restrict W.sites Z.field)) hj hsub]
    exact hav j hj d hm hsub
  let F (u : LBond D.toSeqDom → Mat) := D.complexAxialMinimiser hG W.sites Z.data Z.field
    Z.radius Z.bound (retainedBackgroundMovedData (Z.data.toLayer D) u)
  let rows (u) := D'.averageRows W'.sites (F u) Z.field.toConfig
  let Z' : MinimiserCentre G S := ⟨Data.averages hr Z.field, Z.field, ρ, Z.bound⟩
  let V (u) := retainedBackgroundMovedData (Z'.data.toLayer D') (rows u)
  let F' (u) := D'.complexAxialMinimiser hG W'.sites Z'.data Z'.field ρ Z.bound (V u)
  have hdef (u) (hu : u ∈ rowPolydiscC G (LBond D.toSeqDom) ‖b‖) :
      D'.IsComplexAxialMinimiserDefined hG W'.sites K.a₀v Z'.data Z'.field ρ Z.bound (V u) :=
    (hrows₂ _ (rowPolydiscC_mono (mul_le_mul_of_nonneg_left hu.2 hKh)
      (hrows₁ u hu).2.1)).1
  have heq (u) (hu : u ∈ rowPolydiscC G (LBond D.toSeqDom) ‖b‖) :
      V u = (ComplexData.piecewise (fun j hj ↦ S.bondsWithin j hj W'.sites)
        (S.complexAverages (F u)) Z'.data.toComplex).toLayer D' :=
    moved_averageRows hav' (hrows₁ u hu).2.2.2
  have hbc : b ∈ rowPolydiscC G (LBond D.toSeqDom) ‖b‖ := ⟨hb.1, le_rfl⟩
  change D'.IsMinimiserAtDefined hG W'.sites K.a₀v Z' (S.complexAverages (F b)) ∧
    EqOnBondsIn W'.sites (F b) (D'.minimiserAt hG W'.sites Z' (S.complexAverages (F b)))
  rw [DomainSeq.IsMinimiserAtDefined, DomainSeq.minimiserAt, ← heq b hbc]
  refine ⟨hdef b hbc, ?_⟩
  -- Continue each bond separately from real rows.
  intro d hd
  refine Units.ext (eqOn_rowPolydiscC_of_eqOn_rowPolydisc hG
    (f := fun u ↦ (F u d.1 d.2 : Mat)) (g := fun u ↦ (F' u d.1 d.2 : Mat))
    (fun u hu ↦ (hrows₁ u hu).1.analyticAt H.hasCollar.Ω_one_subset
      (retained_background_moved_data_analyticAt _ u) (bondsIn_mono hw hd))
    (fun u hu ↦ (hdef u hu).analyticAt H'.hasCollar.Ω_one_subset
      (fun c ↦ (retained_background_moved_data_analyticAt (Z'.data.toLayer D') (rows u) c).comp
        (hrows₁ u hu).2.2.1) hd) ?_ hbc)
  intro u hu
  have hu' := rowPolydisc_subset_rowPolydiscC hu
  obtain ⟨V₁, -, hV₁, hF, hAv, -⟩ := hreal u hu (hrows₁ u hu').1
  let U₁ := (axialMinimiser hr D W.sites hG (TransportRule.mean S hr hG) K.a₀v K.a₁v V₁).extend 1
  have hreg₁ := H.axialMinimiser_mem_regularFields (TransportRule.mean S hr hG)
    (mul_nonneg hA₀ (le_max_of_le_left ha)) hsize hV₁
  have hres : SupportField.restrict W.sites U₁ = _ := restrict_extend _ _
  rw [← hres] at hreg₁
  have hreg₂ := ((DomainSeq.HasSmallPlaquettesOn.of_restrict_mem_regularFields hα
    hreg₁).isRegularData_averages hr hD'.two_mul_L_le hΩ hw H'.hasCollar hα
    (hL.trans h₄)).mono (hL'.trans h₅)
  have hmin := hM.restrict_eq_axialMinimiser_averages H.hasCollar hM' H'.hasCollar hw hΩ
    (hV₁.mono hsize) hres hreg₂
  have huD := hdef u hu'
  rw [heq u hu'] at huD
  obtain ⟨U', hU', he'⟩ := hZ'.exists_centredMinimiser_eq hM' H'.hasCollar
    (V := S.complexAverages (F u)) (fun j hj b' hj' hw' ↦
      (hAv j hj b' (hcell j hj b' hj' hw').1 (hcell j hj b' hj' hw').2).symm) hreg₂ huD
  have hU : F' u = U'.toConfig := by
    unfold F'
    rw [heq u hu']
    exact hU'
  dsimp only
  rw [hU, show F u d.1 d.2 = U₁.toConfig d.1 d.2 from hF d (bondsIn_mono hw hd)]
  exact congrArg (fun g : G.carrier ↦ ((g : GLN) : Mat)) (congrFun (hmin.trans he'.symm) ⟨d, hd⟩)

namespace Label.AreSmallOld

open Blocks CubeGrid SmallFieldBlocks

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
  {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)}
  {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G}
  {Y₁ Y₂ Y₃ : Finset (C.pi n ℓ.ord_le).Idx} {Z : ℓ.ChainCentre G}
  {A : ℓ.ChainArguments N} {Wp : Finset (Site C.size)} {a ε η : ℝ}
  {K₁ : MinimiserConstants G 𝔫.cubeTest.r C.L} {Kd : BackgroundFieldNumbers}

local notation "D₁" => CubeGrid.unionSites (C.pi n ℓ.ord_le) Y₁
local notation "D₂" => CubeGrid.unionSites (C.pi n ℓ.ord_le) Y₂
local notation "D₃" => CubeGrid.unionSites (C.pi n ℓ.ord_le) Y₃
local notation "𝔖₁" => thirdSetting h𝒳 (StageNumbers.toBoundaryParams 𝔫) hL D₁
local notation "loc" => Label.labelSeqOn ℓ (StageNumbers.toBoundaryParams 𝔫) D₁
local notation "hₛ" => OperationParams.oldOrder (ROperationParams.toOperationParams P) n
local notation "c₁" => thirdConfig h𝒳 (StageNumbers.toBoundaryParams 𝔫) hL Wp D₁ D₂ D₃ Z A
local notation "c₂" => secondConfig h𝒳 (StageNumbers.toBoundaryParams 𝔫) hL Wp D₂ D₃ Z A
local notation "Z₁" => Label.thirdLink (ROperationParams.toOperationParams P) 𝒳
  (StageNumbers.toBoundaryParams 𝔫) D₁ Z
local notation "V" => DomainSeq.linkData (Label.toDomainSeq ℓ) (ChainCentre.pairLabelData
  (ROperationParams.toOperationParams P) 𝒳 Z A D₁) (ChainArguments.form₁ A) c₂
local notation "B₁" => DomainSeq.centredRows loc D₁ Z₁ V
local notation "hr₁" => CubeTestParams.hr
  (BoundaryParams.toCubeTestParams (StageNumbers.toBoundaryParams 𝔫))
local notation "hG₁" => CubeTestParams.hG
  (BoundaryParams.toCubeTestParams (StageNumbers.toBoundaryParams 𝔫))
local notation "Zr" => MinimiserCentre.mk (Data.averages hr₁ (ChainCentre.field₁ Z))
  (ChainCentre.field₁ Z) (BackgroundFieldNumbers.Cd Kd * ε) (BackgroundFieldNumbers.B₆ Kd)

/-- For the real centre of the third link, restriction is minimal for its own
averages. For the complex minimiser, the same restriction is the minimiser
about this centre, at its own complex averages. Regularity at `ε` and the
bound on the rows are exactly the inputs of `prop:third-configuration` (b). -/
theorem third_restriction (hK : K₁.IsMinimalOrbit hr₁ hG₁)
    (hO : 𝔫.toBoundaryParams.IsOfMinimiser K₁)
    (hS : HasSupportMovedMinimiser K₁ hr₁ hG₁ Kd)
    (hY : ℓ.IsConfigDomain 𝒳 Y₁) (h1 : 1 ≤ hₛ) (hn : hₛ < n)
    (hWp : D₁ ⊆ Wp ∪ ℓ.treatedRegion 𝒳)
    (hZ : (loc).IsRegularCentre hr₁ hG₁ D₁ K₁.a₀v K₁.a₁v Z₁)
    (hreg : IsRegularData hr₁ loc D₁ (Z₁).data a) (hbd : Z.bound = Kd.B₆)
    (ha : 0 ≤ a) (hac : a ≤ (hK.exists_restrict_minimiserAt Kd.B₆_nonneg).choose)
    (he : 0 ≤ ε) (hCd : Kd.Cd' * ε ≤ K₁.a₁v)
    (hav : IsRegularData hr₁ (𝔖₁).D' (𝔖₁).Y (Data.averages hr₁ Z.field₁) ε)
    (hm : ∀ i hi, G.IsMoveOn ((loc).layerBonds i hi ∩ C.bondsWithin i hi D₁)
      ((Z₁).data.toComplex i) η ((V) i)) (hη : 0 ≤ η) (hη' : η < Real.log 2)
    (hc : ‖B₁‖ ≤ (hK.exists_restrict_minimiserAt Kd.B₆_nonneg).choose)
    (hr : ‖B₁‖ ≤ Z.radius)
    (hρ : (hK.exists_restrict_minimiserAt Kd.B₆_nonneg).choose_spec.choose * ‖B₁‖ ≤ Kd.Cd * ε) :
    (𝔖₁).D'.IsRegularCentre hr₁ hG₁ (𝔖₁).Y K₁.a₀v K₁.a₁v Zr ∧
    (𝔖₁).D'.IsMinimiserAtDefined hG₁ (𝔖₁).Y K₁.a₀v Zr (C.complexAverages c₁) ∧
      EqOnBondsIn (𝔖₁).Y c₁ ((𝔖₁).D'.minimiserAt hG₁ (𝔖₁).Y Zr (C.complexAverages c₁)) := by
  have hM : 0 < 𝔫.toBoundaryParams.M₁ := hO.M₁_eq.symm ▸ K₁.M₁_pos
  have hg := 𝔫.toBoundaryParams.isUnion_grid_of_isUnion_pi
    (isUnion_unionSites (g := C.pi n ℓ.ord_le) Y₁)
  let W : (loc).Support K₁.eM₁ hO.eM₁_le K₁.R₂ := ℓ.toDomainSeq.localisedSeqSupport
    (hg.of_dvd (Scales.grid_side_dvd _ _ (hO.eM₁_le_eMc.trans (Nat.le_succ _))))
    (fun _ ↦ hg) hM hO.R₂_mul_M₁_le
  have hh := isHoleRefinement_thirdSetting (h𝒳 := h𝒳) (𝔟 := 𝔫.toBoundaryParams)
    (hL := hL) h1 hn hY.isConn hY.subset_of_nonempty_inter
  obtain ⟨W', hw'⟩ : (𝔖₁).IsSupport K₁.eM₁ hO.eM₁_le K₁.R₂ :=
    isSupport_outerSetting hh hM hO.eM₁_le_eM hO.R₂_mul_M₁_le
  have hΩ (j) : (𝔖₁).D'.Ω j ⊆ (loc).Ω j :=
    (thirdSetting_Ω_subset_inter h𝒳 𝔫.toBoundaryParams hL D₁ j).trans inter_subset_left
  have hw : W'.sites ⊆ W.sites := hw'.subset.trans (show (𝔖₁).Y ⊆ D₁ from sdiff_subset)
  have hD := K₁.fits_of_le rfl 𝔫.toBoundaryParams.heMc hO.R₂_mul_M₁_le (by norm_num) le_rfl loc
  have hD' := K₁.fits_of_le rfl 𝔫.toBoundaryParams.heMc hO.R₂_mul_M₁_le (by norm_num) le_rfl (𝔖₁).D'
  rw [← hw'] at hav ⊢
  have H := hK.minimiserHyp hD W
  have H' := hK.minimiserHyp hD' W'
  have hav' := hav.mono (Kd.le_of_Cd'_mul_le he hCd)
  have hmin := H.toMinimiserUniquenessHyp.restrict_eq_axialMinimiser_averages H.hasCollar
    H'.toMinimiserUniquenessHyp H'.hasCollar hw hΩ hZ.isRegularData hZ.restrict_field hav'
  have hZ' := hS.isRegularCentre hK hD' hO.L_mul_R₂_mul_M₁_le le_rfl W' he hCd
    (Z := Zr) hav hmin rfl rfl
  refine ⟨hZ', ?_⟩
  obtain ⟨hb, hb'⟩ := DomainSeq.centredRows_mem_rowPolydiscC (Z := Z₁) hG₁ hη hη' hm
  refine (hK.exists_restrict_minimiserAt Kd.B₆_nonneg).choose_spec.choose_spec.2.2
    C.two_le_mT hD hD' hΩ W W' hw ha hac hZ hreg hbd hZ' B₁ ⟨hb.1, hc⟩ hr hρ c₁ ?_
  rw [thirdConfig, inter_eq_left.2 hWp, DomainSeq.linkMinimiser_eq_minimiserAt,
    DomainSeq.minimiserAt, hb']
  change (loc).complexAxialMinimiser _ D₁ _ _ _ Z.bound _ = _
  rw [hbd]
  rfl

variable {ν : FlowNumbers} {ϑf : ℝ}
  {h v h₀₃ : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}

local notation "ref" => thirdReference h𝒳 hL h₀₃ v
local notation "U₁" => SupportField.restrict (LocalisedSetting.X 𝔖₁) (ChainCentre.base Z)
local notation "V₁" => Data.averages hr₁ (ChainCentre.field₁ Z)
local notation "V₀" => Data.averages hr₁ (ChainCentre.base Z)
local notation "rows" => ComplexData.transform (fun x ↦ (h x)⁻¹) (Data.toComplex V₁)

/-- Pass from the real row computation in “The link” of
`prop:third-configuration` to the centre for `lem:chain-link`. The move
estimate compares the averages of the pre-link field after the inner move
with those of the reference field. The errors of the two gauges are needed
only at the centres of the refinement. -/
theorem third_link_centre
    (hreg : (𝔖₁).D'.IsRegularCentre hr₁ hG₁ (𝔖₁).Y ν.a₀v ν.a₁v Zr)
    (hρ : ν.radius ≤ Kd.Cd * ε) (hbd : Kd.B₆ = ν.bound)
    (hc : (𝔖₁).D'.HasCollar (𝔖₁).Y)
    (hv : ∀ x, v x ∈ G.carrier) (h₃ : ∀ x, h₀₃ x ∈ G.carrier)
    (hη : 0 ≤ η) (hs : 8 * η ≤ 1 / 16)
    (hsmall : 64 * η ≤ (G.exists_isMoveOn_of_mem_sup).choose) (ht : 128 * η ≤ ϑf)
    (herr : ∀ x ∈ (𝔖₁).Y, ‖((h * (ref)⁻¹) (bc (𝔖₁).D'.toDomSeq x) : Mat) - 1‖ ≤ η)
    {W : Config N C.size}
    (hmove : ∀ i hi, G.IsMoveOn ((𝔖₁).D'.layerBonds i hi ∩ C.bondsWithin i hi (𝔖₁).Y)
      ((V₀).toComplex i) η (C.complexAverages W i))
    (hrow : ∀ i hi, ∀ b ∈ (𝔖₁).D'.layerBonds i hi, b ∈ C.bondsWithin i hi (𝔖₁).Y →
      ∃ E : Mat, ‖E‖ ≤ η ∧ (rows) i b.1 b.2 =
        expU (Complex.I • E) * C.complexAverages W i b.1 b.2) :
    (𝔖₁).IsLinkCentre hr₁ hG₁ ν ϑf U₁ ref Zr := by
  have hg (x) : (ref) x ∈ G.carrier := by
    rw [thirdReference]
    split
    exacts [hv _, h₃ _]
  let F : Data G C.toScales := fun i μ y ↦ if hi : i ≤ C.k then
    ⟨(ref) ((C.cells i hi).centre y), hg _⟩⁻¹ * (V₁) i μ y *
      ⟨(ref) ((C.cells i hi).centre (y + unit _ μ)), hg _⟩ else 1
  refine ⟨hreg, fun _ _ ↦ hg _, ⟨F, ?_, ?_⟩, hρ, hbd⟩
  swap
  · intro i hi b _ _
    change (V₁).toComplex i b.1 b.2 = _
    unfold F
    rw [ComplexData.transform, dite_eq_left hi, Data.toComplex_apply, Data.toComplex_apply,
      dite_eq_left hi]
    push_cast
    group
  intro i hi
  refine (G.exists_isMoveOn_of_mem_sup.choose_spec.2.2 (by positivity) hsmall ?_ ?_).mono
    subset_rfl (by linarith)
  · intro b _
    exact Subgroup.mem_sup_right (mul_mem (Subtype.prop _) (inv_mem (Subtype.prop _)))
  intro b hb
  obtain ⟨hl, hy⟩ := mem_inter.1 hb
  have hsub := (third_cells hc hl hy).trans
    (sdiff_subset.trans ((C.pi n ℓ.ord_le).subset_enlargeSites 1 _))
  have heq := Data.averages_apply_congr_of_restrict_eq (hr := hr₁)
    (SupportField.restrict_extend 1 U₁) hi hsub
  unfold F
  rw [Data.toComplex_apply, Data.toComplex_apply, heq, dite_eq_left hi]
  have hv₀ := ((V₀) i b.1 b.2).prop
  have hnear := (hmove i hi).norm_mul_inv_sub_one_le (by linarith) hb
  obtain ⟨E, hE, he⟩ := hrow i hi b hl hy
  have hn : ‖(((rows) i b.1 b.2 * ((V₀).toComplex i b.1 b.2)⁻¹ : GLN) : Mat) - 1‖ ≤ 8 * η := by
    have he' := norm_expU_I_smul_sub_one_le_two_mul (hE.trans (by linarith))
    rw [he, mul_assoc, Units.val_mul]
    have hu := norm_mul_mul_sub_one_le he' hnear (show ‖(1 : Mat) - 1‖ ≤ (0 : ℝ) by simp)
    rw [mul_one] at hu
    exact hu.trans (by nlinarith)
  obtain ⟨hx, hy⟩ := Scales.mem_bondsWithin.1 hy
  obtain ⟨hb₁, hb₂⟩ := (𝔖₁).D'.bc_centre_of_mem_layerBonds hl
  have hleft := herr _ hx
  have hright := herr _ hy
  rw [hb₁, Pi.mul_apply, Pi.inv_apply] at hleft
  rw [hb₂, Pi.mul_apply, Pi.inv_apply] at hright
  let x := (C.cells i hi).centre b.2
  let y := (C.cells i hi).centre (b.2 + unit _ b.1)
  let u : GLN := (V₀) i b.1 b.2
  have hl' : ‖(((ref) x)⁻¹ * h x : GLN).val - 1‖ ≤ 8 * η := by
    rw [show ((ref) x)⁻¹ * h x =
      ((ref) x)⁻¹ * (h x * ((ref) x)⁻¹) * ((ref) x)⁻¹⁻¹ by group]
    rw [LatticePaths.norm_conj_sub_one' (G.unitary _ (inv_mem (hg x)))]
    exact hleft.trans (by linarith)
  have hr' : ‖((u * ((ref) y)⁻¹ * (h y * ((ref) y)⁻¹) * (u * ((ref) y)⁻¹)⁻¹ : GLN) : Mat) -
      1‖ ≤ 8 * η :=
    (LatticePaths.norm_conj_sub_one' (G.unitary _ (mul_mem hv₀ (inv_mem (hg y))))).trans_le
      (hright.trans (by linarith))
  have hn' := norm_mul_mul_inv_sub_one_le hs hl' hn hr'
  rw [ComplexData.transform, dite_eq_left hi, Data.toComplex_apply, Data.toComplex_apply,
    inv_inv] at hn'
  change ‖((((ref) x)⁻¹ * ((V₁) i b.1 b.2 : GLN) * (ref) y * u⁻¹ : GLN) : Mat) - 1‖ ≤ _
  rw [show ((ref) x)⁻¹ * ((V₁) i b.1 b.2 : GLN) * (ref) y * u⁻¹ =
    ((ref) x)⁻¹ * h x * ((h x)⁻¹ * ((V₁) i b.1 b.2 : GLN) * h y * u⁻¹) *
      (u * ((ref) y)⁻¹ * (h y * ((ref) y)⁻¹) * (u * ((ref) y)⁻¹)⁻¹)⁻¹ by group]
  exact hn'.trans (by linarith)

end Label.AreSmallOld

end CoreLean.WilsonLoop
