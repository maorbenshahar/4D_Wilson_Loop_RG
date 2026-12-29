module

public import CoreLean.WilsonLoop.Core.ThirdInsideExtension
public import CoreLean.WilsonLoop.Core.ThirdInsideHalf
public import CoreLean.WilsonLoop.Core.ThirdInsideSurface
public import CoreLean.WilsonLoop.Core.ThirdPairBox

/-!
# The three moves in a component at the same data

## Main definitions

* `ThirdInsideFields` collects the three forms, the three gauges and the last-test field.
* `Label.IsThirdInside` gives the identities and bounds in the units of the label.

## Main statements

* `IsMoveBoundAt.insideBound` absorbs the Hölder constant in the bound.
* `MinimiserConstants.IsMinimalOrbit.exists_thirdInside` chooses the moves simultaneously,
  keeping the first move holomorphic on the row polydisc.

## References

Core, `prop:third-inside`, `eq:third-inside`, `eq:third-inside-bounds`.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks LatticeKappa

variable {N : ℕ} {G : GaugeGroup N} {S : Scales}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

namespace Label

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
  {X : Finset (C.pi n ℓ.ord_le).Idx}

/-- A move on the supported box with the same configuration on layer zero remains a move
after changing the background continuation and extending its form by zero. -/
theorem extend_inside_move [NeZero N] {c c' V V' : Config N C.size}
    {H : Form1 N C.size} {w : Site C.size → GLN}
    (h : EqOnBondsIn (ℓ.boxHalfSites P X) c ((expMul (C.spacing 0 : ℂ) H V).gauge w))
    (hc : EqOnBondsIn (ℓ.boxHalfSites P X) c c') (hv : EqOnBondsIn (ℓ.boxHalfSites P X) V V')
    (heq : EqOnBondsIn (ℓ.boxHalfSites P X \ ℓ.Ω 1) c' V')
    (hw : ∀ x ∉ ℓ.Ω 1, w x = 1) (hs : ∀ μ x, C.spacing 0 * ‖H μ x‖ ≤ 1 / 2) :
    EqOnBondsIn (ℓ.boxHalfSites P X) c'
      ((expMul (C.spacing 0 : ℂ) (ℓ.extendInsideForm H) V').gauge w) ∧
      EqOnBondsIn (ℓ.boxHalfSites P X \ ℓ.Ω 1) H 0 := by
  constructor
  · intro b hb
    rw [← hc b hb, h b hb, Config.gauge, Config.gauge, expMul, expMul,
      hv b hb, extendInsideForm_eq H b hb]
  · intro b hb
    have hb' := bondsIn_mono sdiff_subset hb
    obtain ⟨hx, hy⟩ := mem_bondsIn.1 hb
    refine form_eq_zero_of_move_eq_self (U := V) (hw _ (mem_sdiff.1 hx).2)
      (hw _ (mem_sdiff.1 hy).2) (hs _ _) ?_
    exact (hv b hb').trans ((heq b hb).symm.trans ((hc b hb').symm.trans (h b hb')))

variable (ℓ P X) in
/-- `eq:third-inside` and `eq:third-inside-bounds` for one component, with a common bound
before the layer factor. The surface strip has width `d` in lattice steps.

The Core names all of `Y_h^-`. By the convention after `def:successive-sequences` we read
the interior bounds on `Y_h^- ∩ W⁺` (MathePhysics#87). -/
structure IsThirdInside (cr c : Config N C.size) (F : ThirdInsideFields G C.toScales)
    (β e : ℝ) (d : ℕ) : Prop where
  inner : IsFormMove G (ℓ.boxHalfSites P X) (C.spacing 0) cr F.innerForm F.innerGauge c
  real_eq : EqOnBondsIn (ℓ.boxHalfSites P X) cr
    ((expMul (C.spacing 0 : ℂ) F.realForm F.half.toConfig).gauge fun x ↦ F.realGauge x)
  /-- The complex field agrees with its centre on layer zero of the geometric box. -/
  layer_zero : EqOnBondsIn (ℓ.oldNbhd X (P.oldOrder n) 3 \ ℓ.Ω 1) c cr
  /-- The forms on the bonds of layer zero vanish, including those leaving the support. -/
  inner_zero : EqOnBondsIn (ℓ.oldNbhd X (P.oldOrder n) 3 \ ℓ.Ω 1) F.innerForm 0
  real_zero : EqOnBondsIn (ℓ.oldNbhd X (P.oldOrder n) 3 \ ℓ.Ω 1) F.realForm 0
  /-- Both gauges fix the sites of layer zero. -/
  gauges_one : ∀ x ∉ ℓ.Ω 1, F.innerGauge x = 1 ∧ F.realGauge x = 1
  surface_eq : EqOnBondsIn (ℓ.oldNbhd X (P.oldOrder n) 3 \ ℓ.oldNbhd X (P.oldOrder n) 1)
    F.half.toConfig ((expMul (C.spacing 0 : ℂ) F.surfaceForm 1).gauge fun x ↦ F.surfaceGauge x)
  real_mem : ∀ μ x, F.realForm μ x ∈ G.lie
  surface_mem : ∀ μ x, F.surfaceForm μ x ∈ G.lie
  inner_le : ∀ x ∈ ℓ.boxHalfInner P.toOperationParams X,
    InsideBoundAt C.toScales cr F.innerForm F.innerGauge (ℓ.toDomainSeq.toDomSeq.sc x) x β
      (oldLayerDecay C.L (P.oldOrder n) (ℓ.toDomainSeq.toDomSeq.sc x) * e)
  real_le : ∀ x ∈ ℓ.boxHalfInner P.toOperationParams X,
    InsideBoundAt C.toScales F.half.toConfig F.realForm (fun z ↦ F.realGauge z)
      (ℓ.toDomainSeq.toDomSeq.sc x) x β
      (oldLayerDecay C.L (P.oldOrder n) (ℓ.toDomainSeq.toDomSeq.sc x) * e)
  surface_le : ∀ x ∈ ℓ.chainStrip P.toOperationParams {X} d,
    InsideBoundAt C.toScales 1 F.surfaceForm (fun z ↦ F.surfaceGauge z) (P.oldOrder n) x β e

end Label

/-- Real moves of `eq:third-inside` on the bonds of the support. -/
theorem eqOnBondsIn_of_restrict_spacingMove {Y : Finset (Site S.size)}
    {U V : GField G S.size} {H : Form1 N S.size} {hH : ∀ μ x, H μ x ∈ G.lie}
    {w : Site S.size → G.carrier}
    (h : SupportField.restrict Y U = SupportField.restrict Y (V.spacingMove hH w)) :
    EqOnBondsIn Y U.toConfig ((expMul (S.spacing 0 : ℂ) H V.toConfig).gauge fun x ↦ w x) := by
  rw [← GField.toConfig_move_smul V hH]
  exact eqOnBondsIn_toConfig_iff.2 fun b hb ↦ congrFun h ⟨b, hb⟩

open GaugeGroup RetainedVariational SequenceIndex

variable [NeZero N] [CompactSpace G.carrier] {r : ℝ} {L : ℕ}
  {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput}

/-- The threshold and bounds in `prop:third-inside`, uniform in the component, volume
and choice of regular centre.

The Core names all of `Y_h^-`. By the convention after `def:successive-sequences` we read
the interior bounds on `Y_h^- ∩ W⁺` (MathePhysics#87). -/
def MinimiserConstants.GivesThirdInside (K : MinimiserConstants G r L) (Q : ComparisonConstants)
    (B₆ c Kh a ρ C₁ C₂ C₃ : ℝ) (m : ℕ) (hr : G.IsLogRadius r) (hG : G.LieInput) : Prop :=
  ∀ ⦃T : CubeSystem⦄ ⦃n : ℕ⦄ ⦃ℓ : Label T n⦄ ⦃P : ROperationParams⦄
    ⦃X : Finset (T.pi n ℓ.ord_le).Idx⦄ ⦃𝔫 : StageNumbers T G⦄ ⦃eMc : ℕ⦄,
    m ≤ eMc → 𝔫.MinimiserSetting K hr hG eMc → 𝔫.UsesMeanTransports → 28 ≤ T.L →
    ℓ.IsSmallOld P.toOperationParams X → P.aStar ≤ a →
    ∀ ⦃cR CR : ℝ⦄, K.IsLocalReferenceConstants hG eMc cR CR → K.B₃ * P.aStar ≤ cR →
    CR * (K.B₃ * P.aStar) ≤ WalkLocal.retainedVectorSchauderGaugeCutoff N →
    ∀ ⦃V : Data G T.toScales⦄, ℓ.IsBoxHalfRegular P X 𝔫 V →
    ∀ ⦃Y₁ : Finset (Site T.size)⦄, ℓ.oldNbhd X (P.oldOrder n) 3 ⊆ Y₁ →
    ∀ ⦃heM₁ : K.eM₁ ≤ T.mT + T.k⦄
      (W₁ : (ℓ.labelSeqOn 𝔫.toBoundaryParams Y₁).Support K.eM₁ heM₁ K.R₂),
    ∀ ⦃ε₁ ε' s : ℝ⦄, 0 ≤ ε₁ → ε₁ ≤ c → 0 ≤ s → s ≤ c → 0 ≤ ε' → ε' ≤ K.a₁v →
    K.B₃ * ε' ≤ cR → CR * (K.B₃ * ε') ≤ WalkLocal.retainedVectorSchauderGaugeCutoff N →
    ∀ ⦃Z : MinimiserCentre G T.toScales⦄, (ℓ.labelSeqOn 𝔫.toBoundaryParams Y₁).IsRegularCentre
      𝔫.cubeTest.hr 𝔫.cubeTest.hG W₁.sites K.a₀v K.a₁v Z →
    IsRegularData 𝔫.cubeTest.hr (ℓ.labelSeqOn 𝔫.toBoundaryParams Y₁) W₁.sites Z.data ε₁ →
    IsRegularData 𝔫.cubeTest.hr (ℓ.boxHalfSeq P X 𝔫) (ℓ.boxHalfSites P X)
      (Data.averages 𝔫.cubeTest.hr Z.field) ε' →
    Z.bound = B₆ → s ≤ Z.radius →
    ∀ ⦃B : (j : ℕ) → Fin 4 × Site (T.cellNum j) → LieSpace 𝔫.cubeTest.hG⦄ ⦃t br : ℝ⦄,
      ℓ.IsThirdRealConfig P X 𝔫 V (ℓ.labelSeqOn 𝔫.toBoundaryParams Y₁) Z.data Q.a₀
        (SupportField.restrict W₁.sites Z.field) B t br → t ≤ ρ → 0 ≤ br →
    ∃ F : (LBond (ℓ.labelSeqOn 𝔫.toBoundaryParams Y₁).toSeqDom →
        Matrix (Fin N) (Fin N) ℂ) → ThirdInsideFields G T.toScales,
      AnalyticOnNhd ℂ (fun b ↦ (F b).innerForm) (rowPolydiscC G _ s) ∧
      (∀ x, AnalyticOnNhd ℂ (fun b ↦ ((F b).innerGauge x : Matrix (Fin N) (Fin N) ℂ))
        (rowPolydiscC G _ s)) ∧
      (∀ b, (F b).half = (ℓ.boxHalfMinimiser P X 𝔫 V).extend V.background) ∧
      ∀ b ∈ rowPolydiscC G _ s,
        (ℓ.labelSeqOn 𝔫.toBoundaryParams Y₁).IsComplexAxialMinimiserDefined 𝔫.cubeTest.hG
          W₁.sites K.a₀v Z.data Z.field Z.radius Z.bound
            (retainedBackgroundMovedData (Z.data.toLayer _) b) ∧
        ∀ ⦃b₀ : ℝ⦄, 0 ≤ b₀ → ℓ.IsInsideDatum P X 𝔫 Y₁ b b₀ →
        ∀ ⦃β e : ℝ⦄, 0 < β → β < 1 →
          insideFactor β * (C₁ * (b₀ + Real.exp (-(Q.δ₂ / 32 *
            (T.L * T.M * T.R (P.oldOrder n + 1)))) * (Kh * ‖b‖))) ≤ e →
          insideFactor β * (C₂ * (br + Real.exp (-(Q.δ₂ / 32 *
            (T.L * T.M * T.R (P.oldOrder n + 1)))) * t)) ≤ e →
          insideFactor β * (C₃ * Real.exp (-(Q.δ₂ / 4 *
            (T.L * T.M * T.R (P.oldOrder n + 1)))) * P.aStar) ≤ e →
          ℓ.IsThirdInside P X Z.field.toConfig
            ((ℓ.labelSeqOn 𝔫.toBoundaryParams Y₁).complexAxialMinimiser 𝔫.cubeTest.hG W₁.sites
              Z.data Z.field Z.radius Z.bound
                (retainedBackgroundMovedData (Z.data.toLayer _) b))
            (F b) β e (Label.chainWidth T n P.toOperationParams / 4)

/-- **The three identities at the same data** (Core, `prop:third-inside`). The half minimiser
uses the data `V` of the term. The regular centre gives both the background of the first move
and the configuration of the second. Only the first move varies with the row `b`.

Any common upper bound `e` of the three displayed numbers works, in particular their maximum.
In the first two, the data bounds are left explicit so one can insert the box estimates for
`b₀`, `br` and the bounds by `C_d ε'₁` for `Kh ‖b‖`, `t`. The last has rate `δ₂/4`.

The Core names all of `Y_h^-`. By the convention after `def:successive-sequences` we read
the interior bounds on `Y_h^- ∩ W⁺` (MathePhysics#87). -/
theorem MinimiserConstants.IsMinimalOrbit.exists_thirdInside (hK : K.IsMinimalOrbit hr hG)
    {Q : ComparisonConstants} (hQ : Q.ComparesAt hG hr L K.eM₁ K.R₂) {B₆ : ℝ} (hB₆ : 0 ≤ B₆) :
    ∃ (c Kh a ρ C₁ C₂ C₃ : ℝ) (m : ℕ),
      0 < c ∧ 0 ≤ Kh ∧ 0 < a ∧ a ≤ K.a₁v ∧ 0 < ρ ∧ 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ 0 ≤ C₃ ∧
      K.GivesThirdInside Q B₆ c Kh a ρ C₁ C₂ C₃ m hr hG := by
  obtain ⟨c, Kh, C₁, m₁, hc, hKh, hC₁, first⟩ := hK.exists_thirdFamily hQ hB₆
  obtain ⟨a, ρ, C₂, m₂, ha, ha₁, hρ, hC₂, second⟩ := hK.exists_eq_move_boxHalfMinimiser hQ
  obtain ⟨a', C₃, m₃, ha', -, hC₃, third⟩ := hK.exists_boxHalfMinimiser_eq_move_one hQ
  refine ⟨c, Kh, min a a', ρ, C₁, C₂, C₃, max m₁ (max m₂ m₃), hc, hKh, lt_min ha ha',
    (min_le_left _ _).trans ha₁, hρ, hC₁, hC₂, hC₃, ?_⟩
  unfold GivesThirdInside
  intro T n ℓ P X 𝔫 eMc hm hS h𝔱 hL hX haS cR CR hR hcR hCR V hV Y₁ hY heM₁ W₁ ε₁ ε' s
    hε₁ hε₁c hs hsc hε' hε'a hcR' hCR' Z hZ hZε hZ' hbd hrad B t br hU ht hbr
  obtain ⟨hm₁, hm₂, hm₃⟩ := (max_le_iff.mp hm).imp_right max_le_iff.mp
  obtain ⟨haS, haS'⟩ := le_min_iff.mp haS
  obtain ⟨H₃, hH₃, w₃, eq₃, bd₃⟩ := third hm₃ hS h𝔱 hL hX haS' hV
  obtain ⟨H₂, hH₂, w₂, eq₂, hw₂, hs₂, bd₂⟩ :=
    second hm₂ hS h𝔱 hL hX haS hR hcR hCR hV hU ht hbr
  obtain ⟨H₁, w₁, hH₁, hw₁, hw₀, hlog, hs₁, hfirst⟩ := first hm₁ hS hL hX hR hY W₁
    hU.boxHalfSites_subset
    hε₁ hε₁c hs hsc hε' hε'a hcR' hCR' hZ hZε hZ' hbd hrad
  have hreal := eqOnBondsIn_of_restrict_spacingMove (S := T.toScales) (H := H₂) (hH := hH₂)
    (w := w₂) eq₂
  have hsurf := eqOnBondsIn_of_restrict_spacingMove (S := T.toScales) (H := H₃) (hH := hH₃)
    (w := w₃) eq₃
  rw [GField.toConfig_one] at hsurf
  have hu := (SupportField.eqOnBondsIn_toConfig_extend_restrict W₁.sites Z.field 1).mono
    hU.boxHalfSites_subset
  have hv := SupportField.eqOnBondsIn_extend 1 V.background (ℓ.boxHalfMinimiser P X 𝔫 V)
  have hv₀ : EqOnBondsIn (ℓ.boxHalfSites P X \ ℓ.Ω 1) Z.field.toConfig
      ((ℓ.boxHalfMinimiser P X 𝔫 V).extend V.background).toConfig := by
    intro d hd
    have hd' := bondsIn_mono (sdiff_subset.trans inter_subset_left) hd
    obtain ⟨hx, hy⟩ := mem_bondsIn.1 hd
    have h := hU.eq_boxHalfMinimiser_of_layer_zero hS hX hV hd' (mem_sdiff.1 hx).2
      (mem_sdiff.1 hy).2
    exact ((SupportField.eqOnBondsIn_toConfig_extend_restrict W₁.sites Z.field V.background)
      d (bondsIn_mono (sdiff_subset.trans hU.boxHalfSites_subset) hd)).symm.trans
        (congrArg Subtype.val h)
  obtain ⟨heq₂, hz₂⟩ := Label.extend_inside_move hreal hu hv hv₀
    (fun x hx ↦ congrArg Subtype.val (hw₂ x hx)) hs₂
  refine ⟨fun b ↦ { half := (ℓ.boxHalfMinimiser P X 𝔫 V).extend V.background
                    innerForm := ℓ.extendInsideForm (H₁ b), realForm := ℓ.extendInsideForm H₂
                    surfaceForm := H₃, innerGauge := w₁ b, realGauge := w₂, surfaceGauge := w₃ },
    ?_, hw₁, fun _ ↦ rfl, fun b hb ↦ ?_⟩
  · intro b hb
    refine analyticAt_pi_iff.2 fun μ ↦ analyticAt_pi_iff.2 fun x ↦ ?_
    by_cases h : (μ, x) ∈ bondsIn ℓ.supportPlus
    · simpa only [Label.extendInsideForm, ite_eq_left h] using
        analyticAt_pi_iff.1 (analyticAt_pi_iff.1 (hH₁ b hb) μ) x
    · simp only [Label.extendInsideForm, ite_eq_right h]
      exact analyticAt_const
  obtain ⟨hdef, hmove, bd₁⟩ := hfirst b hb
  refine ⟨hdef, fun b₀ hb₀ hdat β e hβ hβ' he₁ he₂ he₃ ↦ ?_⟩
  obtain rfl : 𝔫.cubeTest.r = r := hS.r_eq
  have hm := hS.isMinimalOrbit.minimiserHyp
    (hS.fits hS.eMc_eq.ge (by norm_num) (ℓ.labelSeqOn 𝔫.toBoundaryParams Y₁)) W₁
  have hoff : EqOnBondsIn (ℓ.oldNbhd X (P.oldOrder n) 3 \ ℓ.Ω 1)
      ((ℓ.labelSeqOn 𝔫.toBoundaryParams Y₁).complexAxialMinimiser 𝔫.cubeTest.hG W₁.sites
        Z.data Z.field Z.radius Z.bound (retainedBackgroundMovedData (Z.data.toLayer _) b))
      Z.field.toConfig := by
    intro d hd
    obtain ⟨hx, hy⟩ := mem_bondsIn.1 hd
    exact hdat.eq_centre_of_layer_zero hX hm hZ hrad hlog hb (bondsIn_mono sdiff_subset hd)
      (mem_sdiff.1 hx).2 (mem_sdiff.1 hy).2
  obtain ⟨heq₁, hz₁⟩ := Label.extend_inside_move (H := H₁ b) (w := w₁ b) (fun d hd ↦ by
    rw [hmove.eq_gauge_moveC d hd]
    simp only [Config.gauge, expMul, AverageHolo.moveC, Pi.smul_apply, smul_smul])
    (.refl _ _) hu (hoff.mono (sdiff_subset_sdiff inter_subset_left Subset.rfl))
    (hw₀ b hb) (hs₁ b hb)
  refine {
    inner := ⟨fun d hd ↦ ?_, fun μ x ↦ ?_, hmove.gauge_mem_complexified⟩
    real_eq := heq₂
    layer_zero := hoff
    inner_zero := Label.extendInsideForm_zero hz₁
    real_zero := Label.extendInsideForm_zero hz₂
    gauges_one := fun x hx ↦ ⟨hw₀ b hb x hx, hw₂ x hx⟩
    surface_eq := hsurf
    real_mem := fun μ x ↦ ?_
    surface_mem := hH₃
    inner_le := fun x hx ↦ Label.insideBoundAt_extend hX hL hx
      ((bd₁ hb₀ hdat).insideBound hX hβ hβ' he₁ x hx) hu hz₁
    real_le := fun x hx ↦ Label.insideBoundAt_extend hX hL hx
      (bd₂.insideBound hX hβ hβ' he₂ x hx) hv hz₂
    surface_le := fun x hx ↦ (bd₃ x hx).insideBound hβ hβ' he₃ }
  · rw [heq₁ d hd]
    simp only [Config.gauge, expMul, AverageHolo.moveC, Pi.smul_apply, smul_smul]
  · simp only [Label.extendInsideForm]
    split_ifs
    · exact hmove.mem_lieC _ _
    · exact GaugeGroup.lie_subset_lieC G.zero_mem_lie
  · simp only [Label.extendInsideForm]
    split_ifs
    · exact hH₂ _ _
    · exact G.zero_mem_lie

end CoreLean.WilsonLoop

end
