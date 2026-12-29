module

public import CoreLean.WilsonLoop.Core.ThirdInsideComplex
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

/-- The common multiplier for the Hölder estimate in `eq:third-inside-bounds`. -/
def insideFactor (β : ℝ) : ℝ := 9 * InteriorSchauder.CI β + 4

/-- The estimates of one line of `eq:third-inside-bounds`, including the sum needed in
`lem:last-test-background`(i) and the Hölder modulus at exponent `β`. -/
structure InsideBoundAt (S : Scales) (V : Config N S.size) (H : Form1 N S.size)
    (w : Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ) (j : ℕ) (x : Site S.size) (β e : ℝ) :
    Prop where
  unit : IsUnitBoundAt S V H j (S.L ^ j) β x e e
  sum_le : unitNorm V H (S.spacing j) x + S.spacing j ^ 3 *
    ‖fun μ ↦ Ds2 (S.spacing 0 : ℂ) V (D1 (S.spacing 0 : ℂ) V H) μ x‖ ≤ e
  gauge_le : ‖(w x : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ e

/-- The second difference in one direction in `eq:third-inside-bounds`. -/
theorem InsideBoundAt.second_le {V : Config N S.size} {H : Form1 N S.size}
    {w : Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ} {j : ℕ} {x : Site S.size} {β e : ℝ}
    (h : InsideBoundAt S V H w j x β e) (μ : Fin 4) :
    S.spacing j ^ 3 * ‖Ds2 (S.spacing 0 : ℂ) V (D1 (S.spacing 0 : ℂ) V H) μ x‖ ≤ e :=
  (mul_le_mul_of_nonneg_left (norm_le_pi_norm (fun ν ↦
    Ds2 (S.spacing 0 : ℂ) V (D1 (S.spacing 0 : ℂ) V H) ν x) μ)
    (pow_nonneg (S.spacing_pos j).le 3)).trans
      ((le_add_of_nonneg_left (unitNorm_nonneg (S.spacing_pos j).le)).trans h.sum_le)

/-- Pass from the comparison estimate to one number for all the bounds of
`eq:third-inside-bounds`. -/
theorem IsMoveBoundAt.insideBound {V : GField G S.size} {H : Form1 N S.size}
    {w : Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ} {j : ℕ} {x : Site S.size} {q β e : ℝ}
    (h : IsMoveBoundAt V H w j x q) (hβ : 0 < β) (hβ' : β < 1)
    (he : insideFactor β * q ≤ e) : InsideBoundAt S V.toConfig H w j x β e := by
  have hq : q ≤ e := (le_mul_of_one_le_left ((norm_nonneg _).trans h.gauge_le)
    (show 1 ≤ insideFactor β by
      unfold insideFactor
      linarith [InteriorSchauder.CI_nonneg hβ hβ'])).trans he
  refine ⟨(h.isUnitBoundAt β hβ hβ').mono hq he, ?_, h.gauge_le.trans hq⟩
  have := S.spacing_pos j
  refine le_trans ?_ (h.size_le.trans hq)
  rw [comparisonFieldSize]
  exact add_le_add le_rfl (le_add_of_nonneg_right (by positivity))

/-- The fields of `eq:third-inside` on a component. Real gauges and the half minimiser
take values in the group on the whole torus. -/
structure ThirdInsideFields (G : GaugeGroup N) (S : Scales) where
  half : GField G S.size
  innerForm : Form1 N S.size
  realForm : Form1 N S.size
  surfaceForm : Form1 N S.size
  innerGauge : Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ
  realGauge : Site S.size → G.carrier
  surfaceGauge : Site S.size → G.carrier

namespace Label

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
  {X : Finset (C.pi n ℓ.ord_le).Idx}

/-- The layer of the truncated sequence at a site of `Y_h` is that of the label
(Core, `prop:third-inside`). -/
theorem IsSmallOld.sc_truncate_of_mem_oldNbhd_three (hX : ℓ.IsSmallOld P.toOperationParams X)
    {x : Site C.size} (hx : x ∈ ℓ.oldNbhd X (P.oldOrder n) 3) :
    (ℓ.toDomainSeq.truncate (P.oldOrder n)).toDomSeq.sc x = ℓ.toDomainSeq.toDomSeq.sc x := by
  have hj := hX.areSmallOld_singleton.sc_label_le_oldOrder (Y := X) (x := x)
    (mem_inter.2 ⟨hX.oldNbhd_subset_unionSites le_rfl hX.oldOrder_lt (by norm_num) hx,
      mem_chainNbhd.2 ⟨X, mem_singleton_self _, hx⟩⟩)
  apply Eq.symm
  apply (ℓ.toDomainSeq.truncate _).mem_sdiff_iff_eq_sc.1
  rw [mem_sdiff, DomainSeq.truncate_Ω_of_le hj]
  exact ⟨(mem_sdiff.1 (ℓ.toDomainSeq.mem_sdiff_sc x)).1, fun h ↦
    (mem_sdiff.1 (ℓ.toDomainSeq.mem_sdiff_sc x)).2 (DomainSeq.truncate_Ω_subset _ _ h)⟩

/-- The first or second line of `eq:third-inside-bounds` in the layer of the label.
The factor `λ_j` multiplies the full right side, including the exponential tail. -/
theorem HasInsideBounds.insideBound (hX : ℓ.IsSmallOld P.toOperationParams X)
    {V : GField G C.size} {H : Form1 N C.size} {w : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    {δ K t b β e : ℝ} (h : ℓ.HasInsideBounds P.toOperationParams X V H w δ K t b)
    (hβ : 0 < β) (hβ' : β < 1)
    (he : insideFactor β * (K * (b + Real.exp (-(δ / 32 *
      (C.L * C.M * C.R (P.oldOrder n + 1)))) * t)) ≤ e)
    (x : Site C.size) (hx : x ∈ ℓ.boxHalfInner P.toOperationParams X) :
    InsideBoundAt C.toScales V.toConfig H w (ℓ.toDomainSeq.toDomSeq.sc x) x β
      (oldLayerDecay C.L (P.oldOrder n) (ℓ.toDomainSeq.toDomSeq.sc x) * e) := by
  have hb := h.isMoveBoundAt x hx
  rw [hX.sc_truncate_of_mem_oldNbhd_three (mem_boxHalfInner.1 hx).1] at hb
  refine hb.insideBound hβ hβ' (le_trans (le_of_eq ?_)
    (mul_le_mul_of_nonneg_left he (oldLayerDecay_nonneg _ _ _)))
  ring

variable (ℓ P X) in
/-- `eq:third-inside` and `eq:third-inside-bounds` for one component, with a common bound
before the layer factor. The surface strip has width `d` in lattice steps. -/
structure IsThirdInside (cr c : Config N C.size) (F : ThirdInsideFields G C.toScales)
    (β e : ℝ) (d : ℕ) : Prop where
  inner : IsFormMove G (ℓ.oldNbhd X (P.oldOrder n) 3) (C.spacing 0) cr F.innerForm F.innerGauge c
  real_eq : EqOnBondsIn (ℓ.oldNbhd X (P.oldOrder n) 3) cr
    ((expMul (C.spacing 0 : ℂ) F.realForm F.half.toConfig).gauge fun x ↦ F.realGauge x)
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
and choice of regular centre. -/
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
    IsRegularData 𝔫.cubeTest.hr (ℓ.boxHalfSeq P X 𝔫) (ℓ.oldNbhd X (P.oldOrder n) 3)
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
      (∀ b, (F b).half = (ℓ.boxHalfMinimiser P X 𝔫 V).extend 1) ∧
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
          ℓ.IsThirdInside P X ((SupportField.restrict W₁.sites Z.field).extend 1).toConfig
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
The threshold `m` can be chosen before the centre bound `B₆`. -/
theorem MinimiserConstants.IsMinimalOrbit.exists_thirdInside_uniform (hK : K.IsMinimalOrbit hr hG)
    {Q : ComparisonConstants} (hQ : Q.ComparesAt hG hr L K.eM₁ K.R₂) :
    ∃ m : ℕ, ∀ ⦃B₆ : ℝ⦄, 0 ≤ B₆ → ∃ c Kh a ρ C₁ C₂ C₃ : ℝ,
      0 < c ∧ 0 ≤ Kh ∧ 0 < a ∧ a ≤ K.a₁v ∧ 0 < ρ ∧ 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ 0 ≤ C₃ ∧
      K.GivesThirdInside Q B₆ c Kh a ρ C₁ C₂ C₃ m hr hG := by
  obtain ⟨m₁, H⟩ := hK.exists_thirdFamily_uniform hQ
  obtain ⟨a, ρ, C₂, m₂, ha, ha₁, hρ, hC₂, second⟩ := hK.exists_eq_move_boxHalfMinimiser hQ
  obtain ⟨a', C₃, m₃, ha', -, hC₃, third⟩ := hK.exists_boxHalfMinimiser_eq_move_one hQ
  refine ⟨max m₁ (max m₂ m₃), ?_⟩
  intro B₆ hB₆
  obtain ⟨c, Kh, C₁, hc, hKh, hC₁, first⟩ := H hB₆
  refine ⟨c, Kh, min a a', ρ, C₁, C₂, C₃, hc, hKh, lt_min ha ha',
    (min_le_left _ _).trans ha₁, hρ, hC₁, hC₂, hC₃, ?_⟩
  unfold GivesThirdInside
  intro T n ℓ P X 𝔫 eMc hm hS h𝔱 hL hX haS cR CR hR hcR hCR V hV Y₁ hY heM₁ W₁ ε₁ ε' s
    hε₁ hε₁c hs hsc hε' hε'a hcR' hCR' Z hZ hZε hZ' hbd hrad B t br hU ht hbr
  obtain ⟨hm₁, hm₂, hm₃⟩ := (max_le_iff.mp hm).imp_right max_le_iff.mp
  obtain ⟨haS, haS'⟩ := le_min_iff.mp haS
  obtain ⟨H₃, hH₃, w₃, eq₃, bd₃⟩ := third hm₃ hS h𝔱 hL hX haS' hV
  obtain ⟨H₂, hH₂, w₂, eq₂, bd₂⟩ :=
    second hm₂ hS h𝔱 hL hX haS hR hcR hCR hV hU ht hbr
  obtain ⟨H₁, w₁, hH₁, hw₁, hfirst⟩ := first hm₁ hS hL hX hR hY W₁ hU.oldNbhd_subset
    hε₁ hε₁c hs hsc hε' hε'a hcR' hCR' hZ hZε hZ' hbd hrad
  have hreal := eqOnBondsIn_of_restrict_spacingMove (S := T.toScales) (H := H₂) (hH := hH₂)
    (w := w₂) eq₂
  have hsurf := eqOnBondsIn_of_restrict_spacingMove (S := T.toScales) (H := H₃) (hH := hH₃)
    (w := w₃) eq₃
  rw [GField.toConfig_one] at hsurf
  refine ⟨fun b ↦ { half := (ℓ.boxHalfMinimiser P X 𝔫 V).extend 1
                    innerForm := H₁ b, realForm := H₂, surfaceForm := H₃
                    innerGauge := w₁ b, realGauge := w₂, surfaceGauge := w₃ },
    hH₁, hw₁, fun _ ↦ rfl, fun b hb ↦ ?_⟩
  obtain ⟨hdef, hmove, bd₁⟩ := hfirst b hb
  refine ⟨hdef, fun b₀ hb₀ hdat β e hβ hβ' he₁ he₂ he₃ ↦ ?_⟩
  exact {
    inner := hmove
    real_eq := hreal
    surface_eq := hsurf
    real_mem := hH₂
    surface_mem := hH₃
    inner_le := (bd₁ hb₀ hdat).insideBound hX hβ hβ' he₁
    real_le := bd₂.insideBound hX hβ hβ' he₂
    surface_le := fun x hx ↦ (bd₃ x hx).insideBound hβ hβ' he₃ }
/-- The three interior identities of Core `prop:third-inside` for fixed `B₆`. -/
theorem MinimiserConstants.IsMinimalOrbit.exists_thirdInside (hK : K.IsMinimalOrbit hr hG)
    {Q : ComparisonConstants} (hQ : Q.ComparesAt hG hr L K.eM₁ K.R₂) {B₆ : ℝ} (hB₆ : 0 ≤ B₆) :
    ∃ (c Kh a ρ C₁ C₂ C₃ : ℝ) (m : ℕ),
      0 < c ∧ 0 ≤ Kh ∧ 0 < a ∧ a ≤ K.a₁v ∧ 0 < ρ ∧ 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ 0 ≤ C₃ ∧
      K.GivesThirdInside Q B₆ c Kh a ρ C₁ C₂ C₃ m hr hG := by
  obtain ⟨m, h⟩ := hK.exists_thirdInside_uniform hQ
  obtain ⟨c, Kh, a, ρ, C₁, C₂, C₃, H⟩ := h hB₆
  exact ⟨c, Kh, a, ρ, C₁, C₂, C₃, m, H⟩

end CoreLean.WilsonLoop

end
