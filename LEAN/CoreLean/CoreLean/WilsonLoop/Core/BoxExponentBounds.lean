module

public import CoreLean.WilsonLoop.Core.BoxBoundaryGradient
public import CoreLean.WilsonLoop.Core.BoxChartCritical
public import CoreLean.WilsonLoop.Core.ExponentSplitting
public import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.Complex.RealFormExtend
public import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.Complex.RealFormPi
public import CoreLean.WilsonLoop.GaugeGroup.LieComplexification

/-!
# The boundary action of the box and the splitting of the exponent

Core `prop:box-denominator`, "The exponent": in the chart of the box the exponent is
`F = Φ - Φ_{1-ζ}`, where `Φ` is the increment of the least action on `X` and `Φ_{1-ζ}` that of the
action with the weight `1 - ζ_X`, which lives far from the free bonds.  This file constructs
`Φ_{1-ζ}` with its bounds, and shows that with any holomorphic continuation `Φ` of the least action
it forms an `IsExponentSplitting`, whose estimates are the bounds of `F`, of its linear term, of
`D²Φ_{1-ζ}(0)` and of the cubic remainder.

## Main definitions

* `CoreLean.WilsonLoop.Label.IsBoxBoundaryAction`: `Ψ` is the function `Φ_{1-ζ}` in the chart.

## Main statements

* `CoreLean.WilsonLoop.Label.fderiv_eq_zero_of_eq_freeAction`: `DΦ(0) = 0` on `𝔤^c`.
* `CoreLean.WilsonLoop.Label.IsBoxBoundaryAction.isExponentSplitting`: the splitting, for a function
  `Φ` with the values and the gradient of `lem:data-action`.
* `CoreLean.WilsonLoop.HistoryTests.MinimiserSetting.freeMinimiser_mem_regularFields`: the free
  minimiser lies in `𝔘_Z(B₃ ε)`.
* `CoreLean.WilsonLoop.MinimiserConstants.IsMinimalOrbit.exists_isBoxBoundaryAction`: the function
  `Φ_{1-ζ}` exists, with numbers chosen before the torus.

## Implementation notes

* The integral over the box uses `F` at real fields only.  So `Φ` and `Φ_{1-ζ}` may come from
  different holomorphic families of the minimisers: at real fields their difference is the increment
  of the weighted action.
* The Core's `10 B₃ B₈ M⁶ ε_n` is `α = B₃ ε`, with `ε` the bound of the plaquettes of the background
  `V^r_Λ`, which `prop:box-background`(i) gives as `5 B₈ M⁶ ε_n`.

## References

* Core, `prop:box-denominator` ("The exponent"), `prop:box-background`(iii), `lem:data-action`(ii).
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open RetainedVariational SequenceIndex GaugeGroup

variable {N : ℕ} {G : GaugeGroup N} {hG : G.LieInput}

/-- A complex linear map on the fields with values in `𝔤^c` which vanishes at the fields with values
in `𝔤` is zero (Core `def:group`(i)). -/
theorem _root_.CoreLean.GaugeGroup.LieSpace.eq_zero_of_forall_toLieC {ι F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℂ F] {T : (ι → G.lieCSubmodule hG) →L[ℂ] F}
    (h : ∀ B : ι → LieSpace hG, T (fun b ↦ LieSpace.toLieC hG (B b)) = 0) : T = 0 := by
  refine ContinuousLinearMap.coe_injective <|
    (RealForm.pi fun _ : ι ↦ LieSpace.realForm hG).ext_incl fun B ↦ ?_
  rw [show (RealForm.pi fun _ : ι ↦ LieSpace.realForm hG).incl B =
    fun b ↦ LieSpace.toLieC hG (B b) from funext fun b ↦ Subtype.ext (by simp)]
  exact h B

variable [CompactSpace G.carrier] {n : ℕ} {C : CubeSystem}

/-- **`DΦ(0) = 0` on `𝔤^c`** (Core `prop:box-denominator`, "The exponent"), for a function `f` which
continues the least action in the chart of the box to complex fields: at real `B` it is
`A_X(U_{n,X}(e^{iB} V^r_Λ)) - A_X(U^r_0)`, whose derivatives at `0` vanish by
`prop:box-background`(iii), and the derivative of `f` is complex linear. -/
theorem Label.fderiv_eq_zero_of_eq_freeAction {ℓ : Label C n} {P : ROperationParams}
    {X : Finset (C.pi n ℓ.ord_le).Idx} {𝔫 : StageNumbers C G} {R : SignedPerm (Fin 4)} {s : ℝ}
    {V : GField G (C.cellNum n)}
    (hV : 𝔫.cubeTest.HasBoxBackground 𝔫.𝔱 n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
      (ℓ.treatedBox P.toOperationParams X) s (LatticeSymm.ofSignedPerm R) V)
    {f : (↥(ℓ.boxFreeBonds P X R) → G.lieCSubmodule hG) → ℂ} {r : ℝ} (hr : 0 < r)
    (hf : DifferentiableAt ℂ f 0)
    (hreal : ∀ B : ↥(ℓ.boxFreeBonds P X R) → LieSpace hG, (∀ b, ‖LieSpace.val (B b)‖ ≤ r) →
      f (fun b ↦ LieSpace.toLieC hG (B b)) =
        ((𝔫.cubeTest.freeAction 𝔫.𝔱 n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
            (ℓ.boxChartField P X 𝔫 R s hG V B) -
          𝔫.cubeTest.freeAction 𝔫.𝔱 n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
            (ℓ.boxBackgroundAt P X 𝔫 R s V) : ℝ) : ℂ)) :
    fderiv ℂ f 0 = 0 := by
  refine LieSpace.eq_zero_of_forall_toLieC fun B ↦ ?_
  let v (b : ↥(ℓ.boxFreeBonds P X R)) : G.lieCSubmodule hG := LieSpace.toLieC hG (B b)
  let γ (t : ℝ) : ↥(ℓ.boxFreeBonds P X R) → G.lieCSubmodule hG := t • v
  have hγ : HasDerivAt γ v 0 :=
    ((hasDerivAt_id (0 : ℝ)).smul_const v).congr_deriv (one_smul ℝ v)
  have hγ₀ : γ 0 = 0 := zero_smul ℝ v
  have h₁ : HasDerivAt (f ∘ γ) (fderiv ℂ f 0 v) 0 := by
    rw [← hγ₀]
    exact ((hγ₀ ▸ hf).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt (0 : ℝ) hγ
  have h₂ := ((Label.hasDerivAt_freeAction_boxChartField hV B).sub_const
    (𝔫.cubeTest.freeAction 𝔫.𝔱 n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
      (ℓ.boxBackgroundAt P X 𝔫 R s V))).ofReal_comp
  refine h₁.unique ((h₂.congr_deriv Complex.ofReal_zero).congr_of_eventuallyEq ?_)
  have hc : ∀ᶠ t : ℝ in nhds 0, ∀ b, ‖t • LieSpace.val (B b)‖ < r := by
    refine Filter.eventually_all.2 fun b ↦ ?_
    have : Filter.Tendsto (fun t : ℝ ↦ ‖t • LieSpace.val (B b)‖) (nhds 0) (nhds 0) := by
      have : Continuous fun t : ℝ ↦ ‖t • LieSpace.val (B b)‖ := by fun_prop
      simpa using this.tendsto 0
    exact this.eventually_lt_const hr
  filter_upwards [hc] with t ht
  refine (congrArg f (funext fun b ↦ ?_)).trans (hreal (t • B) fun b ↦ ?_)
  · exact (map_smul _ t (B b)).symm
  · rw [Pi.smul_apply, map_smul]
    exact (ht b).le

/-- **The boundary action `Φ_{1-ζ}` in the chart of the box** (Core `prop:box-denominator`, "The
exponent"), as a function `Ψ` of the fields with values in `𝔤^c` on the free bonds.  It is
holomorphic on the closed polydisc of radius `r`, zero at `0`, and its derivative in the direction
of one bond is at most `C (α + ‖B‖_∞) κ`.  At a real `B` in the polydisc the minimiser of
`e^{iB} V^r_Λ` is defined, and the increment of the action with the weight `ζ_X` is that of the
least action less `Ψ(B)`. -/
structure Label.IsBoxBoundaryAction (ℓ : Label C n) (P : ROperationParams)
    (X : Finset (C.pi n ℓ.ord_le).Idx) (𝔫 : StageNumbers C G) (R : SignedPerm (Fin 4)) (s : ℝ)
    (V : GField G (C.cellNum n)) (r α C₀ κ : ℝ)
    (Ψ : (↥(ℓ.boxFreeBonds P X R) → G.lieCSubmodule hG) → ℂ) : Prop where
  analytic : AnalyticOnNhd ℂ Ψ (Metric.closedBall 0 r)
  apply_zero : Ψ 0 = 0
  norm_fderiv_le : ∀ B, ‖B‖ ≤ r → ∀ b w,
    ‖fderiv ℂ Ψ B (Pi.single b w)‖ ≤ C₀ * (α + ‖B‖) * κ * ‖w‖
  isFreeDefined : ∀ B : ↥(ℓ.boxFreeBonds P X R) → LieSpace hG, (∀ b, ‖LieSpace.val (B b)‖ ≤ r) →
    𝔫.cubeTest.IsFreeDefined 𝔫.𝔱 n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
      (ℓ.boxChartField P X 𝔫 R s hG V B)
  /-- `A(ζ_X, U_{n,X}(e^{iB} V^r_Λ)) - A(ζ_X, U^r_0)`, the exponent, at real `B`. -/
  ofReal_boxWeightAction_sub : ∀ B : ↥(ℓ.boxFreeBonds P X R) → LieSpace hG,
    (∀ b, ‖LieSpace.val (B b)‖ ≤ r) →
    ((ℓ.boxWeightAction X 𝔫 (ℓ.boxChartField P X 𝔫 R s hG V B) -
        ℓ.boxWeightAction X 𝔫 (ℓ.boxBackgroundAt P X 𝔫 R s V) : ℝ) : ℂ) =
      ((𝔫.cubeTest.freeAction 𝔫.𝔱 n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
          (ℓ.boxChartField P X 𝔫 R s hG V B) -
        𝔫.cubeTest.freeAction 𝔫.𝔱 n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
          (ℓ.boxBackgroundAt P X 𝔫 R s V) : ℝ) : ℂ) - Ψ fun b ↦ LieSpace.toLieC hG (B b)

namespace Label.IsBoxBoundaryAction

variable {ℓ : Label C n} {P : ROperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}
  {𝔫 : StageNumbers C G} {R : SignedPerm (Fin 4)} {s : ℝ} {V : GField G (C.cellNum n)}
  {r α C₀ κ : ℝ} {Ψ : (↥(ℓ.boxFreeBonds P X R) → G.lieCSubmodule hG) → ℂ}

/-- The properties of `Φ_{1-ζ}` on a smaller polydisc and with a larger size of the base. -/
theorem mono (h : ℓ.IsBoxBoundaryAction P X 𝔫 R s V r α C₀ κ Ψ) {r' α' : ℝ} (hr : r' ≤ r)
    (hα : α ≤ α') (hC : 0 ≤ C₀) (hκ : 0 ≤ κ) :
    ℓ.IsBoxBoundaryAction P X 𝔫 R s V r' α' C₀ κ Ψ where
  analytic := h.analytic.mono (Metric.closedBall_subset_closedBall hr)
  apply_zero := h.apply_zero
  norm_fderiv_le B hB b w := (h.norm_fderiv_le B (hB.trans hr) b w).trans (by gcongr)
  isFreeDefined B hB := h.isFreeDefined B fun b ↦ (hB b).trans hr
  ofReal_boxWeightAction_sub B hB := h.ofReal_boxWeightAction_sub B fun b ↦ (hB b).trans hr

/-- **The splitting `F = Φ - Φ_{1-ζ}`** (Core `prop:box-denominator`, "The exponent"): let `Φ` be
holomorphic on the polydisc, with the gradient of `lem:data-action`(ii), and at real `B` the
increment of the least action.  Then `Φ` and `Φ_{1-ζ}` satisfy the hypotheses of the expansion. -/
theorem isExponentSplitting (h : ℓ.IsBoxBoundaryAction P X 𝔫 R s V r α C₀ κ Ψ)
    (hV : 𝔫.cubeTest.HasBoxBackground 𝔫.𝔱 n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
      (ℓ.treatedBox P.toOperationParams X) s (LatticeSymm.ofSignedPerm R) V)
    (hr : 0 < r) (hα : 0 ≤ α) (hC : 0 ≤ C₀) (hκ : 0 ≤ κ) {C_G : ℝ} (hG₀ : 0 ≤ C_G)
    {Φ : (↥(ℓ.boxFreeBonds P X R) → G.lieCSubmodule hG) → ℂ}
    (ha : AnalyticOnNhd ℂ Φ (Metric.closedBall 0 r)) (h₀ : Φ 0 = 0)
    (hd : ∀ B, ‖B‖ ≤ r → ∀ b w, ‖fderiv ℂ Φ B (Pi.single b w)‖ ≤ C_G * (α + ‖B‖) * ‖w‖)
    (hreal : ∀ B : ↥(ℓ.boxFreeBonds P X R) → LieSpace hG, (∀ b, ‖LieSpace.val (B b)‖ ≤ r) →
      Φ (fun b ↦ LieSpace.toLieC hG (B b)) =
        ((𝔫.cubeTest.freeAction 𝔫.𝔱 n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
            (ℓ.boxChartField P X 𝔫 R s hG V B) -
          𝔫.cubeTest.freeAction 𝔫.𝔱 n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
            (ℓ.boxBackgroundAt P X 𝔫 R s V) : ℝ) : ℂ)) :
    IsExponentSplitting Φ Ψ r α C_G C₀ κ where
  radius_pos := hr
  size_nonneg := hα
  left_nonneg := hG₀
  right_nonneg := hC
  factor_nonneg := hκ
  analytic_left := ha
  analytic_right := h.analytic
  apply_zero_left := h₀
  apply_zero_right := h.apply_zero
  norm_fderiv_left_le := hd
  norm_fderiv_right_le := h.norm_fderiv_le
  fderiv_left_zero := Label.fderiv_eq_zero_of_eq_freeAction hV hr
    (ha 0 (Metric.mem_closedBall_self hr.le)).differentiableAt hreal

end Label.IsBoxBoundaryAction

variable [NeZero N] {r : ℝ} {hr : G.IsLogRadius r}

/-- **The free minimiser is regular** (Core `prop:free-data`, `thm:minimiser`(ii)): for data with
plaquettes at most `ε` on a union `Z` of cubes, `U_{n,Z}(V)` lies in `𝔘_Z(B₃ ε)`, in the setting of
the minimal configurations with the numbers `K`. -/
theorem HistoryTests.MinimiserSetting.freeMinimiser_mem_regularFields {L : ℕ}
    {K : MinimiserConstants G r L} {eMc : ℕ} {𝔫 : StageNumbers C G}
    (hS : 𝔫.toHistoryTests.MinimiserSetting K hr hG eMc) (hn : n ≤ C.k)
    {Z : Finset (Site C.size)} (hZ : (C.pi n hn).IsUnion Z) {V : GField G (C.cellNum n)}
    (hd : 𝔫.cubeTest.IsFreeDefined 𝔫.𝔱 n hn Z V) {ε : ℝ} (hε : 0 ≤ ε)
    (hp : C.PlaqSmallOn n hn Z ε V) :
    𝔫.cubeTest.freeMinimiser 𝔫.𝔱 n hn Z V ∈
      regularFields (𝔫.cubeTest.freeSeq n hn Z) Z hG (K.B₃ * ε) := by
  have hL := hS.L_eq
  have H := hS.isMinimalOrbit.minimiserHyp_freeSeq (C := C) hL hS.eMc_le_mT
    (hL ▸ hS.R₂_mul_M₁_le) hS.eMc_le_eM₂ hn hZ
  rw [hS.cubeTest_eq] at hd
  have := CubeTestParams.freeMinimiser_mem_regularFields H.minimalOrbit K.B₃_pos.le
    H.a₁v_nonneg hd hp hε (hZ.of_dvd (C.cells_side_dvd_pi hn))
  rw [hS.cubeTest_eq]
  exact this

/-- **The boundary action of the box** (Core `prop:box-denominator`, "The exponent").  There are
numbers, chosen before the torus, such that at a background `V^r_Λ` with plaquettes at most
`ε ≤ ε_s` on `X` the function `Φ_{1-ζ}` exists on the polydisc of radius `r_s`, with the size
`α = B₃ ε` of the base and the factor `κ = e^{-3δ₂ M R_n}` of the gradient. -/
theorem MinimiserConstants.IsMinimalOrbit.exists_isBoxBoundaryAction [ConnectedSpace G.carrier]
    {L m R₁ R₂ : ℕ} {ρ c C' a₀ a₁ B₃ β : ℝ} (hL : 28 ≤ L)
    {K : MinimiserConstants G r L} (hk : K.IsMinimalOrbit hr hG)
    (hbg : RetainedVariationalProblemOnSupportAt hG L m R₁ R₂ ρ c C' a₀ a₁ B₃ β)
    (hmK : m ≤ K.eM₁) (hR₂ : 4 * L ≤ R₂) (hR : R₂ ≤ K.R₂) (ha : K.a₀v ≤ a₀) (ha₁ : 0 < a₁)
    (hB₃ : 0 < B₃) :
    ∃ εs rs δ₂ Cb ϱ : ℝ, 0 < εs ∧ 0 < rs ∧ 0 < δ₂ ∧ 0 ≤ Cb ∧
    ∀ eMc : ℕ, L * K.R₂ * K.M₁ ≤ L ^ eMc → ϱ ≤ ((27 * L ^ eMc : ℕ) : ℝ) →
    ∀ (C : CubeSystem) (n : ℕ) (ℓ : Label C n) (P : ROperationParams)
      (X : Finset (C.pi n ℓ.ord_le).Idx) (𝔫 : StageNumbers C G) (R : SignedPerm (Fin 4)) (s : ℝ)
      (V : GField G (C.cellNum n)),
      𝔫.toHistoryTests.MinimiserSetting K hr hG eMc → ℓ.IsSmallOld P.toOperationParams X →
      𝔫.cubeTest.HasBoxBackground 𝔫.𝔱 n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
        (ℓ.treatedBox P.toOperationParams X) s (LatticeSymm.ofSignedPerm R) V →
    ∀ ε : ℝ, 0 ≤ ε → ε ≤ εs →
      C.PlaqSmallOn n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X) ε
        (ℓ.boxBackgroundAt P X 𝔫 R s V) →
    ∃ Ψ : (↥(ℓ.boxFreeBonds P X R) → G.lieCSubmodule hG) → ℂ,
      ℓ.IsBoxBoundaryAction P X 𝔫 R s V rs (K.B₃ * ε) Cb
        (Real.exp (-(3 * δ₂ * (C.M * C.R n)))) Ψ := by
  obtain ⟨ε₁, r₁, B₆, B₆', δ₂, CG, ϱ, hε₁, hr₁, hB₆, -, hδ₂, -, H⟩ :=
    hk.exists_boxMinimiser_family hL hbg hmK hR₂ hR ha ha₁ hB₃
  have hK := K.B₃_pos
  -- The radii at which the bound of `DΦ_{1-ζ}` holds.
  let q := 512 * (Real.sqrt N * (L : ℝ) ^ 2 + 1) * K.B₃
  have hq : 0 < q := by positivity
  have hs₂ : Real.sqrt N * ((L : ℝ) ^ 2 * (K.B₃ * (1 / q))) ≤ 1 / 512 := by
    rw [show Real.sqrt N * ((L : ℝ) ^ 2 * (K.B₃ * (1 / q))) =
      Real.sqrt N * (L : ℝ) ^ 2 / (Real.sqrt N * (L : ℝ) ^ 2 + 1) * (1 / 512) by
        simp only [q]; field_simp]
    exact mul_le_of_le_one_left (by norm_num) (div_le_one_of_le₀ (by linarith) (by positivity))
  have hs₃ : B₆ * (1 / (4096 * B₆)) < 1 / 2048 := by
    field_simp
    norm_num
  refine ⟨min ε₁ (1 / q), min r₁ (1 / (4096 * B₆)), δ₂, boundaryGradientBound N L B₆ δ₂,
    max ϱ (summationR1 L (1 / 2) δ₂), lt_min hε₁ (by positivity), lt_min hr₁ (by positivity), hδ₂,
    boundaryGradientBound_nonneg N L hB₆.le δ₂, ?_⟩
  intro eMc hMc hϱ C n ℓ P X 𝔫 R s V hS hX hV ε hε hεs hp
  obtain ⟨φ, -, hf, hreal⟩ := H eMc hMc ((le_max_left _ _).trans hϱ) C n ℓ P X 𝔫 R s V hS hX hV ε
    hε (hεs.trans (min_le_left _ _)) hp
  have hf' := hf.mono (min_le_left r₁ (1 / (4096 * B₆)))
  have he : 𝔫.cubeTest.eMc = eMc := by rw [hS.cubeTest_eq]; rfl
  have hM₁ : 𝔫.cubeTest.M₁ ≤ C.L ^ 𝔫.cubeTest.eMc := by
    rw [he, hS.cubeTest_eq]
    exact (Nat.le_mul_of_pos_left _ K.R₂_pos).trans hS.R₂_mul_M₁_le
  have hreg := hS.freeMinimiser_mem_regularFields ℓ.ord_le (CubeGrid.isUnion_unionSites X)
    (by
      rw [← Label.boxChartField_zero (hG := hG) hV]
      exact (hreal 0 fun b ↦ by simpa using hr₁.le).1) hε hp
  let Z := (C.pi n ℓ.ord_le).unionSites X
  let D := 𝔫.cubeTest.freeSeq n ℓ.ord_le Z
  let U := ((𝔫.cubeTest.freeMinimiser 𝔫.𝔱 n ℓ.ord_le Z
    (ℓ.boxBackgroundAt P X 𝔫 R s V)).extend 1).toConfig
  refine ⟨fun B ↦ plaquetteActionOn Z (1 - ℓ.boxActionWeight X)
      (expMul (C.spacing 0) (D.familyOn hG n (ℓ.boxFreeBonds P X R) φ B) U) -
        plaquetteActionOn Z (1 - ℓ.boxActionWeight X) U, ?_, ?_, fun B hB b w ↦ ?_, fun B hB ↦
    (hreal B fun b ↦ (hB b).trans (min_le_left _ _)).1, fun B hB ↦ ?_⟩
  · exact (DomainSeq.analyticOnNhd_plaquetteActionOn_familyOn hf'.analytic Z _ (C.spacing 0) U).sub
      analyticOnNhd_const
  · exact sub_eq_zero.2 (congrArg (plaquetteActionOn Z _) ((congrArg (expMul (C.spacing 0) · U)
      (DomainSeq.familyOn_zero hf'.zero)).trans (expMul_zero_left _ U)))
  · rw [fderiv_sub_const]
    have hL' := hS.L_eq
    subst hL'
    refine hX.norm_fderiv_boxBoundaryAction_le 𝔫.cubeTest (he ▸ hS.eMc_le_eM₂) hM₁ hf' hreg
      (mul_nonneg hK.le hε) ?_ hB₆.le hδ₂ ?_ (he ▸ (le_max_right _ _).trans hϱ) hB ?_ b w
    · refine le_trans ?_ hs₂
      gcongr
      exact hεs.trans (min_le_right _ _)
    · have h₁ : C.L ^ 2 ≤ K.M₁ := Nat.pow_le_pow_right C.L_pos K.two_le_eM₁
      have h₂ : C.L ≤ C.L ^ 2 := Nat.le_self_pow two_ne_zero _
      have h₃ := (h₂.trans h₁).trans ((Nat.le_mul_of_pos_left _ K.R₂_pos).trans hS.R₂_mul_M₁_le)
      rw [he]
      omega
    · exact (mul_le_mul_of_nonneg_left (hB.trans (min_le_right _ _)) hB₆.le).trans_lt hs₃
  · obtain ⟨-, h₁, h₂⟩ := hreal B fun b ↦ (hB b).trans (min_le_left _ _)
    have h₃ : (𝔫.cubeTest.freeAction 𝔫.𝔱 n ℓ.ord_le Z (ℓ.boxBackgroundAt P X 𝔫 R s V) : ℂ) =
        plaquetteActionOn Z 1 U := ofReal_action_eq_plaquetteActionOn _
    rw [h₂, Complex.ofReal_sub, h₁, h₃]
    rfl

end CoreLean.WilsonLoop
