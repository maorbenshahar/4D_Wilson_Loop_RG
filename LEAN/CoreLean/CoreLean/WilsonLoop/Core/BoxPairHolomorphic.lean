module

public import CoreLean.HoloOsgood5
public import CoreLean.WilsonLoop.Core.BoxPairReal
public import CoreLean.WilsonLoop.Core.ComplexAverageDomain
public import CoreLean.WilsonLoop.Core.GridParentCentre

/-!
# The box at a pair is holomorphic

The four objects `V^r_Λ[𝐔]`, `U^r_0[𝐔]`, `𝔸_0[𝐔]` with `u_0[𝐔]`, and `V_0[𝐔]` of `def:box-pair` of
the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`) are "holomorphic functions of `A'` where they
are defined" (the remark after the definition).  They read `𝐔 = e^{ia₀A'}U` through `W = M^n(𝐔)`
only, on the bonds of `T^{(n)}` in `X`; so the statements are for a family `W(e)` which is
holomorphic on these bonds.

## Main definitions

* `CoreLean.WilsonLoop.CubeTestParams.IsBoxPairDefined`: the four objects are defined at `W`.

## Main statements

* `CoreLean.WilsonLoop.CubeTestParams.IsBoxPairDefined.analyticAt_boxPairBackground`,
  `analyticAt_boxPairConfig`, `analyticAt_boxPairForm`, `analyticAt_boxPairGauge`,
  `analyticAt_boxPairReference`: the holomorphy.
* `CoreLean.WilsonLoop.DomainSeq.analyticAt_moveGauge`, `analyticAt_siteFactor`: the gauge
  transformation and the site factors of a gauged move are holomorphic in the form.
* `CoreLean.WilsonLoop.Scales.analyticAt_complexStraightData_of_mem_bondsWithin`: the data of a
  straight extension in a region are holomorphic in the field in the region.

## References

* Core, `def:box-pair` and the remark after it, `prop:free-data`(iii), `thm:background-field`(ii),
  `lem:average-domain`.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open GaugeGroup AverageHolo RetainedVariational PairConcrete RetainedGauge SequenceAverages
  SequenceIndex

open RelativeAverage (inv_analyticAt)

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- **The data `M^j(Q^{s*}_n V)` on the bonds in a union `Z` of cells of `T^{(n)}` are holomorphic
in `V` on the bonds of `T^{(n)}` in `Z`** (Core, `def:cube-minimiser`(i)). -/
theorem Scales.analyticAt_complexStraightData_of_mem_bondsWithin {S : Scales} {n : ℕ}
    (hn : n ≤ S.k) {Z : Finset (Site S.size)} (hZ : (S.cells n hn).IsUnion Z)
    {V : E → Config N (S.cellNum n)} {e₀ : E}
    (hV : ∀ b ∈ S.bondsWithin n hn Z, AnalyticAt ℂ (fun e ↦ (V e b.1 b.2 : Mat)) e₀) {j : ℕ}
    (hj : j ≤ n) {b : Fin 4 × Site (S.cellNum j)} (hb : b ∈ S.bondsWithin j (hj.trans hn) Z) :
    AnalyticAt ℂ (fun e ↦ (S.complexStraightData n hn (V e) j b.1 b.2 : Mat)) e₀ := by
  obtain ⟨h₁, h₂⟩ := Scales.mem_bondsWithin.1 hb
  simp only [complexStraightData_apply hn hj]
  split_ifs with h
  · exact analyticAt_const
  · refine hV (b.1, _) (Scales.mem_bondsWithin.2 ⟨(hZ.mem_iff_centre _).1 h₁, ?_⟩)
    have e := ((S.cellsOn hj hn).cubeOf_add_unit b.2 b.1).resolve_left fun h' ↦ h <| by
      exact ((Scales.cubeOf_cellsOn hj hn _).symm.trans h'.symm).trans
        (Scales.cubeOf_cellsOn hj hn _)
    rw [Scales.cubeOf_cellsOn hj hn, Scales.cubeOf_cellsOn hj hn] at e
    exact (congrArg (fun z ↦ (S.cells n hn).centre z ∈ Z) e).mp ((hZ.mem_iff_centre _).1 h₂)

namespace DomainSeq

variable {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R] {D : DomainSeq S e he R}

/-- Complex data on a set of bonds, continued by fixed data, are holomorphic on the layers where
they are at the bonds of every layer in the set. -/
theorem analyticAt_toLayer_piecewise
    {B : ∀ j (_ : j ≤ S.k), Finset (Fin 4 × Site (S.cellNum j))} {V : E → ComplexData N S}
    {V' : ComplexData N S} {e₀ : E}
    (hV : ∀ j hj, ∀ b ∈ D.layerBonds j hj, b ∈ B j hj →
      AnalyticAt ℂ (fun e ↦ (V e j b.1 b.2 : Mat)) e₀) (c : LBond D.toSeqDom) :
    AnalyticAt ℂ (fun e ↦ ((ComplexData.piecewise B (V e) V').toLayer D c : Mat)) e₀ := by
  have hc := D.mem_layerBonds_lbondSite c
  by_cases hB : (c.1.2.2, D.lbondSite c) ∈ B c.scale c.2.1
  · exact (hV _ _ _ hc hB).congr (.of_forall fun e ↦
      congrArg Units.val (ComplexData.piecewise_apply_of_mem c.2.1 hB).symm)
  · exact analyticAt_const.congr (.of_forall fun e ↦
      congrArg Units.val (ComplexData.piecewise_apply_of_notMem c.2.1 hB).symm)

/-- **The gauge transformation of a gauged move is holomorphic in the form** (Core,
`def:gauged-move`, `lem:admissible-explicit`) at the sites of a union of blocks, where the averages,
transports and logarithms of the blocks are in their charts. -/
theorem analyticAt_moveGauge {Y : Finset (Site S.size)} (hY : D.IsBlockUnion Y)
    {W : Config N S.size} {H : E → Form1 N S.size} {e₀ : E}
    (hH : ∀ b ∈ bondsIn Y, AnalyticAt ℂ (fun e ↦ H e b.1 b.2) e₀)
    (hchart : ∀ p : BPt D.toSeqDom,
      (∃ x ∈ Y, D.toSeqDom.ef (x.cast D.size_eq_N0) ∈ D.toSeqDom.Δy p.val) →
        PrincipalAdmissibleTransformationAnalyticChart D.toSeqDom .mean (W.cast D.size_eq_N0)
          (moveC (W.cast D.size_eq_N0) (aC D.toSeqDom • Form1.cast D.size_eq_N0 (H e₀))) p)
    {x : Site S.size} (hx : x ∈ Y) :
    AnalyticAt ℂ (fun e ↦ (D.moveGauge (H e) W x : Mat)) e₀ := by
  have hp := mem_determiningBlockOfFine D.toSeqDom (x.cast D.size_eq_N0)
  have hb : ∀ w, D.toSeqDom.ef w ∈
      D.toSeqDom.Δy (determiningBlockOfFine D.toSeqDom (x.cast D.size_eq_N0)).val →
        w ∈ Site.cast D.size_eq_N0 '' (Y : Set (Site S.size)) := fun w hw ↦
    isBlockUnion_image_cast.2 hY _ (x.cast D.size_eq_N0) w hp hw ⟨x, hx, rfl⟩
  refine principalAdmissibleTransformation_move_analyticAt_on_determining_block D.toSeqDom .mean _
    (fun j hj ↦ (by omega : 4 * hS D.toSeqDom + 2 ≤ 4 * hS D.toSeqDom + 4).trans
      (RetainedInteriorAveragesStep.level_size D.toSeqDom (hj.trans_le
        (determiningBlockOfFine D.toSeqDom (x.cast D.size_eq_N0)).property.1)))
    (fun _ ↦ W.cast D.size_eq_N0) (fun e ↦ Form1.cast D.size_eq_N0 (H e)) e₀
    (fun _ _ _ _ ↦ analyticAt_const) (fun μ w hw hw' ↦ ?_) (hchart _ ⟨x, hx, hp⟩) _ hp
  obtain ⟨w, hwY, rfl⟩ := hb w hw
  replace hw' := hb _ hw'
  rw [← Site.cast_add_unit, Site.cast_mem_image_cast] at hw'
  simpa only [Form1.cast_apply_cast] using hH (μ, w) (mem_bondsIn.2 ⟨hwY, hw'⟩)

/-- **The site factors are holomorphic in the form** at the points of the determining set, where the
gauge transformation of the gauged move is. -/
theorem analyticAt_siteFactor {W : Config N S.size} {H : E → Form1 N S.size} {e₀ : E} {n : ℕ}
    (hn : n ≤ S.k) (y : (S.cells n hn).Idx)
    (hy : D.toDomSeq.sc ((S.cells n hn).centre y) ≤ n)
    (h : AnalyticAt ℂ (fun e ↦ (D.moveGauge (H e) W ((S.cells n hn).centre y) : Mat)) e₀) :
    AnalyticAt ℂ (fun e ↦ (D.siteFactor (H e) W ((S.cells n hn).centre y) : Mat)) e₀ := by
  have e (e : E) : D.siteFactor (H e) W ((S.cells n hn).centre y) =
      (D.moveGauge (H e) W ((S.cells n hn).centre y))⁻¹ :=
    (inv_eq_of_mul_eq_one_right (D.moveGauge_mul_siteFactor (H e) W hn y hy)).symm
  simp only [e]
  exact inv_analyticAt h

end DomainSeq

namespace CubeTestParams

variable {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} (P : CubeTestParams C G)
  (𝔱 : TransportRule G C.toScales) (n : ℕ) (hn : n ≤ C.k) (Z Λ : Finset (Site C.size)) (s : ℝ)
  (h : LatticeSymm (C.cellNum n)) (z : BoxPairCentre C n G) [NeZero N]

variable {P n hn} in
omit [NeZero N] [CompactSpace G.carrier] in
/-- The scales of the minimal sequence of the order `n` are at most `n`. -/
theorem sc_freeSeq_le {Y : Finset (Site C.size)} (x : Site C.size) :
    (P.freeSeq n hn Y).toDomSeq.sc x ≤ n :=
  DomainSeq.le_of_mem_Ω (P.freeSeq_Ω_succ n hn Y)
    (((P.freeSeq n hn Y).toDomSeq.mem_iff _ _).2 le_rfl)

/-- **The four objects of the box at a pair are defined** at `W = M^n(𝐔)` (Core, `def:box-pair`:
"Each object is defined when the functions which enter it are defined at their arguments"). -/
structure IsBoxPairDefined (W : Config N (C.cellNum n)) : Prop where
  /-- `X` and `Λ_X` are regions of `prop:free-data`. -/
  isFreeDataRegion : C.IsFreeDataRegion n hn Z Λ
  /-- The function `B(B')` of `prop:free-data`(iii) exists at `V`. -/
  exists_isFreeDataFamily :
    ∃ Bf, P.IsFreeDataFamily 𝔱 n hn Z Λ s z.outer z.outer z.outerRadius z.outerBound Bf
  /-- The logarithm in `B'` is that of the series about `1`. -/
  norm_sub_one_lt : ∀ c : C.outerBonds n hn Z Λ,
    ‖((W c.1.1 c.1.2 * (z.outer c.1.1 c.1.2 : GLN)⁻¹ : GLN) : Mat) - 1‖ < 1
  /-- `B'` has values in `𝔤^c`. -/
  layerRows_mem : ∀ c : C.outerBonds n hn Z Λ,
    layerRows (fun b : Fin 4 × Site (C.cellNum n) ↦ W b.1 b.2)
      (fun b ↦ (z.outer b.1 b.2 : GLN)) c ∈ G.lieC
  /-- `B'` lies in the open polydisc of the function `B(B')`. -/
  norm_rows_lt : ‖P.boxPairRows n hn Z Λ z W‖ < z.outerRadius
  /-- (ii): the gauged move of `U^r_0` is defined at the data of `V^r_Λ[𝐔]`. -/
  config : (P.freeSeq n hn Z).IsComplexAxialMinimiserDefined P.hG Z P.a₀v
    (cubeData C P.hr n hn (P.boxBackground 𝔱 n hn Z Λ s h z.outer)) z.field z.radius z.bound
      ((ComplexData.piecewise (fun i hi ↦ C.bondsWithin i hi Z)
        (C.complexStraightData n hn (P.boxPairBackground 𝔱 n hn Z Λ s h z W))
          (cubeData C P.hr n hn (P.boxBackground 𝔱 n hn Z Λ s h z.outer)).toComplex).toLayer _)
  /-- (iii): the averages of `U^r_0[𝐔]` in `Λ_X` are defined. -/
  average : ∀ i hi, i ≤ n → ∀ b ∈ C.bondsWithin i hi Λ,
    C.IsAverageDefined i hi (P.boxPairConfig 𝔱 n hn Z Λ s h z W) b
  /-- (iii): the background field of `Λ_X` and its site factors are defined at these averages. -/
  form : (P.freeSeq n hn Λ).IsComplexAxialMinimiserDefined P.hG Λ P.a₀v 1 1 z.boxRadius z.bound
    ((ComplexData.piecewise (fun i hi ↦ C.bondsWithin i hi Λ)
      (C.complexAverages (P.boxPairConfig 𝔱 n hn Z Λ s h z W)) 1).toLayer _)
  /-- (iv): the averages of `e^{ia₀𝔸_0[𝐔]}` in `Λ_X` are defined. -/
  average_form : ∀ i hi, i < n → ∀ b ∈ C.bondsWithin i hi Λ,
    C.IsAverageDefined i hi (moveC 1 (((C.spacing 0 : ℝ) : ℂ) •
      P.boxPairForm 𝔱 n hn Z Λ s h z W)) b

variable {P 𝔱 n hn Z Λ s h z}

namespace IsBoxPairDefined

variable {W : E → Config N (C.cellNum n)} {e₀ : E}

/-- The field `B'` is holomorphic. -/
theorem analyticAt_boxPairRows (H : P.IsBoxPairDefined 𝔱 n hn Z Λ s h z (W e₀))
    (hW : ∀ b ∈ C.bondsWithin n hn Z, AnalyticAt ℂ (fun e ↦ (W e b.1 b.2 : Mat)) e₀) :
    AnalyticAt ℂ (fun e ↦ P.boxPairRows n hn Z Λ z (W e)) e₀ := by
  refine analyticAt_pi_iff.2 fun c ↦ ?_
  exact ((RetainedSmallField.lieCProj P.hG).analyticAt _).comp_of_eq
    (analyticAt_layerRows (V := fun e (b : Fin 4 × Site (C.cellNum n)) ↦ W e b.1 b.2)
      (hW _ (mem_sdiff.1 c.2).1) (H.norm_sub_one_lt c)) rfl

/-- The field before the gauge transformation is holomorphic. -/
theorem analyticAt_boxPairField (H : P.IsBoxPairDefined 𝔱 n hn Z Λ s h z (W e₀))
    (hW : ∀ b ∈ C.bondsWithin n hn Z, AnalyticAt ℂ (fun e ↦ (W e b.1 b.2 : Mat)) e₀)
    {b : Fin 4 × Site (C.cellNum n)} (hb : b ∈ C.bondsWithin n hn Z) :
    AnalyticAt ℂ (fun e ↦ (P.boxPairField 𝔱 n hn Z Λ s z (W e) b.1 b.2 : Mat)) e₀ := by
  by_cases hbΛ : b ∈ C.bondsMeeting n hn Λ
  · have hB : AnalyticAt ℂ
        (P.freeDataFamily 𝔱 n hn Z Λ s z.outer z.outer z.outerRadius z.outerBound)
        (P.boxPairRows n hn Z Λ z (W e₀)) :=
      HoloOsgood.analyticOnNhd_of_differentiableOn Metric.isOpen_ball
        ((isFreeDataFamily_freeDataFamily H.exists_isFreeDataFamily).differentiableOn.mono
          Metric.ball_subset_closedBall) _
          (mem_ball_zero_iff.2 H.norm_rows_lt)
    have h₁ := analyticAt_pi_iff.1 (hB.comp_of_eq (H.analyticAt_boxPairRows hW) rfl) ⟨b, hbΛ⟩
    have h₂ : AnalyticAt ℂ (fun e ↦ ((P.freeDataFamily 𝔱 n hn Z Λ s z.outer z.outer z.outerRadius
        z.outerBound (P.boxPairRows n hn Z Λ z (W e)) ⟨b, hbΛ⟩ : lieCSubmodule P.hG) : Mat)) e₀ :=
      ((lieCSubmodule P.hG).subtypeL.analyticAt _).comp_of_eq h₁ rfl
    have h₃ : ∀ e, P.boxPairField 𝔱 n hn Z Λ s z (W e) b.1 b.2 =
        expU (Complex.I • (P.freeDataFamily 𝔱 n hn Z Λ s z.outer z.outer z.outerRadius z.outerBound
          (P.boxPairRows n hn Z Λ z (W e)) ⟨b, hbΛ⟩ : Mat)) * z.outer b.1 b.2 :=
      fun e ↦ dite_eq_left hbΛ
    simp only [h₃, Units.val_mul, expU_val]
    exact ((NormedSpace.exp_analytic _).comp_of_eq h₂.fun_const_smul rfl).fun_mul analyticAt_const
  · have h₃ : ∀ e, P.boxPairField 𝔱 n hn Z Λ s z (W e) b.1 b.2 = W e b.1 b.2 :=
      fun e ↦ dite_eq_right hbΛ
    simp only [h₃]
    exact hW b hb

/-- **`V^r_Λ[𝐔]` is holomorphic** (Core, the remark after `def:box-pair`). -/
theorem analyticAt_boxPairBackground (H : P.IsBoxPairDefined 𝔱 n hn Z Λ s h z (W e₀))
    (hW : ∀ b ∈ C.bondsWithin n hn Z, AnalyticAt ℂ (fun e ↦ (W e b.1 b.2 : Mat)) e₀)
    {b : Fin 4 × Site (C.cellNum n)} (hb : b ∈ C.bondsWithin n hn Z) :
    AnalyticAt ℂ (fun e ↦ (P.boxPairBackground 𝔱 n hn Z Λ s h z (W e) b.1 b.2 : Mat)) e₀ := by
  obtain ⟨F⟩ := H.isFreeDataRegion.nonempty_gaugeTreeForest h
  have hY {b : Fin 4 × Site (C.cellNum n)} (hb : b ∈ C.bondsWithin n hn Z) :=
    H.analyticAt_boxPairField hW hb
  have hg := F.analyticAt_transform (V := fun e ↦ P.boxPairField 𝔱 n hn Z Λ s z (W e)) (z := e₀)
    fun b hb ↦ hY (H.isFreeDataRegion.bondsMeeting_subset_bondsWithin
      (C.gaugeTree_pointsIn_subset_bondsMeeting _ _ hb))
  have e (e : E) : P.boxPairBackground 𝔱 n hn Z Λ s h z (W e) b.1 b.2 =
      F.transform (P.boxPairField 𝔱 n hn Z Λ s z (W e)) b.2 *
        P.boxPairField 𝔱 n hn Z Λ s z (W e) b.1 b.2 *
          (F.transform (P.boxPairField 𝔱 n hn Z Λ s z (W e)) (b.2 + unit _ b.1))⁻¹ := by
    rw [boxPairBackground, GaugeTransform.smul_apply]
    exact congr_arg₂ (fun v w : GaugeTransform GLN (C.cellNum n) ↦
      v b.2 * _ * (w (b.2 + unit _ b.1))⁻¹) (forestGauge_eq F _) (forestGauge_eq F _)
  simp only [e, Units.val_mul]
  exact ((hg _).fun_mul (hY hb)).fun_mul (inv_analyticAt (hg _))

/-- **`U^r_0[𝐔]` is holomorphic** on the bonds of `X`. -/
theorem analyticAt_boxPairConfig (H : P.IsBoxPairDefined 𝔱 n hn Z Λ s h z (W e₀))
    (hW : ∀ b ∈ C.bondsWithin n hn Z, AnalyticAt ℂ (fun e ↦ (W e b.1 b.2 : Mat)) e₀)
    {b : Fin 4 × Site C.size} (hb : b ∈ bondsIn Z) :
    AnalyticAt ℂ (fun e ↦ (P.boxPairConfig 𝔱 n hn Z Λ s h z (W e) b.1 b.2 : Mat)) e₀ := by
  refine H.config.analyticAt (V := fun e ↦ (ComplexData.piecewise (fun i hi ↦ C.bondsWithin i hi Z)
      (C.complexStraightData n hn (P.boxPairBackground 𝔱 n hn Z Λ s h z (W e)))
        (cubeData C P.hr n hn (P.boxBackground 𝔱 n hn Z Λ s h z.outer)).toComplex).toLayer _)
    minimalSeq_Ω_one_subset (DomainSeq.analyticAt_toLayer_piecewise
      fun j hj c hc hcZ ↦ ?_) hb
  exact Scales.analyticAt_complexStraightData_of_mem_bondsWithin hn
    (H.isFreeDataRegion.isUnion.of_dvd (C.cells_side_dvd_r hn))
      (fun b hb ↦ H.analyticAt_boxPairBackground hW hb)
        (le_of_mem_layerBonds_freeSeq hc) hcZ

/-- **`𝔸_0[𝐔]` is holomorphic** (Core, the remark after `def:box-pair`). -/
theorem analyticAt_boxPairForm (H : P.IsBoxPairDefined 𝔱 n hn Z Λ s h z (W e₀))
    (hW : ∀ b ∈ C.bondsWithin n hn Z, AnalyticAt ℂ (fun e ↦ (W e b.1 b.2 : Mat)) e₀) :
    AnalyticAt ℂ (fun e ↦ P.boxPairForm 𝔱 n hn Z Λ s h z (W e)) e₀ := by
  refine H.form.isSupportBackgroundBase.analyticAt_complexAxialForm
    (V := fun e ↦ (ComplexData.piecewise (fun i hi ↦ C.bondsWithin i hi Λ)
      (C.complexAverages (P.boxPairConfig 𝔱 n hn Z Λ s h z (W e))) 1).toLayer _)
    H.form.norm_mul_inv_sub_one_lt H.form.layerRows_mem
      (DomainSeq.analyticAt_toLayer_piecewise fun j hj c hc hcΛ ↦ ?_)
  have hjn := le_of_mem_layerBonds_freeSeq hc
  simp only [Scales.complexAverages_of_le _ hj]
  exact (H.average j hj hjn c hcΛ).analyticAt
    (U := fun e ↦ P.boxPairConfig 𝔱 n hn Z Λ s h z (W e)) fun b hb ↦
    H.analyticAt_boxPairConfig hW
      (bondsIn_mono ((H.isFreeDataRegion.bondCells_subset hj hjn hcΛ).trans
        H.isFreeDataRegion.subset) hb)

/-- **`u_0[𝐔]` is holomorphic** at every point of `T^{(n)}`. -/
theorem analyticAt_boxPairGauge (H : P.IsBoxPairDefined 𝔱 n hn Z Λ s h z (W e₀))
    (hW : ∀ b ∈ C.bondsWithin n hn Z, AnalyticAt ℂ (fun e ↦ (W e b.1 b.2 : Mat)) e₀)
    (y : Site (C.cellNum n)) :
    AnalyticAt ℂ (fun e ↦ (P.boxPairGauge 𝔱 n hn Z Λ s h z (W e) y : Mat)) e₀ := by
  classical
  by_cases hy : (C.cells n hn).centre y ∈ Λ
  · have e (e : E) : P.boxPairGauge 𝔱 n hn Z Λ s h z (W e) y =
        (P.freeSeq n hn Λ).siteFactor (P.boxPairForm 𝔱 n hn Z Λ s h z (W e)) 1
          ((C.cells n hn).centre y) := ite_eq_left hy
    simp only [e]
    refine DomainSeq.analyticAt_siteFactor hn y (sc_freeSeq_le _) ?_
    have hA := H.analyticAt_boxPairForm hW
    refine DomainSeq.analyticAt_moveGauge
      (DomainSeq.isBlockUnion_of_Ω_one_subset minimalSeq_Ω_one_subset)
      (fun b _ ↦ analyticAt_pi_iff.1 (analyticAt_pi_iff.1 hA b.1) b.2) (fun p hp ↦ ?_) hy
    rw [boxPairForm, DomainSeq.cast_complexAxialForm]
    exact H.form.chart p hp
  · have e (e : E) : P.boxPairGauge 𝔱 n hn Z Λ s h z (W e) y = 1 := ite_eq_right hy
    simp only [e]
    exact analyticAt_const

/-- **`V_0[𝐔]` is holomorphic** on the bonds of `𝐁_0`: the bonds of the scale `n` in `X`, and those
of a lower scale in `Λ_X`. -/
theorem analyticAt_boxPairReference (H : P.IsBoxPairDefined 𝔱 n hn Z Λ s h z (W e₀))
    (hW : ∀ b ∈ C.bondsWithin n hn Z, AnalyticAt ℂ (fun e ↦ (W e b.1 b.2 : Mat)) e₀)
    {i : ℕ} (hi : i ≤ C.k) (hin : i ≤ n) {b : Fin 4 × Site (C.cellNum i)}
    (hb : b ∈ C.bondsWithin i hi Z) (hb' : i < n → b ∈ C.bondsWithin i hi Λ) :
    AnalyticAt ℂ (fun e ↦ (P.boxPairReference 𝔱 n hn Z Λ s h z (W e) i b.1 b.2 : Mat)) e₀ := by
  obtain rfl | hin := hin.eq_or_lt
  · simp only [boxPairReference, Function.update_self, GaugeTransform.smul_apply, Units.val_mul]
    exact ((H.analyticAt_boxPairGauge hW _).fun_mul
      (H.analyticAt_boxPairBackground hW hb)).fun_mul
        (inv_analyticAt (H.analyticAt_boxPairGauge hW _))
  · simp only [boxPairReference, Function.update_of_ne hin.ne, Scales.complexAverages_of_le _ hi]
    refine (H.average_form i hi hin b (hb' hin)).analyticAt (U := fun e ↦ moveC 1
      (((C.spacing 0 : ℝ) : ℂ) • P.boxPairForm 𝔱 n hn Z Λ s h z (W e))) fun c _ ↦ ?_
    have hA := analyticAt_pi_iff.1 (analyticAt_pi_iff.1
      (H.analyticAt_boxPairForm hW) c.1) c.2
    simp only [moveC, Units.val_mul, expU_val, Pi.smul_apply]
    exact ((NormedSpace.exp_analytic _).comp_of_eq
      (hA.fun_const_smul.fun_const_smul) rfl).fun_mul analyticAt_const

end IsBoxPairDefined

end CubeTestParams

end CoreLean.WilsonLoop
