module

public import CoreLean.WilsonLoop.Core.OldRegionField
public import CoreLean.WilsonLoop.Core.ThirdInsideBounds

/-!
# The real third configuration inside a treated component (`prop:third-inside`)

Let `c_1^r` be a minimal configuration in the axial gauge whose averages on the layers of the
sequence of the box, the sequence of the label localised to `Y_h = W_h^{∼3}`, are `e^{iB_r}D_h`,
with the data `D_h` of the configuration `U_{h,1/2}` of the last test.  Then
`c_1^r = (e^{ia₀𝓗''}U_{h,1/2})^{w''}` on `Y_h`, and on `Y_h^-` the form `𝓗''` is at most
`C λ_j (b°_r + e^{-δ₂ L M R_{h+1}/32} ‖B_r‖)` in the units of the layers `j`.  This is the second
identity of `eq:third-inside` with the second line of `eq:third-inside-bounds`.

## Main definitions

* `Label.IsThirdRealConfig`: the properties of `c_1^r` in the hypothesis (b) of the proposition.

## Main statements

* `MinimiserConstants.IsMinimalOrbit.exists_eq_move_boxHalfMinimiser`: the second identity of
  `eq:third-inside`, with its bounds.

## References

* Core: `prop:third-inside`, `eq:third-inside`, `eq:third-inside-bounds`, `def:box-fluctuation`(v),
  `prop:comparison`, `lem:axial-representative`, `lem:old-region-configuration`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

open Finset _root_.CoreLean.GaugeGroup

noncomputable section

namespace CoreLean

namespace WilsonLoop

open Blocks LatticeKappa

namespace Label

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} {n : ℕ}
  {ℓ : Label C n} {P : ROperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx} {𝔫 : StageNumbers C G}

/-- **The properties of the configuration `c_1^r`** (Core, `prop:third-inside`(b), with the values
of `B_r` in the proof, "The second identity").  Besides those of `lem:old-region-configuration`
(`Label.IsOldRegionConfig`: `U` is critical for a sequence with larger domains, its averages on the
layers of the sequence of the box are `e^{iB}D_h`, `‖B‖ ≤ β`, and `B = 0` at the bonds with the
first end in `W_h^{∼1}`), one has

* `U` is in the axial gauge of the sequence of the box; a configuration in the axial gauge of its
  own sequence is (`DomainSeq.IsAxialGaugeOn.isAxialGauge_extend`);
* `B = 0` also at the bonds with the second end in `W_h^{∼1}`;
* `‖B‖ ≤ b₀` at the bonds of the layer `h` of the old sequence in `Y_h` with no end in `W_h^{∼1}`,
  the bonds of `𝐁₀` over which the Core takes the supremum `b°_r`. -/
structure IsThirdRealConfig (ℓ : Label C n) (P : ROperationParams)
    (X : Finset (C.pi n ℓ.ord_le).Idx) (𝔫 : StageNumbers C G) (V : Data G C.toScales) {e : ℕ}
    {he : e ≤ C.mT} {R : ℕ} [NeZero R] (D : DomainSeq C.toScales e he R)
    {W₁ : Finset (Site C.size)} (V₁ : Data G C.toScales) (a₀ : ℝ) (U : SupportField G W₁)
    (B : (j : ℕ) → Fin 4 × Site (C.cellNum j) → LieSpace 𝔫.cubeTest.hG) (β b₀ : ℝ) : Prop
    extends ℓ.IsOldRegionConfig P X 𝔫 V D V₁ a₀ U B β where
  /-- `U` is in the axial gauge of the sequence of the box. -/
  isAxialGauge : (ℓ.boxHalfSeq P X 𝔫).IsAxialGauge 𝔫.𝔱 𝔫.cubeTest.hr (U.extend 1)
  /-- `B = 0` at the bonds with the second end in `W_h^{∼1}`. -/
  eq_zero_snd : ∀ j (hj : j ≤ C.k), ∀ b ∈ (ℓ.boxHalfSeq P X 𝔫).layerBonds j hj,
    (C.cells j hj).centre (b.2 + unit _ b.1) ∈ ℓ.oldNbhd X (P.oldOrder n) 1 → B j b = 0
  /-- `‖B‖ ≤ b₀` at the bonds of the layer `h` of the old sequence. -/
  norm_le_oldOrder : ∀ b ∈ ℓ.toDomainSeq.layerBonds _ ((P.oldOrder_le n).trans ℓ.ord_le),
    b ∈ C.bondsWithin _ ((P.oldOrder_le n).trans ℓ.ord_le) (ℓ.oldNbhd X (P.oldOrder n) 3) →
    b ∉ C.bondsMeeting _ ((P.oldOrder_le n).trans ℓ.ord_le) (ℓ.oldNbhd X (P.oldOrder n) 1) →
    ‖LieSpace.val (B _ b)‖ ≤ b₀

/-- **The function `B` may be taken to be `0` off the bonds in `Y_h`**: the properties of `c_1^r`
read it on the bonds of the layers in `Y_h` only.  Then its norms have the bounds
`Label.IsInsideRow`. -/
theorem IsThirdRealConfig.exists_isInsideRow {V : Data G C.toScales} {e : ℕ} {he : e ≤ C.mT} {R : ℕ}
    [NeZero R] {D : DomainSeq C.toScales e he R} {W₁ : Finset (Site C.size)}
    {V₁ : Data G C.toScales} {a₀ : ℝ} {U : SupportField G W₁}
    {B : (j : ℕ) → Fin 4 × Site (C.cellNum j) → LieSpace 𝔫.cubeTest.hG} {β b₀ : ℝ}
    (h : ℓ.IsThirdRealConfig P X 𝔫 V D V₁ a₀ U B β b₀) :
    ∃ B', ℓ.IsThirdRealConfig P X 𝔫 V D V₁ a₀ U B' β b₀ ∧
      ℓ.IsInsideRow P X 𝔫 (fun j b ↦ ‖LieSpace.val (B' j b)‖) β b₀ := by
  classical
  set Y := ℓ.oldNbhd X (P.oldOrder n) 3
  have hβ : 0 ≤ β := (norm_nonneg _).trans (h.norm_le 0 (0, 0))
  set B' : (j : ℕ) → Fin 4 × Site (C.cellNum j) → LieSpace 𝔫.cubeTest.hG :=
    fun j b ↦ if ∃ hj : j ≤ C.k, b ∈ C.bondsWithin j hj Y then B j b else 0 with hB'
  have hpos {j} (hj : j ≤ C.k) {b} (hb : b ∈ C.bondsWithin j hj Y) : B' j b = B j b :=
    ite_eq_left ⟨hj, hb⟩
  have hzero {j b} (hb : B j b = 0) : B' j b = 0 := by
    rw [hB']; dsimp only; rw [hb, ite_self]
  have hle (j) (b) : ‖LieSpace.val (B' j b)‖ ≤ β := by
    rw [hB']
    dsimp only
    split_ifs
    · exact h.norm_le j b
    · simpa using hβ
  have hold : ∀ b ∈ ℓ.toDomainSeq.layerBonds _ ((P.oldOrder_le n).trans ℓ.ord_le),
      b ∈ C.bondsWithin _ ((P.oldOrder_le n).trans ℓ.ord_le) (ℓ.oldNbhd X (P.oldOrder n) 3) →
      b ∉ C.bondsMeeting _ ((P.oldOrder_le n).trans ℓ.ord_le) (ℓ.oldNbhd X (P.oldOrder n) 1) →
      ‖LieSpace.val (B' _ b)‖ ≤ b₀ := fun b hb hbY hb₁ ↦ by
    rw [hpos _ hbY]
    exact h.norm_le_oldOrder b hb hbY hb₁
  refine ⟨B', { h with
    norm_le := hle
    eq_zero j hj b hb hb₁ := hzero (h.eq_zero j hj b hb hb₁)
    averages_eqOnLayers := h.averages_eqOnLayers.trans ⟨fun j hj b _ h₁ h₂ ↦ by
      rw [Data.expMul_apply, Data.expMul_apply, hpos hj (Scales.mem_bondsWithin.2
        ⟨(mem_inter.1 h₁).1, (mem_inter.1 h₂).1⟩)]⟩
    eq_zero_snd j hj b hb hb₁ := hzero (h.eq_zero_snd j hj b hb hb₁)
    norm_le_oldOrder := hold }, ?_⟩
  refine ⟨fun j _ b _ ↦ hle j b, fun j hj b hb hne ↦ ?_, hold⟩
  replace hne : B' j b ≠ 0 := fun h₀ ↦ hne (by rw [h₀, map_zero, norm_zero])
  refine ⟨?_, fun hb₁ ↦ hne (hzero ((Scales.mem_bondsMeeting.1 hb₁).elim (h.eq_zero j hj b hb)
    (h.eq_zero_snd j hj b hb)))⟩
  by_contra hbY
  exact hne (ite_eq_right fun ⟨_, hb'⟩ ↦ hbY hb')

end Label

/-! ### The second identity -/

section Identity

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} {L : ℕ}
  {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput}

/-- **The second identity of `eq:third-inside`** (Core, `prop:third-inside`):
`c_1^r = (e^{ia₀𝓗''}U_{h,1/2})^{w''}` on the bonds of `Y_h = W_h^{∼3}`, with the second line of
`eq:third-inside-bounds`.  Where `thm:minimiser` holds at the numbers `K` and `prop:comparison` at
the numbers `Q`, there are numbers `a, ρ > 0` and `C ≥ 0`, and a bound of the exponent of the block
size `M_c`, with the following property.

Let `X` be a small and old component of a label, `h` its order, and let the data `D_h` be regular
with the constant `a_⋆ ≤ a`, so that `U_{h,1/2}` is defined.  Let `U`, the Core's `c_1^r`, have the
properties `Label.IsThirdRealConfig`: it is in the axial gauge, and its averages on the layers of
the sequence of the box are `e^{iB}D_h` with `‖B‖ ≤ β ≤ ρ`, `B = 0` at the bonds with an end in
`W_h^{∼1}`, and `‖B‖ ≤ b₀` at the other bonds of the layer `h` of the old sequence in `Y_h`.  Then
there are a form `𝓗''` with values in `𝔤` and a gauge transformation `w''` for which the identity
holds on the bonds in `Y_h ∩ W⁺`, and the second line of `eq:third-inside-bounds` on `Y_h^-`
with the sentences after it (`Label.HasInsideBounds`), with the right side
`C λ_j (b₀ + e^{-δ₂ L M R_{h+1}/32} β)`, `δ₂` the rate of `Q`.

`lem:local-reference`(i) is used at the numbers `c_R` and `C_R`, for the gauges of the units of
`U_{h,1/2}`. Both support fields use the auxiliary extension by one in the comparison.
The gauge is one on layer zero. The form lies in the injectivity ball of the exponential.

The Core names all of `Y_h^-`. By the convention after `def:successive-sequences` we read
the interior bounds on `Y_h^- ∩ W⁺` (MathePhysics#87). -/
theorem MinimiserConstants.IsMinimalOrbit.exists_eq_move_boxHalfMinimiser
    (hK : K.IsMinimalOrbit hr hG) {Q : ComparisonConstants}
    (hQ : Q.ComparesAt hG hr L K.eM₁ K.R₂) :
    ∃ (a ρ C : ℝ) (eMc₀ : ℕ), 0 < a ∧ a ≤ K.a₁v ∧ 0 < ρ ∧ 0 ≤ C ∧
      ∀ ⦃T : CubeSystem⦄ ⦃n : ℕ⦄ ⦃ℓ : Label T n⦄ ⦃P : ROperationParams⦄
        ⦃X : Finset (T.pi n ℓ.ord_le).Idx⦄ ⦃𝔫 : StageNumbers T G⦄ ⦃eMc : ℕ⦄,
        eMc₀ ≤ eMc → 𝔫.MinimiserSetting K hr hG eMc → 𝔫.UsesMeanTransports → 28 ≤ T.L →
        ℓ.IsSmallOld P.toOperationParams X → P.aStar ≤ a →
        ∀ ⦃cR CR : ℝ⦄, K.IsLocalReferenceConstants hG eMc cR CR → K.B₃ * P.aStar ≤ cR →
        CR * (K.B₃ * P.aStar) ≤ WalkLocal.retainedVectorSchauderGaugeCutoff N →
        ∀ ⦃V : Data G T.toScales⦄, ℓ.IsBoxHalfRegular P X 𝔫 V →
        ∀ ⦃e : ℕ⦄ ⦃he : e ≤ T.mT⦄ ⦃R : ℕ⦄ [NeZero R] ⦃D : DomainSeq T.toScales e he R⦄
          ⦃W₁ : Finset (Site T.size)⦄ ⦃V₁ : Data G T.toScales⦄ ⦃U : SupportField G W₁⦄
          ⦃B : (j : ℕ) → Fin 4 × Site (T.cellNum j) → LieSpace 𝔫.cubeTest.hG⦄ ⦃β b₀ : ℝ⦄,
          ℓ.IsThirdRealConfig P X 𝔫 V D V₁ Q.a₀ U B β b₀ → β ≤ ρ → 0 ≤ b₀ →
        ∃ (H : Form1 N T.size) (hH : ∀ μ x, H μ x ∈ G.lie) (w : Site T.size → G.carrier),
          SupportField.restrict (ℓ.boxHalfSites P X) (U.extend 1) =
            SupportField.restrict (ℓ.boxHalfSites P X)
              (((ℓ.boxHalfMinimiser P X 𝔫 V).extend 1).spacingMove hH w) ∧
          (∀ x ∉ ℓ.Ω 1, w x = 1) ∧
          (∀ μ x, T.spacing 0 * ‖H μ x‖ ≤ 1 / 2) ∧
          ℓ.HasInsideBounds P.toOperationParams X ((ℓ.boxHalfMinimiser P X 𝔫 V).extend 1) H
            (fun x ↦ (w x : (Matrix (Fin N) (Fin N) ℂ)ˣ)) Q.δ₂ C β b₀ := by
  have hL := K.one_lt_L
  have hδ := half_pos Q.δ₂_pos
  have hB₆ := Q.B₆_nonneg
  obtain ⟨ϱ, A, hA, hcomp⟩ :=
    hQ.exists_isComparisonMove_and_restrict_eq (by have := K.twentyOne_mul_le_R₂; omega)
  obtain ⟨a, ρ, ha, ha₁, -, -, hρ, hρQ, hset⟩ := hK.exists_isComparisonSetting_oldRegion Q
  obtain ⟨eMc₀, heMc₀⟩ := exists_blockSize K.one_lt_L ϱ Q.δ₂_pos
  refine ⟨a, min ρ (1 / (2 * (A + 1))),
    2 * (L ^ 6 * (max 1 Q.Ctm * (8 * (2 * Q.B₆) * summationC1 L (1 / 2) (Q.δ₂ / 2)))),
    eMc₀, ha, ha₁, by positivity, ?_, ?_⟩
  · have := summationC1_nonneg L (1 / 2) (Q.δ₂ / 2)
    positivity
  intro T n ℓ P X 𝔫 eMc heMc hS h𝔱 hTL hX haS cR CR hR hcR hCR V hV e he R _ D W₁ V₁ U B₀ β b₀ hU₀
    hβ hb₀
  obtain ⟨hβ, hsmall⟩ := le_min_iff.1 hβ
  obtain ⟨B, hU, hrow⟩ := hU₀.exists_isInsideRow
  obtain ⟨⟨_, hX₁⟩, ⟨_, hX₂⟩, havg⟩ := hset hS hX haS hV hU.toIsOldRegionConfig hβ
  obtain rfl : T.L = L := hS.L_eq
  obtain rfl : 𝔫.cubeTest.r = r := hS.r_eq
  obtain rfl : 𝔫.cubeTest.eMc = eMc := hS.eMc_eq
  obtain ⟨hϱ, hr1, hlog⟩ := heMc₀ _ heMc
  set S := ℓ.boxHalfSeq P X 𝔫 with hSdef
  have hfit : K.Fits S := hS.fits le_rfl (by norm_num) S
  have hmin := hK.minimiserHyp hfit (hS.boxHalfSupport hX)
  have haS₀ := P.aStar_pos.le
  have hβ₀ : 0 ≤ β := (norm_nonneg _).trans (hU.norm_le 0 (0, 0))
  -- the identity
  obtain ⟨H, hH, w, hmove, hbd, heq⟩ := hcomp S hfit hS.eM₁_le (hS.boxHalfSupport hX) hϱ hX₁ hX₂
    (by
      rw [hS.boxHalfMinimiser_eq hX, h𝔱.transport_eq]
      exact (hmin.isAxialGaugeOn_axialMinimiser _ (hV.1.mono (haS.trans ha₁))).isAxialGauge_extend
        (fun _ ↦ Subset.rfl) hmin.containsΩOneBonds.Ω_one_subset 1)
    (h𝔱.transport_eq ▸ hU.isAxialGauge) (fun j b ↦ (hU.norm_le j b).trans (hβ.trans hρQ)) havg
  refine ⟨H, hH, w, heq, fun x hx ↦ hmove.gauge_eq_one x (fun h ↦
    hx (DomainSeq.localisedSeq_Ω_subset _ h)), ?_,
    hX.hasInsideBounds_of_prev hTL hbd Q.δ₂_pos (by positivity) Q.Ctm_pos.le hr1
    hlog (fun x hx ↦ ?_) hCR hβ₀ hb₀ hrow fun c ↦ le_rfl⟩
  · intro μ x
    have hsize := hmove.size_le x β 0 0 hβ₀ le_rfl fun j _ b _ ↦ .inl (hU.norm_le j b)
    have ha₀ := (S.spacingAt_pos x).le
    refine (mul_le_mul_of_nonneg_right (T.spacing_monotone (Nat.zero_le _))
      (norm_nonneg _)).trans (((mul_norm_le_unitNorm ha₀ μ).trans
        (unitNorm_le_comparisonFieldSize _ _ ha₀ x)).trans (hsize.trans ?_))
    rw [mul_zero, add_zero]
    have := (le_div_iff₀ (by positivity : 0 < 2 * (A + 1))).1 hsmall
    linarith
  -- the gauges of the units
  rw [hS.boxHalfMinimiser_eq hX]
  exact Label.hasUnitGaugeOn_prev_boxHalf hR hTL hS.R₂_mul_M₁_le
    hmin.toMinimiserUniquenessHyp haS₀ (haS.trans ha₁) hcR hV.1
    (SupportField.restrict_extend _ _) hx

end Identity

end WilsonLoop

end CoreLean
