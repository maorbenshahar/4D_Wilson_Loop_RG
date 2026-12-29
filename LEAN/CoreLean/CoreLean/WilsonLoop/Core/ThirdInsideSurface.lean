module

public import CoreLean.WilsonLoop.Core.ChainCutTrivial
public import CoreLean.WilsonLoop.Core.NearOldRegion
public import CoreLean.WilsonLoop.Core.OldRegionField
public import CoreLean.WilsonLoop.Core.ThirdInsideMove

/-!
# The configuration `U_{h,1/2}` next to the surface of `W_h^{∼2}` (`prop:third-inside`)

The data `D_h` of the configuration `U_{h,1/2}` of the last test (`def:box-fluctuation`(v)) are `1`
on the bonds with no end in `W_h^{∼1}`.  So next to the surface `∂W_h^{∼2}`, which lies the width
`σ = M R_{h+1} a_{h+1}` away from `W_h^{∼1}`, this configuration is a gauge transform of a field
`e^{ia₀𝓗'''}`, and `𝓗'''` has the factor `e^{-cδ₂ L M R_{h+1}}`.  This is the third identity of
`eq:third-inside`, with the third line of `eq:third-inside-bounds`.

## Main definitions

* `Label.boxSurfaceSeq`: the sequence `{Ω^a_i}` of the proof of `prop:third-inside`: the sequence of
  the box localised to the complement of `W_h^{∼1}`, of the order `h`.

## Main statements

* `MinimiserConstants.IsMinimalOrbit.exists_isComparisonMove_of_data_eq_one`: a minimiser in the
  axial gauge whose data are `1` in a set `Y` is there a move of the trivial field, for a function
  `B` on the bonds of the layers which vanishes except next to the complement of `Y`.
* `MinimiserConstants.IsMinimalOrbit.exists_boxHalfMinimiser_eq_move_one`: the third identity of
  `eq:third-inside`, with its bounds.

## Implementation notes

* **The set `Y_a`** is `W_h^{∼3} \ W_h^{∼1}` as a set of sites, and the identity holds on the bonds
  with both ends in it.  The Core localises the old sequence to `Y_a`; we localise the sequence of
  the box to the complement of `W_h^{∼1}` and take `Y_a` as the support.  Next to the complement of
  `Y_h` the domains are formed in the same way (Core), so that the boundary bonds there do not
  appear.
* **The rate.**  The weighted distance from `K₂` to the bonds with `B ≠ 0` is at least
  `½ L M R_{h+1}`, and `prop:comparison` has the rate `½ δ₂`; this gives `¼ δ₂ L M R_{h+1}`, more
  than the `δ₂ L M R_{h+1} / 32` of the Core.

## References

* Core: `prop:third-inside`, `eq:third-inside`, `eq:third-inside-bounds`, `def:box-fluctuation`(v),
  `lem:last-tests-supports`, `cor:axial-straight`, `prop:comparison`, `def:localised-sequence`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

open Finset _root_.CoreLean.GaugeGroup

noncomputable section

namespace CoreLean

namespace WilsonLoop

open Blocks LatticeKappa

/-! ### A minimiser with trivial data in a set -/

section General

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} {L : ℕ}
  {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput}

/-- **A minimiser in the axial gauge is a move of the trivial field where its data are trivial**
(Core, the proof of `prop:third-inside`, "The third identity"): where `thm:minimiser` holds at the
numbers `K` and `prop:comparison` at the numbers `Q`, there are numbers `C, C₁ ≥ 0`,
`0 < a₁ ≤ a^v_1` and a bound `ϱ` of the block size with the following property.

Let `U₀` be the minimiser in the axial gauge of a sequence `D` on a support `W`, for data regular
with a constant `0 ≤ a ≤ a₁`, and let the data be `1` on the bonds of the layers in `Y ∩ W`, `Y` a
union of cubes as in `HasTrivialDataBound`.  Then `U₀ = (e^{ia₀H})^w` on `Y ∩ W`, for a move of the
trivial field on the sequence localised to `Y` (`IsComparisonMove`), for a function `B` with
`‖B‖ ≤ C₁ a`, which vanishes on the bonds of the layers except on those with both ends within
`(4 M_c + 1) a_n` of the complement of `Y`.

`MinimiserConstants.HasTrivialDataBound` is the bound of the form in the unit of the coarse layer
at all sites, by `lem:layer-gain`; here the move itself is kept, with the decay from the complement
of `Y` and the bound of the gauge transformation. -/
theorem MinimiserConstants.IsMinimalOrbit.exists_isComparisonMove_of_data_eq_one
    (hK : K.IsMinimalOrbit hr hG) {Q : ComparisonConstants}
    (hQ : Q.ComparesAt hG hr L K.eM₁ K.R₂) :
    ∃ C C₁ a₁ ϱ : ℝ, 0 ≤ C ∧ 0 ≤ C₁ ∧ 0 < a₁ ∧ a₁ ≤ K.a₁v ∧
      ∀ ⦃S : Scales⦄ ⦃e : ℕ⦄ ⦃he : e ≤ S.mT⦄ ⦃R : ℕ⦄ [NeZero R]
        (D : DomainSeq S e he R), K.Fits D → ∀ ⦃heM₁ : K.eM₁ ≤ S.mT + S.k⦄
        (W : D.Support K.eM₁ heM₁ K.R₂) ⦃V : Data G S⦄ ⦃a : ℝ⦄, 0 ≤ a → a ≤ a₁ →
        IsRegularData hr D W.sites V a →
        ∀ ⦃eMc M₁ : ℕ⦄ (heMc : eMc ≤ S.mT) (heMc_le : eMc ≤ e) (hR : 27 ≤ R) ⦃n : ℕ⦄ (hn : n ≤ S.k)
          ⦃Y : Finset (Site S.size)⦄ ⦃hg : eMc + 1 ≤ S.mT + S.k⦄, 11 ≤ S.L → 0 < M₁ →
          M₁ ≤ S.L ^ eMc → K.eM₁ ≤ eMc → K.R₂ * S.L ^ K.eM₁ ≤ S.L ^ eMc →
          ϱ ≤ ((27 * S.L ^ eMc : ℕ) : ℝ) →
          (S.grid (eMc + 1) hg).IsUnion Y → (S.cells n hn).IsUnion Y →
          Disjoint Y (D.Ω (n + 1)) →
          (∀ x ∈ Y, x ∈ siteNbhd Yᶜ ((4 * S.L ^ eMc + 1) * S.L ^ n) → x ∈ D.Ω n) →
          (∀ j (hj : j ≤ S.k), ∀ b ∈ D.layerBonds j hj, b ∈ S.bondsWithin j hj (Y ∩ W.sites) →
            V j b.1 b.2 = 1) →
        ∃ (B : (j : ℕ) → Fin 4 × Site (S.cellNum j) → LieSpace hG) (H : Form1 N S.size)
          (hH : ∀ μ x, H μ x ∈ G.lie) (w : Site S.size → G.carrier),
          IsComparisonMove hr hG (D.localisedSeq eMc M₁ Y heMc heMc_le hR n hn) (Y ∩ W.sites)
              (1 : GField G S.size) Q.a₀ Q.δ₂ C Q.Ctm B H hH w ∧
            SupportField.restrict (Y ∩ W.sites) ((axialMinimiser hr D W.sites hG
                (TransportRule.mean S hr hG) K.a₀v K.a₁v V).extend 1) =
              SupportField.restrict (Y ∩ W.sites) ((1 : GField G S.size).spacingMove hH w) ∧
            (∀ j b, ‖LieSpace.val (B j b)‖ ≤ C₁ * a) ∧
            ∀ j (hj : j ≤ S.k),
              ∀ b ∈ (D.localisedSeq eMc M₁ Y heMc heMc_le hR n hn).layerBonds j hj, B j b ≠ 0 →
                b ∈ S.bondsWithin j hj (siteNbhd Yᶜ ((4 * S.L ^ eMc + 1) * S.L ^ n)) := by
  obtain ⟨Cs, hCs, a₁, ha₁, ha₁v, hr₁, hρ₁, hset⟩ :=
    hK.exists_isComparisonSetting_of_data_eq_one Q hQ.1
  obtain ⟨ϱ, C, hC, hcomp⟩ :=
    hQ.exists_isComparisonMove_and_restrict_eq (by have := K.twentyOne_mul_le_R₂; omega)
  have hB₃ := K.B₃_nonneg
  have hCs₀ : 0 ≤ Cs := zero_le_one.trans hCs
  refine ⟨C, Real.pi / 2 * (Cs * K.B₃), a₁, ϱ, hC, by positivity, ha₁, ha₁v, ?_⟩
  intro S e he R _ D hD heM₁ W V a ha₀ ha hV eMc M₁ heMc heMc_le hR n hn Y hg hL hM₁pos hM₁ he₁ hR₂
    hϱ hYg hYu hYn hYnear hVY
  obtain rfl : S.L = L := hD.L_eq
  obtain ⟨hX₂, hX₁, havg⟩ := hset .mean D hD W ha₀ ha hV heMc heMc_le hR hn (hg := hg) hL hM₁pos hM₁
    he₁ hR₂ hYg hYu hYn hYnear hVY
  rw [TransportRule.ofRetained_mean] at hX₂ havg
  set D' := D.localisedSeq eMc M₁ Y heMc heMc_le hR n hn with hD'def
  let W' : D'.Support K.eM₁ heM₁ K.R₂ :=
    W.localisedInter hYg (he₁.trans (Nat.le_succ _)) hM₁pos hR₂
  have hD' : K.Fits D' := ⟨rfl, he₁, hR₂.trans (Nat.le_mul_of_pos_left _ (by norm_num)),
    hD.ten_mul_lt⟩
  have hDmin := hK.minimiserHyp hD W
  -- the function `B`
  have hdev : (Data.averages hr ((axialMinimiser hr D W.sites hG (TransportRule.mean S hr hG)
      K.a₀v K.a₁v V).extend 1)).DeviationOnLayersLe D' (Y ∩ W.sites) 1 (Cs * (K.B₃ * a)) :=
    fun j hj b hb hb₁ hb₂ ↦ (havg j hj b hb (Scales.mem_bondsWithin.2 ⟨hb₁, hb₂⟩)).1
  have hα : Cs * (K.B₃ * a) ≤ Cs * (K.B₃ * a₁) := by gcongr
  obtain ⟨B, hBeq, hBn, hBd, hB₀⟩ := hdev.exists_eqOnLayers_expMul_bondDeviation hr hG
    (by positivity) (hα.trans hr₁)
  obtain ⟨H, hH, w, hmove, -, heq⟩ := hcomp D' hD' heM₁ W' hϱ hX₁ hX₂
    (by
      rw [SupportField.extend_one_one]
      exact DomainSeq.isAxialGauge_one _ _ _ (TransportRule.mean_transportsOne hr hG))
    ((hDmin.isAxialGaugeOn_axialMinimiser (TransportRule.mean S hr hG)
      (hV.mono (ha.trans ha₁v))).isAxialGauge_extend DomainSeq.localisedSeq_Ω_subset
        hDmin.containsΩOneBonds.Ω_one_subset 1)
    (B := B) (fun j b ↦ (hBn j b).trans ((by gcongr : _ ≤ _).trans hρ₁))
    (by rwa [SupportField.extend_one_one, Data.averages_one])
  rw [SupportField.extend_one_one] at hmove heq
  refine ⟨B, H, hH, w, hmove, heq, fun j b ↦ (hBn j b).trans_eq (by ring), fun j hj b hb hne ↦ ?_⟩
  have hbW : b ∈ S.bondsWithin j hj (Y ∩ W.sites) :=
    by_contra fun h ↦ hne (hB₀ j hj b fun h' ↦ h (Scales.mem_bondsWithin.2 h'))
  refine (havg j hj b hb hbW).2 fun h ↦ hne ?_
  have := hBd j b
  rw [bondDeviation_congr (V' := (1 : Data G S) j) h rfl, bondDeviation_self, ENNReal.toReal_zero,
    mul_zero] at this
  exact LieSpace.val_injective (by rw [norm_le_zero_iff.1 this, map_zero])

end General

/-! ### The geometry next to the surface -/

namespace Label

variable {C : CubeSystem} {n : ℕ} (ℓ : Label C n) {N : ℕ} {G : GaugeGroup N}

section Seq

variable (P : ROperationParams) (X : Finset (C.pi n ℓ.ord_le).Idx) (𝔫 : StageNumbers C G)

/-- **The sequence `{Ω^a_i}`** (Core, the proof of `prop:third-inside`, "The third identity"): the
sequence `{Ω^h_i}` of the box localised to the complement of `W_h^{∼1}`, of the order `h`, with the
block size `M_c` and the distance `M₁` of the numbers `𝔫`.  Its support is
`Y_a = W_h^{∼3} \ W_h^{∼1}`. -/
def boxSurfaceSeq : DomainSeq C.toScales 𝔫.cubeTest.eMc 𝔫.cubeTest.heMc 27 :=
  (ℓ.boxHalfSeq P X 𝔫).localisedSeq 𝔫.cubeTest.eMc 𝔫.cubeTest.M₁ (ℓ.oldNbhd X (P.oldOrder n) 1)ᶜ
    𝔫.cubeTest.heMc le_rfl le_rfl (P.oldOrder n) ((P.oldOrder_le n).trans ℓ.ord_le)

end Seq

variable {ℓ} {P : ROperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx} {𝔫 : StageNumbers C G}

/-- The domains of `{Ω^a_i}` above the order `h` are empty. -/
theorem boxSurfaceSeq_Ω_succ_oldOrder : (ℓ.boxSurfaceSeq P X 𝔫).Ω (P.oldOrder n + 1) = ∅ :=
  DomainSeq.localisedSeq_Ω_of_lt (Nat.lt_succ_self _)

/-- The regions `𝒲_q` of the chain for one component. -/
theorem chainNbhd_singleton (q : ℕ) :
    ℓ.chainNbhd P.toOperationParams {X} q = ℓ.oldNbhd X (P.oldOrder n) q := by
  ext x
  simp [mem_chainNbhd]

namespace IsSmallOld

variable (hX : ℓ.IsSmallOld P.toOperationParams X) (hL : 28 ≤ C.L)
include hX

/-- `W_h^{∼q}` is farther than `σ = M R_{h+1} a_{h+1}` from the complement of `W_h^{∼(q+1)}`, for
one component. -/
theorem chainWidth_lt_dinf {q : ℕ} {x y : Site C.size} (hx : x ∈ ℓ.oldNbhd X (P.oldOrder n) q)
    (hy : y ∉ ℓ.oldNbhd X (P.oldOrder n) (q + 1)) :
    chainWidth C n P.toOperationParams < dinf x y := by
  have h := distGE_oldNbhd (ℓ := ℓ) (X := X) hX.oldOrder_lt q 1 x hx y (mem_compl.2 hy)
  have : 0 < chainWidth C n P.toOperationParams :=
    Nat.mul_pos (Nat.mul_pos (pow_pos C.L_pos _) (pow_pos C.L_pos _)) (pow_pos C.L_pos _)
  rw [one_mul] at h
  change chainWidth C n P.toOperationParams ≤ _ at h
  omega

include hL in
/-- **`W_h^{∼2} \ W_h^{∼1}` lies in the layer `h` of `{Ω^h_i}`** (Core,
`lem:last-tests-supports`(iv)). -/
theorem oldNbhd_two_sdiff_subset_boxHalfSeq_Ω :
    ℓ.oldNbhd X (P.oldOrder n) 2 \ ℓ.oldNbhd X (P.oldOrder n) 1 ⊆
      (ℓ.boxHalfSeq P X 𝔫).Ω (P.oldOrder n) := fun x hx ↦
  (hX.mem_boxHalfSeq_Ω_iff_mem_reducedΩ hL 𝔫 le_rfl (mem_sdiff.1 hx).1).2
    (hX.stageLocalSeq_depth_Ω_subset_reducedΩ hL 𝔫 _ (mem_sdiff.1
      (hX.oldNbhd_sdiff_subset_stageLocalSeq_depth_Ω hL 𝔫
        (sdiff_subset_sdiff (oldNbhd_mono (by norm_num)) Subset.rfl hx))).1)

omit hL in
/-- **The part of `Y_h` off `W_h^{∼k}` lies in the support `Y_h ∩ W⁺`** (Core, the convention after
`def:successive-sequences`): `X ∖ W⁺ ⊆ W_h`. -/
theorem boxHalfSites_sdiff_oldNbhd (k : ℕ) :
    ℓ.boxHalfSites P X \ ℓ.oldNbhd X (P.oldOrder n) k =
      ℓ.oldNbhd X (P.oldOrder n) 3 \ ℓ.oldNbhd X (P.oldOrder n) k := by
  refine (sdiff_subset_sdiff inter_subset_left Subset.rfl).antisymm fun x hx ↦ ?_
  obtain ⟨hx₃, hxk⟩ := mem_sdiff.1 hx
  exact mem_sdiff.2 ⟨mem_inter.2 ⟨hx₃, ℓ.componentSupport_subset_supportPlus X
    (hX.mem_componentSupport_of_notMem_oldNbhd
      (hX.oldNbhd_oldOrder_three_subset_unionSites hx₃) hxk)⟩, hxk⟩

/-- The points of `W_h^{∼3} \ W_h` farther than the depth of the minimal sequences from the
complement of `Y_h = W_h^{∼3}` lie in the domain `Ω^h_h`. -/
theorem mem_boxHalfSeq_Ω_oldOrder_of_distGE {x : Site C.size}
    (hx : x ∈ ℓ.oldNbhd X (P.oldOrder n) 3) (hx₀ : x ∉ ℓ.oldNbhd X (P.oldOrder n) 0)
    (hd : ∀ z ∉ ℓ.oldNbhd X (P.oldOrder n) 3,
      minimalDepth C.toScales 𝔫.cubeTest.eMc 𝔫.cubeTest.M₁ (P.oldOrder n) < dinf z x) :
    x ∈ (ℓ.boxHalfSeq P X 𝔫).Ω (P.oldOrder n) := by
  have hxΩ : x ∈ ℓ.Ω (P.oldOrder n) := by
    by_contra h
    exact hx₀ (hX.sdiff_Ω_oldOrder_subset (mem_sdiff.2
      ⟨hX.oldNbhd_subset_unionSites le_rfl hX.oldOrder_lt (by norm_num) hx, h⟩))
  rw [boxHalfSeq, DomainSeq.localisedSeq_Ω_of_le le_rfl]
  refine mem_inter.2 ⟨hxΩ, mem_minimalDomain_of_distGE
    (Nat.add_le_add 𝔫.cubeTest.heMc (hX.oldOrder_lt.le.trans ℓ.ord_le)) ?_⟩
  exact distGE_singleton_right_iff.2 fun z hz ↦
    Nat.le_sub_one_of_lt (hd z (mem_compl.1 hz))

/-- One small and old component is a set of small and old components. -/
theorem areSmallOld_singleton : ℓ.AreSmallOld P.toOperationParams {X} := fun Y hY ↦ by
  rwa [mem_singleton.1 hY]

/-- **The surface is far from `W_h^{∼1}` and from the complement of `Y_h`** (Core, the proof of
`prop:third-inside`, "The third identity"): a site within `d` of `∂W_h^{∼2}` is farther than `σ - d`
from both. -/
theorem chainWidth_lt_dinf_add {d : ℕ} {x z : Site C.size}
    (hx : x ∈ ℓ.chainStrip P.toOperationParams {X} d)
    (hz : z ∈ ℓ.oldNbhd X (P.oldOrder n) 1 ∨ z ∉ ℓ.oldNbhd X (P.oldOrder n) 3) :
    chainWidth C n P.toOperationParams < dinf z x + d := by
  rw [dinf_comm]
  refine hX.areSmallOld_singleton.chainWidth_lt_dinf_add hx fun h ↦ ?_
  rw [mem_chainCollar, chainNbhd_singleton, chainNbhd_singleton] at h
  exact hz.elim h.2 fun h' ↦ h' h.1

include hL in
/-- **The sites next to the surface lie in the layer `h` of `{Ω^a_i}`** (Core, the proof of
`prop:third-inside`, "The third identity"): those within `d` of `∂W_h^{∼2}`, if the width `σ`
exceeds `d` by the depth `4 M_c a_h` of the minimal sequences. -/
theorem sc_boxSurfaceSeq_of_mem_chainStrip
    (hM₁ : 𝔫.cubeTest.M₁ ≤ C.L ^ 𝔫.cubeTest.eMc) {d : ℕ}
    (hd : d + 4 * C.L ^ 𝔫.cubeTest.eMc * C.L ^ P.oldOrder n ≤ chainWidth C n P.toOperationParams)
    {x : Site C.size} (hx : x ∈ ℓ.chainStrip P.toOperationParams {X} d) :
    (ℓ.boxSurfaceSeq P X 𝔫).toDomSeq.sc x = P.oldOrder n := by
  have hfar := fun {z} ↦ hX.chainWidth_lt_dinf_add (z := z) hx
  have hdepth := minimalDepth_le_four_mul (S := C.toScales) (by omega) hM₁ (P.oldOrder n)
  have hxC := hX.areSmallOld_singleton.chainStrip_subset_chainCollar (by omega) hx
  rw [mem_chainCollar, chainNbhd_singleton, chainNbhd_singleton] at hxC
  refine ((ℓ.boxSurfaceSeq P X 𝔫).mem_sdiff_iff_eq_sc.1 (mem_sdiff.2 ⟨?_, by
    simp [boxSurfaceSeq_Ω_succ_oldOrder]⟩)).symm
  rw [boxSurfaceSeq, DomainSeq.localisedSeq_Ω_of_le le_rfl]
  refine mem_inter.2 ⟨hX.mem_boxHalfSeq_Ω_oldOrder_of_distGE hxC.1
    (fun h ↦ hxC.2 (oldNbhd_mono (Nat.zero_le 1) h)) fun z hz ↦ ?_, mem_minimalDomain_of_distGE
      (Nat.add_le_add 𝔫.cubeTest.heMc (hX.oldOrder_lt.le.trans ℓ.ord_le))
      (distGE_singleton_right_iff.2 fun z hz ↦ ?_)⟩
  · have := hfar (Or.inr hz)
    omega
  · rw [compl_compl] at hz
    have := hfar (Or.inl hz)
    omega

/-- **The distance from the surface to the boundary bonds** (Core, the proof of
`prop:third-inside`, "The third identity"): from the block of a site within `¼σ + 2a_h` of
`∂W_h^{∼2}` to a site within `(4 M_c + 1) a_h` of `W_h^{∼1}` the weighted distance of `{Ω^a_i}` is
at least `½ L M R_{h+1}`. -/
theorem half_le_siteDist_boxSurfaceSeq (hL : 28 ≤ C.L) {x y : Site C.size}
    (hx : x ∈ ℓ.chainStrip P.toOperationParams {X}
      (2 * C.L ^ P.oldOrder n + chainWidth C n P.toOperationParams / 4))
    (hy : y ∈ siteNbhd (ℓ.oldNbhd X (P.oldOrder n) 1)
      ((4 * C.L ^ 𝔫.cubeTest.eMc + 1) * C.L ^ P.oldOrder n)) :
    (1 / 2 : ℝ) * (C.L * C.M * C.R (P.oldOrder n + 1)) ≤ (ℓ.boxSurfaceSeq P X 𝔫).siteDist
      (SmallFieldBlocks.bc (ℓ.boxSurfaceSeq P X 𝔫).toDomSeq x) y := by
  obtain ⟨v, hv, hyv⟩ := mem_siteNbhd.1 hy
  have hfar := hX.chainWidth_lt_dinf_add hx (Or.inl hv)
  rw [dinf_comm] at hfar
  have hw := pow_three_mul_le_chainWidth (n := n) (P := P.toOperationParams) 𝔫.eMc_add_two_le
  have hq : C.L ^ P.oldOrder n ≤ C.L ^ 𝔫.cubeTest.eMc * C.L ^ P.oldOrder n :=
    Nat.le_mul_of_pos_left _ (pow_pos C.L_pos _)
  have hb : dinf x (SmallFieldBlocks.bc (ℓ.boxSurfaceSeq P X 𝔫).toDomSeq x) <
      C.L ^ P.oldOrder n := (SmallFieldBlocks.dinf_bc_lt _ x).trans_le
    (Nat.pow_le_pow_right C.L_pos (DomainSeq.le_of_mem_Ω boxSurfaceSeq_Ω_succ_oldOrder
      (mem_sdiff.1 (DomainSeq.mem_sdiff_sc _ x)).1))
  have h₁ := dinf_triangle x (SmallFieldBlocks.bc (ℓ.boxSurfaceSeq P X 𝔫).toDomSeq x) v
  have h₂ := dinf_triangle (SmallFieldBlocks.bc (ℓ.boxSurfaceSeq P X 𝔫).toDomSeq x) y v
  have hring : (4 * C.L ^ 𝔫.cubeTest.eMc + 1) * C.L ^ P.oldOrder n =
      4 * (C.L ^ 𝔫.cubeTest.eMc * C.L ^ P.oldOrder n) + C.L ^ P.oldOrder n := by ring
  have hL3 : 28 ^ 3 * (C.L ^ 𝔫.cubeTest.eMc * C.L ^ P.oldOrder n) ≤
      C.L ^ 3 * (C.L ^ 𝔫.cubeTest.eMc * C.L ^ P.oldOrder n) :=
    Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hL 3)
  have key : chainWidth C n P.toOperationParams ≤
      2 * dinf (SmallFieldBlocks.bc (ℓ.boxSurfaceSeq P X 𝔫).toDomSeq x) y := by omega
  refine le_trans ?_ (DomainSeq.dinf_div_pow_le_siteDist _ boxSurfaceSeq_Ω_succ_oldOrder _ y)
  rw [le_div_iff₀ (pow_pos (by exact_mod_cast C.L_pos) _)]
  have key' : (C.M : ℝ) * C.R (P.oldOrder n + 1) * (C.L : ℝ) ^ (P.oldOrder n + 1) ≤
      2 * (dinf (SmallFieldBlocks.bc (ℓ.boxSurfaceSeq P X 𝔫).toDomSeq x) y : ℝ) := by
    exact_mod_cast key
  rw [pow_succ] at key'
  linarith

end IsSmallOld

end Label

/-! ### The third identity -/

section Identity

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} {L : ℕ}
  {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput}

/-- **The third identity of `eq:third-inside`** (Core, `prop:third-inside`):
`U_{h,1/2} = (e^{ia₀𝓗'''})^{w'''}` on the bonds of `Y_a = W_h^{∼3} \ W_h^{∼1}`, with the third line
of `eq:third-inside-bounds`.  Where `thm:minimiser` holds at the numbers `K` and `prop:comparison`
at the numbers `Q`, there are numbers `a > 0` and `C ≥ 0`, and a bound of the exponent of the block
size `M_c`, with the following property.

Let `X` be a small and old component of a label, `h` its order, and let the data `D_h` be regular
with the constant `a_⋆ ≤ a`, so that `U_{h,1/2}` is defined.  Then there are a form `𝓗'''` with
values in `𝔤` and a gauge transformation `w'''` for which the identity holds on the bonds in `Y_a`,
and at every site within `¼σ` of the surface `∂W_h^{∼2}`, `σ = M R_{h+1} a_{h+1}` (the set `K₂`),
the left side of the third line of `eq:third-inside-bounds` in the unit `a_h`, the distance of
`w'''` from `1` and the Hölder modulus of the first differences of `𝓗'''` are bounded by
`C e^{-¼ δ₂ L M R_{h+1}} a_⋆` (`IsMoveBoundAt`), `δ₂` the rate of `Q`. -/
theorem MinimiserConstants.IsMinimalOrbit.exists_boxHalfMinimiser_eq_move_one
    (hK : K.IsMinimalOrbit hr hG) {Q : ComparisonConstants}
    (hQ : Q.ComparesAt hG hr L K.eM₁ K.R₂) :
    ∃ (a C : ℝ) (eMc₀ : ℕ), 0 < a ∧ a ≤ K.a₁v ∧ 0 ≤ C ∧
      ∀ ⦃T : CubeSystem⦄ ⦃n : ℕ⦄ ⦃ℓ : Label T n⦄ ⦃P : ROperationParams⦄
        ⦃X : Finset (T.pi n ℓ.ord_le).Idx⦄ ⦃𝔫 : StageNumbers T G⦄ ⦃eMc : ℕ⦄,
        eMc₀ ≤ eMc → 𝔫.MinimiserSetting K hr hG eMc → 𝔫.UsesMeanTransports → 28 ≤ T.L →
        ℓ.IsSmallOld P.toOperationParams X → P.aStar ≤ a →
        ∀ ⦃V : Data G T.toScales⦄, ℓ.IsBoxHalfRegular P X 𝔫 V →
        ∃ (H : Form1 N T.size) (hH : ∀ μ x, H μ x ∈ G.lie) (w : Site T.size → G.carrier),
          SupportField.restrict (ℓ.oldNbhd X (P.oldOrder n) 3 \ ℓ.oldNbhd X (P.oldOrder n) 1)
              ((ℓ.boxHalfMinimiser P X 𝔫 V).extend V.background) =
            SupportField.restrict (ℓ.oldNbhd X (P.oldOrder n) 3 \ ℓ.oldNbhd X (P.oldOrder n) 1)
              ((1 : GField G T.size).spacingMove hH w) ∧
          ∀ x ∈ ℓ.chainStrip P.toOperationParams {X} (Label.chainWidth T n P.toOperationParams / 4),
            IsMoveBoundAt (1 : GField G T.size) H (fun x ↦ (w x : (Matrix (Fin N) (Fin N) ℂ)ˣ))
              (P.oldOrder n) x
              (C * Real.exp (-(Q.δ₂ / 4 * (T.L * T.M * T.R (P.oldOrder n + 1)))) * P.aStar) := by
  obtain ⟨C, C₁, a, ϱ, hC, hC₁, ha, ha₁, h⟩ := hK.exists_isComparisonMove_of_data_eq_one hQ
  obtain ⟨eMc₀, heMc₀⟩ : ∃ m : ℕ, ϱ ≤ (27 * L ^ m : ℕ) := by
    obtain ⟨m, hm⟩ := exists_nat_ge ϱ
    refine ⟨m, hm.trans ?_⟩
    exact_mod_cast (Nat.lt_pow_self K.one_lt_L).le.trans (Nat.le_mul_of_pos_left _ (by norm_num))
  refine ⟨a, 2 * (L ^ 3 * (max 1 Q.Ctm * C * C₁)), eMc₀, ha, ha₁, by positivity, ?_⟩
  intro T n ℓ P X 𝔫 eMc heMc hS h𝔱 hTL hX haS V hV
  obtain rfl : T.L = L := hS.L_eq
  obtain rfl : 𝔫.cubeTest.r = r := hS.r_eq
  obtain rfl : 𝔫.cubeTest.eMc = eMc := hS.eMc_eq
  have hM := 𝔫.eMc_add_two_le
  have hmT := T.eM_le_mT
  have hhk : P.oldOrder n ≤ T.k := (P.oldOrder_le n).trans ℓ.ord_le
  have hwidth := Label.pow_three_mul_le_chainWidth (n := n) (P := P.toOperationParams) hM
  have hwidth' : 28 * (T.L ^ 𝔫.cubeTest.eMc * T.L ^ P.oldOrder n) ≤
      T.L ^ 3 * (T.L ^ 𝔫.cubeTest.eMc * T.L ^ P.oldOrder n) :=
    Nat.mul_le_mul_right _ (hTL.trans (Nat.le_self_pow (by norm_num) _))
  have hpow : T.L ^ P.oldOrder n ≤ T.L ^ 𝔫.cubeTest.eMc * T.L ^ P.oldOrder n :=
    Nat.le_mul_of_pos_left _ (pow_pos T.L_pos _)
  have hring : (4 * T.L ^ 𝔫.cubeTest.eMc + 1) * T.L ^ P.oldOrder n =
    4 * (T.L ^ 𝔫.cubeTest.eMc * T.L ^ P.oldOrder n) + T.L ^ P.oldOrder n := by ring
  -- the points next to `W_h^{∼1}` lie in the layer `h` of the sequence of the box
  have hnear : ∀ x ∈ (ℓ.oldNbhd X (P.oldOrder n) 1)ᶜ,
      x ∈ siteNbhd (ℓ.oldNbhd X (P.oldOrder n) 1)ᶜᶜ
        ((4 * T.L ^ 𝔫.cubeTest.eMc + 1) * T.L ^ P.oldOrder n) →
      x ∈ (ℓ.boxHalfSeq P X 𝔫).Ω (P.oldOrder n) := fun x hx hxW ↦ by
    refine hX.oldNbhd_two_sdiff_subset_boxHalfSeq_Ω hTL (mem_sdiff.2 ⟨?_, mem_compl.1 hx⟩)
    by_contra hx₂
    obtain ⟨z, hz, hxz⟩ := mem_siteNbhd.1 hxW
    rw [compl_compl] at hz
    have h₁ := hX.chainWidth_lt_dinf hz hx₂
    rw [dinf_comm] at h₁
    omega
  -- the data are `1` on the bonds with no end in `W_h^{∼1}`
  obtain ⟨B, H, hH, w, hmove, heq, hBn, hB⟩ := h (ℓ.boxHalfSeq P X 𝔫)
    (hS.fits le_rfl (by norm_num) _) (hS.boxHalfSupport hX) P.aStar_pos.le haS hV.1
    𝔫.cubeTest.heMc le_rfl le_rfl hhk (Y := (ℓ.oldNbhd X (P.oldOrder n) 1)ᶜ) (hg := by omega)
    (by omega) hS.cubeTest_M₁_pos hS.M₁_le (K.eM₁_le_of_mul_le hS.R₂_mul_M₁_le) hS.R₂_mul_M₁_le
    (heMc₀.trans (by exact_mod_cast Nat.mul_le_mul_left _ (Nat.pow_le_pow_right T.L_pos heMc)))
    (hX.isUnion_grid_oldNbhd_oldOrder (by omega) 1).compl
    (Label.isUnion_cells_oldNbhd_oldOrder P.toOperationParams 1).compl
    (by simp [Label.boxHalfSeq_Ω_succ_oldOrder]) hnear
    (fun j hj b _ hb ↦ Label.boxHalfData_of_notMem hj fun hb' ↦ by
      have hb := Scales.mem_bondsWithin.1 hb
      exact (Scales.mem_bondsMeeting.1 hb').elim (mem_compl.1 (mem_inter.1 hb.1).1)
        (mem_compl.1 (mem_inter.1 hb.2).1))
  -- the part of `Y_h` off `W_h^{∼1}` lies in the support `Y_h ∩ W⁺`
  have hY : (ℓ.oldNbhd X (P.oldOrder n) 1)ᶜ ∩ (hS.boxHalfSupport hX).sites =
      ℓ.oldNbhd X (P.oldOrder n) 3 \ ℓ.oldNbhd X (P.oldOrder n) 1 := by
    rw [HistoryTests.MinimiserSetting.boxHalfSupport_sites, inter_comm, ← sdiff_eq_inter_compl,
      hX.boxHalfSites_sdiff_oldNbhd]
  rw [hY] at heq
  refine ⟨H, hH, w, ?_, fun x hx ↦ ?_⟩
  · rw [hS.boxHalfMinimiser_eq hX, h𝔱.transport_eq]
    refine Eq.trans (funext fun b ↦ ?_) heq
    have hb : (b : Fin 4 × Site T.size) ∈ bondsIn (ℓ.boxHalfSites P X) :=
      bondsIn_mono ((hX.boxHalfSites_sdiff_oldNbhd 1).ge.trans sdiff_subset) b.2
    exact (SupportField.extend_of_mem _ _ hb).trans (SupportField.extend_of_mem _ _ hb).symm
  -- the bounds at a site next to the surface
  have hsc := hX.sc_boxSurfaceSeq_of_mem_chainStrip hTL (𝔫 := 𝔫) hS.M₁_le
    (by rw [mul_assoc]; omega) hx
  have key : IsMoveBoundAt 1 H _ ((ℓ.boxSurfaceSeq P X 𝔫).toDomSeq.sc x) x _ :=
    hmove.isMoveBoundAt hC
    (hS.fits (R := 27) le_rfl (by norm_num) (ℓ.boxSurfaceSeq P X 𝔫)).two_mul_L_le (by omega)
    (x := x) (t := 0) (.one le_rfl)
    (by unfold WalkLocal.retainedVectorSchauderGaugeCutoff; positivity) le_rfl
    (mul_nonneg hC₁ P.aStar_pos.le) (d := 1 / 2 * (T.L * T.M * T.R (P.oldOrder n + 1)))
    fun z hz ↦ DomainSeq.RowDistGE.rowSplitLE (fun j hj b hb hBb ↦
      hX.half_le_siteDist_boxSurfaceSeq hTL (Label.mem_chainStrip_of_dinf_le hx (by
        rw [← hsc]
        exact (DomainSeq.mem_unitCube _).1 hz))
        (by simpa only [compl_compl] using (Scales.mem_bondsWithin.1 (hB j hj b hb hBb)).1)) hBn
  rw [hsc] at key
  refine key.mono (le_of_eq ?_)
  rw [show Q.δ₂ / 2 * (1 / 2 * ((T.L : ℝ) * T.M * T.R (P.oldOrder n + 1))) =
    Q.δ₂ / 4 * (T.L * T.M * T.R (P.oldOrder n + 1)) by ring]
  ring

end Identity

end WilsonLoop

end CoreLean
