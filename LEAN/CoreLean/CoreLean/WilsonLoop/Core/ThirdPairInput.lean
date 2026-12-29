module

public import CoreLean.WilsonLoop.Core.ChainCutTrivial
public import CoreLean.WilsonLoop.Core.CubeNeighbourhood
public import CoreLean.WilsonLoop.Core.L1Dist
public import CoreLean.WilsonLoop.Core.ThirdPairForm
public import CoreLean.WilsonLoop.Core.ThirdPairLabel

/-!
# The inputs of the bounds of the third pair

Core (`Continuum Limit Drafts/BALABAN_CORE.tex`), the first half of the proof of
`prop:third-pair`(iii), in the unit `a_h`: "The field of the frame", `W₁^ṽ = e^{ia₀T°}` with a field
`T°` bounded by the numbers of the links and of the gauge of the box, and "The transformation
between the two gauges": `ϖ` is near the identity at the sites of `K₂` between the two gauges.

## Main definitions

* `Label.IsThirdPairInput`: the relations and the bounds which the proof reads, the conclusions of
  `prop:chain-excess`, `prop:third-inside`, `prop:third-configuration`(iv) and `eq:base`.

## Main statements

* `Label.IsThirdPairInput.gauge_eq_expU`, `Label.IsThirdPairInput.isUnitBoundAt_frameForm`: the
  field `T°` of the frame and its bounds.
* `Label.IsThirdPairInput.norm_transition_sub_one_le`: `ϖ` is near `1` between the two gauges.
* `Label.IsThirdPairInput.norm_transition_sub_one_le_of_add_unit`: also at the beginning of a bond
  into the set of the sites within `9M_c a_h` of `𝒲₂`.

## References

* Core, `prop:third-pair`(iii), `eq:third-frame-field`, `eq:third-gauge-relation`.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks CubeGrid LatticeKappa SmallFieldBlocks Transports

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-! ### Neighbourhoods -/

/-- A site near a site of the neighbourhood of radius `k` lies in a larger one. -/
theorem mem_siteNbhd_of_dinf_le {m : ℕ} [NeZero m] {W : Finset (Site m)} {x z : Site m}
    {j k l : ℕ} (hx : x ∈ siteNbhd W k) (hz : dinf x z ≤ j) (h : k + j ≤ l) : z ∈ siteNbhd W l := by
  obtain ⟨w, hw, hxw⟩ := mem_siteNbhd.1 hx
  refine mem_siteNbhd.2 ⟨w, hw, (dinf_triangle z x w).trans ?_⟩
  rw [dinf_comm z x]
  omega

/-- A site near a site outside the neighbourhood of radius `k` lies outside a smaller one. -/
theorem notMem_siteNbhd_of_dinf_le {m : ℕ} [NeZero m] {W : Finset (Site m)} {x z : Site m}
    {j k l : ℕ} (hx : x ∉ siteNbhd W k) (hz : dinf x z ≤ j) (h : l + j ≤ k) : z ∉ siteNbhd W l :=
  fun hz' ↦ hx (mem_siteNbhd_of_dinf_le hz' (by rwa [dinf_comm]) h)

/-- The `ℓ¹`-distance to the end of a bond. -/
theorem d1_add_unit_le_add_one {m : ℕ} [NeZero m] (x p : Site m) (μ : Fin 4) :
    d1 x (p + unit _ μ) ≤ d1 x p + 1 :=
  (d1_triangle x p _).trans (Nat.add_le_add_left (d1_plus ⟨p, μ, true⟩) _)

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
  {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {Y : Finset (C.pi n ℓ.ord_le).Idx} {eMc : ℕ}
  {G : GaugeGroup N}

namespace Label

variable (ℓ P 𝒳 Y) in
/-- **What the proof of `prop:third-pair`(iii) reads** (Core), with one number `e` for the bounds in
the unit `a_h` of the fields, of their first differences and of the modulus of these with the
exponent `β`.

* The first configuration: `c₁ = W₁^{k₁}` on the bonds of `Y₁ ∖ 𝒲₂`
  (`prop:second-configuration`(iv)), and `W₁ = e^{ia₀𝔶₁}e^{ia₀𝐒₀}U` (`eq:first-entry`) with small
  fields with values in `𝔤^c` on the bonds of `K₂ ∖ 𝒲₂`.
* The bounds of `𝔶₁` and `𝐒₀` with the background field `U` at the sites of `K₂` at distances
  between `(4M_c + 1)a_h` and `9M_c a_h` from `𝒲₂` (`prop:chain-excess`, `eq:base`).
* The bounds of `T₁` and of `ℋ'''` with the trivial background field at the sites of `K₂`
  (`prop:third-configuration`(iv), `eq:third-inside-bounds`).
* The transformation `ϖ` at the points of `T^{(h)}` in `K₂` at distances between `(4M_c + 2)a_h`
  and `9M_c a_h` from `𝒲₂`, where it is `Ad_v g₁` (the proof of `prop:third-configuration`). -/
structure IsThirdPairInput (G : GaugeGroup N) (eMc : ℕ) (β e : ℝ) (W₁ : Config N C.size)
    (y₁ S₀ T₁ : Form1 N C.size) (D : ThirdPairData N C.toScales) : Prop where
  third_eq : EqOnBondsIn ((C.pi n ℓ.ord_le).unionSites Y \ D.hole) D.third (W₁.gauge D.frameGauge)
  first_eq : EqOnBondsIn (ℓ.thirdSurface P 𝒳 Y \ D.hole) W₁
    (expMul (C.spacing 0 : ℂ) y₁ (expMul (C.spacing 0 : ℂ) S₀ D.base))
  flow_mem : ∀ b ∈ bondsIn (ℓ.thirdSurface P 𝒳 Y \ D.hole),
    y₁ b.1 b.2 ∈ G.lieC ∧ C.spacing 0 * ‖y₁ b.1 b.2‖ ≤ 1 / 1024
  base_mem : ∀ b ∈ bondsIn (ℓ.thirdSurface P 𝒳 Y \ D.hole),
    S₀ b.1 b.2 ∈ G.lieC ∧ C.spacing 0 * ‖S₀ b.1 b.2‖ ≤ 1 / 1024
  flow_le : ∀ x ∈ ℓ.thirdSurface P 𝒳 Y,
    x ∉ siteNbhd D.hole ((4 * C.L ^ eMc + 1) * C.L ^ P.oldOrder n) →
    x ∈ siteNbhd D.hole (9 * C.L ^ eMc * C.L ^ P.oldOrder n) →
      IsUnitBoundAt C.toScales D.base y₁ (P.oldOrder n) (C.L ^ P.oldOrder n) β x e e
  base_le : ∀ x ∈ ℓ.thirdSurface P 𝒳 Y,
    x ∉ siteNbhd D.hole ((4 * C.L ^ eMc + 1) * C.L ^ P.oldOrder n) →
    x ∈ siteNbhd D.hole (9 * C.L ^ eMc * C.L ^ P.oldOrder n) →
      IsUnitBoundAt C.toScales D.base S₀ (P.oldOrder n) (C.L ^ P.oldOrder n) β x e e
  near_le : ∀ x ∈ ℓ.thirdSurface P 𝒳 Y,
    IsUnitBoundAt C.toScales 1 T₁ (P.oldOrder n) (C.L ^ P.oldOrder n) β x e e
  surface_le : ∀ x ∈ ℓ.thirdSurface P 𝒳 Y,
    IsUnitBoundAt C.toScales 1 D.surfaceForm (P.oldOrder n) (C.L ^ P.oldOrder n) β x e e
  transition_le : ∀ y : Site (C.cellNum (P.oldOrder n)),
    (C.cells (P.oldOrder n) ((P.oldOrder_le n).trans ℓ.ord_le)).centre y ∈ ℓ.thirdSurface P 𝒳 Y →
    (C.cells (P.oldOrder n) ((P.oldOrder_le n).trans ℓ.ord_le)).centre y ∉
      siteNbhd D.hole ((4 * C.L ^ eMc + 2) * C.L ^ P.oldOrder n) →
    (C.cells (P.oldOrder n) ((P.oldOrder_le n).trans ℓ.ord_le)).centre y ∈
      siteNbhd D.hole (9 * C.L ^ eMc * C.L ^ P.oldOrder n) →
    ‖(D.transition ((C.cells (P.oldOrder n)
      ((P.oldOrder_le n).trans ℓ.ord_le)).centre y) : Mat) - 1‖ ≤ e

/-! ### The geometry -/

/-- The numbers `u = L^h`, `m = M_c L^h` and `σ`: `14u ≤ m` and `64m ≤ σ`. -/
theorem thirdPair_numbers (n : ℕ) (P : ROperationParams) (hL : 4 ≤ C.L) (h14 : 14 ≤ C.L ^ eMc)
    (heMc : eMc + 2 ≤ C.eM) : 0 < C.L ^ P.oldOrder n ∧
      14 * C.L ^ P.oldOrder n ≤ C.L ^ eMc * C.L ^ P.oldOrder n ∧
      64 * (C.L ^ eMc * C.L ^ P.oldOrder n) ≤ chainWidth C n P.toOperationParams :=
  ⟨pow_pos C.L_pos _, Nat.mul_le_mul_right _ h14,
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hL 3)).trans (pow_three_mul_le_chainWidth heMc)⟩

/-- The sites near a site of `K₂` outside `𝒲₂` which is not far from `𝒲₂` lie in `K₂`. -/
theorem mem_thirdSurface_of_dinf_le (h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳)
    (hY : Cubes.IsUnionOfComponents 𝒳 Y) {x z : Site C.size} {j k : ℕ}
    (hx : x ∈ ℓ.thirdSurface P 𝒳 Y) (hx₀ : x ∉ ℓ.chainNbhd P.toOperationParams 𝒳 2)
    (hx' : x ∈ siteNbhd (ℓ.chainNbhd P.toOperationParams 𝒳 2) k) (hz : dinf x z ≤ j)
    (h : k + j ≤ chainWidth C n P.toOperationParams / 4) : z ∈ ℓ.thirdSurface P 𝒳 Y := by
  obtain ⟨X, hX, hXY, hbox⟩ := h𝒳.exists_forall_mem_treatedBox hY hx
  refine mem_inter.2 ⟨unionSites_mono hXY ((h𝒳 X hX).treatedBox_subset_unionSites
    (hbox z (by omega))), mem_inter.2 ⟨mem_siteNbhd_of_dinf_le hx' hz h,
      mem_siteNbhd.2 ⟨x, mem_compl.2 hx₀, ?_⟩⟩⟩
  rw [dinf_comm]
  omega

namespace IsThirdPairInput

variable {β β' t e : ℝ} {W₁ : Config N C.size} {y₁ S₀ T₁ A : Form1 N C.size}
  {v : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ} {D : ThirdPairData N C.toScales}
  {h₀ : Finset (C.pi n ℓ.ord_le).Idx → GaugeTransform G.carrier (C.cellNum n)}

/-- The field `T°` of the frame (Core, `eq:third-frame-field`). -/
local notation "T°" => frameForm C.toScales D.boxGauge y₁ S₀ D.boxForm

/-- **`c₁^{ṽk₁⁻¹} = W₁^ṽ = e^{ia₀T°}`** on the bonds of `K₂ ∖ 𝒲₂` (Core, `eq:third-frame-field`),
and `T°` has its values in `𝔤^c` and is small there. -/
theorem gauge_eq_expU [NeZero N] (hI : ℓ.IsThirdPairInput P 𝒳 Y G eMc β e W₁ y₁ S₀ T₁ D)
    (hG : G.LieInput) (h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳)
    (hY : Cubes.IsUnionOfComponents 𝒳 Y) (hD : ℓ.IsThirdPairData P 𝒳 Y eMc v A D)
    (hv : ℓ.IsSecondBoxes P 𝒳 Y β' t D.base h₀ v A) (ht₀ : 0 ≤ t)
    (ht : C.spacing (P.oldOrder n) / C.spacing n * t ≤ 1 / 1024)
    {b : Fin 4 × Site C.size} (hb : b ∈ bondsIn (ℓ.thirdSurface P 𝒳 Y \ D.hole)) :
    D.third.gauge (fun z ↦ D.boxGauge z * (D.frameGauge z)⁻¹) b.1 b.2 =
        expU ((Complex.I * (C.spacing 0 : ℂ)) • T° b.1 b.2) ∧
      T° b.1 b.2 ∈ G.lieC ∧ C.spacing 0 * ‖T° b.1 b.2‖ ≤ 1 / 64 := by
  obtain ⟨m₁, m₂⟩ := mem_bondsIn.1 hb
  obtain ⟨X, hX, hXY, hbox⟩ := h𝒳.exists_forall_mem_treatedBox hY (mem_sdiff.1 m₁).1
  have hw := (L_le_chainWidth C n P.toOperationParams).trans' C.one_lt_L.le
  have hw₂ : 1 < chainWidth C n P.toOperationParams :=
    C.one_lt_L.trans_le (L_le_chainWidth C n P.toOperationParams)
  have hbX : b ∈ bondsIn (ℓ.treatedBox P.toOperationParams X) := mem_bondsIn.2
    ⟨hbox _ (by simp), hbox _ ((dinf_self_add_unit _ _).trans (by omega))⟩
  have hUA := (hv.isBoxFrame_secondFrameGauge hX hXY).gauge_eq b hbX
  rw [← hD.boxGauge_eq, ← hD.boxForm_eq] at hUA
  have hvx := hD.boxGauge_mem hv.gauge_mem b.2
  have hA : D.boxForm b.1 b.2 ∈ G.lieC := by
    rw [hD.boxForm_eq]
    exact G.lie_subset_lieC (hv.secondBoxForm_mem b.1 b.2)
  have sA : C.spacing 0 * ‖D.boxForm b.1 b.2‖ ≤ 1 / 1024 := by
    have hn := C.spacing_pos n
    have h₂ := mul_le_mul (div_le_div_of_nonneg_right (C.spacing_monotone (P.oldOrder n).zero_le)
      hn.le) (hv.spacing_mul_norm_secondBoxForm_le ht₀ b.1 b.2)
        (mul_nonneg hn.le (norm_nonneg _)) (div_nonneg (C.spacing_pos _).le hn.le)
    rw [← mul_assoc, div_mul_cancel₀ _ hn.ne'] at h₂
    rw [hD.boxForm_eq]
    exact h₂.trans ht
  obtain ⟨my, sy⟩ := hI.flow_mem b hb
  obtain ⟨mS, sS⟩ := hI.base_mem b hb
  have key := gauge_eq_expU_frameForm (S := C.toScales) hG hvx hUA my mS hA (by linarith)
    (by linarith) (by linarith)
  refine ⟨?_, key.2, ?_⟩
  · have hbY : b ∈ bondsIn ((C.pi n ℓ.ord_le).unionSites Y \ D.hole) :=
      bondsIn_mono (sdiff_subset_sdiff inter_subset_left Subset.rfl) hb
    rw [← key.1, Config.gauge, hI.third_eq b hbY, Config.gauge, hI.first_eq b hb, Config.gauge]
    group
  · have nAd (Z : Mat) : ‖Ad (D.boxGauge b.2) Z‖ = ‖Z‖ := G.opNorm_Ad hvx Z
    have sS' : C.spacing 0 * ‖AdF1 D.boxGauge S₀ b.1 b.2‖ ≤ 1 / 1024 := by
      rw [AdF1, nAd]
      exact sS
    have sy' : C.spacing 0 * ‖AdF1 D.boxGauge y₁ b.1 b.2‖ ≤ 1 / 1024 := by
      rw [AdF1, nAd]
      exact sy
    have h₁ := mul_norm_movedForm_le (S := C.toScales) le_rfl sS' sA (by norm_num) (by norm_num)
    exact (mul_norm_movedForm_le (S := C.toScales) le_rfl sy' h₁ (by norm_num)
      (by norm_num)).trans (by norm_num)

/-- **The bounds of `T°`** (Core, `prop:third-pair`(iii), "The field of the frame"), at the sites
of `K₂` at distances between `(4M_c + 1)a_h` and `9M_c a_h` from `𝒲₂`. -/
theorem isUnitBoundAt_frameForm [NeZero N]
    (hI : ℓ.IsThirdPairInput P 𝒳 Y G eMc β e W₁ y₁ S₀ T₁ D) (hU : IsGField G D.base)
    (hL : 4 ≤ C.L) (h1 : 14 ≤ C.L ^ eMc) (heMc : eMc + 2 ≤ C.eM)
    (h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳) (hY : Cubes.IsUnionOfComponents 𝒳 Y)
    (hD : ℓ.IsThirdPairData P 𝒳 Y eMc v A D) (hv : ℓ.IsSecondBoxes P 𝒳 Y β' t D.base h₀ v A)
    (hβ₀ : 0 ≤ β) (hβ : β ≤ β') (hβ₁ : β ≤ 1) (ht₀ : 0 ≤ t)
    (ht : C.spacing (P.oldOrder n) / C.spacing n * t ≤ e) (he : e ≤ 1 / 4096) {x : Site C.size}
    (hx : x ∈ ℓ.thirdSurface P 𝒳 Y)
    (hx₁ : x ∉ siteNbhd D.hole ((4 * C.L ^ eMc + 1) * C.L ^ P.oldOrder n))
    (hx₂ : x ∈ siteNbhd D.hole (9 * C.L ^ eMc * C.L ^ P.oldOrder n)) :
    IsUnitBoundAt C.toScales 1 T° (P.oldOrder n) (C.L ^ P.oldOrder n) β x (2432 * e)
      (2432 * e) := by
  obtain ⟨X, hX, hXY, hbox⟩ := h𝒳.exists_forall_mem_treatedBox hY hx
  obtain ⟨k₀, k₁, k₂⟩ := thirdPair_numbers (C := C) n P hL h1 heMc
  have hF := (hv.isBoxFrame_secondFrameGauge hX hXY).of_le_unit (P.oldOrder_le n) hβ₀ hβ ht₀
  rw [← hD.boxGauge_eq, ← hD.boxForm_eq] at hF
  exact (hF.isUnitBoundAt_frameForm_one hU (hD.boxGauge_mem hv.gauge_mem) hβ₁
    (fun p hp ↦ isInnerSite_of_forall_dinf_le (r := C.L ^ P.oldOrder n)
      (fun z hz ↦ hbox z (by omega)) ((dinf_le_d1 x p).trans hp)) (hI.flow_le x hx hx₁ hx₂)
        (hI.base_le x hx hx₁ hx₂) (by linarith)).mono (by linarith) (by linarith)

/-- **The bounds of `A`** at the sites of `K₂`, in the unit `a_h` (Core, the proof of
`prop:third-pair`(iii)). -/
theorem isUnitBoundAt_boxForm (hL : 4 ≤ C.L) (h1 : 14 ≤ C.L ^ eMc) (heMc : eMc + 2 ≤ C.eM)
    (h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳) (hY : Cubes.IsUnionOfComponents 𝒳 Y)
    (hD : ℓ.IsThirdPairData P 𝒳 Y eMc v A D) (hv : ℓ.IsSecondBoxes P 𝒳 Y β' t D.base h₀ v A)
    (hβ₀ : 0 ≤ β) (hβ : β ≤ β') (ht₀ : 0 ≤ t)
    (ht : C.spacing (P.oldOrder n) / C.spacing n * t ≤ e) {x : Site C.size}
    (hx : x ∈ ℓ.thirdSurface P 𝒳 Y) :
    IsUnitBoundAt C.toScales 1 D.boxForm (P.oldOrder n) (C.L ^ P.oldOrder n) β x e e := by
  obtain ⟨X, hX, hXY, hbox⟩ := h𝒳.exists_forall_mem_treatedBox hY hx
  obtain ⟨k₀, k₁, k₂⟩ := thirdPair_numbers (C := C) n P hL h1 heMc
  have hF := (hv.isBoxFrame_secondFrameGauge hX hXY).of_le_unit (P.oldOrder_le n) hβ₀ hβ ht₀
  rw [← hD.boxGauge_eq, ← hD.boxForm_eq] at hF
  exact (hF.isUnitBoundAt_form_one fun p hp ↦ isInnerSite_of_forall_dinf_le
    (r := C.L ^ P.oldOrder n) (fun z hz ↦ hbox z (by omega)) ((dinf_le_d1 x p).trans hp)).mono ht ht

/-! ### The transformation between the two gauges -/

section Bounds

variable [NeZero N] (hI : ℓ.IsThirdPairInput P 𝒳 Y G eMc β e W₁ y₁ S₀ T₁ D)
  (hU : IsGField G D.base) (hG : G.LieInput) (hL : 4 ≤ C.L) (h1 : 14 ≤ C.L ^ eMc)
  (heMc : eMc + 2 ≤ C.eM) (h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳)
  (hY : Cubes.IsUnionOfComponents 𝒳 Y) (hD : ℓ.IsThirdPairData P 𝒳 Y eMc v A D)
  (hT : ℓ.IsThirdPairNear P 𝒳 Y T₁ D) (hv : ℓ.IsSecondBoxes P 𝒳 Y β' t D.base h₀ v A)
  (hβ₀ : 0 ≤ β) (hβ : β ≤ β') (hβ₁ : β ≤ 1) (ht₀ : 0 ≤ t)
  (ht : C.spacing (P.oldOrder n) / C.spacing n * t ≤ e)
include hI hU hG hL h1 heMc h𝒳 hY hD hT hv hβ₀ hβ hβ₁ ht₀ ht

omit [NeZero N] hU hG hT hβ₀ hβ hβ₁ ht₀ ht hv hI in
/-- The sites within `3a_h` of a site of `K₂` outside `𝒲₂` which is within `9M_c a_h` of `𝒲₂` lie in
`K₂`. -/
theorem _root_.CoreLean.WilsonLoop.Label.IsThirdPairData.mem_thirdSurface_of_dinf_le
    {x z : Site C.size} (hx : x ∈ ℓ.thirdSurface P 𝒳 Y) (hx₀ : x ∉ D.hole)
    (hx₂ : x ∈ siteNbhd D.hole (9 * C.L ^ eMc * C.L ^ P.oldOrder n))
    (hz : dinf x z ≤ 3 * C.L ^ P.oldOrder n) : z ∈ ℓ.thirdSurface P 𝒳 Y := by
  obtain ⟨k₀, k₁, k₂⟩ := thirdPair_numbers (C := C) n P hL h1 heMc
  rw [hD.hole_eq] at hx₀ hx₂
  refine Label.mem_thirdSurface_of_dinf_le h𝒳 hY hx hx₀ hx₂ hz ?_
  rw [mul_assoc]
  omega

omit hU hL h1 heMc hβ₀ hβ hβ₁ in
/-- **`ϖ` along a shortest path** (Core, the proof of `prop:third-pair`(iii)) from `y` to `x`,
the sites of which lie with their neighbours in `K₂ ∖ 𝒲₂` and have the bound of `T°`. -/
private theorem norm_transition_add_one_le (he : e ≤ 1 / 4096) {x y : Site C.size}
    (hK : ∀ p, d1 y p + d1 p x = d1 y x → p ∈ ℓ.thirdSurface P 𝒳 Y \ D.hole ∧
      ∀ μ, p + unit _ μ ∈ ℓ.thirdSurface P 𝒳 Y \ D.hole)
    (hT₀ : ∀ p, d1 y p + d1 p x = d1 y x →
      unitNorm 1 T° (C.spacing (P.oldOrder n)) p ≤ 2432 * e) :
    ‖(D.transition x : Mat) - 1‖ + 1 ≤
      Real.exp (d1 y x * (2 * (((C.L : ℝ) ^ P.oldOrder n)⁻¹ * (2432 * e)))) *
        (‖(D.transition y : Mat) - 1‖ + 1) := by
  have he₀ := (hI.near_le y (mem_sdiff.1 (hK y (by simp [d1_self])).1).1).nonneg
  have hu : (0 : ℝ) < (C.L : ℝ) ^ P.oldOrder n := by exact_mod_cast pow_pos C.L_pos _
  have conv {E : Mat} {M : ℝ} (hE : C.spacing (P.oldOrder n) * ‖E‖ ≤ M) :
      C.spacing 0 * ‖E‖ ≤ ((C.L : ℝ) ^ P.oldOrder n)⁻¹ * M := by
    have hh := C.spacing_pos (P.oldOrder n)
    have := C.toScales.spacing_zero_mul_div_spacing 1 (P.oldOrder n)
    rw [mul_one, one_div, div_eq_iff hh.ne'] at this
    rw [this, mul_assoc]
    exact mul_le_mul_of_nonneg_left hE (by positivity)
  refine ThirdPairData.norm_transition_sub_one_le (T₀ := T°) (T₁ := T₁) (fun p hp μ ↦ ?_)
    (fun p hp μ ↦ conv ((mul_norm_le_unitNorm (C.spacing_pos _).le μ).trans (hT₀ p hp)))
    (fun p hp μ ↦ conv ((mul_norm_le_unitNorm (C.spacing_pos _).le μ).trans
      (((hI.near_le p (mem_sdiff.1 (hK p hp).1).1).unitNorm_le p (by simp [d1_self])).trans
        (by linarith))))
  obtain ⟨m₁, m₂⟩ := hK p hp
  rw [← (hI.gauge_eq_expU hG h𝒳 hY hD hv ht₀ (ht.trans (by linarith)) (b := (μ, p))
      (mem_bondsIn.2 ⟨m₁, m₂ μ⟩)).1, Config.gauge,
    hT.third_eq (μ, p) (mem_bondsIn.2 ⟨(mem_sdiff.1 m₁).1, (mem_sdiff.1 (m₂ μ)).1⟩), Config.gauge,
    expMul, Pi.one_apply, Pi.one_apply, ThirdPairData.transition, ThirdPairData.transition]
  group

/-- **`ϖ` between the two gauges** (Core, the proof of `prop:third-pair`(iii)): it is within
`30000 e` of the identity at the sites of `K₂` at distances between `(4M_c + 5)a_h` and `9M_c a_h`
from `𝒲₂`.  The set of the sites within `9M_c a_h` of `𝒲₂` is a union of cubes of the side `a_h`, so
that the shortest paths from the centre of the cube of a site to the site stay in it. -/
theorem norm_transition_sub_one_le (he : e ≤ 1 / 20000) {x : Site C.size}
    (hx : x ∈ ℓ.thirdSurface P 𝒳 Y)
    (hx₁ : x ∉ siteNbhd D.hole ((4 * C.L ^ eMc + 5) * C.L ^ P.oldOrder n))
    (hx₂ : x ∈ siteNbhd D.hole (9 * C.L ^ eMc * C.L ^ P.oldOrder n)) :
    ‖(D.transition x : Mat) - 1‖ ≤ 30000 * e := by
  obtain ⟨k₀, k₁, k₂⟩ := thirdPair_numbers (C := C) n P hL h1 heMc
  set g := C.cells (P.oldOrder n) ((P.oldOrder_le n).trans ℓ.ord_le) with hg
  set c := g.centre (g.cubeOf x) with hc
  have hside : g.side = C.L ^ P.oldOrder n := rfl
  have hxc : dinf x c ≤ (C.L ^ P.oldOrder n - 1) / 2 := by
    rw [← hside]
    exact g.dinf_centre_cubeOf_le x
  have hcx : d1 c x ≤ 2 * C.L ^ P.oldOrder n := by
    have := d1_le_four_dinf c x
    rw [dinf_comm] at this
    omega
  have he₀ := (hI.near_le x hx).nonneg
  have hhole : g.IsUnion (siteNbhd D.hole (9 * C.L ^ eMc * C.L ^ P.oldOrder n)) := by
    rw [hD.hole_eq, mul_comm, ← hside]
    exact CubeGrid.IsUnion.siteNbhd ((h𝒳.isUnion_chainNbhd_of_le (e := P.oldOrder n + 0)
      (by omega) (by have := (P.oldOrder_le n).trans ℓ.ord_le; omega) 2)) _
  -- the sites of the path
  have path (p) (hp : d1 c p + d1 p x = d1 c x) :
      p ∈ siteNbhd D.hole (9 * C.L ^ eMc * C.L ^ P.oldOrder n) ∧ dinf x p ≤ C.L ^ P.oldOrder n := by
    have hp' : g.cubeOf p = g.cubeOf x := CubeGrid.cubeOf_eq_of_between_centre (by
      rw [← hc, d1_comm x p, d1_comm p c, d1_comm x c, ← hp, Nat.add_comm])
    refine ⟨hhole x hx₂ (CubeGrid.mem_sites.2 hp'), ?_⟩
    have := CubeGrid.dinf_le_side_sub_one hp'.symm
    omega
  have hK (p) (hp : dinf x p ≤ 3 * C.L ^ P.oldOrder n) : p ∈ ℓ.thirdSurface P 𝒳 Y \ D.hole :=
    mem_sdiff.2 ⟨hD.mem_thirdSurface_of_dinf_le hL h1 heMc h𝒳 hY hx
      (fun h ↦ hx₁ (subset_siteNbhd _ _ h)) hx₂ hp, fun h ↦
        notMem_siteNbhd_of_dinf_le (l := 0) hx₁ hp (by simp only [add_mul, mul_assoc]; omega)
          (subset_siteNbhd _ _ h)⟩
  have hcc := path c (by simp [d1_self])
  have hϖc := hI.transition_le (g.cubeOf x) (mem_sdiff.1 (hK c (by omega))).1
    (notMem_siteNbhd_of_dinf_le hx₁ hcc.2 (by simp only [add_mul, mul_assoc]; omega)) hcc.1
  have key := hI.norm_transition_add_one_le hG h𝒳 hY hD hT hv ht₀ ht (x := x) (y := c)
    (by linarith)
    (fun p hp ↦ ⟨hK p ((path p hp).2.trans (by omega)), fun μ ↦ hK _ (by
      have h₁ := dinf_triangle x p (p + unit _ μ)
      have h₂ := dinf_self_add_unit p μ
      have h₃ := (path p hp).2
      omega)⟩)
    (fun p hp ↦ (hI.isUnitBoundAt_frameForm hU hL h1 heMc h𝒳 hY hD hv hβ₀ hβ hβ₁ ht₀ ht
      (by linarith) (mem_sdiff.1 (hK p ((path p hp).2.trans (by omega)))).1
      (notMem_siteNbhd_of_dinf_le hx₁ (path p hp).2 (by simp only [add_mul, mul_assoc]; omega))
      (path p hp).1).unitNorm_le p (by simp [d1_self]))
  have hu : (0 : ℝ) < (C.L : ℝ) ^ P.oldOrder n := by exact_mod_cast k₀
  have hexp : (d1 c x : ℝ) * (2 * (((C.L : ℝ) ^ P.oldOrder n)⁻¹ * (2432 * e))) ≤ 9728 * e := by
    have h₁ : (d1 c x : ℝ) ≤ 2 * (C.L : ℝ) ^ P.oldOrder n := by exact_mod_cast hcx
    calc _ ≤ 2 * (C.L : ℝ) ^ P.oldOrder n * (2 * (((C.L : ℝ) ^ P.oldOrder n)⁻¹ * (2432 * e))) :=
          mul_le_mul_of_nonneg_right h₁ (by positivity)
      _ = _ := by field_simp; ring
  have h₂ := (abs_le.1 (Real.abs_exp_sub_one_le (x := 9728 * e)
    (by rw [abs_of_nonneg (by positivity)]; linarith))).2
  rw [abs_of_nonneg (by positivity)] at h₂
  have h₃ := mul_le_mul (Real.exp_le_exp.2 hexp) (add_le_add_left hϖc 1) (by positivity)
    (Real.exp_pos _).le
  nlinarith [key.trans h₃, mul_nonneg he₀ he₀]

/-- **`ϖ` at the beginning of a bond into `K'₂`** (Core, the proof of `prop:third-pair`(vi)): it is
within `60000 e` of the identity also at the sites from which a bond leads to a site within
`9M_c a_h` of `𝒲₂`. -/
theorem norm_transition_sub_one_le_of_add_unit (he : e ≤ 1 / 20000) {x : Site C.size} {μ : Fin 4}
    (hx : x ∈ ℓ.thirdSurface P 𝒳 Y)
    (hx₁ : x ∉ siteNbhd D.hole ((4 * C.L ^ eMc + 6) * C.L ^ P.oldOrder n))
    (hx₂ : x + unit _ μ ∈ siteNbhd D.hole (9 * C.L ^ eMc * C.L ^ P.oldOrder n)) :
    ‖(D.transition x : Mat) - 1‖ ≤ 60000 * e := by
  obtain ⟨k₀, k₁, k₂⟩ := thirdPair_numbers (C := C) n P hL h1 heMc
  have he₀ := (hI.near_le x hx).nonneg
  have step (z : Site C.size) (ν : Fin 4) := dinf_self_add_unit z ν
  have hx₃ : x ∈ siteNbhd D.hole (9 * C.L ^ eMc * C.L ^ P.oldOrder n + 1) :=
    mem_siteNbhd_of_dinf_le hx₂ (by rw [dinf_comm]; exact step x μ) le_rfl
  have hK (p) (hp : dinf x p ≤ 3 * C.L ^ P.oldOrder n) : p ∈ ℓ.thirdSurface P 𝒳 Y \ D.hole := by
    refine mem_sdiff.2 ⟨?_, fun h ↦ notMem_siteNbhd_of_dinf_le (l := 0) hx₁ hp
      (by simp only [add_mul, mul_assoc]; omega) (subset_siteNbhd _ _ h)⟩
    have h₀ : x ∉ D.hole := fun h ↦ hx₁ (subset_siteNbhd _ _ h)
    rw [hD.hole_eq] at h₀ hx₃
    exact Label.mem_thirdSurface_of_dinf_le h𝒳 hY hx h₀ hx₃ hp (by rw [mul_assoc]; omega)
  have hy := hK (x + unit _ μ) ((step x μ).trans (by omega))
  have hy₁ : x + unit _ μ ∉ siteNbhd D.hole ((4 * C.L ^ eMc + 5) * C.L ^ P.oldOrder n) :=
    notMem_siteNbhd_of_dinf_le hx₁ (step x μ) (by simp only [add_mul, mul_assoc]; omega)
  have hϖ := hI.norm_transition_sub_one_le hU hG hL h1 heMc h𝒳 hY hD hT hv hβ₀ hβ hβ₁ ht₀ ht he
    (mem_sdiff.1 hy).1 hy₁ hx₂
  have hyx : d1 (x + unit _ μ) x ≤ 1 := by
    rw [d1_comm]
    exact d1_plus ⟨x, μ, true⟩
  have near (p) (hp : d1 (x + unit _ μ) p + d1 p x = d1 (x + unit _ μ) x) : dinf x p ≤ 1 := by
    have := dinf_le_d1 p x
    rw [dinf_comm]
    omega
  have hT₀ := hI.isUnitBoundAt_frameForm hU hL h1 heMc h𝒳 hY hD hv hβ₀ hβ hβ₁ ht₀ ht
    (by linarith) (mem_sdiff.1 hy).1 (fun h ↦ hy₁ (siteNbhd_mono Subset.rfl
      (Nat.mul_le_mul_right _ (by omega)) h)) hx₂
  have key := hI.norm_transition_add_one_le hG h𝒳 hY hD hT hv ht₀ ht (x := x)
    (y := x + unit _ μ) (by linarith)
    (fun p hp ↦ ⟨hK p ((near p hp).trans (by omega)), fun ν ↦ hK _ (by
      have h₁ := dinf_triangle x p (p + unit _ ν)
      have h₂ := step p ν
      have h₃ := near p hp
      omega)⟩)
    (fun p hp ↦ hT₀.unitNorm_le p (by omega))
  have hu : (1 : ℝ) ≤ (C.L : ℝ) ^ P.oldOrder n := by exact_mod_cast k₀
  have hexp : (d1 (x + unit _ μ) x : ℝ) *
      (2 * (((C.L : ℝ) ^ P.oldOrder n)⁻¹ * (2432 * e))) ≤ 4864 * e := by
    have h₁ : (d1 (x + unit _ μ) x : ℝ) ≤ 1 := by exact_mod_cast hyx
    have h₂ : ((C.L : ℝ) ^ P.oldOrder n)⁻¹ * (2432 * e) ≤ 2432 * e :=
      mul_le_of_le_one_left (by positivity) (inv_le_one_of_one_le₀ hu)
    have h₃ := mul_le_of_le_one_left (a := (d1 (x + unit _ μ) x : ℝ))
      (b := 2 * (((C.L : ℝ) ^ P.oldOrder n)⁻¹ * (2432 * e))) (by positivity) h₁
    linarith
  have h₂ := (abs_le.1 (Real.abs_exp_sub_one_le (x := 4864 * e)
    (by rw [abs_of_nonneg (by positivity)]; linarith))).2
  rw [abs_of_nonneg (by positivity)] at h₂
  have h₃ := mul_le_mul (Real.exp_le_exp.2 hexp) (add_le_add_left hϖ 1) (by positivity)
    (Real.exp_pos _).le
  nlinarith [key.trans h₃, mul_nonneg he₀ he₀]

end Bounds

end IsThirdPairInput

end Label

end CoreLean.WilsonLoop

end
