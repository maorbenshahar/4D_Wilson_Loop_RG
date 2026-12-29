module

public import CoreLean.WilsonLoop.Core.ThirdConfigSurface
public import CoreLean.WilsonLoop.Core.ChainSecondMove
public import CoreLean.WilsonLoop.Core.LinkSource

/-!
# The surface estimate for the inner field of the third link

## Main statements

* `LocalisedSetting.IsCollarFlow.isUnitBoundAt_excess` bounds the logarithm of the
  quotient of the two moves with its modulus from the sum of the sources.
* `ThirdSurfaceFields.isUnitBoundAt_secondField` estimates `𝔞₂` in the frame of the box.

## Implementation notes

Use the second link's Hölder estimate on its domain to control a whole unit ball,
including bonds that cross the surface. The box field is estimated in the larger
unit before multiplying by the complementary cut-off.

## References

Core `prop:third-configuration` (i), (iv), `eq:third-objects`, `prop:second-configuration`
(iv), `eq:link-field-holder`, `lem:collar-flow`.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks CubeGrid LatticeKappa SmallFieldBlocks Transports

variable {N : ℕ} {G : GaugeGroup N} {C : CubeSystem}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

namespace LocalisedSetting.IsCollarFlow

variable [NeZero N] {S : Scales} {e e' R R' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT}
  [NeZero R'] {𝔖 : LocalisedSetting he R he' R'} {hG : G.LieInput} {ν : FlowNumbers}
  {Cfl cg t τ β s : ℝ} {Cβ : ℝ → ℝ} {U : SupportField G 𝔖.X}
  {Z : MinimiserCentre G S} {I : FlowArgument N S} {y : Form1 N S.size}
  {g : Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ} {x : Site S.size}

/-- The field of the excess, with its modulus, from `eq:link-field-holder` and the
term of the source at the centre. Used at the second link in `prop:third-configuration`. -/
theorem isUnitBoundAt_excess (h : 𝔖.IsCollarFlow hG ν Cfl cg Cβ U Z t τ I y g)
    (hδ : 0 ≤ ν.rate) (hC : 0 ≤ Cfl) (hβ : 0 < β) (hd : β ≤ ν.βd) (hβ₁ : β ≤ 1)
    (hx : x ∈ 𝔖.Y)
    (hs : ∀ z ∈ 𝔖.Y, d1 z x ≤ S.L ^ 𝔖.D.toDomSeq.sc x →
      𝔖.linkSource ν.rate β (U.extend 1).toConfig I.move I.exponent z ≤ s)
    (hsmall : (1 + Cfl + Cβ β) * s ≤ 1 / 2560) :
    IsUnitBoundAt S (U.extend 1).toConfig (movedForm (S.spacing 0) y (-I.move))
      (𝔖.D.toDomSeq.sc x) (S.L ^ 𝔖.D.toDomSeq.sc x) β x
      (10 * ((1 + Cfl + Cβ β) * s)) (95 * ((1 + Cfl + Cβ β) * s)) := by
  have hU := (U.extend 1).isGField_toConfig
  have ha := (unitNorm_add_unitHolder_le_linkSource hx).trans (hs x hx (by simp [d1_self]))
  have hy := h.unitNorm_add_unitHolder_le hδ hC hβ hd hx hs
  have bound {A : Form1 N S.size} {m : ℝ}
      (hA : unitNorm (U.extend 1).toConfig A (𝔖.D.spacingAt x) x +
        𝔖.unitHolder β (U.extend 1).toConfig A x ≤ m) :=
    isUnitBoundAt_of_unitHolder_le hU hβ.le hx
      ((le_add_of_nonneg_right unitHolder_nonneg).trans hA)
      ((le_add_of_nonneg_left (unitNorm_nonneg (𝔖.D.spacingAt_pos x).le)).trans hA)
  exact ((bound hy).movedForm hU le_rfl hβ₁ (bound ha).neg (by linarith)).mono
    (by linarith) (by linarith)

end LocalisedSetting.IsCollarFlow

namespace ThirdSurfaceFields

variable {F : ThirdSurfaceFields N C} {U : Config N C.size} {d₂ : Form1 N C.size}
  {β β' q s : ℝ} {h n : ℕ} {x : Site C.size}

/-- `𝔞₂` from the excess and the form `𝔞` of `prop:second-configuration` (iv), with
the gain `a_h / a_n` also on the modulus. The size `s` includes the flow constants. -/
theorem isUnitBoundAt_secondField (hU : IsGField G U) (hv : ∀ z, F.v z ∈ G.carrier)
    (hθ : IsUnitCutoff C.toScales h 1 F.θ) (hhn : h ≤ n)
    (hβ₀ : 0 ≤ β) (hβ : β ≤ β') (hβ₁ : β ≤ 1)
    (ha : IsUnitBoundAt C.toScales (U.gauge F.v) F.a n (C.L ^ h) β' x q q)
    (hd : IsUnitBoundAt C.toScales U d₂ h (C.L ^ h) β x (10 * s) (95 * s))
    (hs : s + C.spacing h / C.spacing n * q ≤ 1 / 5120) :
    IsUnitBoundAt C.toScales (U.gauge F.v) (F.secondField d₂) h (C.L ^ h) β x
      (20 * (s + C.spacing h / C.spacing n * q)) (2050 * (s + C.spacing h / C.spacing n * q)) := by
  have hV := Config.gauge_mem hU hv
  have hq := ha.nonneg
  have hr := (div_pos (C.spacing_pos h) (C.spacing_pos n)).le
  have hq' := mul_nonneg hr hq
  have hc := ha.scaleForm hV hθ.one_sub hhn le_rfl hβ₀ hβ hβ₁ hq
  simp only [Complex.ofReal_sub, Complex.ofReal_one] at hc
  have hD := (IsUnitBoundAt.gauge_iff hv).2 hd
  exact (hD.movedForm hV le_rfl hβ₁ hc (by linarith)).mono (by linarith) (by linarith)

end ThirdSurfaceFields

variable {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
  {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {Y : Finset (C.pi n ℓ.ord_le).Idx}
  {D : ThirdPairData N C.toScales} {cr : Config N C.size} {H₁ H₂ : Form1 N C.size}
  {β e : ℝ} {x : Site C.size}

local notation "hₛ" => OperationParams.oldOrder (ROperationParams.toOperationParams P) n
local notation "K₂" => Label.thirdSurface ℓ P 𝒳 Y
local notation "hole" => Label.chainNbhd ℓ (ROperationParams.toOperationParams P) 𝒳 2

namespace Label.AreSmallOld

variable {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳} {hL : 28 ≤ C.L}
  {𝔫 : StageNumbers C G} {Y₂ : Finset (C.pi n ℓ.ord_le).Idx}
  {U : GField G C.size} {v g : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
  {θ : Site C.size → ℝ} {A y₃ S₀ y₂ : Form1 N C.size}
  {h₀ : Finset (C.pi n ℓ.ord_le).Idx → GaugeTransform G.carrier (C.cellNum n)}
  {q tΛ β' sh Cfl cg t τ : ℝ} {Cβ : ℝ → ℝ} {ν : FlowNumbers} {hG : G.LieInput}
  {Z : MinimiserCentre G C.toScales} {I : FlowArgument N C.toScales}

local notation "mc" => CubeTestParams.eMc
  (BoundaryParams.toCubeTestParams (StageNumbers.toBoundaryParams 𝔫))
local notation "r₉" => 9 * C.L ^ mc * C.L ^ hₛ
local notation "𝔖₁" => thirdSetting h𝒳 (StageNumbers.toBoundaryParams 𝔫) hL
  (CubeGrid.unionSites (C.pi n ℓ.ord_le) Y)
local notation "𝔖₂" => secondSetting h𝒳 (StageNumbers.toBoundaryParams 𝔫) hL
  (CubeGrid.unionSites (C.pi n ℓ.ord_le) Y₂)
local notation "U₂" => SupportField.restrict (LocalisedSetting.X 𝔖₂) U
local notation "d₂" => movedForm (C.spacing 0) y₂ (-(FlowArgument.move I))
local notation "a₂" => secondForm ℓ P 𝒳 Y₂ v y₃ S₀ A
local notation "F₁" => ThirdPairData.surfaceFields D H₁ H₂ a₂ θ v
local notation "s₂" => (1 + Cfl + Cβ β) * sh
local notation "q₂" => C.spacing hₛ / C.spacing n * (1200 * (q + tΛ))

/-- All bonds read by the surface estimate have both ends in `K₂`, including
the translated bonds of the first differences (Core `eq:third-objects`). -/
theorem thirdSurface_stencil (hY : Cubes.IsUnionOfComponents 𝒳 Y)
    (hx : x ∈ (𝔖₁).Y) (hxW : x ∈ siteNbhd hole r₉) :
    x ∈ K₂ ∧ ∀ μ z, dinf x z ≤ C.L ^ hₛ + 1 → (μ, z) ∈ bondsIn K₂ := by
  have hMc : 28 ≤ C.L ^ mc := hL.trans (Nat.le_self_pow (Nat.one_le_iff_ne_zero.1 𝔫.one_le_eMc) _)
  obtain ⟨hu, hm, hσ⟩ := thirdPair_numbers (C := C) n P (by omega)
    ((show 14 ≤ 28 by norm_num).trans hMc) 𝔫.toBoundaryParams.eMc_add_two_le
  have hr : r₉ + (C.L ^ hₛ + 2) ≤ chainWidth C n P.toOperationParams / 4 := by
    rw [mul_assoc]; omega
  obtain ⟨hxY, hn⟩ := mem_sdiff.1 hx
  have hxK : x ∈ K₂ := mem_inter.2 ⟨hxY, mem_inter.2
    ⟨siteNbhd_mono Subset.rfl (by omega) hxW, mem_siteNbhd.2 ⟨x, mem_compl.2 hn, by simp⟩⟩⟩
  have key (z) (hz : dinf x z ≤ C.L ^ hₛ + 2) :=
    mem_thirdSurface_of_dinf_le h𝒳 hY hxK hn hxW hz hr
  exact ⟨hxK, fun μ z hz ↦ mem_bondsIn.2 ⟨key z (by omega),
    key (z + unit _ μ) ((dinf_triangle _ z _).trans (by have := dinf_self_add_unit z μ; omega))⟩⟩

/-- The identity-gauge estimate for `T₁` transferred to the box gauge `U^v` in
`eq:third-objects`. The box is only read within a unit and its stencil. -/
theorem isUnitBoundAt_field_gauge [NeZero N] {a : Form1 N C.size} {X : Finset (C.pi n ℓ.ord_le).Idx}
    (h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳) (hY : Cubes.IsUnionOfComponents 𝒳 Y)
    (hI : ℓ.IsThirdPairInside P 𝒳 Y G β e cr H₁ H₂ D)
    (hF : IsBoxFrame C.toScales G n β' tΛ (ℓ.treatedBox P.toOperationParams X) U.toConfig v A)
    (hin : ∀ p, d1 x p ≤ C.L ^ hₛ → IsInnerSite (ℓ.treatedBox P.toOperationParams X) p)
    (hL : 4 ≤ C.L) (hβ₀ : 0 ≤ β) (hβ : β ≤ β') (hβ₁ : β ≤ 1) (hx : x ∈ K₂)
    (he : e ≤ 1 / 131072) (ht : 0 ≤ tΛ) (ht' : tΛ ≤ 1 / 32) :
    IsUnitBoundAt C.toScales (U.toConfig.gauge v) (D.surfaceFields H₁ H₂ a θ v).field
      hₛ (C.L ^ hₛ) β x (1024 * e) (6024 * e) := by
  have hf := hI.isUnitBoundAt_field h𝒳 hY a θ v hL hβ₁ he hx
  have ha := (hF.of_le_unit (P.oldOrder_le n) hβ₀ hβ ht).isUnitBoundAt_form_one hin
  have hs := (mul_le_of_le_one_left ht ((div_le_one (C.spacing_pos n)).2
    (C.spacing_monotone (P.oldOrder_le n)))).trans ht'
  refine ((hf.expMul (IsGField.one (G := G)) le_rfl hβ₁ hs ha.unitNorm_le).congr_config
    (U' := U.toConfig.gauge v) hin ?_).mono (by linarith) (by linarith)
  intro b hb
  rw [expMul, hF.gauge_eq b hb, Pi.one_apply, Pi.one_apply, mul_one]

variable [NeZero N]

/-- The excess on the second link, estimated using only the sources in `Y₁ ∖ 𝒲₂`
within `10 M_c a_h`. The unit ball centred at `x` stays inside the same component. -/
theorem isUnitBoundAt_second_excess (hY : Cubes.IsUnionOfComponents 𝒳 Y) (hsub : Y ⊆ Y₂)
    (hfl : (𝔖₂).IsCollarFlow hG ν Cfl cg Cβ U₂ Z t τ I y₂ g)
    (hδ : 0 ≤ ν.rate) (hC : 0 ≤ Cfl) (hβ₀ : 0 < β) (hβ : β ≤ ν.βd) (hβ₁ : β ≤ 1)
    (hx : x ∈ (𝔖₁).Y) (hxW : x ∈ siteNbhd hole r₉)
    (hsh : ∀ z ∈ (𝔖₁).Y, z ∈ siteNbhd hole (10 * C.L ^ mc * C.L ^ hₛ) →
      (𝔖₂).linkSource ν.rate β ((U₂).extend 1).toConfig I.move I.exponent z ≤ sh)
    (hs : s₂ ≤ 1 / 2560) :
    IsUnitBoundAt C.toScales U.toConfig d₂ hₛ (C.L ^ hₛ) β x (10 * s₂) (95 * s₂) := by
  obtain ⟨hxK, hk⟩ := thirdSurface_stencil hY hx hxW
  obtain ⟨hxY, hn⟩ := mem_sdiff.1 hx
  have hx₂ : x ∈ (𝔖₂).Y := mem_sdiff.2 ⟨unionSites_mono hsub hxY, hn⟩
  have hsc : (𝔖₂).D.toDomSeq.sc x = hₛ := h𝒳.sc_chainOldSeq_eq hL
    (mem_inter.1 (mem_inter.1 (thirdBoxInner_subset_thirdBox
      (thirdSurface_subset_thirdBoxInner h𝒳 hY hxK))).1).2
    (disjoint_left.1 h𝒳.disjoint_thirdSurface_chainNbhd_one hxK)
  have hin (p) (hp : d1 x p ≤ C.L ^ hₛ) : IsInnerSite K₂ p := by
    have hp' := (dinf_le_d1 x p).trans hp
    exact fun μ ↦ ⟨hk μ p (by omega), fun ν ↦ hk μ _
      ((dinf_triangle _ p _).trans (Nat.add_le_add hp' (dinf_self_add_unit _ _)))⟩
  have hm (z) (hz : z ∈ (𝔖₂).Y) (hd : d1 z x ≤ C.L ^ (𝔖₂).D.toDomSeq.sc x) :
      (𝔖₂).linkSource ν.rate β ((U₂).extend 1).toConfig I.move I.exponent z ≤ sh := by
    rw [hsc, d1_comm] at hd
    have hzK := (mem_bondsIn.1 (hin z hd 0).1).1
    refine hsh z (mem_sdiff.2 ⟨(mem_inter.1 hzK).1, (mem_sdiff.1 hz).2⟩)
      (mem_siteNbhd_of_dinf_le hxW ((dinf_le_d1 _ _).trans hd) ?_)
    have := Nat.le_mul_of_pos_left (C.L ^ hₛ) (pow_pos C.L_pos mc)
    rw [mul_assoc, mul_assoc]; omega
  have h := hfl.isUnitBoundAt_excess hδ hC hβ₀ hβ hβ₁ hx₂ hm hs
  rw [hsc] at h
  refine h.congr_config hin ((SupportField.eqOnBondsIn_toConfig_extend_restrict
    (𝔖₂).X U 1).mono ?_)
  exact inter_subset_left.trans ((unionSites_mono hsub).trans
    ((C.pi n ℓ.ord_le).subset_enlargeSites 1 _))

variable {χ : Finset (C.pi n ℓ.ord_le).Idx → Site C.size → ℝ}
  {aX : Finset (C.pi n ℓ.ord_le).Idx → Form1 N C.size}

local notation "inner₁" => thirdInner (ℓ := ℓ) (P := P) (𝒳 := 𝒳) 𝔫 F₁ K₂ d₂ χ aX

/-- Both input bounds for the cut-off product of `eq:third-objects` in the box frame.
The first link and its base have common bound `q` in the unit `a_n`. The competing
size `s₂` comes from the sources of the second link in `Y₁` only. -/
theorem surface_product_bounds
    (hY : Cubes.IsUnionOfComponents 𝒳 Y) (hsub : Y ⊆ Y₂)
    (hI : ℓ.IsThirdPairInside P 𝒳 Y G β e cr H₁ H₂ D)
    (hF : ℓ.IsSecondBoxes P 𝒳 Y₂ β' tΛ U.toConfig h₀ v A)
    (hθ : IsHoleCutoff C.toScales mc hₛ hole θ)
    (hfl : (𝔖₂).IsCollarFlow hG ν Cfl cg Cβ U₂ Z t τ I y₂ g)
    (hδ : 0 ≤ ν.rate) (hC : 0 ≤ Cfl) (hβ₀ : 0 < β) (hd : β ≤ ν.βd)
    (hβ : β ≤ β') (hβ₁ : β' ≤ 1)
    (hx : x ∈ (𝔖₁).Y) (hxW : x ∈ siteNbhd hole r₉)
    (hy : IsUnitBoundAt C.toScales U.toConfig y₃ n (C.L ^ hₛ) β' x q q)
    (hB : IsUnitBoundAt C.toScales U.toConfig S₀ n (C.L ^ hₛ) β' x q q)
    (hsh : ∀ z ∈ (𝔖₁).Y, z ∈ siteNbhd hole (10 * C.L ^ mc * C.L ^ hₛ) →
      (𝔖₂).linkSource ν.rate β ((U₂).extend 1).toConfig I.move I.exponent z ≤ sh)
    (ht : 0 ≤ tΛ) (hq : q + tΛ ≤ 1 / 2048) (he : e ≤ 1 / 131072)
    (hs : s₂ + q₂ ≤ 1 / 5120) :
    IsUnitBoundAt C.toScales (U.toConfig.gauge v) (F₁).field hₛ (C.L ^ hₛ) β x
      (1024 * e) (6024 * e) ∧
    IsUnitBoundAt C.toScales (U.toConfig.gauge v) ((F₁).secondField d₂) hₛ (C.L ^ hₛ) β x
      (20 * (s₂ + q₂)) (2050 * (s₂ + q₂)) := by
  have hxK := (thirdSurface_stencil hY hx hxW).1
  obtain ⟨X, hX, hXY, hbox⟩ := h𝒳.exists_forall_mem_treatedBox hY hxK
  have hΛ := hF.isBoxFrame X hX (hXY.trans hsub)
  have hMc : 28 ≤ C.L ^ mc := hL.trans (Nat.le_self_pow (Nat.one_le_iff_ne_zero.1 𝔫.one_le_eMc) _)
  obtain ⟨hu, hm, hσ⟩ := thirdPair_numbers (C := C) n P (by omega)
    ((show 14 ≤ 28 by norm_num).trans hMc) 𝔫.toBoundaryParams.eMc_add_two_le
  have hin (p) (hp : d1 x p ≤ C.L ^ hₛ) : IsInnerSite (ℓ.treatedBox P.toOperationParams X) p :=
    isInnerSite_of_forall_dinf_le (fun z hz ↦ hbox z (by omega)) ((dinf_le_d1 x p).trans hp)
  have hq₀ := hy.nonneg
  refine ⟨isUnitBoundAt_field_gauge h𝒳 hY hI hΛ hin (by omega) hβ₀.le hβ (hβ.trans hβ₁)
    hxK he ht (by linarith), ?_⟩
  have hU := U.isGField_toConfig
  have ha := hΛ.isUnitBoundAt_frameForm hU hF.gauge_mem
    (Nat.pow_le_pow_right C.L_pos (P.oldOrder_le n)) hβ₁ hin hy hB hq
  have ha' : IsUnitBoundAt C.toScales (U.toConfig.gauge v) a₂ n (C.L ^ hₛ) β' x
      (1200 * (q + tΛ)) (1200 * (q + tΛ)) := by
    refine (ha.congr_form ?_).mono (by linarith) le_rfl
    intro p hp μ
    exact ⟨(secondForm_of_mem hX (hXY.trans hsub) (mem_bondsIn.1 (hin p hp μ).1).1).symm,
      fun ν ↦ (secondForm_of_mem hX (hXY.trans hsub)
        (mem_bondsIn.1 ((hin p hp μ).2 ν)).1).symm⟩
  have hq₂ := mul_nonneg (div_pos (C.spacing_pos hₛ) (C.spacing_pos n)).le ha'.nonneg
  have hD := isUnitBoundAt_second_excess hY hsub hfl hδ hC hβ₀ hd (hβ.trans hβ₁)
    hx hxW hsh (by linarith)
  exact ThirdSurfaceFields.isUnitBoundAt_secondField (F := F₁) hU hF.gauge_mem
    hθ.isUnitCutoff (P.oldOrder_le n) hβ₀.le hβ (hβ.trans hβ₁) ha' hD hs

/-- The surface part of `prop:third-configuration` (i). The bound holds out to
`9 M_c a_h`, hence on the requested eight-unit neighbourhood. Here `r` stands
for `ς a_h/a_n + s_h + ω_h + δ'_n` and `K` compares the three input sizes to it.
No modulus is required of any stage field. -/
theorem thirdInner_surface_le {K r : ℝ}
    (hY : Cubes.IsUnionOfComponents 𝒳 Y) (hsub : Y ⊆ Y₂)
    (hI : ℓ.IsThirdPairInside P 𝒳 Y G β e cr H₁ H₂ D)
    (hF : ℓ.IsSecondBoxes P 𝒳 Y₂ β' tΛ U.toConfig h₀ v A)
    (hθ : IsHoleCutoff C.toScales mc hₛ hole θ)
    (hfl : (𝔖₂).IsCollarFlow hG ν Cfl cg Cβ U₂ Z t τ I y₂ g)
    (hδ : 0 ≤ ν.rate) (hC : 0 ≤ Cfl) (hβ₀ : 0 < β) (hd : β ≤ ν.βd)
    (hβ : β ≤ β') (hβ₁ : β' ≤ 1)
    (hx : x ∈ (𝔖₁).Y) (hxW : x ∈ siteNbhd hole r₉)
    (hy : IsUnitBoundAt C.toScales U.toConfig y₃ n (C.L ^ hₛ) β' x q q)
    (hB : IsUnitBoundAt C.toScales U.toConfig S₀ n (C.L ^ hₛ) β' x q q)
    (hsh : ∀ z ∈ (𝔖₁).Y, z ∈ siteNbhd hole (10 * C.L ^ mc * C.L ^ hₛ) →
      (𝔖₂).linkSource ν.rate β ((U₂).extend 1).toConfig I.move I.exponent z ≤ sh)
    (ht : 0 ≤ tΛ) (hq : q + tΛ ≤ 1 / 2048)
    (he : e ≤ K * r) (hs : s₂ + q₂ ≤ K * r) (hr : K * r ≤ 1 / 3100000) :
    unitNorm U.toConfig inner₁ ((𝔖₁).D.spacingAt x) x +
      (𝔖₁).unitHolder β U.toConfig inner₁ x ≤ 451800 * K * r := by
  obtain ⟨hxK, hk⟩ := thirdSurface_stencil hY hx hxW
  have hsc : (𝔖₁).D.toDomSeq.sc x = hₛ := h𝒳.sc_label_eq_oldOrder hY hxK
  obtain ⟨hT, ha⟩ := surface_product_bounds (θ := θ) hY hsub hI hF hθ hfl hδ hC hβ₀ hd hβ
    hβ₁ hx hxW hy hB hsh ht hq (by linarith) (by linarith)
  have he₀ := (hI.surface_le x hxK).nonneg
  have hm : 0 ≤ 6024 * (K * r) := by linarith
  have hT' := hT.mono (m' := 6024 * (K * r)) (M' := 6024 * (K * r)) (by linarith) (by linarith)
  have ha' := ha.mono (m' := 6024 * (K * r)) (M' := 6024 * (K * r)) (by linarith) (by linarith)
  rw [show 451800 * K * r = 75 * (6024 * (K * r)) by ring]
  exact unitNorm_add_unitHolder_thirdInner_surface_le (F := F₁) U.isGField_toConfig
    hF.gauge_mem hθ hsc hk (hβ.trans hβ₁) hm (by linarith) hT'.unitNorm_le ha'.unitNorm_le
    (hT'.unitNorm_le_and_unitHolder_le hm hsc).2 (ha'.unitNorm_le_and_unitHolder_le hm hsc).2

end Label.AreSmallOld

end CoreLean.WilsonLoop
