module

public import CoreLean.WilsonLoop.Core.ThirdLinkDataComponents
public import CoreLean.WilsonLoop.Core.ThirdPairUnitGain
public import CoreLean.WilsonLoop.Core.ChainCentreArgument
public import CoreLean.WilsonLoop.Core.ChainExcess

/-!
# The three moves at the surface of the third configuration

## Main definitions

`ThirdPairData.surfaceFields` supplies the three factors of `ThirdSurfaceFields` from
`eq:third-inside`, retaining the box field, cut-off and gauge of the second link.

## Main statements

* `Label.IsThirdPairInside.isUnitBoundAt_field` estimates the product at the identity,
  including its modulus on the entire unit ball about each site of `K₂`.
* `Label.IsThirdPairInside.isThirdPairNear_surfaceFields` gives the two configurations
  read by the third pair.

## Implementation notes

Undo the real gauges and the changes of background one at a time. The neighbourhood
needed for the two changes lies in the annulus even at the outermost sites of `K₂`.

## References

Core `prop:third-configuration` (iv), `eq:third-objects`, `prop:third-inside`,
`eq:third-inside-bounds`, `lem:product`.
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

/-- Undo a real gauged move in the background of a unit estimate. This is the change
of covariant differences used twice in `prop:third-configuration` (iv). -/
theorem IsUnitBoundAt.of_expMul_gauge [NeZero N] {S : Scales} {j r : ℕ} {β q m M : ℝ}
    {x : Site S.size} {V : Config N S.size} {A B : Form1 N S.size}
    {w : Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    (hB : IsUnitBoundAt S ((CoreLean.expMul (S.spacing 0 : ℂ) A V).gauge w) B j r β x m M)
    (hV : IsGField G V) (hw : ∀ z, w z ∈ G.carrier) (hAg : ∀ μ z, A μ z ∈ G.lie)
    (hr : r ≤ S.L ^ j) (hβ : β ≤ 1) (hA : IsUnitBoundAt S V A j r β x q q)
    (hq : q ≤ 1 / 64) :
    IsUnitBoundAt S V (AdF1 w⁻¹ B) j r β x (2 * m) (M + 2 * m) := by
  have hM : IsGField G (CoreLean.expMul (S.spacing 0 : ℂ) A V) := fun μ z ↦
    expMul_apply_mem_carrier _ (hAg μ z) (hV μ z)
  have h := (IsUnitBoundAt.gauge_iff (v := w⁻¹) fun z ↦ inv_mem (hw z)).2 hB
  rw [Config.gauge_gauge_inv] at h
  have h' := h.expMul hM hr hβ (show 2 * q ≤ 1 / 32 by linarith)
    (hA.expMul hV hr hβ (by linarith) hA.unitNorm_le).neg.unitNorm_le
  rwa [expMul_neg_expMul] at h'

/-- The inputs of `eq:third-objects` from `eq:third-inside` and the box data `𝔞, θ_∂, v`
of `prop:second-configuration` (iv). -/
def ThirdPairData.surfaceFields (D : ThirdPairData N C.toScales) (H₁ H₂ a : Form1 N C.size)
    (θ : Site C.size → ℝ) (v : Site C.size → GLN) : ThirdSurfaceFields N C where
  a := a
  θ := θ
  v := v
  H' := H₁
  H'' := H₂
  H''' := D.surfaceForm
  w' := D.innerGauge
  w'' := D.realGauge
  w''' := D.surfaceGauge

variable {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
  {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {Y : Finset (C.pi n ℓ.ord_le).Idx}
  {D : ThirdPairData N C.toScales} {cr : Config N C.size} {H₁ H₂ : Form1 N C.size}
  {β e : ℝ} {x : Site C.size}

local notation "hₛ" => OperationParams.oldOrder (ROperationParams.toOperationParams P) n
local notation "K₂" => Label.thirdSurface ℓ P 𝒳 Y
local notation "hole" => Label.chainNbhd ℓ (ROperationParams.toOperationParams P) 𝒳 2

namespace Label

/-- The whole stencil of a unit ball centred on `K₂` lies in the annulus of
`eq:third-inside`. -/
theorem AreSmallOld.isInnerSite_third_annulus (h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳)
    (hY : Cubes.IsUnionOfComponents 𝒳 Y) (hL : 4 ≤ C.L) (hx : x ∈ K₂)
    {p : Site C.size} (hp : d1 x p ≤ C.L ^ hₛ) :
    IsInnerSite (ℓ.thirdBox P 𝒳 Y \ ℓ.chainNbhd P.toOperationParams 𝒳 1) p := by
  have hu := pow_pos C.L_pos hₛ
  have hσ : 4 * C.L ^ hₛ ≤ chainWidth C n P.toOperationParams := by
    rw [mul_comm]
    refine (Nat.mul_le_mul_left _ hL).trans ?_
    rw [← pow_succ]
    exact Nat.le_mul_of_pos_left _ (Nat.mul_pos (pow_pos C.L_pos _) (pow_pos C.L_pos _))
  refine isInnerSite_of_forall_dinf_le (fun z hz ↦ ?_) ((dinf_le_d1 x p).trans hp)
  obtain ⟨hxY, hxS⟩ := mem_inter.1 hx
  have hbox := h𝒳.mem_thirdBox_of_dinf_le hY hxY (mem_inter.1 hxS).1
    (z := z) (by omega)
  have hc : z ∈ ℓ.chainCollar P.toOperationParams 𝒳 := by
    by_contra hn
    have := h𝒳.chainWidth_lt_dinf_add hxS hn
    omega
  have hn := (mem_chainCollar.1 hc).2
  exact mem_sdiff.2 ⟨mem_inter.2 ⟨hbox, h𝒳.mem_supportPlus_of_mem_thirdBoxRegion hbox hn⟩, hn⟩

namespace IsThirdPairInside

variable (hI : ℓ.IsThirdPairInside P 𝒳 Y G β e cr H₁ H₂ D)
  (h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳) (hY : Cubes.IsUnionOfComponents 𝒳 Y)
  (a : Form1 N C.size) (θ : Site C.size → ℝ) (v : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ)

local notation "F₁" => ThirdPairData.surfaceFields D H₁ H₂ a θ v
include hI h𝒳 hY

/-- The first two lines of `eq:third-inside-bounds` in the annulus, with the last
two identities substituted in the background fields. -/
private theorem bounds_on_annulus (hL : 4 ≤ C.L) (hx : x ∈ K₂) :
    IsUnitBoundAt C.toScales
      ((expMul (C.spacing 0 : ℂ) H₂
        ((expMul (C.spacing 0 : ℂ) D.surfaceForm 1).gauge D.surfaceGauge)).gauge D.realGauge)
      H₁ hₛ (C.L ^ hₛ) β x e e ∧
    IsUnitBoundAt C.toScales ((expMul (C.spacing 0 : ℂ) D.surfaceForm 1).gauge D.surfaceGauge)
      H₂ hₛ (C.L ^ hₛ) β x e e := by
  have hxi := thirdSurface_subset_thirdBoxInner h𝒳 hY hx
  have h₁ := hI.inner_le x hxi
  have h₂ := hI.real_le x hxi
  rw [h𝒳.sc_label_eq_oldOrder hY hx, oldLayerDecay_eq_one (by omega), one_mul] at h₁ h₂
  have hi := fun p hp ↦ h𝒳.isInnerSite_third_annulus hY hL hx (p := p) hp
  refine ⟨h₁.congr_config hi ?_, h₂.congr_config hi hI.half_eq⟩
  intro b hb
  rw [hI.real_eq b (bondsIn_mono sdiff_subset hb), Config.gauge, Config.gauge,
    expMul, expMul, hI.half_eq b hb]

/-- The field `T₁` in the identity gauge, including the modulus in the proof of
`prop:third-configuration` (iv). The common input bound is that of `IsThirdPairInside`. -/
theorem isUnitBoundAt_field [NeZero N] (hL : 4 ≤ C.L) (hβ : β ≤ 1) (he : e ≤ 1 / 131072)
    (hx : x ∈ K₂) :
    IsUnitBoundAt C.toScales 1 (F₁).field hₛ (C.L ^ hₛ) β x (512 * e) (5000 * e) := by
  obtain ⟨h₁, h₂⟩ := hI.bounds_on_annulus h𝒳 hY hL hx
  have h₃ := hI.surface_le x hx
  have he₀ := h₃.nonneg
  have hV : IsGField G ((expMul (C.spacing 0 : ℂ) D.surfaceForm 1).gauge D.surfaceGauge) :=
    Config.gauge_mem (fun μ z ↦ expMul_apply_mem_carrier _ (hI.surface_mem μ z)
      (G.carrier.one_mem)) hI.surfaceGauge_mem
  have hA := h₁.of_expMul_gauge hV hI.realGauge_mem hI.real_mem le_rfl hβ h₂ (by linarith)
  have hB := hA.of_expMul_gauge IsGField.one hI.surfaceGauge_mem hI.surface_mem le_rfl hβ h₃
    (by linarith)
  have hC := isUnitBoundAt_twiceMovedForm IsGField.one hI.surfaceGauge_mem hI.surface_mem
    le_rfl hβ h₂ h₃ (by linarith)
  have hAd : AdF1 D.surfaceGauge⁻¹ (AdF1 D.realGauge⁻¹ H₁) =
      AdF1 (D.realGauge * D.surfaceGauge)⁻¹ H₁ := by
    funext μ z
    simp only [AdF1, Pi.inv_apply, Pi.mul_apply, mul_inv_rev, Ad_mul]
  rw [hAd] at hB
  exact (hB.movedForm (IsGField.one (G := G)) le_rfl hβ hC (by linarith)).mono
    (by linarith) (by linarith)

/-- The three input fields at a bond starting on `K₂`, in the lattice unit. -/
private theorem surface_sizes (hx : x ∈ K₂) (μ : Fin 4) :
    C.spacing 0 * ‖H₁ μ x‖ ≤ e ∧ C.spacing 0 * ‖H₂ μ x‖ ≤ e ∧
      C.spacing 0 * ‖D.surfaceForm μ x‖ ≤ e := by
  have hxi := thirdSurface_subset_thirdBoxInner h𝒳 hY hx
  have h₁ := hI.inner_le x hxi
  have h₂ := hI.real_le x hxi
  rw [h𝒳.sc_label_eq_oldOrder hY hx, oldLayerDecay_eq_one (by omega), one_mul] at h₁ h₂
  have hs {U : Config N C.size} {A : Form1 N C.size}
      (h : IsUnitBoundAt C.toScales U A hₛ (C.L ^ hₛ) β x e e) :
      C.spacing 0 * ‖A μ x‖ ≤ e :=
    (mul_le_mul_of_nonneg_right (C.spacing_monotone (Nat.zero_le hₛ)) (norm_nonneg _)).trans
      ((mul_norm_le_unitNorm (C.spacing_pos _).le μ).trans (h.unitNorm_le x (by simp [d1_self])))
  exact ⟨hs h₁, hs h₂, hs (hI.surface_le x hx)⟩

/-- The product is a Lie algebra logarithm on every bond of `K₂` and its exponential,
transformed by `κ₁`, is exactly `c₁` (Core `prop:third-configuration` (iv)). -/
theorem field_mem_and_third_eq (hG : G.LieInput) (he : e ≤ 1 / 256)
    {b : Fin 4 × Site C.size} (hb : b ∈ bondsIn K₂) :
    (F₁).field b.1 b.2 ∈ G.lieC ∧ D.third b.1 b.2 =
      ((expMul (C.spacing 0 : ℂ) (F₁).field 1).gauge (F₁).gauge) b.1 b.2 := by
  have hb' := bondsIn_mono
    ((thirdSurface_subset_thirdBoxInner h𝒳 hY).trans thirdBoxInner_subset_thirdBox) hb
  obtain ⟨h₁, h₂, h₃⟩ := hI.surface_sizes h𝒳 hY (mem_bondsIn.1 hb).1 b.1
  have hw (z) : (D.realGauge * D.surfaceGauge) z ∈ G.carrier :=
    mul_mem (hI.realGauge_mem z) (hI.surfaceGauge_mem z)
  have h₂' : C.spacing 0 * ‖AdF1 D.surfaceGauge⁻¹ H₂ b.1 b.2‖ ≤ e := by
    rwa [AdF1, Pi.inv_apply, G.opNorm_Ad (inv_mem (hI.surfaceGauge_mem _))]
  have h₁' : C.spacing 0 * ‖AdF1 (D.realGauge * D.surfaceGauge)⁻¹ H₁ b.1 b.2‖ ≤ e := by
    rwa [AdF1, Pi.inv_apply, G.opNorm_Ad (inv_mem (hw _))]
  have h₂₃ : C.spacing 0 *
      ‖movedForm (C.spacing 0) (AdF1 D.surfaceGauge⁻¹ H₂) D.surfaceForm b.1 b.2‖ < 1 / 4 :=
    (mul_norm_movedForm_le (S := C.toScales) le_rfl h₂' h₃ (by linarith)
      (by linarith)).trans_lt (by linarith)
  have hs : e < 1 / 4 := by linarith
  refine ⟨twiceMovedForm_mem_lieC hG hw (hI.inner_mem b hb')
    (twiceMovedForm_mem_lieC hG hI.surfaceGauge_mem
      (GaugeGroup.lie_subset_lieC (hI.real_mem _ _))
      (GaugeGroup.lie_subset_lieC (hI.surface_mem _ _)) (h₂.trans_lt hs) (h₃.trans_lt hs))
    (h₁.trans_lt hs) h₂₃, ?_⟩
  rw [hI.third_eq b hb', Config.gauge, expMul, hI.real_eq b hb', Config.gauge, expMul,
    hI.half_eq_of_thirdSurface h𝒳 hY b hb, Config.gauge, expMul, Config.gauge, expMul]
  have heq := expU_movedForm (h₁'.trans_lt hs) h₂₃
  rw [expU_movedForm (h₂'.trans_lt hs) (h₃.trans_lt hs)] at heq
  change expU ((Complex.I * (C.spacing 0 : ℂ)) • (F₁).field b.1 b.2) = _ at heq
  rw [heq]
  simp only [ThirdSurfaceFields.gauge, ThirdPairData.surfaceFields, Pi.one_apply,
    Pi.mul_apply, Pi.inv_apply, AdF1, ← Ad_smul, ← expU_conj]
  group

/-- The input `IsThirdPairNear` for `prop:third-pair` follows from the three identities,
without assuming the first relation of `prop:third-configuration` (iv). -/
theorem isThirdPairNear_surfaceFields (hG : G.LieInput) (he : e ≤ 1 / 256) :
    ℓ.IsThirdPairNear P 𝒳 Y (F₁).field D :=
  hI.isThirdPairNear h𝒳 hY fun _ hb ↦ (hI.field_mem_and_third_eq h𝒳 hY a θ v hG he hb).2

/-- The product gauge of `prop:third-configuration` (iv) on `K₂`. -/
theorem nearGauge_mem_and_bound (hGc : G.carrier ≤ G.complexified) (he : e ≤ 1)
    (hx : x ∈ K₂) :
    D.nearGauge x ∈ G.complexified ∧ ‖(D.nearGauge x : Mat) - 1‖ ≤ 7 * e := by
  have hxi := thirdSurface_subset_thirdBoxInner h𝒳 hY hx
  have h₁ := hI.innerGauge_le x hxi
  have h₂ := hI.realGauge_le x hxi
  rw [h𝒳.sc_label_eq_oldOrder hY hx, oldLayerDecay_eq_one (by omega), one_mul] at h₁ h₂
  refine ⟨mul_mem (mul_mem (hI.innerGauge_mem x (thirdBoxInner_subset_thirdBox hxi))
    (hGc (hI.realGauge_mem x))) (hGc (hI.surfaceGauge_mem x)), ?_⟩
  have he₀ := (norm_nonneg _).trans h₁
  refine (norm_mul_mul_sub_one_le h₁ h₂ (hI.surfaceGauge_le x hx)).trans ?_
  have hs : e * e ≤ e := mul_le_of_le_one_right he₀ he
  linarith [mul_le_of_le_one_right (mul_nonneg he₀ he₀) he]

/-- The joint bound of (iv) at each site of `K₂`, with `C₃₁ = 519 K` if the common
bound in `eq:third-inside-bounds` is at most `K (ς a_h/a_n + ω_h + δ'_n)`. -/
theorem field_gauge_le [NeZero N] {K ς ω δ : ℝ}
    (hGc : G.carrier ≤ G.complexified) (hL : 4 ≤ C.L) (hβ : β ≤ 1)
    (he : e ≤ 1 / 131072)
    (hK : e ≤ K * (ς * C.spacing hₛ / C.spacing n + ω + δ)) (hx : x ∈ K₂) :
    unitNorm 1 (F₁).field (C.spacing hₛ) x + ‖((F₁).gauge x : Mat) - 1‖ ≤
      519 * K * (ς * C.spacing hₛ / C.spacing n + ω + δ) := by
  have ht := (hI.isUnitBoundAt_field h𝒳 hY a θ v hL hβ he hx).unitNorm_le x (by simp [d1_self])
  have hg := (hI.nearGauge_mem_and_bound h𝒳 hY hGc (by linarith) hx).2
  change ‖((F₁).gauge x : Mat) - 1‖ ≤ _ at hg
  linarith

end IsThirdPairInside

namespace AreSmallOld

variable {𝔫 : StageNumbers C G} {F : ThirdSurfaceFields N C} {d₂ : Form1 N C.size}
  {χ : Finset (C.pi n ℓ.ord_le).Idx → Site C.size → ℝ}
  {aX : Finset (C.pi n ℓ.ord_le).Idx → Form1 N C.size}
  {W₂ W₃ : Config N C.size} {μ : Fin 4}

local notation "mc" => CubeTestParams.eMc
  (BoundaryParams.toCubeTestParams (StageNumbers.toBoundaryParams 𝔫))
local notation "inner₁" => thirdInner (ℓ := ℓ) (P := P) (𝒳 := 𝒳) 𝔫 F K₂ d₂ χ aX

/-- The cancellation in `eq:third-objects` on a bond of `K₂` starting within
`6 M_c a_h` of the hole. Here `W₂` is the second excess applied to the cut-off
configuration of `prop:second-configuration` (iv). -/
theorem gauge_expMul_thirdInner (hθ : IsHoleCutoff C.toScales mc hₛ hole F.θ)
    (hb : (μ, x) ∈ bondsIn K₂) (hx : x ∈ siteNbhd hole (6 * C.L ^ mc * C.L ^ hₛ))
    (hv : F.v x ∈ G.carrier)
    (hW : W₂ μ x = expMul (C.spacing 0 : ℂ) d₂
      (expMul (C.spacing 0 : ℂ) (innerForm F.θ F.v F.a) W₃) μ x)
    (h₃ : W₃.gauge F.v μ x = expU ((Complex.I * (C.spacing 0 : ℂ)) • F.a μ x))
    (hd : C.spacing 0 * ‖d₂ μ x‖ ≤ 1 / 256)
    (hT : C.spacing 0 * ‖F.field μ x‖ < 1 / 4) :
    (expMul (C.spacing 0 : ℂ) inner₁ W₂).gauge F.v μ x =
      expMul (C.spacing 0 : ℂ) F.field 1 μ x := by
  have hcut := hθ.eq_one x hx
  have hd' : C.spacing 0 * ‖AdF1 F.v d₂ μ x‖ ≤ 1 / 256 := by
    rwa [AdF1, G.opNorm_Ad hv]
  have ha : C.spacing 0 * ‖scaleForm (fun z ↦ (1 - F.θ z : ℂ)) F.a μ x‖ ≤ 0 := by
    simp [scaleForm_apply, hcut]
  have h₂ : W₂.gauge F.v μ x = expMul (C.spacing 0 : ℂ) (F.secondField d₂) 1 μ x := by
    have heq := gauge_expMul_innerForm (θ := F.θ) h₃
    rw [Config.gauge, hW]
    change (expMul (C.spacing 0 : ℂ) d₂
        (expMul (C.spacing 0 : ℂ) (innerForm F.θ F.v F.a) W₃)).gauge F.v μ x = _
    rw [← DirectAction.expMul_gauge', expMul, heq, expMul, ThirdSurfaceFields.secondField,
      expU_movedForm (hd'.trans_lt (by norm_num)) (ha.trans_lt (by norm_num))]
    simp [scaleForm_apply, hcut]
  have hsmall : C.spacing 0 * ‖F.secondField d₂ μ x‖ < 1 / 4 :=
    (mul_norm_movedForm_le (S := C.toScales) le_rfl hd' ha le_rfl (by norm_num)).trans_lt
      (by norm_num)
  have hAd : AdF1 F.v inner₁ μ x = movedForm (C.spacing 0) F.field (-F.secondField d₂) μ x := by
    rw [AdF1, thirdInner, ite_eq_left hb, ThirdSurfaceFields.cutField]
    simp only [Pi.neg_apply, innerForm, neg_neg, hcut, Complex.ofReal_one, one_smul,
      ← Ad_mul, mul_inv_cancel, Ad_one]
  rw [← DirectAction.expMul_gauge', expMul_eq_expMul_movedForm_neg hT hsmall,
    expMul, h₂, hAd]
  rfl

local notation "r₆" => 6 * C.L ^ mc * C.L ^ hₛ
local notation "strip" => Label.chainStrip ℓ (ROperationParams.toOperationParams P) 𝒳 r₆

/-- The second identity of `prop:third-configuration` (iv) throughout the two-sided
six-unit strip. The hypothesis on `W₂` is the local factorisation by the second
excess, continued by zero on bonds touching the hole. -/
theorem gauge_expMul_thirdInner_on_strip [NeZero N]
    {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳} {hL : 28 ≤ C.L}
    {Y₂ : Finset (C.pi n ℓ.ord_le).Idx} {Y₃ : Finset (Site C.size)} {c₃ U : Config N C.size}
    {VΛ : Config N (C.cellNum n)} {V₀ : ComplexData N C.toScales}
    {a : Form1 N C.size} {θ : Site C.size → ℝ}
    {u₀ k₃ v : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ} {t δ : ℝ}
    (hY : Cubes.IsUnionOfComponents 𝒳 Y) (hsub : Y ⊆ Y₂)
    (hI : ℓ.IsThirdPairInside P 𝒳 Y G β e cr H₁ H₂ D)
    (hF : h𝒳.IsSecondFrame 𝔫.toBoundaryParams hL Y₂ Y₃ W₃ c₃ U VΛ V₀ θ u₀ k₃ v a t δ)
    (hβ : β ≤ 1) (he : e ≤ 1 / 131072)
    (hW : EqOnBondsIn ((C.pi n ℓ.ord_le).unionSites Y ∩ strip) W₂ (expMul (C.spacing 0 : ℂ) d₂
      (expMul (C.spacing 0 : ℂ) (innerForm θ v a) W₃)))
    (hd : ∀ b ∈ bondsIn ((C.pi n ℓ.ord_le).unionSites Y ∩ strip),
      C.spacing 0 * ‖d₂ b.1 b.2‖ ≤ 1 / 256) :
    EqOnBondsIn ((C.pi n ℓ.ord_le).unionSites Y ∩ strip)
      ((expMul (C.spacing 0 : ℂ) (thirdInner (ℓ := ℓ) (P := P) (𝒳 := 𝒳) 𝔫
        (D.surfaceFields H₁ H₂ a θ v) K₂ d₂ χ aX) W₂).gauge v)
      (expMul (C.spacing 0 : ℂ) (D.surfaceFields H₁ H₂ a θ v).field 1) := by
  have hσ : 64 * (C.L ^ mc * C.L ^ hₛ) ≤ chainWidth C n P.toOperationParams :=
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (show 4 ≤ C.L by omega) 3)).trans
      (pow_three_mul_le_chainWidth 𝔫.toBoundaryParams.eMc_add_two_le)
  have hr : r₆ ≤ chainWidth C n P.toOperationParams / 4 := by rw [mul_assoc]; omega
  have hK : ((C.pi n ℓ.ord_le).unionSites Y ∩ strip) ⊆ K₂ := by
    refine fun z hz ↦ mem_inter.2 ⟨(mem_inter.1 hz).1, ?_⟩
    exact inter_subset_inter (siteNbhd_mono Subset.rfl hr) (siteNbhd_mono Subset.rfl hr)
      (mem_inter.1 hz).2
  intro b hb
  have hx := (mem_bondsIn.1 hb).1
  obtain ⟨X, hX, hXY, hbox⟩ := h𝒳.exists_forall_mem_treatedBox hY (hK hx)
  have h₀ := pow_pos C.L_pos mc
  have h₁ := pow_pos C.L_pos hₛ
  have h₂ := Nat.mul_pos h₀ h₁
  have hbX : b ∈ bondsIn (ℓ.treatedBox P.toOperationParams X) :=
    mem_bondsIn.2 ⟨hbox _ (by simp), hbox _ ((dinf_self_add_unit _ _).trans (by omega))⟩
  have hT := (hI.isUnitBoundAt_field h𝒳 hY a θ v (by omega) hβ he (hK hx)).unitNorm_le
    b.2 (by simp [d1_self])
  refine gauge_expMul_thirdInner (F := D.surfaceFields H₁ H₂ a θ v) hF.isHoleCutoff
    (bondsIn_mono hK hb) (mem_inter.1 (mem_inter.1 hx).2).1
    (hF.gauge_mem hX (hXY.trans hsub) (mem_bondsIn.1 hbX).1) (hW b hb)
    ((hF.gauge_eq hX (hXY.trans hsub) b hbX).trans (moveC_one_smul_apply _ _ _ _)) (hd b hb) ?_
  exact (mul_le_mul_of_nonneg_right (C.spacing_monotone (Nat.zero_le hₛ)) (norm_nonneg _)).trans_lt
    (((mul_norm_le_unitNorm (C.spacing_pos _).le b.1).trans hT).trans_lt (by linarith))

end AreSmallOld

end Label

end CoreLean.WilsonLoop
