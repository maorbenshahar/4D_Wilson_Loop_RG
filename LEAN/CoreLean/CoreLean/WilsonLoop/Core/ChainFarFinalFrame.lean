module

public import CoreLean.WilsonLoop.Core.ChainFarFinalCut
public import CoreLean.WilsonLoop.Core.ChainFarFinalPair
public import CoreLean.WilsonLoop.Core.ChainFarFrame
public import CoreLean.WilsonLoop.Core.ComplexAxialMinimiserReal
public import CoreLean.WilsonLoop.Core.PlainChainLinks

/-!
# The comparison in the plain frame

## Main statements

* `unitHolder_backgroundForm_le` bounds the individual backgrounds by the
  radius, at every site, using the derivative estimate from the zero row.
* `chainFar_frame` gives the identities in both gauges and the two estimates
  with the same rate, gauge and constant on the third domain.

## References

Core `lem:chain-far`, `eq:chain-far`, `eq:chain-far-bound`,
`eq:background-derivative`, `eq:unit-norms`.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open ChainFar DomainSeq SequenceIndex RetainedVariational Blocks Transports
  LatticePaths LatticeKappa RetainedSmallField.SignedPerm

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput}
  {S : Scales} {e e' R R' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT} [NeZero R]
  {𝔖 : LocalisedSetting he R he' R'} {s : Source S} {Q : Numbers}
  {W : Finset (Site S.size)} {V : Data G S} {U : GField G S.size}
  {r βb β a₀ : ℝ} {Kd : BackgroundFieldNumbers}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

namespace ChainFar

/-- The bound for one background in the units of the link. The second term
pays for changing the unit at neighbouring sites (Core `eq:unit-norms`). -/
def backgroundHolder (L : ℕ) (Kd : BackgroundFieldNumbers) (γ r : ℝ) : ℝ :=
  Kd.B₆' * 3 * (linkMomentConst L γ * r) + 2 * ((L : ℝ) ^ 2 * (2 * (Kd.B₆ * r)))

local notation "𝓗" => 𝔖.D.backgroundForm hG W V U r Kd.B₆

/-- **Individual Hölder estimates** for the two backgrounds in the proof of
Core `eq:chain-far-bound`. Take the second endpoint at zero. To sum the
derivatives without decay of the input, use the whole lattice as source. -/
theorem unitHolder_backgroundForm_le {F F₀} {r₀ a₅ γ : ℝ}
    (h : 𝔖.D.IsSupportBackgroundBase hG W a₀ V U r Kd.B₆)
    (hc : IsInnerLandauChart hG a₅ 𝔖.D.toSeqDom (S.toTorus W)
      (U.toConfig.cast 𝔖.D.size_eq_N0) (V.toLayer 𝔖.D) F F₀ r₀)
    (hi : RetainedSupportedInnerBackgroundAt (S := 𝔖.D.toSeqDom) hG (S.toTorus W)
      (U.toConfig.cast 𝔖.D.size_eq_N0) (V.toLayer 𝔖.D) F F₀ r₀ Kd.δ₂ βb Kd.B₆ Kd.B₆')
    (hr : r < r₀) (hs : Kd.B₆ * r ≤ a₅)
    (hβ : 0 ≤ β) (hβb : β ≤ βb) (hβ' : β ≤ 1)
    (hL : S.L ≤ R * S.L ^ e) (hγ : 0 < γ) (hδ : γ ≤ Kd.δ₂)
    (hsep : summationR1 S.L (1 / 2) γ ≤ ((R * S.L ^ e : ℕ) : ℝ))
    {B : LBond 𝔖.D.toSeqDom → Mat} (hB : B ∈ rowPolydiscC G _ r) (x : Site S.size) :
    𝔖.unitHolder β U.toConfig (𝓗 B) x ≤ backgroundHolder S.L Kd γ r := by
  have hr' := (norm_nonneg _).trans hB.2
  have hz : 𝓗 0 = 0 := by
    rw [backgroundForm, h.isLandauFamilyOn_supportBackgroundField.map_zero hr']
    exact map_zero (Form1.castₗ 𝔖.D.size_eq_N0.symm)
  have hcut := (link_bounds_of_inner (D := 𝔖.D) (Kd := Kd) hc hi hr hs hB
    (zero_mem_rowPolydiscC hr') hβ hβb hβ' x).2
  rw [hz, sub_zero, sub_zero] at hcut
  let s := Source.ofSeq 𝔖.D Set.univ
  have hb (d) (u : ℝ) (hu : 0 ≤ u) (hf : s.Far (𝔖.D.lbondCentre d) u) :
      ‖B d‖ ≤ r * Real.exp (-γ * u) := by
    have hu' : u = 0 := le_antisymm ((hf _ (Set.mem_univ _)).trans_eq (s.self _)) hu
    simpa [hu'] using (norm_le_pi_norm B d).trans hB.2
  have h0 : s.Far x 0 := fun y _ ↦ s.nonneg x y
  have hm := linkMoment_le_of_decay hγ hδ hr' hL hsep (fun _ _ ↦ le_rfl) hb h0
  rw [mul_zero, Real.exp_zero, mul_one] at hm
  have := Kd.B₆_nonneg
  have := Kd.B₆'_nonneg
  have := linkMomentConst_nonneg S.L γ
  refine unitHolder_le_of_cutoff (G := G) (fun μ z ↦ (U μ z).property) hβ'
    (by positivity) (by positivity) ?_ (hcut.trans (mul_le_mul_of_nonneg_left hm (by positivity)))
  intro z hz
  have hsc := 𝔖.D.spacingAt_le_mul_spacingAt hL ((dinf_comm z x).trans_le
    ((dinf_le_d1 x z).trans hz))
  exact (unitNorm_le_sq_mul (𝔖.D.spacingAt_pos x).le (𝔖.D.spacingAt_pos z).le
    (by exact_mod_cast S.L_pos) hsc).trans (mul_le_mul_of_nonneg_left
      ((h.unitNorm_backgroundForm_le hB (𝔖.D.spacingAt_pos z) le_rfl).trans
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hB.2 Kd.B₆_nonneg) (by norm_num)))
      (sq_nonneg _))

/-- One constant for both estimates in Core `lem:chain-far`, after
the increase for the Hölder part of `eq:chain-far-bound`. -/
def Numbers.Kf (Q : Numbers) (L : ℕ) (B₆' : ℝ) : ℝ :=
  max (32 * Q.K₁ L) (21004000 * (Q.K₁ L +
    holderConst L (Q.rate / 16) (Q.K₁ L) (cutoffConst L B₆' Q)))

variable {a : Comparison G S} {u : ℝ} {k : Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
  {A : Form1 N S.size}
  {Uref : GField G S.size} {f H : Site S.size → ℝ}

local notation "𝓚" => 𝔖.D.backgroundForm hG W V a.base r Kd.B₆
local notation "Dc" => 𝔖.D.linkDifferenceForm a.base.toConfig a.K a.P
local notation "ω" => 𝔖.D.linkGauge a.base.toConfig a.K a.P

/-- **Hölder estimate in the plain frame**, Core `eq:chain-far-bound`. The
two individual moduli and that of the difference use the same inner chart.
Only the latter is summed with the weight from the second link. -/
theorem frame_estimate {F F₀} {r₀ a₅ : ℝ} {B P : LBond 𝔖.D.toSeqDom → Mat}
    (ha : a.Bounds 𝔖.D Q u) (hu : 2 * u ≤ 1 / 1280)
    (h : 𝔖.D.IsSupportBackgroundBase hG W a₀ V a.base r Kd.B₆)
    (hc : IsInnerLandauChart hG a₅ 𝔖.D.toSeqDom (S.toTorus W)
      (a.base.toConfig.cast 𝔖.D.size_eq_N0) (V.toLayer 𝔖.D) F F₀ r₀)
    (hi : RetainedSupportedInnerBackgroundAt (S := 𝔖.D.toSeqDom) hG (S.toTorus W)
      (a.base.toConfig.cast 𝔖.D.size_eq_N0) (V.toLayer 𝔖.D) F F₀ r₀ Kd.δ₂ βb Kd.B₆ Kd.B₆')
    (hr : r < r₀) (hs : Kd.B₆ * r ≤ a₅)
    (hB : B ∈ rowPolydiscC G _ r) (hP : P ∈ rowPolydiscC G _ r)
    (hK : a.K = 𝓚 B) (hKp : a.P = 𝓚 P) (he : a.rows 𝔖.D = B - P)
    (hβ : 0 ≤ β) (hβb : β ≤ βb) (hβ' : β ≤ 1)
    (hRM : 2 * S.L ≤ R * S.L ^ e) (hδ : Q.δ₂ = Kd.δ₂)
    (hm : backgroundHolder S.L Kd (Q.rate / 8) r ≤ 1 / 1280)
    (h₂ : Decays s (Q.rate / 8) (Q.K₂ S.L) f)
    (h₁ : IsStep Q s 𝔖.D (a.rows 𝔖.D) f (a.error 𝔖.D) H)
    {x : Site S.size} (hx : x ∈ 𝔖.Y)
    (hp : EqOnBondsIn (𝔖.D.unitCube x) ((expMul (S.spacing 0 : ℂ) A Uref.toConfig).gauge k)
      (𝔖.D.gaugedMove a.P a.base.toConfig))
    (hrot : ∀ p : Site S.size, d1 x p ≤ S.L ^ 𝔖.D.toDomSeq.sc x → AdBound (k p) 16)
    (hA : unitNorm Uref.toConfig A (𝔖.D.spacingAt x) x ≤ 1 / 160)
    (hA' : 𝔖.unitHolder β Uref.toConfig A x ≤ 1 / 160)
    {t : ℝ} (ht : 0 ≤ t) (hz : s.Far x t) :
    unitNorm Uref.toConfig (AdF1 k⁻¹ Dc) (𝔖.D.spacingAt x) x +
      𝔖.unitHolder β Uref.toConfig (AdF1 k⁻¹ Dc) x + gaugeError (ω x) ≤
      Q.Kf S.L Kd.B₆' * Real.exp (-(Q.rate / 16) * t) := by
  have hγ : 0 < Q.rate / 8 := by have := Q.rate_pos; positivity
  have hg : Q.rate / 8 ≤ Kd.δ₂ := (show Q.rate / 8 ≤ Q.rate by
    linarith only [Q.rate_pos]).trans ((min_le_left _ _).trans_eq hδ)
  have hsmall {b} (hb : b ∈ rowPolydiscC G (LBond 𝔖.D.toSeqDom) r) :
      𝔖.unitHolder β a.base.toConfig (𝓚 b) x ≤ 1 / 1280 :=
    (unitHolder_backgroundForm_le (𝔖 := 𝔖) (Kd := Kd) h hc hi hr hs hβ hβb hβ'
      h₁.size hγ hg h₁.separation hb x).trans hm
  rw [Comparison.error, he, hK, hKp] at h₁
  obtain ⟨hd, hh⟩ := last_link (𝔖 := 𝔖) (Kd := Kd) hc hi hr hs hB hP hβ hβb hβ'
    hRM hδ h₂ h₁
  rw [← hK, ← hKp] at hd hh
  exact (frame_bound (𝔖 := 𝔖) (G := G) (fun μ z ↦ (a.base μ z).property)
    (fun μ z ↦ (Uref μ z).property) hx hβ hβ' hp hrot (fun p _ ↦ ha.gaugep p)
    (ha.gauge x) hA hA' ((ha.unit x).trans hu) (hK.symm ▸ hsmall hB)
    ((ha.unitp x).trans hu) (hKp.symm ▸ hsmall hP) hd ht hz (hh x t ht hz)).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le)

end ChainFar

namespace Label

open CubeGrid Cubes

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {O : OperationParams}
  {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {Y : Finset (C.pi n ℓ.ord_le).Idx}

local notation "Y₁" => CubeGrid.unionSites (C.pi n ℓ.ord_le) Y

/-- A domain of the chain with no component has all its sites outside `𝒵`.
The union of components hypothesis is essential (Core `lem:chain-far`). -/
theorem IsConfigDomain.sdiff_treatedRegion (h : ℓ.IsConfigDomain 𝒳 Y)
    (he : ℓ.componentsIn 𝒳 Y₁ = ∅) : Y₁ \ ℓ.treatedRegion 𝒳 = Y₁ := by
  apply sdiff_eq_self_of_disjoint
  refine disjoint_left.2 fun x hx hz ↦ ?_
  obtain ⟨X, hX, hxX⟩ := mem_treatedRegion.1 hz
  have hin : X ∈ ℓ.componentsIn 𝒳 Y₁ := mem_componentsIn.2 ⟨hX, unionSites_subset_unionSites.2
    (h.subset_of_nonempty_inter.subset_of_mem_unionSites hX hxX hx)⟩
  simp [he] at hin

namespace AreSmallOld

variable [CompactSpace G.carrier] {h𝒳 : ℓ.AreSmallOld O 𝒳} {𝔟 : BoundaryParams C G}
  {hL : 28 ≤ C.L} {Wp Y₂ Y₃ W₁ : Finset (Site C.size)}
  {a₃ a₂ a₁ : Comparison G C.toScales} {H₃ H₂ H₁ : Site C.size → ℝ}
  {Z : ℓ.ChainCentre G} {A : ℓ.ChainArguments N} {Zp : PlainCentre G C.toScales}
  {u : ℝ} {V₁ : Data G C.toScales} {Ap : Form1 N C.size}
  {k : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ} {W₀ Wp₁ : Config N C.size}

local notation "D₃" => h𝒳.newSeqOn 𝔟 hL Y₃
local notation "D₂" => h𝒳.outerSeqOn 𝔟 hL Y₂
local notation "D₁" => ℓ.labelSeqOn 𝔟 Y₁
local notation "𝒵" => ℓ.treatedRegion 𝒳
local notation "𝓈" => Source.ofSeq (h𝒳.chainNewSeq hL) (↑𝒵)
local notation "c₁" => h𝒳.thirdConfig 𝔟 hL Wp Y₁ Y₂ Y₃ Z A
local notation "cp" => h𝒳.plainThird 𝔟 hL Wp Y₁ Y₂ Y₃ Zp A.config
local notation "Dc" => DomainSeq.linkDifferenceForm D₁ a₁.base.toConfig a₁.K a₁.P
local notation "ω" => DomainSeq.linkGauge D₁ a₁.base.toConfig a₁.K a₁.P
local notation "𝔖" => LocalisedSetting.ofSeqOn D₁ Finset.univ
local notation "𝓚" => DomainSeq.backgroundForm D₁ 𝔟.hG W₁ V₁ a₁.base r Kd.B₆

/-- **Core `eq:chain-far` and `eq:chain-far-bound`**, conditional on the three
steps, the common representatives and the plain frame on its reading patches.
The third domain has no component. Both estimates are at every site of the
domain, with the very same gauge and decay rate. -/
theorem chainFar_frame (hY : ℓ.IsConfigDomain 𝒳 Y) (he : ℓ.componentsIn 𝒳 Y₁ = ∅)
    (h₃ : IsStep Q 𝓈 D₃ (a₃.rows D₃) 0 (a₃.error D₃) H₃)
    (h₂ : IsStep Q 𝓈 D₂ (a₂.rows D₂) (a₃.error D₃) (a₂.error D₂) H₂)
    (h₁ : IsStep Q 𝓈 D₁ (a₁.rows D₁) (a₂.error D₂) (a₁.error D₁) H₁)
    (ha : a₁.Bounds D₁ Q u) (hu : 2 * u ≤ 1 / 1280)
    (hc : EqOnBondsIn Y₁ c₁ ((D₁).gaugedMove a₁.K a₁.base.toConfig))
    (hp : ∀ x ∈ Y₁, ∀ μ, cp μ x = (D₁).gaugedMove a₁.P a₁.base.toConfig μ x)
    (hf : IsFrame G (C.spacing 0 : ℂ) Y₁ W₀ cp Wp₁ k)
    {F F₀} {r₀ a₅ : ℝ} {B Bp : LBond (D₁).toSeqDom → Mat}
    (h : (D₁).IsSupportBackgroundBase 𝔟.hG W₁ a₀ V₁ a₁.base r Kd.B₆)
    (hchart : IsInnerLandauChart 𝔟.hG a₅ (D₁).toSeqDom (C.toTorus W₁)
      (a₁.base.toConfig.cast (D₁).size_eq_N0) (V₁.toLayer D₁) F F₀ r₀)
    (hi : RetainedSupportedInnerBackgroundAt (S := (D₁).toSeqDom) 𝔟.hG (C.toTorus W₁)
      (a₁.base.toConfig.cast (D₁).size_eq_N0) (V₁.toLayer D₁) F F₀ r₀ Kd.δ₂ βb Kd.B₆ Kd.B₆')
    (hr : r < r₀) (hs : Kd.B₆ * r ≤ a₅)
    (hB : B ∈ rowPolydiscC G _ r) (hBp : Bp ∈ rowPolydiscC G _ r)
    (hK : a₁.K = 𝓚 B) (hKp : a₁.P = 𝓚 Bp) (hrow : a₁.rows D₁ = B - Bp)
    (hβ : 0 ≤ β) (hβb : β ≤ βb) (hβ' : β ≤ 1)
    (hRM : 2 * C.L ≤ 27 * C.L ^ 𝔟.eMc) (hδ : Q.δ₂ = Kd.δ₂)
    (hm : backgroundHolder C.L Kd (Q.rate / 8) r ≤ 1 / 1280)
    (hpatch : ∀ x ∈ Y₁, EqOnBondsIn ((D₁).unitCube x)
      ((expMul (C.spacing 0 : ℂ) Ap Z.base.toConfig).gauge k)
      ((D₁).gaugedMove a₁.P a₁.base.toConfig))
    (hrot : ∀ x ∈ Y₁, ∀ p, d1 x p ≤ C.L ^ (D₁).toDomSeq.sc x → AdBound (k p) 16)
    (hA : ∀ x ∈ Y₁, unitNorm Z.base.toConfig Ap ((D₁).spacingAt x) x ≤ 1 / 160)
    (hA' : ∀ x ∈ Y₁, (𝔖).unitHolder β Z.base.toConfig Ap x ≤ 1 / 160) :
    EqOnBondsIn Y₁ c₁ ((expMul (C.spacing 0 : ℂ) Dc cp).gauge ω) ∧
    EqOnBondsIn Y₁ c₁ ((expMul (C.spacing 0 : ℂ) (AdF1 k⁻¹ Dc) Wp₁).gauge (ω * k)) ∧
    ∀ x ∈ Y₁, ∀ t, 0 ≤ t → (𝓈).Far x t →
      unitNorm cp Dc ((D₁).spacingAt x) x + gaugeError (ω x) ≤
        Q.Kf C.L Kd.B₆' * Real.exp (-(Q.rate / 16) * t) ∧
      unitNorm Z.base.toConfig (AdF1 k⁻¹ Dc) ((D₁).spacingAt x) x +
        (𝔖).unitHolder β Z.base.toConfig (AdF1 k⁻¹ Dc) x + gaugeError (ω x) ≤
        Q.Kf C.L Kd.B₆' * Real.exp (-(Q.rate / 16) * t) := by
  have hconf := chainFarConfiguration_cut («Y₁» := Y₁) (Wp := Wp) (Z := Z) (A := A) (Zp := Zp)
    (a₁ := a₁) (a₂ := a₂) (a₃ := a₃) (u := u) (H₁ := H₁) h₃ h₂
  rw [chainFarCut_of_empty he, hY.sdiff_treatedRegion he] at hconf
  obtain ⟨hcfg, hbound⟩ := hconf h₁ ha (hu.trans (by norm_num)) hc hp
  refine ⟨hcfg, frame hcfg hf, fun x hx t ht hz ↦ ⟨(hbound x hx t ht hz).trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le), ?_⟩⟩
  have hx' : x ∈ (𝔖).Y := mem_filter.2 ⟨mem_univ _, subset_univ _⟩
  exact frame_estimate («𝔖» := 𝔖) (Kd := Kd) ha hu h hchart hi hr hs hB hBp hK hKp hrow
    hβ hβb hβ' hRM hδ hm (three_links h₃ h₂ h₁).2.1 h₁ hx' (hpatch x hx) (hrot x hx)
    (hA x hx) (hA' x hx) ht hz

end AreSmallOld

end Label

namespace DomainSeq

local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- **Holomorphy in the parameters of the two prescriptions, and reality**
in Core `eq:chain-far-configuration`. The prescriptions may depend on the same
parameters. Only their layer values enter, including any extension by the
regular datum. The common base is fixed. -/
theorem exists_chainFar_analytic [CompactSpace G.carrier] (hG : G.LieInput) (L : ℕ) :
    ∃ c > (0 : ℝ), ∀ {S : Scales}, S.L = L →
      ∀ {e R : ℕ} {he : e ≤ S.mT} [NeZero R] (D : DomainSeq S e he R),
      2 * S.L ≤ R * S.L ^ e → ∀ {W : Finset (Site S.size)}, D.HasCollar W →
      ∀ {a₀ r B₆ α : ℝ} {V : Data G S} {U : GField G S.size}, 0 ≤ α → α ≤ c →
      SupportField.restrict W U ∈ regularFields D W hG α → 0 ≤ B₆ → B₆ * r ≤ c →
      ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {z : E}
        (B P : E → LBond D.toSeqDom → GLN),
      D.IsComplexAxialMinimiserDefined hG W a₀ V U r B₆ (B z) →
      D.IsComplexAxialMinimiserDefined hG W a₀ V U r B₆ (P z) →
      (∀ d, AnalyticAt ℂ (fun v ↦ (B v d : Mat)) z) →
      (∀ d, AnalyticAt ℂ (fun v ↦ (P v d : Mat)) z) → ∀ μ x,
      AnalyticAt ℂ (fun v ↦ D.linkDifferenceForm U.toConfig
        (D.complexAxialForm hG W V U r B₆ (B v)) (D.complexAxialForm hG W V U r B₆ (P v)) μ x) z ∧
      AnalyticAt ℂ (fun v ↦ (D.linkGauge U.toConfig
        (D.complexAxialForm hG W V U r B₆ (B v))
        (D.complexAxialForm hG W V U r B₆ (P v)) x : Mat)) z ∧
      ((∀ d, B z d ∈ G.carrier) → (∀ d, P z d ∈ G.carrier) →
        D.linkDifferenceForm U.toConfig (D.complexAxialForm hG W V U r B₆ (B z))
          (D.complexAxialForm hG W V U r B₆ (P z)) μ x ∈ G.lie ∧
        D.linkGauge U.toConfig (D.complexAxialForm hG W V U r B₆ (B z))
          (D.complexAxialForm hG W V U r B₆ (P z)) x ∈ G.carrier) := by
  obtain ⟨c, hc, h⟩ := IsSupportBackgroundBase.exists_analyticAt_linkDifferenceForm hG L
  refine ⟨min c (1 / 256), lt_min hc (by norm_num), ?_⟩
  intro S hSL e R he _ D hRM W hW a₀ r B₆ α V U hα hαc hU hB₆ hsmall E _ _ z B P hB hP hb hp μ x
  have hb' : AnalyticAt ℂ (fun v ↦ WilsonLoop.layerRows (B v) (V.toLayer D)) z :=
    analyticAt_pi_iff.2 fun d ↦ analyticAt_layerRows (hb d) (hB.norm_mul_inv_sub_one_lt d)
  have hp' : AnalyticAt ℂ (fun v ↦ WilsonLoop.layerRows (P v) (V.toLayer D)) z :=
    analyticAt_pi_iff.2 fun d ↦ analyticAt_layerRows (hp d) (hP.norm_mul_inv_sub_one_lt d)
  have hb₆ := (mul_le_mul_of_nonneg_left hB.layerRows_mem.2 hB₆).trans hsmall
  have hp₆ := (mul_le_mul_of_nonneg_left hP.layerRows_mem.2 hB₆).trans hsmall
  obtain ⟨hd, hw⟩ := h hSL hRM hW hB.isSupportBackgroundBase hα (le_min_iff.1 hαc).1
    hU hB.layerRows_mem hP.layerRows_mem (le_min_iff.1 hb₆).1 (le_min_iff.1 hp₆).1 μ x
  have hd' := hd.comp_of_eq (hb'.prod hp') rfl
  have hw' := hw.comp_of_eq (hb'.prod hp') rfl
  refine ⟨?_, ?_, fun hbr hpr ↦ ?_⟩
  · simpa only [Function.comp_def, backgroundForm, complexAxialForm] using hd'
  · simpa only [Function.comp_def, backgroundForm, complexAxialForm] using hw'
  exact hB.isSupportBackgroundBase.linkDifferenceForm_real
    (hB.layerRows_mem_rowPolydisc fun d ↦ G.unitary _ (hbr d))
    (hP.layerRows_mem_rowPolydisc fun d ↦ G.unitary _ (hpr d))
    ((add_le_add (le_min_iff.1 hb₆).2 (le_min_iff.1 hp₆).2).trans_lt (by norm_num)) μ x

end DomainSeq

end CoreLean.WilsonLoop
