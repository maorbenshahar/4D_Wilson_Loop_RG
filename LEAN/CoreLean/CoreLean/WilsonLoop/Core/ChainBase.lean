module

public import CoreLean.WilsonLoop.Core.BoxFrames
public import CoreLean.WilsonLoop.Core.ChainSecondMaps
public import CoreLean.WilsonLoop.Core.ChainSecondSetting
public import CoreLean.WilsonLoop.Core.LocalReference

/-!
# Bases for the three links of a chain

## Main definitions

* `Label.AreSmallOld.IsChainBase` collects Core `def:chain-base` for the three settings
  of `def:chain-pair`. The form is common to all links. Each link has its own gauge.
* `LocalisedSetting.HasBaseGauges` keeps the gauge as a function of the parameters, so
  that holomorphy and reality in (iii) hold for the same choice of gauge.

## Main statements

* `LocalisedSetting.IsChainBaseAt.arguments` gives the reference field, the flow base and
  the extra bound used by `prop:first-configuration` and `prop:second-configuration`.
* `Label.AreSmallOld.chainStep_extend_restrict_eq_one`,
  `Label.AreSmallOld.IsChainBase.chainStep_eq_one` give the axial hypothesis on the restricted
  field of the first configuration.

## Implementation notes

The parameters range over a set `s` in a complex normed space, with real locus `sℝ`.
We write the configuration as the exponential of the form over the gauge field. As in
`eq:unit-norms`, values at sites on the outside boundary use the given continuation.
The settings here use the grid `π_n`, including for the third domain.

## References

Core `def:chain-base`, `eq:base`, `lem:collar-flow`, `eq:second-sequence`, `eq:third-sequence`.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open SupportField Blocks AverageHolo

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

namespace LocalisedSetting

variable {S : Scales} {e e' R R' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT} [NeZero R']
  (𝔖 : LocalisedSetting he R he' R') {r : ℝ} (hr : G.IsLogRadius r) (hG : G.LieInput)
  (ν : FlowNumbers) (s sℝ : Set E) (U : GField G S.size) (F : E → Form1 N S.size)

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- The family in Core `def:chain-base`(iii) on one setting. The centre is fixed as the
parameters vary. The bound of the adjoint and its inverse belongs to `IsFlowBase`. -/
def HasBaseGauges (τ : ℝ) : Prop :=
  ∃ (Z : MinimiserCentre G S) (g : E → Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ),
    𝔖.IsReferenceCentre hr hG ν (restrict 𝔖.X U) Z ∧
    (∀ x ∈ 𝔖.Y, AnalyticOnNhd ℂ (fun b ↦ (g b x : Mat)) s) ∧
    (∀ b ∈ sℝ, ∀ x ∈ 𝔖.Y, g b x ∈ G.carrier) ∧
    ∀ b ∈ s, (∀ x ∈ 𝔖.Y, ‖(g b x : Mat) - 1‖ ≤ τ) ∧
      𝔖.IsFlowBase hG ν (restrict 𝔖.X U) Z τ
        ⟨expMul (S.spacing 0 : ℂ) (F b) U.toConfig, F b, g b⟩

/-- The parts of Core `def:chain-base`(i),(iii) tested separately in each setting.
The extra sites include the hole as well as the exterior collar. -/
structure IsChainBaseAt (t τ : ℝ) : Prop where
  reference : IsReferenceField 𝔖 hG t (restrict 𝔖.X U)
  gauges : 𝔖.HasBaseGauges hr hG ν s sℝ U F τ
  unitNorm_le : ∀ b ∈ s, ∀ x ∈ 𝔖.X, unitNorm U.toConfig (F b) (𝔖.D.spacingAt x) x ≤ τ

variable {𝔖 hr hG ν s sℝ U F} {t τ : ℝ}

/-- The pointwise base hypotheses of Core `prop:first-configuration` and
`prop:second-configuration` from `def:chain-base`, with the norm on `Y'^+` computed
after restriction, as in `Label.AreSmallOld.IsSecondArgument`. -/
theorem IsChainBaseAt.arguments (h : 𝔖.IsChainBaseAt hr hG ν s sℝ U F t τ) {b : E}
    (hb : b ∈ s) :
    IsReferenceField 𝔖 hG t (restrict 𝔖.X U) ∧
    (∃ Z B, 𝔖.IsReferenceCentre hr hG ν (restrict 𝔖.X U) Z ∧
      𝔖.IsFlowBase hG ν (restrict 𝔖.X U) Z τ B ∧ B.form = F b ∧
      B.config = expMul (S.spacing 0 : ℂ) (F b) U.toConfig) ∧
    ∀ x ∈ 𝔖.plusSites,
      unitNorm ((restrict 𝔖.X U).extend 1).toConfig (F b) (𝔖.D.spacingAt x) x ≤ τ := by
  obtain ⟨Z, g, hZ, -, -, hg⟩ := h.gauges
  refine ⟨h.reference, ⟨Z, _, hZ, (hg b hb).2, rfl, rfl⟩, fun x hx ↦ ?_⟩
  have hx' := 𝔖.plusSites_subset_X hx
  rw [unitNorm_congr (eqOnBondsIn_toConfig_extend_restrict 𝔖.X U 1) hx' (fun μ ↦ ?_)]
  · exact h.unitNorm_le b hb x hx'
  · obtain ⟨y, hy, hxy⟩ := mem_siteNbhd.1 (mem_inter.1 hx).2
    apply 𝔖.unitCube_subset y hy
    rw [DomainSeq.mem_unitCube]
    have := pow_pos S.L_pos (𝔖.D.toDomSeq.sc y)
    exact (dinf_triangle _ x _).trans ((Nat.add_le_add (dinf_add_unit x μ) hxy).trans (by omega))

/-- The conditions on the transformation of a base weaken with the constant `τ`. -/
theorem HasBaseGauges.mono {τ' : ℝ} (h : 𝔖.HasBaseGauges hr hG ν s sℝ U F τ) (hτ : τ ≤ τ') :
    𝔖.HasBaseGauges hr hG ν s sℝ U F τ' := by
  obtain ⟨Z, g, hZ, han, hreal, hg⟩ := h
  exact ⟨Z, g, hZ, han, hreal, fun b hb ↦ ⟨fun x hx ↦ ((hg b hb).1 x hx).trans hτ,
    { (hg b hb).2 with isBaseRep := (hg b hb).2.isBaseRep.mono hτ }⟩⟩

/-- The conditions weaken with the constant `τ`. -/
theorem IsChainBaseAt.mono {τ' : ℝ} (h : 𝔖.IsChainBaseAt hr hG ν s sℝ U F t τ) (hτ : τ ≤ τ') :
    𝔖.IsChainBaseAt hr hG ν s sℝ U F t τ' :=
  ⟨h.reference, h.gauges.mono hτ, fun b hb x hx ↦ (h.unitNorm_le b hb x hx).trans hτ⟩

end LocalisedSetting

namespace Label.AreSmallOld

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : OperationParams}
  {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)}
  (h𝒳 : ℓ.AreSmallOld P 𝒳) (𝔟 : BoundaryParams C G) (hL : 28 ≤ C.L) (ν : FlowNumbers)
  (Y₁ Y₂ Y₃ : Finset (C.pi n ℓ.ord_le).Idx) (Y : Finset (Site C.size))

local notation "π" => C.pi n ℓ.ord_le

/-- **A base for the chain**, Core `def:chain-base`. Here `KΛ` is the box multiplier
`216 max {1, B₄(β_b)/B₃}`. The box bound is needed throughout `Y₃`, including components
which do not enter the second configuration. -/
structure IsChainBase (s sℝ : Set E) (U : GField G C.size) (F : E → Form1 N C.size)
    (KΛ t τ : ℝ) : Prop where
  form_mem : ∀ b ∈ s, ∀ c ∈ bondsIn Y, F b c.1 c.2 ∈ G.lieC
  real : ∀ b ∈ sℝ, ∀ c ∈ bondsIn Y,
    expMul (C.spacing 0 : ℂ) (F b) U.toConfig c.1 c.2 ∈ G.carrier
  axial : ∀ x ∈ Y, ∀ m < (h𝒳.chainNewSeq hL).toDomSeq.sc x,
    (TransportRule.mean C.toScales 𝔟.hr 𝔟.hG).chainStep 𝔟.hr U m x = 1
  boxes : ∀ X ∈ 𝒳, X ⊆ Y₃ → ∃ tΛ ≤ KΛ * C.M * t, ∃ v A,
    IsBoxFrame C.toScales G n ((1 + ν.βd) / 2) tΛ (ℓ.treatedBox P X) U.toConfig v A
  first : (h𝒳.firstSetting 𝔟 hL ((π).unionSites Y₃)).IsChainBaseAt 𝔟.hr 𝔟.hG ν s sℝ U F t τ
  second : (h𝒳.secondSetting 𝔟 hL ((π).unionSites Y₂)).IsChainBaseAt 𝔟.hr 𝔟.hG ν s sℝ U F t τ
  third : (h𝒳.thirdSetting 𝔟 hL ((π).unionSites Y₁)).IsChainBaseAt 𝔟.hr 𝔟.hG ν s sℝ U F t τ

variable {h𝒳 𝔟 hL ν Y₁ Y₂ Y₃ Y} {s sℝ : Set E} {U : GField G C.size} {F : E → Form1 N C.size}
  {KΛ t τ : ℝ}

/-- The conditions of a base for the chain weaken with the multiplier `K_Λ` of the boxes. -/
theorem IsChainBase.mono_boxes {KΛ' : ℝ} (h : h𝒳.IsChainBase 𝔟 hL ν Y₁ Y₂ Y₃ Y s sℝ U F KΛ t τ)
    (hK : KΛ ≤ KΛ') (ht : 0 ≤ t) : h𝒳.IsChainBase 𝔟 hL ν Y₁ Y₂ Y₃ Y s sℝ U F KΛ' t τ :=
  { h with
    boxes := fun X hX hXY ↦ (h.boxes X hX hXY).imp fun _ H ↦ ⟨H.1.trans (by gcongr), H.2⟩ }

omit [NeZero N] in
/-- **The axial condition on a union of cubes of `π_n`** for the restricted field: the transport for
a site in the union only reads bonds of it. -/
theorem chainStep_extend_restrict_eq_one {T : Finset (Site C.size)} (hT : (π).IsUnion T)
    (hU : ∀ x ∈ T, ∀ m < (h𝒳.chainNewSeq hL).toDomSeq.sc x,
      (TransportRule.mean C.toScales 𝔟.hr 𝔟.hG).chainStep 𝔟.hr U m x = 1)
    {x : Site C.size} (hx : x ∈ T) {m : ℕ} (hm : m < (h𝒳.chainNewSeq hL).toDomSeq.sc x) :
    (TransportRule.mean C.toScales 𝔟.hr 𝔟.hG).chainStep 𝔟.hr ((restrict T U).extend 1) m x = 1 := by
  have hmn : m + 1 ≤ n := by
    by_contra! hn
    have hx' := ((h𝒳.chainNewSeq hL).toDomSeq.mem_iff x (m + 1)).2 hm
    have := (h𝒳.chainNewSeq hL).Ω_anti hn hx'
    simp [chainNewSeq_Ω_succ] at this
  refine Eq.trans ?_ (hU x hx m hm)
  exact TransportRule.chainStep_congr _ _ (hmn.trans ℓ.ord_le) (T := T)
    (hT.of_dvd ((C.cells_side_dvd_cells _ ℓ.ord_le hmn).trans (C.cells_side_dvd_pi ℓ.ord_le)))
    (fun μ y hy hy' ↦ extend_of_mem _ _ (mem_bondsIn.2 ⟨hy, hy'⟩)) hx

/-- The axial hypothesis of `prop:first-configuration` follows from `def:chain-base`(i).
The transport for a site in a union of cubes of `π_n` only reads bonds of that union. -/
theorem IsChainBase.chainStep_eq_one
    (h : h𝒳.IsChainBase 𝔟 hL ν Y₁ Y₂ Y₃ Y s sℝ U F KΛ t τ)
    {T : Finset (Site C.size)} (hT : (π).IsUnion T) (hTY : T ⊆ Y)
    {x : Site C.size} (hx : x ∈ T) {m : ℕ} (hm : m < (h𝒳.chainNewSeq hL).toDomSeq.sc x) :
    (TransportRule.mean C.toScales 𝔟.hr 𝔟.hG).chainStep 𝔟.hr ((restrict T U).extend 1) m x = 1 :=
  chainStep_extend_restrict_eq_one hT (fun x hx ↦ h.axial x (hTY hx)) hx hm

end Label.AreSmallOld

end CoreLean.WilsonLoop
