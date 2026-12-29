module

public import CoreLean.WilsonLoop.Core.BodyCentres
public import CoreLean.WilsonLoop.Core.CollarSequence
public import CoreLean.WilsonLoop.Core.ReferenceGauge
public import CoreLean.WilsonLoop.Core.ThirdPairBaseReference

/-!
# The gauge field of a base of a chain, from a field which is regular in the units

Core, the proof of `prop:third-pair-base`, "The gauge field of the base".  Let `U` be a gauge field
which is regular, with the constant `α`, in the units of the new sequence of a chain on its domain
`Y`, and let `s` be a function on the determining set of this sequence with values in `G`.  There is
a transformation `u` with values in `G` which equals `s` on the determining set and takes `U` to the
axial gauge of the sequence.  The field `U^u` satisfies the conditions of `def:chain-base` which
concern the gauge field of a base: it is in the axial gauge, it is a reference field in the three
settings with a multiple of `α` (`lem:local-reference`(i)), and in the box of every component it is
`e^{ia₀A}` in a gauge, with a small form `A` (`lem:box-gauge`).

## Main definitions

* `DomainSeq.axialGaugeAt`: the transformation `u = u₀ s̄`, where `s̄` is the continuation of `s`
  which is constant on the blocks and `u₀` is trivial on the determining set.

## Main statements

* `DomainSeq.axialGaugeAt_apply_bc`: `u = s` on the determining set.
* `DomainSeq.isAxialGauge_gauge_axialGaugeAt`: `U^u` is in the axial gauge.
* `IsBoxFrame.gauge_field`: the gauge of a box for a transform of the field.
* `Label.AreSmallOld.exists_isBoxFrame_of_isUnitRegularOn`: the gauges of the boxes, for a field
  which is regular on the domain of the chain only.
* `Label.AreSmallOld.isReferenceField_and_exists_isBoxFrame_gauge`: these two conditions for
  every transform of `U`.

## References

* Core, `prop:third-pair-base`, `eq:third-base-centres`, `lem:axial-representative`,
  `lem:local-reference`, `lem:box-gauge`, `def:chain-base`.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks LatticeKappa SmallFieldBlocks SupportField

variable {N : ℕ} {G : GaugeGroup N}

local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-! ### The axial gauge with prescribed values on the determining set -/

namespace DomainSeq

variable [CompactSpace G.carrier] {S : Scales} {e R : ℕ} {he : e ≤ S.mT}
  (D : DomainSeq S e he R) (𝔱 : TransportRule G S) {r : ℝ} (hr : G.IsLogRadius r)

/-- **The transformation to the axial gauge with the values `s` on the determining set** (Core, the
proof of `prop:third-pair-base`, "The gauge field of the base": `u^♭ = u s̄`): `s̄` is the
continuation of `s` which is constant on the blocks, and `u` is trivial on the determining set and
takes `F^{s̄}` to the axial gauge. -/
def axialGaugeAt (s : Site S.size → G.carrier) (F : GField G S.size) (x : Site S.size) :
    G.carrier :=
  D.axialRep 𝔱 hr (F.gauge fun z ↦ s (bc D.toDomSeq z)) x * s (bc D.toDomSeq x)

variable {D 𝔱 hr}

omit [CompactSpace G.carrier] in
/-- A transformation of `𝒢_𝐁` is `1` at the block centres. -/
theorem apply_bc_eq_one_of_mem_detGauges {u : GaugeTransform G.carrier S.size}
    (hu : u ∈ D.detGauges G) (x : Site S.size) : u (bc D.toDomSeq x) = 1 := by
  rw [D.bc_toDomSeq_eq_centre_cubeOf]
  exact mem_detGauges.1 hu _ (D.toDomSeq.sc_le x) _ (D.cubeOf_mem_layer_iff.2 rfl)

/-- **`u^♭ = s` on the determining set.** -/
theorem axialGaugeAt_apply_bc (s : Site S.size → G.carrier) (F : GField G S.size)
    (x : Site S.size) :
    D.axialGaugeAt 𝔱 hr s F (bc D.toDomSeq x) = s (bc D.toDomSeq x) := by
  rw [axialGaugeAt, apply_bc_eq_one_of_mem_detGauges (axialRep_mem_detGauges _), one_mul, bc_bc]

/-- **`F^{u^♭}` is in the axial gauge.** -/
theorem isAxialGauge_gauge_axialGaugeAt (s : Site S.size → G.carrier) (F : GField G S.size) :
    D.IsAxialGauge 𝔱 hr (F.gauge (D.axialGaugeAt 𝔱 hr s F)) := by
  have h := isAxialGauge_gauge_axialRep (D := D) (𝔱 := 𝔱) (hr := hr)
    (F.gauge fun z ↦ s (bc D.toDomSeq z))
  rwa [GField.gauge_gauge] at h

end DomainSeq

/-! ### The gauges of the boxes -/

/-- **The gauge of a box for a transform of the field** (Core, the proof of `prop:third-pair-base`:
`(U^♭)^{v₀(u^♭)⁻¹} = e^{ia₀A}`). -/
theorem IsBoxFrame.gauge_field {S : Scales} {n : ℕ} {β t : ℝ} {Λ : Finset (Site S.size)}
    {U : Config N S.size} {v u : Site S.size → GLN} {A : Form1 N S.size}
    (h : IsBoxFrame S G n β t Λ U v A) (hu : ∀ x ∈ Λ, u x ∈ G.carrier) :
    IsBoxFrame S G n β t Λ (U.gauge u) (fun x ↦ v x * (u x)⁻¹) A :=
  { h with
    gauge_mem := fun x hx ↦ mul_mem (h.gauge_mem x hx) (inv_mem (hu x hx))
    gauge_eq := fun b hb ↦ by
      rw [← h.gauge_eq b hb]
      simp only [Config.gauge]
      group }

namespace Label.AreSmallOld

variable [NeZero N] [CompactSpace G.carrier] {C : CubeSystem} {n : ℕ} {ℓ : Label C n}
  {P : OperationParams} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)}
  {Y₁ Y₂ Y₃ : Finset (C.pi n ℓ.ord_le).Idx} {Y : Finset (Site C.size)} {𝔟 : BoundaryParams C G}
  {K : MinimiserConstants G 𝔟.r C.L} {cR CR α β : ℝ} {B₄ : ℝ → ℝ}

local notation "π" => C.pi n ℓ.ord_le

/-- **The gauges of the boxes for a field which is regular in the units on the domain of the
chain** (Core, the proof of `prop:third-pair-base`, the condition (ii) of `def:chain-base`, by
`lem:box-gauge`): with `t_Λ ≤ 216 max {1, B₄/B₃} M α`. The field need not be regular on the first
domain `Ω₁` of the new sequence, which is larger than `Y`: the part of the sequence within `M a_n`
of the component has its first domain in `Y` (`DomainSeq.collarSeq`). -/
theorem exists_isBoxFrame_of_isUnitRegularOn (h𝒳 : ℓ.AreSmallOld P 𝒳) (hL : 28 ≤ C.L)
    (hR : C.L ≤ C.R n) (heM : K.eM₁ ≤ C.eM) (hbox : K.HasRootBoxGauges 𝔟.hG B₄) (hβ : 0 < β)
    (hβ₁ : β < 1) {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : X ∈ 𝒳)
    (hXY : (π).enlargeSites 1 ((π).unionSites X) ⊆ Y) {F : GField G C.size}
    (hF : IsUnitRegularOn C.toScales 𝔟.hG Y (h𝒳.chainNewSeq hL).spacingAt α F.toConfig)
    (hα : 0 ≤ α) (hαM : α ≤ K.B₃ * (K.a₁v * K.R₂ * K.M₁ / (54 * C.M))) :
    ∃ tΛ ≤ 216 * max 1 (B₄ β / K.B₃) * C.M * α, ∃ v A,
      IsBoxFrame C.toScales G n β tΛ (ℓ.treatedBox P X) F.toConfig v A := by
  have hB := K.B₃_pos
  have hL29 : 27 + 1 < C.L := by
    obtain ⟨k, hk⟩ := C.odd_L
    omega
  have hT : (C.grid (C.eM + n) (Nat.add_le_add C.eM_le_mT ℓ.ord_le)).IsUnion ((π).unionSites X) :=
    CubeGrid.isUnion_unionSites X
  have hXΩ := h𝒳.unionSites_subset_chainNewSeq_Ω hL hX
  set D := (h𝒳.chainNewSeq hL).collarSeq ℓ.ord_le chainNewSeq_Ω_succ ((π).unionSites X) hT
  have hsub := (π).subset_enlargeSites 1 ((π).unionSites X)
  have hD₁ : D.Ω 1 ⊆ Y := by
    refine ((DomainSeq.collarSeq_Ω_one_subset _ hL29).trans ?_).trans hXY
    have := (π).siteNbhd_subset_enlargeSites 1 ((π).unionSites X)
    rwa [mul_one, C.pi_side] at this
  have hreg : restrict Y F ∈ regularFields D Y 𝔟.hG (K.B₃ * (α / K.B₃)) := by
    rw [mul_div_cancel₀ _ hB.ne']
    exact restrict_mem_regularFields_of_inter_subset Subset.rfl
      (fun j ↦ inter_subset_left.trans (DomainSeq.collarSeq_Ω_subset _ j))
      (hF.restrict_mem_regularFields hα)
  have := hbox rfl heM hL hR (h𝒳 X hX) le_rfl le_rfl hD₁
    (subset_inter (hsub.trans hXY) (DomainSeq.subset_collarSeq_Ω _ hXΩ)) (div_nonneg hα hB.le)
    ((div_le_iff₀' hB).2 hαM) hreg β hβ hβ₁
  rwa [mul_div_cancel₀ _ hB.ne'] at this

/-- **The conditions of `def:chain-base` on the gauge field of a base** (Core, the proof of
`prop:third-pair-base`, "The gauge field of the base"): for a gauge field `F` which is regular on
`Y` in the units of the new sequence with the constant `α`, every transform `F^u` with values in `G`
is a reference field in the three settings with the constant `C_R α`, and has the gauges of the
boxes. The transform which is in addition in the axial gauge, as the condition (i) asks, is that by
`DomainSeq.axialGaugeAt`. -/
theorem isReferenceField_and_exists_isBoxFrame_gauge (h𝒳 : ℓ.AreSmallOld P 𝒳) (hL : 28 ≤ C.L)
    (hO : 𝔟.IsOfMinimiser K) (hRef : K.IsLocalReferenceConstants 𝔟.hG 𝔟.eMc cR CR)
    (hbox : K.HasRootBoxGauges 𝔟.hG B₄) (hR : C.L ≤ C.R n) (hβ : 0 < β) (hβ₁ : β < 1)
    (h1 : 1 ≤ P.oldOrder n) (hn : P.oldOrder n < n) (hY₁ : ℓ.IsConfigDomain 𝒳 Y₁)
    (hY₂ : ℓ.IsConfigDomain 𝒳 Y₂) (hY₃ : Cubes.IsConn Y₃)
    (hY : ℓ.HasChainCollars 𝔟 ((π).unionSites Y₁) ((π).unionSites Y₂) ((π).unionSites Y₃) Y)
    {F : GField G C.size}
    (hF : IsUnitRegularOn C.toScales 𝔟.hG Y (h𝒳.chainNewSeq hL).spacingAt α F.toConfig)
    (hα : 0 ≤ α) (hαc : α ≤ cR) (hαM : α ≤ K.B₃ * (K.a₁v * K.R₂ * K.M₁ / (54 * C.M)))
    (u : Site C.size → G.carrier) :
    (IsReferenceField (h𝒳.firstSetting 𝔟 hL ((π).unionSites Y₃)) 𝔟.hG (CR * α)
        (restrict _ (F.gauge u)) ∧
      IsReferenceField (h𝒳.secondSetting 𝔟 hL ((π).unionSites Y₂)) 𝔟.hG (CR * α)
        (restrict _ (F.gauge u)) ∧
      IsReferenceField (h𝒳.thirdSetting 𝔟 hL ((π).unionSites Y₁)) 𝔟.hG (CR * α)
        (restrict _ (F.gauge u))) ∧
      ∀ X ∈ 𝒳, X ⊆ Y₃ → ∃ tΛ ≤ 216 * max 1 (B₄ β / K.B₃) * C.M * α, ∃ v A,
        IsBoxFrame C.toScales G n β tΛ (ℓ.treatedBox P X) (F.gauge u).toConfig v A := by
  have hFu : IsUnitRegularOn C.toScales 𝔟.hG Y (h𝒳.chainNewSeq hL).spacingAt α
      (F.gauge u).toConfig := by
    rw [GField.toConfig_gauge]
    exact (isUnitRegularOn_gauge_iff fun x ↦ (u x).2).2 hF
  exact ⟨h𝒳.isReferenceField_settings hL hO hRef h1 hn hY₁ hY₂ hY₃ hY hFu hα hαc, fun X hX hXY ↦
    h𝒳.exists_isBoxFrame_of_isUnitRegularOn hL hR hO.eM₁_le_eM hbox hβ hβ₁ hX
      (((π).enlargeSites_mono 1 (CubeGrid.unionSites_mono hXY)).trans hY.third) hFu hα hαM⟩

end Label.AreSmallOld

end CoreLean.WilsonLoop

end
