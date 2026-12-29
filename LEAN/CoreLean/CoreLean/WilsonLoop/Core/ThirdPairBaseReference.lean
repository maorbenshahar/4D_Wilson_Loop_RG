module

public import CoreLean.WilsonLoop.Core.RootBase
public import CoreLean.WilsonLoop.Core.ThirdPairRegular

/-!
# The gauge field of the third pair is a reference field of a chain of a lower order

Core, `prop:third-pair-base`, "The plaquettes and the current of `U_R`" and the condition (i) of
`def:chain-base` in "The gauge field of the base".  A gauge field which is regular in the units of
the new sequence of an operation on its domain `Y` is a reference field in each of the three
settings of the chain of this operation, by `lem:local-reference`(i).  The gauge field `U_R` of the
third pair of an operation of a higher order is regular in these units, by
`lem:third-gauge-regular`.

## Main statements

* `IsUnitRegularOn.restrict_mem_regularFields`: a gauge field which is regular in the units of a
  sequence lies in the set `𝔘(α)` of the sequence.
* `Label.AreSmallOld.isReferenceField_settings`: reference fields in the three settings.
* `Label.AreSmallOld.spacingAt_chainOldSeq_eq`: next to and in `𝒲₂` the old sequence has the layers
  of the label.
* `Label.IsThirdPairInside.isUnitRegularOn_gaugeField_of_le_old`: `lem:third-gauge-regular` for
  units of at most those of the old sequence.
* `Label.IsThirdPairOperation`: the hypotheses of the proposition on the operation of the higher
  order.
* `Label.IsThirdPairOperation.exists_isUnitRegularOn_gaugeField`: the gauge field of the third pair
  is regular with the constant `α + K (𝔢^b + e) 𝗐_S(a')`.

## Implementation notes

* **The units.**  `lem:third-gauge-regular` asks that the units `a'` are at most those of the old
  sequence at all sites of `S`.  They are compared in `𝒲₂ ∪ K₂` only, where the layers of the old
  sequence are those of the label; at the other sites `U_R` is a transform of `U`.

## References

* Core, `prop:third-pair-base`, `lem:third-gauge-regular`, `lem:local-reference`, `def:chain-base`,
  `lem:chain-sequences`.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks CubeGrid LatticeKappa SmallFieldBlocks SupportField Transports

variable {N : ℕ} {G : GaugeGroup N}

/-! ### Fields which are regular in the units of a sequence -/

/-- **A gauge field which is regular in the units of a sequence lies in the set `𝔘(α)` of the
sequence** (Core, after `eq:unit-regular`: "for the units of a sequence of domains these are the
conditions `eq:plaquette-regular` and `eq:local-reference`"). -/
theorem IsUnitRegularOn.restrict_mem_regularFields {S : Scales} {e R : ℕ} {he : e ≤ S.mT}
    {D : DomainSeq S e he R} {hG : G.LieInput} {Λ : Finset (Site S.size)} {α : ℝ}
    {F : GField G S.size} (h : IsUnitRegularOn S hG Λ D.spacingAt α F.toConfig) (hα : 0 ≤ α) :
    restrict Λ F ∈ regularFields D Λ hG α := by
  have hle {j : ℕ} {x : Site S.size} (hx : x ∈ D.Ω j) : S.spacing j ≤ D.spacingAt x :=
    S.spacing_monotone ((D.toDomSeq.mem_iff x j).1 hx)
  refine (restrict_mem_regularFields_iff _).2 ⟨fun j _ p hp ↦ ?_, fun j _ b hb hbj ↦ ?_⟩
  · obtain ⟨hlt, hpΩ⟩ := mem_plaquettesIn.1 hp
    have hc : S.spacing j ≤ cornerUnit D.spacingAt p.1 p.2.1 p.2.2 :=
      le_cornerUnit_iff.2 fun z hz ↦ hle (mem_inter.1 (hpΩ hz)).2
    rw [coe_plaqDev]
    refine (h.plaq_le _ _ _ hlt.ne (hpΩ.trans inter_subset_left)).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ?_ ?_ 2) hα)
    · exact div_nonneg (S.spacing_pos 0).le ((S.spacing_pos j).le.trans hc)
    · exact div_le_div_of_nonneg_left (S.spacing_pos 0).le (S.spacing_pos j) hc
  · obtain ⟨h₁, h₂⟩ := mem_bondsIn.1 hbj
    rw [le_div_iff₀' (pow_pos (S.spacing_pos j) 3)]
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (S.spacing_pos j).le
      (le_min (hle h₁) (hle h₂)) 3) (norm_nonneg _)).trans
        (h.current_le b (innerBondsIn_subset_bondsIn _ hb))

namespace Label

section Settings

variable [NeZero N] [CompactSpace G.carrier] {C : CubeSystem} {n : ℕ} {ℓ : Label C n}
  {P : OperationParams} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)}
  {Y₁ Y₂ Y₃ : Finset (C.pi n ℓ.ord_le).Idx} {Y : Finset (Site C.size)} {𝔟 : BoundaryParams C G}
  {K : MinimiserConstants G 𝔟.r C.L} {cR CR α : ℝ}

/-- **A gauge field which is regular in the units of the new sequence is a reference field in the
three settings of the chain** (Core, the proof of `prop:third-pair-base`, "The gauge field of the
base": the condition (i) of `def:chain-base` by `lem:local-reference`(i)), with the constant
`C_R α`. -/
theorem AreSmallOld.isReferenceField_settings (h𝒳 : ℓ.AreSmallOld P 𝒳) (hL : 28 ≤ C.L)
    (hO : 𝔟.IsOfMinimiser K) (hRef : K.IsLocalReferenceConstants 𝔟.hG 𝔟.eMc cR CR)
    (h1 : 1 ≤ P.oldOrder n) (hn : P.oldOrder n < n) (hY₁ : ℓ.IsConfigDomain 𝒳 Y₁)
    (hY₂ : ℓ.IsConfigDomain 𝒳 Y₂) (hY₃ : Cubes.IsConn Y₃)
    (hY : ℓ.HasChainCollars 𝔟 ((C.pi n ℓ.ord_le).unionSites Y₁) ((C.pi n ℓ.ord_le).unionSites Y₂)
      ((C.pi n ℓ.ord_le).unionSites Y₃) Y) {F : GField G C.size}
    (hF : IsUnitRegularOn C.toScales 𝔟.hG Y (h𝒳.chainNewSeq hL).spacingAt α F.toConfig)
    (hα : 0 ≤ α) (hαc : α ≤ cR) :
    IsReferenceField (h𝒳.firstSetting 𝔟 hL ((C.pi n ℓ.ord_le).unionSites Y₃)) 𝔟.hG (CR * α)
        (restrict _ F) ∧
      IsReferenceField (h𝒳.secondSetting 𝔟 hL ((C.pi n ℓ.ord_le).unionSites Y₂)) 𝔟.hG (CR * α)
        (restrict _ F) ∧
      IsReferenceField (h𝒳.thirdSetting 𝔟 hL ((C.pi n ℓ.ord_le).unionSites Y₁)) 𝔟.hG (CR * α)
        (restrict _ F) :=
  forall_setting (h𝒳 := h𝒳) (hL := hL) (Q := fun 𝔖 ↦ IsReferenceField 𝔖 𝔟.hG (CR * α)
    (restrict 𝔖.X F)) hO h1 hn hY₁ hY₂ hY₃ hY fun href hs hX hD ↦
      hRef.isReferenceField_restrict rfl 𝔟.eMc_le_eM le_rfl ℓ.ord_le (by omega) 𝔟.eMc_add_two_le
        (hO.M₁_eq ▸ href) hs hX (fun i _ _ ↦ inter_subset_left.trans (hD i)) hα hαc
        (hF.restrict_mem_regularFields hα)

end Settings

/-! ### The units of the old sequence -/

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
  {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {Y : Finset (C.pi n ℓ.ord_le).Idx} {eMc : ℕ}

/-- **In `𝒲₂` and on `K₂` the units of the old sequence are those of the label** (Core, before
`eq:unit-gain`: the layers of these sites have indices of at most `h`, up to which the reduced
domains are those of the label). -/
theorem AreSmallOld.spacingAt_chainOldSeq_eq (h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳)
    (hL : 28 ≤ C.L) {x : Site C.size}
    (hx : x ∈ ℓ.chainNbhd P.toOperationParams 𝒳 2 ∪ ℓ.thirdSurface P 𝒳 Y) :
    (h𝒳.chainOldSeq hL).spacingAt x = C.spacing (ℓ.toDomainSeq.toDomSeq.sc x) := by
  have hx' : x ∉ ℓ.chainOldΩ P.toOperationParams 𝒳 (P.oldOrder n + 1) := fun h ↦ by
    rcases mem_union.1 hx with hW | hK
    · have := h𝒳.distGE_chainNbhd_chainOldΩ_of_lt hL (Nat.lt_succ_self _) x hW x h
      rw [dinf_self] at this
      exact absurd (this.trans_lt' (Nat.mul_pos (pow_pos C.L_pos _) (pow_pos C.L_pos _)))
        (lt_irrefl _)
    · exact disjoint_left.1 h𝒳.disjoint_chainCollar_chainOldΩ
        (h𝒳.chainStrip_subset_chainCollar (Nat.div_le_self _ 4) (mem_inter.1 hK).2) h
  have h₁ : (h𝒳.chainOldSeq hL).toDomSeq.sc x ≤ P.oldOrder n := DomainSeq.sc_le_of_notMem hx'
  have h₂ : x ∈ ℓ.Ω ((h𝒳.chainOldSeq hL).toDomSeq.sc x) :=
    chainOldΩ_of_le_oldOrder h₁ ▸ (h𝒳.chainOldSeq hL).toDomSeq.mem_sc x
  refine congrArg C.spacing (le_antisymm (ℓ.le_sc_iff.2 h₂) ?_)
  exact ((h𝒳.chainOldSeq hL).toDomSeq.mem_iff x _).1
    (h𝒳.Ω_subset_chainOldΩ _ (ℓ.toDomainSeq.toDomSeq.mem_sc x))

namespace IsThirdPairInside

variable [NeZero N] {v : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ} {A : Form1 N C.size}
  {D : ThirdPairData N C.toScales} {β β' e eb t α α₀ αb M : ℝ} {cr V : Config N C.size}
  {H₁ H₂ T₁ H : Form1 N C.size} {w : Site C.size → G.carrier}
  {h₀ : Finset (C.pi n ℓ.ord_le).Idx → GaugeTransform G.carrier (C.cellNum n)}
  {S : Finset (Site C.size)} {a' : Site C.size → ℝ}

/-- **The gauge field of the third pair in units of at most those of the old sequence** (Core,
`lem:third-gauge-regular`, and its use in the proof of `prop:third-pair-base`):
`isUnitRegularOn_gaugeField`, where the units `a'` are at most those of the old sequence, which are
larger than those of the label in the reduced domains of the components. -/
theorem isUnitRegularOn_gaugeField_of_le_old (hI : ℓ.IsThirdPairInside P 𝒳 Y G β e cr H₁ H₂ D)
    (hD : ℓ.IsThirdPairData P 𝒳 Y eMc v A D) (hG : G.LieInput)
    (h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳) (hY : Cubes.IsUnionOfComponents 𝒳 Y)
    (hL : 28 ≤ C.L) (h14 : 14 ≤ C.L ^ eMc) (heMc : eMc + 2 ≤ C.eM)
    (hB : ℓ.IsThirdPairBounded P 𝒳 Y eMc β M T₁ D)
    (hv : ℓ.IsSecondBoxes P 𝒳 Y β' t D.base h₀ v A) (hGc : G.carrier ≤ G.complexified)
    (hβ₀ : 0 ≤ β) (hβ : β ≤ β') (hβ₁ : β ≤ 1) (he₀ : 0 ≤ e) (he : e ≤ 1 / (10240 * √N))
    (ht₀ : 0 ≤ t) (ht : C.spacing (P.oldOrder n) / C.spacing n * t ≤ e)
    (hJ : ∀ z ∈ ℓ.thirdSurface P 𝒳 Y, z ∉ ℓ.chainNbhd P.toOperationParams 𝒳 2 →
      ∀ ν, C.spacing n ^ 3 * ‖current (C.spacing 0 : ℂ) hG D.base ν z‖ ≤ t)
    (hh : IsGField G D.half) (hα₀ : 0 ≤ α₀) (hαN : (C.L : ℝ) ^ 2 * α₀ ≤ 1 / (1024 * √N))
    (hP : ℓ.HasThirdPlaquettes P 𝒳 Y α₀ D.half) (heb₀ : 0 ≤ eb)
    (heb : (C.L : ℝ) ^ 16 * eb ≤ 1 / (48 * √N))
    (hT : ℓ.IsLastTestBackgroundOnRegion P 𝒳 Y eb D.half V w H)
    (hSY : S ⊆ (C.pi n ℓ.ord_le).unionSites Y) (ha₀ : ∀ x ∈ S, C.spacing 0 ≤ a' x)
    (ha : ∀ x ∈ S, a' x ≤ (h𝒳.chainOldSeq hL).spacingAt x)
    (hU : IsUnitRegularOn C.toScales hG (S \ siteNbhd (ℓ.chainNbhd P.toOperationParams 𝒳 2)
      (9 * C.L ^ eMc * C.L ^ P.oldOrder n)) a' α D.base)
    (hV : IsUnitRegularOn C.toScales hG (S ∩ ℓ.chainNbhd P.toOperationParams 𝒳 2) a' αb V) :
    IsUnitRegularOn C.toScales hG S a' (max α (max
      (αb + 10 * (C.L : ℝ) ^ 16 * (1 + 512 * N) * eb * ℓ.unitGainOn P 𝒳 Y S a')
      (max M ((38 + 4608 * N) * e) * ℓ.unitGainOn P 𝒳 Y S a'))) D.gaugeField := by
  have hL4 : 4 ≤ C.L := by omega
  obtain ⟨k₀, k₁, k₂⟩ := thirdPair_numbers (C := C) n P hL4 h14 heMc
  set S₁ := S ∩ (ℓ.chainNbhd P.toOperationParams 𝒳 2 ∪ ℓ.thirdSurface P 𝒳 Y) with hS₁
  have hsub : S₁ ⊆ S := inter_subset_left
  have hw₀ : 0 ≤ ℓ.unitGainOn P 𝒳 Y S₁ a' :=
    unitGainOn_nonneg fun x hx ↦ (C.spacing_pos 0).le.trans (ha₀ x (hsub hx))
  have hw : ℓ.unitGainOn P 𝒳 Y S₁ a' ≤ ℓ.unitGainOn P 𝒳 Y S a' :=
    unitGainOn_le (unitGainOn_nonneg fun x hx ↦ (C.spacing_pos 0).le.trans (ha₀ x hx))
      fun x hx hx' ↦ unitGain_le_unitGainOn (hsub hx) hx'
  have hN₀ : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have h₁ := (hI.isUnitRegularOn_gaugeField hD hG h𝒳 hY hL4 h14 heMc hB hv hGc hβ₀ hβ hβ₁ he₀ he ht₀
    ht hJ hh hα₀ hαN hP heb₀ heb hT (hsub.trans hSY) (fun x hx ↦ ha₀ x (hsub hx))
    (fun x hx ↦ h𝒳.spacingAt_chainOldSeq_eq hL (mem_inter.1 hx).2 ▸ ha x (hsub hx))
    (hU.mono (sdiff_subset_sdiff hsub Subset.rfl) le_rfl)
    (hV.mono (inter_subset_inter_right hsub) le_rfl)).mono Subset.rfl
      (max_le_max le_rfl (max_le_max (add_le_add_right (mul_le_mul_of_nonneg_left hw
        (by positivity)) αb) (mul_le_mul_of_nonneg_left hw (le_max_of_le_right (by positivity)))))
  have h₂ := (hD.isUnitRegularOn_gaugeField_far hL4 h14 heMc hG (hD.boxGauge_mem hv.gauge_mem)
    hU).mono Subset.rfl (le_max_left _ (max
      (αb + 10 * (C.L : ℝ) ^ 16 * (1 + 512 * N) * eb * ℓ.unitGainOn P 𝒳 Y S a')
      (max M ((38 + 4608 * N) * e) * ℓ.unitGainOn P 𝒳 Y S a')))
  -- next to a site of `S` outside `𝒲₂ ∪ K₂` all sites are far from `𝒲₂`
  have hfar {y z : Site C.size} (hz : z ∈ S) (hz' : z ∉ S₁) (hyz : dinf y z ≤ 1) :
      y ∉ siteNbhd (ℓ.chainNbhd P.toOperationParams 𝒳 2)
        (9 * C.L ^ eMc * C.L ^ P.oldOrder n) := fun hy ↦ by
    have h : z ∉ ℓ.chainNbhd P.toOperationParams 𝒳 2 := fun h ↦
      hz' (mem_inter.2 ⟨hz, mem_union_left _ h⟩)
    refine hz' (mem_inter.2 ⟨hz, mem_union_right _ (mem_inter.2 ⟨hSY hz, mem_inter.2
      ⟨mem_siteNbhd_of_dinf_le hy hyz ?_, mem_siteNbhd.2 ⟨z, mem_compl.2 h, by simp⟩⟩⟩)⟩)
    rw [mul_assoc]
    omega
  refine ⟨fun x μ ν hμν hp ↦ ?_, fun ⟨μ, x⟩ hb ↦ ?_⟩
  · by_cases h : plaqCorners x μ ν ⊆ S₁
    · exact h₁.plaq_le x μ ν hμν h
    obtain ⟨z, hz, hz'⟩ := not_subset.1 h
    exact h₂.plaq_le x μ ν hμν fun y hy ↦ mem_sdiff.2 ⟨hp hy, hfar (hp hz) hz'
      (dinf_le_one_of_mem_plaqCorners hμν hy hz)⟩
  · obtain ⟨m₁, m₂⟩ := mem_bondsIn.1 hb
    have step := dinf_self_add_unit x μ
    by_cases h : (μ, x) ∈ bondsIn S₁
    · exact h₁.current_le _ h
    refine h₂.current_le _ (mem_bondsIn.2 ?_)
    rw [mem_bondsIn, not_and_or] at h
    rcases h with h | h
    · exact ⟨mem_sdiff.2 ⟨m₁, hfar m₁ h (by simp)⟩,
        mem_sdiff.2 ⟨m₂, hfar m₁ h (by rwa [dinf_comm])⟩⟩
    · exact ⟨mem_sdiff.2 ⟨m₁, hfar m₂ h step⟩, mem_sdiff.2 ⟨m₂, hfar m₂ h (by simp)⟩⟩

end IsThirdPairInside

/-! ### The hypotheses on the first operation -/

variable (ℓ P 𝒳 Y) in
/-- **The hypotheses of `prop:third-pair-base` on the operation of the higher order** (Core): the
small old components `𝒳` with the domain `Y = Y₁`, the third pair `D` with the hypotheses of
`prop:third-pair` and the conclusions of `prop:third-inside`, the gauge field of the base, which is
real and has a small current on `K₂`, and the background `V = U_n^{(0)}` of the term with
`lem:last-test-background`(i).  The numbers are the bound `e` of the fields in the unit `a_h`, which
is a multiple of `𝔢_h`, the constant `t` of the base, `eb` for `𝔢^b`, and `α₀` for the plaquettes
of `U_{h,1/2}`.  Their smallness is a hypothesis of the theorems. -/
structure IsThirdPairOperation {G : GaugeGroup N} (hG : G.LieInput) (eMc : ℕ)
    (β β' t e eb α₀ : ℝ) (cr W₁ V : Config N C.size) (H₁ H₂ y₁ S₀ T₁ A H : Form1 N C.size)
    (v : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ) (w : Site C.size → G.carrier)
    (h₀ : Finset (C.pi n ℓ.ord_le).Idx → GaugeTransform G.carrier (C.cellNum n))
    (D : ThirdPairData N C.toScales) : Prop where
  areSmallOld : ℓ.AreSmallOld P.toOperationParams 𝒳
  isUnionOfComponents : Cubes.IsUnionOfComponents 𝒳 Y
  isThirdPairData : ℓ.IsThirdPairData P 𝒳 Y eMc v A D
  isThirdPairNear : ℓ.IsThirdPairNear P 𝒳 Y T₁ D
  isThirdPairInput : ℓ.IsThirdPairInput P 𝒳 Y G eMc β e W₁ y₁ S₀ T₁ D
  isThirdPairInside : ℓ.IsThirdPairInside P 𝒳 Y G β e cr H₁ H₂ D
  isSecondBoxes : ℓ.IsSecondBoxes P 𝒳 Y β' t D.base h₀ v A
  isLastTestBackground : ℓ.IsLastTestBackgroundOnRegion P 𝒳 Y eb D.half V w H
  isGField_base : IsGField G D.base
  isGField_half : IsGField G D.half
  /-- The current of the gauge field of the base on `K₂` outside `𝒲₂`. -/
  current_le : ∀ z ∈ ℓ.thirdSurface P 𝒳 Y, z ∉ ℓ.chainNbhd P.toOperationParams 𝒳 2 →
    ∀ ν, C.spacing n ^ 3 * ‖current (C.spacing 0 : ℂ) hG D.base ν z‖ ≤ t
  hasThirdPlaquettes : ℓ.HasThirdPlaquettes P 𝒳 Y α₀ D.half
  carrier_le_complexified : G.carrier ≤ G.complexified
  fourteen_le : 14 ≤ C.L ^ eMc
  eMc_add_two_le : eMc + 2 ≤ C.eM
  exponent_nonneg : 0 ≤ β
  exponent_le : β ≤ β'
  exponent_le_one : β ≤ 1
  base_nonneg : 0 ≤ t
  /-- The bound of the base in the unit `a_h`. -/
  spacing_div_mul_le : C.spacing (P.oldOrder n) / C.spacing n * t ≤ e
  plaquettes_nonneg : 0 ≤ α₀
  background_nonneg : 0 ≤ eb

namespace IsThirdPairOperation

variable [NeZero N] {hG : G.LieInput} {β β' t e eb α₀ : ℝ} {cr W₁ V : Config N C.size}
  {H₁ H₂ y₁ S₀ T₁ A H : Form1 N C.size} {v : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
  {w : Site C.size → G.carrier}
  {h₀ : Finset (C.pi n ℓ.ord_le).Idx → GaugeTransform G.carrier (C.cellNum n)}
  {D : ThirdPairData N C.toScales}

omit [NeZero N] in
theorem bound_nonneg (h : ℓ.IsThirdPairOperation P 𝒳 Y hG eMc β β' t e eb α₀ cr W₁ V H₁ H₂ y₁ S₀ T₁
    A H v w h₀ D) : 0 ≤ e :=
  (mul_nonneg (div_nonneg (C.spacing_pos _).le (C.spacing_pos _).le) h.base_nonneg).trans
    h.spacing_div_mul_le

omit [NeZero N] in
/-- **The gauge field `U_R` is real** (Core, `prop:third-pair`). -/
theorem isGField_gaugeField (hGc : IsClosed G.mats)
    (h : ℓ.IsThirdPairOperation P 𝒳 Y hG eMc β β' t e eb α₀ cr W₁ V H₁ H₂ y₁ S₀ T₁ A H v w h₀ D) :
    IsGField G D.gaugeField :=
  ThirdPairData.isGField_gaugeField hGc h.isGField_base h.isGField_half
    (h.isThirdPairData.boxGauge_mem h.isSecondBoxes.gauge_mem) h.isThirdPairInside.surfaceGauge_mem
    (fun μ x ↦ h.isThirdPairData.boxForm_eq ▸ h.isSecondBoxes.secondBoxForm_mem μ x)
    h.isThirdPairInside.surface_mem

end IsThirdPairOperation

variable (ℓ P 𝒳 Y) in
/-- **The hypotheses hold at the trivial configuration**, with every bound. -/
theorem exists_isThirdPairOperation_one (hG : G.LieInput) (hGc : G.carrier ≤ G.complexified)
    (hL : 28 ≤ C.L) (heMc : 1 ≤ eMc) (heMc' : eMc + 2 ≤ C.eM) {β t e eb α₀ : ℝ} (hβ : 0 ≤ β)
    (hβ₁ : β ≤ 1) (ht : 0 ≤ t) (he : C.spacing (P.oldOrder n) / C.spacing n * t ≤ e)
    (heb : 0 ≤ eb) (hα₀ : 0 ≤ α₀) (h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳)
    (hY : Cubes.IsUnionOfComponents 𝒳 Y) :
    ∃ D : ThirdPairData N C.toScales,
      (D.base = 1 ∧ D.third = 1 ∧ D.frameGauge = 1 ∧ D.innerGauge = 1) ∧
      ℓ.IsThirdPairOperation P 𝒳 Y hG eMc β β t e eb α₀ 1 1 1 0 0 0 0 0 0 0 1 (fun _ ↦ 1)
        (fun _ _ ↦ (1 : G.carrier)) D := by
  have he₀ := (mul_nonneg (div_nonneg (C.spacing_pos (P.oldOrder n)).le
    (C.spacing_pos n).le) ht).trans he
  obtain ⟨D, h₁, h₂, -, h₃, hD, hv, hT, hI, hIn, hP⟩ :=
    ℓ.exists_isThirdPairInside_one P 𝒳 Y (eMc := eMc) G hL heMc β β he₀ ht hα₀ h𝒳
  exact ⟨D, ⟨h₁, h₃⟩, {
    areSmallOld := h𝒳
    isUnionOfComponents := hY
    isThirdPairData := hD
    isThirdPairNear := hT
    isThirdPairInput := hI
    isThirdPairInside := hIn
    isSecondBoxes := hv
    isLastTestBackground := by
      rw [h₂]
      exact ℓ.isLastTestBackgroundOnRegion_one P 𝒳 Y heb
    isGField_base := h₁ ▸ fun _ _ ↦ one_mem _
    isGField_half := h₂ ▸ fun _ _ ↦ one_mem _
    current_le := fun z _ _ ν ↦ by
      rw [h₁, current_one]
      simpa using ht
    hasThirdPlaquettes := hP
    carrier_le_complexified := hGc
    fourteen_le := (by omega : 14 ≤ C.L).trans (Nat.le_self_pow (Nat.one_le_iff_ne_zero.1 heMc) _)
    eMc_add_two_le := heMc'
    exponent_nonneg := hβ
    exponent_le := le_rfl
    exponent_le_one := hβ₁
    base_nonneg := ht
    spacing_div_mul_le := he
    plaquettes_nonneg := hα₀
    background_nonneg := heb }⟩

variable (N) in
/-- **The gauge field of the third pair in the units of an operation of a lower order** (Core,
`prop:third-pair-base`, "The plaquettes and the current of `U_R`"): there are `K` and `ρ`, which
depend on `L` and `N` only, such that `U_R` is regular on `S ⊆ Y₁` in units `a'` of at most those of
the old sequence with the constant `α + K (𝔢^b + e) 𝗐_S(a')`, if outside `𝒲₂` the gauge field of
the base, and in `𝒲₂` the background of the term, are regular in these units with the constant
`α`. -/
theorem IsThirdPairOperation.exists_isUnitRegularOn_gaugeField [NeZero N] (L : ℕ) :
    ∃ K > 0, ∃ ρ > 0, ∀ {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
    {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {Y : Finset (C.pi n ℓ.ord_le).Idx} {eMc : ℕ}
    {G : GaugeGroup N} {hG : G.LieInput} {β β' t e eb α₀ α : ℝ} {cr W₁ V : Config N C.size}
    {H₁ H₂ y₁ S₀ T₁ A H : Form1 N C.size} {v : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    {w : Site C.size → G.carrier}
    {h₀ : Finset (C.pi n ℓ.ord_le).Idx → GaugeTransform G.carrier (C.cellNum n)}
    {D : ThirdPairData N C.toScales} {S : Finset (Site C.size)} {a' : Site C.size → ℝ}
    (h : ℓ.IsThirdPairOperation P 𝒳 Y hG eMc β β' t e eb α₀ cr W₁ V H₁ H₂ y₁ S₀ T₁ A H v w h₀ D)
    (hL : 28 ≤ C.L), C.L = L → e ≤ ρ → eb ≤ ρ → α₀ ≤ ρ → 0 ≤ α →
    S ⊆ (C.pi n ℓ.ord_le).unionSites Y → (∀ x ∈ S, C.spacing 0 ≤ a' x) →
    (∀ x ∈ S, a' x ≤ (h.areSmallOld.chainOldSeq hL).spacingAt x) →
    IsUnitRegularOn C.toScales hG (S \ siteNbhd (ℓ.chainNbhd P.toOperationParams 𝒳 2)
      (9 * C.L ^ eMc * C.L ^ P.oldOrder n)) a' α D.base →
    IsUnitRegularOn C.toScales hG (S ∩ ℓ.chainNbhd P.toOperationParams 𝒳 2) a' α V →
    IsUnitRegularOn C.toScales hG S a' (α + K * (eb + e) * ℓ.unitGainOn P 𝒳 Y S a')
      D.gaugeField := by
  obtain ⟨K, hK, ρ, hρ, key⟩ := IsThirdPairInput.exists_isThirdPairBounded N
  have hN : (0 : ℝ) < √N := Real.sqrt_pos.2 (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N))
  have hL₀ : (0 : ℝ) < (L : ℝ) ^ 16 + 1 := by positivity
  set ρ₁ : ℝ := min (1 / (10240 * √N)) (1 / (1024 * √N) / ((L : ℝ) ^ 16 + 1)) with hρ₁
  have hρ₁0 : 0 < ρ₁ := by positivity
  refine ⟨max (10 * (L : ℝ) ^ 16 * (1 + 512 * N)) (max K (38 + 4608 * N)), by positivity,
    min ρ ρ₁, by positivity, ?_⟩
  intro C n ℓ P 𝒳 Y eMc G hG β β' t e eb α₀ α cr W₁ V H₁ H₂ y₁ S₀ T₁ A H v w h₀ D S a' h hL hCL he
    heb hα₀ hα₁ hSY ha₀ ha hU hV
  subst hCL
  have hL1 : (1 : ℝ) ≤ C.L := by exact_mod_cast C.L_pos
  have he₀ := h.bound_nonneg
  have hw₀ := unitGainOn_nonneg (ℓ := ℓ) (P := P) (𝒳 := 𝒳) (Y := Y)
    fun x hx ↦ (C.spacing_pos 0).le.trans (ha₀ x hx)
  -- a number below `ρ₁` times a power of `L` is small
  have small {x : ℝ} (hx₀ : 0 ≤ x) (hx : x ≤ min ρ ρ₁) {k : ℕ} (hk : k ≤ 16) :
      (C.L : ℝ) ^ k * x ≤ 1 / (1024 * √N) := by
    have h₁ : x ≤ 1 / (1024 * √N) / ((C.L : ℝ) ^ 16 + 1) :=
      hx.trans ((min_le_right _ _).trans (min_le_right _ _))
    rw [le_div_iff₀ hL₀, mul_comm] at h₁
    exact (mul_le_mul_of_nonneg_right ((pow_le_pow_right₀ hL1 hk).trans (le_add_of_nonneg_right
      zero_le_one)) hx₀).trans h₁
  have hB := key h.isThirdPairInput h.isGField_base hG (by omega) h.fourteen_le h.eMc_add_two_le
    h.areSmallOld h.isUnionOfComponents h.isThirdPairData h.isThirdPairNear h.isSecondBoxes
    h.exponent_nonneg h.exponent_le h.exponent_le_one h.base_nonneg h.spacing_div_mul_le
    (he.trans (min_le_left _ _))
  refine (h.isThirdPairInside.isUnitRegularOn_gaugeField_of_le_old h.isThirdPairData hG
    h.areSmallOld h.isUnionOfComponents hL h.fourteen_le h.eMc_add_two_le hB h.isSecondBoxes
    h.carrier_le_complexified h.exponent_nonneg h.exponent_le h.exponent_le_one he₀
    (he.trans ((min_le_right _ _).trans (min_le_left _ _))) h.base_nonneg h.spacing_div_mul_le
    h.current_le h.isGField_half h.plaquettes_nonneg (small h.plaquettes_nonneg hα₀ (by norm_num))
    h.hasThirdPlaquettes h.background_nonneg ((small h.background_nonneg heb le_rfl).trans
      (one_div_le_one_div_of_le (by positivity) (by gcongr; norm_num)))
    h.isLastTestBackground hSY ha₀ ha hU hV).mono Subset.rfl ?_
  set K' := max (10 * (C.L : ℝ) ^ 16 * (1 + 512 * N)) (max K (38 + 4608 * N))
  have hK' : 0 ≤ K' := le_max_of_le_left (by positivity)
  have hM : max (K * e) ((38 + 4608 * N) * e) ≤ K' * (eb + e) := by
    rw [← max_mul_of_nonneg _ _ he₀]
    exact mul_le_mul (le_max_right _ _) (le_add_of_nonneg_left h.background_nonneg) he₀ hK'
  have hR : 0 ≤ K' * (eb + e) * ℓ.unitGainOn P 𝒳 Y S a' :=
    mul_nonneg (mul_nonneg hK' (add_nonneg h.background_nonneg he₀)) hw₀
  refine max_le (le_add_of_nonneg_right hR) (max_le (add_le_add_right ?_ α) ?_)
  · refine mul_le_mul_of_nonneg_right ?_ hw₀
    exact mul_le_mul (le_max_left _ _) (le_add_of_nonneg_right he₀) h.background_nonneg hK'
  · exact (mul_le_mul_of_nonneg_right hM hw₀).trans (le_add_of_nonneg_left hα₁)

end Label

end CoreLean.WilsonLoop

end
