module

public import CoreLean.WilsonLoop.Core.StageFrameInductionRun
public import CoreLean.WilsonLoop.Core.StageFrameSourcesGauge

/-!
# Sources of the links constructed in the frame

## Main definitions

`StageRowEstimates` tests the two fields at their support sites and the exponents
on nonzero rows. `StageBlockEstimates` tests the sources on determining blocks.

## Main statements

`IsStageFrameRun.isStageFieldSource` and `IsStageFrameRun.isStageGaugeSource`
give the two sources in Core `lem:stage-frame` (ii). The frame product satisfies
the configuration identity and `IsStageFrameBounds`.

## Implementation notes

The unit norm uses the full reference configuration. The gauge comparison uses
the base gauge times the inverse of the gauge of the new flow, in that order.

## References

Core `lem:stage-frame` (i)–(ii), `eq:flow`, `lem:product`, `prop:third-configuration`.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop.Label.AreSmallOld

open Blocks SmallFieldBlocks LocalisedSetting SupportField

variable {N : ℕ} {G : GaugeGroup N} {E : Type}
variable [NeZero N] [CompactSpace G.carrier] [NormedAddCommGroup E] [NormedSpace ℂ E]
  {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
  {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {X : Finset (C.pi n ℓ.ord_le).Idx}
  {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳} {hL : 28 ≤ C.L}
  {𝔫 : StageNumbers C G} {hX : X ∈ 𝒳} {ν : FlowNumbers}
  {Cl Cfl cg : ℝ} {Cβ : ℝ → ℝ} {U : GField G C.size} {Q Qℝ : Set E}
  {c : ℕ → E → Config N C.size} {W₂ : E → Config N C.size}
  {D : ℕ → StageFrameData G C.toScales E}

local notation "Rₘ" => stageFrameSetting h𝒳 (StageNumbers.toBoundaryParams 𝔫) hL hX
local notation "Yₘ" => Label.stageFrameDomain ℓ (ROperationParams.toOperationParams P) X

local notation "hole" => Label.chainNbhd ℓ (ROperationParams.toOperationParams P) 𝒳 2
local notation "ord" => OperationParams.oldOrder (ROperationParams.toOperationParams P) n
local notation "σ" => C.M * C.R (ord + 1) * C.L ^ (ord + 1)
local notation "old" => chainOldSeq h𝒳 hL
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

variable (H : h𝒳.IsStageFrameRun hL 𝔫 hX ν Cl Cfl cg Cβ U Q Qℝ c W₂ D)
  {p : E} {x : Site C.size} {B η ϑ δn δmax A K d₀ : ℝ} {δ' d : ℕ → ℝ}

include H in
/-- In the ordinary step of `lem:stage-frame` (a) the next base is represented
on the whole smaller field domain by the continuation of the parent link. -/
theorem IsStageFrameRun.continuation (hp : p ∈ Q) {m : ℕ} (hm : m < P.depth) :
    ∃ A : Form1 N C.size, EqOnBondsIn (Rₘ m).X ((D m).base p).config
      (expMul (C.spacing 0 : ℂ) A U.toConfig) := by
  have hn := h𝒳.isNested_stageFrameParent 𝔫.toBoundaryParams hL hX ∅ hm.le
    (fun he ↦ (hm.ne he).elim)
  rw [stageFrameParent_of_lt _ _ _ _ _ hm] at hn
  have h := H.state _ hm
  unfold StageFrameData.State at h
  rw [H.parent m hm p hp]
  exact h.continuation hn hp

include hL in
/-- All observation sites of `lem:stage-frame` (ii) are in every punctured support
when the deleted layers fit within one side of the coarse partition. -/
theorem mem_stageFrameSupport_of_far (hm : P.depth + 2 ≤ C.R n)
    (hx : x ∈ siteNbhd (ℓ.componentInterior X 2) (3 * C.L ^ n))
    (hfar : ∀ z ∈ hole, σ ≤ 2 * dinf x z) (m : ℕ) :
    x ∈ ℓ.stageFrameSupport P.toOperationParams 𝒳 X m := by
  obtain ⟨y, hy, hd⟩ := mem_siteNbhd.1 hx
  have hM : C.L ≤ C.M := Nat.le_self_pow (by have := C.eM₂_add_two_le; omega) _
  have hR : 0 < C.R n := pow_pos C.L_pos _
  have hR' : 0 < C.R (ord + 1) := pow_pos C.L_pos _
  have hM' : 0 < C.M := C.L_pos.trans_le hM
  refine mem_sdiff.2 ⟨?_, fun h ↦ ?_⟩
  · by_contra h
    have h₁ := distGE_stageFrameDomain (ℓ := ℓ) (X := X) (P := P.toOperationParams)
      (m := m) ((Nat.sub_le ..).trans hm) y hy x (mem_compl.2 h)
    have h₂ : 3 < C.M * C.R n := lt_of_lt_of_le (by omega : 3 < C.M)
      (Nat.le_mul_of_pos_right _ hR)
    rw [dinf_comm] at h₁
    exact (Nat.mul_lt_mul_of_pos_right h₂ (pow_pos C.L_pos n)).not_ge
      (h₁.trans ((Nat.sub_le ..).trans hd))
  · have hz := hfar x h
    rw [dinf_self, mul_zero] at hz
    exact (show 0 < σ by have := C.L_pos; positivity).not_ge hz

variable (h𝒳 hL 𝔫 hX ν Cl Cfl U D p x B η ϑ δn δ' d₀ d) in
/-- Local hypotheses for (ii) on the inputs of the links in (i). No bound on
the output fields is required. The two field costs include the spatial losses. -/
structure StageRowEstimates : Prop where
  strips : ∀ m ≤ P.depth, ∃ u v : ℝ, 0 ≤ u ∧ 0 ≤ v ∧ 2 * Cfl * (u + Cl * v) ≤ η ∧
    (∀ y ∈ (Rₘ m).plusSites, Real.exp (-ν.rate * (Rₘ m).D'.siteDist x y) *
      unitNorm ((restrict (Rₘ m).X U).extend 1).toConfig ((D m).inner p)
        ((Rₘ m).D.spacingAt y) y ≤ u) ∧
    ∀ y ∈ (Rₘ m).boundarySites n (Yₘ m), Real.exp (-ν.rate * (Rₘ m).D'.siteDist x y) *
      unitNorm ((restrict (Rₘ m).X U).extend 1).toConfig ((D m).outer p)
        ((Rₘ m).D.spacingAt y) y ≤ v
  ordinary : ∀ m < P.depth, ∀ i hi, ∀ b ∈ (Rₘ m).D'.layerBonds i hi,
    b ∈ C.bondsWithin i hi (Rₘ m).Y → (D m).exponent p i b.1 b.2 ≠ 0 → i = ord + m ∧
    d (ord + m) ≤ (Rₘ m).D'.siteDist x ((C.cells i hi).centre b.2) ∧
    ‖(D m).exponent p i b.1 b.2‖ ≤ B * δ' (ord + m)
  box : ∀ i hi, ∀ b ∈ (Rₘ P.depth).D'.layerBonds i hi,
    b ∈ C.bondsWithin i hi (Rₘ P.depth).Y → (D P.depth).exponent p i b.1 b.2 ≠ 0 →
    d₀ - 1 ≤ (Rₘ P.depth).D'.siteDist x ((C.cells i hi).centre b.2) ∧
    ‖(D P.depth).exponent p i b.1 b.2‖ ≤ B * (δn + ϑ * (C.spacing i / C.spacing n))

include H in
/-- Part (ii) of `lem:stage-frame`, field source at an observation site, over
all stages including those whose index is below the observation layer. -/
theorem IsStageFrameRun.isStageFieldSource (hp : p ∈ Q)
    (hm : P.depth + 2 ≤ C.R n) (hl : 0 ≤ Cl) (hf : 0 ≤ Cfl)
    (hx : x ∈ siteNbhd (ℓ.componentInterior X 2) (3 * C.L ^ n))
    (hfar : ∀ z ∈ hole, σ ≤ 2 * dinf x z)
    (hs : h𝒳.StageRowEstimates hL 𝔫 hX ν Cl Cfl U D p x B η ϑ δn d₀ δ' d) :
    h𝒳.IsStageFieldSource hL 𝔫 hX x (2 * Cfl) B η ν.rate ϑ δn δ' d₀ d
      (fun m ↦ (D m).exponent p)
      (fun m ↦ unitNorm U.toConfig ((D m).field p) ((Rₘ m).D.spacingAt x) x) := by
  refine ⟨?_, hs.ordinary, hs.box⟩
  intro m hi
  have hy : x ∈ (Rₘ m).Y := mem_stageFrameSupport_of_far (hL := hL) hm hx hfar m
  obtain ⟨u, v, hu, hv, huv, h₁, h₂⟩ := hs.strips m hi
  have h := H.state m hi
  unfold StageFrameData.State at h
  rw [← (Rₘ m).unitNorm_congr_of_mem_plusSites (eqOnBondsIn_toConfig_extend_restrict _ U 1)
    _ _ ((Rₘ m).Y_subset_plusSites hy)]
  refine (h.field p hp x hy).trans ?_
  have h₃ := (weightedUnitNorm_le_iff hu).2 h₁
  have h₄ := (unitNormOn_le_iff hv).2 h₂
  rw [mul_add, add_comm]
  exact add_le_add le_rfl ((mul_le_mul_of_nonneg_left (add_le_add h₃
    (mul_le_mul_of_nonneg_left h₄ hl)) (by positivity)).trans huv)

variable {u v : (Matrix (Fin N) (Fin N) ℂ)ˣ} {b : ℝ}

variable (h𝒳 hL 𝔫 hX ν cg U D p A η δmax u v b) in
/-- The input transformation at the new centre agrees with the preceding
transformation times the base gauge. The full flow source is tested throughout
the block of the observation point, which may change with the stage. -/
structure StageBlockEstimates : Prop where
  blocks : ∃ (z : ℕ → Site C.size) (κ : ℕ → GLN), κ 0 = u ∧ κ (P.depth + 1) = v ∧
    ∀ m ≤ P.depth, z m ∈ (Rₘ m).Y ∧ κ m = (D m).gauge (Rₘ m) p (z m) ∧
      (D m).transform p (bc (Rₘ m).D'.toDomSeq (z m)) *
        (D m).maps.factor ((D m).argument p) (bc (Rₘ m).D'.toDomSeq (z m)) =
          κ (m + 1) * ((D m).base p).gauge (z m) ∧
      ∃ r : ℝ, 0 ≤ r ∧ cg * r ≤ 1 / 2 ∧
        2 * (cg * r) ≤ A * (if m < P.depth then δmax else b) + η ∧
        ∀ w ∈ (Rₘ m).Y, bc (Rₘ m).D'.toDomSeq w = bc (Rₘ m).D'.toDomSeq (z m) →
          (Rₘ m).weightedUnitNorm ν.rate ((restrict (Rₘ m).X U).extend 1).toConfig
            ((D m).maps.move ((D m).argument p)) w +
          (Rₘ m).dataNorm ν.rate ((D m).maps.exponent ((D m).argument p)) w ≤ r

include H in
/-- The right factors of the successive gauges of `lem:stage-frame` (ii) are small
by the third inequality of `eq:flow` on their respective blocks. -/
theorem IsStageFrameRun.isStageGaugeSource (hp : p ∈ Q) (hc : 0 ≤ cg)
    (hs : h𝒳.StageBlockEstimates hL 𝔫 hX ν cg U D p η δmax A u v b) :
    IsStageGaugeSource u v P.depth A b δmax η := by
  obtain ⟨z, κ, h₀, hN, h⟩ := hs.blocks
  have step (m) (hm : m ≤ P.depth) :
      ‖(((κ (m + 1))⁻¹ * κ m : GLN) : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤
        A * (if m < P.depth then δmax else b) + η := by
    obtain ⟨hz, hk, he, r, hr, hs', ha, hw⟩ := h m hm
    have hstate := H.state m hm
    unfold StageFrameData.State at hstate
    rw [hk, StageFrameData.gauge, linkGauge, he, mul_assoc, inv_mul_cancel_left]
    exact ((hstate.flow p hp).norm_stageGaugeFactor_sub_one_le hz hc hr hs' hw).trans ha
  refine ⟨κ, h₀, hN, fun m hm ↦ ?_, ?_⟩
  · simpa only [ite_eq_left hm] using step m hm.le
  · simpa only [ite_eq_right (lt_irrefl _)] using step P.depth le_rfl

variable {Y : Finset (C.pi n ℓ.ord_le).Idx → ℕ → Form1 N C.size}
  {k₂ : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
  {kX : Finset (C.pi n ℓ.ord_le).Idx → Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
  {w : Finset (C.pi n ℓ.ord_le).Idx → ℝ}
  {D₀ : Finset (C.pi n ℓ.ord_le).Idx → Site C.size → ℝ}
  {d' : Finset (C.pi n ℓ.ord_le).Idx → Site C.size → ℕ → ℝ}

local notation "r₉" => 9 * C.L ^ (CubeTestParams.eMc
  (BoundaryParams.toCubeTestParams (StageNumbers.toBoundaryParams 𝔫))) * C.L ^ ord

include H in
/-- The field estimate of (ii) before changing the remainder. In particular the
contribution for `j < l` still carries its exponential. -/
theorem IsStageFrameRun.product_le (hp : p ∈ Q) (hY : ∀ m ≤ P.depth, Y X m = (D m).field p)
    (hm : P.depth + 2 ≤ C.R n) (hl : 0 ≤ Cl) (hf : 0 ≤ Cfl)
    (hx : x ∈ siteNbhd (ℓ.componentInterior X 2) (3 * C.L ^ n))
    (hfar : ∀ z ∈ hole, σ ≤ 2 * dinf x z)
    (hs : h𝒳.StageRowEstimates hL 𝔫 hX ν Cl Cfl U D p x B η ϑ δn d₀ δ' d)
    (hδ : 0 ≤ ν.rate) (hlog : 8 * Real.log C.L ≤ ν.rate * (27 * (C.L : ℝ) ^ 𝔫.cubeTest.eMc))
    (hB : 0 ≤ B) (hη : 0 ≤ η) (ht : 0 ≤ ϑ) (hn : 0 ≤ δn)
    (he : ∀ j ∈ Ico ord n, 0 ≤ δ' j)
    (hK : 2 * (2 * Cfl) * (B * stageScaleLoss C.L ν.rate) ≤ K)
    (hw : 2 * (P.depth + 1) * η ≤ w X)
    (hc : stageFieldSum C ord n K ν.rate ϑ δn δ' (ℓ.toDomainSeq.toDomSeq.sc x)
      ((old).spacingAt x) d₀ d (w X) ≤ 1 / 10000) :
    unitNorm U.toConfig (stageFrameProduct (ℓ := ℓ) P Y X) (ℓ.toDomainSeq.spacingAt x) x ≤
      stageFieldSum C ord n K ν.rate ϑ δn δ' (ℓ.toDomainSeq.toDomSeq.sc x)
        ((old).spacingAt x) d₀ d (w X) := by
  have h := H.isStageFieldSource hp hm hl hf hx hfar hs
  refine h.unitNorm_stageFrameProduct_le U.isGField_toConfig ?_ hx hδ hlog (by positivity)
    hB hη ht hn he hK hw hc
  intro m hi
  rw [hY m hi]
  exact le_rfl

include H in
/-- The configuration identity in (ii) on all bonds of the zeroth stage. Only
the product chart bound is needed on this larger set of observation sites. -/
theorem IsStageFrameRun.product_config (hp : p ∈ Q)
    (hY : ∀ m ≤ P.depth, Y X m = (D m).field p)
    (hs : ∀ x ∈ ℓ.stageFrameSupport P.toOperationParams 𝒳 X 0,
      ((List.range (P.depth + 1)).map (h𝒳.stageInLabelUnit hL hX x
        (fun m ↦ unitNorm U.toConfig ((D m).field p) ((Rₘ m).D.spacingAt x) x))).sum ≤
          1 / 20000) :
    EqOnBondsIn (ℓ.stageFrameSupport P.toOperationParams 𝒳 X 0) (c 0 p)
      ((expMul (C.spacing 0 : ℂ) (stageFrameProduct (ℓ := ℓ) P Y X)
        (W₂ p)).gauge ((D 0).gauge (Rₘ 0) p)) := by
  let W (m : ℕ) := if m ≤ P.depth then (D m).config p else W₂ p
  have hW (m) (hm : m ≤ P.depth) :
      EqOnBondsIn (ℓ.stageFrameSupport P.toOperationParams 𝒳 X m)
        (W m) (expMul (C.spacing 0 : ℂ) (Y X m) (W (m + 1))) := by
    simp only [W, ite_eq_left hm, hY m hm, (H.step hp hm).1]
    exact fun _ _ ↦ rfl
  have hc : EqOnBondsIn (ℓ.stageFrameSupport P.toOperationParams 𝒳 X 0) (c 0 p)
      ((W 0).gauge ((D 0).gauge (Rₘ 0) p)) := by
    simpa only [W, ite_eq_left (Nat.zero_le _)] using (H.step hp (Nat.zero_le _)).2
  rw [show W₂ p = W (P.depth + 1) by simp [W]]
  refine stageFrameProduct_config (h𝒳 := h𝒳) (hL := hL) (hX := hX)
    U.isGField_toConfig hW hc ?_
  exact fun x hx ↦ ⟨_, fun m hm ↦ by rw [hY m hm]; exact le_rfl, hs x hx⟩

include H in
/-- Transfer (ii) to the interface of `prop:third-configuration`. Only this
truncated version spends `K N δmax` and uses `7/8` of the ordinary distances. -/
theorem IsStageFrameRun.isStageFrameBounds (hp : p ∈ Q)
    (hY : ∀ m ≤ P.depth, Y X m = (D m).field p)
    (hk : kX X = (D 0).gauge (Rₘ 0) p)
    (hm : P.depth + 2 ≤ C.R n) (hl : 0 ≤ Cl) (hf : 0 ≤ Cfl) (hg : 0 ≤ cg)
    (hδ : 0 ≤ ν.rate) (hlog : 8 * Real.log C.L ≤ ν.rate * (27 * (C.L : ℝ) ^ 𝔫.cubeTest.eMc))
    (hB : 0 ≤ B) (hη : 0 ≤ η) (ht : 0 ≤ ϑ) (hn : 0 ≤ δn) (hmax : 0 ≤ δmax)
    (hs : ∀ j < n, 0 ≤ δ' j) (hs' : ∀ j ∈ Ico ord n, δ' j ≤ δmax)
    (hK : 2 * (2 * Cfl) * (B * stageScaleLoss C.L ν.rate) ≤ K) (hA : 2 * A ≤ K)
    (hw : 2 * (P.depth + 1) * η ≤ w X)
    (hc : K * (δn + ϑ + P.depth * δmax) + w X ≤ 1 / 10000)
    (hfield : ∀ x ∈ siteNbhd (ℓ.componentInterior X 2) (3 * C.L ^ n),
      (∀ z ∈ hole, σ ≤ 2 * dinf x z) → 0 ≤ D₀ X x ∧ (∀ j ∈ Ico ord n, 0 ≤ d' X x j) ∧
        h𝒳.StageRowEstimates hL 𝔫 hX ν Cl Cfl U D p x B η ϑ δn (D₀ X x) δ' (d' X x))
    (hgauge : ∀ y ∈ detB ℓ.toDomainSeq.toDomSeq,
      y ∈ siteNbhd (ℓ.componentInterior X 2) (3 * C.L ^ n) → y ∉ siteNbhd hole r₉ →
      (∀ z ∈ hole, σ ≤ 2 * dinf y z) →
      h𝒳.StageBlockEstimates hL 𝔫 hX ν cg U D p η δmax A ((D 0).gauge (Rₘ 0) p y)
        (k₂ (bc (old).toDomSeq y))
        (δn + (old).spacingAt y / C.spacing n * Real.exp (-(1 / 2) * ν.rate * D₀ X y) * ϑ)) :
    h𝒳.IsStageFrameBounds hL 𝔫 (stageFrameProduct (ℓ := ℓ) P Y) k₂ kX
      (fun Z y ↦ (k₂ (bc (old).toDomSeq y))⁻¹ * kX Z y) K ν.rate ϑ δn δmax δ'
      (fun Z ↦ w Z + K * (P.depth * δmax)) D₀ (fun Z x j ↦ 7 / 8 * d' Z x j) U.toConfig X := by
  apply HasStageProductSources.isStageFrameBounds (hX := hX) U.isGField_toConfig
  refine hasStageProductSources_of_stageSources hδ hlog (by positivity) hB hη ht hn hmax
    hs hs' hK hA hw hc ?_ ?_
  · intro x hx hfar
    obtain ⟨hd, hd', h⟩ := hfield x hx hfar
    refine ⟨hd, hd', _, _, H.isStageFieldSource hp hm hl hf hx hfar h, ?_⟩
    intro m hi
    rw [hY m hi]
    exact le_rfl
  · intro y hy hx hr hfar
    rw [hk]
    exact H.isStageGaugeSource hp hg (hgauge y hy hx hr hfar)

end CoreLean.WilsonLoop.Label.AreSmallOld
