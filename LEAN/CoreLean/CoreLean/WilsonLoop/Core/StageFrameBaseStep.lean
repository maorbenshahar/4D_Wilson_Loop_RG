module

public import CoreLean.WilsonLoop.Core.StageFrameSettings

/-!
# Bases for the downward induction in the frame

## Main definitions

`stageFrameParent` is the setting supplying the base, including the second link at stage `N`.

## Main statements

`isNested_stageFrameParent` supplies the two inclusions in place of the impossible
`IsFiner` comparison. `exists_isFlowBase_stageFrame` transfers a link family, ready for
`isLinkArgument_stageLinkArgument`.

## Implementation notes

The comparison uses the explicit domains and works even for a disconnected erosion.
The analytic input is that of `IsNested.exists_isFlowBase`, in particular the collars,
centres and smallness of the family. The bound on the form in the new unit follows
from the old base bound.

## References

Core `lem:stage-frame` (a), `lem:frame-base` (i)–(ii), `lem:chain-link`.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop.Label.AreSmallOld

open SupportField SmallFieldBlocks SequenceIndex

variable {N : ℕ} {G : GaugeGroup N} {C : CubeSystem} {n : ℕ} {ℓ : Label C n}
  {P : OperationParams} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)}
  {X : Finset (C.pi n ℓ.ord_le).Idx} (h𝒳 : ℓ.AreSmallOld P 𝒳)
  (𝔟 : BoundaryParams C G) (hL : 28 ≤ C.L) (hX : X ∈ 𝒳) (Y₂ : Finset (Site C.size))

local notation "R" => stageFrameSetting h𝒳 𝔟 hL hX

/-- The setting of `W^[m+1]` in Core `lem:stage-frame` (a), with `W^[N+1] = W₂`. -/
def stageFrameParent (m : ℕ) : LocalisedSetting C.eM_le_mT 27 𝔟.heMc 27 :=
  if m < P.depth then R (m + 1) else h𝒳.secondSetting 𝔟 hL Y₂

local notation "T" => stageFrameParent h𝒳 𝔟 hL hX Y₂

theorem stageFrameParent_of_lt {m : ℕ} (hm : m < P.depth) : T m = R (m + 1) :=
  ite_eq_left hm

@[simp] theorem stageFrameParent_depth : T P.depth = h𝒳.secondSetting 𝔟 hL Y₂ :=
  ite_eq_right (lt_irrefl _)

/-- The common hole leaves both inclusions intact in each step of Core
`lem:stage-frame` (a). Only the last step uses the inclusion in `Y₂`. -/
theorem isNested_stageFrameParent {m : ℕ} (hm : m ≤ P.depth)
    (hY : m = P.depth → (C.pi n ℓ.ord_le).unionSites X ⊆ Y₂) :
    (R m).IsNested (T m) := by
  have hx := enlargeSites_stageFrameDomain_subset (ℓ := ℓ) (X := X) (hm.trans (Nat.le_succ _))
  rcases hm.eq_or_lt with rfl | h
  · rw [stageFrameParent_depth]
    exact LocalisedSetting.IsNested.of_common_hole (Y₁ := Y₂) (W := ℓ.chainNbhd P 𝒳 2) rfl
      (Y₂ := ℓ.stageFrameDomain P X P.depth) rfl
      (hx.trans (stageFrameDomain_subset.trans (hY rfl)))
      ((C.pi n ℓ.ord_le).subset_enlargeSites 1 _)
      (h𝒳.stageFrameSetting_Ω_subset_secondSetting 𝔟 hL hX (hY rfl) _)
      (h𝒳.stageΩ_subset_chainOldΩ hX _)
  · rw [stageFrameParent_of_lt _ _ _ _ _ h]
    exact LocalisedSetting.IsNested.of_common_hole
      (Y₁ := ℓ.stageFrameDomain P X (m + 1)) (Y₂ := ℓ.stageFrameDomain P X m)
      (W := ℓ.chainNbhd P 𝒳 2) rfl rfl hx ((C.pi n ℓ.ord_le).subset_enlargeSites 1 _)
      (h𝒳.stageFrameSetting_Ω_mono 𝔟 hL hX (Nat.le_succ _)) ((h𝒳 X hX).stageΩ_mono (Nat.le_succ _))

variable [NeZero N] [CompactSpace G.carrier]

/-- Core `lem:stage-frame` (a) from the preceding link family, for both the successive
stages and the last stage. The same base constant works on the entire punctured support.
The gauge is trivial on the determining set and bounded by `K τ` on the support. -/
theorem exists_isFlowBase_stageFrame :
    ∃ c K : ℝ, 0 < c ∧ 1 ≤ K ∧ ∀ {m}, m ≤ P.depth →
      (m = P.depth → (C.pi n ℓ.ord_le).unionSites X ⊆ Y₂) →
      ∀ {ν : FlowNumbers} {B₃ : ℝ}, ν.IsFrameNumbers B₃ c →
      (T m).D'.MinimiserUniquenessHyp 𝔟.hr (T m).Y 𝔟.hG ν.a₀v ν.a₁v B₃ →
      (T m).D'.HasCollar (T m).Y →
      (R m).D'.MinimiserUniquenessHyp 𝔟.hr (R m).Y 𝔟.hG ν.a₀v ν.a₁v B₃ →
      (R m).D'.HasCollar (R m).Y → ∀ {U : GField G C.size} {t : ℝ},
      IsReferenceField (R m) 𝔟.hG t (restrict (R m).X U) → 0 ≤ t → t ≤ c →
      B₃ * (2 * ((C.L : ℝ) ^ 2 * t)) ≤ c → 2 * ((C.L : ℝ) ^ 2 * t) ≤ ν.a₁v →
      (∀ x ∈ (R m).X, ∀ i < (R m).D.toDomSeq.sc x,
        (TransportRule.mean C.toScales 𝔟.hr 𝔟.hG).chainStep 𝔟.hr
          ((restrict (R m).X U).extend 1) i x = 1) →
      ∀ {Z Z₂ : MinimiserCentre G C.toScales},
      (T m).D'.IsRegularCentre 𝔟.hr 𝔟.hG (T m).Y ν.a₀v ν.a₁v Z →
      (R m).IsReferenceCentre 𝔟.hr 𝔟.hG ν (restrict (R m).X U) Z₂ →
      Z₂.bound * Z₂.radius ≤ c →
      ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {Q Qℝ : Set E}
        {V : E → ComplexData N C.toScales} {W : E → Config N C.size} {A : E → Form1 N C.size}
        {g : E → Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ} {τ γ ε : ℝ},
      (T m).IsLinkFamily 𝔟.hr 𝔟.hG ν U Z τ γ ε Q Qℝ V W A g →
      γ ≤ 1 / 32 → 0 ≤ ε → ε ≤ ν.a₁v → B₃ * ε ≤ c →
      2 * ((C.L : ℝ) ^ 2 * (B₃ * ε)) ≤ ν.a₁v → 0 ≤ τ → τ ≤ c → K * τ ≤ ν.radius →
      ∀ p ∈ Q, (R m).IsFlowBase 𝔟.hG ν (restrict (R m).X U) Z₂ τ
        ⟨W p, A p, (R m).D'.centreGauge (g p)⁻¹⟩ ∧
        (∀ x ∈ detB (R m).D'.toDomSeq, (R m).D'.centreGauge (g p)⁻¹ x = 1) ∧
        ∀ x ∈ (R m).Y, ‖(((R m).D'.centreGauge (g p)⁻¹ x : (Matrix (Fin N) (Fin N) ℂ)ˣ) :
          Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ K * τ := by
  obtain ⟨c, K, hc, hK, H⟩ :=
    LocalisedSetting.IsNested.exists_isFlowBase.{_} (G := G) 𝔟.hr 𝔟.hG C.L
  refine ⟨c, K, hc, hK, ?_⟩
  intro m hm hY ν B₃ hν hM hC hM₂ hC₂ U t hU ht htc hBt hta hax Z Z₂ hZ hZ₂ hρ
    E _ _ Q Qℝ V W A g τ γ ε hF hγ hε hεa hBε hBa hτ hτc hKτ p hp
  have hn := h𝒳.isNested_stageFrameParent 𝔟 hL hX Y₂ hm hY
  have hB := H rfl C.two_le_mT hn hν.B₃_nonneg hν.a₀v_nonneg hν.a₀v_le hν.βd_nonneg
    hM hC hM₂ hC₂ hU ht htc hBt hta hax hZ hZ₂ (hZ₂.bound_eq ▸ hν.bound_nonneg)
    hρ hF hγ hε hεa hBε hBa hτ hτc hKτ
    (fun q hq ↦ ((hF.isBaseRep q hq).of_isNested hn hν.βd_nonneg).unitNorm_le)
  obtain ⟨hb, hbound⟩ := hB.1 p hp
  exact ⟨hb, fun _ hx ↦ (R m).D'.centreGauge_eq_one_of_mem_detB _ hx,
    fun x hx ↦ (hbound x hx).2⟩

end CoreLean.WilsonLoop.Label.AreSmallOld
