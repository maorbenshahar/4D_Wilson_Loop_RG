module

public import CoreLean.WilsonLoop.Core.LabelFieldOffSupport
public import CoreLean.WilsonLoop.Core.ThirdPairTrivial

/-!
# The third pair at the boundary of the support

Core, `prop:third-inside`, `prop:third-pair`, and the convention after
`def:successive-sequences`. The two move identities extend to the geometric box.
Near the boundary their forms vanish, so no plaquette estimate off `W⁺` is needed
for the difference of the currents.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop.Label

open Blocks LatticeKappa Transports

variable {N : ℕ} {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
  {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {Y : Finset (C.pi n ℓ.ord_le).Idx}
  {D : ThirdPairData N C.toScales} {G : GaugeGroup N} {β e : ℝ} {cr : Config N C.size}
  {H₁ H₂ : Form1 N C.size}

/-- A site and its three-step neighbourhood are either supported or entirely in layer zero
(Core, `def:density`(i)). -/
theorem supportPlus_or_layer_zero (ℓ : Label C n) (x : Site C.size) :
    (∀ z, dinf x z ≤ 3 → z ∈ ℓ.supportPlus) ∨ (∀ z, dinf x z ≤ 3 → z ∉ ℓ.Ω 1) := by
  by_cases h : ∀ z, dinf x z ≤ 3 → z ∈ ℓ.supportPlus
  · exact .inl h
  push Not at h
  obtain ⟨z, hz, hz'⟩ := h
  right
  intro y hy hy'
  have hm : 0 < C.M := pow_pos C.L_pos _
  have hL : 3 ≤ C.M * C.L := C.three_le_L.trans (Nat.le_mul_of_pos_left _ hm)
  exact hz' (ℓ.mem_supportPlus_of_dinf_le hy' ((dinf_triangle z x y).trans (by
    rw [dinf_comm z x]; omega)))

namespace IsThirdPairInside

variable (h : ℓ.IsThirdPairInside P 𝒳 Y G β e cr H₁ H₂ D)
include h

/-- The first two move identities on the geometric box, including the prescribed bonds. -/
theorem eq_on_region :
    EqOnBondsIn (ℓ.thirdBoxRegion P 𝒳 Y) D.third
      ((expMul (C.spacing 0 : ℂ) H₁ cr).gauge D.innerGauge) ∧
    EqOnBondsIn (ℓ.thirdBoxRegion P 𝒳 Y) cr
      ((expMul (C.spacing 0 : ℂ) H₂ D.half).gauge D.realGauge) := by
  have both (b) (hb : b ∈ bondsIn (ℓ.thirdBoxRegion P 𝒳 Y)) :
      D.third b.1 b.2 = ((expMul (C.spacing 0 : ℂ) H₁ cr).gauge D.innerGauge) b.1 b.2 ∧
      cr b.1 b.2 = ((expMul (C.spacing 0 : ℂ) H₂ D.half).gauge D.realGauge) b.1 b.2 := by
    obtain ⟨h₁, h₂⟩ := mem_bondsIn.1 hb
    by_cases hs : b ∈ bondsIn ℓ.supportPlus
    · obtain ⟨hs₁, hs₂⟩ := mem_bondsIn.1 hs
      have hb' : b ∈ bondsIn (ℓ.thirdBox P 𝒳 Y) := mem_bondsIn.2
        ⟨mem_inter.2 ⟨h₁, hs₁⟩, mem_inter.2 ⟨h₂, hs₂⟩⟩
      exact ⟨h.third_eq b hb', h.real_eq b hb'⟩
    obtain ⟨hx, hy⟩ := notMem_Ω_one_of_notMem_bondsIn_supportPlus hs
    have hx' := mem_sdiff.2 ⟨h₁, hx⟩
    have hy' := mem_sdiff.2 ⟨h₂, hy⟩
    obtain ⟨hx₁, hx₂⟩ := h.gauges_one _ hx'
    obtain ⟨hy₁, hy₂⟩ := h.gauges_one _ hy'
    obtain ⟨hz₁, hz₂⟩ := h.forms_zero b (mem_bondsIn.2 ⟨hx', hy'⟩)
    simpa [Config.gauge, expMul, hx₁, hx₂, hy₁, hy₂, hz₁, hz₂] using h.off_support b hb hs
  exact ⟨fun b hb ↦ (both b hb).1, fun b hb ↦ (both b hb).2⟩

/-- The complex form has values in the complexified Lie algebra on the geometric box. -/
theorem inner_mem_region (b) (hb : b ∈ bondsIn (ℓ.thirdBoxRegion P 𝒳 Y)) :
    H₁ b.1 b.2 ∈ G.lieC := by
  obtain ⟨h₁, h₂⟩ := mem_bondsIn.1 hb
  by_cases hs : b ∈ bondsIn ℓ.supportPlus
  · obtain ⟨hx, hy⟩ := mem_bondsIn.1 hs
    exact h.inner_mem b (mem_bondsIn.2 ⟨mem_inter.2 ⟨h₁, hx⟩, mem_inter.2 ⟨h₂, hy⟩⟩)
  obtain ⟨hx, hy⟩ := notMem_Ω_one_of_notMem_bondsIn_supportPlus hs
  rw [(h.forms_zero b (mem_bondsIn.2 ⟨mem_sdiff.2 ⟨h₁, hx⟩, mem_sdiff.2 ⟨h₂, hy⟩⟩)).1]
  exact GaugeGroup.lie_subset_lieC G.zero_mem_lie

/-- The combined form is zero on the layer-zero bonds of the box. -/
theorem insideForm_zero : EqOnBondsIn (ℓ.thirdBoxRegion P 𝒳 Y \ ℓ.Ω 1)
    (D.insideForm H₁ H₂) 0 := by
  intro b hb
  obtain ⟨h₁, h₂⟩ := h.forms_zero b hb
  simp [ThirdPairData.insideForm, twiceMovedForm, AdF1, movedForm_apply, h₁, h₂,
    CoreLean.psi, Ad]

/-- The configuration with both moves applied is unchanged on layer-zero bonds. -/
theorem twice_eq : EqOnBondsIn (ℓ.thirdBoxRegion P 𝒳 Y \ ℓ.Ω 1)
    ((expMul (C.spacing 0 : ℂ) H₁ ((expMul (C.spacing 0 : ℂ) H₂ D.half).gauge
      D.realGauge)).gauge fun z ↦ (D.realGauge z)⁻¹) D.half := by
  intro b hb
  obtain ⟨h₁, h₂⟩ := h.forms_zero b hb
  obtain ⟨hx, hy⟩ := mem_bondsIn.1 hb
  simp [expMul, Config.gauge, h₁, h₂, (h.gauges_one _ hx).2, (h.gauges_one _ hy).2]

end IsThirdPairInside

end CoreLean.WilsonLoop.Label
