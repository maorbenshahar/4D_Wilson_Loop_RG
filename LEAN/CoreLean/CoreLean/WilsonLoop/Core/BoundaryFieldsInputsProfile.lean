module

public import CoreLean.WilsonLoop.Core.BoundaryFieldSecond
public import CoreLean.WilsonLoop.Core.BoundaryLayerCutoff
public import CoreLean.WilsonLoop.Core.LinkFieldModulus
public import CoreLean.WilsonLoop.Core.MembershipMovesBoundary

/-!
# `eq:boundary-field-condition` for the first two fields, in the form of the moves

`prop:boundary-fields` (Core) gives the bounds of `𝐇₃` and `𝐇'₂` near the boundaries of `Y₃` and
`Y₂` as `LocalisedSetting.IsBoundarySmall`, in the units of the sequence with which the field is
formed.
`prop:membership-moves` uses them as `Label.AreSmallOld.BoundaryProfile`, in the units of the
settings of the links and with the profile of the new sequence.  This file passes from the first
form to the second, with `c_∂ = 1/1368`.

## Main statements

* `LocalisedSetting.IsBoundarySmall.boundaryProfile`: the passage for any setting.
* `Label.AreSmallOld.boundaryProfile_first`, `Label.AreSmallOld.boundaryProfile_second`: the first
  two conditions on the boundary fields in `Label.AreSmallOld.HasMoveSources`.

## Implementation notes

* **The number `c_∂`** is `1/1368`, the number with which `prop:membership-moves` is proved.  The
  first condition of `eq:boundary-constants` enters through the number `b` of `BoundaryScale`, so
  it is read with `b ≤ ν₁/1368`.
* **The exponent.**  The bounds of the fields have the exponent `β` of the families, and the
  condition has `β_d`.  A modulus with a larger exponent is larger, so `β_d ≤ β` is needed.  The
  families of `LocalisationWalkConstants.IsSupplied` have `β = 1/2`.

## References

* Core `prop:boundary-fields`, `prop:membership-moves`, `eq:boundary-field-condition`,
  `eq:boundary-constants`, `lem:boundary-field-first`, `lem:boundary-field-second`.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks CubeGrid

open scoped Label

variable {N : ℕ} {G : GaugeGroup N} {C : CubeSystem} {n : ℕ} {ℓ : Label C n}
  {P : ROperationParams} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)}
  {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G}
  {ν : FlowNumbers} {r : ℕ → ℝ} {ν₁ β b : ℝ} {Y : Finset (C.pi n ℓ.ord_le).Idx}
  {χ : Site C.size → ℝ} {H : Form1 N C.size}

/-- **From the bounds of `prop:boundary-fields` to `eq:boundary-field-condition`** (Core): let a
field be small near the boundary of `Y` in the units of a sequence, with an exponent `β ≥ β_d` and a
number `b ≤ c_∂ν₁`, `c_∂ = 1/1368`.  Let the setting of a link have near this boundary the units of
that sequence, and domains in those of the new sequence, and let the radii increase up to the scale
`n`.  Then the field satisfies the condition of `prop:membership-moves` in this setting. -/
theorem LocalisedSetting.IsBoundarySmall.boundaryProfile
    {𝔖 : LocalisedSetting C.eM_le_mT 27 𝔫.toBoundaryParams.heMc 27} {f f' T T' : ℕ}
    {hf : f ≤ C.mT} {hf' : f' ≤ C.mT} {𝔗 : LocalisedSetting (S := C.toScales) hf T hf' T'}
    {U U' : Config N C.size}
    (h : 𝔗.IsBoundarySmall β U H ((C.pi n ℓ.ord_le).unionSites Y)
      (7 * (C.L ^ 𝔫.toBoundaryParams.eMc * C.L ^ n)) n b r)
    (hχ : IsLayerCutoff C.toScales 𝔫.toBoundaryParams.eMc 𝔫.toBoundaryParams.M₁ n
      ((C.pi n ℓ.ord_le).unionSites Y) χ)
    (hX : (C.pi n ℓ.ord_le).enlargeSites 1 ((C.pi n ℓ.ord_le).unionSites Y) ⊆ 𝔖.X)
    (hXT : 𝔖.X ⊆ 𝔗.X)
    (hsc : ∀ y ∈ siteNbhd ((C.pi n ℓ.ord_le).unionSites Y)
      (7 * (C.L ^ 𝔫.toBoundaryParams.eMc * C.L ^ n)),
      y ∈ siteNbhd ((C.pi n ℓ.ord_le).unionSites Y)ᶜ
        (7 * (C.L ^ 𝔫.toBoundaryParams.eMc * C.L ^ n)) →
      𝔖.D.toDomSeq.sc y = 𝔗.D.toDomSeq.sc y)
    (hD : ∀ i, 𝔖.D.Ω i ⊆ (h𝒳.chainNewSeq hL).Ω i) (hU : EqOnBondsIn 𝔖.X U' U)
    (hβ₀ : 0 ≤ ν.βd) (hβ : ν.βd ≤ β) (hr₀ : ∀ i ≤ n, 0 ≤ r i) (hr : MonotoneOn r (Set.Iic n))
    (hb₀ : 0 ≤ b) (hb : b ≤ ν₁ / 1368) : h𝒳.BoundaryProfile hL 𝔫 ν r ν₁ Y 𝔖 U' χ H := by
  refine ⟨hχ, fun y _ hy hy' ↦ ?_⟩
  rw [mul_assoc] at hy hy'
  have hsc' := hsc y hy hy'
  have hle : 𝔖.D.toDomSeq.sc y ≤ (h𝒳.chainNewSeq hL).toDomSeq.sc y :=
    ((h𝒳.chainNewSeq hL).toDomSeq.mem_iff y _).1 (hD _ (𝔖.D.toDomSeq.mem_sc y))
  have hn : (h𝒳.chainNewSeq hL).toDomSeq.sc y ≤ n :=
    h𝒳.sc_le_of_Ω_subset hL (D := h𝒳.chainNewSeq hL) (fun _ ↦ subset_rfl) y
  -- the sites which the two numbers read lie in `Y^∼`
  have hin (z) (hz : dinf y z ≤ 2 * C.L ^ 𝔖.D.toDomSeq.sc y + 1) : z ∈ 𝔖.X := by
    obtain ⟨w, hw, hyw⟩ := mem_siteNbhd.1 hy
    refine hX ((C.pi n ℓ.ord_le).siteNbhd_subset_enlargeSites 1 _ (mem_siteNbhd.2 ⟨w, hw, ?_⟩))
    have h₁ := C.nine_mul_add_two_le_pi_side hL 𝔫.toBoundaryParams.eMc_add_two_le ℓ.ord_le
    have h₂ := Nat.pow_le_pow_right C.L_pos (hle.trans hn)
    have h₃ : C.L ^ n ≤ C.L ^ 𝔫.toBoundaryParams.eMc * C.L ^ n :=
      Nat.le_mul_of_pos_left _ (Nat.pow_pos C.L_pos)
    have h₄ := (dinf_triangle z y w).trans (Nat.add_le_add_right ((dinf_comm z y).trans_le hz) _)
    omega
  refine (LocalisedSetting.unit_le_of_sc_le hXT hsc'.le hU hβ₀ hβ hin).trans ((h y hy hy').trans ?_)
  rw [← hsc', DomainSeq.layerProfile, one_div, mul_assoc]
  have h₀ := hr₀ _ (hle.trans hn)
  exact mul_le_mul hb (mul_le_mul (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega))
    (hr (hle.trans hn) hn hle) h₀ (by positivity)) (by positivity) (hb₀.trans hb)

namespace Label.AreSmallOld

variable {Z : ℓ.ChainCentre G}

/-- **`eq:boundary-field-condition` for the first field** (Core, `prop:boundary-fields`), for the
setting of the first link, whose sequence is the new one. -/
theorem boundaryProfile_first
    (h : (h𝒳.firstSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y)).IsBoundarySmall β
      Z.base.toConfig H ((C.pi n ℓ.ord_le).unionSites Y)
        (7 * (C.L ^ 𝔫.toBoundaryParams.eMc * C.L ^ n)) n b r)
    (hχ : IsLayerCutoff C.toScales 𝔫.toBoundaryParams.eMc 𝔫.toBoundaryParams.M₁ n
      ((C.pi n ℓ.ord_le).unionSites Y) χ)
    (hβ₀ : 0 ≤ ν.βd) (hβ : ν.βd ≤ β) (hr₀ : ∀ i ≤ n, 0 ≤ r i) (hr : MonotoneOn r (Set.Iic n))
    (hb₀ : 0 ≤ b) (hb : b ≤ ν₁ / 1368) :
    h𝒳.BoundaryProfile hL 𝔫 ν r ν₁ Y
      (h𝒳.firstSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y))
      ((SupportField.restrict (h𝒳.firstSetting 𝔫.toBoundaryParams hL
        ((C.pi n ℓ.ord_le).unionSites Y)).X Z.base).extend 1).toConfig χ H :=
  h.boundaryProfile hχ subset_rfl subset_rfl (fun _ _ _ ↦ rfl) (fun _ ↦ subset_rfl)
    (SupportField.eqOnBondsIn_toConfig_extend_restrict _ Z.base 1) hβ₀ hβ hr₀ hr hb₀ hb

/-- **`eq:boundary-field-condition` for the second field** (Core, `prop:boundary-fields`), for the
setting of the second link, whose sequence is the old one: the field is formed for the outer part of
the cut sequence, which has the units of the old sequence near the boundary of `Y₂`. -/
theorem boundaryProfile_second (hY : Cubes.IsUnionOfComponents 𝒳 Y) {w : ℕ}
    {hw : w ≤ 𝔫.toBoundaryParams.eMc}
    (h : (LocalisedSetting.ofSeqOn outerWalkSeq[h𝒳, hL, 𝔫.toBoundaryParams, hw]
      univ).IsBoundarySmall β Z.base.toConfig H ((C.pi n ℓ.ord_le).unionSites Y)
        (7 * (C.L ^ 𝔫.toBoundaryParams.eMc * C.L ^ n)) n b r)
    (hχ : IsLayerCutoff C.toScales 𝔫.toBoundaryParams.eMc 𝔫.toBoundaryParams.M₁ n
      ((C.pi n ℓ.ord_le).unionSites Y) χ)
    (hβ₀ : 0 ≤ ν.βd) (hβ : ν.βd ≤ β) (hr₀ : ∀ i ≤ n, 0 ≤ r i) (hr : MonotoneOn r (Set.Iic n))
    (hb₀ : 0 ≤ b) (hb : b ≤ ν₁ / 1368) :
    h𝒳.BoundaryProfile hL 𝔫 ν r ν₁ Y
      (h𝒳.secondSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y))
      ((SupportField.restrict (h𝒳.secondSetting 𝔫.toBoundaryParams hL
        ((C.pi n ℓ.ord_le).unionSites Y)).X Z.base).extend 1).toConfig χ H :=
  h.boundaryProfile hχ subset_rfl (subset_univ _)
    (fun _ h₁ h₂ ↦ (sc_outerWalkSeq (hw := hw) hY h₁ h₂).symm)
    (fun i ↦ chainOldΩ_subset_chainNewΩ i)
    (SupportField.eqOnBondsIn_toConfig_extend_restrict _ Z.base 1) hβ₀ hβ hr₀ hr hb₀ hb

end Label.AreSmallOld

end CoreLean.WilsonLoop
