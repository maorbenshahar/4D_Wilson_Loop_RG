import CoreLean.WilsonLoop.Core.BoxEntryGauge
import CoreLean.WilsonLoop.Core.FreeData

/-!
# The entry gauge for the critical orbit with free data

## Main statement

* `Scales.existsUnique_smul_eq_on_entryBonds` applies Core `lem:box-gauges`(ii) to two
  extensions of the same exterior field. It gives uniqueness in `Scales.boxGauges` from
  agreement on `Scales.entryBonds` alone and bounds every matching transform on
  `Scales.bondsMeeting`.

## Implementation notes

Use the description of the points of the region as a box in the lattice of the cells.
For a free data region this description, with `ℓ = 100 M`, comes from
`CubeSystem.IsFreeDataRegion.exists_pointsIn_eq_box_le`.

## References

* Core, `lem:box-gauges`(ii), `prop:free-data` (the critical orbit).
-/

namespace CoreLean.WilsonLoop.Scales

variable {N : ℕ} {G : GaugeGroup N} {S : Scales} {n : ℕ} {hn : n ≤ S.k}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- **The entry gauge of the extensions in `prop:free-data`**, Core `lem:box-gauges`(ii).
The fields agree outside `bondsMeeting` and have small plaquettes in the planes `0ν` with
a corner in the box. Exactly one gauge of the box makes them agree on `entryBonds`.
For any gauge giving this agreement, the transformed field is within `4ℓ²ε` of the other
on `bondsMeeting`. -/
theorem existsUnique_smul_eq_on_entryBonds {Λ : Finset (Site S.size)}
    {x₀ : Site (S.cellNum n)} {ℓv : Fin 4 → ℕ} {ℓ : ℕ} {ε : ℝ}
    (hℓm : ∀ μ, ℓv μ < S.cellNum n) (hℓ : ∀ μ, ℓv μ ≤ ℓ)
    (hbox : (S.cells n hn).pointsIn Λ = Cubes.box x₀ ℓv)
    {V V' : GField G (S.cellNum n)} (hV : V ∈ GField.extensions (S.bondsMeeting n hn Λ) V')
    (hp : ∀ x ν, 0 < ν → (∃ y ∈ plaqCorners x 0 ν, y ∈ (S.cells n hn).pointsIn Λ) →
      (plaqDev V (x, 0, ν) : ℝ) ≤ ε ∧ (plaqDev V' (x, 0, ν) : ℝ) ≤ ε) :
    (∃! u : S.boxGauges n hn G Λ,
      ∀ b ∈ S.entryBonds n hn Λ, (u • V) b.1 b.2 = V' b.1 b.2) ∧
    ∀ u : S.boxGauges n hn G Λ, (∀ b ∈ S.entryBonds n hn Λ, (u • V) b.1 b.2 = V' b.1 b.2) →
      ∀ b ∈ S.bondsMeeting n hn Λ,
        hs (((((u • V) b.1 b.2 * (V' b.1 b.2)⁻¹ : G.carrier) : GLN) : Mat) - 1) ≤
          4 * (ℓ : ℝ) ^ 2 * ε := by
  have hm (x : Site (S.cellNum n)) : (S.cells n hn).centre x ∈ Λ ↔ x ∈ Cubes.box x₀ ℓv := by
    rw [← hbox]
    exact CubeGrid.mem_pointsIn.symm
  have hb (b : Fin 4 × Site (S.cellNum n)) : b ∈ S.bondsMeeting n hn Λ ↔
      b.2 ∈ Cubes.box x₀ ℓv ∨ b.2 + unit _ b.1 ∈ Cubes.box x₀ ℓv :=
    mem_bondsMeeting.trans (or_congr (hm _) (hm _))
  have he (v : Site (S.cellNum n) → G.carrier) :
      (∀ b ∈ S.entryBonds n hn Λ, V.gauge v b.1 b.2 = V' b.1 b.2) ↔
        ∀ x ∈ Cubes.box x₀ ℓv, V.gauge v 0 (x - unit _ 0) = V' 0 (x - unit _ 0) := by
    constructor
    · intro h x hx
      refine h (0, x - unit _ 0) (mem_entryBonds.2 ⟨rfl, ?_⟩)
      exact (hm (x - unit _ 0 + unit _ 0)).2 (by rwa [sub_add_cancel])
    · intro h b hmem
      obtain ⟨h₀, h'⟩ := mem_entryBonds.1 hmem
      rw [h₀]
      simpa only [add_sub_cancel_right] using h (b.2 + unit _ 0) ((hm _).1 h')
  have off (v : S.boxGauges n hn G Λ) : ∀ y ∉ Cubes.box x₀ ℓv, v.val y = 1 :=
    fun y hy ↦ mem_boxGauges.1 v.2 y (mt (hm y).1 hy)
  constructor
  · obtain ⟨u, ⟨hu, hen⟩, huniq⟩ := V.existsUnique_gauge_eq_on_boxEntry V' x₀ (hℓm 0)
    have hgu : GaugeTransform.ofFun u ∈ S.boxGauges n hn G Λ :=
      mem_boxGauges.2 fun x hx ↦ hu x (mt (hm x).2 hx)
    refine ⟨⟨GaugeTransform.ofFun u, hgu⟩, (he u).2 hen, ?_⟩
    intro v hv
    exact Subtype.ext (GaugeTransform.ext fun x ↦ congrFun
      (huniq v.1 ⟨off v, (he v.1).1 hv⟩) x)
  · intro u hu b h
    have hoff : ∀ μ x, x ∉ Cubes.box x₀ ℓv → x + unit _ μ ∉ Cubes.box x₀ ℓv →
        V μ x = V' μ x := fun μ x hx hy ↦ hV (μ, x) (mt (hb _).1 (not_or.2 ⟨hx, hy⟩))
    rw [hbox] at hp
    exact (GField.hs_gauge_mul_inv_sub_one_le_of_boxEntry hℓm
      (fun μ ↦ Nat.cast_le.mpr (hℓ μ)) hoff hp (off u) ((he u.1).1 hu) ((hb b).1 h)).2

end CoreLean.WilsonLoop.Scales
