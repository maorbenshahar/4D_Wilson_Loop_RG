module

public import CoreLean.WilsonLoop.Core.ChangeOfBaseForms
import CoreLean.WilsonLoop.Core.ChangeOfBaseCurrent
import CoreLean.WilsonLoop.Core.CurrentLocality

/-!
# The site factor and the first averages read from the local data of the change of base

## Main statements

* `EqOnBondsIn.expMul_of_eqOnBondsIn`: the moved configuration on the bonds of a set reads the
  configuration and the field on these bonds.
* `MultiscaleAverages.siteFactor_congr_of_near`, `MultiscaleAverages.firstAverage_congr_of_near`,
  `MultiscaleAverages.firstMovedField_congr_of_near`: the site factor at `Ly`, and the first
  average and the first moved field at the bonds from `y`, read the configuration and the field on
  the bonds of any set which contains the sites within `3h + 1` of `Ly`.
* `ChangeOfBase.Data.local_firstAverages_eq`: if the data of the change of base agree with a
  configuration `U` and a field `A` on the bonds of `X`, then the site factors, the averages of `U`
  and of the moved configuration, and the first moved field of the data are those of `U` and `A`
  at the sites of `S` and next to them.

## Implementation notes

The box of a coarse bond from `y` lies within `3h + 1` fine bonds of `Ly`. At a site next to `S`
the set `X` contains only the sites within `5L` of `Ly`, `L = 2h + 1`, so a collar of radius `6L`
is not available there.

## References

Supplement `lem:change-of-base`, `lem:regular-real-points`, `eq:pull-back`, `lem:moved-average`,
`eq:moved-average-field`. Core `eq:site-factor`, `prop:relative-average`(i), `lem:average`(ii).
-/

@[expose] public section

noncomputable section

open scoped Matrix.Norms.L2Operator

namespace CoreLean

open Blocks LatticePaths LatticeKappa Transports RelativeAverage RegularAverages MultiscaleAverages
open WilsonLoop

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- The moved configurations `e^{iaA}U` and `e^{iaA'}U'` agree on the bonds on which the
configurations and the fields agree. -/
theorem WilsonLoop.EqOnBondsIn.expMul_of_eqOnBondsIn {n : ℕ} [NeZero n] (a : ℂ)
    {X : Finset (Site n)} {U U' : Config N n} {A A' : Form1 N n} (hU : EqOnBondsIn X U U')
    (hA : EqOnBondsIn X A A') : EqOnBondsIn X (expMul a A U) (expMul a A' U') :=
  fun b hb ↦ by simp only [CoreLean.expMul, hU b hb, hA b hb]

namespace MultiscaleAverages

variable {h m k : ℕ} {Y : Finset (Site (nn h m (k + 1) 0))}
  {U U' : Config N (nn h m (k + 1) 0)} {A A' : Form1 N (nn h m (k + 1) 0)}
  {y : Site (nn h m (k + 1) 1)}

/-- **The site factor `v_U(A)(Ly)`** (Core `eq:site-factor`) reads `U` and `A` on the bonds
between the sites within `3h + 1` of `Ly`. -/
theorem siteFactor_congr_of_near (hU : EqOnBondsIn Y U U') (hA : EqOnBondsIn Y A A')
    (hY : ∀ x, dinf x (up h m (k + 1) 0 y) ≤ 3 * h + 1 → x ∈ Y) (a : ℂ) :
    siteFactor U (a • A) (up h m (k + 1) 0 y) h =
      siteFactor U' (a • A') (up h m (k + 1) 0 y) h := by
  refine siteFactor_local (four_mul_add_two_le_nn h m (k + 1) 0 k.succ_pos) fun ν z hz hz' ↦ ?_
  have hb : (ν, z) ∈ bondsIn Y := mem_bondsIn.2
    ⟨hY z (dinf_le_of_inBoxB_up (κ := 0) (.inl hz)),
      hY _ (dinf_le_of_inBoxB_up (κ := 0) (.inl hz'))⟩
  exact ⟨hU _ hb, congrArg (a • ·) (hA _ hb)⟩

/-- **The first average `M(U)` at a bond from `y`** (Core `lem:average`(ii)) reads `U` on the
bonds between the sites within `3h + 1` of `Ly`. -/
theorem firstAverage_congr_of_near (hU : EqOnBondsIn Y U U')
    (hY : ∀ x, dinf x (up h m (k + 1) 0 y) ≤ 3 * h + 1 → x ∈ Y) (μ : Fin 4) :
    firstAverage (fun _ ↦ True) (fun W : GLN ↦ LogM (W : Mat)) U μ
        (y.cast (nn_succ_succ h m k 0)) =
      firstAverage (fun _ ↦ True) (fun W : GLN ↦ LogM (W : Mat)) U' μ
        (y.cast (nn_succ_succ h m k 0)) := by
  rw [firstAverage, firstAverage, Config.cast_apply_cast, Config.cast_apply_cast, Mcfg_LogM,
    Mcfg_LogM]
  exact avgM_local (four_mul_add_two_le_nn h m (k + 1) 0 k.succ_pos) fun ν z hz hz' ↦
    hU (ν, z) (mem_bondsIn.2 ⟨hY z (dinf_le_of_inBoxB_up hz), hY _ (dinf_le_of_inBoxB_up hz')⟩)

/-- **The first moved field `Y_U(A)` at a bond from `y`** (Supplement `eq:moved-average-field`)
reads `U` and `A` on the bonds between the sites within `3h + 1` of `Ly`. -/
theorem firstMovedField_congr_of_near (hU : EqOnBondsIn Y U U') (hA : EqOnBondsIn Y A A')
    (hY : ∀ x, dinf x (up h m (k + 1) 0 y) ≤ 3 * h + 1 → x ∈ Y) (a : ℂ) (μ : Fin 4) :
    firstMovedField U a A μ (y.cast (nn_succ_succ h m k 0)) =
      firstMovedField U' a A' μ (y.cast (nn_succ_succ h m k 0)) := by
  have e : relAvg U (a • A) (up h m (k + 1) 0 y) μ h =
      relAvg U' (a • A') (up h m (k + 1) 0 y) μ h := by
    refine relAvg_local (four_mul_add_two_le_nn h m (k + 1) 0 k.succ_pos) fun ν z hz hz' ↦ ?_
    have hb : (ν, z) ∈ bondsIn Y :=
      mem_bondsIn.2 ⟨hY z (dinf_le_of_inBoxB_up hz), hY _ (dinf_le_of_inBoxB_up hz')⟩
    exact ⟨hU _ hb, congrArg (a • ·) (hA _ hb)⟩
  rw [firstMovedField_apply, firstMovedField_apply, relLog, relLog, e]

end MultiscaleAverages

namespace WilsonLoop.ChangeOfBase.Data

variable {h m k : ℕ} [NeZero h] [NeZero m] {G : GaugeGroup N} {β c : ℝ}

local notation "a₋₁" => Scales.spacing (grid h m (k + 1)) 0
local notation "M₁" => firstAverage (h := h) (m := m) (k := k)
  (fun _ ↦ True) (fun W : GLN ↦ LogM (W : Mat))

/-- **The configurations of the change of base read from local data** (Supplement
`lem:change-of-base` and `eq:pull-back`, for the application in `lem:regular-real-points`). If the
gauge field and the move of the data agree with `U` and `A` on the bonds of `X`, then the moved
configurations agree there; and at the sites of `S` and next to them the site factors `v`, the
averages `M(U)` and `M(e^{ia₋₁A}U)` and the field `Y_U(A)` of `eq:moved-average-field` are those
formed from `U` and `A`. Nothing is asserted at the other sites. -/
theorem local_firstAverages_eq (D : ChangeOfBase.Data (h := h) (m := m) (k := k) G β c)
    (U : Config N (nn h m (k + 1) 0)) (A : Form1 N (nn h m (k + 1) 0))
    (hU : EqOnBondsIn D.X D.U U) (hA : EqOnBondsIn D.X D.A A) :
    EqOnBondsIn D.X D.moved (expMul a₋₁ A U) ∧ ∀ z ∈ D.nbhd,
      D.v z = siteFactor U ((a₋₁ : ℂ) • A) (up h m (k + 1) 0 z) h ∧
      ∀ μ, D.avgU μ z = M₁ U μ z ∧ D.avgMoved μ z = M₁ (expMul a₋₁ A U) μ z ∧
        firstMovedField (h := h) (m := m) (k := k) D.U a₋₁ D.A μ z =
          firstMovedField (h := h) (m := m) (k := k) U a₋₁ A μ z := by
  have hmoved : EqOnBondsIn D.X D.moved (expMul a₋₁ A U) := hU.expMul_of_eqOnBondsIn _ hA
  refine ⟨hmoved, fun z hz ↦ ?_⟩
  have hX (x) (hx : dinf x (up h m (k + 1) 0 z) ≤ 3 * h + 1) : x ∈ D.X :=
    mem_X_of_dinf_le hz (hx.trans (by omega))
  exact ⟨siteFactor_congr_of_near hU hA hX _, fun μ ↦ ⟨firstAverage_congr_of_near hU hX μ,
    firstAverage_congr_of_near hmoved hX μ, firstMovedField_congr_of_near hU hA hX _ μ⟩⟩

end WilsonLoop.ChangeOfBase.Data

end CoreLean
