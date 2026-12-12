import CoreLean.KindsBlockNorm
import CoreLean.LocalUnitsEnvelopes
import CoreLean.WilsonLoop.Core.BlockSeminorm
import CoreLean.WilsonLoop.Core.StepData

/-!
# The block norms of the sources, the fields and the data — `def:block-bounds`

Upstream's concrete kinds of objects (`CoreLean/WalkLemmaStatements.lean`,
`CoreLean/UnitWalksStatement.lean`): the data on the layers (`dataKind`, `def:block-bounds`(iii)),
the sources (`sourceKind`, `sourceKind1`, `def:block-bounds`(i)), the fields (`fieldKind`,
`fieldKind1`, `def:block-bounds`(ii)), the data on `𝐁` (`pointDataKind`) and the fields with their
Laplacians (`fieldLapKind`, `def:divergence-kinds`(v)).  This file proves for them the properties
of `Core/BlockSeminorm.lean` which the statements on operators with parameters
(`lem:walk-expansion-parameters`) take, as far as they are proved here: the block norms of
`dataKind`, `sourceKind1` and `fieldKind1` are continuous seminorms (maxima of norms and of Hölder
moduli, on finite-dimensional spaces); for every kind above the restrictions `1_X` are compatible
with the inclusions and the gauge transformations act by continuous linear maps (the adjoint action
at a site); and the block norms of `dataKind` and `sourceKind1`, which do not depend on the
configuration, have locally uniform constants.  Locally uniform constants for the kinds of fields,
and every property of `divKind`, are not proved yet.

## Main statements

* `dataKind_isContinuousBlockSeminorm`, `sourceKind1_isContinuousBlockSeminorm`,
  `fieldKind1_isContinuousBlockSeminorm`.
* `dataKind_restCompat`, `sourceKind1_restCompat`, `fieldKind1_restCompat`, and the same for
  `sourceKind`, `fieldKind`, `pointDataKind`, `fieldLapKind`.
* `dataKind_isLinearAction`, `sourceKind1_isLinearAction`, `fieldKind1_isLinearAction`, and the
  same for `sourceKind`, `fieldKind`, `pointDataKind`, `fieldLapKind`.
* `dataKind_isLocallyUniform`, `sourceKind1_isLocallyUniform`.
* `localHolder_add_le`: the local Hölder modulus is subadditive.

## References

* Core, `def:block-bounds`, `def:divergence-kinds`, `lem:walk-expansion-parameters`.
-/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WalkFamilies

open Lattices SeqDom SequenceAverages WalkLocal

variable {N : ℕ} {S : SeqDom}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)

/-! ### The block norms -/

section BlockNorms

variable [NeZero N]

/-- The supremum of a family of numbers each bounded by a sum is at most the sum of the suprema of
the two families, these being bounded and nonnegative. -/
theorem sSup_le_sSup_add_sSup {α : Type*} {P : α → Prop} {g g₁ g₂ : α → ℝ}
    (hb₁ : BddAbove {t | ∃ a, P a ∧ t = g₁ a}) (hb₂ : BddAbove {t | ∃ a, P a ∧ t = g₂ a})
    (h₁ : ∀ a, 0 ≤ g₁ a) (h₂ : ∀ a, 0 ≤ g₂ a) (h : ∀ a, P a → g a ≤ g₁ a + g₂ a) :
    sSup {t | ∃ a, P a ∧ t = g a} ≤
      sSup {t | ∃ a, P a ∧ t = g₁ a} + sSup {t | ∃ a, P a ∧ t = g₂ a} := by
  refine Real.sSup_le (fun t ⟨a, ha, ht⟩ ↦ ht ▸ (h a ha).trans (add_le_add
    (le_csSup hb₁ ⟨a, ha, rfl⟩) (le_csSup hb₂ ⟨a, ha, rfl⟩))) (add_nonneg ?_ ?_)
  · exact Real.sSup_nonneg fun t ⟨a, _, ht⟩ ↦ ht ▸ h₁ a
  · exact Real.sSup_nonneg fun t ⟨a, _, ht⟩ ↦ ht ▸ h₂ a

/-- **The local Hölder modulus is subadditive**: `[F + F']_{β;y} ≤ [F]_{β;y} + [F']_{β;y}`. -/
theorem localHolder_add_le {ι : Type*} [Finite ι] (U : Config N (SequenceAverages.N0 S)) (β : ℝ)
    (F F' : ι → Fine → Mat) (y : WalkLocal.Bp S) :
    localHolder U β (F + F') y ≤ localHolder U β F y + localHolder U β F' y := by
  refine Real.sSup_le (fun t ⟨j, x, x', γ, hx, hx', hne, hγ, ht⟩ ↦ ht ▸ ?_)
    (add_nonneg (localHolder_nonneg U β F y) (localHolder_nonneg U β F' y))
  have hw : 0 ≤ ((Blocks.d1 x x' : ℝ) / WalkLocal.aB S y) ^ (-β) :=
    Real.rpow_nonneg (div_nonneg (Nat.cast_nonneg _) (WalkLocal.aB_pos S y).le) _
  have e : Ad (U.hol γ) ((F + F') j x') - (F + F') j x =
      (Ad (U.hol γ) (F j x') - F j x) + (Ad (U.hol γ) (F' j x') - F' j x) := by
    simp only [Pi.add_apply, Ad_add]; abel
  rw [e]
  refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) hw).trans ?_
  rw [mul_add]
  exact add_le_add (le_csSup (localHolder_set_finite U β F y).bddAbove ⟨j, x, x', γ, hx, hx', hne,
    hγ, rfl⟩) (le_csSup (localHolder_set_finite U β F' y).bddAbove ⟨j, x, x', γ, hx, hx', hne,
    hγ, rfl⟩)

/-- **The block norms of the data are continuous seminorms.** -/
theorem dataKind_isContinuousBlockSeminorm :
    (dataKind (N := N) S).IsContinuousBlockSeminorm :=
  (WilsonLoop.dataKind_isBlockSeminorm S).isContinuousBlockSeminorm

/-- **The block norms of the sources are seminorms** (`def:block-bounds`(i):
`max_{x ∈ Δ(y)}|f(x)|`). -/
theorem sourceKind1_isBlockSeminorm : (sourceKind1 (N := N) (S := S)).IsBlockSeminorm where
  toIsBlockNorm := sourceKind1_isBlockNorm
  add_le _ f g _ := sSup_le_sSup_add_sSup (bdd_of_finset _ _) (bdd_of_finset _ _)
    (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _) fun x _ ↦ norm_add_le
      (fun i ↦ f i x) (fun i ↦ g i x)

theorem sourceKind1_isContinuousBlockSeminorm :
    (sourceKind1 (N := N) (S := S)).IsContinuousBlockSeminorm :=
  sourceKind1_isBlockSeminorm.isContinuousBlockSeminorm

/-- **The block norms of the fields are seminorms** (`def:block-bounds`(ii): `N_y(u)`, a maximum
of the values, the covariant differences and their local Hölder moduli). -/
theorem fieldKind1_isBlockSeminorm (β : ℝ) : (fieldKind1 (N := N) (S := S) β).IsBlockSeminorm where
  toIsBlockNorm := fieldKind1_isBlockNorm β
  add_le U u u' y := by
    have hD : ∀ (j : Fin 4 × Fin 4) x, Dfw (a0 S : ℂ) U j.2 ((u + u') j.1) x =
        Dfw (a0 S : ℂ) U j.2 (u j.1) x + Dfw (a0 S : ℂ) U j.2 (u' j.1) x := fun j x ↦ by
      simp only [Dfw, Pi.add_apply, Ad_add, smul_sub, smul_add]; abel
    have hsp : 0 ≤ (a0 S * aB S y)⁻¹ := inv_nonneg.2 (mul_pos (a0_pos S) (aB_pos S y)).le
    change _ + localHolder U β (fun j : Fin 4 × Fin 4 ↦ Dfw (a0 S : ℂ) U j.2 ((u + u') j.1)) y ≤
      (_ + localHolder U β (fun j : Fin 4 × Fin 4 ↦ Dfw (a0 S : ℂ) U j.2 (u j.1)) y) +
      (_ + localHolder U β (fun j : Fin 4 × Fin 4 ↦ Dfw (a0 S : ℂ) U j.2 (u' j.1)) y)
    rw [add_add_add_comm]
    refine add_le_add (sSup_le_sSup_add_sSup (bdd_of_finset _ _) (bdd_of_finset _ _)
      (fun _ ↦ add_nonneg (mul_nonneg hsp (norm_nonneg _)) (norm_nonneg _))
      (fun _ ↦ add_nonneg (mul_nonneg hsp (norm_nonneg _)) (norm_nonneg _)) fun x _ ↦ ?_) ?_
    · have e : (fun j : Fin 4 × Fin 4 ↦ Dfw (a0 S : ℂ) U j.2 ((u + u') j.1) x) =
          (fun j ↦ Dfw (a0 S : ℂ) U j.2 (u j.1) x) + fun j ↦ Dfw (a0 S : ℂ) U j.2 (u' j.1) x :=
        funext fun j ↦ hD j x
      rw [e, add_add_add_comm, ← mul_add]
      exact add_le_add (mul_le_mul_of_nonneg_left (norm_add_le (fun i ↦ u i x)
        (fun i ↦ u' i x)) hsp) (norm_add_le _ _)
    · have e : (fun j : Fin 4 × Fin 4 ↦ Dfw (a0 S : ℂ) U j.2 ((u + u') j.1)) =
          (fun j ↦ Dfw (a0 S : ℂ) U j.2 (u j.1)) + fun j ↦ Dfw (a0 S : ℂ) U j.2 (u' j.1) :=
        funext fun j ↦ funext fun x ↦ hD j x
      rw [e]
      exact localHolder_add_le U β _ _ y

theorem fieldKind1_isContinuousBlockSeminorm (β : ℝ) :
    (fieldKind1 (N := N) (S := S) β).IsContinuousBlockSeminorm :=
  (fieldKind1_isBlockSeminorm β).isContinuousBlockSeminorm

/-- **The block norms of the data have locally uniform constants**: they do not depend on the
configuration. -/
theorem dataKind_isLocallyUniform : (dataKind (N := N) S).IsLocallyUniform :=
  dataKind_isContinuousBlockSeminorm.isLocallyUniform fun _ _ _ _ ↦ rfl

/-- **The block norms of the sources have locally uniform constants**: they do not depend on the
configuration. -/
theorem sourceKind1_isLocallyUniform : (sourceKind1 (N := N) (S := S)).IsLocallyUniform :=
  sourceKind1_isContinuousBlockSeminorm.isLocallyUniform fun _ _ _ _ ↦ rfl

end BlockNorms

/-! ### The restrictions -/

theorem dataKind_restCompat : (dataKind (N := N) S).RestCompat := fun _ _ _ hXY ↦ funext fun c ↦ by
  simp only [dataKind]
  split_ifs with h h' <;> first | rfl | exact absurd (hXY h) h'

theorem sourceKind1_restCompat : (sourceKind1 (N := N) (S := S)).RestCompat :=
  fun _ _ _ hXY ↦ funext fun μ ↦ funext fun x ↦ by
    simp only [sourceKind1]
    split_ifs with h h' <;> first | rfl | exact absurd (hXY h) h'

theorem fieldKind1_restCompat (β : ℝ) : (fieldKind1 (N := N) (S := S) β).RestCompat :=
  fun _ _ _ hXY ↦ funext fun μ ↦ funext fun x ↦ by
    simp only [fieldKind1]
    split_ifs with h h' <;> first | rfl | exact absurd (hXY h) h'

theorem sourceKind_restCompat : (sourceKind (N := N) (S := S)).RestCompat :=
  fun _ _ _ hXY ↦ funext fun x ↦ by
    simp only [sourceKind]
    split_ifs with h h' <;> first | rfl | exact absurd (hXY h) h'

theorem fieldKind_restCompat (β : ℝ) : (fieldKind (N := N) (S := S) β).RestCompat :=
  fun _ _ _ hXY ↦ funext fun x ↦ by
    simp only [fieldKind]
    split_ifs with h h' <;> first | rfl | exact absurd (hXY h) h'

theorem pointDataKind_restCompat : (pointDataKind (N := N) (S := S)).RestCompat :=
  fun _ _ _ hXY ↦ funext fun x ↦ by
    simp only [pointDataKind]
    split_ifs with h h' <;> first | rfl | exact absurd (hXY h) h'

theorem fieldLapKind_restCompat (β : ℝ) : (fieldLapKind (N := N) (S := S) β).RestCompat :=
  fun _ _ _ hXY ↦ funext fun x ↦ by
    simp only [fieldLapKind]
    split_ifs with h h' <;> first | rfl | exact absurd (hXY h) h'

/-! ### The gauge actions -/

/-- The adjoint action `X ↦ WXW⁻¹` of an invertible matrix is continuous. -/
theorem _root_.CoreLean.continuous_Ad (W : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Continuous (Ad W) :=
  (continuous_const.mul continuous_id).mul continuous_const

theorem dataKind_isLinearAction : (dataKind (N := N) S).IsLinearAction where
  map_add _ _ _ := funext fun _ ↦ Ad_add _ _ _
  map_smul _ _ _ := funext fun _ ↦ Ad_smul _ _ _
  continuous _ := continuous_pi fun _ ↦ (continuous_Ad _).comp (continuous_apply _)

theorem sourceKind1_isLinearAction : (sourceKind1 (N := N) (S := S)).IsLinearAction where
  map_add _ _ _ := funext fun _ ↦ funext fun _ ↦ Ad_add _ _ _
  map_smul _ _ _ := funext fun _ ↦ funext fun _ ↦ Ad_smul _ _ _
  continuous _ := continuous_pi fun _ ↦ continuous_pi fun _ ↦
    (continuous_Ad _).comp ((continuous_apply _).comp (continuous_apply _))

theorem fieldKind1_isLinearAction (β : ℝ) : (fieldKind1 (N := N) (S := S) β).IsLinearAction where
  map_add _ _ _ := funext fun _ ↦ funext fun _ ↦ Ad_add _ _ _
  map_smul _ _ _ := funext fun _ ↦ funext fun _ ↦ Ad_smul _ _ _
  continuous _ := continuous_pi fun _ ↦ continuous_pi fun _ ↦
    (continuous_Ad _).comp ((continuous_apply _).comp (continuous_apply _))

theorem sourceKind_isLinearAction : (sourceKind (N := N) (S := S)).IsLinearAction where
  map_add _ _ _ := funext fun _ ↦ Ad_add _ _ _
  map_smul _ _ _ := funext fun _ ↦ Ad_smul _ _ _
  continuous _ := continuous_pi fun _ ↦ (continuous_Ad _).comp (continuous_apply _)

theorem fieldKind_isLinearAction (β : ℝ) : (fieldKind (N := N) (S := S) β).IsLinearAction where
  map_add _ _ _ := funext fun _ ↦ Ad_add _ _ _
  map_smul _ _ _ := funext fun _ ↦ Ad_smul _ _ _
  continuous _ := continuous_pi fun _ ↦ (continuous_Ad _).comp (continuous_apply _)

theorem pointDataKind_isLinearAction : (pointDataKind (N := N) (S := S)).IsLinearAction where
  map_add _ _ _ := funext fun _ ↦ Ad_add _ _ _
  map_smul _ _ _ := funext fun _ ↦ Ad_smul _ _ _
  continuous _ := continuous_pi fun _ ↦ (continuous_Ad _).comp (continuous_apply _)

theorem fieldLapKind_isLinearAction (β : ℝ) :
    (fieldLapKind (N := N) (S := S) β).IsLinearAction where
  map_add _ _ _ := funext fun _ ↦ Ad_add _ _ _
  map_smul _ _ _ := funext fun _ ↦ Ad_smul _ _ _
  continuous _ := continuous_pi fun _ ↦ (continuous_Ad _).comp (continuous_apply _)

end CoreLean.WalkFamilies
