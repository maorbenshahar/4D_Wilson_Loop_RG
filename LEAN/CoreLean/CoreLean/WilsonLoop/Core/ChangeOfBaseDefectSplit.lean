module

public import CoreLean.WilsonLoop.Core.ChangeOfBaseCurrent

/-!
# Three terms of the current defect under change of base

## Main statements

* `MultiscaleAverages.straightLiftT_congr_form` gives the range of the transpose of the
  torus lift for a fixed configuration.
* `WilsonLoop.SecondEntryForms.IsFormOf.straightLiftT_withConfig_p` expands the lifted
  current wherever the lift reads only interior bonds.
* `WilsonLoop.ChangeOfBase.Data.defect_p_eq_three_terms` splits the third defect into the
  change of the lift on `p` and the two comparisons of covariant differences.

## Implementation notes

The remainder in `withConfig` vanishes outside the interior, where its expansion as a sum
of three forms need not hold. We use the single-bond test for the transpose to localise
the expansion before applying linearity. This requires no smallness of the configuration.

## References

Supplement `lem:form-lift`(ii), (iv), `eq:pull-back` and `lem:change-of-base`(ii), (iii).
-/

@[expose] public section

noncomputable section

namespace CoreLean

open Blocks ConcretePairing

variable {N : ℕ}

namespace MultiscaleAverages

/-- A value of the transpose is determined by the input on the bonds reached from the
corresponding single-bond tests (Supplement `lem:form-lift`(ii)). -/
theorem stepTranspose_congr_form {n n' : ℕ} [NeZero n] [NeZero n'] (r : ℂ)
    (T : Form1 N n →ₗ[ℂ] Form1 N n') {g g' : Form1 N n'} (μ : Fin 4) (y : Site n)
    (hg : ∀ X κ x, T (single1 μ y X) κ x ≠ 0 → g κ x = g' κ x) :
    stepTranspose r T g μ y = stepTranspose r T g' μ y := by
  have htest (X : Matrix (Fin N) (Fin N) ℂ) :
      ntr (X * stepTranspose r T g μ y) = ntr (X * stepTranspose r T g' μ y) := by
    rw [ntr_mul_stepTranspose, ntr_mul_stepTranspose]
    refine congrArg (_ * ·) (Finset.sum_congr rfl fun κ _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_)
    by_cases hx : T (single1 μ y X) κ x = 0
    · rw [hx, zero_mul, zero_mul]
    · rw [hg X κ x hx]
  refine sub_eq_zero.mp (ntr_star_mul_self_eq_zero_iff.mp ?_)
  rw [mul_sub, ntr_sub, htest, sub_self]

/-- The transpose of the torus lift at a coarse bond reads only the fine bonds within
distance `9h + 3` of its first end (Supplement `lem:form-lift`(ii), (iv)). -/
theorem straightLiftT_congr_form {h m k j : ℕ} (hj : j < k) (U : Config N (nn h m k j))
    {g g' : Form1 N (nn h m k j)} (y : Site (nn h m k (j + 1)))
    (hg : ∀ κ x, dinf x (up h m k j y) ≤ 9 * h + 3 → g κ x = g' κ x) (μ : Fin 4) :
    straightLiftT U hj ⊤ g μ y = straightLiftT U hj ⊤ g' μ y := by
  refine stepTranspose_congr_form _ (straightLift U hj ⊤) μ y fun X κ x hx ↦ hg κ x ?_
  by_contra hfar
  apply hx
  refine straightLift_apply_eq_zero U hj fun ν z hz ↦ ?_
  rw [single1_apply]
  refine ite_eq_right ?_
  rintro ⟨-, rfl⟩
  exact hfar hz

end MultiscaleAverages

namespace WilsonLoop

open MultiscaleAverages

variable {G : GaugeGroup N}

/-- Expand the lifted remainder at a change of configuration from `U` to `W` on a domain
`X` (Supplement `lem:change-of-base`(ii), (iii)). The expansion holds at a coarse site
whenever all the fine bonds read there are interior to `X`. -/
theorem SecondEntryForms.IsFormOf.straightLiftT_withConfig_p {h m k j : ℕ} (hj : j < k)
    {a : ℂ} {U : Config N (nn h m k j)} {F : SecondEntryForms N (nn h m k j)}
    {X : Finset (Site (nn h m k j))} {J : bondsIn X → Matrix (Fin N) (Fin N) ℂ}
    (hF : F.IsFormOf G a U X J) (W : Config N (nn h m k j)) (y : Site (nn h m k (j + 1)))
    (hX : ∀ κ x, dinf x (up h m k j y) ≤ 9 * h + 3 → (κ, x) ∈ innerBondsIn X) (μ : Fin 4) :
    straightLiftT W hj ⊤ (F.withConfig a W X J).p μ y =
      straightLiftT W hj ⊤ F.p μ y +
      straightLiftT W hj ⊤ (Ds2 a U F.K - Ds2 a W F.K) μ y +
      straightLiftT W hj ⊤ (D0 a U F.ψ - D0 a W F.ψ) μ y := by
  have he := straightLiftT_congr_form hj W (g := (F.withConfig a W X J).p)
    (g' := F.p + (Ds2 a U F.K - Ds2 a W F.K) + (D0 a U F.ψ - D0 a W F.ψ)) y
    (fun κ x hx ↦ hF.withConfig_p (hX κ x hx)) μ
  simpa only [map_add, Pi.add_apply] using he

namespace ChangeOfBase.Data

variable {h m k : ℕ} [NeZero h] [NeZero m] {β c : ℝ}
  (D : ChangeOfBase.Data (h := h) (m := m) (k := k) G β c)

local notation "af" => (Scales.spacing (grid h m (k + 1)) 0 : ℂ)
local notation "ac" => (Scales.spacing (grid h m k) 0 : ℂ)

/-- The averaged remainder at the moved field on the neighbourhood of `S`
(Supplement `eq:pull-back`, `lem:change-of-base`(ii), (iii)). -/
theorem movedForms_p {y : Site (nn h m (k + 1) 1)} (hy : y ∈ D.nbhd) (μ : Fin 4) :
    D.movedForms.p μ y =
      straightLiftT D.moved (Nat.succ_pos k) ⊤ D.F.p μ y +
      straightLiftT D.moved (Nat.succ_pos k) ⊤
        (Ds2 af D.U D.F.K - Ds2 af D.moved D.F.K) μ y +
      straightLiftT D.moved (Nat.succ_pos k) ⊤
        (D0 af D.U D.F.ψ - D0 af D.moved D.F.ψ) μ y := by
  rw [movedForms, averageForms_p]
  exact D.forms.straightLiftT_withConfig_p (h := h) (m := m) (k := k + 1) (j := 0)
    (Nat.succ_pos k) D.moved y (fun κ _ hx ↦ mem_innerBondsIn_X hy hx κ) μ

/-- **The three terms of `p_Δ`** (Supplement `lem:change-of-base`(iii), the form `p_Δ`).
The first compares the lifts on `p`. The other two subtract the coarse changes of transport
on `K₂` and `ψ₂` from the lifted fine changes on `K` and `ψ`. Each moved value is pulled
back by the inverse site factor at the first end. -/
theorem defect_p_eq_three_terms (y : Site (nn h m (k + 1) 1)) (hy : y ∈ D.S) (μ : Fin 4) :
    D.defect.p μ y =
      (Ad (D.v y)⁻¹ (straightLiftT D.moved (Nat.succ_pos k) ⊤ D.F.p μ y) -
        straightLiftT D.U (Nat.succ_pos k) ⊤ D.F.p μ y) +
      (Ad (D.v y)⁻¹ (straightLiftT D.moved (Nat.succ_pos k) ⊤
        (Ds2 af D.U D.F.K - Ds2 af D.moved D.F.K) μ y) -
        (Ds2 ac D.avgU D.based.K - Ds2 ac D.V D.based.K) μ y) +
      (Ad (D.v y)⁻¹ (straightLiftT D.moved (Nat.succ_pos k) ⊤
        (D0 af D.U D.F.ψ - D0 af D.moved D.F.ψ) μ y) -
        (D0 ac D.avgU D.based.ψ - D0 ac D.V D.based.ψ) μ y) := by
  have hp : D.based.p μ y = Ad (D.v y)⁻¹ (D.movedForms.p μ y) := rfl
  simp only [defect, Pi.sub_apply, hp, D.movedForms_p (D.mem_nbhd hy), averageForms_p, Ad_add]
  abel

end ChangeOfBase.Data

end WilsonLoop

end CoreLean
