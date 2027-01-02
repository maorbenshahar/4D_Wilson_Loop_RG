module

public import CoreLean.WilsonLoop.Cluster.RootedKP
import CoreLean.WilsonLoop.ForMathlib.Topology.Algebra.InfiniteSum.Indicator
public import CoreLean.WilsonLoop.Proof.ProductionBound
public import CoreLean.WilsonLoop.Proof.StepGroupGas

/-!
# The Kotecký–Preiss condition for the groups of a step

## Main statements

* `StepGroup.kp_gas` deduces the condition from a bound at each cube.
* `StepGroup.tsum_norm_activity_mul_exp_le_of_sizeBound` gives the cube estimate with
  the doubled exponent from the product bound for the groups made at the step.
* `StepGroup.kp_gas_of_sizeBound` takes the charge `a° = (ν / 32) σ` of [WL].

## Implementation notes

Incompatible groups share a cube by `StepGroup.not_disjoint_domain_of_incompatible`. Thus
the domain itself covers all contacts. The factor `81 M` for touching cubes in [WL] can be
replaced by one. The product estimate omits groups consisting of a single old member, so
we require their activities to vanish when passing from that estimate to the gas.

## References

[WL] `lem:group-covering`(v), `thm:size-bound`, `cor:production-bound`, `lem:root-bound`,
`eq:root-bound`, `eq:kp-condition`, `sec:assembly`.
-/

public section

open Finset

namespace CoreLean.WilsonLoop.StepGroup

variable {C : CubeSystem} {κ : Type*} [DecidableEq κ] {γ : κ → List (Bond C.size)}
  {k : ℕ} {hk' : k + 1 ≤ C.k} {N : ℕ} {G : GaugeGroup N} {t : CoreTerm C G k}
  {d : κ → ℕ} {F : DressedLoopForm t γ (d := d)} {P : Finset (Finset (C.pi (k + 1) hk').Idx)}
  {Λ : ℝ} {π : ∀ i, UnitaryRep G (d i)} {c : DressedLoopConstants Λ}
  {b : DressedLoopBounds} {a : ℂ} {hG : G.LieInput}

/-- **Kotecký–Preiss for the groups of the step** ([WL] `eq:kp-condition`). The cube
bound `hE` is assumed here (expected from `cor:production-bound` for the reference gas).
By `lem:group-covering`(v) in its common-cube form, `E ≤ ρ` suffices. -/
theorem kp_gas [Fintype κ] (hF : F.IsDressed π c b a hG) (act : StepGroup hk' F P → ℂ)
    {w : StepGroup hk' F P → ℝ} {ρ E : ℝ} (hw : ∀ A, 0 ≤ w A) (hE0 : 0 ≤ E)
    (hE : ∀ Δ, ∑' A : StepGroup hk' F P, {A | Δ ∈ A.toInsertionGroup.domain}.indicator
      (fun A ↦ ENNReal.ofReal (w A * Real.exp (ρ * A.toInsertionGroup.size C.M))) A ≤
        ENNReal.ofReal E) (hρ : E ≤ ρ) :
    (gas act).KP w (fun A ↦ ρ * A.toInsertionGroup.size C.M) := by
  simp only [← _root_.tsum_subtype] at hE
  refine (gas act).kp_of_roots (fun A ↦ A.toInsertionGroup.domain) (fun Δ ↦ {Δ})
    (E := E) (n := 1) hw (by simp) ?_ ?_ ?_ ?_
  · intro A B hBA
    obtain ⟨Δ, hB, hA⟩ := not_disjoint_iff.mp
      (not_disjoint_domain_of_incompatible hF ((gas_incompatible act).mp hBA))
    exact ⟨Δ, hA, Δ, mem_singleton_self _, hB⟩
  · intro Δ
    refine ENNReal.summable_of_tsum_ofReal_ne_top ?_ ((hE Δ).trans_lt ENNReal.ofReal_lt_top).ne
    exact fun A ↦ mul_nonneg (hw A) (Real.exp_pos _).le
  · intro Δ
    refine ENNReal.tsum_le_of_tsum_ofReal_le ?_ hE0 (hE Δ)
    exact fun A ↦ mul_nonneg (hw A) (Real.exp_pos _).le
  · intro A
    rw [one_mul, mul_comm]
    exact mul_le_mul hρ (A.toInsertionGroup.card_domain_le_size C.M)
      (Nat.cast_nonneg _) (hE0.trans hρ)

/-- The cube version of the first bound of [WL] `eq:root-bound`, with the right side
of `eq:size-bound-new`. The cube estimate `hB` is assumed here (expected from
`thm:size-bound`). We assume `hact`, the comparison with the product before subtraction
(expected from `eq:group-sup` as in the proof of `cor:production-bound`), and `hsingle`,
vanishing on carried groups (expected from `prop:rooted-sums`(iii) and `sec:assembly`).
The argument works for any rate with `2 ρ ≤ (5 / 2) ν`. -/
theorem tsum_norm_activity_mul_exp_le_of_sizeBound [Finite κ] (act : StepGroup hk' F P → ℂ)
    {ν νe R ρ : ℝ} {B : StepGroup hk' F P → ℝ} (hνe : 0 ≤ νe) (hρ : 2 * ρ ≤ 5 / 2 * ν)
    (hB : SizeBound ν νe R B) (hsingle : ∀ A, A.IsSingleMember → act A = 0)
    (hact : ∀ A Δ, A.IsMadeAt (.inr Δ) → ‖act A‖ ≤ B A) (Δ : (C.pi (k + 1) hk').Idx) :
    ∑' A : StepGroup hk' F P, {A | Δ ∈ A.toInsertionGroup.domain}.indicator
      (fun A ↦ ENNReal.ofReal (‖act A‖ * Real.exp (2 * (ρ * A.toInsertionGroup.size C.M)))) A ≤
        ENNReal.ofReal (Real.exp (2 * ν) / ν * R) := by
  refine le_trans ?_ (hB Δ)
  refine tsum_le_tsum (Set.indicator_le fun A hΔ ↦ ?_)
  by_cases hs : A.IsSingleMember
  · simp [hsingle A hs]
  have hm : A.IsMadeAt (.inr Δ) := ⟨hs, hΔ⟩
  rw [Set.indicator_of_mem (s := {A : StepGroup hk' F P | A.IsMadeAt (.inr Δ)}) hm,
    weightedSize, mul_comm ‖act A‖, ENNReal.ofReal_mul (Real.exp_pos _).le]
  refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) (ENNReal.ofReal_le_ofReal (hact A Δ hm))
  have hσ := zero_le_one.trans (A.toInsertionGroup.one_le_size C.M)
  have hcard : (1 : ℝ) ≤ #A.toInsertionGroup.domain := by
    exact_mod_cast A.toInsertionGroup.domain_nonempty.card_pos
  refine le_trans (Real.exp_le_exp.mpr ?_) (le_mul_of_one_le_right (Real.exp_pos _).le hcard)
  rw [zero_add, ← mul_assoc]
  exact (mul_le_mul_of_nonneg_right hρ hσ).trans
    (le_add_of_nonneg_right (mul_nonneg hνe (A.toInsertionGroup.extent_nonneg _ _)))

/-- **Kotecký–Preiss at the reference charge** ([WL] `lem:root-bound`, `eq:kp-condition`).
As in the cube estimate, we assume `hB` (expected from `thm:size-bound`), `hact` (expected
from `eq:group-sup` in the proof of `cor:production-bound`) and `hsingle` (expected from
`prop:rooted-sums`(iii) and `sec:assembly`).
Smallness of the cube total is assumed here (expected from `eq:amplitude-bound` and
`cor:production-bound`). The second factor `exp a°` comes from the KP condition itself. -/
theorem kp_gas_of_sizeBound [Fintype κ] (hF : F.IsDressed π c b a hG)
    (act : StepGroup hk' F P → ℂ) {ν νe R : ℝ} {B : StepGroup hk' F P → ℝ}
    (hν : 0 ≤ ν) (hνe : 0 ≤ νe) (hB : SizeBound ν νe R B)
    (hsingle : ∀ A, A.IsSingleMember → act A = 0)
    (hact : ∀ A Δ, A.IsMadeAt (.inr Δ) → ‖act A‖ ≤ B A)
    (hsmall : Real.exp (2 * ν) / ν * R ≤ ν / 32) :
    (gas act).KP (fun A ↦ ‖act A‖ * Real.exp (ν / 32 * A.toInsertionGroup.size C.M))
      (fun A ↦ ν / 32 * A.toInsertionGroup.size C.M) := by
  refine kp_gas hF act (E := ν / 32) (fun _ ↦ by positivity) (by positivity) ?_ le_rfl
  intro Δ
  simp only [mul_assoc, ← Real.exp_add, ← two_mul]
  exact (tsum_norm_activity_mul_exp_le_of_sizeBound act hνe (ρ := ν / 32)
    (by linarith only [hν]) hB hsingle hact Δ).trans (ENNReal.ofReal_le_ofReal hsmall)

end CoreLean.WilsonLoop.StepGroup
