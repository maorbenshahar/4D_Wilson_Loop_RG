module

public import CoreLean.WilsonLoop.Core.FinerSum
public import CoreLean.WilsonLoop.ForMathlib.Algebra.Order.BigOperators.Group.FinsetCover

/-!
# Finer domains meeting a coarse cube

## Main statements

* `FinerBound.le_exp` absorbs the polynomial loss of the three tests into the decay rate.
* `CubeGrid.sum_finer_cube_le` sums over domains containing a fine cube of a given coarse cube.

## Implementation notes

In Core `lem:finer-sum`, take `r = L^(i-j)`, `Λ = C_F L⁶ C_J / ρ₂` and
`λ = 5 · 2⁹ L M`. We use the larger constant `finerConst` of `le_of_finer_conditions`,
with 4096 in place of 2048 and a sum in place of the maximum. For an unrestricted third
test one may take any positive `c`, for example `1 / (4096 t)` when `t > 0`.

## References

Core `eq:finer-sum-hypothesis`, `eq:finer-sum`, `eq:domain-sum`.
-/

@[expose] public section

open Finset Real

namespace CoreLean.WilsonLoop

/-- The two bounds of Core `lem:finer-sum`, with `e = ϱ exp (-κ d)` and `δ = λ (1 + d)`.
Only upper bounds are needed. -/
structure FinerBound (b e Λ δ t r c : ℝ) : Prop where
  crude : b ≤ 2 * e
  fine : δ * (t / r) ≤ 1 / 2048 → 2 * Λ * δ * (t / r ^ 2) ≤ 1 / 4 → δ ≤ c * r →
    b ≤ 32 * e * (Λ * δ * t) ^ 2 / r ^ 4

/-- Core `lem:finer-sum` before counting cubes. The fourth power of the size costs four
units of the decay rate, including at `d = 0`. -/
theorem FinerBound.le_exp {b ϱ κ Λ lam d t r c : ℝ}
    (h : FinerBound b (ϱ * exp (-(κ * d))) Λ (lam * (1 + d)) t r c)
    (hϱ : 0 ≤ ϱ) (hΛ : 0 ≤ Λ) (hlam : 0 ≤ lam) (ht : 0 ≤ t) (hc : 0 < c)
    (hd : 0 ≤ d) (hr : 1 ≤ r) :
    b ≤ ϱ * finerConst Λ lam t c / r ^ 4 * exp (-((κ - 4) * d)) := by
  refine (le_of_finer_conditions hΛ hlam ht hc hd hr (by positivity) h.crude
    (fun hs ↦ h.fine (hs.trans (by norm_num)))).trans ?_
  have hp : (1 + d) ^ 4 ≤ exp (4 * d) := by
    refine (pow_le_pow_left₀ (by positivity) (show 1 + d ≤ exp d by
      rw [add_comm]
      exact add_one_le_exp _) 4).trans_eq ?_
    rw [← exp_nat_mul]
    norm_num
  have hr₀ := zero_le_one.trans hr
  have hF : 0 ≤ finerConst Λ lam t c := finerConst_nonneg
  rw [show -((κ - 4) * d) = -(κ * d) + 4 * d by ring, exp_add]
  calc
    _ ≤ ϱ * exp (-(κ * d)) * (exp (4 * d) / r ^ 4 * finerConst Λ lam t c) := by gcongr
    _ = _ := by ring

namespace CubeGrid

variable {m : ℕ} [NeZero m] {g G : CubeGrid m} {κ : ℝ}

/-- Core `eq:domain-sum` for any selection of domains through a fixed cube. -/
theorem sum_le_of_mem_cube (hκ : kappaC ≤ κ) {q : g.Idx} {s : Finset (Finset g.Idx)}
    (hs : ∀ X ∈ s, Cubes.IsConn X ∧ q ∈ X) {b : Finset g.Idx → ℝ} {A : ℝ} (hA : 0 ≤ A)
    (hb : ∀ X ∈ s, b X ≤ A * exp (-(κ * g.linSize X))) :
    ∑ X ∈ s, b X ≤ A * PolymerGrid.D7 := by
  refine (sum_le_sum hb).trans ?_
  rw [← mul_sum]
  refine mul_le_mul_of_nonneg_left (le_trans ?_ (g.sum_exp_neg_linSize_le_D7 hκ q)) hA
  exact sum_le_sum_of_subset_of_nonneg
    (fun X hX ↦ mem_filter.2 ⟨Cubes.mem_domains.2 (hs X hX).1, (hs X hX).2⟩)
    fun _ _ _ ↦ (exp_pos _).le

/-- **Core `lem:finer-sum`** with the constant described above, for any nested grids.
The coarse cube `Q` belongs to the cover, which can extend beyond it. In particular this
applies to the full filter of `Cubes.domains g.num` by `Q ∈ cover g G X`. -/
theorem sum_finer_cube_le (hd : g.side ∣ G.side) (Q : G.Idx) (hκ : kappaC + 4 ≤ κ)
    {ϱ Λ lam t c : ℝ} (hϱ : 0 ≤ ϱ) (hΛ : 0 ≤ Λ) (hlam : 0 ≤ lam) (ht : 0 ≤ t)
    (hc : 0 < c) {s : Finset (Finset g.Idx)} (hs : ∀ X ∈ s, Cubes.IsConn X ∧ Q ∈ cover g G X)
    {b : Finset g.Idx → ℝ} (hb : ∀ X ∈ s, FinerBound (b X) (ϱ * exp (-(κ * g.linSize X)))
      Λ (lam * (1 + g.linSize X)) t (G.side / g.side : ℕ) c) :
    ∑ X ∈ s, b X ≤ ϱ * finerConst Λ lam t c * PolymerGrid.D7 := by
  let r : ℝ := (G.side / g.side : ℕ)
  have hr : 1 ≤ r := by
    unfold r
    exact_mod_cast (Nat.div_pos (Nat.le_of_dvd G.side_pos hd) g.side_pos : 1 ≤ G.side / g.side)
  let A := ϱ * finerConst Λ lam t c / r ^ 4
  have hA : 0 ≤ A := div_nonneg (mul_nonneg hϱ finerConst_nonneg) (by positivity)
  let f (X : Finset g.Idx) := A * exp (-((κ - 4) * g.linSize X))
  calc
    _ ≤ ∑ X ∈ s, f X := sum_le_sum fun X hX ↦
      (hb X hX).le_exp hϱ hΛ hlam ht hc (g.linSize_nonneg X) hr
    _ ≤ ∑ q ∈ refine g G {Q}, ∑ X ∈ s with q ∈ X, f X := by
      refine sum_le_sum_sum_of_forall_exists_mem (fun X hX ↦ ?_)
        fun _ _ _ _ ↦ mul_nonneg hA (exp_pos _).le
      obtain ⟨q, hq, he⟩ := mem_cover.1 (hs X hX).2
      exact ⟨q, mem_refine.2 (mem_singleton.2 he), mem_filter.2 ⟨hX, hq⟩⟩
    _ ≤ ∑ _q ∈ refine g G {Q}, A * PolymerGrid.D7 := by
      refine sum_le_sum fun q _ ↦ sum_le_of_mem_cube (g := g) (κ := κ - 4) (q := q)
        (by linarith) (fun X hX ↦ ?_) hA fun _ _ ↦ le_rfl
      exact ⟨(hs X (mem_filter.1 hX).1).1, (mem_filter.1 hX).2⟩
    _ = _ := by
      rw [sum_const, nsmul_eq_mul, card_refine hd, card_singleton, one_mul, Nat.cast_pow]
      have hr₀ : 0 < r := zero_lt_one.trans_le hr
      change r ^ 4 * (ϱ * finerConst Λ lam t c / r ^ 4 * PolymerGrid.D7) = _
      field_simp

end CubeGrid

end CoreLean.WilsonLoop
