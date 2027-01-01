module

public import CoreLean.WilsonLoop.Core.ComplexAverage
public import CoreLean.WilsonLoop.Core.StraightLiftConfig

/-!
# The transposed lift at gauge fields near the trivial configuration around one site

The value of the transposed lift at a coarse bond reads the gauge field only near the first end
of this bond. So the comparison of the transposed lifts at two gauge fields near `1`, and the
comparison with the trivial configuration, need the smallness of the gauge fields on the bonds
near this site only. This is the form in which the estimates apply in a local gauge: such a gauge
makes the gauge field small in a box, not on the torus.

## Main statements

* `IsNearOnePair.restrictOn`: two gauge fields which are near `1` and near each other on the bonds
  in a set of sites, continued by `1`.
* `exists_norm_straightLiftT_sub_le_on_box`: the transposed lifts at two such gauge fields.
* `exists_norm_straightLiftT_sub_const_le_on_box`: the transposed lift of a form which is nearly
  constant near the bond.

## Implementation notes

The gauge fields are cut off by `Config.restrictOn`, the global estimates are applied to the
cut-off fields, and `straightLiftT_congr_config` takes the values back. Nothing is assumed about
the gauge fields at the other bonds, where they need not be unitary. The constants are those
of the global estimates.

## References

Supplement `lem:change-of-base`(iii) (the local gauge, the operators, the form `p_Δ`),
`lem:form-lift`(ii), (iv).
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.MultiscaleAverages

open LatticePaths LatticeKappa ConcretePairing Blocks
open WilsonLoop (bondsIn siteBox)

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **Two gauge fields near `1` on the bonds in `X`, continued by `1`** (Supplement
`lem:change-of-base`(iii), the local gauge): the bounds on the bonds in `X` become bounds on the
torus. -/
theorem IsNearOnePair.restrictOn {n : ℕ} [NeZero n] {X : Finset (Site n)} {W W' : Config N n}
    {a ε : ℝ} (ha : 0 ≤ a) (hε : 0 ≤ ε)
    (hW : ∀ b ∈ bondsIn X, IsU (W b.1 b.2) ∧ IsU (W' b.1 b.2) ∧
      ‖(W b.1 b.2 : Mat) - 1‖ ≤ a ∧ ‖(W' b.1 b.2 : Mat) - 1‖ ≤ a ∧
      ‖(W b.1 b.2 : Mat) - W' b.1 b.2‖ ≤ ε) :
    IsNearOnePair (W.restrictOn X) (W'.restrictOn X) a ε := by
  have key (ν z) : IsU (W.restrictOn X ν z) ∧ IsU (W'.restrictOn X ν z) ∧
      ‖(W.restrictOn X ν z : Mat) - 1‖ ≤ a ∧ ‖(W'.restrictOn X ν z : Mat) - 1‖ ≤ a ∧
      ‖(W.restrictOn X ν z : Mat) - W'.restrictOn X ν z‖ ≤ ε := by
    by_cases hb : (ν, z) ∈ bondsIn X
    · simpa only [W.eqOnBondsIn_restrictOn X _ hb, W'.eqOnBondsIn_restrictOn X _ hb] using hW _ hb
    · simpa [Config.restrictOn, hb, ha, hε] using IsU.one
  exact
    { gauge := fun ν z ↦ (key ν z).1
      gauge' := fun ν z ↦ (key ν z).2.1
      near := fun ν z ↦ (key ν z).2.2.1
      near' := fun ν z ↦ (key ν z).2.2.2.1
      sub_le := fun ν z ↦ (key ν z).2.2.2.2 }

/-- **The transposed lifts at two gauge fields near `1` around one site** (Supplement
`lem:change-of-base`(iii), the operators in the local gauge): `exists_norm_straightLiftT_sub_le`,
with the hypotheses on the gauge fields only on the bonds within `5L` of the first end of the
coarse bond. -/
theorem exists_norm_straightLiftT_sub_le_on_box (N h : ℕ) [NeZero N] :
    ∃ c K : ℝ, 0 < c ∧ 0 ≤ K ∧ ∀ {m k j : ℕ} (hj : j < k), 4 * h + 4 ≤ nn h m k j →
      ∀ {W W' : Config N (nn h m k j)} (y : Site (nn h m k (j + 1))) {a ε : ℝ},
      0 ≤ a → a ≤ c → 0 ≤ ε →
      (∀ b ∈ bondsIn (siteBox (up h m k j y) (5 * (2 * h + 1))),
        IsU (W b.1 b.2) ∧ IsU (W' b.1 b.2) ∧
        ‖(W b.1 b.2 : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ a ∧
        ‖(W' b.1 b.2 : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ a ∧
        ‖(W b.1 b.2 : Matrix (Fin N) (Fin N) ℂ) - W' b.1 b.2‖ ≤ ε) →
      ∀ {g : Form1 N (nn h m k j)} {M : ℝ}, 0 ≤ M →
      (∀ κ x, dinf x (up h m k j y) ≤ 9 * h + 3 → ‖g κ x‖ ≤ M) →
      ∀ μ, ‖straightLiftT W hj ⊤ g μ y‖ ≤ K * M ∧
        ‖straightLiftT W hj ⊤ g μ y - straightLiftT W' hj ⊤ g μ y‖ ≤ K * ε * M := by
  obtain ⟨c, K, hc, hK, H⟩ := exists_norm_straightLiftT_sub_le N h
  refine ⟨c, K, hc, hK, ?_⟩
  intro m k j hj hn W W' y a ε ha hac hε hW g M hM hg μ
  rw [← straightLiftT_congr_config hj hn y (W.eqOnBondsIn_restrictOn _) μ,
    ← straightLiftT_congr_config hj hn y (W'.eqOnBondsIn_restrictOn _) μ]
  exact H hj hn (.restrictOn ha hε hW) hac μ y hM hg

/-- **The transposed lift of a nearly constant form, at a gauge field near `1` around one site**
(Supplement `lem:change-of-base`(iii), the form `p_Δ` in the local gauge):
`exists_norm_straightLiftT_sub_const_le`, with the hypotheses on the gauge field only on the bonds
within `5L` of the first end of the coarse bond. -/
theorem exists_norm_straightLiftT_sub_const_le_on_box (N h : ℕ) [NeZero N] :
    ∃ c K : ℝ, 0 < c ∧ 0 ≤ K ∧ ∀ {m k j : ℕ} (hj : j < k), 4 * h + 4 ≤ nn h m k j →
      ∀ {W : Config N (nn h m k j)} (y : Site (nn h m k (j + 1))) {a : ℝ}, 0 ≤ a → a ≤ c →
      (∀ b ∈ bondsIn (siteBox (up h m k j y) (5 * (2 * h + 1))),
        IsU (W b.1 b.2) ∧ ‖(W b.1 b.2 : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ a) →
      ∀ {g : Form1 N (nn h m k j)} {Z : Fin 4 → Matrix (Fin N) (Fin N) ℂ} {η M : ℝ},
      0 ≤ η → (∀ κ, ‖Z κ‖ ≤ M) →
      (∀ κ x, dinf x (up h m k j y) ≤ 9 * h + 3 → ‖g κ x - Z κ‖ ≤ η) →
      ∀ μ, ‖straightLiftT W hj ⊤ g μ y - Z μ‖ ≤ K * (η + a * M) := by
  obtain ⟨c, K, hc, hK, H⟩ := exists_norm_straightLiftT_sub_const_le N h
  refine ⟨c, K, hc, hK, ?_⟩
  intro m k j hj hn W y a ha hac hW g Z η M hη hZ hg μ
  have hpair : IsNearOnePair (W.restrictOn _) (W.restrictOn _) a 0 :=
    .restrictOn ha le_rfl fun b hb ↦
      ⟨(hW b hb).1, (hW b hb).1, (hW b hb).2, (hW b hb).2, by simp⟩
  rw [← straightLiftT_congr_config hj hn y (W.eqOnBondsIn_restrictOn _) μ]
  exact H hj hn hpair.gauge hpair.near hac μ y hη hZ hg

end CoreLean.MultiscaleAverages
