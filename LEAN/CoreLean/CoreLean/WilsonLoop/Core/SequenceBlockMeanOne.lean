import CoreLean.SFCovariance
import CoreLean.WilsonLoop.Core.SequenceOperatorsStar

/-!
# The block means of the trivial configuration: slopes and constancy

At the trivial configuration the block average `Q'(1)` of the `0`-forms is the mean over the
blocks `B(y) = {Ly + d | |d|_∞ ≤ h}` of `T^{(j)}`, `L = 2h + 1` (Core `eq:block-average`,
`SequenceOperators.QpStep_one_apply`).  Two facts about these means are proved here, for every
level `j < k`:

* **slopes are scaled by `L`**: if `λ(z + e_μ) - λ(z) = s` along every bond of the direction `μ`
  on the straight lines from the points of `B(y)` to those of `B(y + e_μ)`, then
  `(Q'(1)λ)(y + e_μ) - (Q'(1)λ)(y) = Ls`; each such line of `L` bonds starts in `B(y)`, and its
  points lie in `B(y)` or in `B(y + e_μ)` (`exists_inM_ofs_up_add_single`);
* **a function constant on a block has that constant as its mean**, in the form: if `λ` does not
  change along the bonds inside `B(y)`, then `(Q'(1)λ)(y) = λ(x)` for every `x ∈ B(y)`; the block
  is connected by its bonds (`LatticePaths.eq_of_inBox`).

## Main statements

* `CoreLean.LatticePaths.eq_of_inBox`: a function of the integer points of a box that does not
  change along the unit steps inside the box is constant on the box.
* `CoreLean.MultiscaleAverages.exists_inM_ofs_up_add_single`: the points of the line of `L` steps
  `e_μ` from a point of `B(y)` lie in `B(y)` or in `B(y + e_μ)`.
* `CoreLean.SequenceOperators.QpStep_one_add_unit_sub`: the mean of `λ` has the slope `Ls`.
* `CoreLean.SequenceOperators.QpStep_one_eq_of_add_unit_eq`: the mean of a function constant on
  the block.

## References

* Core `eq:block-average`, `def:relative-average-order`, `def:operators`(i).
-/

noncomputable section

namespace CoreLean

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

open MultiscaleAverages BlockPaths LatticePaths AxialReference

namespace LatticePaths

/-- **A function of the integer points of a box which does not change along the unit steps inside
the box is constant on the box**: two points of the box are joined by a path of unit steps inside
it (induction on their `ℓ¹` distance). -/
theorem eq_of_inBox {E : Type*} {lo hi : Fin 4 → ℤ} {f : (Fin 4 → ℤ) → E}
    (hf : ∀ m μ, InBox lo hi m → InBox lo hi (m + Pi.single μ 1) → f (m + Pi.single μ 1) = f m)
    {m m' : Fin 4 → ℤ} (hm : InBox lo hi m) (hm' : InBox lo hi m') : f m = f m' := by
  suffices H : ∀ D : ℕ, ∀ m, InBox lo hi m → ∑ σ, (m σ - m' σ).natAbs = D → f m = f m' from
    H _ m hm rfl
  intro D
  induction D using Nat.strong_induction_on with
  | _ D ih =>
  intro m hm hD
  by_cases he : m = m'
  · rw [he]
  obtain ⟨σ, hσ⟩ : ∃ σ, m σ ≠ m' σ := by
    by_contra hcon
    push Not at hcon
    exact he (funext hcon)
  -- one unit step `s = ±1` in the direction `σ` towards `m'` stays in the box and gets closer
  have step (s : ℤ) (hs : s = 1 ∧ m σ < m' σ ∨ s = -1 ∧ m' σ < m σ) :
      InBox lo hi (m + Pi.single σ s) ∧
        ∑ τ, ((m + Pi.single σ s : Fin 4 → ℤ) τ - m' τ).natAbs < D := by
    refine ⟨fun τ ↦ ?_, hD ▸ Finset.sum_lt_sum (fun τ _ ↦ ?_) ⟨σ, Finset.mem_univ _, ?_⟩⟩
    · by_cases hτ : τ = σ
      · subst hτ
        have := hm τ
        have := hm' τ
        simp only [Pi.add_apply, Pi.single_eq_same]
        omega
      · simpa [Pi.single_eq_of_ne hτ] using hm τ
    · by_cases hτ : τ = σ
      · subst hτ
        simp only [Pi.add_apply, Pi.single_eq_same]
        omega
      · simp [Pi.single_eq_of_ne hτ]
    · simp only [Pi.add_apply, Pi.single_eq_same]
      omega
  rcases lt_or_gt_of_ne hσ with hlt | hgt
  · obtain ⟨hbox, hlt'⟩ := step 1 (Or.inl ⟨rfl, hlt⟩)
    rw [← hf m σ hm hbox]
    exact ih _ hlt' _ hbox rfl
  · obtain ⟨hbox, hlt'⟩ := step (-1) (Or.inr ⟨rfl, hgt⟩)
    have e : m + Pi.single σ (-1) + Pi.single σ 1 = m := by
      rw [add_assoc, ← Pi.single_add, neg_add_cancel, Pi.single_zero, add_zero]
    rw [← e, hf _ σ hbox (by rwa [e])]
    exact ih _ hlt' _ hbox rfl

end LatticePaths

namespace MultiscaleAverages

variable {h m k j : ℕ}

/-- **The line of `L` steps `e_μ` from a point of the block `B(y)` runs in `B(y)` and
`B(y + e_μ)`**: for `|d|_∞ ≤ h` and `i ≤ L = 2h + 1`, the point `Ly + d + ie_μ` of `T^{(j)}` is
`Ly + d'` or `L(y + e_μ) + d'` with `|d'|_∞ ≤ h`, for `j < k`. -/
theorem exists_inM_ofs_up_add_single (hj : j < k) (y : Site (nn h m k (j + 1))) (μ : Fin 4)
    {d : Fin 4 → ℤ} (hd : InM h d) {i : ℕ} (hi : i ≤ 2 * h + 1) :
    ∃ d', InM h d' ∧ (ofs (up h m k j y) (d + Pi.single μ (i : ℤ)) = ofs (up h m k j y) d' ∨
      ofs (up h m k j y) (d + Pi.single μ (i : ℤ)) = ofs (up h m k j (y + unit _ μ)) d') := by
  by_cases hμ : d μ + i ≤ h
  · refine ⟨d + Pi.single μ (i : ℤ), fun σ ↦ ?_, Or.inl rfl⟩
    by_cases hσ : σ = μ
    · subst hσ
      have := hd σ
      simp only [Pi.add_apply, Pi.single_eq_same]
      omega
    · simpa [Pi.single_eq_of_ne hσ] using hd σ
  · refine ⟨d + Pi.single μ ((i : ℤ) - (2 * h + 1 : ℕ)), fun σ ↦ ?_, Or.inr ?_⟩
    · by_cases hσ : σ = μ
      · subst hσ
        have := hd σ
        simp only [Pi.add_apply, Pi.single_eq_same]
        push_cast
        omega
      · simpa [Pi.single_eq_of_ne hσ] using hd σ
    · rw [← SFCov.ofs_up_single h m k j hj, ofs_ofs, add_left_comm, ← Pi.single_add,
        add_sub_cancel]

end MultiscaleAverages

namespace SequenceOperators

variable {h m k j : ℕ}

/-- **The block mean of the trivial configuration scales the slopes by `L`**: if
`λ(z + e_μ) - λ(z) = s` at the points `z = Ly + d + ie_μ`, `|d|_∞ ≤ h`, `i < L`, of the lines from
`B(y)` to `B(y + e_μ)`, then `(Q'(1)λ)(y + e_μ) - (Q'(1)λ)(y) = Ls` (Core `eq:block-average`:
each of the `L⁴` lines telescopes to `Ls`), for `j < k`. -/
theorem QpStep_one_add_unit_sub (hj : j < k) (lam : Form0 N (nn h m k j))
    (y : Site (nn h m k (j + 1))) (μ : Fin 4) (s : Mat)
    (hs : ∀ d, InM h d → ∀ i < 2 * h + 1,
      lam (ofs (up h m k j y) (d + Pi.single μ (i : ℤ)) + unit _ μ) -
        lam (ofs (up h m k j y) (d + Pi.single μ (i : ℤ))) = s) :
    QpStep h m k j 1 lam (y + unit _ μ) - QpStep h m k j 1 lam y =
      ((2 * h + 1 : ℕ) : ℂ) • s := by
  have hline (p : Pts h) : lam (ofs (up h m k j (y + unit _ μ)) (offP h p)) -
      lam (ofs (up h m k j y) (offP h p)) = ((2 * h + 1 : ℕ) : ℂ) • s := by
    set f : ℕ → Mat := fun i ↦ lam (ofs (up h m k j y) (offP h p + Pi.single μ (i : ℤ)))
    have hf : ∀ i < 2 * h + 1, f (i + 1) - f i = s := fun i hi ↦ by
      change lam (ofs _ (offP h p + Pi.single μ ((i + 1 : ℕ) : ℤ))) - _ = s
      rw [Nat.cast_succ, Pi.single_add, ← add_assoc, ofs_add_single, one_smul]
      exact hs _ (offP_inM h p) i hi
    have h0 : f 0 = lam (ofs (up h m k j y) (offP h p)) := by
      simp only [f, Nat.cast_zero, Pi.single_zero, add_zero]
    have e := Finset.sum_range_sub f (2 * h + 1)
    rw [Finset.sum_congr rfl fun i hi ↦ hf i (Finset.mem_range.1 hi), Finset.sum_const,
      Finset.card_range, h0] at e
    rw [← SFCov.ofs_up_single h m k j hj, ofs_ofs, add_comm (Pi.single _ _) (offP h p),
      Nat.cast_smul_eq_nsmul]
    exact e.symm
  have hL : ((2 * h + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  rw [QpStep_one_apply, QpStep_one_apply, ← smul_sub, ← Finset.sum_sub_distrib,
    Finset.sum_congr rfl fun p _ ↦ hline p, Finset.sum_const, Finset.card_univ, card_pts,
    ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, smul_smul, Nat.cast_pow,
    inv_mul_cancel₀ (pow_ne_zero 4 hL), one_mul]

/-- **The block mean of a function constant on the block** at the trivial configuration: if `λ`
does not change along the bonds inside the block `B(y)`, then `(Q'(1)λ)(y) = λ(x)` for every point
`x = Ly + d`, `|d|_∞ ≤ h`, of the block (Core `eq:block-average`; the block is connected by its
bonds, `LatticePaths.eq_of_inBox`). -/
theorem QpStep_one_eq_of_add_unit_eq (lam : Form0 N (nn h m k j)) (y : Site (nn h m k (j + 1)))
    (hl : ∀ d μ, InM h d → InM h (d + Pi.single μ 1) →
      lam (ofs (up h m k j y) d + unit _ μ) = lam (ofs (up h m k j y) d))
    {d : Fin 4 → ℤ} (hd : InM h d) :
    QpStep h m k j 1 lam y = lam (ofs (up h m k j y) d) := by
  have hc (p : Pts h) : lam (ofs (up h m k j y) (offP h p)) = lam (ofs (up h m k j y) d) :=
    eq_of_inBox (f := fun d ↦ lam (ofs (up h m k j y) d)) (lo := fun _ ↦ -(h : ℤ))
      (hi := fun _ ↦ (h : ℤ)) (fun d μ hd hd' ↦ by
        simp only [ofs_add_single, one_smul]
        exact hl d μ hd hd') (offP_inM h p) hd
  have e := congrFun (QpStep_one_const (h := h) (m := m) (k := k) (j := j)
    (lam (ofs (up h m k j y) d))) y
  rw [QpStep_one_apply] at e ⊢
  rw [Finset.sum_congr rfl fun p _ ↦ hc p]
  exact e

end SequenceOperators

end CoreLean
