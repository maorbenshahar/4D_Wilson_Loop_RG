module

public import CoreLean.WilsonLoop.Proof.DressedLoop

/-!
# The deviation species of a dressed loop — [WL] `lem:tail-to-sum`

The groups of the deviation species of a dressed loop satisfy the bound of each insertion by the
deviation of the background in its comparison region (`eq:per-insertion`) and the tail clause
(`eq:tail-clause`), which are clauses of `DressedLoopForm.IsDressed`.  [WL] `lem:tail-to-sum`
recovers from them the weighted bound of their sum at a traversal by the deviation `δ*_𝔫(U)`
(`eq:weighted-deviation-sum`):

`Σ_{W ∋ 𝔫} e^{θ(W) + ν σ(W) + ν_e ext(W)} ‖Y_W‖ ≤ C_χ ρ̃_k δ*_𝔫(U)`.

## Main statements

* `DressedLoopForm.tsum_deviationGroups_le_of_perInsertion`: **[WL] `lem:tail-to-sum`**, at a
  configuration `U` at which the groups satisfy `eq:per-insertion` and `eq:tail-clause`.
* `DressedLoopForm.IsDressed.tsum_deviationGroups_le`: the same at the background of the term,
  from the clauses of `IsDressed`.

## Implementation notes

* Each group `W` of the deviation species with `𝔫` in an interval has a traversal `𝔪 ⊂ 𝔫` of its
  step in its interval (`InsertionGroup.exists_mem_traversalsAt_div`); its comparison region at
  `𝔪` lies in `Ω_k` (a clause) and within `R_t` of `𝔫` for `t = t^{(k)}_𝔫(W)`
  (`InsertionGroup.stepReachIndex_spec`), so that its plaquettes belong to `𝒫_t(𝔫)` and
  `e^{θ(W)} ‖Y_W‖ ≤ β_W m_t`.  The sum over the groups is then the summation by parts
  `tsum_mul_deviationLevel_le`.

## References

* [WL] `lem:tail-to-sum`, `eq:per-insertion`, `eq:tail-clause`, `eq:weighted-deviation-sum`.
-/

@[expose] public section

open Finset PiTensorProduct

open scoped Matrix.Norms.L2Operator TensorProduct

noncomputable section

namespace CoreLean.WilsonLoop

namespace DressedLoopForm

variable {N : ℕ} {C : CubeSystem} {G : GaugeGroup N} {k : ℕ} {t : CoreTerm C G k} {κ : Type*}
  [DecidableEq κ] {d : κ → ℕ} {π : ∀ c, UnitaryRep G (d c)}
  {γ : κ → List (Bond C.size)} {F : DressedLoopForm t γ (d := d)} {Λ : ℝ}
  {c : DressedLoopConstants Λ} {b : DressedLoopBounds} {a : ℂ} {hG : G.LieInput}

/-- The weighted coefficients of the tail clause are nonnegative where the coefficients `b_W` of
`eq:per-insertion` are. -/
theorem tailCoeff_nonneg {W : TermGroup C γ t.label.ord_le} (hW : 0 ≤ F.perInsertionCoeff W) :
    0 ≤ F.tailCoeff c W := by
  unfold tailCoeff
  positivity

/-- **[WL] `lem:tail-to-sum`** (`eq:weighted-deviation-sum`), for a configuration `U`: let `𝔫` be a
traversal of the step `k`, and let the groups `W` of the deviation species with `𝔫` in an interval
satisfy `eq:per-insertion` at `U`, with numbers `y_W ≥ 0` in the place of `‖Y_W‖`, have their
comparison regions in `Ω_k`, and satisfy the tail clause `eq:tail-clause` with the constant
`b.devCoeff = C_χ ρ̃_k ≥ 0`.  Then
`Σ_W e^{θ(W) + ν σ(W) + ν_e ext(W)} y_W ≤ C_χ ρ̃_k δ*_𝔫(U)`.

The proof is [WL]'s: each `W` has a traversal `𝔪 ⊂ 𝔫` of its step in its interval, whose
comparison region lies in `𝒫_t(𝔫)` for `t = t^{(k)}_𝔫(W)`, so that `e^{θ(W)} y_W ≤ β_W m_t`; the
sum over the groups is then the summation by parts `tsum_mul_deviationLevel_le`. -/
theorem tsum_deviationGroups_le_of_perInsertion (hΛ : 0 < Λ) (hb : 0 ≤ b.devCoeff) (𝔫 : κ × ℕ)
    (U : GField G C.size) {y : TermGroup C γ t.label.ord_le → ℝ} (hy : 0 ≤ y)
    (hcoeff : ∀ W ∈ F.deviationGroups 𝔫, 0 ≤ F.perInsertionCoeff W)
    (hΩ : ∀ W ∈ F.deviationGroups 𝔫, ∀ 𝔪 ∈ W.2.traversalsAt (termGroupScale W),
      W.2.comparisonRegion (termGroupScale W) (boxConstant * C.M) 𝔪 ⊆ t.label.Ω k)
    (hY : ∀ W ∈ F.deviationGroups 𝔫, ∀ 𝔪 ∈ W.2.traversalsAt (termGroupScale W),
      Real.exp (F.θ W) * y W ≤ F.perInsertionCoeff W *
        W.2.insertionDeviation (termGroupScale W) (boxConstant * C.M) 𝔪 U)
    (hs : Summable ((F.deviationGroups 𝔫).indicator (F.tailCoeff c)))
    (htail : ∀ r : ℕ, 1 ≤ r →
      ∑' W, {W | W ∈ F.deviationGroups 𝔫 ∧
          r ≤ W.2.stepReachIndex (termGroupScale W) (boxConstant * C.M) (C.L ^ k) 𝔫}.indicator
        (F.tailCoeff c) W ≤ b.devCoeff * ((C.L ^ k : ℕ) : ℝ) ^ 2 * tailSum c.tailRate r) :
    ∑' W, (F.deviationGroups 𝔫).indicator (fun W ↦ Real.exp (F.θ W + c.ν * W.2.size C.M +
        extentRate c.ν Λ * W.2.extent (termGroupScale W) (boxConstant * C.M) C.M) * y W) W ≤
      b.devCoeff * deviationQuantity c.tailRate (t.label.Ω k) (traversalSites γ (C.L ^ k) 𝔫)
        (C.L ^ k) (boxConstant * C.M) U := by
  set Ω := t.label.Ω k
  set S := traversalSites γ (C.L ^ k) 𝔫
  set m := deviationLevel Ω S (C.L ^ k) (boxConstant * C.M) U
  set τ := fun W : TermGroup C γ t.label.ord_le ↦
    W.2.stepReachIndex (termGroupScale W) (boxConstant * C.M) (C.L ^ k) 𝔫
  set β := (F.deviationGroups 𝔫).indicator (F.tailCoeff c)
  have hβ : 0 ≤ β := fun W ↦ Set.indicator_nonneg (fun W hW ↦ tailCoeff_nonneg (hcoeff W hW)) W
  have hR : 0 < boxConstant * C.M * C.L ^ k := by
    have := C.L_pos
    unfold boxConstant CubeSystem.M
    positivity
  have hterm : ∀ W, (F.deviationGroups 𝔫).indicator (fun W ↦ Real.exp (F.θ W +
      c.ν * W.2.size C.M + extentRate c.ν Λ * W.2.extent (termGroupScale W) (boxConstant * C.M)
        C.M) * y W) W ≤ β W * m (τ W) := by
    intro W
    by_cases hW : W ∈ F.deviationGroups 𝔫
    swap
    · simp [β, Set.indicator_of_notMem hW]
    rw [Set.indicator_of_mem hW, show β W = F.tailCoeff c W from Set.indicator_of_mem hW _]
    obtain ⟨𝔪, h𝔪, h1, h2⟩ := W.2.exists_mem_traversalsAt_div (pow_pos C.L_pos _)
      (pow_dvd_pow _ W.1.isLt) hW.2
    have hne : S.Nonempty := by
      obtain ⟨p, -, hp⟩ := mem_image.1 hW.2
      change (traversalSites γ (C.L ^ k) 𝔫).Nonempty
      rw [← hp]
      exact traversalSites_nonempty p.2
    obtain ⟨hτ1, hτ⟩ := W.2.stepReachIndex_spec (termGroupScale W) (boxConstant * C.M) hne hR
    have hsub : plaquettesMeeting (W.2.comparisonRegion (termGroupScale W) (boxConstant * C.M) 𝔪)
        ⊆ nearPlaquettes Ω S (boxConstant * C.M * (τ W + 1) * C.L ^ k) :=
      subset_inter (plaquettesMeeting_mono (hΩ W hW 𝔪 h𝔪))
        (plaquettesMeeting_mono (hτ 𝔪 h𝔪 h1 h2))
    have hdev : W.2.insertionDeviation (termGroupScale W) (boxConstant * C.M) 𝔪 U ≤
        W.2.domain.card * (termGroupScale W : ℝ) ^ 2 * m (τ W) := by
      rw [show m (τ W) = _ from deviationLevel_of_ne_zero _ _ _ _ _ (Nat.one_le_iff_ne_zero.1 hτ1)]
      exact mul_le_mul_of_nonneg_left (maxPlaqDev_mono U hsub) (by positivity)
    calc Real.exp (F.θ W + c.ν * W.2.size C.M +
          extentRate c.ν Λ * W.2.extent (termGroupScale W) (boxConstant * C.M) C.M) * y W
        = Real.exp (c.ν * W.2.size C.M +
            extentRate c.ν Λ * W.2.extent (termGroupScale W) (boxConstant * C.M) C.M) *
            (Real.exp (F.θ W) * y W) := by
          rw [add_assoc, Real.exp_add]
          ring
      _ ≤ Real.exp (c.ν * W.2.size C.M +
            extentRate c.ν Λ * W.2.extent (termGroupScale W) (boxConstant * C.M) C.M) *
            (F.perInsertionCoeff W * (W.2.domain.card * (termGroupScale W : ℝ) ^ 2 * m (τ W))) := by
          refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
          exact (hY W hW 𝔪 h𝔪).trans (mul_le_mul_of_nonneg_left hdev (hcoeff W hW))
      _ = F.tailCoeff c W * m (τ W) := by
          unfold tailCoeff
          ring
  have hsR : Summable fun W ↦ β W * m (τ W) :=
    Summable.of_nonneg_of_le (fun W ↦ mul_nonneg (hβ W) (deviationLevel_nonneg _ _ _ _ _ _))
      (fun W ↦ mul_le_mul_of_nonneg_left (deviationLevel_le _ _ _ _ _ _) (hβ W))
      (hs.mul_right _)
  refine (Summable.tsum_le_tsum hterm (Summable.of_nonneg_of_le (fun W ↦ Set.indicator_nonneg
    (fun W _ ↦ mul_nonneg (Real.exp_pos _).le (hy W)) W) hterm hsR) hsR).trans ?_
  refine tsum_mul_deviationLevel_le (c.tailRate_pos hΛ) hβ hs hb _ _ _ _ _ fun r hr ↦ ?_
  refine le_of_eq_of_le (tsum_congr fun W ↦ ?_) (htail r hr)
  simp only [β, Set.indicator_indicator]
  congr 1
  ext W
  simp [τ, and_comm]

/-- **[WL] `lem:tail-to-sum`** at the background of the term: at every field `x` of the support of
the term and every traversal `𝔫` of the step `k`, the groups `W` of the deviation species of a
dressed loop with `𝔫` in an interval satisfy
`Σ_W e^{θ(W) + ν σ(W) + ν_e ext(W)} ‖Y_W(x)‖ ≤ C_χ ρ̃_k δ*_𝔫(U_k)`, with `b.devCoeff = C_χ ρ̃_k ≥ 0`
and the background `U_k` of the term at `x`.  This is the first term of `eq:insertion-bound`
with its weights. -/
theorem IsDressed.tsum_deviationGroups_le [Fintype κ] (h : F.IsDressed π c b a hG) (hΛ : 0 < Λ)
    (hb : 0 ≤ b.devCoeff) {x : t.Field} (hx : t.integrand x ≠ 0) (𝔫 : κ × ℕ) :
    ∑' W, (F.deviationGroups 𝔫).indicator (fun W ↦ Real.exp (F.θ W + c.ν * W.2.size C.M +
        extentRate c.ν Λ * W.2.extent (termGroupScale W) (boxConstant * C.M) C.M) *
          ‖F.insertionAt a hG x W‖) W ≤
      b.devCoeff * deviationQuantity c.tailRate (t.label.Ω k) (traversalSites γ (C.L ^ k) 𝔫)
        (C.L ^ k) (boxConstant * C.M) (t.backgroundField x) :=
  tsum_deviationGroups_le_of_perInsertion hΛ hb 𝔫 _ (fun _ ↦ norm_nonneg _)
    (fun W hW ↦ h.perInsertionCoeff_nonneg W hW.1) (fun W hW ↦ h.comparisonRegion_subset W hW.1)
    (fun W hW ↦ h.perInsertion_le x hx W hW.1) (h.summable_tailCoeff 𝔫) (h.tsum_tailCoeff_le 𝔫)

end DressedLoopForm

end CoreLean.WilsonLoop
