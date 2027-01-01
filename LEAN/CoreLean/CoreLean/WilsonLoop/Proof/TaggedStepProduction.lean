module

public import CoreLean.WilsonLoop.Proof.ProductionBound
import CoreLean.WilsonLoop.Proof.StepGroupCovering

/-!
# The production sum of a form whose new groups come from the groups of a step

The estimates of [WL] `thm:size-bound` and `cor:production-bound` concern the groups of the step
(`StepGroup`). A form `H` of the next term has tagged groups (`TermGroup`). Here the production
sum `eq:size-bound` of `H` is bounded by the sum over the groups of the step, when every group of
`H` in the sum is the tagged group of one of them.

## Main statements

* `DressedLoopForm.weightedSize_toTaggedGroup` and `DressedLoopForm.tsum_taggedProduction_le`:
  the weight identity and sum comparison for a choice of size factor.
* `DressedLoopForm.productionWeight_toTaggedGroup`: the production weight of a tagged group of the
  step is its `StepGroup.weightedSize`.
* `DressedLoopForm.tsum_productionWeight_stepGroups_le`: the production sum at a cube or a
  traversal, with the further factor `e^{r ν σ}` for `r ≤ 7/16`.
* `DressedLoopForm.enhancedProduction_of_stepGroups`: the sum with the factor `e^{7/16 ν σ}` is at
  most `3/2 b`, and the domains of its groups are connected with at most `σ` cubes.

## Implementation notes

The set `E` removes groups from the sum, for instance those made by the `𝐑`-operation; it is empty
at an ordinary step. Only the class of the old form is used. Of the form `H` the theorems assume
that each group in the sum has a witness satisfying the bounds on `θ` and the production size.
When several groups of the step have the same tagged group, one such witness suffices.

## References

[WL] `def:groups-of-step`, `lem:group-covering`, `thm:size-bound`, `cor:production-bound`,
`eq:size-bound`, `lem:cross-wrapping`.
-/

@[expose] public section

open Finset
open scoped ENNReal

noncomputable section

namespace CoreLean.WilsonLoop

namespace DressedLoopForm

variable {C : CubeSystem} {κ : Type*} [DecidableEq κ] {γ : κ → List (Bond C.size)}
  {k N : ℕ} {Λ : ℝ} {G : GaugeGroup N} {t : CoreTerm C G k} {u : CoreTerm C G (k + 1)}
  {d : κ → ℕ} {hk : k + 1 ≤ C.k} {F : DressedLoopForm t γ (d := d)}
  {P : Finset (Finset (C.pi (k + 1) hk).Idx)} (H : DressedLoopForm u γ (d := d))
  (c : DressedLoopConstants Λ)

/-- [WL] `eq:size-bound`, including the extra exponential, with an arbitrary size factor
`S`. The same identity applies to a supremum on the current space and to the size recorded
at production (`eq:production-space`). -/
theorem weightedSize_toTaggedGroup [Finite κ] (r : ℝ) (A : StepGroup hk F P) {i : ℕ}
    {W : TermGroup C γ hk} (S : ℝ≥0∞)
    (hW : W = ⟨Fin.last k, A.toInsertionGroup.toTaggedGroup i C.M⟩) :
    ENNReal.ofReal (Real.exp (r * c.ν * W.2.size)) *
        (ENNReal.ofReal (Real.exp (H.θ W + W.sizeWeight c.ν Λ) * #W.2.domain) * S) =
      A.weightedSize (H.θ W) ((1 + r) * c.ν) (extentRate c.ν Λ) S := by
  have hsize : W.2.size = A.toInsertionGroup.size C.M := by subst hW; rfl
  have hextent : W.extent = A.toInsertionGroup.extent C.M (boxConstant * C.M) := by subst hW; rfl
  have hcard : #W.2.domain = #A.toInsertionGroup.domain := by subst hW; rfl
  rw [StepGroup.weightedSize, TermGroup.sizeWeight, hsize, hextent, hcard,
    ← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← mul_assoc, ← Real.exp_add]
  ring_nf

/-- **The production weight of a tagged group of the step** ([WL] `eq:size-bound`): with the
further factor `e^{r ν σ}` it is the weighted size of the group of the step, with the number `θ`
and the production size that the form `H` gives to the tagged group. -/
theorem productionWeight_toTaggedGroup [Finite κ] (r : ℝ) (A : StepGroup hk F P) {i : ℕ}
    {W : TermGroup C γ hk}
    (hW : W = ⟨Fin.last k, A.toInsertionGroup.toTaggedGroup i C.M⟩) :
    ENNReal.ofReal (Real.exp (r * c.ν * W.2.size)) * H.productionWeight c W =
      A.weightedSize (H.θ W) ((1 + r) * c.ν) (extentRate c.ν Λ) (H.productionSize W) := by
  exact weightedSize_toTaggedGroup H c r A (H.productionSize W) hW

variable {H c} {p : (κ × ℕ) ⊕ (C.pi (k + 1) hk).Idx} {E : Set (TermGroup C γ hk)}
  {m : ℕ} [NeZero m] {h : C.L ^ (k + 1) * m = C.size} {ℓ : κ → Loop m} {q : ℕ}
  {pack : StepGroup hk F P → TermGroup C γ hk} {tag : StepGroup hk F P → ℕ}

/-- [WL] `cor:production-bound` for a selected set of tags covered by groups made at `p`.
The weight on each tag is bounded by the corresponding step weight. The cube estimate
(`thm:size-bound`), coverage (`def:groups-of-step`) and bounds on `θ` and `S`
(`cor:production-bound`) are assumed here. -/
theorem tsum_taggedProduction_le [Finite κ] {B θ : StepGroup hk F P → ℝ} {R r : ℝ}
    {S : StepGroup hk F P → ℝ≥0∞} {s : Set (TermGroup C γ hk)} {w : TermGroup C γ hk → ℝ≥0∞}
    (hγ : IsStepLoops γ (C.L ^ (k + 1)) m h ℓ Λ q) (hr : r ≤ 7 / 16)
    (hcov : ∀ W ∈ s, ∃ A, A.IsMadeAt p ∧ pack A = W)
    (hB : StepGroup.SizeBound c.ν (extentRate c.ν Λ) R B)
    (hθ : ∀ A, A.IsMadeAt p → θ A ≤ c.ν * A.toInsertionGroup.size C.M / 16)
    (hS : ∀ A, A.IsMadeAt p → S A ≤
      ENNReal.ofReal (3 * Real.exp (c.ν * A.toInsertionGroup.size C.M) * B A))
    (hw : ∀ A, A.IsMadeAt p → w (pack A) ≤
      A.weightedSize (θ A) ((1 + r) * c.ν) (extentRate c.ν Λ) (S A)) :
    ∑' W, s.indicator w W ≤ ENNReal.ofReal (6 * Real.exp (2 * c.ν) / c.ν * R) := by
  refine le_trans ?_ (StepGroup.tsum_production_le hγ hB c.ν_pos.le hr p hθ hS)
  rw [← _root_.tsum_subtype, ← _root_.tsum_subtype]
  have hs : s ⊆ pack '' {A | A.IsMadeAt p} := hcov
  exact (tsum_mono_subtype w hs).trans ((tsum_image_le_tsum_comp w pack _).trans
    (tsum_le_tsum fun A ↦ hw A A.2))

/-- **The production sum of the next form** ([WL] `cor:production-bound`, `eq:size-bound`), over
its groups made at the cube or traversal `p` and outside `E`. Take `r = 0` for the production
clause and `r = 7/16` for the cross and wrapping species. For each group in the sum, `hcov`
assumes a group of the step at `p` with that tagged group (expected from `def:groups-of-step`).
It requires the upper bound on `θ` of `cor:production-bound` and assumes the production size
bound for this witness (expected from the same corollary). The cube estimate `hB` is assumed
here (expected from `thm:size-bound`). -/
theorem tsum_productionWeight_stepGroups_le [Finite κ] {B : StepGroup hk F P → ℝ} {R r : ℝ}
    (hγ : IsStepLoops γ (C.L ^ (k + 1)) m h ℓ Λ q) (hr : r ≤ 7 / 16)
    (hpack : ∀ A, pack A = ⟨Fin.last k, A.toInsertionGroup.toTaggedGroup (tag A) C.M⟩)
    (hcov : ∀ W ∈ H.groups, W.IsMadeAt p → W ∉ E → ∃ A, A.IsMadeAt p ∧ pack A = W ∧
      H.θ W ≤ c.ν * W.2.size / 16 ∧
      H.productionSize W ≤ ENNReal.ofReal (3 * Real.exp (c.ν * W.2.size) * B A))
    (hB : StepGroup.SizeBound c.ν (extentRate c.ν Λ) R B) :
    ∑' W, {W | W ∈ H.groups ∧ W.IsMadeAt p ∧ W ∉ E}.indicator
      (fun W ↦ ENNReal.ofReal (Real.exp (r * c.ν * W.2.size)) * H.productionWeight c W) W ≤
        ENNReal.ofReal (6 * Real.exp (2 * c.ν) / c.ν * R) := by
  -- Cap both quantities on all step groups. The caps leave the chosen witnesses unchanged.
  refine le_trans ?_ (StepGroup.tsum_production_le hγ hB c.ν_pos.le hr p
    (θ := fun A ↦ min (H.θ (pack A)) (c.ν * A.toInsertionGroup.size C.M / 16))
    (S := fun A ↦ min (H.productionSize (pack A))
      (ENNReal.ofReal (3 * Real.exp (c.ν * A.toInsertionGroup.size C.M) * B A)))
    (fun _ _ ↦ min_le_right _ _) (fun _ _ ↦ min_le_right _ _))
  rw [← _root_.tsum_subtype]
  choose A hA hAW hθ hS using fun W : {W | W ∈ H.groups ∧ W.IsMadeAt p ∧ W ∉ E} ↦
    hcov W W.2.1 W.2.2.1 W.2.2.2
  have hinj : Function.Injective A := fun W W' hWW' ↦
    Subtype.ext ((hAW W).symm.trans ((congrArg pack hWW').trans (hAW W')))
  refine (tsum_le_tsum fun W ↦ ?_).trans (tsum_comp_le_tsum_of_injective hinj _)
  have hsize : W.1.2.size = (A W).toInsertionGroup.size C.M := by
    rw [← hAW W, hpack]
    rfl
  rw [Set.indicator_of_mem (show A W ∈ {A : StepGroup hk F P | A.IsMadeAt p} from hA W),
    hAW W, ← hsize, min_eq_left (hθ W), min_eq_left (hS W)]
  exact (productionWeight_toTaggedGroup H c r (A W) ((hAW W).symm.trans (hpack _))).le

/-- **The production sum with the further factor, and the domains of its groups** ([WL]
`lem:group-covering`(iv), `cor:production-bound`, as used in the proof of `lem:cross-wrapping`(i)),
for the groups of the form `H` of the next term made at the cube or traversal `p` and outside `E`.
Their domains are connected with at most `σ(W)` cubes, and their production weights with the
factor `e^{7/16 ν σ(W)}` sum to at most `3/2 b`; for `b = C_{S'} ρ_{k+1}` this is the last
statement of `cor:production-bound`. For `E = ∅` the conclusion is
`DressedLoopForm.HasEnhancedProduction H c p (3 / 2 * b)`.

We assume the same witnesses, bounds on `θ` and production sizes, and cube estimate as in
`tsum_productionWeight_stepGroups_le`. The budget `hR` is assumed here (expected from
`cor:production-bound` for small coupling). -/
theorem enhancedProduction_of_stepGroups [Fintype κ] {π : ∀ i, UnitaryRep G (d i)}
    {d₀ : DressedLoopBounds} {a : ℂ} {hG : G.LieInput} {B : StepGroup hk F P → ℝ} {R b : ℝ}
    (hγ : IsStepLoops γ (C.L ^ (k + 1)) m h ℓ Λ q) (hF : F.IsDressed π c d₀ a hG)
    (hP : ∀ Z ∈ P, Cubes.IsConn Z)
    (hpack : ∀ A, pack A = ⟨Fin.last k, A.toInsertionGroup.toTaggedGroup (tag A) C.M⟩)
    (hcov : ∀ W ∈ H.groups, W.IsMadeAt p → W ∉ E → ∃ A, A.IsMadeAt p ∧ pack A = W ∧
      H.θ W ≤ c.ν * W.2.size / 16 ∧
      H.productionSize W ≤ ENNReal.ofReal (3 * Real.exp (c.ν * W.2.size) * B A))
    (hB : StepGroup.SizeBound c.ν (extentRate c.ν Λ) R B)
    (hR : 6 * Real.exp (2 * c.ν) / c.ν * R ≤ 3 / 2 * b) :
    (∀ W ∈ H.groups, W.IsMadeAt p → W ∉ E →
      Cubes.IsTouchConn W.2.domain ∧ (#W.2.domain : ℝ) ≤ W.2.size) ∧
    ∑' W, {W | W ∈ H.groups ∧ W.IsMadeAt p ∧ W ∉ E}.indicator
      (fun W ↦ ENNReal.ofReal (Real.exp (7 / 16 * c.ν * W.2.size)) * H.productionWeight c W) W ≤
        ENNReal.ofReal (3 / 2 * b) := by
  refine ⟨fun W hW hp hE ↦ ?_, (tsum_productionWeight_stepGroups_le hγ le_rfl hpack hcov hB).trans
    (ENNReal.ofReal_le_ofReal hR)⟩
  obtain ⟨A, -, rfl, -⟩ := hcov W hW hp hE
  rw [hpack A]
  exact ⟨A.isTouchConn_domain hF hP hγ, A.toInsertionGroup.card_domain_le_size C.M⟩

end DressedLoopForm

end CoreLean.WilsonLoop
