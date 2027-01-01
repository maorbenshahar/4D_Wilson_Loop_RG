module

public import CoreLean.WilsonLoop.Proof.ProductionBound
public import CoreLean.WilsonLoop.Proof.StepGroupCovering

/-!
# The production sum of a form whose new groups come from the groups of a step

The estimates of [WL] `thm:size-bound` and `cor:production-bound` concern the groups of the step
(`StepGroup`). A form `H` of the next term has tagged groups (`TermGroup`). Here the production
sum `eq:size-bound` of `H` is bounded by the sum over the groups of the step, when every group of
`H` in the sum is the tagged group of one of them.

## Main statements

* `DressedLoopForm.productionWeight_toTaggedGroup`: the production weight of a tagged group of the
  step is its `StepGroup.weightedSize`.
* `DressedLoopForm.tsum_productionWeight_stepGroups_le`: the production sum at a cube or a
  traversal, with the further factor `e^{r ν σ}` for `r ≤ 7/16`.
* `DressedLoopForm.enhancedProduction_of_stepGroups`: the sum with the factor `e^{7/16 ν σ}` is at
  most `3/2 b`, and the domains of its groups are connected with at most `σ` cubes.

## Implementation notes

The set `E` removes groups from the sum, for instance those made by the `𝐑`-operation; it is empty
at an ordinary step. Only the class of the old form is used. Of the form `H` the theorems assume
that its groups in the sum are covered, and the bounds of `θ` and of the production sizes; they
assume no clause of `def:dressed-loop` for `H`. The map from the groups of the step to the tagged
groups need not be injective.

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

/-- **The production weight of a tagged group of the step** ([WL] `eq:size-bound`): with the
further factor `e^{r ν σ}` it is the weighted size of the group of the step, with the number `θ`
and the production size that the form `H` gives to the tagged group. -/
theorem productionWeight_toTaggedGroup [Finite κ] (r : ℝ) (A : StepGroup hk F P) {i : ℕ}
    {W : TermGroup C γ hk}
    (hW : W = ⟨Fin.last k, A.toInsertionGroup.toTaggedGroup i C.M⟩) :
    ENNReal.ofReal (Real.exp (r * c.ν * W.2.size)) * H.productionWeight c W =
      A.weightedSize (H.θ W) ((1 + r) * c.ν) (extentRate c.ν Λ) (H.productionSize W) := by
  have hsize : W.2.size = A.toInsertionGroup.size C.M := by subst hW; rfl
  have hextent : W.extent = A.toInsertionGroup.extent C.M (boxConstant * C.M) := by subst hW; rfl
  have hcard : #W.2.domain = #A.toInsertionGroup.domain := by subst hW; rfl
  rw [productionWeight, StepGroup.weightedSize, TermGroup.sizeWeight, hsize, hextent, hcard,
    ← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← mul_assoc, ← Real.exp_add]
  ring_nf

variable {H c} {p : (κ × ℕ) ⊕ (C.pi (k + 1) hk).Idx} {E : Set (TermGroup C γ hk)}
  {m : ℕ} [NeZero m] {h : C.L ^ (k + 1) * m = C.size} {ℓ : κ → Loop m} {q : ℕ}
  {pack : StepGroup hk F P → TermGroup C γ hk} {tag : StepGroup hk F P → ℕ}

/-- **The production sum of the next form** ([WL] `cor:production-bound`, `eq:size-bound`), over
its groups made at the cube or traversal `p` and outside `E`. Take `r = 0` for the production
clause and `r = 7/16` for the cross and wrapping species. Assumed here: every group in the sum is
the tagged group of a group of the step at `p` (`hcov`; expected from `def:groups-of-step`), the
cube estimate (`hB`; expected from `thm:size-bound`) and the bound of the production sizes (`hS`;
expected from `cor:production-bound`). -/
theorem tsum_productionWeight_stepGroups_le [Finite κ] {B : StepGroup hk F P → ℝ} {R r : ℝ}
    (hγ : IsStepLoops γ (C.L ^ (k + 1)) m h ℓ Λ q) (hr : r ≤ 7 / 16)
    (hpack : ∀ A, pack A = ⟨Fin.last k, A.toInsertionGroup.toTaggedGroup (tag A) C.M⟩)
    (hcov : ∀ W ∈ H.groups, W.IsMadeAt p → W ∉ E → ∃ A, A.IsMadeAt p ∧ pack A = W)
    (hB : StepGroup.SizeBound c.ν (extentRate c.ν Λ) R B)
    (hθ : ∀ A, A.IsMadeAt p → H.θ (pack A) ≤ c.ν * A.toInsertionGroup.size C.M / 16)
    (hS : ∀ A, A.IsMadeAt p → H.productionSize (pack A) ≤
      ENNReal.ofReal (3 * Real.exp (c.ν * A.toInsertionGroup.size C.M) * B A)) :
    ∑' W, {W | W ∈ H.groups ∧ W.IsMadeAt p ∧ W ∉ E}.indicator
      (fun W ↦ ENNReal.ofReal (Real.exp (r * c.ν * W.2.size)) * H.productionWeight c W) W ≤
        ENNReal.ofReal (6 * Real.exp (2 * c.ν) / c.ν * R) := by
  refine le_trans ?_ (StepGroup.tsum_production_le hγ hB c.ν_pos.le hr p hθ hS)
  rw [← _root_.tsum_subtype]
  choose A hA hAW using fun W : {W | W ∈ H.groups ∧ W.IsMadeAt p ∧ W ∉ E} ↦
    hcov W W.2.1 W.2.2.1 W.2.2.2
  have hinj : Function.Injective A := fun W W' hWW' ↦
    Subtype.ext ((hAW W).symm.trans ((congrArg pack hWW').trans (hAW W')))
  refine (tsum_le_tsum fun W ↦ ?_).trans (tsum_comp_le_tsum_of_injective hinj _)
  rw [Set.indicator_of_mem (show A W ∈ {A : StepGroup hk F P | A.IsMadeAt p} from hA W), hAW W]
  exact (productionWeight_toTaggedGroup H c r (A W) ((hAW W).symm.trans (hpack _))).le

/-- **The production sum with the further factor, and the domains of its groups** ([WL]
`lem:group-covering`(iv), `cor:production-bound`, as used in the proof of `lem:cross-wrapping`(i)),
for the groups of the form `H` of the next term made at the cube or traversal `p` and outside `E`.
Their domains are connected with at most `σ(W)` cubes, and their production weights with the
factor `e^{7/16 ν σ(W)}` sum to at most `3/2 b`; for `b = C_{S'} ρ_{k+1}` this is the last
statement of `cor:production-bound`. Assumed here: every such group is the tagged group of a group
of the step at `p` (expected from `def:groups-of-step`), the cube estimate (expected from
`thm:size-bound`), the bounds of `θ` and of the production sizes (expected from
`cor:production-bound`), and the bound of the constant by `3/2 b` (expected for a small
coupling). -/
theorem enhancedProduction_of_stepGroups [Fintype κ] {π : ∀ i, UnitaryRep G (d i)}
    {d₀ : DressedLoopBounds} {a : ℂ} {hG : G.LieInput} {B : StepGroup hk F P → ℝ} {R b : ℝ}
    (hγ : IsStepLoops γ (C.L ^ (k + 1)) m h ℓ Λ q) (hF : F.IsDressed π c d₀ a hG)
    (hP : ∀ Z ∈ P, Cubes.IsConn Z)
    (hpack : ∀ A, pack A = ⟨Fin.last k, A.toInsertionGroup.toTaggedGroup (tag A) C.M⟩)
    (hcov : ∀ W ∈ H.groups, W.IsMadeAt p → W ∉ E → ∃ A, A.IsMadeAt p ∧ pack A = W)
    (hB : StepGroup.SizeBound c.ν (extentRate c.ν Λ) R B)
    (hR : 6 * Real.exp (2 * c.ν) / c.ν * R ≤ 3 / 2 * b)
    (hθ : ∀ A, A.IsMadeAt p → H.θ (pack A) ≤ c.ν * A.toInsertionGroup.size C.M / 16)
    (hS : ∀ A, A.IsMadeAt p → H.productionSize (pack A) ≤
      ENNReal.ofReal (3 * Real.exp (c.ν * A.toInsertionGroup.size C.M) * B A)) :
    (∀ W ∈ H.groups, W.IsMadeAt p → W ∉ E →
      Cubes.IsTouchConn W.2.domain ∧ (#W.2.domain : ℝ) ≤ W.2.size) ∧
    ∑' W, {W | W ∈ H.groups ∧ W.IsMadeAt p ∧ W ∉ E}.indicator
      (fun W ↦ ENNReal.ofReal (Real.exp (7 / 16 * c.ν * W.2.size)) * H.productionWeight c W) W ≤
        ENNReal.ofReal (3 / 2 * b) := by
  refine ⟨fun W hW hp hE ↦ ?_, (tsum_productionWeight_stepGroups_le hγ le_rfl hpack hcov hB hθ
    hS).trans (ENNReal.ofReal_le_ofReal hR)⟩
  obtain ⟨A, -, rfl⟩ := hcov W hW hp hE
  rw [hpack A]
  exact ⟨A.isTouchConn_domain hF hP hγ, A.toInsertionGroup.card_domain_le_size C.M⟩

end DressedLoopForm

end CoreLean.WilsonLoop
