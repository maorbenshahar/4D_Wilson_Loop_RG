module

public import CoreLean.WilsonLoop.Proof.GroupWeight
public import CoreLean.WilsonLoop.Proof.ProductionBound
public import CoreLean.WilsonLoop.Proof.ProductionConstant

/-!
# The cube estimate from rooted vertex sums — [WL] `thm:size-bound`

## Main definitions

`StepGroup.vertices` consists of the vertices occurring in groups of the step.
The dependent vertices are the left summands, members and old occurrences.

## Main statements

* `SimpleGraph.tsum_indicator_le_of_rootedSumLE` sums a bound on the fibres of a
  map to finite vertex sets over the objects contributing at a point.
* `StepGroup.vertexSet_mem_connectedFinsetsMeeting` places each new group in the count.
* `StepGroup.sizeBound_of_rootedSumLE` supplies the cube estimate for
  `StepGroup.tsum_production_le`, given the rooted totals and group products.
* `StepGroup.exists_sizeBound_of_rootedSumLE` constructs nonnegative real products
  from the finite cube sums.

## Implementation notes

We extend the vertex weights by zero outside the image. The two polymer kinds
are both free, so the tree estimate saves the last term of `eq:size-bound-new`.
The fibre sums are in `ℝ≥0∞` throughout. Only the summable majorant is real.

## References

[WL] `eq:vertex-weights`, `lem:group-weight`, `prop:rooted-sums`, `thm:size-bound`,
`eq:size-bound-new`, `prop:collar-count`.
-/

@[expose] public section

open Finset SimpleGraph
open scoped ENNReal

noncomputable section

namespace SimpleGraph

variable {V Q I : Type*} {K : V → Finset Q} {w : V → ℝ} {d : V → Prop}
  {ν F O : ℝ}

/-- Restrict the rooted estimate to a set of vertices, extending the weights by zero
([WL] `prop:rooted-sums`, used on the vertices that occur in the count). -/
theorem RootedSumLE.indicator_mul {U : Set V} {f : V → ℝ}
    (h : RootedSumLE K (fun v ↦ v ∈ U ∧ d v) (fun v ↦ w v * f v) F) :
    RootedSumLE K d (fun v ↦ U.indicator w v * f v) F := by
  classical
  intro x s hs
  simp_rw [← Set.indicator_mul_left U w f, Set.indicator, ← sum_filter]
  refine h x _ fun v hv ↦ ?_
  obtain ⟨hvs, hvU⟩ := mem_filter.1 hv
  exact ⟨(hs v hvs).1, hvU, (hs v hvs).2⟩

/-- [WL] `thm:size-bound`, the count with an arbitrary map `S` to vertex sets.
Only the fibres hit by the contributing objects `s` need a bound, which may count
all objects of the fibre. Free vertices may form singleton sets. -/
theorem tsum_indicator_le_of_rootedSumLE (s : Set I) (S : I → Finset V) (a : I → ℝ≥0∞)
    (x : Q) (hw : ∀ v, 0 ≤ w v) (hν : 0 < ν) (hE : F + O ≤ ν / 2)
    (hf : RootedSumLE K (¬d ·) (fun v ↦ w v * Real.exp (2 * (ν * #(K v)))) F)
    (hd : RootedSumLE K d (fun v ↦ w v * Real.exp (2 * (ν * #(K v)))) O)
    (hmem : ∀ i ∈ s, S i ∈ connectedFinsetsMeeting K d x)
    (hfibre : ∀ i ∈ s, ∑' j : {j // S j = S i}, a j ≤
      ENNReal.ofReal (Real.exp (2 * ν) / ν) * ∏ v ∈ S i, ENNReal.ofReal (w v)) :
    ∑' i, s.indicator a i ≤
      ENNReal.ofReal (Real.exp (2 * ν) / ν * (F + 2 * (F + O) / ν * O)) := by
  classical
  obtain ⟨hsum, htree⟩ := tsum_prod_le_of_rootedSumLE hw hν hE hf hd x
  let T := connectedFinsetsMeeting K d x
  let b := fun C : Finset V ↦ ENNReal.ofReal (Real.exp (2 * ν) / ν) *
    ENNReal.ofReal (∏ v ∈ C, w v)
  have hle (C : Finset V) :
      ∑' j : S ⁻¹' {C}, s.indicator a j ≤ T.indicator b C := by
    by_cases hit : ∃ i ∈ s, S i = C
    · obtain ⟨i, hi, rfl⟩ := hit
      rw [Set.indicator_of_mem (hmem i hi)]
      dsimp only [b]
      rw [ENNReal.ofReal_prod_of_nonneg fun v _ ↦ hw v]
      exact (tsum_le_tsum fun j : S ⁻¹' {S i} ↦ s.indicator_le_self a j).trans (hfibre i hi)
    have hout (j : S ⁻¹' {C}) : (j : I) ∉ s := fun hj ↦ hit ⟨j, hj, j.property⟩
    simp [hout]
  rw [← tsum_fiberwise (s.indicator a) S]
  refine (tsum_le_tsum hle).trans ?_
  rw [← _root_.tsum_subtype T b]
  dsimp only [b]
  rw [ENNReal.tsum_mul_left, ← ENNReal.ofReal_tsum_of_nonneg
    (fun _ ↦ prod_nonneg fun v _ ↦ hw v) hsum, ENNReal.ofReal_mul (by positivity)]
  exact mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal htree)

end SimpleGraph

namespace CoreLean.WilsonLoop

/-- Counting every polymer as a free root saves the last, nonnegative term in
[WL] `eq:size-bound-new`. Taking `A = Eα + E'α` gives the bracket of `eq:collar-count`
for groups modelled by `StepGroup`. The count with collar occurrences, exterior
tensors and suprema over outer fields and the collar space remains open. -/
theorem le_sizeBoundTotal {ν A B O : ℝ} (hν : 0 ≤ ν) (hA : 0 ≤ A) (hBO : 0 ≤ B + O) :
    A + B + 2 * (A + B + O) / ν * O ≤ sizeBoundTotal ν A B O := by
  rw [sizeBoundTotal, div_mul_eq_mul_div (2 : ℝ) ν (A + B + O)]
  exact le_add_of_nonneg_right (by positivity)

namespace StepGroup

open TermConstituent

variable {C : CubeSystem} {κ : Type*} [DecidableEq κ] {γ : κ → List (Bond C.size)}
  {k : ℕ} {hk : k + 1 ≤ C.k} {N : ℕ} {G : GaugeGroup N} {t : CoreTerm C G k}
  {d : κ → ℕ} {F : DressedLoopForm t γ (d := d)}
  {P : Finset (Finset (C.pi (k + 1) hk).Idx)} (A : StepGroup hk F P)

variable (hk F P) in
/-- The vertex universe of the count in [WL] `thm:size-bound`. In particular a
polymer occurs with its set of clusters after forgetting the link choices. -/
def vertices : Set (TermConstituent γ t.label.ord_le hk) :=
  {v | ∃ A : StepGroup hk F P, v ∈ A.vertexSet}

theorem vertexSet_subset_vertices : (A.vertexSet : Set _) ⊆ vertices hk F P :=
  fun _ hv ↦ ⟨A, hv⟩

/-- [WL] `eq:vertex-weights`. A constituent assigned to a member or occurrence
vertex is that vertex itself. -/
theorem vertexOf_eq_self_of_isLeft {u} (h : (A.vertexOf u).isLeft) :
    A.vertexOf u = u := by
  classical
  rcases u with ((W | o) | M)
  · rw [vertexOf] at h ⊢
    split_ifs at h ⊢ <;> first | contradiction | rfl
  · rfl
  · contradiction

/-- A singleton on the dependent side comes from a single old member
([WL] `thm:size-bound`). An occurrence must be tied to a member. -/
theorem exists_single_member_of_vertexSet_eq_singleton
    {v : TermConstituent γ t.label.ord_le hk} (hv : v.isLeft) (he : A.vertexSet = {v}) :
    ∃ W, A.constituents = {.inl (.inl W)} := by
  classical
  have hconst : A.constituents = {v} := by
    refine eq_singleton_iff_nonempty_unique_mem.2 ⟨A.isMergeConnected.1, ?_⟩
    intro u hu
    have e := (eq_singleton_iff_unique_mem.1 he).2 _ (mem_image_of_mem A.vertexOf hu)
    exact (A.vertexOf_eq_self_of_isLeft (e.symm ▸ hv)).symm.trans e
  rcases v with ((W | o) | M)
  · exact ⟨W, hconst⟩
  · have ho : .inl (.inr o) ∈ A.constituents := hconst.symm ▸ mem_singleton_self _
    obtain ⟨_, _, W, hW, _⟩ := A.isTerm.carriersValid.exists_incompatible o ho
    simp [hconst] at hW
  · contradiction

variable [Fintype κ] {Λ : ℝ}

/-- The weight used in the production estimate equals the summand of
[WL] `eq:group-weight` at the product including transport. -/
theorem weightedSize_groupProduct (c : DressedLoopConstants Λ) (τ : ℝ) (p : ℝ≥0∞) :
    A.weightedSize 0 (5 / 2 * c.ν) (extentRate c.ν Λ) (A.groupProduct τ p) =
      A.groupWeight c τ p := by
  rw [weightedSize, zero_add, ENNReal.ofReal_mul (Real.exp_pos _).le,
    ENNReal.ofReal_natCast, mul_right_comm, groupWeight]

/-- A finite cube sum provides real product bounds for [WL] `eq:group-product`.
The exponential and the cube count are strictly positive. This lets us pass to a
real product on contributing groups even for factors defined by suprema. -/
theorem exists_ofReal_eq_groupProduct {c : DressedLoopConstants Λ} {τ : ℝ}
    {p : StepGroup hk F P → ℝ≥0∞}
    (hfin : ∀ Δ, ∑' A : StepGroup hk F P, {A | A.IsMadeAt (.inr Δ)}.indicator
      (fun A ↦ A.groupWeight c τ (p A)) A < ⊤) :
    ∃ B : StepGroup hk F P → ℝ, (∀ A, 0 ≤ B A) ∧ ∀ A Δ, A.IsMadeAt (.inr Δ) →
      ENNReal.ofReal (B A) = A.groupProduct τ (p A) := by
  classical
  have hex (A : StepGroup hk F P) : ∃ b : ℝ, 0 ≤ b ∧
      ∀ Δ, A.IsMadeAt (.inr Δ) → ENNReal.ofReal b = A.groupProduct τ (p A) := by
    by_cases h : ∃ Δ, A.IsMadeAt (.inr Δ)
    · obtain ⟨Δ, hΔ⟩ := h
      have hlt := lt_of_le_of_lt (le_tsum _ A) (hfin Δ)
      rw [Set.indicator_of_mem hΔ] at hlt
      have hprod : A.groupProduct τ (p A) ≠ ⊤ := by
        intro htop
        have hcard := card_pos.2 A.toInsertionGroup.domain_nonempty
        rw [groupWeight, htop, ENNReal.mul_top (by positivity),
          ENNReal.top_mul (by positivity)] at hlt
        exact lt_irrefl _ hlt
      exact ⟨_, ENNReal.toReal_nonneg, fun _ _ ↦ ENNReal.ofReal_toReal hprod⟩
    exact ⟨0, le_rfl, fun Δ hΔ ↦ (h ⟨Δ, hΔ⟩).elim⟩
  choose B hB hprod using hex
  exact ⟨B, hB, hprod⟩

variable {π : ∀ i, UnitaryRep G (d i)}
  {c : DressedLoopConstants Λ} {b : DressedLoopBounds} {a : ℂ} {hG : G.LieInput}
  {m : ℕ} [NeZero m] {hm : C.L ^ (k + 1) * m = C.size} {ℓ : κ → Loop m} {r : ℕ}
  (hF : F.IsDressed π c b a hG) (hP : ∀ Z ∈ P, Cubes.IsConn Z)
  (hγ : IsStepLoops γ (C.L ^ (k + 1)) m hm ℓ Λ r)

include hF hP hγ in
/-- Each new group at a cube contributes a connected set meeting that cube
([WL] `thm:size-bound`). A lone polymer is allowed even if it touches members. -/
theorem vertexSet_mem_connectedFinsetsMeeting {Δ} (h : A.IsMadeAt (.inr Δ)) :
    A.vertexSet ∈ connectedFinsetsMeeting (vertexCubes Λ) (fun v ↦ v.isLeft) Δ := by
  classical
  refine ⟨A.connected_vertexSet hF hP hγ, ?_, fun _ hv he ↦
    h.1 (A.exists_single_member_of_vertexSet_eq_singleton hv he)⟩
  obtain ⟨u, hu, hx⟩ := mem_biUnion.1 (A.domain_subset hF hγ h.2)
  exact ⟨_, mem_image_of_mem _ hu, A.cubeSet_subset_vertexCubes_vertexOf Λ u hx⟩

variable {τ : ℝ} (hΛ : 2 ≤ Λ) (hτ : τ ≤ c.ν / C.M)
  {X : Type*} {D : Set X}
  {φ : X → Multiset (Finset (C.pi (k + 1) hk).Idx) → ℂ}
  {φ₀ : Multiset (Finset (C.pi (k + 1) hk).Idx) → ℂ}
  {φb : Multiset (Finset (C.pi (k + 1) hk).Idx) → ℝ}
  {H : MarkedConstituent (C.pi k t.label.ord_le) (C.pi (k + 1) hk)
    (TermGroup C γ t.label.ord_le) → X → ℝ≥0∞}
  {R : MarkedConstituent (C.pi k t.label.ord_le) (C.pi (k + 1) hk)
    (TermGroup C γ t.label.ord_le) → ℝ≥0∞}
  {w : TermConstituent γ t.label.ord_le hk → ℝ}
  (hb : ClusterBounds P D φ φ₀ φb)
  (hH : ∀ M, .inr M ∈ vertices hk F P → ∀ x ∈ D, H M x ≤ R M)
  (hw : ∀ v ∈ vertices hk F P, 0 ≤ w v)
  (hmajor : ∀ v ∈ vertices hk F P,
    ENNReal.ofReal (Real.exp (4 * c.ν * vertexSize Λ v)) *
      vertexActivity F (fun M ↦ R M * ∏ Γ ∈ M.clusters, clusterCharge φb Γ) v ≤
        ENNReal.ofReal (w v))
  {Ef Eo : ℝ}

include hF hP hγ hΛ hτ hb hH hw hmajor in
/-- [WL] `thm:size-bound` for the actual product of factors on any evaluation set.
The free total `Ef` counts all polymer roots, and `Eo` counts member and occurrence
roots. Both rooted sums run only over vertices realised by groups. -/
theorem tsum_groupWeight_le_of_rootedSumLE (hE : Ef + Eo ≤ c.ν / 2)
    (hf : RootedSumLE (vertexCubes Λ) (fun v ↦ v ∈ vertices hk F P ∧ ¬v.isLeft)
      (fun v ↦ w v * Real.exp (2 * (c.ν * #(vertexCubes Λ v)))) Ef)
    (ho : RootedSumLE (vertexCubes Λ) (fun v ↦ v ∈ vertices hk F P ∧ v.isLeft)
      (fun v ↦ w v * Real.exp (2 * (c.ν * #(vertexCubes Λ v)))) Eo)
    (Δ : (C.pi (k + 1) hk).Idx) :
    ∑' A : StepGroup hk F P, {A | A.IsMadeAt (.inr Δ)}.indicator
        (fun A ↦ A.groupWeight c τ (A.factorProduct D φ φ₀ H)) A ≤
      ENNReal.ofReal (Real.exp (2 * c.ν) / c.ν * (Ef + 2 * (Ef + Eo) / c.ν * Eo)) := by
  refine tsum_indicator_le_of_rootedSumLE _ vertexSet _ Δ
    (Set.indicator_nonneg hw) c.ν_pos hE hf.indicator_mul ho.indicator_mul
    (fun A ha ↦ A.vertexSet_mem_connectedFinsetsMeeting hF hP hγ ha) ?_
  intro A _
  have hM := fun M h ↦ hH M (A.vertexSet_subset_vertices (mem_toRight.1 h))
  refine (tsum_weight_vertexSet_le hF hP hγ hΛ hτ D φ φ₀ φb A.vertexSet H R hb hM).trans ?_
  refine mul_le_mul' le_rfl (prod_le_prod fun v hv ↦ ?_)
  have hv' := A.vertexSet_subset_vertices hv
  rw [Set.indicator_of_mem hv']
  exact hmajor v hv'

variable {Eα Eβ : ℝ} (hα : 0 ≤ Eα) (hβ : 0 ≤ Eβ)
  (hE : Eα + Eβ + Eo ≤ c.ν / 2)
  (hf : RootedSumLE (vertexCubes Λ) (fun v ↦ v ∈ vertices hk F P ∧ ¬v.isLeft)
      (fun v ↦ w v * Real.exp (2 * (c.ν * #(vertexCubes Λ v)))) (Eα + Eβ))
  (ho : RootedSumLE (vertexCubes Λ) (fun v ↦ v ∈ vertices hk F P ∧ v.isLeft)
      (fun v ↦ w v * Real.exp (2 * (c.ν * #(vertexCubes Λ v)))) Eo)

include hF hP hγ hΛ hτ hb hH hw hmajor hα hβ hE hf ho

/-- The cube inequality of [WL] `eq:size-bound-new`, in the form used by
`tsum_production_le`. Any partition supplying the two totals suffices. The real product
`B` need agree with `eq:group-product` only on contributing groups.

Replacing `Eα` by `Eα + E'α` gives the bracket of `eq:collar-count` for `StepGroup`.
The full `prop:collar-count` still needs the collar occurrences `ξ'`, exterior tensors
and suprema over outer fields and the collar space. -/
theorem sizeBound_of_rootedSumLE
    {B : StepGroup hk F P → ℝ}
    (hB : ∀ A Δ, A.IsMadeAt (.inr Δ) →
      ENNReal.ofReal (B A) = A.groupProduct τ (A.factorProduct D φ φ₀ H)) :
    SizeBound c.ν (extentRate c.ν Λ) (sizeBoundTotal c.ν Eα Eβ Eo) B := by
  intro Δ
  have h := tsum_groupWeight_le_of_rootedSumLE hF hP hγ hΛ hτ hb hH hw hmajor hE hf ho Δ
  refine le_trans (le_of_eq (tsum_congr ?_)) (h.trans ?_)
  · intro A
    by_cases ha : A.IsMadeAt (.inr Δ)
    · rw [Set.indicator_of_mem ha, Set.indicator_of_mem ha, hB A Δ ha,
        A.weightedSize_groupProduct]
    rw [Set.indicator_of_notMem ha, Set.indicator_of_notMem ha]
  · exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (le_sizeBoundTotal c.ν_pos.le hα (add_nonneg hβ (ho.nonneg Δ)))
      (div_nonneg (Real.exp_pos _).le c.ν_pos.le))

/-- [WL] `thm:size-bound` with a choice of nonnegative real products. The
rooted estimates themselves ensure finiteness wherever the production estimate
needs the product. The substitution `Eα ↦ Eα + E'α` gives only the bracket of
`eq:collar-count` for `StepGroup`. Groups with collar occurrences or exterior tensors
and the suprema over outer fields and the collar space remain outside this result. -/
theorem exists_sizeBound_of_rootedSumLE :
    ∃ B : StepGroup hk F P → ℝ, (∀ A, 0 ≤ B A) ∧
      (∀ A Δ, A.IsMadeAt (.inr Δ) →
        ENNReal.ofReal (B A) = A.groupProduct τ (A.factorProduct D φ φ₀ H)) ∧
      SizeBound c.ν (extentRate c.ν Λ) (sizeBoundTotal c.ν Eα Eβ Eo) B := by
  have h := tsum_groupWeight_le_of_rootedSumLE hF hP hγ hΛ hτ hb hH hw hmajor hE hf ho
  obtain ⟨B, hB, hprod⟩ :=
    exists_ofReal_eq_groupProduct fun Δ ↦ (h Δ).trans_lt ENNReal.ofReal_lt_top
  exact ⟨B, hB, hprod,
    sizeBound_of_rootedSumLE hF hP hγ hΛ hτ hb hH hw hmajor hα hβ hE hf ho hprod⟩

end StepGroup

end CoreLean.WilsonLoop
