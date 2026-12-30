module

public import CoreLean.WilsonLoop.Proof.PolymerCubeSets
public import CoreLean.WilsonLoop.Proof.TermFactors

/-!
# The weight of a group — [WL] `lem:group-weight`

## Main definitions

`StepGroup.vertexSet` groups touched members with their marked polymers and
retains the distinct clusters carried by each polymer.

## Main statements

`StepGroup.connected_vertexSet` and `StepGroup.tsum_weight_vertexSet_le` give
connectivity and the bound for a fixed vertex set.

## Implementation notes

We use the existing sum type of constituents for vertices. A polymer vertex has
empty link data and stores its cluster set in the vacuum field. It need not be
a valid constituent with that choice of carriers. Old occurrences already have
their multiplicities in this representation.

## References

[WL] `sec:count`, `eq:vertex-weights`, `eq:group-product`, `eq:group-weight`.
-/

@[expose] public section

open Finset SimpleGraph
open scoped ENNReal

noncomputable section

namespace CoreLean.WilsonLoop

variable {C : CubeSystem} {κ : Type*} [DecidableEq κ] {γ : κ → List (Bond C.size)}
  {k : ℕ} {hk : k ≤ C.k} {hk' : k + 1 ≤ C.k}

namespace MarkedConstituent

variable (M : MarkedConstituent (C.pi k hk) (C.pi (k + 1) hk') (TermGroup C γ hk))

/-- Retain exactly the quadruple of the polymer vertex ([WL] `sec:count`). -/
def forgetLinks : MarkedConstituent (C.pi k hk) (C.pi (k + 1) hk') (TermGroup C γ hk) :=
  { M with links := ∅, vacuum := M.clusters }

omit [DecidableEq κ] in
@[simp] theorem support_forgetLinks : M.forgetLinks.support = M.support := by
  simp [forgetLinks, support, domain, clusters, sup_union, sup_image, Function.comp_def,
    union_assoc]

section
omit [DecidableEq κ]

@[simp] theorem touched_forgetLinks : M.forgetLinks.touched = M.touched := rfl
@[simp] theorem polymer_forgetLinks : M.forgetLinks.polymer = M.polymer := rfl
@[simp] theorem clusters_forgetLinks : M.forgetLinks.clusters = M.clusters := by
  simp [clusters, forgetLinks]
@[simp] theorem cubeCount_forgetLinks : M.forgetLinks.cubeCount = M.cubeCount := by
  simp [cubeCount]

end

@[simp] theorem reach_forgetLinks : M.forgetLinks.reach = M.reach := by
  simp [reach, body]
@[simp] theorem occupied_forgetLinks : M.forgetLinks.occupied = M.occupied := rfl
@[simp] theorem window_forgetLinks [Finite κ] (Λ : ℝ) :
    M.forgetLinks.window Λ = M.window Λ := by
  simp [window, loopArc]

@[simp] theorem vertexCubes_forgetLinks [Finite κ] (Λ : ℝ) :
    M.forgetLinks.vertexCubes Λ = M.vertexCubes Λ := by
  simp [vertexCubes, TermConstituent.cubeSet, TermConstituent.bodyCubes]
@[simp] theorem vertexTraversals_forgetLinks [Finite κ] (Λ : ℝ) :
    M.forgetLinks.vertexTraversals Λ = M.vertexTraversals Λ := by
  simp [vertexTraversals, TermConstituent.windowTraversals, TermConstituent.window]
@[simp] theorem polymerCubeSize_forgetLinks [Finite κ] (Λ : ℝ) :
    M.forgetLinks.polymerCubeSize Λ = M.polymerCubeSize Λ := by
  simp [polymerCubeSize]

end MarkedConstituent

open scoped Classical in
/-- Count a shared cube or traversal only once in an occurrence ([WL] `lem:group-weight`). -/
theorem TermGroup.card_clusterCubeSet_add_le_clusterCubeSize [Finite κ]
    (Γ : Multiset (TermGroup C γ hk)) (g : CubeGrid C.size) (s : ℕ) (Λ : ℝ) :
    #(TermGroup.clusterCubeSet Γ g Λ) +
      #(placeTraversals γ s (Γ.toFinset.biUnion fun W ↦ W.window Λ)) / (C.M : ℝ) ≤
      TermGroup.clusterCubeSize Γ g s Λ := by
  simp only [TermGroup.clusterCubeSize, TermGroup.cubeSize, sum_add_distrib, ← sum_div,
    TermGroup.clusterCubeSet, TermGroup.windowTraversals, placeTraversals, biUnion_image]
  exact add_le_add (by exact_mod_cast card_biUnion_le)
    (div_le_div_of_nonneg_right (by exact_mod_cast card_biUnion_le) (by positivity))

namespace TermConstituent

variable [Finite κ] (Λ : ℝ)

/-- Cube sets for the graph of vertices ([WL] `eq:vertex-weights`). -/
def vertexCubes : TermConstituent γ hk hk' → Finset (C.pi (k + 1) hk').Idx
  | .inl o => cubeSet Λ (.inl o)
  | .inr M => M.vertexCubes Λ

/-- Traversals covered by a vertex ([WL] `lem:group-weight`, the exponent). -/
def vertexTraversals : TermConstituent γ hk hk' → Finset (κ × ℕ)
  | .inl o => windowTraversals (hk' := hk') Λ (.inl o)
  | .inr M => M.vertexTraversals Λ

/-- The number `s(v)` of [WL] `sec:count`. For an occurrence the sum runs over
distinct groups of its cluster. -/
def vertexSize : TermConstituent γ hk hk' → ℝ
  | .inl (.inl W) => W.cubeSize (C.pi (k + 1) hk') (C.L ^ (k + 1)) Λ
  | .inl (.inr o) => TermGroup.clusterCubeSize o.1 (C.pi (k + 1) hk') (C.L ^ (k + 1)) Λ
  | .inr M => M.polymerCubeSize Λ

open scoped Classical in
/-- Member, occurrence and polymer bounds from [WL] `lem:cube-set-sizes`, with
the class size of each tagged member. -/
def vertexSizeBound : TermConstituent γ hk hk' → ℝ
  | .inl (.inl W) => 3000 * Λ + 3 * 10 ^ 4 * Λ * (unitConstant Λ * W.2.size) / C.L
  | .inl (.inr o) => ∑ W ∈ o.1.toFinset,
      (3000 * Λ + 3 * 10 ^ 4 * Λ * (unitConstant Λ * W.2.size) / C.L)
  | .inr M => 33 + 121 * Λ * M.cubeCount +
      ∑ W ∈ M.touched, (3001 * Λ + 30100 * Λ * (unitConstant Λ * W.2.size) / C.L)

/-- The geometric cost of a vertex is at most its size ([WL] `lem:group-weight`). -/
theorem le_vertexSize (v : TermConstituent γ hk hk') :
    #(vertexCubes Λ v) + #(vertexTraversals Λ v) / (C.M : ℝ) ≤ vertexSize Λ v := by
  rcases v with ((W | o) | M)
  · exact le_rfl
  · exact TermGroup.card_clusterCubeSet_add_le_clusterCubeSize o.1 _ _ Λ
  · exact le_rfl

end TermConstituent

namespace StepGroup

open TermConstituent

variable {N : ℕ} {G : GaugeGroup N} {t : CoreTerm C G k} {d : κ → ℕ}
  {F : DressedLoopForm t γ (d := d)} {P : Finset (Finset (C.pi (k + 1) hk').Idx)}
  (A : StepGroup hk' F P)

open scoped Classical in
/-- The vertex responsible for a constituent ([WL] `lem:group-weight`).
A touched member belongs to its unique touching polymer. -/
def vertexOf : TermConstituent γ t.label.ord_le hk' → TermConstituent γ t.label.ord_le hk'
  | .inl (.inl W) =>
    if h : ∃ M, Sum.inr M ∈ A.constituents ∧ W ∈ M.touched then .inr h.choose.forgetLinks
    else .inl (.inl W)
  | .inl (.inr o) => .inl (.inr o)
  | .inr M => .inr M.forgetLinks

open scoped Classical in
/-- The finite vertex set `S(𝒢)` of [WL] `eq:group-weight`. -/
def vertexSet : Finset (TermConstituent γ t.label.ord_le hk') :=
  A.constituents.image A.vertexOf

/-- A touched member is assigned to its unique touching polymer ([WL] `lem:group-weight`). -/
theorem vertexOf_of_mem_touched {M W} (hM : .inr M ∈ A.constituents) (hW : W ∈ M.touched) :
    A.vertexOf (.inl (.inl W)) = .inr M.forgetLinks := by
  have h : ∃ M, Sum.inr M ∈ A.constituents ∧ W ∈ M.touched := ⟨M, hM, hW⟩
  rw [vertexOf, dite_eq_left h, A.isTerm.touchingValid.eq_of_mem_touched _ _ h.choose_spec.1 hM W
    h.choose_spec.2 hW]

/-- An untouched member is its own vertex ([WL] `eq:vertex-weights`). -/
theorem vertexOf_of_not_mem_touched {W}
    (h : ¬ ∃ M, Sum.inr M ∈ A.constituents ∧ W ∈ M.touched) :
    A.vertexOf (.inl (.inl W)) = .inl (.inl W) := by
  rw [vertexOf, dite_eq_right h]

/-- An old occurrence retains its cluster and multiplicity ([WL] `eq:vertex-weights`). -/
@[simp] theorem vertexOf_inl_inr (o) :
    A.vertexOf (.inl (.inr o)) = .inl (.inr o) := rfl

/-- The polymer vertex keeps the carried clusters ([WL] `eq:vertex-weights`). -/
@[simp] theorem vertexOf_inr (M) : A.vertexOf (.inr M) = .inr M.forgetLinks := rfl

/-- The vertex covers all the cubes and traversals of its constituent
([WL] `lem:group-weight`). -/
theorem vertexOf_covers [Finite κ] (Λ : ℝ) (u : TermConstituent γ t.label.ord_le hk') :
    TermConstituent.cubeSet Λ u ⊆ vertexCubes Λ (A.vertexOf u) ∧
      windowTraversals Λ u ⊆ vertexTraversals Λ (A.vertexOf u) := by
  classical
  rcases u with ((W | o) | M)
  · by_cases h : ∃ M, Sum.inr M ∈ A.constituents ∧ W ∈ M.touched
    · obtain ⟨M, hM, hW⟩ := h
      rw [A.vertexOf_of_mem_touched hM hW]
      simp only [vertexCubes, vertexTraversals, MarkedConstituent.vertexCubes_forgetLinks,
        MarkedConstituent.vertexTraversals_forgetLinks]
      exact ⟨fun _ hx ↦ mem_union_right _ (mem_biUnion.2 ⟨W, hW, hx⟩),
        fun _ hx ↦ mem_union_right _ (mem_biUnion.2 ⟨W, hW, hx⟩)⟩
    rw [A.vertexOf_of_not_mem_touched h]
    exact ⟨Subset.rfl, Subset.rfl⟩
  · rw [vertexOf_inl_inr]
    exact ⟨Subset.rfl, Subset.rfl⟩
  · simp only [vertexOf_inr, vertexCubes, vertexTraversals,
      MarkedConstituent.vertexCubes_forgetLinks, MarkedConstituent.vertexTraversals_forgetLinks]
    exact ⟨subset_union_left, subset_union_left⟩

theorem cubeSet_subset_vertexCubes_vertexOf [Finite κ] (Λ : ℝ)
    (u : TermConstituent γ t.label.ord_le hk') :
    TermConstituent.cubeSet Λ u ⊆ vertexCubes Λ (A.vertexOf u) :=
  (A.vertexOf_covers Λ u).1

theorem windowTraversals_subset_vertexTraversals_vertexOf [Finite κ] (Λ : ℝ)
    (u : TermConstituent γ t.label.ord_le hk') :
    windowTraversals Λ u ⊆ vertexTraversals Λ (A.vertexOf u) :=
  (A.vertexOf_covers Λ u).2

variable [Fintype κ] {Λ : ℝ} {π : ∀ c, UnitaryRep G (d c)}
  {c : DressedLoopConstants Λ} {b : DressedLoopBounds} {a : ℂ} {hG : G.LieInput}
  {m : ℕ} [NeZero m] {hm : C.L ^ (k + 1) * m = C.size} {ℓ : κ → Loop m} {r : ℕ}
  (hF : F.IsDressed π c b a hG) (hP : ∀ Z ∈ P, Cubes.IsConn Z)
  (hγ : IsStepLoops γ (C.L ^ (k + 1)) m hm ℓ Λ r)

include hF hP in
/-- The three size estimates of [WL] `lem:cube-set-sizes` at the vertex used by
`thm:size-bound`. A touched member is charged to its polymer. -/
theorem vertexSize_vertexOf_le
    (hloop : IsStepLoops γ (C.L ^ (k + 1)) m hm ℓ Λ (C.L ^ 2 * C.M))
    (hΛ : 2 ≤ Λ) (hL : 81 * Λ ≤ C.L) {u} (hu : u ∈ A.constituents) :
    vertexSize Λ (A.vertexOf u) ≤ vertexSizeBound Λ (A.vertexOf u) := by
  classical
  have hW (W) (hw : W ∈ F.groups) :
      W.cubeSize (C.pi (k + 1) hk') (C.L ^ (k + 1)) Λ ≤
        3000 * Λ + 3 * 10 ^ 4 * Λ * (unitConstant Λ * W.2.size) / C.L := by
    refine (W.cubeSize_le hk' hloop (hF.isConnected_domain W hw) hL).trans ?_
    gcongr
    exact hF.geomSize_le W hw
  have hM (M : MarkedConstituent (C.pi k t.label.ord_le) (C.pi (k + 1) hk')
      (TermGroup C γ t.label.ord_le)) (hmem : .inr M ∈ A.constituents) :
      vertexSize Λ (.inr M.forgetLinks) ≤ vertexSizeBound Λ (.inr M.forgetLinks) := by
    simpa [vertexSize, vertexSizeBound] using A.polymerCubeSize_le hF hP hloop hΛ hL hmem
  rcases u with ((W | o) | M)
  · by_cases h : ∃ M, Sum.inr M ∈ A.constituents ∧ W ∈ M.touched
    · obtain ⟨M, hm, hw⟩ := h
      rw [A.vertexOf_of_mem_touched hm hw]
      exact hM M hm
    rw [A.vertexOf_of_not_mem_touched h]
    exact hW W (A.mem_groups W hu)
  · have ho := (A.isTerm.isValidConstituent_inl_inr hu).2
    exact sum_le_sum fun W hw ↦ hW W (F.madeGroups_subset (ho.2 W (Multiset.mem_toFinset.1 hw)))
  · exact hM M hu

include hF hγ

include hP in
/-- Connectivity passes to the vertices ([WL] `lem:group-weight`). -/
theorem connected_vertexSet :
    ((pointGraph (vertexCubes Λ)).induce
      (A.vertexSet : Set (TermConstituent γ t.label.ord_le hk'))).Connected := by
  classical
  have H := connected_induce_iff_reachableIn.1 (A.connected_pointGraph hF hP hγ)
  have mem (u) (hu : u ∈ A.constituents) : A.vertexOf u ∈ A.vertexSet :=
    mem_image_of_mem _ hu
  refine connected_induce_iff_reachableIn.2 ⟨?_, ?_⟩
  · obtain ⟨u, hu⟩ := H.1
    exact ⟨_, mem u hu⟩
  intro v hv w hw
  obtain ⟨i, hi, rfl⟩ := mem_image.1 (mem_coe.1 hv)
  obtain ⟨j, hj, rfl⟩ := mem_image.1 (mem_coe.1 hw)
  have path := H.2 i hi j hj
  clear hv hw hi hj
  induction path with
  | refl => exact .rfl
  | @tail u v _ e ih =>
    apply ih.trans
    rcases eq_or_ne (A.vertexOf u) (A.vertexOf v) with h | h
    · rw [h]
    obtain ⟨-, x, hx, hy⟩ := pointGraph_adj.1 e.1
    exact (pointGraph_adj.2 ⟨h, x, A.cubeSet_subset_vertexCubes_vertexOf Λ u hx,
      A.cubeSet_subset_vertexCubes_vertexOf Λ v hy⟩).reachableIn (mem u e.2.1) (mem v e.2.2)

/-- The exponent may be charged to the vertices even when constituents share
a traversal ([WL] `lem:group-weight`). -/
theorem size_le_sum_vertexSize :
    A.toInsertionGroup.size C.M ≤ ∑ v ∈ A.vertexSet, vertexSize Λ v := by
  classical
  refine le_trans ?_ (sum_le_sum fun v _ ↦ le_vertexSize Λ v)
  rw [InsertionGroup.size, sum_add_distrib, ← sum_div]
  refine add_le_add ?_ (div_le_div_of_nonneg_right ?_ (by positivity))
  · norm_cast
    refine (A.card_domain_le hF hγ).trans ((card_le_card ?_).trans card_biUnion_le)
    intro x hx
    obtain ⟨u, hu, h⟩ := mem_biUnion.1 hx
    exact mem_biUnion.2 ⟨_, mem_image_of_mem _ hu, A.cubeSet_subset_vertexCubes_vertexOf Λ u h⟩
  norm_cast
  refine (card_le_card ((A.traversals_subset hF hγ).trans ?_)).trans card_biUnion_le
  intro z hz
  obtain ⟨u, hu, h⟩ := mem_biUnion.1 hz
  exact mem_biUnion.2 ⟨_, mem_image_of_mem _ hu,
    A.windowTraversals_subset_vertexTraversals_vertexOf Λ u h⟩

omit hF hγ

/-- [WL] `eq:group-product` including transport at rate `τ = c'π 𝔯`, for a product
`p` of the other factors. -/
def groupProduct (τ : ℝ) (p : ℝ≥0∞) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (τ * #(A.toInsertionGroup.traversals C.M))) * p

/-- The summand of [WL] `eq:group-weight`, with `ℓ` the domain count. -/
def groupWeight (c : DressedLoopConstants Λ) (τ : ℝ) (p : ℝ≥0∞) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (5 / 2 * c.ν * A.toInsertionGroup.size C.M +
    extentRate c.ν Λ * A.toInsertionGroup.extent C.M (boxConstant * C.M))) *
    A.groupProduct τ p * #A.toInsertionGroup.domain

/-- Finiteness of the weight implies finiteness of the product in [WL] `eq:group-weight`,
since the exponential and the domain count are positive. -/
theorem groupProduct_ne_top_of_groupWeight_ne_top {τ : ℝ} {p : ℝ≥0∞}
    (h : A.groupWeight c τ p ≠ ⊤) : A.groupProduct τ p ≠ ⊤ := by
  intro htop
  apply h
  have hcard := card_pos.2 A.toInsertionGroup.domain_nonempty
  rw [groupWeight, htop, ENNReal.mul_top (by positivity), ENNReal.top_mul (by positivity)]

variable {τ : ℝ} (hΛ : 2 ≤ Λ) (hτ : τ ≤ c.ν / C.M)

include hF hP hγ hΛ hτ in
/-- Uniform cost of the domain, comparison regions and transports in
[WL] `lem:group-weight`. Only `τ ≤ ν/M` of the transport constraint is needed. -/
theorem weight_le {s : ℝ} (hs : A.toInsertionGroup.size C.M ≤ s) (p : ℝ≥0∞) :
    A.groupWeight c τ p ≤ ENNReal.ofReal (Real.exp (2 * c.ν) / c.ν) *
      ENNReal.ofReal (Real.exp (4 * c.ν * s)) * p := by
  set W := A.toInsertionGroup
  set n := (#(W.traversals C.M) : ℝ)
  set q := (#W.domain : ℝ)
  have hν := c.ν_pos
  have hq : 0 ≤ q := by positivity
  have hn : 0 ≤ n := by positivity
  have he : extentRate c.ν Λ * W.extent C.M (boxConstant * C.M) ≤
      c.ν / 2 * q + 2 * c.ν := by
    refine (mul_le_mul_of_nonneg_left (A.extent_le hF hP hγ) c.extentRate_pos.le).trans ?_
    have hr : extentRate c.ν Λ ≤ c.ν / (2 * boxConstant) := by
      rw [extentRate, ← div_div]
      exact div_le_self (by positivity) (by linarith)
    refine (mul_le_mul_of_nonneg_right hr (by positivity)).trans ?_
    norm_num [boxConstant]
    nlinarith
  have hcost : 5 / 2 * c.ν * W.size C.M + extentRate c.ν Λ * W.extent C.M (boxConstant * C.M)
      + τ * n + c.ν * q ≤ 2 * c.ν + 4 * c.ν * s := by
    rw [InsertionGroup.size] at hs ⊢
    have ht := mul_le_mul_of_nonneg_right hτ hn
    rw [div_mul_eq_mul_div, mul_div_assoc] at ht
    linarith only [he, ht, mul_le_mul_of_nonneg_left hs hν.le,
      mul_nonneg hν.le (div_nonneg hn (Nat.cast_nonneg C.M))]
  rw [groupWeight, groupProduct, ← mul_assoc, mul_right_comm _ p, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
  rw [← Real.exp_add, div_mul_eq_mul_div (Real.exp _), ← Real.exp_add, le_div_iff₀ hν,
    mul_assoc (Real.exp _), mul_comm (↑(#A.toInsertionGroup.domain) : ℝ) c.ν]
  have h := (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp (c.ν * q))
  refine le_trans (mul_le_mul_of_nonneg_left h (Real.exp_pos _).le) ?_
  rw [← Real.exp_add]
  exact Real.exp_le_exp.mpr hcost

include hF hP hγ hΛ hτ in
/-- [WL] `lem:group-weight` for arbitrary vertex types and products. In particular
`V` can be a sum over any finite family of kinds with separate rooted totals.
No restriction on those totals is needed until `thm:size-bound`. -/
theorem tsum_weight_le {V I : Type*} (S : Finset V) (s : V → ℝ) (act : V → ℝ≥0∞)
    (g : I → StepGroup hk' F P) (p : I → ℝ≥0∞)
    (hs : ∀ i, (g i).toInsertionGroup.size C.M ≤ ∑ v ∈ S, s v)
    (hp : ∑' i, p i ≤ ∏ v ∈ S, act v) :
    ∑' i, (g i).groupWeight c τ (p i) ≤ ENNReal.ofReal (Real.exp (2 * c.ν) / c.ν) *
      ∏ v ∈ S, (ENNReal.ofReal (Real.exp (4 * c.ν * s v)) * act v) := by
  refine (tsum_le_tsum fun i ↦ (g i).weight_le hF hP hγ hΛ hτ (hs i) (p i)).trans ?_
  rw [ENNReal.tsum_mul_left, mul_assoc, prod_mul_distrib, mul_sum, Real.exp_sum,
    ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ (Real.exp_pos _).le]
  exact mul_le_mul' le_rfl (mul_le_mul' le_rfl hp)

variable {X : Type*} (D : Set X)
  (φ : X → Multiset (Finset (C.pi (k + 1) hk').Idx) → ℂ)
  (φ₀ : Multiset (Finset (C.pi (k + 1) hk').Idx) → ℂ)
  (B : Multiset (Finset (C.pi (k + 1) hk').Idx) → ℝ)

/-- The factors of the links and vacuum occurrences in [WL] `eq:group-product`,
with link suprema over `D`. We drop the carrier fractions, as in the count. -/
def clusterProduct : ℝ≥0∞ :=
  ∏ M ∈ A.constituents.toRight,
    (∏ l ∈ M.links, ⨆ x ∈ D, ‖linkFactor (φ x) φ₀ l‖ₑ) *
    ∏ Γ ∈ M.vacuum, ‖vacuumOccurrenceFactor φ₀ (vacuumCount A.constituents Γ) Γ‖ₑ

/-- The factor `ξ` for each distinct carried cluster ([WL] `eq:vertex-constants`). -/
def clusterCharge (Γ : Multiset (Finset (C.pi (k + 1) hk').Idx)) : ℝ≥0∞ :=
  let x := 2 * Real.exp (9 * Real.log 2 * (Γ.map card).sum) * B Γ
  ENNReal.ofReal (x * Real.exp x)

variable (S : Finset (TermConstituent γ t.label.ord_le hk'))

variable (P) in
/-- The cluster estimate used in [WL] `lem:group-weight`. The bound on `9 N φ̄`
is the consequence of Core `lem:fluctuation-kp`(iv) used in the count. -/
structure ClusterBounds : Prop where
  /-- Vacuum estimate. -/
  norm_φ₀_le : ∀ Γ, Cubes.IsCluster P Γ → ‖φ₀ Γ‖ ≤ B Γ
  /-- Uniform estimate over the evaluation set. -/
  norm_φ_le : ∀ Γ, Cubes.IsCluster P Γ → ∀ x ∈ D, ‖φ x Γ‖ ≤ B Γ
  /-- Smallness needed to count all selections of links. -/
  small : ∀ Γ, Cubes.IsCluster P Γ → 9 * ((Γ.map card).sum : ℝ) * B Γ ≤ 1 / 1000

omit [Fintype κ] in
/-- [WL] `lem:group-weight`, the clusters. For each carrier and cluster, sum over
nonempty selections of links and a possible vacuum occurrence. -/
theorem tsum_clusterProduct_le (hb : ClusterBounds P D φ φ₀ B) :
    ∑' g : {g : StepGroup hk' F P // g.vertexSet = S}, g.1.clusterProduct D φ φ₀ ≤
      ∏ M ∈ S.toRight, ∏ Γ ∈ M.clusters, clusterCharge B Γ := by
  sorry

variable (H : MarkedConstituent (C.pi k t.label.ord_le) (C.pi (k + 1) hk')
    (TermGroup C γ t.label.ord_le) → X → ℝ≥0∞)
  (R : MarkedConstituent (C.pi k t.label.ord_le) (C.pi (k + 1) hk')
    (TermGroup C γ t.label.ord_le) → ℝ≥0∞)

variable (F) in
/-- The activities in [WL] `sec:count` with polymer factor `R` before the clusters.
At the marked vertices `R` includes the reference exponential and touched members. -/
def vertexActivity : TermConstituent γ t.label.ord_le hk' → ℝ≥0∞
  | .inl (.inl W) => F.stepNorm W
  | .inl (.inr o) => ENNReal.ofReal (‖F.clusterNumber o.1‖ ^ o.2 / o.2.factorial)
  | .inr M => R M

/-- All factors except transport in [WL] `eq:group-product`. Here `H M x` is the norm
of the marked activity times the reference exponential. Old occurrence sequences
with the same multiplicities have already been summed. -/
def factorProduct : ℝ≥0∞ :=
  (∏ v ∈ A.vertexSet, vertexActivity F (fun M ↦ ⨆ x ∈ D, H M x) v) *
    A.clusterProduct D φ φ₀

include hF hP hγ hΛ hτ in
/-- [WL] `eq:group-weight` on any evaluation set. Use `eq:polymer-activity` without
the cluster factors for `R`. The step still needs `ClusterBounds` at `B = φ̄` from Core
`lem:fluctuation-kp`(iv), the vacuum activity bound and `κ ≥ 2⁹ (2 + 16 log 2)`,
and `hH` from [WL] `prop:marked-size` and Core `lem:fluctuation-kp`(ii). -/
theorem tsum_weight_vertexSet_le (hb : ClusterBounds P D φ φ₀ B)
    (hH : ∀ M ∈ S.toRight, ∀ x ∈ D, H M x ≤ R M) :
    ∑' g : {g : StepGroup hk' F P // g.vertexSet = S},
      g.1.groupWeight c τ (g.1.factorProduct D φ φ₀ H) ≤
      ENNReal.ofReal (Real.exp (2 * c.ν) / c.ν) *
        ∏ v ∈ S, (ENNReal.ofReal (Real.exp (4 * c.ν * vertexSize Λ v)) *
          vertexActivity F (fun M ↦ R M * ∏ Γ ∈ M.clusters, clusterCharge B Γ) v) := by
  refine tsum_weight_le hF hP hγ hΛ hτ S (vertexSize Λ) _
    (fun g : {g : StepGroup hk' F P // g.vertexSet = S} ↦ g.1)
    (fun g ↦ g.1.factorProduct D φ φ₀ H) ?_ ?_
  · intro g
    simpa only [g.property] using g.1.size_le_sum_vertexSize hF hγ
  have hS (g : {g : StepGroup hk' F P // g.vertexSet = S}) : g.1.vertexSet = S := g.property
  simp only [factorProduct, hS]
  rw [ENNReal.tsum_mul_left]
  refine (mul_le_mul' le_rfl (tsum_clusterProduct_le (F := F) D φ φ₀ B S hb)).trans ?_
  rw [prod_sum_eq_prod_toLeft_mul_prod_toRight, prod_sum_eq_prod_toLeft_mul_prod_toRight S
    (vertexActivity F (fun M ↦ R M * ∏ Γ ∈ M.clusters, clusterCharge B Γ)), mul_assoc]
  refine mul_le_mul' (le_of_eq (prod_congr rfl ?_)) ?_
  · rintro (W | o) _
    all_goals rfl
  simp only [vertexActivity, prod_mul_distrib]
  exact mul_le_mul' (prod_le_prod fun M h ↦ iSup₂_le (hH M h)) le_rfl

end StepGroup

end CoreLean.WilsonLoop
