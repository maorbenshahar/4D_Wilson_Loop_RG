module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import CoreLean.WilsonLoop.ForMathlib.Algebra.Order.BigOperators.Group.FinsetCover
public import CoreLean.WilsonLoop.ForMathlib.Combinatorics.SimpleGraph.Separated

/-!
# Sums over the connected sets of vertices which contain a given one

For weights `w ≥ 0` on the vertices of a graph, the sum over the connected finite sets `C ∋ p` of
the products of the weights of `C \ {p}`, and the criterion of Kotecký and Preiss for its bound.

## Main definitions

* `SimpleGraph.connectedSum Γ w U p`: the sum over the sets `D ⊆ U` with `D ∪ {p}` connected of the
  products of the weights of `D`.

## Main statements

* `SimpleGraph.connectedSum_erase_eq`, `SimpleGraph.mul_connectedSum_erase_eq`: it is a sum over the
  connected sets `C ∋ p`.
* `SimpleGraph.connectedSum_le_exp_sum`: the bound by the connected sets which contain a neighbour
  of `p`, the components of `D`.
* `SimpleGraph.connectedSum_le_exp`: if `∑_{q ~ p} w q * exp (a q) ≤ a p` for every `p`, the sum is
  at most `exp (a p)`.

## Implementation notes

The proof of the criterion is an induction on the finite set `U` in which the sets lie: a component
of `C \ {p}` contains a neighbour `q` of `p`, and its other vertices lie in `U \ {q}`.
-/

@[expose] public section

open Finset

namespace SimpleGraph

variable {ι : Type*} [DecidableEq ι] (Γ : SimpleGraph ι)

open Classical in
/-- **The sum over the sets `D ⊆ U` which are connected together with a vertex `p`** of the products
of the weights of `D`.  It is a sum over the connected sets `C = D ∪ {p}`, of the products of the
weights of `C \ {p}` (`connectedSum_erase_eq`). -/
noncomputable def connectedSum (w : ι → ℝ) (U : Finset ι) (p : ι) : ℝ :=
  ∑ D ∈ U.powerset with (Γ.induce ((insert p D : Finset ι) : Set ι)).Connected, ∏ i ∈ D, w i

variable {Γ} {w a : ι → ℝ} {U : Finset ι} {p : ι}

open Classical in
/-- **The sum over the connected sets `C ∋ p`** of the products of the weights of `C \ {p}`, for the
sets `C ⊆ U`. -/
theorem connectedSum_erase_eq (hp : p ∈ U) : Γ.connectedSum w (U.erase p) p =
    ∑ C ∈ U.powerset with p ∈ C ∧ (Γ.induce ((C : Finset ι) : Set ι)).Connected,
      ∏ i ∈ C.erase p, w i := by
  symm
  refine sum_nbij' (fun C ↦ C.erase p) (insert p) (fun C hC ↦ ?_) (fun D hD ↦ ?_) (fun C hC ↦ ?_)
    (fun D hD ↦ ?_) fun C _ ↦ rfl
  · obtain ⟨hCU, hpC, hC⟩ := mem_filter.1 hC
    exact mem_filter.2 ⟨mem_powerset.2 (erase_subset_erase p (mem_powerset.1 hCU)), by
      rwa [insert_erase hpC]⟩
  · obtain ⟨hDU, hD⟩ := mem_filter.1 hD
    exact mem_filter.2 ⟨mem_powerset.2 (insert_subset hp
      ((mem_powerset.1 hDU).trans (erase_subset p U))), mem_insert_self p D, hD⟩
  · exact insert_erase (mem_filter.1 hC).2.1
  · exact erase_insert fun h ↦ notMem_erase p U (mem_powerset.1 (mem_filter.1 hD).1 h)

open Classical in
/-- The sum over the connected sets `C ∋ p` of the products of the weights of `C`. -/
theorem mul_connectedSum_erase_eq (hp : p ∈ U) : w p * Γ.connectedSum w (U.erase p) p =
    ∑ C ∈ U.powerset with p ∈ C ∧ (Γ.induce ((C : Finset ι) : Set ι)).Connected,
      ∏ i ∈ C, w i := by
  rw [connectedSum_erase_eq hp, mul_sum]
  exact sum_congr rfl fun C hC ↦ mul_prod_erase C w (mem_filter.1 hC).2.1

/-- **Every component of `D` contains a neighbour of `p`**, if `D ∪ {p}` is connected and
`p ∉ D`. -/
theorem exists_adj_of_connected_insert {D : Finset ι} (hp : p ∉ D)
    (h : (Γ.induce ((insert p D : Finset ι) : Set ι)).Connected) {C : Finset ι}
    (hC : C ∈ (Γ.componentsIn D).parts) : ∃ q ∈ C, Γ.Adj q p := by
  by_contra! hno
  have hCD : C ⊆ D := (Γ.componentsIn D).le hC
  have hsep : Γ.Separated (C : Set ι) ((insert p (D \ C) : Finset ι) : Set ι) := by
    intro x hx y hy
    rcases mem_insert.1 (mem_coe.1 hy) with rfl | hy
    · exact ⟨fun hxp ↦ hp (hxp ▸ hCD hx), hno x hx⟩
    · exact separated_sdiff_of_mem_parts hC le_rfl x hx y hy
  obtain ⟨c, hc⟩ := (Γ.componentsIn D).nonempty_of_mem_parts hC
  have hsub : ((insert p D : Finset ι) : Set ι) ⊆ C ∪ ((insert p (D \ C) : Finset ι) : Set ι) := by
    intro x hx
    simp only [coe_insert, Set.mem_insert_iff, mem_coe, coe_sdiff, Set.mem_union,
      Set.mem_sdiff] at hx ⊢
    tauto
  rcases hsep.subset_or_subset h hsub with h | h
  · exact hp (hCD (h (mem_insert_self _ _)))
  · exact (hsep c hc c (h (mem_insert_of_mem (hCD hc)))).1 rfl

/-- **The connected sets are controlled by the connected sets which contain a neighbour**: with `𝒞`
the connected sets `C ⊆ U` which contain a neighbour of `p`, the sum `connectedSum` is at most
`exp (Σ_{C ∈ 𝒞} Π_C w)`, a set being determined by its components. -/
theorem connectedSum_le_exp_sum (hw : ∀ i, 0 ≤ w i) (hp : p ∉ U)
    (𝒞 : Finset (Finset ι)) (h𝒞 : ∀ C ⊆ U, (Γ.induce (C : Set ι)).Connected →
      (∃ q ∈ C, Γ.Adj q p) → C ∈ 𝒞) :
    Γ.connectedSum w U p ≤ Real.exp (∑ C ∈ 𝒞, ∏ i ∈ C, w i) := by
  classical
  have hprod : ∀ C : Finset ι, 0 ≤ ∏ i ∈ C, w i := fun C ↦ prod_nonneg fun i _ ↦ hw i
  have hinj : Function.Injective fun D : Finset ι ↦ (Γ.componentsIn D).parts :=
    Subtype.val_injective.comp (componentsInEquiv Γ).injective
  calc Γ.connectedSum w U p
      = ∑ S ∈ ({D ∈ U.powerset | (Γ.induce ((insert p D : Finset ι) : Set ι)).Connected}).image
          fun D ↦ (Γ.componentsIn D).parts, ∏ C ∈ S, ∏ i ∈ C, w i := by
        rw [sum_image hinj.injOn, connectedSum]
        refine sum_congr (by congr) fun D _ ↦ ?_
        exact (prod_congr (Γ.componentsIn D).biUnion_parts.symm fun _ _ ↦ rfl).trans
          (prod_biUnion (Γ.componentsIn D).disjoint)
    _ ≤ ∑ S ∈ 𝒞.powerset, ∏ C ∈ S, ∏ i ∈ C, w i := by
        refine sum_le_sum_of_subset_of_nonneg (fun S hS ↦ ?_) fun S _ _ ↦
          prod_nonneg fun C _ ↦ hprod C
        obtain ⟨D, hD, rfl⟩ := mem_image.1 hS
        obtain ⟨hDU, hD⟩ := mem_filter.1 hD
        rw [mem_powerset] at hDU ⊢
        exact fun C hC ↦ h𝒞 C (((Γ.componentsIn D).le hC).trans hDU)
          (connected_induce_of_mem_parts hC)
          (exists_adj_of_connected_insert (fun h ↦ hp (hDU h)) hD hC)
    _ = ∏ C ∈ 𝒞, (1 + ∏ i ∈ C, w i) := (prod_one_add _).symm
    _ ≤ Real.exp (∑ C ∈ 𝒞, ∏ i ∈ C, w i) := by
        rw [Real.exp_sum]
        refine prod_le_prod₀ (fun C _ ↦ by linarith [hprod C]) fun C _ ↦ ?_
        linarith [Real.add_one_le_exp (∏ i ∈ C, w i)]

/-- **The criterion of Kotecký and Preiss for the sums over connected sets**: if
`Σ_{q ~ p} w(q) e^{a(q)} ≤ a(p)` for every vertex `p`, the sum over the connected sets `C ∋ p` of
the products of the weights of `C \ {p}` is at most `e^{a(p)}`. -/
theorem connectedSum_le_exp [Fintype ι] [DecidableRel Γ.Adj] (hw : ∀ i, 0 ≤ w i)
    (hKP : ∀ p, ∑ q with Γ.Adj q p, w q * Real.exp (a q) ≤ a p) (hp : p ∉ U) :
    Γ.connectedSum w U p ≤ Real.exp (a p) := by
  classical
  induction U using Finset.strongInduction generalizing p with
  | H U ih =>
  set 𝒞 : Finset (Finset ι) :=
    {C ∈ U.powerset | (Γ.induce (C : Set ι)).Connected ∧ ∃ q ∈ C, Γ.Adj q p}
  refine (connectedSum_le_exp_sum hw hp 𝒞 fun C hC h hq ↦
    mem_filter.2 ⟨mem_powerset.2 hC, h, hq⟩).trans (Real.exp_le_exp.2 (le_trans ?_ (hKP p)))
  -- every set contains a neighbour `q` of `p`
  refine (sum_le_sum_sum_of_forall_exists_mem (t := {q | Γ.Adj q p}) (u := fun q ↦ {C ∈ 𝒞 | q ∈ C})
    (fun C hC ↦ ?_) fun _ _ C _ ↦ prod_nonneg fun i _ ↦ hw i).trans (sum_le_sum fun q _ ↦ ?_)
  · obtain ⟨-, -, q, hqC, hq⟩ := mem_filter.1 hC
    exact ⟨q, mem_filter.2 ⟨mem_univ q, hq⟩, mem_filter.2 ⟨hC, hqC⟩⟩
  · by_cases hqU : q ∈ U
    · refine le_trans ?_ (mul_le_mul_of_nonneg_left
        (ih (U.erase q) (erase_ssubset hqU) (notMem_erase q U)) (hw q))
      rw [mul_connectedSum_erase_eq hqU]
      refine sum_le_sum_of_subset_of_nonneg (fun C hC ↦ ?_) fun C _ _ ↦ prod_nonneg fun i _ ↦ hw i
      obtain ⟨hC, hqC⟩ := mem_filter.1 hC
      obtain ⟨hCU, hconn, -⟩ := mem_filter.1 hC
      exact mem_filter.2 ⟨hCU, hqC, hconn⟩
    · rw [filter_false_of_mem fun C hC hqC ↦
        hqU (mem_powerset.1 (mem_filter.1 hC).1 hqC), sum_empty]
      exact mul_nonneg (hw q) (Real.exp_pos _).le

end SimpleGraph
