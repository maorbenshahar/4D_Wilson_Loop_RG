import CoreLean.WilsonLoop.Core.RDecomposition
import CoreLean.WilsonLoop.Core.ROperation
import CoreLean.WilsonLoop.ForMathlib.MeasureTheory.Measure.Sum

/-!
# The operation `𝐑ϱ` on a density

The operation `𝐑` of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`, `def:r-operation`(iv))
maps a density `ϱ = ∑_t τ_t` of the order `n` to

`𝐑ϱ = ∑_t ∑_𝒳 (Π_{X ∈ 𝒳} 𝐑_X) τ_{t,𝒳}`,

the sum over the terms `τ_t` and the sets `𝒳` of small and old components of their labels, of the
product of the operations `𝐑_X` of the components (`Label.rComponentsProd`, `Core/ROperation.lean`)
applied to the terms `τ_{t,𝒳}` of `lem:r-decomposition` (`CoreTerm.rDecompositionTerm`).  Each
`𝐑_X` splits a term into its part of the first class and its part of the second class, so the
product splits `τ_{t,𝒳}` into parts indexed by the sets `𝒳₁ ⊆ 𝒳` of the components of the first
class (`Label.rComponentsTerm`); the pairs `𝒳₁ ⊆ 𝒳` are the choices `Label.RChoice` which treat
small and old components (`Label.RChoice.TreatsSmallOld`).  This file forms `𝐑ϱ` as an expansion
into labelled terms, one for each term `τ_t` and each such choice, with the new label of the
choice (`Label.rLabel`, the text after `lem:r-integrals`).

## Main definitions

* `Label.RChoice.treatsSmallOldEquiv`: the choices which treat small and old components are the
  pairs `𝒳₁ ⊆ 𝒳` of sets of small and old components; with it, they form a finite type.
* `CoreTerm.rOperationTerm`: the part `(𝒳, 𝒳₁)` of `𝐑` on a term `τ_t`, a labelled term.
* `CoreTerm.rOperationMeasure`: `∑_𝒳 (Π_{X ∈ 𝒳} 𝐑_X) τ_{t,𝒳}`, the operation on one term.
* `Density.rOperation`: the expansion `𝐑ϱ` (`def:r-operation`(iv)).

## Main statements

* `Label.RChoice.sum_treatsSmallOld`: a sum over the choices which treat small and old components
  is the sum over the sets `𝒳` of small and old components and the subsets `𝒳₁ ⊆ 𝒳`.
* `CoreTerm.sum_toMeasure_rOperationTerm`: the measures of the parts of `𝐑` on a term sum to
  `∑_𝒳 (Π_{X ∈ 𝒳} 𝐑_X) τ_{t,𝒳}`.
* `Density.toMeasure_rOperation`: the measure of `𝐑ϱ` is the Core's
  `∑_t ∑_𝒳 (Π_{X ∈ 𝒳} 𝐑_X) τ_{t,𝒳}`.

## Implementation notes

* **The isometries are parameters**: one signed permutation `r i X` of the axes for every term `i`
  and every small and old component `X` of its label (ledger #626), with which `φ_Λ` is formed in
  the factors `Π^Θ_X` and `P_X` of `τ_{t,𝒳}`.  The measure `ν_X` of `𝐑_X` is the mean over the
  isometries, so `𝐑_X` does not depend on them.  So is the number `s` of the critical set.
* **The terms of `𝐑ϱ` are labelled terms** (`DensityTerm`), with the new label of the Core.  The
  state, the action, the formation and the history of the new terms, which make `𝐑ϱ` a density
  of `CoreTerm`s, are `thm:r-operation`(i) and are not formed here (ledger #79, #626).
* **The coordinates of the stages.**  In a component of `𝒳` the Core writes the field of the label
  in the coordinates of the stages (`def:r-operation`(ii), `lem:stage-coordinates`); the terms here
  keep the coordinates of `τ_t` (ledger #806).  The measures are the same.
* **The condition `27 < L R_n`** of the new label follows from the standing `L ≥ 28` of the
  operation (`CubeSystem.lt_L_mul_R_of_le_L`).

## References

* Core, `def:r-operation`, `lem:r-decomposition`, `lem:r-integrals`, `eq:r-integrals`, the new
  label after `lem:r-integrals`, `thm:r-operation`.
-/

open Finset MeasureTheory

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ}

/-! ### The choices which treat small and old components -/

namespace Label.RChoice

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} (P : OperationParams)

/-- **The choices of an operation which treat small and old components are the pairs `𝒳₁ ⊆ 𝒳` of
sets of small and old components** (Core, `def:r-operation`(iv) and the new label after
`lem:r-integrals`): a choice is determined by its treated components and its components of the
first class (`eq_ofSmallOld`). -/
def treatsSmallOldEquiv : {ρ : ℓ.RChoice // ρ.TreatsSmallOld P} ≃
    (ℓ.smallOldComponents P).powerset.sigma fun 𝒳 ↦ 𝒳.powerset where
  toFun ρ := ⟨⟨ρ.1.treated, ρ.1.first⟩,
    mem_sigma.2 ⟨mem_powerset.2 ρ.2.treated_subset, mem_powerset.2 ρ.1.first_subset⟩⟩
  invFun p := ⟨ofSmallOld P p.1.1 p.1.2
    (fun _ hX ↦ mem_smallOldComponents.1 (mem_powerset.1 (mem_sigma.1 p.2).1 hX))
    (mem_powerset.1 (mem_sigma.1 p.2).2), treatsSmallOld_ofSmallOld P _ _ _ _⟩
  left_inv ρ := Subtype.ext (eq_ofSmallOld ρ.2).symm
  right_inv _ := rfl

@[simp]
theorem treatsSmallOldEquiv_apply_coe (ρ : {ρ : ℓ.RChoice // ρ.TreatsSmallOld P}) :
    (treatsSmallOldEquiv P ρ : Σ _ : Finset (Finset (C.pi n ℓ.ord_le).Idx), Finset _) =
      ⟨ρ.1.treated, ρ.1.first⟩ :=
  rfl

/-- The choices which treat small and old components form a finite type. -/
instance : Fintype {ρ : ℓ.RChoice // ρ.TreatsSmallOld P} :=
  Fintype.ofEquiv _ (treatsSmallOldEquiv P).symm

/-- **A sum over the choices which treat small and old components** of a function of the treated
components and of the components of the first class is the sum over the sets `𝒳` of small and old
components and over the subsets `𝒳₁ ⊆ 𝒳`. -/
theorem sum_treatsSmallOld {M : Type*} [AddCommMonoid M]
    (g : Finset (Finset (C.pi n ℓ.ord_le).Idx) → Finset (Finset (C.pi n ℓ.ord_le).Idx) → M) :
    ∑ ρ : {ρ : ℓ.RChoice // ρ.TreatsSmallOld P}, g ρ.1.treated ρ.1.first =
      ∑ 𝒳 ∈ (ℓ.smallOldComponents P).powerset, ∑ 𝒳₁ ∈ 𝒳.powerset, g 𝒳 𝒳₁ := by
  rw [sum_sigma', ← sum_coe_sort ((ℓ.smallOldComponents P).powerset.sigma fun 𝒳 ↦ 𝒳.powerset)
    fun p ↦ g p.1 p.2]
  exact Fintype.sum_equiv (treatsSmallOldEquiv P) (fun ρ ↦ g ρ.1.treated ρ.1.first)
    (fun p ↦ g p.1.1 p.1.2) fun _ ↦ rfl

end Label.RChoice

/-! ### The parts of the operation on a term -/

namespace CoreTerm

variable {C : CubeSystem} {G : GaugeGroup N} [CompactSpace G.carrier] {n : ℕ} (t : CoreTerm C G n)
  (P : ROperationParams) (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G)
  (r : Finset (C.pi n t.label.ord_le).Idx → SignedPerm (Fin 4)) (s : ℝ)

/-- **The part `(𝒳, 𝒳₁)` of the operation `𝐑` on a term `τ_t`** (Core, `def:r-operation`(iv)
and the new label after `lem:r-integrals`), for a choice `ρ` with the treated components `𝒳` and
the components `𝒳₁ ⊆ 𝒳` of the first class: the part of `Π_{X ∈ 𝒳} 𝐑_X` applied to `τ_{t,𝒳}` in
which the components of `𝒳₁` are of the first class and the others of the second
(`Label.rComponentsTerm`, for the order `𝒳.toList`), with the new label `Label.rLabel ρ`.  The
isometries `r` and the number `s` are those of the factors of `τ_{t,𝒳}`.  The state, the action,
the formation and the history of the new term are `thm:r-operation`(i), not formed here. -/
def rOperationTerm (ρ : t.label.RChoice) : DensityTerm C G n where
  toExpansionTerm := t.label.rComponentsTerm P 𝔫 s ρ.treated.toList ρ.first
    (t.rDecompositionTerm P hL 𝔫 r s ρ.treated).toExpansionTerm
  label := Label.rLabel ρ (C.lt_L_mul_R_of_le_L hL n)

@[simp]
theorem toExpansionTerm_rOperationTerm (ρ : t.label.RChoice) :
    (t.rOperationTerm P hL 𝔫 r s ρ).toExpansionTerm =
      t.label.rComponentsTerm P 𝔫 s ρ.treated.toList ρ.first
        (t.rDecompositionTerm P hL 𝔫 r s ρ.treated).toExpansionTerm :=
  rfl

@[simp]
theorem label_rOperationTerm (ρ : t.label.RChoice) :
    (t.rOperationTerm P hL 𝔫 r s ρ).label = Label.rLabel ρ (C.lt_L_mul_R_of_le_L hL n) :=
  rfl

/-- **The operation `𝐑` on one term** (Core, `def:r-operation`(iv)):
`∑_𝒳 (Π_{X ∈ 𝒳} 𝐑_X) τ_{t,𝒳}`, the sum over the sets `𝒳` of small and old components of the
label of `τ_t`, of the product of the operations of the components (`Label.rComponentsProd`)
applied to the measure of `τ_{t,𝒳}`. -/
def rOperationMeasure : Measure (GField G (C.cellNum n)) :=
  ∑ 𝒳 : (t.smallOldComponents P).powerset, t.label.rComponentsProd P 𝔫 s 𝒳.1
    (fun _ hX ↦ Label.mem_smallOldComponents.1 (mem_powerset.1 𝒳.2 hX))
    (t.rDecompositionTerm P hL 𝔫 r s 𝒳.1).toMeasure

/-- **The measures of the parts of `𝐑` on a term sum to `∑_𝒳 (Π_{X ∈ 𝒳} 𝐑_X) τ_{t,𝒳}`** (Core,
`def:r-operation`(iv)): `Label.sum_toMeasure_rComponentsTerm_toList` for each `𝒳`. -/
theorem sum_toMeasure_rOperationTerm :
    ∑ ρ : {ρ : t.label.RChoice // ρ.TreatsSmallOld P.toOperationParams},
      (t.rOperationTerm P hL 𝔫 r s ρ.1).toMeasure = t.rOperationMeasure P hL 𝔫 r s := by
  let g (𝒳 𝒳₁ : Finset (Finset (C.pi n t.label.ord_le).Idx)) :=
    (t.label.rComponentsTerm P 𝔫 s 𝒳.toList 𝒳₁
      (t.rDecompositionTerm P hL 𝔫 r s 𝒳).toExpansionTerm).toMeasure
  refine (Label.RChoice.sum_treatsSmallOld _ g).trans ?_
  rw [rOperationMeasure, ← sum_coe_sort _ fun 𝒳 ↦ ∑ 𝒳₁ ∈ 𝒳.powerset, g 𝒳 𝒳₁]
  exact sum_congr rfl fun 𝒳 _ ↦ Label.sum_toMeasure_rComponentsTerm_toList _ _ _

end CoreTerm

/-! ### The operation on a density -/

namespace Density

variable {C : CubeSystem} {G : GaugeGroup N} [CompactSpace G.carrier] {n : ℕ} (ϱ : Density C G n)
  (P : ROperationParams) (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G)
  (r : (i : ϱ.Index) → Finset (C.pi n (ϱ.term i).label.ord_le).Idx → SignedPerm (Fin 4)) (s : ℝ)

/-- **The operation `𝐑ϱ` on a density** (Core, `def:r-operation`(iv)), as an expansion into
labelled terms: for every term `τ_t` of `ϱ` and every choice `ρ` which treats small and old
components (a set `𝒳` of small and old components and its subset `𝒳₁` of the first class), the
part `CoreTerm.rOperationTerm` of `(Π_{X ∈ 𝒳} 𝐑_X) τ_{t,𝒳}`, with the new label.  Its measure is
`∑_t ∑_𝒳 (Π_{X ∈ 𝒳} 𝐑_X) τ_{t,𝒳}` (`toMeasure_rOperation`).  The isometries `r i` of the factors
of the terms `τ_{t,𝒳}` and the number `s` are parameters. -/
def rOperation : DensityExpansion C G n where
  Index := Σ i : ϱ.Index, {ρ : (ϱ.term i).label.RChoice // ρ.TreatsSmallOld P.toOperationParams}
  term p := (ϱ.term p.1).rOperationTerm P hL 𝔫 (r p.1) s p.2.1

@[simp]
theorem rOperation_Index : (ϱ.rOperation P hL 𝔫 r s).Index =
    Σ i : ϱ.Index, {ρ : (ϱ.term i).label.RChoice // ρ.TreatsSmallOld P.toOperationParams} :=
  rfl

@[simp]
theorem rOperation_term (i : ϱ.Index)
    (ρ : {ρ : (ϱ.term i).label.RChoice // ρ.TreatsSmallOld P.toOperationParams}) :
    (ϱ.rOperation P hL 𝔫 r s).term ⟨i, ρ⟩ = (ϱ.term i).rOperationTerm P hL 𝔫 (r i) s ρ.1 :=
  rfl

/-- **The measure of `𝐑ϱ` is `∑_t ∑_𝒳 (Π_{X ∈ 𝒳} 𝐑_X) τ_{t,𝒳}`** (Core, `def:r-operation`(iv)),
for every density: the sum over the terms of `CoreTerm.rOperationMeasure`. -/
theorem toMeasure_rOperation :
    (ϱ.rOperation P hL 𝔫 r s).toMeasure =
      Measure.sum fun i ↦ (ϱ.term i).rOperationMeasure P hL 𝔫 (r i) s := by
  refine (Measure.sum_sigma (κ := fun i ↦
    {ρ : (ϱ.term i).label.RChoice // ρ.TreatsSmallOld P.toOperationParams})
    fun p ↦ ((ϱ.term p.1).rOperationTerm P hL 𝔫 (r p.1) s p.2.1).toMeasure).trans ?_
  simp only [Measure.sum_fintype, CoreTerm.sum_toMeasure_rOperationTerm]

end Density

end WilsonLoop

end CoreLean
