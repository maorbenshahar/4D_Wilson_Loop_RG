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
* `CoreTerm.BoxNormaliserNeZero`: the hypothesis "`𝒩^r_X > 0` wherever `Π_X` does not vanish" of
  `lem:r-integrals`; `CoreTerm.RIntegralsSetting`: the hypotheses of `lem:r-integrals` and
  `lem:r-decomposition` on a term.

## Main statements

* `Label.RChoice.sum_treatsSmallOld`: a sum over the choices which treat small and old components
  is the sum over the sets `𝒳` of small and old components and the subsets `𝒳₁ ⊆ 𝒳`.
* `CoreTerm.sum_toMeasure_rOperationTerm`: the measures of the parts of `𝐑` on a term sum to
  `∑_𝒳 (Π_{X ∈ 𝒳} 𝐑_X) τ_{t,𝒳}`.
* `Density.toMeasure_rOperation`: the measure of `𝐑ϱ` is the Core's
  `∑_t ∑_𝒳 (Π_{X ∈ 𝒳} 𝐑_X) τ_{t,𝒳}`.
* **`lem:r-integrals`**: `eq:r-integrals` at `τ_{t,𝒳}`,
  `CoreTerm.sum_complexIntegral_rComponentsTerm_rDecompositionTerm` (complex form) and
  `CoreTerm.integral_rComponentsProd_rDecompositionTerm` (on measures, for a positive term);
  `Density.isPositive_rOperation`: `𝐑ϱ` is positive for a positive density;
  `Density.toMeasure_rOperation_apply_univ`: it has the total mass of `ϱ`
  (`CoreTerm.sum_mass_rOperationTerm` at each term).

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
* **The hypotheses.**  The Core's hypothesis "`𝒩^r_X > 0` wherever `Π_X` does not vanish" is
  asked at almost every field, for every isometry (`CoreTerm.BoxNormaliserNeZero`); on the carrier
  of `τ_{t,𝒳}` it gives the hypothesis of the statements on terms
  (`CoreTerm.BoxNormaliserNeZero.aeOnSupport_rDecompositionTerm`).  The total mass needs
  `lem:r-decomposition`, with its hypotheses, and the integrability of the densities; they are
  bundled with it in `CoreTerm.RIntegralsSetting`.  The positivity needs no hypothesis.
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

/-! ### The hypotheses of `lem:r-integrals` -/

/-- **The hypothesis of `lem:r-integrals` on a term** (Core): "`𝒩^r_X > 0` wherever `Π_X` does not
vanish", for every small and old component `X` of the label: at almost every field of the term at
which `Π_X` (formed with the isometry `r X` and the number `s`, `operationTestFactor`) does not
vanish, the normalisation `𝒩^R_X` of the box (`Label.boxNormaliser`) at the block field is
nonzero for every isometry `R`.  `𝒩^R_X` takes values in `[0, ∞]`, so `≠ 0` is the Core's `> 0`.
Every `R` is asked: the measure `ν_X` of `𝐑_X` is the mean over the isometries of the normalised
`ν^R_X`.  The Core asks it at every field; almost every field suffices. -/
def BoxNormaliserNeZero : Prop :=
  ∀ X, t.label.IsSmallOld P.toOperationParams X → ∀ᵐ x ∂t.measure,
    t.operationTestFactor P hL 𝔫 X (r X) s x ≠ 0 →
      ∀ R, t.label.boxNormaliser P X 𝔫 R s (t.toBlock x) ≠ 0

variable {t P hL 𝔫 r s} in
/-- **The hypothesis of `lem:r-integrals` gives `𝒩^R_X ≠ 0` on the carrier of `τ_{t,𝒳}`** for every
`X ∈ 𝒳`: the density of `τ_{t,𝒳}` vanishes where `Π_X` does
(`operationTestFactor_ne_zero_of_integrand_rDecompositionTerm_ne_zero`), under the hypotheses
`IsBoxMeasurable` of the box of `X`. -/
theorem BoxNormaliserNeZero.aeOnSupport_rDecompositionTerm (hN : t.BoxNormaliserNeZero P hL 𝔫 r s)
    {𝒳 : Finset (Finset (C.pi n t.label.ord_le).Idx)} {X : Finset (C.pi n t.label.ord_le).Idx}
    (hX𝒳 : X ∈ 𝒳) (hX : t.label.IsSmallOld P.toOperationParams X)
    (hB : t.label.IsBoxMeasurable P X 𝔫 (r X) s) :
    (t.rDecompositionTerm P hL 𝔫 r s 𝒳).AEOnSupport fun V ↦
      ∀ R, t.label.boxNormaliser P X 𝔫 R s V ≠ 0 :=
  (hN X hX).mono fun _ hx h0 ↦
    hx (t.operationTestFactor_ne_zero_of_integrand_rDecompositionTerm_ne_zero P hL 𝔫 hX𝒳 hB h0)

variable [NeZero N]

/-- **The hypotheses of `lem:r-integrals` on a term** (Core), with those of `lem:r-decomposition`
which the total mass needs:
* `rDecompositionSetting`: those of `thm:minimiser` on the stages and the box (deviation ledger
  #817), a box `Λ_X` which does not wrap around the torus (#815, #481), and the measurability of
  the factor of the box (#629), in every small and old component (`Label.IsRDecompositionSetting`);
* `isStagesGaugeInvariant`: `lem:stage-invariance`(ii), assumed (#477, #518);
* `isBoxMeanMeasurable`: the measures of the boxes are Borel in the field (#669);
* `integrable`: the density is integrable, the terms of the Core being finite measures;
* `boxNormaliserNeZero`: the hypothesis of `lem:r-integrals` (`BoxNormaliserNeZero`).

The total mass (`sum_mass_rOperationTerm`) needs all of them.  `eq:r-integrals`
(`sum_complexIntegral_rComponentsTerm_rDecompositionTerm`) needs only the measurability of the
boxes (`IsBoxMeasurable` and `IsBoxMeanMeasurable`), `integrable` and `boxNormaliserNeZero`, and
is stated with these. -/
structure RIntegralsSetting (B₃ : ℝ) : Prop where
  rDecompositionSetting : t.label.IsRDecompositionSetting P hL 𝔫 r s B₃
  isStagesGaugeInvariant : t.IsStagesGaugeInvariant P
  isBoxMeanMeasurable :
    ∀ X, t.label.IsSmallOld P.toOperationParams X → t.label.IsBoxMeanMeasurable P X 𝔫 s
  integrable : Integrable t.integrand t.measure
  boxNormaliserNeZero : t.BoxNormaliserNeZero P hL 𝔫 r s

/-! ### `lem:r-integrals` on a term -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- **`eq:r-integrals`** (Core, `lem:r-integrals`, in the complex form): for every set `𝒳` of small
and old components of the label of `τ_t` and every bounded strongly measurable `f` which does not
read the field on the bonds with an end in a box `Λ_X`, `X ∈ 𝒳`, the parts of
`Π_{X ∈ 𝒳} 𝐑_X τ_{t,𝒳}` (the terms `rOperationTerm` with the treated components `𝒳`) integrate
`f` to `∫ f dτ_{t,𝒳}`, under the hypothesis `BoxNormaliserNeZero` of `lem:r-integrals` and the
measurability of the boxes. -/
theorem sum_complexIntegral_rComponentsTerm_rDecompositionTerm
    {𝒳 : Finset (Finset (C.pi n t.label.ord_le).Idx)}
    (hX : ∀ X ∈ 𝒳, t.label.IsSmallOld P.toOperationParams X)
    (hB : ∀ X ∈ 𝒳, t.label.IsBoxMeasurable P X 𝔫 (r X) s)
    (H : ∀ X ∈ 𝒳, t.label.IsBoxMeanMeasurable P X 𝔫 s) (hN : t.BoxNormaliserNeZero P hL 𝔫 r s)
    (hF : Integrable t.integrand t.measure) {f : GField G (C.cellNum n) → E}
    (hf : StronglyMeasurable f) {c : ℝ} (hfc : ∀ W, ‖f W‖ ≤ c)
    (hfB : ∀ X ∈ 𝒳, ∀ v V, f (GField.glue (t.label.treatedBoxBonds P X) v V) = f V) :
    ∑ 𝒳₁ ∈ 𝒳.powerset, (t.label.rComponentsTerm P 𝔫 s 𝒳.toList 𝒳₁
      (t.rDecompositionTerm P hL 𝔫 r s 𝒳).toExpansionTerm).complexIntegral f =
      (t.rDecompositionTerm P hL 𝔫 r s 𝒳).complexIntegral f :=
  Label.sum_complexIntegral_rComponentsTerm_toList _ 𝒳 hX H
    (fun X hX𝒳 ↦ hN.aeOnSupport_rDecompositionTerm hX𝒳 (hX X hX𝒳) (hB X hX𝒳))
    (t.integrable_integrand_rDecompositionTerm P hL 𝔫 r s 𝒳 hF) hf hfc hfB

/-- **`eq:r-integrals`** (Core, `lem:r-integrals`, in its form on measures), for a positive term:
`∫ f d(Π_{X ∈ 𝒳} 𝐑_X τ_{t,𝒳}) = ∫ f dτ_{t,𝒳}` for every set `𝒳` of small and old components and
every bounded strongly measurable `f` which does not read the field on the bonds with an end in a
box `Λ_X`, `X ∈ 𝒳`, under the hypothesis `BoxNormaliserNeZero` of `lem:r-integrals` and the
measurability of the boxes. -/
theorem integral_rComponentsProd_rDecompositionTerm (ht : t.IsPositive)
    {𝒳 : Finset (Finset (C.pi n t.label.ord_le).Idx)}
    (hX : ∀ X ∈ 𝒳, t.label.IsSmallOld P.toOperationParams X)
    (hB : ∀ X ∈ 𝒳, t.label.IsBoxMeasurable P X 𝔫 (r X) s)
    (H : ∀ X ∈ 𝒳, t.label.IsBoxMeanMeasurable P X 𝔫 s) (hN : t.BoxNormaliserNeZero P hL 𝔫 r s)
    (hF : Integrable t.integrand t.measure) {f : GField G (C.cellNum n) → E}
    (hf : StronglyMeasurable f) {c : ℝ} (hfc : ∀ W, ‖f W‖ ≤ c)
    (hfB : ∀ X ∈ 𝒳, ∀ v V, f (GField.glue (t.label.treatedBoxBonds P X) v V) = f V) :
    ∫ V, f V ∂t.label.rComponentsProd P 𝔫 s 𝒳 hX (t.rDecompositionTerm P hL 𝔫 r s 𝒳).toMeasure =
      ∫ V, f V ∂(t.rDecompositionTerm P hL 𝔫 r s 𝒳).toMeasure :=
  Label.integral_rComponentsProd_toMeasure 𝒳 hX (t.isPositive_rDecompositionTerm P hL 𝔫 r s 𝒳 ht) H
    (fun X hX𝒳 ↦ hN.aeOnSupport_rDecompositionTerm hX𝒳 (hX X hX𝒳) (hB X hX𝒳))
    (t.integrable_integrand_rDecompositionTerm P hL 𝔫 r s 𝒳 hF) hf hfc hfB

/-- **The parts of `𝐑` on a positive term have its total mass** (Core, `lem:r-integrals`, the total
mass, at one term): `eq:r-integrals` at `f = 1` for each `𝒳`
(`Label.sum_mass_rComponentsTerm_toList`), then `lem:r-decomposition`
(`sum_mass_rDecompositionTerm`). -/
theorem sum_mass_rOperationTerm [ConnectedSpace G.carrier] {B₃ : ℝ} (ht : t.IsPositive)
    (h : t.RIntegralsSetting P hL 𝔫 r s B₃) :
    ∑ ρ : {ρ : t.label.RChoice // ρ.TreatsSmallOld P.toOperationParams},
      (t.rOperationTerm P hL 𝔫 r s ρ.1).mass = t.mass := by
  refine (Label.RChoice.sum_treatsSmallOld _ fun 𝒳 𝒳₁ ↦ (t.label.rComponentsTerm P 𝔫 s 𝒳.toList
    𝒳₁ (t.rDecompositionTerm P hL 𝔫 r s 𝒳).toExpansionTerm).mass).trans ?_
  rw [← t.sum_mass_rDecompositionTerm P hL 𝔫 r s h.rDecompositionSetting h.isStagesGaugeInvariant
    ht (ht.integrable_iff.1 h.integrable)]
  refine sum_congr rfl fun 𝒳 h𝒳 ↦ ?_
  have hX (X) (hX𝒳 : X ∈ 𝒳) : t.label.IsSmallOld P.toOperationParams X :=
    Label.mem_smallOldComponents.1 (mem_powerset.1 h𝒳 hX𝒳)
  exact Label.sum_mass_rComponentsTerm_toList _ 𝒳 hX
    (fun X hX𝒳 ↦ h.isBoxMeanMeasurable X (hX X hX𝒳)) fun X hX𝒳 ↦
      h.boxNormaliserNeZero.aeOnSupport_rDecompositionTerm hX𝒳 (hX X hX𝒳)
        (h.rDecompositionSetting X (hX X hX𝒳)).isBoxMeasurable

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

/-- **`𝐑ϱ` is positive for a positive density** (Core, `lem:r-integrals`, the positivity:
`lem:r-normalisation`(i) with the positivity of the factors `Π^Θ_X` and `1 - P_X`), with no
further hypothesis. -/
theorem isPositive_rOperation (hϱ : ϱ.toDensityExpansion.IsPositive) :
    (ϱ.rOperation P hL 𝔫 r s).IsPositive := fun p ↦
  Label.isPositive_rComponentsTerm ((ϱ.term p.1).isPositive_rDecompositionTerm P hL 𝔫 (r p.1) s _
    (hϱ p.1))

/-- **`𝐑ϱ` has the total mass of `ϱ`** (Core, `lem:r-integrals`), for a positive density whose
terms satisfy the hypotheses `CoreTerm.RIntegralsSetting` (with constants `B₃ i` of
`thm:minimiser`): "with `f = 1`, the sum over `t` and `𝒳`, and Lemma `lem:r-decomposition`"
(`CoreTerm.sum_mass_rOperationTerm`). -/
theorem toMeasure_rOperation_apply_univ [NeZero N] [ConnectedSpace G.carrier]
    {B₃ : ϱ.Index → ℝ} (hϱ : ϱ.toDensityExpansion.IsPositive)
    (h : ∀ i, (ϱ.term i).RIntegralsSetting P hL 𝔫 (r i) s (B₃ i)) :
    (ϱ.rOperation P hL 𝔫 r s).toMeasure Set.univ = ϱ.toMeasure Set.univ := by
  rw [DensityExpansion.toMeasure_apply_univ, DensityExpansion.toMeasure_apply_univ]
  refine (tsum_sigma' (β := fun i ↦
    {ρ : (ϱ.term i).label.RChoice // ρ.TreatsSmallOld P.toOperationParams})
    fun p ↦ ((ϱ.term p.1).rOperationTerm P hL 𝔫 (r p.1) s p.2.1).mass).trans ?_
  simp only [tsum_fintype]
  exact tsum_congr fun i ↦ (ϱ.term i).sum_mass_rOperationTerm P hL 𝔫 (r i) s (hϱ i) (h i)

end Density

end WilsonLoop

end CoreLean
