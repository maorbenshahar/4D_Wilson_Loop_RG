import CoreLean.WilsonLoop.Core.RComponentComm

/-!
# The product `Π_{X ∈ 𝒳} 𝐑_X` of the operations of the components, and `lem:r-integrals`

The operation `𝐑` of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`, `def:r-operation`(iv))
applies to a term `τ_{t,𝒳}` the product `Π_{X ∈ 𝒳} 𝐑_X` of the operations
`𝐑_X τ = χ_n(X^{∼-6}) 𝐑̄'_X τ + (1 - χ_n(X^{∼-6})) 𝐑'_X τ` (`def:r-operation`(iii),
`eq:r-component`) of a set `𝒳` of small and old components; the operations of different components
commute (the remark after `def:r-operation`).  This file builds the product at the two levels on
which the single `𝐑_X` lives, and connects them.

* **On terms: a fold along a list.**  `𝐑_X` splits a term into two terms, the part `χ 𝐑̄'_X` of the
  first class and the part `(1 - χ) 𝐑'_X` of the second class (`Label.rComponentTerm`).  Applying
  the `𝐑_X` of the members of a list `l` in turn, with the first class exactly for the members of
  a set `𝒳₁`, gives the parts `Label.rComponentsTerm l 𝒳₁ t` of the product, one for each
  `𝒳₁ ⊆ l`.  The parts for two orders of the list are terms with different fields, so there is no
  order-free product of terms; every statement holds for every duplicate-free list.
* **On measures: the order-free product.**  `Label.rOperation 𝒳` is `Π_{X ∈ 𝒳} 𝐑_X` as a
  `Finset.noncommProd` in `AddMonoid.End` of the measures, the commutation being
  `Label.commute_rComponentAddHom`.
* **The bridge.**  The measures of the parts of a term sum to the product applied to its measure
  (`Label.sum_toMeasure_rComponentsTerm`), for every order of `𝒳`.

## Main definitions

* `CoreLean.WilsonLoop.Label.rComponentsTerm`: the parts of `Π_{X ∈ l} 𝐑_X` on a term.
* `Label.rOperation`: `Π_{X ∈ 𝒳} 𝐑_X` on measures (`def:r-operation`(iv)).

## Main statements

* `Label.sum_rComponentsTerm_of_forall_rComponentTerm`: the Core's "applying this to the components
  of `𝒳` in turn": a quantity which each `𝐑_X` keeps, on the terms satisfying a condition which the
  other `𝐑_Y` keep, is kept by the product.
* `Label.sum_complexIntegral_rComponentsTerm` (`eq:r-integrals`, complex form),
  `Label.isPositive_rComponentsTerm`, `Label.sum_mass_rComponentsTerm` (`lem:r-integrals`, the
  positivity and the mass, at a term), with their forms `_toList` for a finite set `𝒳`.
* `Label.rOperation_insert`, `Label.rOperation_eq_prod`: the product over `insert X 𝒳` and over a
  duplicate-free list.
* `Label.sum_toMeasure_rComponentsTerm`, `Label.sum_toMeasure_rComponentsTerm_toList`: the parts of
  the product on a term have the product of its measure as their sum.

## Implementation notes

* The hypothesis `𝒩^r_X > 0` of `lem:r-integrals` ("wherever `Π_X` does not vanish") is asked of
  the base term only, on the carrier of its measure (`ExpansionTerm.AEOnSupport`): the factor
  `Π^Θ_X` of `τ_{t,𝒳}` sits in the integrand, which vanishes where `Π_X` does.  It passes to the
  parts of the other components, whose boxes miss the bonds within `X`
  (`ExpansionTerm.AEOnSupport.boxNormaliser_rComponentTerm`).  Each statement asks for the
  one-component hypotheses (`Label.sum_complexIntegral_rComponentTerm`) for every member, and that
  the list has no duplicates.
* The total mass of `𝐑ϱ` (the last claim of `lem:r-integrals`) needs `lem:r-decomposition` as
  well, and is not stated here.

## References

* Core, `def:r-operation`(iii), (iv), `eq:r-component` and the remark after it,
  `lem:r-normalisation`, `lem:r-integrals`, `eq:r-integrals`.
-/

open Finset MeasureTheory ProbabilityTheory

noncomputable section

namespace CoreLean

namespace WilsonLoop

universe u

variable {N : ℕ}

namespace Label

variable {C : CubeSystem} {n : ℕ} (ℓ : Label C n) {G : GaugeGroup N} [CompactSpace G.carrier]
  (P : ROperationParams) (𝔫 : StageNumbers C G) (s : ℝ)

/-! ### The parts of the product on a term -/

section Term

/-- **The parts of `Π_{X ∈ l} 𝐑_X` on a term** (Core, `def:r-operation`(iii), (iv)): the
operations `𝐑_X` of the members of the list `l` applied in turn, the last member first, each with
its part of the first class (`χ 𝐑̄'_X`) for `X ∈ 𝒳₁` and its part of the second class
(`(1 - χ) 𝐑'_X`) otherwise (`rComponentTerm`).  The sets `𝒳₁ ⊆ l` index the parts; the members of
`𝒳₁` outside `l` play no role (`rComponentsTerm_congr`). -/
def rComponentsTerm (l : List (Finset (C.pi n ℓ.ord_le).Idx))
    (𝒳₁ : Finset (Finset (C.pi n ℓ.ord_le).Idx)) (t : ExpansionTerm.{u} (GField G (C.cellNum n))) :
    ExpansionTerm.{u} (GField G (C.cellNum n)) :=
  l.foldr (fun X u ↦ ℓ.rComponentTerm P X 𝔫 s (decide (X ∈ 𝒳₁)) u) t

variable {ℓ P 𝔫 s} {l : List (Finset (C.pi n ℓ.ord_le).Idx)}
  {𝒳₁ : Finset (Finset (C.pi n ℓ.ord_le).Idx)} (t : ExpansionTerm.{u} (GField G (C.cellNum n)))

@[simp]
theorem rComponentsTerm_nil : ℓ.rComponentsTerm P 𝔫 s [] 𝒳₁ t = t :=
  rfl

@[simp]
theorem rComponentsTerm_cons (X : Finset (C.pi n ℓ.ord_le).Idx) :
    ℓ.rComponentsTerm P 𝔫 s (X :: l) 𝒳₁ t =
      ℓ.rComponentTerm P X 𝔫 s (decide (X ∈ 𝒳₁)) (ℓ.rComponentsTerm P 𝔫 s l 𝒳₁ t) :=
  rfl

/-- The parts of the product depend on `𝒳₁` only through its members in `l`. -/
theorem rComponentsTerm_congr {𝒳₂ : Finset (Finset (C.pi n ℓ.ord_le).Idx)}
    (h : ∀ X ∈ l, X ∈ 𝒳₁ ↔ X ∈ 𝒳₂) :
    ℓ.rComponentsTerm P 𝔫 s l 𝒳₁ t = ℓ.rComponentsTerm P 𝔫 s l 𝒳₂ t := by
  induction l with
  | nil => simp only [rComponentsTerm_nil]
  | cons X l ih =>
    rw [rComponentsTerm_cons, rComponentsTerm_cons, ih fun Y hY ↦ h Y (List.mem_cons_of_mem X hY),
      decide_eq_decide.2 (h X List.mem_cons_self)]

/-- **A property of terms which every `𝐑_X`, `X ∈ l`, keeps holds for the parts of the
product.** -/
theorem rComponentsTerm_induction (p : ExpansionTerm.{u} (GField G (C.cellNum n)) → Prop)
    (ht : p t) (hp : ∀ X ∈ l, ∀ b u, p u → p (ℓ.rComponentTerm P X 𝔫 s b u)) :
    p (ℓ.rComponentsTerm P 𝔫 s l 𝒳₁ t) := by
  induction l with
  | nil => exact ht
  | cons X l ih =>
    exact hp X List.mem_cons_self _ _ (ih fun Y hY ↦ hp Y (List.mem_cons_of_mem X hY))

/-- **The product keeps the positivity of a term** (Core, `lem:r-integrals`, the positivity, from
`lem:r-normalisation`(i)). -/
theorem isPositive_rComponentsTerm {t : ExpansionTerm.{u} (GField G (C.cellNum n))}
    (ht : t.IsPositive) : (ℓ.rComponentsTerm P 𝔫 s l 𝒳₁ t).IsPositive :=
  rComponentsTerm_induction t _ ht fun _ _ b _ hu ↦ isPositive_rComponentTerm hu b

/-- **`𝐑_X` keeps the integrability of the integrand of a term**: the kernels of the box are
finite, and the weights `χ_n(X^{∼-6})`, `1 - χ_n(X^{∼-6})` are bounded by one. -/
theorem integrable_integrand_rComponentTerm (X : Finset (C.pi n ℓ.ord_le).Idx) (b : Bool)
    (hF : Integrable t.integrand t.measure) :
    Integrable (ℓ.rComponentTerm P X 𝔫 s b t).integrand (ℓ.rComponentTerm P X 𝔫 s b t).measure :=
  ExpansionTerm.integrable_integrand_mulBlock _ (ℓ.measurable_componentWeight X 𝔫.toHistoryTests b)
    (ExpansionTerm.integrable_integrand_resample t _ _ hF) (ℓ.abs_componentWeight_le_one X _ b)

/-- **The product keeps the integrability of the integrand of a term.** -/
theorem integrable_integrand_rComponentsTerm (hF : Integrable t.integrand t.measure) :
    Integrable (ℓ.rComponentsTerm P 𝔫 s l 𝒳₁ t).integrand
      (ℓ.rComponentsTerm P 𝔫 s l 𝒳₁ t).measure :=
  rComponentsTerm_induction t (fun u ↦ Integrable u.integrand u.measure) hF fun X _ b u hu ↦
    integrable_integrand_rComponentTerm u X b hu

/-- **A property of the block field which survives a change of the field on the box of `X` passes
from the carrier of a term to those of the parts of `𝐑_X`.** -/
theorem _root_.CoreLean.WilsonLoop.ExpansionTerm.AEOnSupport.rComponentTerm
    {p : GField G (C.cellNum n) → Prop} {t : ExpansionTerm.{u} (GField G (C.cellNum n))}
    (h : t.AEOnSupport p) {X : Finset (C.pi n ℓ.ord_le).Idx}
    (hp : ∀ v V, p V → p (GField.glue (ℓ.treatedBoxBonds P X) v V)) (b : Bool) :
    (ℓ.rComponentTerm P X 𝔫 s b t).AEOnSupport p :=
  (h.resample _ _ hp).mulBlock (ℓ.measurable_componentWeight X 𝔫.toHistoryTests b)

/-- **`𝒩^r_X > 0` on the carrier of a term passes to the parts of `𝐑_Y`** for a second small and
old component `Y` (Core, `lem:r-integrals`): the box of `Y` misses the bonds within `X`, which are
all that `𝒩^r_X` reads (`boxNormaliser_glue_of_disjoint`). -/
theorem _root_.CoreLean.WilsonLoop.ExpansionTerm.AEOnSupport.boxNormaliser_rComponentTerm
    {X Y : Finset (C.pi n ℓ.ord_le).Idx} (hX : ℓ.IsSmallOld P.toOperationParams X)
    (hY : ℓ.IsSmallOld P.toOperationParams Y) (hXY : X ≠ Y)
    {t : ExpansionTerm.{u} (GField G (C.cellNum n))}
    (h : t.AEOnSupport fun V ↦ ∀ R, ℓ.boxNormaliser P X 𝔫 R s V ≠ 0) (b : Bool) :
    (ℓ.rComponentTerm P Y 𝔫 s b t).AEOnSupport fun V ↦ ∀ R, ℓ.boxNormaliser P X 𝔫 R s V ≠ 0 :=
  h.rComponentTerm (fun v V hV R ↦ by
    rw [boxNormaliser_glue_of_disjoint hX (hX.disjoint_treatedBoxBonds_bondsWithin hY hXY)]
    exact hV R) b

/-- **The sum over the parts of the product along `X :: l`** is the sum over the parts along `l` of
the sums over the two parts of `𝐑_X`, for `X ∉ l`: the parts with `X` of the first class are those
of `insert X 𝒳₁`, `𝒳₁ ⊆ l`. -/
theorem sum_powerset_rComponentsTerm_cons {M : Type*} [AddCommMonoid M]
    (Φ : ExpansionTerm.{u} (GField G (C.cellNum n)) → M) {X : Finset (C.pi n ℓ.ord_le).Idx}
    (hX : X ∉ l) :
    ∑ 𝒳₁ ∈ (X :: l).toFinset.powerset, Φ (ℓ.rComponentsTerm P 𝔫 s (X :: l) 𝒳₁ t) =
      ∑ 𝒳₁ ∈ l.toFinset.powerset, ∑ b, Φ (ℓ.rComponentTerm P X 𝔫 s b
        (ℓ.rComponentsTerm P 𝔫 s l 𝒳₁ t)) := by
  rw [List.toFinset_cons, sum_powerset_insert (by simpa using hX), add_comm, ← sum_add_distrib]
  refine sum_congr rfl fun 𝒳₁ h𝒳₁ ↦ ?_
  have hX₁ : X ∉ 𝒳₁ := fun h ↦ hX (List.mem_toFinset.1 (mem_powerset.1 h𝒳₁ h))
  rw [Fintype.sum_bool, rComponentsTerm_cons, rComponentsTerm_cons,
    rComponentsTerm_congr t (𝒳₂ := 𝒳₁) fun Y hY ↦ by
      rw [mem_insert, or_iff_right (ne_of_mem_of_not_mem hY hX)]]
  simp [hX₁]

/-- **The Core's "applying this to the components of `𝒳` in turn"** (the proof of
`lem:r-integrals`): if every `𝐑_X`, `X ∈ l`, keeps a quantity `Φ` on the terms with a property
`p X`, `t` has every `p X`, and every `𝐑_Y` keeps the `p X` of the other members, then the parts of
the product along the duplicate-free list `l` have the sum `Φ t`. -/
theorem sum_rComponentsTerm_of_forall_rComponentTerm {M : Type*} [AddCommMonoid M]
    (Φ : ExpansionTerm.{u} (GField G (C.cellNum n)) → M)
    (p : Finset (C.pi n ℓ.ord_le).Idx → ExpansionTerm.{u} (GField G (C.cellNum n)) → Prop)
    (hl : l.Nodup) (hΦ : ∀ X ∈ l, ∀ u, p X u → ∑ b, Φ (ℓ.rComponentTerm P X 𝔫 s b u) = Φ u)
    (ht : ∀ X ∈ l, p X t)
    (hp : ∀ X ∈ l, ∀ Y ∈ l, X ≠ Y → ∀ b u, p X u → p X (ℓ.rComponentTerm P Y 𝔫 s b u)) :
    ∑ 𝒳₁ ∈ l.toFinset.powerset, Φ (ℓ.rComponentsTerm P 𝔫 s l 𝒳₁ t) = Φ t := by
  induction l with
  | nil => simp
  | cons X l ih =>
    have hXl := (List.nodup_cons.1 hl).1
    have hmem {Y} (hY : Y ∈ l) : Y ∈ X :: l := List.mem_cons_of_mem X hY
    rw [sum_powerset_rComponentsTerm_cons t Φ hXl]
    refine (sum_congr rfl fun 𝒳₁ _ ↦ hΦ X List.mem_cons_self _ <|
      rComponentsTerm_induction t _ (ht X List.mem_cons_self) fun Y hY b u hu ↦
        hp X List.mem_cons_self Y (hmem hY) (fun h ↦ hXl (h ▸ hY)) b u hu).trans ?_
    exact ih (List.nodup_cons.1 hl).2 (fun Y hY ↦ hΦ Y (hmem hY)) (fun Y hY ↦ ht Y (hmem hY))
      fun Y hY Z hZ ↦ hp Y (hmem hY) Z (hmem hZ)

variable [NeZero N] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- **`Π_{X ∈ 𝒳} 𝐑_X` keeps the integral, against the complex measure of a term, of a bounded
function which does not read the field on the bonds with an end in the boxes `Λ_X`, `X ∈ 𝒳`**
(Core, `lem:r-integrals`, `eq:r-integrals`, complex form, for every order `l` of `𝒳`), where
`𝒩^r_X > 0` for every `r` and `X ∈ l` on the carrier of the term.

For the term `τ_{t,𝒳}` the Core asks `𝒩^r_X > 0` "wherever `Π_X` does not vanish"; the factor
`Π^Θ_X` of its integrand vanishes there, so the Core's hypothesis gives `hN`. -/
theorem sum_complexIntegral_rComponentsTerm (hl : l.Nodup)
    (hX : ∀ X ∈ l, ℓ.IsSmallOld P.toOperationParams X)
    (H : ∀ X ∈ l, ℓ.IsBoxMeanMeasurable P X 𝔫 s)
    (hN : ∀ X ∈ l, t.AEOnSupport fun V ↦ ∀ R, ℓ.boxNormaliser P X 𝔫 R s V ≠ 0)
    (hF : Integrable t.integrand t.measure) {f : GField G (C.cellNum n) → E}
    (hf : StronglyMeasurable f) {c : ℝ} (hfc : ∀ W, ‖f W‖ ≤ c)
    (hfB : ∀ X ∈ l, ∀ v V, f (GField.glue (ℓ.treatedBoxBonds P X) v V) = f V) :
    ∑ 𝒳₁ ∈ l.toFinset.powerset, (ℓ.rComponentsTerm P 𝔫 s l 𝒳₁ t).complexIntegral f =
      t.complexIntegral f := by
  refine sum_rComponentsTerm_of_forall_rComponentTerm t (·.complexIntegral f)
    (fun X u ↦ Integrable u.integrand u.measure ∧
      u.AEOnSupport fun V ↦ ∀ R, ℓ.boxNormaliser P X 𝔫 R s V ≠ 0) hl
    (fun X hXl u hu ↦ sum_complexIntegral_rComponentTerm u (H X hXl) hu.2 hu.1 hf hfc (hfB X hXl))
    (fun X hXl ↦ ⟨hF, hN X hXl⟩) fun X hXl Y hYl hXY b u hu ↦
      ⟨integrable_integrand_rComponentTerm u Y b hu.1,
        hu.2.boxNormaliser_rComponentTerm (hX X hXl) (hX Y hYl) hXY b⟩

/-- **`Π_{X ∈ 𝒳} 𝐑_X` on a term, for the order `𝒳.toList`** (Core, `lem:r-integrals`,
`eq:r-integrals`, complex form): `sum_complexIntegral_rComponentsTerm` for a finite set `𝒳`. -/
theorem sum_complexIntegral_rComponentsTerm_toList (𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx))
    (hX : ∀ X ∈ 𝒳, ℓ.IsSmallOld P.toOperationParams X)
    (H : ∀ X ∈ 𝒳, ℓ.IsBoxMeanMeasurable P X 𝔫 s)
    (hN : ∀ X ∈ 𝒳, t.AEOnSupport fun V ↦ ∀ R, ℓ.boxNormaliser P X 𝔫 R s V ≠ 0)
    (hF : Integrable t.integrand t.measure) {f : GField G (C.cellNum n) → E}
    (hf : StronglyMeasurable f) {c : ℝ} (hfc : ∀ W, ‖f W‖ ≤ c)
    (hfB : ∀ X ∈ 𝒳, ∀ v V, f (GField.glue (ℓ.treatedBoxBonds P X) v V) = f V) :
    ∑ 𝒳₁ ∈ 𝒳.powerset, (ℓ.rComponentsTerm P 𝔫 s 𝒳.toList 𝒳₁ t).complexIntegral f =
      t.complexIntegral f := by
  simpa using sum_complexIntegral_rComponentsTerm t 𝒳.nodup_toList (by simpa using hX)
    (by simpa using H) (by simpa using hN) hF hf hfc (by simpa using hfB)

/-- **`Π_{X ∈ 𝒳} 𝐑_X` keeps the mass of a term** (Core, `lem:r-integrals`, `f = 1`, at a term, for
every order `l` of `𝒳`), where `𝒩^r_X > 0` for every `r` and `X ∈ l` on the carrier of the term.
The mass is that of the measure `𝐓[F]`, so no positivity is needed. -/
theorem sum_mass_rComponentsTerm (hl : l.Nodup) (hX : ∀ X ∈ l, ℓ.IsSmallOld P.toOperationParams X)
    (H : ∀ X ∈ l, ℓ.IsBoxMeanMeasurable P X 𝔫 s)
    (hN : ∀ X ∈ l, t.AEOnSupport fun V ↦ ∀ R, ℓ.boxNormaliser P X 𝔫 R s V ≠ 0) :
    ∑ 𝒳₁ ∈ l.toFinset.powerset, (ℓ.rComponentsTerm P 𝔫 s l 𝒳₁ t).mass = t.mass :=
  sum_rComponentsTerm_of_forall_rComponentTerm t (·.mass)
    (fun X u ↦ u.AEOnSupport fun V ↦ ∀ R, ℓ.boxNormaliser P X 𝔫 R s V ≠ 0) hl
    (fun X hXl u hu ↦ sum_mass_rComponentTerm u (H X hXl) hu.ae_weighted) hN
    fun X hXl Y hYl hXY b _ hu ↦ hu.boxNormaliser_rComponentTerm (hX X hXl) (hX Y hYl) hXY b

/-- **`Π_{X ∈ 𝒳} 𝐑_X` keeps the mass of a term, for the order `𝒳.toList`** (Core,
`lem:r-integrals`, `f = 1`): `sum_mass_rComponentsTerm` for a finite set `𝒳`. -/
theorem sum_mass_rComponentsTerm_toList (𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx))
    (hX : ∀ X ∈ 𝒳, ℓ.IsSmallOld P.toOperationParams X)
    (H : ∀ X ∈ 𝒳, ℓ.IsBoxMeanMeasurable P X 𝔫 s)
    (hN : ∀ X ∈ 𝒳, t.AEOnSupport fun V ↦ ∀ R, ℓ.boxNormaliser P X 𝔫 R s V ≠ 0) :
    ∑ 𝒳₁ ∈ 𝒳.powerset, (ℓ.rComponentsTerm P 𝔫 s 𝒳.toList 𝒳₁ t).mass = t.mass := by
  simpa using sum_mass_rComponentsTerm t 𝒳.nodup_toList (by simpa using hX) (by simpa using H)
    (by simpa using hN)

end Term

/-! ### The product on measures -/

section Measure

variable (𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx))
  (h𝒳 : ∀ X ∈ 𝒳, ℓ.IsSmallOld P.toOperationParams X)

/-- **The product `Π_{X ∈ 𝒳} 𝐑_X` on measures** (Core, `def:r-operation`(iv)), for a set `𝒳` of
small and old components: the product of the additive maps `𝐑_X` (`rComponentAddHom`), which is
independent of the order since the `𝐑_X` commute (`commute_rComponentAddHom`, the remark after
`def:r-operation`). -/
def rOperation : AddMonoid.End (Measure (GField G (C.cellNum n))) :=
  𝒳.noncommProd (fun X ↦ ℓ.rComponentAddHom P X 𝔫 s) fun X hX Y hY hXY ↦
    commute_rComponentAddHom (h𝒳 X hX) (h𝒳 Y hY) hXY

variable {ℓ P 𝔫 s}

/-- The product over no component is the identity. -/
@[simp]
theorem rOperation_empty (h : ∀ X ∈ (∅ : Finset (Finset (C.pi n ℓ.ord_le).Idx)),
    ℓ.IsSmallOld P.toOperationParams X) : ℓ.rOperation P 𝔫 s ∅ h = 1 :=
  noncommProd_empty _ _

variable {𝒳} in
/-- **The product over `insert X 𝒳`** is `𝐑_X` after the product over `𝒳`, for `X ∉ 𝒳`. -/
theorem rOperation_insert {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : X ∉ 𝒳)
    (h : ∀ Y ∈ insert X 𝒳, ℓ.IsSmallOld P.toOperationParams Y) :
    ℓ.rOperation P 𝔫 s (insert X 𝒳) h =
      ℓ.rComponentAddHom P X 𝔫 s * ℓ.rOperation P 𝔫 s 𝒳 fun Y hY ↦ h Y (mem_insert_of_mem hY) :=
  noncommProd_insert_of_notMem _ _ _ _ hX

variable {𝒳} in
theorem rOperation_insert_apply {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : X ∉ 𝒳)
    (h : ∀ Y ∈ insert X 𝒳, ℓ.IsSmallOld P.toOperationParams Y)
    (τ : Measure (GField G (C.cellNum n))) :
    ℓ.rOperation P 𝔫 s (insert X 𝒳) h τ =
      ℓ.rComponent P X 𝔫 s (ℓ.rOperation P 𝔫 s 𝒳 (fun Y hY ↦ h Y (mem_insert_of_mem hY)) τ) :=
  DFunLike.congr_fun (rOperation_insert hX h) τ

/-- The product over one component is its operation. -/
@[simp]
theorem rOperation_singleton (X : Finset (C.pi n ℓ.ord_le).Idx)
    (h : ∀ Y ∈ ({X} : Finset _), ℓ.IsSmallOld P.toOperationParams Y) :
    ℓ.rOperation P 𝔫 s {X} h = ℓ.rComponentAddHom P X 𝔫 s :=
  noncommProd_singleton _ _

variable {l : List (Finset (C.pi n ℓ.ord_le).Idx)}

/-- **The product over the members of a duplicate-free list** is the product along the list. -/
theorem rOperation_eq_prod (hl : l.Nodup)
    (h : ∀ X ∈ l.toFinset, ℓ.IsSmallOld P.toOperationParams X) :
    ℓ.rOperation P 𝔫 s l.toFinset h = (l.map fun X ↦ ℓ.rComponentAddHom P X 𝔫 s).prod :=
  noncommProd_toFinset _ _ _ hl

/-- **The product along `X :: l`** applies `𝐑_X` after the product along `l`. -/
theorem rOperation_cons_apply {X : Finset (C.pi n ℓ.ord_le).Idx} (hl : (X :: l).Nodup)
    (h : ∀ Y ∈ (X :: l).toFinset, ℓ.IsSmallOld P.toOperationParams Y)
    (τ : Measure (GField G (C.cellNum n))) :
    ℓ.rOperation P 𝔫 s (X :: l).toFinset h τ = ℓ.rComponent P X 𝔫 s
      (ℓ.rOperation P 𝔫 s l.toFinset (fun Y hY ↦ h Y (by simp [List.mem_toFinset.1 hY])) τ) := by
  rw [rOperation_eq_prod hl, rOperation_eq_prod hl.of_cons, List.map_cons, List.prod_cons]
  rfl

/-- **The measures of the parts of `Π_{X ∈ l} 𝐑_X` on a term sum to the product applied to its
measure** (Core, `def:r-operation`(iv)), for every duplicate-free list `l` of small and old
components: the bridge between the parts on terms and the order-free product on measures. -/
theorem sum_toMeasure_rComponentsTerm (t : ExpansionTerm.{u} (GField G (C.cellNum n)))
    (hl : l.Nodup) (h : ∀ X ∈ l.toFinset, ℓ.IsSmallOld P.toOperationParams X) :
    ∑ 𝒳₁ ∈ l.toFinset.powerset, (ℓ.rComponentsTerm P 𝔫 s l 𝒳₁ t).toMeasure =
      ℓ.rOperation P 𝔫 s l.toFinset h t.toMeasure := by
  induction l with
  | nil => simp
  | cons X l ih =>
    rw [sum_powerset_rComponentsTerm_cons t _ (List.nodup_cons.1 hl).1, rOperation_cons_apply hl,
      ← ih hl.of_cons, rComponent_sum]
    simp only [sum_toMeasure_rComponentTerm]

/-- **The measures of the parts of `Π_{X ∈ 𝒳} 𝐑_X` on a term, for the order `𝒳.toList`, sum to the
product applied to its measure** (Core, `def:r-operation`(iv)). -/
theorem sum_toMeasure_rComponentsTerm_toList (t : ExpansionTerm.{u} (GField G (C.cellNum n))) :
    ∑ 𝒳₁ ∈ 𝒳.powerset, (ℓ.rComponentsTerm P 𝔫 s 𝒳.toList 𝒳₁ t).toMeasure =
      ℓ.rOperation P 𝔫 s 𝒳 h𝒳 t.toMeasure := by
  convert sum_toMeasure_rComponentsTerm t 𝒳.nodup_toList (by simpa using h𝒳) using 2 <;>
    simp

end Measure

end Label

end WilsonLoop

end CoreLean
