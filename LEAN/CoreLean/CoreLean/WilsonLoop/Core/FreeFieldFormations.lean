module

public import CoreLean.WilsonLoop.Core.FormationFamilies
public import CoreLean.WilsonLoop.Core.FreeFieldFamilies

/-!
# Pairs with a free field along a formation

Supplement `lem:free-field-pairs`, the last clause, along the formation of the pair of the kind (i):
the pairs `(e^{ia𝐀}𝐔₀, 𝐉'')` "form a family as `𝐀` and `𝐉''` vary holomorphically within these
conditions", "a holomorphic variation of the field and of the second entry of a pair of the kind
(iv)" being "one of the variations by which the families are formed" (Core `def:evaluation-pairs`).
The Core forms its pairs along families: "impose the conditions at every stage on the whole family
of the formation before restricting the parameters. At equality retain the limiting formation"
(`def:evaluation-pairs`); "we form the pair holomorphically on a connected open set `D ⊂ ℂ^m`
meeting `ℝ^m`, with real arguments on `D ∩ ℝ^m`. The bounds and domain conditions hold throughout
the family, with the real gauge field fixed. Restrictions, holomorphic substitutions and
simultaneous `G`-transforms retain the original family. […] For independent variables take the
product with their balls or polydiscs. […] At a closed radius the formation includes an approach
from its interior and the value of each term is its limit along this approach" ("Continuation along
a formation", after `def:other-terms`).

## Main definitions

* `IsKindOneFormation Q ρ r₀ r₁ c 𝓡₀ j Ω X U F r`: the roots `r z`, `z ∈ F`, form a formation of
  pairs of the kind (i) of `𝔈°_j(X; θρ̄)` along the formation domain `F`: their pairs on the bonds
  of `X` are a family along `F` (holomorphic, and real at the real parameters), with the gauge field
  `U` fixed, and the conditions of the kind (i) hold at every parameter of `F`.

## Main statements

* `IsKindOneFormation.comp`: holomorphic substitutions of the parameters, among them the
  restrictions and the projections of a product, retain the formation.
* `isKindOneFormation_trivialRoot`: the constant formation at the trivial pair.
* `IsKindOneFormation.freeField`: **Supplement `lem:free-field-pairs`, along a formation**: over a
  formation of the kind (i), a free field and a second entry which vary holomorphically along the
  same formation domain, real at its real parameters, within the conditions of the lemma at every
  parameter, give a family along the formation, every member of which is a pair of `𝔓_j(X)` in the
  pointwise reading `deepRepOver`, formed as a pair with a free field over the root of the
  formation at that parameter.
* `IsKindOneFormation.freeField_prod`: the same for a field and a second entry which vary in
  independent parameters, along the product of the two formation domains.
* The approach at equality is `tendsto_pairCoords_restrictPair_move` (in
  `Core/FreeFieldFamilies.lean`): along an approach to a parameter at a closed radius, the free
  move of the limits is the limit of the free moves.

## Implementation notes

* The parameters range over a formation domain (`FormationDomain`), connected, open and meeting
  the real points; the values at a set of parameters with no real point (a disc away from `ℝ^m`)
  are reached only as the restrictions of a formation, which is what the hypotheses ask.
* Reality is asked at the real parameters of the formation domain only, for the roots
  (`IsKindOneFormation.family`) and for the field and the second entry (`hreal`).
* The bounds of the free field and the representative of the space are asked at every parameter of
  the formation domain, before any restriction or substitution. The form `A'` of the
  representative and the forms of (E4) are chosen at each parameter separately ("the forms in (E4)
  need only exist pointwise"); no holomorphic choice of them is made.
* The closed radius. The parameter domain of a formation is open; a parameter at a closed radius
  is a point of its closure, at which the pair is the limit along an approach from the domain.
  The free move retains the approach of the formation of the kind (i): along the same approach,
  with limits of the field and of the second entry, the pairs with the free field tend to the pair
  with the free field over the limit (`tendsto_pairCoords_restrictPair_move`, applied to the
  first component of the pairs of `IsKindOneFormation.family`).
* The family of the roots is the family of their pairs on the bonds of `X`; the roots themselves
  are parameters of the set `𝓡₀`, whose membership is asked at every parameter, as in
  `IsEvaluationFamily` (`Core/EvaluationFamilies.lean`) for the finite cubes.

## References

* Supplement `lem:free-field-pairs`.
* Core `def:evaluation-pairs`, `def:derived-terms`, `def:other-terms` and the paragraph
  "Continuation along a formation", `def:pair-families`.
-/

@[expose] public section

open Set Filter Topology

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceOperators RetainedSmallField RetainedVariational
  PairConcrete
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N} {hG : G.LieInput}
  {Q : PairSetting hG S} {ρ : StepRadii} {r₀ r₁ c α₀ α₁ : ℝ} {𝓡 𝓡₀ : Set (Root S N)} {j : ℕ}
  {Ω : ℕ → Set (Tor (ellT S.L S.mT))} {X : Set (Tor (ellT S.L S.mT))}
  {U : Config N (SequenceAverages.N0 S)} {ι κ : Type*}

/-- **A formation of pairs of the kind (i)** of `𝔈°_j(X; θρ̄)` (Core `def:evaluation-pairs`(i), the
sets `𝔈°` before `prop:deep-membership`, and "Continuation along a formation" after
`def:other-terms`), along the formation domain `F`: at every parameter `z ∈ F` the root `r z` lies
in the class `𝓡₀` of the roots of the first two forms, and its restriction
`(r z).P.restrict j Ω X` to `X` at the scale `j` is a pair of the kind (i) of `𝔈°_j(X; θρ̄)` (the
explicit conditions with the radii `θρ̄`, on an interior separated domain, with the form of its
base and the regularity of its gauge field); the gauge field is the fixed real gauge field `U`;
and the pairs on the bonds of `X` are a family along `F`, holomorphic and real at the real
parameters. The conditions are those of `freeField_mem_deepRepOver` on the pair of the kind (i),
imposed at every parameter of the whole family. -/
structure IsKindOneFormation (Q : PairSetting hG S) (ρ : StepRadii) (r₀ r₁ c : ℝ)
    (𝓡₀ : Set (Root S N)) (j : ℕ) (Ω : ℕ → Set (Tor (ellT S.L S.mT)))
    (X : Set (Tor (ellT S.L S.mT))) (U : Config N (SequenceAverages.N0 S)) (F : FormationDomain ι)
    (r : (ι → ℂ) → Root S N) : Prop where
  /-- The pairs of the roots on the bonds of `X` are a family along `F`. -/
  family : IsFormationFamily (pairCoords (N := N) S (X := X)) (realPairs S G X) F
    fun z ↦ restrictPair S X (r z).P.Ub (r z).P.J
  /-- The real gauge field is fixed along the family. -/
  gauge_eq : ∀ z ∈ F, (r z).P.U = U
  /-- The roots are roots of the first two forms. -/
  mem : ∀ z ∈ F, r z ∈ 𝓡₀
  /-- The labels are nested. -/
  below : ∀ z ∈ F, IsBelow (r z).P j Ω X
  /-- The explicit conditions with the radii `θρ̄`. -/
  explicit : ∀ z ∈ F, ((r z).P.restrict j Ω X).IsExplicit Q (ρ.const r₀ r₁ c) .strict
  /-- The domain is interior. -/
  interior : ∀ z ∈ F, ((r z).P.restrict j Ω X).IsInterior
  /-- The domain is separated. -/
  separated : ∀ z ∈ F, ((r z).P.restrict j Ω X).IsSeparated
  /-- The form of the base and the regularity of the gauge field in the layers. -/
  base : ∀ z ∈ F, ∃ F₀ : BaseForms N S,
    (r z).HasBaseForm Q.βd (ρ.const r₀ r₁ c) .large hG ((r z).P.restrict j Ω X, F₀)

namespace IsKindOneFormation

variable {F : FormationDomain ι} {F' : FormationDomain κ} {r : (ι → ℂ) → Root S N}

/-- **Substitutions retain the formations** (Core, "Continuation along a formation": "restrictions,
holomorphic substitutions […] retain the original family"): the roots at the substituted
parameters form a formation along the domain of the substitution. -/
theorem comp [Finite ι] [Finite κ] (h : IsKindOneFormation Q ρ r₀ r₁ c 𝓡₀ j Ω X U F r)
    (g : FormationMap F' F) : IsKindOneFormation Q ρ r₀ r₁ c 𝓡₀ j Ω X U F' (r ∘ g) where
  family := h.family.comp g
  gauge_eq _ hz := h.gauge_eq _ (g.mapsTo hz)
  mem _ hz := h.mem _ (g.mapsTo hz)
  below _ hz := h.below _ (g.mapsTo hz)
  explicit _ hz := h.explicit _ (g.mapsTo hz)
  interior _ hz := h.interior _ (g.mapsTo hz)
  separated _ hz := h.separated _ (g.mapsTo hz)
  base _ hz := h.base _ (g.mapsTo hz)

end IsKindOneFormation

/-- **The constant formation at the trivial pair** (Supplement `lem:free-field-pairs`: "the trivial
pair is of the kind (i)"): on every formation domain, the trivial root at a scale `k' ≥ j`, with the
label of the whole torus, is a formation of the kind (i) of `𝔈°_j(X; θρ̄)` with the gauge field `1`,
if it is a root of `𝓡₀`, for the numbers of the lemma with `1 ≤ Kreg` and `0 ≤ reg`. -/
theorem isKindOneFormation_trivialRoot [Finite ι] (Q : PairSetting hG S) {k' : ℕ}
    (hρ : ρ.IsFreeFieldRadii r₀ r₁) (hK : 1 ≤ ρ.Kreg) (hreg : ∀ i, 0 ≤ ρ.reg i) (hjk : j ≤ k')
    (hr : trivialRoot S N k' ∈ 𝓡₀) (X : Set (Tor (ellT S.L S.mT))) (F : FormationDomain ι) :
    IsKindOneFormation Q ρ r₀ r₁ c 𝓡₀ j (fun _ ↦ univ) X 1 F fun _ ↦ trivialRoot S N k' where
  family := isFormationFamily_const fun _ ↦ ⟨G.carrier.one_mem, G.zero_mem_lie⟩
  gauge_eq _ _ := rfl
  mem _ _ := hr
  below _ _ := ⟨hjk, rfl, fun _ _ ↦ subset_rfl, fun _ _ ↦ subset_rfl, subset_univ _⟩
  explicit _ _ := hρ.isExplicit_trivial Q j X
  interior _ _ _ _ _ _ := trivial
  separated _ _ := ⟨rfl, fun _ _ _ _ _ _ ↦ trivial⟩
  base _ _ :=
    ⟨{ A := 0, K := 0, ψ := 0, p := 0, base := 0 }, hρ.hasBaseForm_one hK hreg rfl rfl rfl⟩

namespace IsKindOneFormation

variable {F : FormationDomain ι} {F' : FormationDomain κ} {r : (ι → ℂ) → Root S N}

/-- **Supplement `lem:free-field-pairs`, along a formation**: over a formation `r` of pairs of the
kind (i) of `𝔈°_j(X; θρ̄)` along the formation domain `F`, with the gauge field `U`, let the field
`𝐀` and the second entry `𝐉''` vary holomorphically along `F` on the bonds of `X`, with values in
`𝔤` at the real parameters of `F`, and within the conditions of the lemma at every parameter of
`F`: `𝐀` with values in `𝔤^c` on the bonds of `X`, the two bounds `eq:free-field-pairs`, and the
pair `(e^{ia𝐀}𝐔₀, 𝐉'')` over the pair of the root, with the real part `U`, a representative of
`𝔘^c_j(X; α₀, α₁)` (with a form `A'` chosen at each parameter), for `α₀ ≤ r̄₀/(2C_J)`,
`α₁ ≤ r̄₁/2`. Then the pairs `(e^{ia𝐀}𝐔₀, 𝐉'')` on the bonds of `X` form a family along the same
formation domain, holomorphic and real at its real parameters, and at every parameter `z` the pair
is a pair of `𝔓_j(X)` in the pointwise reading `deepRepOver`, carried by the pair with the free
field extended by zero from `X`, which is formed as a pair with a free field over the root `r z`,
with the real point of `r z` restricted to `X` with the second entry zero. -/
theorem freeField [Finite ι] (h : IsKindOneFormation Q ρ r₀ r₁ c 𝓡₀ j Ω X U F r)
    (hρ : ρ.IsFreeFieldRadii r₀ r₁) (hα₀ : α₀ ≤ r₀ / (2 * ρ.CJ)) (hα₁ : α₁ ≤ r₁ / 2)
    (hk : j ≤ S.k) {A J : (ι → ℂ) → Form1 N (SequenceAverages.N0 S)}
    (hAJ : DifferentiableOn ℂ (fun z ↦ (restrictForm S X (A z), restrictForm S X (J z))) F)
    (hreal : ∀ z ∈ F, star z = z → ∀ b : XBonds S X,
      A z b.val.1 b.val.2 ∈ G.lie ∧ J z b.val.1 b.val.2 ∈ G.lie)
    (hAf : ∀ z ∈ F, ∀ μ, ∀ x ∈ bondsOf (fineSet S X) μ, A z μ x ∈ G.lieC)
    (hsup : ∀ z ∈ F, sp S.L S.k j * sup1On S X (A z) ≤ c * r₀)
    (hgrad : ∀ z ∈ F, sp S.L S.k j ^ 2 * supGradOn S X U (A z) ≤ c * r₀)
    (hrep : ∀ z ∈ F, ∃ A', PairSpaceRep Q j X α₀ α₁ α₀
      (restrictPair S X (MovedPlaquette.move (r z).P.Ub (A z) (a0 S)) (J z))
      (restrictSupport S (fineSet S X) U) A') :
    IsFormationFamily (pairCoords (N := N) S (X := X)) (realPairs S G X) F
        (fun z ↦ restrictPair S X (MovedPlaquette.move (r z).P.Ub (A z) (a0 S)) (J z)) ∧
      ∀ z ∈ F,
        (restrictPair S X (MovedPlaquette.move (r z).P.Ub (A z) (a0 S)) (J z),
            restrictSupport S (fineSet S X) U) ∈ deepRepOver Q ρ r₀ r₁ c 𝓡 𝓡₀ j α₀ α₁ X ∧
          DeepFormed Q ρ r₀ r₁ c 𝓡 𝓡₀ (r z) false
            ⟨j, Ω, X, MovedPlaquette.move (r z).P.Ub
              (formValue S X (restrictForm S X (A z))) (a0 S), J z, U⟩
            (((r z).R.restrict j Ω X).withSecond 0) := by
  have := Fintype.ofFinite ι
  refine ⟨⟨differentiableOn_pairCoords_restrictPair_move (a0 S) h.family.differentiableOn.fst
    hAJ.fst hAJ.snd, fun z hz hzr ↦ ?_⟩, fun z hz ↦ ?_⟩
  · have hU := mem_realPairs.1 (h.family.mem_of_star_eq z hz hzr)
    exact restrictPair_move_mem_realPairs (a0 S) (fun b ↦ (hU b).1) (fun b ↦ (hreal z hz hzr b).1)
      fun b ↦ (hreal z hz hzr b).2
  · obtain ⟨A', hA'⟩ := hrep z hz
    obtain ⟨F₀, hB⟩ := h.base z hz
    have hU := h.gauge_eq z hz
    subst hU
    exact freeField_mem_deepRepOver_deepFormed hρ hα₀ hα₁ hk (h.mem z hz) (h.below z hz)
      (h.explicit z hz) (h.interior z hz) (h.separated z hz) hB (hAf z hz) (hsup z hz)
      (hgrad z hz) hA'

/-- **Supplement `lem:free-field-pairs`, for independent parameters** (Core, "Continuation along a
formation": "for independent variables take the product with their balls or polydiscs"): over a
formation `r` of the kind (i) along `F`, a field `𝐀` and a second entry `𝐉''` which vary
holomorphically along another formation domain `F'`, with values in `𝔤` at its real parameters,
within the conditions of the lemma at every pair of parameters of `F` and `F'`, give a family along
the product `F.prod F'`, every member of which is a pair of `𝔓_j(X)` in the pointwise reading
`deepRepOver`, formed as a pair with a free field over the root at the first block of the
parameters. -/
theorem freeField_prod [Finite ι] [Finite κ] (h : IsKindOneFormation Q ρ r₀ r₁ c 𝓡₀ j Ω X U F r)
    (hρ : ρ.IsFreeFieldRadii r₀ r₁) (hα₀ : α₀ ≤ r₀ / (2 * ρ.CJ)) (hα₁ : α₁ ≤ r₁ / 2)
    (hk : j ≤ S.k) {A J : (κ → ℂ) → Form1 N (SequenceAverages.N0 S)}
    (hAJ : DifferentiableOn ℂ (fun w ↦ (restrictForm S X (A w), restrictForm S X (J w))) F')
    (hreal : ∀ w ∈ F', star w = w → ∀ b : XBonds S X,
      A w b.val.1 b.val.2 ∈ G.lie ∧ J w b.val.1 b.val.2 ∈ G.lie)
    (hAf : ∀ w ∈ F', ∀ μ, ∀ x ∈ bondsOf (fineSet S X) μ, A w μ x ∈ G.lieC)
    (hsup : ∀ w ∈ F', sp S.L S.k j * sup1On S X (A w) ≤ c * r₀)
    (hgrad : ∀ w ∈ F', sp S.L S.k j ^ 2 * supGradOn S X U (A w) ≤ c * r₀)
    (hrep : ∀ z ∈ F, ∀ w ∈ F', ∃ A', PairSpaceRep Q j X α₀ α₁ α₀
      (restrictPair S X (MovedPlaquette.move (r z).P.Ub (A w) (a0 S)) (J w))
      (restrictSupport S (fineSet S X) U) A') :
    IsFormationFamily (pairCoords (N := N) S (X := X)) (realPairs S G X) (F.prod F')
        (fun p ↦ restrictPair S X (MovedPlaquette.move (r (FormationMap.fst F F' p)).P.Ub
          (A (FormationMap.snd F F' p)) (a0 S)) (J (FormationMap.snd F F' p))) ∧
      ∀ p ∈ F.prod F',
        (restrictPair S X (MovedPlaquette.move (r (FormationMap.fst F F' p)).P.Ub
            (A (FormationMap.snd F F' p)) (a0 S)) (J (FormationMap.snd F F' p)),
          restrictSupport S (fineSet S X) U) ∈ deepRepOver Q ρ r₀ r₁ c 𝓡 𝓡₀ j α₀ α₁ X ∧
        DeepFormed Q ρ r₀ r₁ c 𝓡 𝓡₀ (r (FormationMap.fst F F' p)) false
          ⟨j, Ω, X, MovedPlaquette.move (r (FormationMap.fst F F' p)).P.Ub
            (formValue S X (restrictForm S X (A (FormationMap.snd F F' p)))) (a0 S),
            J (FormationMap.snd F F' p), U⟩
          (((r (FormationMap.fst F F' p)).R.restrict j Ω X).withSecond 0) := by
  have := Fintype.ofFinite ι
  have := Fintype.ofFinite κ
  have hmaps := (FormationMap.snd F F').mapsTo
  exact (h.comp (FormationMap.fst F F')).freeField hρ hα₀ hα₁ hk (A := A ∘ FormationMap.snd F F')
    (J := J ∘ FormationMap.snd F F')
    (hAJ.comp (FormationMap.snd F F').differentiableOn hmaps)
    (fun p hp hpr ↦ hreal _ (hmaps hp) ((FormationMap.snd F F').star_eq hp hpr))
    (fun p hp ↦ hAf _ (hmaps hp)) (fun p hp ↦ hsup _ (hmaps hp)) (fun p hp ↦ hgrad _ (hmaps hp))
    fun p hp ↦ hrep _ ((FormationMap.fst F F').mapsTo hp) _ (hmaps hp)

end IsKindOneFormation

end CoreLean.WilsonLoop
