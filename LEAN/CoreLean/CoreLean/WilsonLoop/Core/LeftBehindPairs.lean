module

public import CoreLean.WilsonLoop.Core.ChainPieceLocality
public import CoreLean.WilsonLoop.Core.ConstructionPairs
public import CoreLean.WilsonLoop.Core.DeepMembership
public import CoreLean.WilsonLoop.Core.DeepMembershipPairs
public import CoreLean.WilsonLoop.Core.PairAnalytic
public import CoreLean.WilsonLoop.Core.PairMoveFamilies

/-!
# The terms at the third pairs of the chains — Core `cor:left-behind-pairs`

An operation reads the terms of the label at the third configurations of the chains of their pieces
(Core `def:term-pieces`(iii)).  This file shows that such a term is defined there, that it is
holomorphic in the parameters of the chain and along the families of the pairs over which the chain
is formed, and that it has its bound, if the third pairs lie in the sets on which the term is
controlled.  This is the first half of the proof of Core `cor:left-behind-pairs`.

## Main definitions

* `PolydiscFamily.Contains`: a class of families on polydiscs contains the restrictions of a map on
  an open set of a complex vector space.
* `TermAction.IsHolomorphicTermOn`: a term is defined on a set of arguments and holomorphic along
  the families in it, at fixed fluctuation fields and pending variables.
* `Label.operationPairs`: the set of pairs on which `cor:left-behind-pairs` asks for a term of the
  scale `j`, `𝔈_j(X'; θρ)` for `j < n` and `𝔈_n(X'; ρ)` for `j = n`; `Label.operationChainPairs`:
  its pairs of the kind (ii).
* `Label.LeftBehindEntries.HasThirdPairs`: **the conclusion of Core `prop:membership-operation`**
  for the chain on given domains and the set of a term.
* `Label.LeftBehindEntries.IsThirdReading`: a term is read, along a family and on the polydisc of
  the parameters, at arguments of a given set which depend holomorphically on both.

## Main statements

* `HolomorphicAlongFamilies.analyticOnNhd_comp_of_contains`: a function which is holomorphic along
  the families of a class is analytic along a map whose restrictions lie in the class.
* `TermAction.isHolomorphicTermOn_regular`, `_rTerm`, `_boundary`, `_relic`: the terms of a density
  are such terms.
* `Label.LeftBehindEntries.HasThirdPairs.isThirdReading`: the third pairs give such a reading; for a
  boundary term and a relic term the rotation and the boundary field enter.
* `Label.LeftBehindEntries.IsThirdReading.isTermDefinedAt`, `.analyticOnNhd_termAt`,
  `.norm_termAt_le`: **the term is defined, holomorphic and bounded at the third configuration**.

## Implementation notes

* **The representative.**  The Core reads a term at the pair `(R, 𝕁_R)` of `eq:third-pair`, with
  `c₁ = R^{t⁻¹}`, at the rotation `tκg` and the boundary field `Ad_t h^c`.  The values of
  `Label.AreSmallOld.leftBehindValues` are taken at `c₁` with its current, at `κg` and `h^c`
  (`Label.AreSmallOld.chainArgument`).  The argument of the Core is the transform of this one by `t`
  (`TermArgument.gauge`), and the two values agree by the invariance of the term, which for a
  complex `t` holds by continuation along the formation (`TermAction.IsFamilyInvariantAt`).
* **The proposition is a hypothesis.**  `HasThirdPairs` has the conclusions of
  `prop:membership-operation` on the third pair, on the open polydisc `|s_i(Δ)| < r` with
  `r = e^{κ₁}`; that the first two configurations are defined is part of `IsDefinedAt`, and their
  holomorphy is not asked, as no term reads them.

## References

* Core `cor:left-behind-pairs`, `prop:membership-operation`, `def:term-pieces`(iii),
  `def:evaluation-pairs`, `def:pair-families`, `prop:chain-membership`(iii).
-/

@[expose] public section

open Finset Metric

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

/-! ### Classes of families and maps on open sets -/

section Families

variable {P E F V : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F]
  [NormedSpace ℂ F] [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- **A class `𝒜` of families contains the map `ψ` on `U`**: in some coordinates of the space of the
parameters, the restrictions of `ψ` to the polydiscs in `U` are families of the class (Core,
"Continuation along a formation" after `def:other-terms`: restrictions of the original family). -/
def PolydiscFamily.Contains (𝒜 : Set (PolydiscFamily P)) (U : Set V) (ψ : V → P) : Prop :=
  ∃ (d : ℕ) (L : V ≃L[ℂ] (Fin d → ℂ)), ∀ c r, polydisc c r ⊆ L.symm ⁻¹' U →
    (⟨d, c, r, ψ ∘ L.symm⟩ : PolydiscFamily P) ∈ 𝒜

/-- The class of all families contains every map. -/
theorem PolydiscFamily.contains_univ [FiniteDimensional ℂ V] (U : Set V) (ψ : V → P) :
    PolydiscFamily.Contains Set.univ U ψ :=
  ⟨_, (Module.finBasis ℂ V).equivFunL, fun _ _ _ ↦ Set.mem_univ _⟩

/-- **A function holomorphic along the families of a class is analytic along a map on an open set**
whose restrictions to polydiscs lie in the class (Core `def:pair-families`). -/
theorem HolomorphicAlongFamilies.analyticOnNhd_comp_of_contains [CompleteSpace F] {e : P → E}
    {𝒜 : Set (PolydiscFamily P)} {D : Set P} {f : P → F} (hf : HolomorphicAlongFamilies e 𝒜 D f)
    {U : Set V} (hU : IsOpen U) {ψ : V → P} (hψ : DifferentiableOn ℂ (e ∘ ψ) U)
    (hD : Set.MapsTo ψ U D) (h𝒜 : PolydiscFamily.Contains 𝒜 U ψ) :
    AnalyticOnNhd ℂ (f ∘ ψ) U := by
  obtain ⟨d, L, h𝒜⟩ := h𝒜
  have hU' : IsOpen (L.symm ⁻¹' U) := hU.preimage L.symm.continuous
  intro v hv
  obtain ⟨ε, hε, hball⟩ := isOpen_iff.1 hU' (L v) (by simpa using hv)
  rw [← polydisc_const _ hε] at hball
  have key : AnalyticOnNhd ℂ (f ∘ ψ ∘ L.symm) (polydisc (L v) fun _ ↦ ε) :=
    hf.analyticOnNhd_comp (ψ := ⟨d, L v, fun _ ↦ ε, ψ ∘ L.symm⟩) (h𝒜 _ _ hball)
      (hψ.comp L.symm.differentiable.differentiableOn hball) (hD.comp hball)
  have h : AnalyticAt ℂ ((f ∘ ψ ∘ L.symm) ∘ L) v := AnalyticAt.comp
    (key _ (by rw [polydisc_const _ hε]; exact mem_ball_self hε)) (L.analyticAt v)
  simpa [Function.comp_def] using h

/-- **Holomorphy along the families of a class passes to a composition** with a map `g` which is
entire in the embeddings and takes the families of the class `𝒜` to those of the class `𝒜'`. -/
theorem HolomorphicAlongFamilies.comp_of_map {P' E' : Type*} [NormedAddCommGroup E']
    [NormedSpace ℂ E'] {e : P → E} {e' : P' → E'} {𝒜 : Set (PolydiscFamily P)}
    {𝒜' : Set (PolydiscFamily P')} {D : Set P} {D' : Set P'} {f : P' → F}
    (hf : HolomorphicAlongFamilies e' 𝒜' D' f) {g : P → P'} (h𝒜 : ∀ φ ∈ 𝒜, φ.map g ∈ 𝒜')
    {M : E → E'} (hM : Differentiable ℂ M) (hg : ∀ x, e' (g x) = M (e x)) (hD : Set.MapsTo g D D') :
    HolomorphicAlongFamilies e 𝒜 D (f ∘ g) := fun φ hφ𝒜 hφ hφD ↦
  hf (φ.map g) (h𝒜 φ hφ𝒜) ((hM.comp_differentiableOn hφ).congr fun _ _ ↦ hg _) (hD.comp hφD)

/-- **Holomorphy along all families passes to a composition** with a map `g` which is entire in the
embeddings. -/
theorem HolomorphicAlongFamilies.comp_of_univ {P' E' : Type*} [NormedAddCommGroup E']
    [NormedSpace ℂ E'] {e : P → E} {e' : P' → E'} {𝒜 : Set (PolydiscFamily P)} {D : Set P}
    {D' : Set P'} {f : P' → F} (hf : HolomorphicAlongFamilies e' Set.univ D' f) {g : P → P'}
    {M : E → E'} (hM : Differentiable ℂ M) (hg : ∀ x, e' (g x) = M (e x)) (hD : Set.MapsTo g D D') :
    HolomorphicAlongFamilies e 𝒜 D (f ∘ g) :=
  hf.comp_of_map (fun _ _ ↦ Set.mem_univ _) hM hg hD

end Families

variable {N : ℕ} {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {Q : Type*}

/-! ### The terms on sets of arguments -/

namespace TermIndex

/-- The scale of a term, the order of its region for a relic term (Core `def:other-terms`(iii): "a
relic term is counted among the boundary terms at scale `m`"). -/
def order : TermIndex C → ℕ
  | .cell j _ _ | .regular j _ _ _ | .second j _ _ _ | .coupling j _ _ | .rTerm j _ _
  | .boundary j _ _ => j
  | .relic r _ => r.1

/-- The terms which read the fluctuation fields, a rotation and a boundary field: the boundary terms
and the relic terms (Core `def:other-terms`(ii), (iii)). -/
def ReadsFields : TermIndex C → Prop
  | .boundary _ _ _ | .relic _ _ => True
  | _ => False

end TermIndex

namespace TermAction

variable (T : TermAction N C Q) (D : DensityCouplings N C) (ℓ : Label C n) {G : GaugeGroup N}
  (a : ℂ) (hG : G.LieInput) (𝔘 𝔓 : (j : ℕ) → (hj : j ≤ C.k) → PairSets N (C.pi j hj))

open Classical in
/-- **The part of an argument in which a term is holomorphic**, as a point of a complex vector
space: the pair on the set of the term, and for a boundary term or a relic term the rotation and the
boundary fields of its scales (Core `def:other-terms`(ii)). -/
def argAmbient (i : TermIndex C) (A : TermArgument N C.size Q) :
    PairOn.Ambient N (T.termSites ℓ i) × (Site C.size → Matrix (Fin N) (Fin N) ℂ) ×
      (Fin i.order → Form1 N C.size) :=
  ((A.pairOn _).toAmbient, if i.ReadsFields then
    (fun x ↦ (A.rotation x : Matrix (Fin N) (Fin N) ℂ), fun k ↦ A.boundary (k + 1)) else 0)

/-- **A term is defined and holomorphic on a set `𝔄` of arguments** (the hypothesis of Core
`cor:left-behind-pairs`: "be defined, holomorphic along the families"), for a class `𝒜` of families
of arguments and at fixed fluctuation fields and pending variables. -/
structure IsHolomorphicTermOn (𝒜 : Set (PolydiscFamily (TermArgument N C.size Q)))
    (i : TermIndex C) (𝔄 : Set (TermArgument N C.size Q)) : Prop where
  /-- The term is defined at the arguments of the set. -/
  isTermDefinedAt : ∀ A ∈ 𝔄, T.IsTermDefinedAt ℓ 𝔘 𝔓 i A
  /-- The term is holomorphic along the families in the set. -/
  holomorphicAlong : ∀ F q, HolomorphicAlongFamilies (T.argAmbient ℓ i) 𝒜
    {A | A ∈ 𝔄 ∧ A.fields = F ∧ A.pending = q} (T.termAt D ℓ a hG i)

variable {T D ℓ a hG 𝔘 𝔓} in
theorem IsHolomorphicTermOn.mono {𝒜 : Set (PolydiscFamily (TermArgument N C.size Q))}
    {i : TermIndex C} {𝔄 𝔄' : Set (TermArgument N C.size Q)}
    (h : T.IsHolomorphicTermOn D ℓ a hG 𝔘 𝔓 𝒜 i 𝔄) (h𝔄 : 𝔄' ⊆ 𝔄) :
    T.IsHolomorphicTermOn D ℓ a hG 𝔘 𝔓 𝒜 i 𝔄' where
  isTermDefinedAt A hA := h.isTermDefinedAt A (h𝔄 hA)
  holomorphicAlong F q := (h.holomorphicAlong F q).mono fun _ hA ↦ ⟨h𝔄 hA.1, hA.2⟩

section Kinds

variable {T D ℓ a hG 𝔘 𝔓} {𝒜 : Set (PolydiscFamily (TermArgument N C.size Q))} {j : ℕ}
  {hj : j ≤ C.k}

/-- **A function of the pair on a part `Y` of the set of a term is holomorphic along the families of
arguments** whose pairs on `Y` belong to the class `𝒜'`, if it is holomorphic along the families of
that class. -/
theorem holomorphicAlong_pairOn {i : TermIndex C} {Y : Finset (Site C.size)}
    (hY : Y ⊆ T.termSites ℓ i) {𝒜' : Set (PolydiscFamily (PairOn N Y))} {𝔇 : Set (PairOn N Y)}
    {f : PairOn N Y → ℂ} (hf : PairOn.HolomorphicAlong G 𝒜' 𝔇 f)
    (h𝒜 : ∀ φ ∈ 𝒜, φ.map (fun A ↦ A.pairOn Y) ∈ 𝒜') :
    HolomorphicAlongFamilies (T.argAmbient ℓ i) 𝒜
      {A | A.pairOn Y ∈ 𝔇 ∩ {q | q.MemComplexified G}} fun A ↦ f (A.pairOn Y) :=
  HolomorphicAlongFamilies.comp_of_map hf h𝒜
    ((PairOn.differentiable_restrictAmbient hY).comp differentiable_fst) (fun _ ↦ rfl)
      fun _ hA ↦ hA

/-- A term which is a function `f` of its pair less a constant, `f` holomorphic along the families
of a class in `𝔇`. -/
theorem isHolomorphicTermOn_of_pair {i : TermIndex C}
    {𝒜' : Set (PolydiscFamily (PairOn N (T.termSites ℓ i)))}
    {𝔇 : Set (PairOn N (T.termSites ℓ i))} {f : PairOn N (T.termSites ℓ i) → ℂ} {c : ℂ}
    (hf : PairOn.HolomorphicAlong G 𝒜' 𝔇 f)
    (h𝒜 : ∀ φ ∈ 𝒜, φ.map (fun A ↦ A.pairOn (T.termSites ℓ i)) ∈ 𝒜')
    (hdef : ∀ A : TermArgument N C.size Q, A.pairOn _ ∈ 𝔇 → T.IsTermDefinedAt ℓ 𝔘 𝔓 i A)
    (hterm : ∀ A, T.termAt D ℓ a hG i A = f (A.pairOn _) - c) :
    T.IsHolomorphicTermOn D ℓ a hG 𝔘 𝔓 𝒜 i
      {A | A.pairOn _ ∈ 𝔇 ∩ {q | q.MemComplexified G}} where
  isTermDefinedAt _ hA := hdef _ hA.1
  holomorphicAlong _ _ := (((holomorphicAlong_pairOn subset_rfl hf h𝒜).sub
    (holomorphicAlongFamilies_const c)).mono fun _ ↦ And.left).congr fun A _ ↦ (hterm A).symm

/-- **The regular terms**: the domain is the set `𝔘` of the family, on which it is holomorphic along
all families (Core `def:regular-terms`). -/
theorem isHolomorphicTermOn_regular {z : (C.cells j hj).Idx} {X : Finset (C.pi j hj).Idx}
    (h : PairOn.HolomorphicAlong G Set.univ (𝔘 j hj X) fun q ↦ D.E j hj X q z) :
    T.IsHolomorphicTermOn D ℓ a hG 𝔘 𝔓 𝒜 (.regular j hj z X)
      {A | A.pairOn (T.termSites ℓ (.regular j hj z X)) ∈ 𝔘 j hj X ∩ {q | q.MemComplexified G}} :=
  isHolomorphicTermOn_of_pair (i := .regular j hj z X) h (fun _ _ ↦ Set.mem_univ _) (fun _ h ↦ h)
    fun _ ↦ rfl

/-- **The `𝐑`-terms** of a bounded family (Core `def:other-terms`(i)). -/
theorem isHolomorphicTermOn_rTerm {X : Finset (C.pi j hj).Idx}
    (hX : X ∈ Cubes.domains (C.pi j hj).num)
    {𝔙 : (X : Finset (C.pi j hj).Idx) → Set (PairOn N ((T.R j hj).sites X))}
    {ρ : CubeGrid C.size} {ϱ κ : ℝ} (h : (T.R j hj).IsBounded G 𝔙 ρ ϱ κ) :
    T.IsHolomorphicTermOn D ℓ a hG 𝔘 𝔓 𝒜 (.rTerm j hj X)
      {A | A.pairOn (T.termSites ℓ (.rTerm j hj X)) ∈
        (T.R j hj).domain X ∩ {q | q.MemComplexified G}} :=
  isHolomorphicTermOn_of_pair (i := .rTerm j hj X) (h.holomorphicAlong X hX)
    (fun _ _ ↦ Set.mem_univ _) (fun _ h ↦ h) fun _ ↦ rfl

/-- The triple of the pair, the rotation and the boundary field which a boundary term or a relic
term reads (Core `def:other-terms`(ii)). -/
def argTriple (T : TermAction N C Q) (ℓ : Label C n) (i : TermIndex C)
    (A : TermArgument N C.size Q) : PairOn N (T.termSites ℓ i) ×
      (Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ) × (Fin i.order → Form1 N C.size) :=
  (A.pairOn _, A.rotation, fun k ↦ A.boundary (k + 1))

/-- A term which is a function `f` of its triple, holomorphic along all families in `𝔇`. -/
private theorem isHolomorphicTermOn_of_readsFields {i : TermIndex C} (hi : i.ReadsFields)
    {𝔇 : ScaleForms N C.size → Q → Set (PairOn N (T.termSites ℓ i) ×
      (Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ) × (Fin i.order → Form1 N C.size))}
    {f : ScaleForms N C.size → Q → PairOn N (T.termSites ℓ i) ×
      (Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ) × (Fin i.order → Form1 N C.size) → ℂ}
    (hf : ∀ F q, HolomorphicAlongFamilies (fun t ↦ (t.1.toAmbient,
      (fun x ↦ (t.2.1 x : Matrix (Fin N) (Fin N) ℂ)), t.2.2)) Set.univ (𝔇 F q) (f F q))
    (hdef : ∀ A, T.argTriple ℓ i A ∈ 𝔇 A.fields A.pending → T.IsTermDefinedAt ℓ 𝔘 𝔓 i A)
    (hterm : ∀ A, T.termAt D ℓ a hG i A = f A.fields A.pending (T.argTriple ℓ i A)) :
    T.IsHolomorphicTermOn D ℓ a hG 𝔘 𝔓 𝒜 i
      {A | T.argTriple ℓ i A ∈ 𝔇 A.fields A.pending} where
  isTermDefinedAt := hdef
  holomorphicAlong F q := ((hf F q).comp_of_univ (g := T.argTriple ℓ i) (M := id)
    differentiable_id (fun _ ↦ by simp only [argAmbient, ite_eq_left hi, argTriple, id])
    (by rintro A ⟨hA, rfl, rfl⟩; exact hA)).congr
      (by rintro A ⟨-, rfl, rfl⟩; exact (hterm A).symm)

/-- **The boundary terms** (Core `def:other-terms`(ii)): the domain of the family, at arguments with
values in `G^c` and `𝔤^c`. -/
theorem isHolomorphicTermOn_boundary {X : Finset (C.pi j hj).Idx}
    {𝒟 : Set (Finset (C.pi j hj).Idx)} (hX : X ∈ 𝒟)
    {𝔙 : (X : Finset (C.pi j hj).Idx) → Set (PairOn N ((T.B j hj).support X))}
    {Ω : ℕ → Finset (Site C.size)} {ρ : BoundaryRadii} {geo : BoundaryGeometry (C.pi j hj)}
    {S : ℕ → Set (Fin 4 × Site C.size)}
    {adm : Finset (C.pi j hj).Idx → Set (Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ)}
    (h : (T.B j hj).IsBoundaryShape G 𝒟 𝔙 Ω ρ geo S adm) :
    T.IsHolomorphicTermOn D ℓ a hG 𝔘 𝔓 𝒜 (.boundary j hj X)
      {A | T.argTriple ℓ (.boundary j hj X) A ∈ (T.B j hj).domain X A.fields A.pending ∩
        {t | t.1.MemComplexified G ∧ (∀ x, t.2.1 x ∈ G.complexified) ∧ ∀ (i : Fin j) μ x,
          (μ, x) ∈ geo.boundaryBondsIn S ((T.B j hj).support X) (i + 1) → t.2.2 i μ x ∈ G.lieC}} :=
  isHolomorphicTermOn_of_readsFields (i := .boundary j hj X) trivial (h.holomorphicAlong X hX)
    (fun _ hA ↦ hA.1) fun _ ↦ rfl

/-- **The relic terms** (Core `def:other-terms`(iii)), as the boundary terms. -/
theorem isHolomorphicTermOn_relic {r : ℕ × Finset (Site C.size)} {hr : r.1 ≤ C.k}
    {𝔙 : (X : Finset (C.pi r.1 hr).Idx) → Set (PairOn N ((T.relic r hr).term.support X))}
    {Ω : ℕ → Finset (Site C.size)} {ρ : BoundaryRadii} {geo : BoundaryGeometry (C.pi r.1 hr)}
    {S : ℕ → Set (Fin 4 × Site C.size)}
    {adm : Finset (C.pi r.1 hr).Idx → Set (Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ)}
    (h : (T.relic r hr).term.IsBoundaryShape G {{(T.relic r hr).cube}} 𝔙 Ω ρ geo S adm) :
    T.IsHolomorphicTermOn D ℓ a hG 𝔘 𝔓 𝒜 (.relic r hr)
      {A | T.argTriple ℓ (.relic r hr) A ∈
          (T.relic r hr).term.domain {(T.relic r hr).cube} A.fields A.pending ∩
        {t | t.1.MemComplexified G ∧ (∀ x, t.2.1 x ∈ G.complexified) ∧ ∀ (i : Fin r.1) μ x,
          (μ, x) ∈ geo.boundaryBondsIn S
            ((T.relic r hr).term.support {(T.relic r hr).cube}) (i + 1) → t.2.2 i μ x ∈ G.lieC}} :=
  isHolomorphicTermOn_of_readsFields (i := .relic r hr) trivial (h.holomorphicAlong _ rfl)
    (fun _ hA ↦ hA.1) fun _ ↦ rfl

end Kinds

/-- **The arguments at which a term is asked for** (Core `cor:left-behind-pairs`): its pairs, those
of a set `𝔔`, and for a boundary term or a relic term rotations and boundary fields with a condition
`𝔯` (`eq:rotation-bound`, `eq:anchor-rotation`, `eq:boundary-field-bound`). -/
def termArguments (i : TermIndex C) (𝔔 : Set (PairOn N (T.termSites ℓ i)))
    (𝔯 : TermIndex C → TermArgument N C.size Q → Prop) : Set (TermArgument N C.size Q) :=
  {A | A.pairOn _ ∈ 𝔔 ∧ (i.ReadsFields → 𝔯 i A)}

end TermAction

/-! ### The third pairs -/

namespace Label

section Pairs

variable (ℓ) {G : GaugeGroup N} [NeZero N] (Pp : PairSpaceParams N C G)
  (Ds : ℕ → Set (Finset (Site C.size))) (Rr : EvaluationRadii) (𝓚 : ConstructionClasses C G)
  (j : ℕ) (S : Finset (Site C.size))

/-- **The pairs on `S` at which a function of the scale `j` is asked for** (Core
`cor:left-behind-pairs`): `𝔈_j(S; θρ)` for `j < n` and `𝔈_n(S; ρ)` for `j = n`. -/
def operationPairs : Set (PairOn N S) :=
  if j < n then scaledConstructionPairs Pp Ds Rr 𝓚 ℓ.Ω j S else constructionPairs Pp Ds Rr 𝓚 ℓ.Ω j S

/-- **The pairs of the kind (ii) among them** (Core `prop:membership-operation`: "a pair of the kind
(ii) of `𝔈_j(X'; θρ)` if `j < n`, and of `𝔈_n(X'; ρ)` if `j = n`"). -/
def operationChainPairs : Set (PairOn N S) :=
  {q | ∃ o U 𝔄, IsConstructionPair Pp Ds Rr 𝓚 o .chain ℓ.Ω j S q U 𝔄 ∧
    (j < n → HasScaledConditions Pp ℓ.Ω Rr .chain j q U 𝔄)}

variable {ℓ Pp Ds Rr 𝓚 j S}

theorem operationChainPairs_subset :
    ℓ.operationChainPairs Pp Ds Rr 𝓚 j S ⊆ ℓ.operationPairs Pp Ds Rr 𝓚 j S := by
  rintro q ⟨o, U, 𝔄, h, hs⟩
  unfold operationPairs
  split_ifs with hi
  exacts [⟨o, _, U, 𝔄, h, hs hi⟩, ⟨o, _, U, 𝔄, h⟩]

/-- These pairs are complex, for `G ⊂ G^c`. -/
theorem memComplexified_of_mem_operationChainPairs (hG : G.carrier ≤ G.complexified)
    {q : PairOn N S} (hq : q ∈ ℓ.operationChainPairs Pp Ds Rr 𝓚 j S) : q.MemComplexified G :=
  let ⟨_, _, _, h, _⟩ := hq
  h.hasExplicitConditions.memComplexified hG

end Pairs

namespace LeftBehindEntries

variable {P : ROperationParams} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {G : GaugeGroup N}
  [CompactSpace G.carrier] [NeZero N] {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G} {κ : ℝ} {K V : Type*}
  [NormedAddCommGroup V] [NormedSpace ℂ V]

section Defs

variable (e : V → LeftBehindEntries N ℓ K) (h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳)
  (R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)) (s : ℝ)
  (𝒵 : ℓ.BodyCentre P.toOperationParams G 𝔫.cubeTest.hG)
  {𝒟 : FieldDomains C} (E : ChainFamilies h𝒳 hL 𝔫.toBoundaryParams κ 𝒟)
  (p : V → ℓ.LeftBehindPoint P.toOperationParams 𝔫.cubeTest.hG Q) (𝒴 : ℓ.ChainRegions)
  (U : Set V) (r : ℝ) (t : V → (Fin 3 → (C.pi n ℓ.ord_le).Idx → ℂ) → Site C.size →
    (Matrix (Fin N) (Fin N) ℂ)ˣ)

/-- **The argument at which the Core reads a term** (Core `def:term-pieces`(iii)): the pair
`(R, 𝕁_R)` of `eq:third-pair`, the rotation `tκg` and the boundary field `Ad_t h^c`, at the point
`x.1` of a family and the parameters `x.2`; it is the transform by `t` of the argument at the third
configuration. -/
def thirdArgument (x : V × (Fin 3 → (C.pi n ℓ.ord_le).Idx → ℂ)) : TermArgument N C.size Q :=
  (h𝒳.chainArgument hL 𝔫 R s 𝒵 E (e x.1) (p x.1) 𝒴 (𝒴.parameters x.2)).gauge (t x.1 x.2)

/-- **The conclusion of Core `prop:membership-operation`** for the chain on the domains `𝒴`, the
scale `j` and a set `S`, the set `X'` of a term, along a family of pairs with the parameters `U` and
for `|s_i(Δ)| < r` (`r = e^{κ₁}`): the configurations of the operation with their second entries are
defined, the pair `(R, 𝕁_R)` of the third one is holomorphic along the family and in the parameters,
and its restriction to `S` is a pair of the kind (ii) of `𝔈_j(X'; θρ)` if `j < n`, and of
`𝔈_n(X'; ρ)` if `j = n`. -/
structure HasThirdPairs (j : ℕ) (S : Finset (Site C.size)) (Pp : PairSpaceParams N C G)
    (Ds : ℕ → Set (Finset (Site C.size))) (Rr : EvaluationRadii) (𝓚 : ConstructionClasses C G) :
    Prop where
  /-- The three configurations and their second entries are defined. -/
  isDefinedAt : ∀ z ∈ U, ∀ u ∈ ball 0 r, (e z).IsDefinedAt h𝒳 R s 𝒵 E (p z) 𝒴 (𝒴.parameters u)
  /-- The third pair is holomorphic along the family. -/
  analyticOnNhd : AnalyticOnNhd ℂ
    (fun x ↦ ((thirdArgument e h𝒳 R s 𝒵 E p 𝒴 t x).pairOn S).toAmbient)
    (U ×ˢ ball 0 r)
  /-- The third pair lies in the set of the scale. -/
  mem : ∀ x ∈ U ×ˢ ball 0 r, (thirdArgument e h𝒳 R s 𝒵 E p 𝒴 t x).pairOn S ∈
    ℓ.operationChainPairs Pp Ds Rr 𝓚 j S

variable (T : TermAction N C Q) (D : DensityCouplings N C) (i : TermIndex C)

/-- **The term `i` is read at the third pairs in the set `𝔄` of arguments** (Core
`def:term-pieces`(iii)), along a family with the parameters `U` and for `|s_i(Δ)| < r`. -/
structure IsThirdReading (𝒜 : Set (PolydiscFamily (TermArgument N C.size Q)))
    (𝔄 : Set (TermArgument N C.size Q)) (F : ScaleForms N C.size) (q : Q) : Prop where
  /-- The fluctuation fields are fixed along the family. -/
  fields_eq : ∀ z ∈ U, (p z).fields = F
  /-- So are the pending variables. -/
  pending_eq : ∀ z ∈ U, (p z).pending = q
  /-- The arguments lie in the set. -/
  mem : ∀ x ∈ U ×ˢ ball 0 r, thirdArgument e h𝒳 R s 𝒵 E p 𝒴 t x ∈ 𝔄
  /-- They depend holomorphically on the family and on the parameters. -/
  analyticOnNhd : AnalyticOnNhd ℂ
    (fun x ↦ T.argAmbient ℓ i (thirdArgument e h𝒳 R s 𝒵 E p 𝒴 t x)) (U ×ˢ ball 0 r)
  /-- The family with the parameters is one of the class. -/
  contains : PolydiscFamily.Contains 𝒜 (U ×ˢ ball 0 r) (thirdArgument e h𝒳 R s 𝒵 E p 𝒴 t)
  /-- The term has one value at the two representatives (Core `def:term-pieces`(iii): "by the
  invariance of the term", by continuation along the formation). -/
  invariant : ∀ x ∈ U ×ˢ ball 0 r, T.IsFamilyInvariantAt D ℓ (t x.1 x.2) i
    (h𝒳.chainArgument hL 𝔫 R s 𝒵 E (e x.1) (p x.1) 𝒴 (𝒴.parameters x.2))

end Defs

variable {e : V → LeftBehindEntries N ℓ K} {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳}
  {R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)} {s : ℝ}
  {𝒵 : ℓ.BodyCentre P.toOperationParams G 𝔫.cubeTest.hG}
  {𝒟 : FieldDomains C} {E : ChainFamilies h𝒳 hL 𝔫.toBoundaryParams κ 𝒟}
  {p : V → ℓ.LeftBehindPoint P.toOperationParams 𝔫.cubeTest.hG Q} {𝒴 : ℓ.ChainRegions}
  {U : Set V} {r : ℝ} {t : V → (Fin 3 → (C.pi n ℓ.ord_le).Idx → ℂ) → Site C.size →
    (Matrix (Fin N) (Fin N) ℂ)ˣ}
  {T : TermAction N C Q} {D : DensityCouplings N C} {i : TermIndex C}
  {𝒜 : Set (PolydiscFamily (TermArgument N C.size Q))} {𝔄 : Set (TermArgument N C.size Q)}
  {F : ScaleForms N C.size} {q : Q}

/-- **The third pairs give the reading of a term** (Core, the proof of `cor:left-behind-pairs`).
For a boundary term or a relic term the rotation `tκg` and the boundary field `Ad_t h^c` have to
depend holomorphically on the pair and the parameters (`lem:argument-gauge`(i),
`lem:component-rotation`, `lem:chain-boundary-fields`(i)) and to be a rotation and a boundary field
for the term (`𝔯`). -/
theorem HasThirdPairs.isThirdReading {Pp : PairSpaceParams N C G}
    {Ds : ℕ → Set (Finset (Site C.size))} {Rr : EvaluationRadii} {𝓚 : ConstructionClasses C G}
    {𝔯 : TermIndex C → TermArgument N C.size Q → Prop}
    (h : HasThirdPairs e h𝒳 R s 𝒵 E p 𝒴 U r t i.order (T.termSites ℓ i) Pp Ds Rr 𝓚)
    (hF : ∀ z ∈ U, (p z).fields = F) (hq : ∀ z ∈ U, (p z).pending = q)
    (hrot : i.ReadsFields → AnalyticOnNhd ℂ (fun x y ↦
      ((thirdArgument e h𝒳 R s 𝒵 E p 𝒴 t x).rotation y : Matrix (Fin N) (Fin N) ℂ)) (U ×ˢ ball 0 r))
    (hbdry : i.ReadsFields → AnalyticOnNhd ℂ (fun x (k : Fin i.order) ↦
      (thirdArgument e h𝒳 R s 𝒵 E p 𝒴 t x).boundary (k + 1)) (U ×ˢ ball 0 r))
    (h𝔯 : i.ReadsFields → ∀ x ∈ U ×ˢ ball 0 r, 𝔯 i (thirdArgument e h𝒳 R s 𝒵 E p 𝒴 t x))
    (h𝒜 : PolydiscFamily.Contains 𝒜 (U ×ˢ ball 0 r) (thirdArgument e h𝒳 R s 𝒵 E p 𝒴 t))
    (hinv : ∀ x ∈ U ×ˢ ball 0 r, T.IsFamilyInvariantAt D ℓ (t x.1 x.2) i
      (h𝒳.chainArgument hL 𝔫 R s 𝒵 E (e x.1) (p x.1) 𝒴 (𝒴.parameters x.2))) :
    IsThirdReading e h𝒳 R s 𝒵 E p 𝒴 U r t T D i 𝒜
      (T.termArguments ℓ i (ℓ.operationPairs Pp Ds Rr 𝓚 i.order _) 𝔯) F q where
  fields_eq := hF
  pending_eq := hq
  mem x hx := ⟨operationChainPairs_subset (h.mem x hx), fun hi ↦ h𝔯 hi x hx⟩
  analyticOnNhd := by
    by_cases hi : i.ReadsFields
    · simpa only [TermAction.argAmbient, ite_eq_left hi] using
        h.analyticOnNhd.prod ((hrot hi).prod (hbdry hi))
    · simpa only [TermAction.argAmbient, ite_eq_right hi] using
        h.analyticOnNhd.prod analyticOnNhd_const
  contains := h𝒜
  invariant := hinv

namespace IsThirdReading

variable {𝔘 𝔓 : (j : ℕ) → (hj : j ≤ C.k) → PairSets N (C.pi j hj)}
  (h : IsThirdReading e h𝒳 R s 𝒵 E p 𝒴 U r t T D i 𝒜 𝔄 F q)
include h

/-- The value at the third configuration is that at the argument of the Core. -/
theorem termAt_thirdArgument {x : V × (Fin 3 → (C.pi n ℓ.ord_le).Idx → ℂ)}
    (hx : x ∈ U ×ˢ ball 0 r) :
    T.termAt D ℓ (C.spacing 0 : ℂ) 𝔫.cubeTest.hG i (thirdArgument e h𝒳 R s 𝒵 E p 𝒴 t x) =
      T.termAt D ℓ (C.spacing 0 : ℂ) 𝔫.cubeTest.hG i
        (h𝒳.chainArgument hL 𝔫 R s 𝒵 E (e x.1) (p x.1) 𝒴 (𝒴.parameters x.2)) :=
  TermAction.termAt_gauge _ _ (h.invariant x hx)

/-- **The term is defined at the third pair** (Core `cor:left-behind-pairs`), at every value of the
parameters in the polydisc. -/
theorem isTermDefinedAt
    (hT : T.IsHolomorphicTermOn D ℓ (C.spacing 0 : ℂ) 𝔫.cubeTest.hG 𝔘 𝔓 𝒜 i 𝔄)
    {x : V × (Fin 3 → (C.pi n ℓ.ord_le).Idx → ℂ)} (hx : x ∈ U ×ˢ ball 0 r) :
    T.IsTermDefinedAt ℓ 𝔘 𝔓 i (thirdArgument e h𝒳 R s 𝒵 E p 𝒴 t x) :=
  hT.isTermDefinedAt _ (h.mem x hx)

/-- **The term at the third configuration is holomorphic along the family and in the parameters**
(Core `cor:left-behind-pairs`). -/
theorem analyticOnNhd_termAt (hU : IsOpen U)
    [FiniteDimensional ℂ V]
    (hT : T.IsHolomorphicTermOn D ℓ (C.spacing 0 : ℂ) 𝔫.cubeTest.hG 𝔘 𝔓 𝒜 i 𝔄) :
    AnalyticOnNhd ℂ (fun x : V × (Fin 3 → (C.pi n ℓ.ord_le).Idx → ℂ) ↦
      T.termAt D ℓ (C.spacing 0 : ℂ) 𝔫.cubeTest.hG i
        (h𝒳.chainArgument hL 𝔫 R s 𝒵 E (e x.1) (p x.1) 𝒴 (𝒴.parameters x.2))) (U ×ˢ ball 0 r) :=
  ((hT.holomorphicAlong F q).analyticOnNhd_comp_of_contains (hU.prod isOpen_ball)
    h.analyticOnNhd.differentiableOn
    (fun x hx ↦ ⟨h.mem x hx, h.fields_eq _ hx.1, h.pending_eq _ hx.1⟩) h.contains).congr
      (hU.prod isOpen_ball) fun _ hx ↦ h.termAt_thirdArgument hx

/-- **The term has its bound at the third configuration** (Core `cor:left-behind-pairs`). -/
theorem norm_termAt_le {B : ℝ}
    (hB : ∀ A ∈ 𝔄, ‖T.termAt D ℓ (C.spacing 0 : ℂ) 𝔫.cubeTest.hG i A‖ ≤ B)
    {x : V × (Fin 3 → (C.pi n ℓ.ord_le).Idx → ℂ)} (hx : x ∈ U ×ˢ ball 0 r) :
    ‖T.termAt D ℓ (C.spacing 0 : ℂ) 𝔫.cubeTest.hG i
      (h𝒳.chainArgument hL 𝔫 R s 𝒵 E (e x.1) (p x.1) 𝒴 (𝒴.parameters x.2))‖ ≤ B :=
  h.termAt_thirdArgument hx ▸ hB _ (h.mem x hx)

end IsThirdReading

end LeftBehindEntries

end Label

end CoreLean.WilsonLoop
