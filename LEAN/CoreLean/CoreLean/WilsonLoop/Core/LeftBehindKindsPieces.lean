module

public import CoreLean.WilsonLoop.Core.LeftBehindKinds
public import CoreLean.WilsonLoop.Core.LeftBehindPairsPieces

/-!
# The terms left behind at the pairs of the sets — Core `cor:left-behind-pairs`

Core `def:left-behind` reads the pieces `𝖥_{T;σ}` of the terms (K1) and (K2) of the old action and
those of the functions `T_Δ` and `T_X` of (K4) at the third configurations of their chains.  Core
`cor:left-behind-pairs` says that they are defined at the pairs over which the chains are formed,
holomorphic along the families of these pairs, and bounded as in `lem:term-pieces`(iii).  Here this
is proved for all the terms which read a pair only (`TermIndex.ReadsFields` fails: the cell terms,
the two regular families, the coupling and the `𝐑`-terms) and for (K4), from one structure of
hypotheses each.

## Main definitions

* `Label.LeftBehindEntries.HasTermPairs`: a chain on given domains has the third pairs of
  `prop:membership-operation` for a term, along a family of the class of the term.
* `Label.LeftBehindEntries.HasPieceReadings`: the hypotheses of `cor:left-behind-pairs` on the
  terms of a label which read a pair only.
* `Label.LeftBehindEntries.HasActionReadings`: those on the functions of (K4).

## Main statements

* `Label.LeftBehindEntries.HasPieceReadings.pieces_leftBehindValues`: **the pieces of (K1) and
  (K2)**.
* `Label.LeftBehindEntries.HasActionReadings.pieces_wilsonTerm`: **the pieces of (K4)**.

## Implementation notes

* **The boundary terms and the relic terms** of (K1), (K2) are read also at a rotation and at a
  boundary field, and are treated one by one (`IsThirdReading.pieceOf_term`,
  `.pieceOf_term_of_dist`, `Core/LeftBehindPairsRotation.lean`).  In a sum `T_X` they enter through
  the field `HasActionReadings.term`.
* **The hypotheses are asked for at the chains which are read**: at those of the pieces of a term
  whose reading set lies in no body, and at the chain of the body of `X` otherwise.

## References

* Core `cor:left-behind-pairs`, `def:left-behind`, `lem:term-pieces`, `def:wilson-part`,
  `prop:membership-operation`, `prop:r-local-terms`(iii).
-/

@[expose] public section

open Finset Metric

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

namespace Label

variable {N : ℕ} {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {Q : Type*}

/-- The pairs at which a function of the scale `j` is asked for are complex, for `G ⊂ G^c`. -/
theorem memComplexified_of_mem_operationPairs {G : GaugeGroup N} [NeZero N]
    {Pp : PairSpaceParams N C G} {Ds : ℕ → Set (Finset (Site C.size))} {Rr : EvaluationRadii}
    {𝓚 : ConstructionClasses C G} {j : ℕ} {S : Finset (Site C.size)}
    (hG : G.carrier ≤ G.complexified) {q : PairOn N S} (hq : q ∈ ℓ.operationPairs Pp Ds Rr 𝓚 j S) :
    q.MemComplexified G := by
  unfold operationPairs at hq
  split_ifs at hq
  · obtain ⟨_, _, _, _, h, _⟩ := hq
    exact h.hasExplicitConditions.memComplexified hG
  · obtain ⟨_, _, _, _, h⟩ := hq
    exact h.hasExplicitConditions.memComplexified hG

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
  (T : TermAction N C Q) (D : DensityCouplings N C)
  (𝔘 𝔓 : (j : ℕ) → (hj : j ≤ C.k) → PairSets N (C.pi j hj))
  (𝒜₂ : (j : ℕ) → (hj : j ≤ C.k) → (X : Finset (C.pi j hj).Idx) →
    Set (PolydiscFamily (PairOn N ((C.pi j hj).unionSites X))))
  (Pp : PairSpaceParams N C G) (Ds : ℕ → Set (Finset (Site C.size))) (Rr : EvaluationRadii)
  (𝓚 : ConstructionClasses C G)

/-- **The hypotheses of Core `prop:membership-operation` hold for the chain on the domains `𝒴` and
the set of the term `i`**, along a family with the parameters `U` and for `|s_i(Δ)| < r`. -/
structure HasTermPairs (i : TermIndex C) : Prop where
  /-- The third pairs lie in the set of the scale of the term. -/
  pairs : HasThirdPairs e h𝒳 R s 𝒵 E p 𝒴 U r t i.order (T.termSites ℓ i) Pp Ds Rr 𝓚
  /-- The entries read the parameters through the fields of the chain (Core
  `prop:chain-membership`(iii)). -/
  readsFields : ∀ z ∈ U, (e z).ReadsFields h𝒳 R s 𝒵 E (p z) 𝒴
  /-- For a term of the second family the third pairs form families of the class of the
  constructions (Core `def:pair-families`, `cor:sets-second-family`). -/
  contains : PolydiscFamily.Contains (TermAction.termFamilies 𝒜₂ i) (U ×ˢ ball 0 r)
    (thirdArgument e h𝒳 R s 𝒵 E p 𝒴 t)
  /-- The term has one value at the two representatives (Core `def:term-pieces`(iii)). -/
  invariant : ∀ x ∈ U ×ˢ ball 0 r, T.IsFamilyInvariantAt D ℓ (t x.1 x.2) i
    (h𝒳.chainArgument hL 𝔫 R s 𝒵 E (e x.1) (p x.1) 𝒴 (𝒴.parameters x.2))

/-- **The hypotheses of Core `cor:left-behind-pairs` on the terms of a label which read a pair
only**, along one family of pairs with the parameters `U`; `B i` is the bound of the term `i`. -/
structure HasPieceReadings (κ₁ : ℝ) (B : TermIndex C → ℝ) : Prop where
  /-- The families of the terms are holomorphic on their sets (`def:density`). -/
  families : T.HasHolomorphicFamilies n D G 𝔘 𝔓 𝒜₂
  /-- A term is defined on the pairs of the constructions on its set (Core `lem:sets-in-spaces`,
  `cor:sets-second-family`; for the `𝐑`-terms a hypothesis of the corollary). -/
  isTermDefinedAt : ∀ i ∈ T.terms ℓ, ¬ i.ReadsFields → ∀ A : TermArgument N C.size Q,
    A.pairOn _ ∈ ℓ.operationPairs Pp Ds Rr 𝓚 i.order (T.termSites ℓ i) →
      T.IsTermDefinedAt ℓ 𝔘 𝔓 i A
  /-- It is bounded there. -/
  norm_termAt_le : ∀ i ∈ T.terms ℓ, ¬ i.ReadsFields → ∀ A : TermArgument N C.size Q,
    A.pairOn _ ∈ ℓ.operationPairs Pp Ds Rr 𝓚 i.order (T.termSites ℓ i) →
      ‖T.termAt D ℓ (C.spacing 0 : ℂ) 𝔫.cubeTest.hG i A‖ ≤ B i
  /-- The chains of the pieces of a term whose reading set lies in no body. -/
  piece : ∀ i ∈ T.terms ℓ, ¬ i.ReadsFields →
    (∀ X ∈ 𝒳, ¬ T.readingSet ℓ (𝒳.biUnion id) i ⊆ ℓ.bodyCubes X 0) → ∀ σ ∈ ℓ.pieceTriples 𝒳,
      HasTermPairs e h𝒳 R s 𝒵 E p (ℓ.pieceRegions 𝒳 (T.readingSet ℓ (𝒳.biUnion id) i) σ) U
        (Real.exp κ₁) t T D 𝒜₂ Pp Ds Rr 𝓚 i
  /-- The chain of the body in which the reading set lies. -/
  body : ∀ i ∈ T.terms ℓ, ¬ i.ReadsFields →
    ∀ X ∈ 𝒳, T.readingSet ℓ (𝒳.biUnion id) i ⊆ ℓ.bodyCubes X 0 →
      HasTermPairs e h𝒳 R s 𝒵 E p (ℓ.bodyPieceRegions 𝒳 X fun _ ↦ ∅) U (Real.exp κ₁) t T D 𝒜₂
        Pp Ds Rr 𝓚 i

/-- **The hypotheses of Core `cor:left-behind-pairs` on the functions `T_Δ` and `T_X` of (K4)**,
along one family of pairs with the parameters `U`.  Both are functions of the scale `n`, with the
sets `Δ^∼` and `I_X`.  `BΔ` is the bound of `T_Δ`, and `BX` that of the differences of `T_X` (Core
`prop:r-local-terms`(iii)); `𝔳` are the values of Core `def:left-behind`, and `f`, `q` the
fluctuation fields and the pending variables of the family. -/
structure HasActionReadings (𝔳 : V → ℓ.LeftBehindValues (TermIndex C)) (κ₁ : ℝ)
    (BΔ : (C.pi n ℓ.ord_le).Idx → ℝ) (BX : Finset (C.pi n ℓ.ord_le).Idx → ℝ)
    (f : ScaleForms N C.size) (q : Q) : Prop where
  /-- The chains of the pieces of `T_Δ`. -/
  cube : ∀ Δ ∈ ℓ.outerPieces 𝒳, ∀ σ ∈ ℓ.pieceTriples 𝒳, σ ≠ (fun _ ↦ ∅) →
    HasThirdPairs e h𝒳 R s 𝒵 E p (ℓ.pieceRegions 𝒳 (Cubes.enlarge {Δ}) σ) U (Real.exp κ₁) t n
      ((C.pi n ℓ.ord_le).unionSites (Cubes.enlarge {Δ})) Pp Ds Rr 𝓚
  /-- They read the parameters through their fields. -/
  cube_readsFields : ∀ Δ ∈ ℓ.outerPieces 𝒳, ∀ σ ∈ ℓ.pieceTriples 𝒳, σ ≠ (fun _ ↦ ∅) →
    ∀ z ∈ U, (e z).ReadsFields h𝒳 R s 𝒵 E (p z) (ℓ.pieceRegions 𝒳 (Cubes.enlarge {Δ}) σ)
  /-- The bound of `T_Δ` at the chains. -/
  norm_cube_le : ∀ Δ ∈ ℓ.outerPieces 𝒳, ∀ σ ∈ ℓ.pieceTriples 𝒳, σ ≠ (fun _ ↦ ∅) →
    ∀ z ∈ U, ∀ u ∈ ball 0 (Real.exp κ₁),
      ‖(𝔳 z).cubeAction Δ (ℓ.pieceRegions 𝒳 (Cubes.enlarge {Δ}) σ)
        ((ℓ.pieceRegions 𝒳 (Cubes.enlarge {Δ}) σ).parameters u)‖ ≤ BΔ Δ
  /-- The chains of the pieces of `T_X`. -/
  body : ∀ X ∈ 𝒳, ∀ σ ∈ ℓ.bodyPieceTriples 𝒳 X, σ ≠ (fun _ ↦ ∅) →
    HasThirdPairs e h𝒳 R s 𝒵 E p (ℓ.bodyPieceRegions 𝒳 X σ) U (Real.exp κ₁) t n
      (ℓ.bodyDomain X 0) Pp Ds Rr 𝓚
  /-- They read the parameters through their fields. -/
  body_readsFields : ∀ X ∈ 𝒳, ∀ σ ∈ ℓ.bodyPieceTriples 𝒳 X, σ ≠ (fun _ ↦ ∅) →
    ∀ z ∈ U, (e z).ReadsFields h𝒳 R s 𝒵 E (p z) (ℓ.bodyPieceRegions 𝒳 X σ)
  /-- The old terms in the body of `X`, of all kinds, are read at the third pairs, on sets on which
  they are defined and holomorphic. -/
  term : ∀ X ∈ 𝒳, ∀ σ ∈ ℓ.bodyPieceTriples 𝒳 X, σ ≠ (fun _ ↦ ∅) →
    ∀ z, ∀ i ∈ (𝔳 z).inBody X, ∃ 𝒜 𝔄,
      T.IsHolomorphicTermOn D ℓ (C.spacing 0 : ℂ) 𝔫.cubeTest.hG 𝔘 𝔓 𝒜 i 𝔄 ∧
      IsThirdReading e h𝒳 R s 𝒵 E p (ℓ.bodyPieceRegions 𝒳 X σ) U (Real.exp κ₁) t T D i 𝒜 𝔄 f q
  /-- The bound of the differences of `T_X` at the chains. -/
  norm_body_sub_le : ∀ X ∈ 𝒳, ∀ σ ∈ ℓ.bodyPieceTriples 𝒳 X, σ ≠ (fun _ ↦ ∅) →
    ∀ z ∈ U, ∀ u ∈ ball 0 (Real.exp κ₁),
      ‖(𝔳 z).bodyFunction X (ℓ.bodyPieceRegions 𝒳 X σ) ((ℓ.bodyPieceRegions 𝒳 X σ).parameters u) -
        (𝔳 z).bodyFunction X (ℓ.bodyPieceRegions 𝒳 X σ)
          ((ℓ.bodyPieceRegions 𝒳 X σ).parameters 0)‖ ≤ BX X

end Defs

variable {e : V → LeftBehindEntries N ℓ K} {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳}
  {R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)} {s : ℝ}
  {𝒵 : ℓ.BodyCentre P.toOperationParams G 𝔫.cubeTest.hG}
  {𝒟 : FieldDomains C} {E : ChainFamilies h𝒳 hL 𝔫.toBoundaryParams κ 𝒟}
  {p : V → ℓ.LeftBehindPoint P.toOperationParams 𝔫.cubeTest.hG Q} {𝒴 : ℓ.ChainRegions}
  {U : Set V} {r κ₁ : ℝ} {t : V → (Fin 3 → (C.pi n ℓ.ord_le).Idx → ℂ) → Site C.size →
    (Matrix (Fin N) (Fin N) ℂ)ˣ}
  {T : TermAction N C Q} {D : DensityCouplings N C}
  {𝔘 𝔓 : (j : ℕ) → (hj : j ≤ C.k) → PairSets N (C.pi j hj)}
  {𝒜₂ : (j : ℕ) → (hj : j ≤ C.k) → (X : Finset (C.pi j hj).Idx) →
    Set (PolydiscFamily (PairOn N ((C.pi j hj).unionSites X)))}
  {Pp : PairSpaceParams N C G} {Ds : ℕ → Set (Finset (Site C.size))} {Rr : EvaluationRadii}
  {𝓚 : ConstructionClasses C G} {B : TermIndex C → ℝ} {i : TermIndex C}
  {f : ScaleForms N C.size} {q : Q}

/-- The third pairs of a term which reads a pair only give its reading. -/
theorem HasTermPairs.isThirdReading
    (h : HasTermPairs e h𝒳 R s 𝒵 E p 𝒴 U r t T D 𝒜₂ Pp Ds Rr 𝓚 i) (hi : ¬ i.ReadsFields)
    (hf : ∀ z ∈ U, (p z).fields = f) (hq : ∀ z ∈ U, (p z).pending = q) :
    IsThirdReading e h𝒳 R s 𝒵 E p 𝒴 U r t T D i (TermAction.termFamilies 𝒜₂ i)
      (T.termArguments ℓ i (ℓ.operationPairs Pp Ds Rr 𝓚 i.order _) fun _ _ ↦ True) f q :=
  h.pairs.isThirdReading hf hq (fun h ↦ (hi h).elim) (fun h ↦ (hi h).elim) (fun h ↦ (hi h).elim)
    h.contains h.invariant

namespace HasPieceReadings

variable (h : HasPieceReadings e h𝒳 R s 𝒵 E p U t T D 𝔘 𝔓 𝒜₂ Pp Ds Rr 𝓚 κ₁ B)
include h

/-- A term which reads a pair only is defined and holomorphic on the pairs of the constructions. -/
theorem isHolomorphicTermOn (hG : G.carrier ≤ G.complexified) (hi : i ∈ T.terms ℓ)
    (hF : ¬ i.ReadsFields) :
    T.IsHolomorphicTermOn D ℓ (C.spacing 0 : ℂ) 𝔫.cubeTest.hG 𝔘 𝔓 (TermAction.termFamilies 𝒜₂ i) i
      (T.termArguments ℓ i (ℓ.operationPairs Pp Ds Rr 𝓚 i.order _) fun _ _ ↦ True) :=
  (h.families.isHolomorphicTermOn hi hF).mono fun _ hA ↦
    ⟨h.isTermDefinedAt i hi hF _ hA.1, memComplexified_of_mem_operationPairs hG hA.1⟩

variable {T' : TermAction N C Q} {ℓ' : Label C n} {a₀ : K} {𝔥 : C.HistorySlot n ℓ.ord_le → K}
  {w : ℕ} {𝒳₁ : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {φ : ℕ → Site C.size → ℝ}
  {𝔳 : V → ℓ.LeftBehindValues (TermIndex C)}

/-- **Core `cor:left-behind-pairs` for the pieces of (K1) and (K2)**, for every old term `i` which
reads a pair only.  If its reading set lies in no body, then for every triple `σ` it is defined at
the third pairs of the chain of the piece `𝖥_{i;σ}`, and the piece is holomorphic along the family
and bounded by `B_ie^{-(κ₁ - 1)q}` (`lem:term-pieces`(iii)).  If the reading set lies in the body of
`X`, the same holds for the value of the term at the chain of the body, which is not expanded, with
the bound `B_i`. -/
theorem pieces_leftBehindValues [FiniteDimensional ℂ V] (hU : IsOpen U) (hκ₁ : 1 ≤ κ₁)
    (hG : G.carrier ≤ G.complexified) (hE : E.label.HasLocalSources) (hκ : 0 < κ) (hR : 4 < C.R n)
    (hf : ∀ z ∈ U, (p z).fields = f) (hq : ∀ z ∈ U, (p z).pending = q)
    (h𝔳 : ∀ z, 𝔳 z =
      h𝒳.leftBehindValues hL 𝔫 R s φ 𝒵 E (e z) (p z) T T' D ℓ' 𝔘 𝔓 a₀ 𝔥 w 𝒳₁)
    {z₀ : V} (hi : i ∈ (𝔳 z₀).both ∨ i ∈ (𝔳 z₀).oldOnly) (hF : ¬ i.ReadsFields) :
    ((𝔳 z₀).bodiesOf 𝒳 i = ∅ → ∀ σ ∈ ℓ.pieceTriples 𝒳,
      (∀ x ∈ U ×ˢ ball 0 (Real.exp κ₁), T.IsTermDefinedAt ℓ 𝔘 𝔓 i
        (thirdArgument e h𝒳 R s 𝒵 E p (ℓ.pieceRegions 𝒳 ((𝔳 z₀).reading i) σ) t x)) ∧
      AnalyticOnNhd ℂ (fun z ↦ ℓ.pieceOf 𝒳 ((𝔳 z).reading i) σ ((𝔳 z).atChain i)) U ∧
      ∀ z ∈ U, ‖ℓ.pieceOf 𝒳 ((𝔳 z).reading i) σ ((𝔳 z).atChain i)‖ ≤ B i * Real.exp (-(κ₁ - 1) *
        ℓ.pieceNumber 𝒳 (univ.biUnion fun X : 𝒳 ↦ Cubes.enlargeIter 3 X.1) σ)) ∧
    ∀ X ∈ (𝔳 z₀).bodiesOf 𝒳 i,
      (∀ x ∈ U ×ˢ ball 0 (Real.exp κ₁), T.IsTermDefinedAt ℓ 𝔘 𝔓 i
        (thirdArgument e h𝒳 R s 𝒵 E p (ℓ.bodyRegions X) t x)) ∧
      AnalyticOnNhd ℂ (fun z ↦ (𝔳 z).atChain i (ℓ.bodyRegions X) (ℓ.bodyOnes X)) U ∧
      ∀ z ∈ U, ‖(𝔳 z).atChain i (ℓ.bodyRegions X) (ℓ.bodyOnes X)‖ ≤ B i := by
  classical
  have hiT : i ∈ T.terms ℓ := by
    rw [h𝔳] at hi
    obtain hi | hi := hi
    · exact T.commonTerms_subset _ _ _ _ _ _ _ _ (mem_filter.1 hi).1
    · exact (mem_sdiff.1 (mem_filter.1 hi).1).1
  have hT := h.isHolomorphicTermOn hG hiT hF
  have hB : ∀ A ∈ T.termArguments ℓ i (ℓ.operationPairs Pp Ds Rr 𝓚 i.order _) fun _ _ ↦ True,
      ‖T.termAt D ℓ (C.spacing 0 : ℂ) 𝔫.cubeTest.hG i A‖ ≤ B i :=
    fun A hA ↦ h.norm_termAt_le i hiT hF A hA.1
  have hbody X : X ∈ (𝔳 z₀).bodiesOf 𝒳 i ↔
      X ∈ 𝒳 ∧ T.readingSet ℓ (𝒳.biUnion id) i ⊆ ℓ.bodyCubes X 0 := by
    rw [LeftBehindValues.mem_bodiesOf, h𝔳]
    rfl
  refine ⟨fun h₀ σ hσ ↦ ?_, fun X hX ↦ ?_⟩
  · have hP := h.piece i hiT hF (fun X hX hXi ↦
      notMem_empty X (h₀ ▸ (hbody X).2 ⟨hX, hXi⟩)) σ hσ
    simp only [h𝔳]
    have hr := hP.isThirdReading hF hf hq
    exact ⟨fun x hx ↦ hr.isTermDefinedAt hT hx,
      hr.pieceOf_term (hP.pairs.isReadAlong hP.readsFields) hU hκ₁ hE hκ hR hT hB⟩
  · replace hX := (hbody X).1 hX
    have hP := h.body i hiT hF X hX.1 hX.2
    simp only [h𝔳]
    have hr := hP.isThirdReading hF hf hq
    refine ⟨fun x hx ↦ ?_,
      hr.atBody (hP.pairs.isReadAlong hP.readsFields) hU hκ₁ hE hκ hR hX.1 hT hB⟩
    have := hr.isTermDefinedAt hT hx
    rwa [h𝒳.bodyPieceRegions_empty hX.1] at this

end HasPieceReadings

variable {T' : TermAction N C Q} {ℓ' : Label C n} {a₀ : K} {𝔥 : C.HistorySlot n ℓ.ord_le → K}
  {w : ℕ} {𝒳₁ : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {φ : ℕ → Site C.size → ℝ}
  {𝔳 : V → ℓ.LeftBehindValues (TermIndex C)}
  {BΔ : (C.pi n ℓ.ord_le).Idx → ℝ} {BX : Finset (C.pi n ℓ.ord_le).Idx → ℝ}

/-- **Core `cor:left-behind-pairs` for the pieces of (K4)**: for every nonempty triple `σ`, the
piece of the function `T_Δ` of a cube outside the inner parts, and that of the function `T_X` of a
component, is holomorphic along the family and bounded as in `lem:term-pieces`(iii), for `T_X` with
the bound of its differences (Core: "using for a nonempty triple of `T_X` the bound on differences
in Proposition `prop:r-local-terms`(iii)"). -/
theorem HasActionReadings.pieces_wilsonTerm [FiniteDimensional ℂ V]
    (h : HasActionReadings e h𝒳 R s 𝒵 E p U t T D 𝔘 𝔓 Pp Ds Rr 𝓚 𝔳 κ₁ BΔ BX f q)
    (hU : IsOpen U) (hκ₁ : 1 ≤ κ₁) (hG : G.carrier ≤ G.complexified)
    (hE : E.label.HasLocalSources) (hκ : 0 < κ) (hR : 4 < C.R n)
    (h𝔳 : ∀ z, 𝔳 z =
      h𝒳.leftBehindValues hL 𝔫 R s φ 𝒵 E (e z) (p z) T T' D ℓ' 𝔘 𝔓 a₀ 𝔥 w 𝒳₁) :
    (∀ Δ ∈ ℓ.outerPieces 𝒳, ∀ σ ∈ ℓ.pieceTriples 𝒳, σ ≠ (fun _ ↦ ∅) →
      AnalyticOnNhd ℂ (fun z ↦ ℓ.pieceOf 𝒳 (Cubes.enlarge {Δ}) σ ((𝔳 z).cubeAction Δ)) U ∧
      ∀ z ∈ U, ‖ℓ.pieceOf 𝒳 (Cubes.enlarge {Δ}) σ ((𝔳 z).cubeAction Δ)‖ ≤
        BΔ Δ * Real.exp (-(κ₁ - 1) *
          ℓ.pieceNumber 𝒳 (univ.biUnion fun X : 𝒳 ↦ Cubes.enlargeIter 3 X.1) σ)) ∧
    ∀ X ∈ 𝒳, ∀ σ ∈ ℓ.bodyPieceTriples 𝒳 X, σ ≠ (fun _ ↦ ∅) →
      AnalyticOnNhd ℂ (fun z ↦ ℓ.bodyPieceOf 𝒳 X σ ((𝔳 z).bodyFunction X)) U ∧
      ∀ z ∈ U, ‖ℓ.bodyPieceOf 𝒳 X σ ((𝔳 z).bodyFunction X)‖ ≤
        BX X * Real.exp (-(κ₁ - 1) * ℓ.pieceNumber 𝒳 (univ.biUnion (ℓ.bodyInner 𝒳 X)) σ) := by
  refine ⟨fun Δ hΔ σ hσ hσ₀ ↦ ?_, fun X hX σ hσ hσ₀ ↦ ?_⟩
  · have hF := h.norm_cube_le Δ hΔ σ hσ hσ₀
    simp only [h𝔳] at hF ⊢
    exact (h.cube Δ hΔ σ hσ hσ₀).pieceOf_cubeAction (h.cube_readsFields Δ hΔ σ hσ hσ₀) hU hG hκ₁ hE
      hκ hR hF
  · classical
    have hσ' : ∃ j, (σ j).Nonempty := by
      by_contra! hne
      exact hσ₀ (funext hne)
    choose! 𝒜 𝔄 hT hi using h.term X hX σ hσ hσ₀ 0
    exact (h.body X hX σ hσ hσ₀).bodyPieceOf_bodyFunction hi hT (h.body_readsFields X hX σ hσ hσ₀)
      hU hG hκ₁ hE hκ hR hX hσ' (fun z 𝒴 u ↦ AreSmallOld.bodyFunction_leftBehindValues (h𝔳 z)
        (h𝔳 0) X 𝒴 u) (h.norm_body_sub_le X hX σ hσ hσ₀)

end LeftBehindEntries

end Label

end CoreLean.WilsonLoop
