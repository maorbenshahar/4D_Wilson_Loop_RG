module

public import CoreLean.WilsonLoop.Core.ActionFamily
public import CoreLean.WilsonLoop.Core.Density
public import CoreLean.WilsonLoop.Core.LeftBehindPairs

/-!
# The cell terms, the second family and the coupling as terms on arguments

Core `cor:left-behind-pairs` asks that every term of the label be defined and holomorphic along the
families on the set of pairs at which it is read.  `Core/LeftBehindPairs.lean` has this
(`TermAction.IsHolomorphicTermOn`) for the regular terms, the `𝐑`-terms, the boundary terms and the
relic terms.  This file adds the three other kinds of Core `def:lower-cells`, and one statement for
all the terms which read a pair only.

## Main statements

* `TermAction.isHolomorphicTermOn_coupling`: **the terms of the coupling**: a localised Wilson
  action is a polynomial in the variables of the bonds and their inverses, so the domain is the set
  of all the pairs with values in `G^c` and `𝔤^c`.
* `TermAction.isHolomorphicTermOn_second`: **the terms of the second family** on the sets `𝔓_j(X)`,
  along the families of the pairs of the constructions.
* `TermAction.isHolomorphicTermOn_cell`: **the cell terms** on the pairs on `Q_*(□)` whose
  restrictions to the near domains lie in the sets of the first family.
* `Density.IsDensity.hasHolomorphicFamilies`: the terms of a density satisfy its hypothesis.
* `TermAction.HasHolomorphicFamilies.isHolomorphicTermOn`: **every term which reads no fluctuation
  field** is defined and holomorphic on the set `TermAction.pairDomain`.

## References

* Core `cor:left-behind-pairs`, `def:lower-cells`, `def:regular-terms`(i), `def:derived-terms`(i),
  `def:other-terms`(i), `def:left-behind`.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

namespace TermAction

variable {N : ℕ} {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {Q : Type*} {T : TermAction N C Q}
  {D : DensityCouplings N C} {G : GaugeGroup N} {a : ℂ} {hG : G.LieInput}
  {𝔘 𝔓 : (j : ℕ) → (hj : j ≤ C.k) → PairSets N (C.pi j hj)}
  {𝒜 : Set (PolydiscFamily (TermArgument N C.size Q))} {j : ℕ} {hj : j ≤ C.k}

/-- **An action whose plaquettes lie in the set of a term is holomorphic along every class of
families of arguments** with values in `G^c` and `𝔤^c` on this set. -/
theorem holomorphicAlong_weightedAction {i : TermIndex C} {w : Site C.size → ℝ}
    (hw : ∀ x, w x ≠ 0 → ∀ μ ν : Fin 4, μ < ν → plaqCorners x μ ν ⊆ T.termSites ℓ i) :
    HolomorphicAlongFamilies (T.argAmbient ℓ i) 𝒜
      {A | (A.pairOn (T.termSites ℓ i)).MemComplexified G}
        fun A : TermArgument N C.size Q ↦ weightedAction w A.config :=
  ((holomorphicAlong_pairOn (𝒜 := 𝒜) subset_rfl
    (PairOn.holomorphicOn_weightedAction (G := G) (D := Set.univ) w).holomorphicAlong
      (𝒜' := Set.univ) fun _ _ ↦ Set.mem_univ _).mono fun _ hA ↦ ⟨Set.mem_univ _, hA⟩).congr
    fun _ _ ↦ weightedAction_congr_of_bondsIn (X := T.termSites ℓ i)
      (fun b hb ↦ PairOn.toConfig_of_mem _ (b := b) hb) hw

/-- **The terms of the coupling** (Core `def:lower-cells`(ii), `def:left-behind`): they are
polynomials in the variables of the bonds and their inverses, holomorphic on all the pairs with
values in `G^c` and `𝔤^c`. -/
theorem isHolomorphicTermOn_coupling {z : (C.cells j hj).Idx} :
    T.IsHolomorphicTermOn D ℓ a hG 𝔘 𝔓 𝒜 (.coupling j hj z)
      {A | (A.pairOn (T.termSites ℓ (.coupling j hj z))).MemComplexified G} where
  isTermDefinedAt _ _ := trivial
  holomorphicAlong _ _ := (((holomorphicAlongFamilies_const _).mul
    (holomorphicAlong_weightedAction (i := .coupling j hj z) fun _ hx _ _ hμν ↦
      CubeGrid.plaqCorners_subset_of_hat_ne_zero
        (Nat.le_of_dvd (C.pi j hj).side_pos (CubeSystem.cells_side_dvd_pi hj))
        (right_ne_zero_of_mul hx) hμν)).neg).mono fun _ hA ↦ hA.1

/-- **The terms of the second family** (Core `def:derived-terms`(i), `cor:sets-second-family`): the
domain is the set `𝔓_j(X)`, in which the term is holomorphic along the families of the pairs of the
constructions. -/
theorem isHolomorphicTermOn_second {z : (C.cells j hj).Idx} {X : Finset (C.pi j hj).Idx}
    {𝒜' : Set (PolydiscFamily (PairOn N ((C.pi j hj).unionSites X)))}
    (h : PairOn.HolomorphicAlong G 𝒜' (𝔓 j hj X) fun q ↦ D.Ec j hj X q z)
    (h𝒜 : ∀ φ ∈ 𝒜, φ.map (fun A ↦ A.pairOn ((C.pi j hj).unionSites X)) ∈ 𝒜') :
    T.IsHolomorphicTermOn D ℓ a hG 𝔘 𝔓 𝒜 (.second j hj z X)
      {A | A.pairOn (T.termSites ℓ (.second j hj z X)) ∈ 𝔓 j hj X ∩ {q | q.MemComplexified G}} :=
  isHolomorphicTermOn_of_pair (i := .second j hj z X) h h𝒜 (fun _ h ↦ h) fun _ ↦ rfl

/-- **The cell terms** (Core `def:lower-cells`(i)): they are sums of terms of the first family on
the near domains, with their values at the trivial pair subtracted, and of actions of the supports
of the functions `h_z`.  The domain is the set of the pairs on `Q_*(□)`, with values in `G^c` and
`𝔤^c`, whose restrictions to the near domains lie in the sets of the first family. -/
theorem isHolomorphicTermOn_cell {b : (C.pi j hj).Idx}
    (h : ∀ X ∈ Cubes.domains (C.pi j hj).num,
      ∀ z ∈ (C.cells j hj).pointsIn ((C.pi j hj).unionSites X),
        PairOn.HolomorphicAlong G Set.univ (𝔘 j hj X) fun q ↦ D.E j hj X q z) :
    T.IsHolomorphicTermOn D ℓ a hG 𝔘 𝔓 𝒜 (.cell j hj b)
      {A | T.IsTermDefinedAt ℓ 𝔘 𝔓 (.cell j hj b) A ∧
        (A.pairOn (T.termSites ℓ (.cell j hj b))).MemComplexified G} where
  isTermDefinedAt _ hA := hA.1
  holomorphicAlong F q := by
    refine .sum _ fun z hz ↦ ?_
    have hz' := CubeGrid.mem_pointsIn.1 hz
    refine HolomorphicAlongFamilies.sub ?_ ((holomorphicAlongFamilies_const _).mul
      ((holomorphicAlong_weightedAction (i := .cell j hj b) fun _ hx μ ν _ ↦
        Label.plaqCorners_subset_lowerCellCube hz' (right_ne_zero_of_mul hx) μ ν).mono
          fun _ hA ↦ hA.1.2))
    by_cases hzΛ : (C.cells j hj).centre z ∈ ℓ.innerΛ j hj
    · simp only [ite_eq_left hzΛ]
      refine .sum _ fun X hX ↦ .sub ?_ (holomorphicAlongFamilies_const _)
      obtain ⟨hconn, hzX, -, -⟩ := Label.mem_nearDomains.1 hX
      have hsub := Label.unionSites_subset_lowerCellCube hz' hX
      exact (holomorphicAlong_pairOn (i := .cell j hj b) hsub
        (h X (Cubes.mem_domains.2 hconn) z (CubeGrid.mem_pointsIn.2 hzX))
          fun _ _ ↦ Set.mem_univ _).mono fun A hA ↦
            ⟨hA.1.1 z hz hzΛ X hX, hA.1.2.restrict hsub⟩
    · simp only [ite_eq_right hzΛ]
      exact holomorphicAlongFamilies_const _

/-! ### All the terms which read a pair only -/

variable (T ℓ G 𝔘 𝔓) in
/-- **The arguments at which a term is read as a function of a pair** (Core `def:lower-cells`,
`def:left-behind`): the term is defined, and the pair on its set has values in `G^c` and `𝔤^c`. -/
def pairDomain (i : TermIndex C) : Set (TermArgument N C.size Q) :=
  {A | T.IsTermDefinedAt ℓ 𝔘 𝔓 i A ∧ (A.pairOn (T.termSites ℓ i)).MemComplexified G}

/-- **The families of arguments along which a term is holomorphic**: for a term of the second family
those whose pairs on its domain form a family of the class `𝒜₂` of the constructions (Core
`def:derived-terms`(i)), and all families for the other terms (Core `def:pair-families`). -/
def termFamilies (𝒜₂ : (j : ℕ) → (hj : j ≤ C.k) → (X : Finset (C.pi j hj).Idx) →
    Set (PolydiscFamily (PairOn N ((C.pi j hj).unionSites X)))) :
    TermIndex C → Set (PolydiscFamily (TermArgument N C.size Q))
  | .second j hj _ X => {φ | φ.map (fun A ↦ A.pairOn ((C.pi j hj).unionSites X)) ∈ 𝒜₂ j hj X}
  | _ => Set.univ

variable (n T D G 𝔘 𝔓) in
/-- **The families of the terms which read a pair only are holomorphic** at the scales `1 ≤ j ≤ n`
(Core `def:density`(ii), (iii)): those of the regular terms on the sets `𝔘`, those of the second
family on the sets `𝔓` along the class `𝒜₂` of families, and those of the `𝐑`-terms on their
domains. -/
structure HasHolomorphicFamilies (𝒜₂ : (j : ℕ) → (hj : j ≤ C.k) → (X : Finset (C.pi j hj).Idx) →
    Set (PolydiscFamily (PairOn N ((C.pi j hj).unionSites X)))) : Prop where
  /-- The regular terms (Core `def:regular-terms`(i)). -/
  regular : ∀ j (hj : j ≤ C.k), 1 ≤ j → j ≤ n → ∀ X ∈ Cubes.domains (C.pi j hj).num,
    ∀ z ∈ (C.cells j hj).pointsIn ((C.pi j hj).unionSites X),
      PairOn.HolomorphicAlong G Set.univ (𝔘 j hj X) fun q ↦ D.E j hj X q z
  /-- The terms of the second family (Core `def:derived-terms`(i)). -/
  second : ∀ j (hj : j ≤ C.k), 1 ≤ j → j ≤ n → ∀ X ∈ Cubes.domains (C.pi j hj).num,
    ∀ z ∈ (C.cells j hj).pointsIn ((C.pi j hj).unionSites X),
      PairOn.HolomorphicAlong G (𝒜₂ j hj X) (𝔓 j hj X) fun q ↦ D.Ec j hj X q z
  /-- The `𝐑`-terms (Core `def:other-terms`(i)). -/
  rTerm : ∀ j (hj : j ≤ C.k), 1 ≤ j → j ≤ n → ∀ X ∈ Cubes.domains (C.pi j hj).num,
    PairOn.HolomorphicAlong G Set.univ ((T.R j hj).domain X) (T.R j hj X)

/-- **The terms of a density have holomorphic families** (Core `def:density`). -/
theorem _root_.CoreLean.WilsonLoop.Density.IsDensity.hasHolomorphicFamilies [CompactSpace G.carrier]
    [NeZero N] {ϱ : Density C G n} {c : DensityConstants C G} {S : DensitySpaces N C}
    (h : ϱ.IsDensity c S) (i : ϱ.Index) :
    (ϱ.term i).action.HasHolomorphicFamilies n ϱ.couplings G (S.regularPairs c) S.derived
      S.families where
  regular j hj h₁ hjn X hX z hz :=
    ((h.regular j hj h₁ hjn).holomorphicNear X hX z hz).holomorphicOn.holomorphicAlong
  second j hj h₁ hjn X hX z hz := (h.regularC j hj h₁ hjn).along hX hz
  rTerm j hj h₁ hjn := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' h₁
    exact ((h.term i).rTerm ⟨j, hjn⟩).holomorphicAlong

/-- **Every term of an effective action which reads no fluctuation field is defined and holomorphic
at the pairs at which it is read** (the hypothesis of Core `cor:left-behind-pairs`), for the cell
terms, the terms of the two regular families, those of the coupling and the `𝐑`-terms. -/
theorem HasHolomorphicFamilies.isHolomorphicTermOn
    {𝒜₂ : (j : ℕ) → (hj : j ≤ C.k) → (X : Finset (C.pi j hj).Idx) →
      Set (PolydiscFamily (PairOn N ((C.pi j hj).unionSites X)))}
    (h : T.HasHolomorphicFamilies n D G 𝔘 𝔓 𝒜₂) {i : TermIndex C} (hi : i ∈ T.terms ℓ)
    (hF : ¬ i.ReadsFields) :
    T.IsHolomorphicTermOn D ℓ a hG 𝔘 𝔓 (termFamilies 𝒜₂ i) i (T.pairDomain ℓ G 𝔘 𝔓 i) := by
  classical
  obtain hi | hi := mem_union.1 hi
  swap
  · obtain ⟨_, _, rfl⟩ := mem_image.1 hi
    exact (hF trivial).elim
  obtain ⟨j, -, hj⟩ := mem_biUnion.1 hi
  have h₁ : 1 ≤ (j : ℕ) + 1 := Nat.succ_pos _
  have hjn : (j : ℕ) + 1 ≤ n := j.2
  have hbase {z : (C.cells (j + 1) (ℓ.succ_le_k j)).Idx} {X : Finset (C.pi (j + 1) _).Idx}
      (hX : X ∈ ℓ.baseDomains (ℓ.succ_le_k j) z) : X ∈ Cubes.domains (C.pi (j + 1) _).num ∧
        z ∈ (C.cells (j + 1) _).pointsIn ((C.pi (j + 1) _).unionSites X) :=
    ⟨(mem_filter.1 hX).1, (mem_filter.1 hX).2.1⟩
  unfold scaleTerms regularIndices rDomains at hj
  simp only [mem_union, mem_image, mem_sigma] at hj
  obtain ((((hj | ⟨⟨z, X⟩, ⟨-, hX⟩, rfl⟩) | ⟨⟨z, X⟩, ⟨-, hX⟩, rfl⟩) | ⟨z, -, rfl⟩) |
    ⟨X, hX, rfl⟩) | ⟨X, -, rfl⟩ := hj
  · split_ifs at hj
    · obtain ⟨b, -, rfl⟩ := mem_image.1 hj
      exact isHolomorphicTermOn_cell (h.regular _ _ h₁ hjn)
    · simp at hj
  · have hX' : X ∈ ℓ.baseDomains (ℓ.succ_le_k j) z := by
      dsimp only at hX
      split_ifs at hX
      exacts [(mem_filter.1 hX).1, hX]
    exact isHolomorphicTermOn_regular (h.regular _ _ h₁ hjn X (hbase hX').1 z (hbase hX').2)
  · exact isHolomorphicTermOn_second (h.second _ _ h₁ hjn X (hbase hX).1 z (hbase hX).2)
      fun _ hφ ↦ hφ
  · exact isHolomorphicTermOn_coupling.mono fun _ hA ↦ hA.2
  · exact isHolomorphicTermOn_of_pair (i := .rTerm _ _ X)
      (h.rTerm _ _ h₁ hjn X (mem_filter.1 hX).1) (fun _ _ ↦ Set.mem_univ _) (fun _ h ↦ h)
        fun _ ↦ rfl
  · exact (hF trivial).elim

end TermAction

end CoreLean.WilsonLoop
