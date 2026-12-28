module

public import CoreLean.WilsonLoop.Core.PieceChain

/-!
# The assembly of the terms which the components leave behind

Core `def:left-behind` forms, for a union `Y_ι` of cubes of `π_n`, the term `𝖥(Y_ι)` from the pieces
of the terms of an old and of a new effective action, the Wilson parts of the components, and
functions of the components.  This file is the part of the definition which does not depend on what
the terms are: which pieces enter at which index domain, with which sign.  `Core/LeftBehind.lean`
gives the values.

## Main definitions

* `Label.pieceIndex`, `Label.bodyPieceIndex`: the index domains `Y_ι` of the pieces of a term and of
  a function of the third configuration on a body.
* `Label.pieceTriples`, `Label.bodyPieceTriples`: the triples `σ` of sets of outer cubes.
* `Label.LeftBehindValues`: the terms, their sets, and the values at the chains and at the pair.
* `Label.LeftBehindValues.common`, `.old`, `.new`, `.wilsonTerm`: the terms (K1), (K2), (K3) and
  (K4) of an index domain.
* `Label.LeftBehindValues.term`, `.lumped`: `𝖥(Y_ι)` and the lumped term `𝖥_X`.

## Main statements

* `Label.AreSmallOld.disjoint_bodyCubes`: the bodies of two components are disjoint.
* `Label.LeftBehindValues.sum_term`: **the terms add up to the difference of the exponents** (Core
  `prop:r-local-terms`(i)), if the pieces of every term add up to its value in the old exponent, and
  the pieces without parameters and the values at the pair which (K1) and (K3) subtract are the
  values in the new one.  At the new background this is `lem:term-pieces`(i), `prop:chain-real` and
  `lem:wilson-part`.

## Implementation notes

* **The union `Y_ι`.**  The Core asks that `Y_ι` is connected up to gaps and shares a cube with
  `𝒵^∼`.  Here `𝖥(Y)` is defined for every set `Y` of cubes; it is the empty sum for a set which is
  no index domain.
* **The terms of a body.**  "Count a term in a body when its reading set is contained there": the
  bodies of two components are disjoint (`Label.AreSmallOld.disjoint_bodyCubes`), so
  a nonempty reading set lies in at most one.  Their sum with the first summand of the Wilson part,
  `T_X`, is expanded as one function.

## References

* Core `def:left-behind`, `def:term-pieces`, `def:wilson-part`, `prop:r-local-terms`(i).
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean.WilsonLoop

namespace Label

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n}

/-! ### The index domains and the triples -/

section Index

variable (𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)) (D X : Finset (C.pi n ℓ.ord_le).Idx)
  (σ : Fin 3 → Finset (C.pi n ℓ.ord_le).Idx)

/-- **The index domain `Y_ι` of a piece** (Core `def:term-pieces`(iii)): the union of the reading
set `D`, of the cubes of `σ`, and of the sets `X^{∼3}` of the components which `Y` meets. -/
def pieceIndex : Finset (C.pi n ℓ.ord_le).Idx :=
  Cubes.indexDomain (fun X : 𝒳 ↦ X.1) D (outerCubes σ) 3

/-- **The index domain of a piece on the body of `X`** (Core `def:wilson-part`: "include `B` in the
index domain"): the union of the body, of the cubes of `σ`, and of the inner sets of the components
which the last domain meets. -/
def bodyPieceIndex : Finset (C.pi n ℓ.ord_le).Idx :=
  ℓ.bodyCubes X 0 ∪ univ.biUnion σ ∪
    Cubes.meetingUnion (fun X' : 𝒳 ↦ X'.1) (ℓ.bodyInner 𝒳 X) (ℓ.bodyPieceRegions 𝒳 X σ).pair

/-- **The triples `σ = (σ₁, σ₂, σ₃)`** of the pieces of a term (Core `def:term-pieces`): sets of
cubes which are not inner. -/
def pieceTriples : Finset (Fin 3 → Finset (C.pi n ℓ.ord_le).Idx) :=
  Fintype.piFinset fun _ ↦ (univ.biUnion fun X : 𝒳 ↦ Cubes.enlargeIter 3 X.1)ᶜ.powerset

/-- The triples `σ` of the pieces on the body of `X` (Core `def:wilson-part`). -/
def bodyPieceTriples : Finset (Fin 3 → Finset (C.pi n ℓ.ord_le).Idx) :=
  Fintype.piFinset fun _ ↦ (univ.biUnion (ℓ.bodyInner 𝒳 X))ᶜ.powerset

/-- **The domains of the piece without parameters meet a component** (Core
`def:left-behind`(K1)); the last domain contains the others. -/
def MeetsComponent : Prop :=
  ∃ X ∈ 𝒳, (X ∩ (ℓ.pieceRegions 𝒳 D fun _ ↦ ∅).pair).Nonempty

variable {𝒳}

theorem empty_mem_pieceTriples : (fun _ ↦ ∅) ∈ ℓ.pieceTriples 𝒳 :=
  Fintype.mem_piFinset.2 fun _ ↦ empty_mem_powerset _

variable {X} in
theorem empty_mem_bodyPieceTriples : (fun _ ↦ ∅) ∈ ℓ.bodyPieceTriples 𝒳 X :=
  Fintype.mem_piFinset.2 fun _ ↦ empty_mem_powerset _

/-- **The bodies of two components are disjoint** (Core `def:wilson-part`), since the components are
free. -/
theorem AreSmallOld.disjoint_bodyCubes {P : OperationParams} (h𝒳 : ℓ.AreSmallOld P 𝒳)
    {X X' : Finset (C.pi n ℓ.ord_le).Idx} (hX : X ∈ 𝒳) (hX' : X' ∈ 𝒳) (hne : X' ≠ X) :
    Disjoint (ℓ.bodyCubes X 0) (ℓ.bodyCubes X' 0) := by
  have hw := P.three_le_width
  have hs := h𝒳 X hX
  have hs' := h𝒳 X' hX'
  refine disjoint_left.2 fun c hc hc' ↦ ?_
  have hx {A : Finset (C.pi n ℓ.ord_le).Idx} (hA : c ∈ ℓ.bodyCubes A 0) :
      (C.pi n ℓ.ord_le).centre c ∈ ℓ.componentNbhd A 2 := by
    obtain ⟨y, hy, hyc⟩ := CubeGrid.mem_meeting_iff_exists_cubeOf_eq.1 hA
    refine ((CubeGrid.isUnion_enlargeSites _ 2 _).of_dvd (C.pi_side_dvd_r ℓ.ord_le)) y hy ?_
    rw [hyc]
    exact CubeGrid.centre_mem_sites c
  have hx₁ := hx hc
  have hx₂ := hx hc'
  rw [componentNbhd, ← hs.unionSites_cover, CubeGrid.enlargeSites_unionSites] at hx₁
  rw [componentNbhd, ← hs'.unionSites_cover, CubeGrid.enlargeSites_unionSites] at hx₂
  exact disjoint_left.1 (hs.free X' hs'.mem_largeComponents hne)
    (Cubes.enlargeIter_mono_left (by omega) _ (CubeGrid.mem_unionSites.1 hx₁))
    (Cubes.enlargeIter_mono_left (by omega) _ (CubeGrid.mem_unionSites.1 hx₂))

end Index

/-! ### The values -/

/-- **The data from which `𝖥(Y_ι)` is assembled** (Core `def:left-behind`), at one pair and one
choice of the fields: the terms of the two actions, by any index `ι`, with their sets, and the
values of the terms. -/
structure LeftBehindValues (ℓ : Label C n) (ι : Type*) where
  /-- `𝒯_old ∩ 𝒯_new`. -/
  both : Finset ι
  /-- `𝒯_old \ 𝒯_new`. -/
  oldOnly : Finset ι
  /-- `𝒯_new \ 𝒯_old`. -/
  newOnly : Finset ι
  /-- The reading set `X'_♮` of a term of the old action. -/
  reading : ι → Finset (C.pi n ℓ.ord_le).Idx
  /-- The set `X'` in `π_n` of a term of the new action. -/
  newDomain : ι → Finset (C.pi n ℓ.ord_le).Idx
  /-- The reading set of a term of the new action. -/
  newReading : ι → Finset (C.pi n ℓ.ord_le).Idx
  /-- The term `T` of the old action at the third configuration of a chain. -/
  atChain : ι → ℓ.ChainRegions → ℓ.ChainParameters → ℂ
  /-- The term `T` of the new action at the pair; a cell term is read at the minimiser of the
  argument of the chain on given domains. -/
  atPair : ι → ℓ.ChainRegions → ℂ
  /-- The first summand `-A(g''_n(·)⁻²χ_𝖻, c₁)` of the Wilson part of `X` at the third configuration
  of a chain. -/
  innerAction : Finset (C.pi n ℓ.ord_le).Idx → ℓ.ChainRegions → ℓ.ChainParameters → ℂ
  /-- The Wilson part `𝖶_X(P; f; 1)`. -/
  wilson : Finset (C.pi n ℓ.ord_le).Idx → ℂ
  /-- The function `T_Δ = -A(g''_n(·)⁻²χ_Δ, ·)` of a cube `Δ` of `π_n` at the third configuration of
  a chain. -/
  cubeAction : (C.pi n ℓ.ord_le).Idx → ℓ.ChainRegions → ℓ.ChainParameters → ℂ
  /-- The cubes of `π_n` outside all the inner parts. -/
  outer : Finset (C.pi n ℓ.ord_le).Idx
  /-- The sum of the functions (K0), (K5), (K6) and (K7) of the component `X`. -/
  component : Finset (C.pi n ℓ.ord_le).Idx → ℂ

namespace LeftBehindValues

variable {ι : Type*} (𝔳 : ℓ.LeftBehindValues ι) (𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx))
  (Y : Finset (C.pi n ℓ.ord_le).Idx)

open Classical in
/-- The components whose body contains the reading set of `i`; there is at most one. -/
def bodiesOf (i : ι) : Finset (Finset (C.pi n ℓ.ord_le).Idx) :=
  𝒳.filter fun X ↦ 𝔳.reading i ⊆ ℓ.bodyCubes X 0

open Classical in
/-- The old terms in the body of `X`. -/
def inBody (X : Finset (C.pi n ℓ.ord_le).Idx) : Finset ι :=
  (𝔳.both ∪ 𝔳.oldOnly).filter fun i ↦ 𝔳.reading i ⊆ ℓ.bodyCubes X 0

/-- **The function `T_X`** (Core `def:left-behind`): the sum of the old terms in the body of `X` at
the third configuration, with the first summand of `𝖶_X`. -/
def bodyFunction (X : Finset (C.pi n ℓ.ord_le).Idx) (𝒴 : ℓ.ChainRegions)
    (t : ℓ.ChainParameters) : ℂ :=
  ∑ i ∈ 𝔳.inBody X, 𝔳.atChain i 𝒴 t + 𝔳.innerAction X 𝒴 t

open Classical in
/-- **The terms (K1)** of the index domain `Y` (Core `def:left-behind`). -/
def common : ℂ :=
  ∑ i ∈ 𝔳.both, if 𝔳.bodiesOf 𝒳 i = ∅ then
    ∑ σ ∈ (ℓ.pieceTriples 𝒳).filter (fun σ ↦ ℓ.pieceIndex 𝒳 (𝔳.reading i) σ = Y ∧
        ((σ = fun _ ↦ ∅) → ℓ.MeetsComponent 𝒳 (𝔳.reading i))),
      ℓ.pieceOf 𝒳 (𝔳.reading i) σ (𝔳.atChain i) -
    (if ℓ.MeetsComponent 𝒳 (𝔳.reading i) ∧
        ℓ.pieceIndex 𝒳 (𝔳.reading i) (fun _ ↦ ∅) = Y then
      𝔳.atPair i (ℓ.pieceRegions 𝒳 (𝔳.reading i) fun _ ↦ ∅) else 0)
  else ∑ X ∈ (𝔳.bodiesOf 𝒳 i).filter fun X ↦ ℓ.bodyCubes X 0 = Y,
    (𝔳.atChain i (ℓ.bodyRegions X) (ℓ.bodyOnes X) - 𝔳.atPair i (ℓ.bodyRegions X))

open Classical in
/-- **The terms (K2)** of the index domain `Y` (Core `def:left-behind`). -/
def old : ℂ :=
  ∑ i ∈ 𝔳.oldOnly, if 𝔳.bodiesOf 𝒳 i = ∅ then
    ∑ σ ∈ (ℓ.pieceTriples 𝒳).filter fun σ ↦ ℓ.pieceIndex 𝒳 (𝔳.reading i) σ = Y,
      ℓ.pieceOf 𝒳 (𝔳.reading i) σ (𝔳.atChain i)
  else ∑ X ∈ (𝔳.bodiesOf 𝒳 i).filter fun X ↦ ℓ.bodyCubes X 0 = Y,
    𝔳.atChain i (ℓ.bodyRegions X) (ℓ.bodyOnes X)

open Classical in
/-- **The terms (K3)** of the index domain `Y` (Core `def:left-behind`): `-T` for the terms of the
new action only whose set in `π_n` together with the components which it meets is `Y`. -/
def new : ℂ :=
  ∑ i ∈ 𝔳.newOnly.filter (fun i ↦ 𝔳.newDomain i ∪
      Cubes.meetingUnion (fun X : 𝒳 ↦ X.1) (fun X : 𝒳 ↦ X.1) (𝔳.newDomain i) = Y),
    -𝔳.atPair i (ℓ.pieceRegions 𝒳 (𝔳.newReading i) fun _ ↦ ∅)

open Classical in
/-- **The terms (K4)** of the index domain `Y` (Core `def:left-behind`): the Wilson part of `X` for
`Y = 𝖻_X`, the pieces with `σ ≠ ∅` of the functions `T_X`, and those of the functions `T_Δ`, which
have the reading set `Δ^∼`, of the cubes `Δ` outside the inner parts. -/
def wilsonTerm : ℂ :=
  ∑ X ∈ 𝒳.filter (fun X ↦ ℓ.bodyCubes X 0 = Y), 𝔳.wilson X +
  ∑ X ∈ 𝒳, ∑ σ ∈ (ℓ.bodyPieceTriples 𝒳 X).filter (fun σ ↦ ℓ.bodyPieceIndex 𝒳 X σ = Y ∧
      σ ≠ fun _ ↦ ∅), ℓ.bodyPieceOf 𝒳 X σ (𝔳.bodyFunction X) +
  ∑ Δ ∈ 𝔳.outer, ∑ σ ∈ (ℓ.pieceTriples 𝒳).filter (fun σ ↦
      ℓ.pieceIndex 𝒳 (Cubes.enlarge {Δ}) σ = Y ∧ σ ≠ fun _ ↦ ∅),
    ℓ.pieceOf 𝒳 (Cubes.enlarge {Δ}) σ (𝔳.cubeAction Δ)

open Classical in
/-- **The term `𝖥(Y_ι)` which the components leave behind** (Core `def:left-behind`): the sum of the
functions (K0)–(K7) with the index domain `Y`. -/
def term : ℂ :=
  𝔳.common 𝒳 Y + 𝔳.old 𝒳 Y + 𝔳.new 𝒳 Y + 𝔳.wilsonTerm 𝒳 Y +
    ∑ X ∈ 𝒳.filter (fun X ↦ ℓ.bodyCubes X 0 = Y), 𝔳.component X

/-- **The lumped term `𝖥_X`** of a component (Core `def:left-behind`): the sum of the terms `𝖥(Y_ι)`
with `Y_ι ⊂ 𝖻_X`. -/
def lumped (X : Finset (C.pi n ℓ.ord_le).Idx) : ℂ :=
  ∑ Y ∈ (ℓ.bodyCubes X 0).powerset, 𝔳.term 𝒳 Y

/-! ### The sum of all the terms -/

variable {𝔳 𝒳}

/-- The sum over the index domains of a function summed over the indices with that domain. -/
private theorem sum_sum_filter_and_eq {α β : Type*} [Fintype β] (s : Finset α) (g : α → β)
    (p : α → Prop) (f : α → ℂ) [∀ y, DecidablePred fun a ↦ g a = y ∧ p a] [DecidablePred p] :
    ∑ y, ∑ a ∈ s.filter (fun a ↦ g a = y ∧ p a), f a = ∑ a ∈ s.filter p, f a := by
  classical
  rw [← sum_fiberwise (s.filter p) g f]
  refine sum_congr rfl fun y _ ↦ ?_
  rw [filter_filter]
  exact sum_congr (filter_congr fun _ _ ↦ and_comm) fun _ _ ↦ rfl

/-- The sum over the index domains of a function summed over the indices with that domain. -/
private theorem sum_sum_filter_eq {α β : Type*} [Fintype β] (s : Finset α) (g : α → β)
    (f : α → ℂ) [∀ y, DecidablePred fun a ↦ g a = y] :
    ∑ y, ∑ a ∈ s.filter (fun a ↦ g a = y), f a = ∑ a ∈ s, f a := by
  classical
  refine Eq.trans (sum_congr rfl fun y _ ↦ ?_) (sum_fiberwise s g f)
  exact sum_congr (by ext; simp) fun _ _ ↦ rfl

/-- The sum over the nonempty triples. -/
private theorem sum_filter_ne_empty {α : Type*} {s : Finset (Fin 3 → Finset α)}
    (hs : (fun _ ↦ ∅) ∈ s) (f : (Fin 3 → Finset α) → ℂ)
    [DecidablePred fun σ : Fin 3 → Finset α ↦ σ ≠ fun _ ↦ ∅] :
    ∑ σ ∈ s.filter (fun σ ↦ σ ≠ fun _ ↦ ∅), f σ = ∑ σ ∈ s, f σ - f fun _ ↦ ∅ := by
  classical
  rw [eq_sub_iff_add_eq, ← sum_erase_add s f hs]
  exact congrArg (· + _) (sum_congr (by ext; simp [and_comm]) fun _ _ ↦ rfl)

variable {V V' : ι → ℂ} {w w' : Finset (C.pi n ℓ.ord_le).Idx → ℂ}
  {a a' : (C.pi n ℓ.ord_le).Idx → ℂ}

variable (𝔳 𝒳 V V' w w' a a') in
/-- **The values at the new background** (Core, the proof of `prop:r-local-terms`(i)): the values
`V` of the old terms and `V'` of the new ones, `w X` and `w' X` of the first summand of `𝖶_X` at the
old background and of its other summands, and `a Δ`, `a' Δ` of the action of a cube at the old and
the new background. -/
structure IsAtNewBackground : Prop where
  /-- The bodies of the components are disjoint. -/
  body_unique : ∀ i, i ∈ 𝔳.both ∨ i ∈ 𝔳.oldOnly → ∀ X ∈ 𝒳, ∀ X' ∈ 𝒳,
    𝔳.reading i ⊆ ℓ.bodyCubes X 0 → 𝔳.reading i ⊆ ℓ.bodyCubes X' 0 → X = X'
  /-- **The pieces of an old term add up to its value** (`lem:term-pieces`(i)). -/
  sum_pieces : ∀ i, i ∈ 𝔳.both ∨ i ∈ 𝔳.oldOnly → 𝔳.bodiesOf 𝒳 i = ∅ →
    ∑ σ ∈ ℓ.pieceTriples 𝒳, ℓ.pieceOf 𝒳 (𝔳.reading i) σ (𝔳.atChain i) = V i
  /-- The piece without parameters of a common term whose domains meet no component is the value of
  the new term (`prop:chain-real`). -/
  piece_empty : ∀ i ∈ 𝔳.both, 𝔳.bodiesOf 𝒳 i = ∅ → ¬ ℓ.MeetsComponent 𝒳 (𝔳.reading i) →
    ℓ.pieceOf 𝒳 (𝔳.reading i) (fun _ ↦ ∅) (𝔳.atChain i) = V' i
  /-- A common term in a body at the pair, a cell term with the chain of the body. -/
  atPair_body : ∀ i ∈ 𝔳.both, ∀ X ∈ 𝔳.bodiesOf 𝒳 i, 𝔳.atPair i (ℓ.bodyRegions X) = V' i
  /-- A common term whose domains meet a component at the pair, a cell term with the chain of the
  piece without parameters. -/
  atPair_piece : ∀ i ∈ 𝔳.both, 𝔳.bodiesOf 𝒳 i = ∅ → ℓ.MeetsComponent 𝒳 (𝔳.reading i) →
    𝔳.atPair i (ℓ.pieceRegions 𝒳 (𝔳.reading i) fun _ ↦ ∅) = V' i
  /-- A term of the new action only at the pair. -/
  atPair_new : ∀ i ∈ 𝔳.newOnly,
    𝔳.atPair i (ℓ.pieceRegions 𝒳 (𝔳.newReading i) fun _ ↦ ∅) = V' i
  /-- **The pieces of `T_X` add up to its value** (`lem:wilson-part`). -/
  sum_bodyPieces : ∀ X ∈ 𝒳, ∑ σ ∈ ℓ.bodyPieceTriples 𝒳 X,
    ℓ.bodyPieceOf 𝒳 X σ (𝔳.bodyFunction X) = ∑ i ∈ 𝔳.inBody X, V i + w X
  /-- The Wilson part is its first summand on the domains of the body and the others. -/
  wilson_eq : ∀ X ∈ 𝒳, 𝔳.wilson X = 𝔳.innerAction X (ℓ.bodyRegions X) (ℓ.bodyOnes X) + w' X
  /-- The pieces of the action of a cube outside the inner parts add up to its value. -/
  sum_cubePieces : ∀ Δ ∈ 𝔳.outer, ∑ σ ∈ ℓ.pieceTriples 𝒳,
    ℓ.pieceOf 𝒳 (Cubes.enlarge {Δ}) σ (𝔳.cubeAction Δ) = a Δ
  /-- The piece without parameters is the action at the new background: "it meets no component, by
  the margin of `R_n` cubes, and cancels the new action". -/
  cubePiece_empty : ∀ Δ ∈ 𝔳.outer,
    ℓ.pieceOf 𝒳 (Cubes.enlarge {Δ}) (fun _ ↦ ∅) (𝔳.cubeAction Δ) = a' Δ

theorem mem_bodiesOf {i : ι} {X : Finset (C.pi n ℓ.ord_le).Idx} :
    X ∈ 𝔳.bodiesOf 𝒳 i ↔ X ∈ 𝒳 ∧ 𝔳.reading i ⊆ ℓ.bodyCubes X 0 := by
  classical
  exact mem_filter

namespace IsAtNewBackground

variable (h : 𝔳.IsAtNewBackground 𝒳 V V' w w' a a')
include h

/-- The reading set of an old term lies in one body, if in any. -/
theorem bodiesOf_eq_singleton {i : ι} (hi : i ∈ 𝔳.both ∨ i ∈ 𝔳.oldOnly)
    {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : X ∈ 𝔳.bodiesOf 𝒳 i) : 𝔳.bodiesOf 𝒳 i = {X} :=
  eq_singleton_iff_unique_mem.2 ⟨hX, fun X' hX' ↦ h.body_unique i hi X' (mem_bodiesOf.1 hX').1 X
    (mem_bodiesOf.1 hX).1 (mem_bodiesOf.1 hX').2 (mem_bodiesOf.1 hX).2⟩

/-- The terms (K1) of all index domains. -/
theorem sum_common : ∑ Y, 𝔳.common 𝒳 Y = ∑ i ∈ 𝔳.both, ((if 𝔳.bodiesOf 𝒳 i = ∅ then V i else
    ∑ X ∈ 𝔳.bodiesOf 𝒳 i, 𝔳.atChain i (ℓ.bodyRegions X) (ℓ.bodyOnes X)) - V' i) := by
  classical
  unfold common
  rw [sum_comm]
  refine sum_congr rfl fun i hi ↦ ?_
  by_cases hb : 𝔳.bodiesOf 𝒳 i = ∅
  · simp only [hb, ite_true]
    rw [sum_sub_distrib, sum_sum_filter_and_eq]
    have hp := h.sum_pieces i (.inl hi) hb
    by_cases hm : ℓ.MeetsComponent 𝒳 (𝔳.reading i)
    · simp only [hm, implies_true, filter_true, true_and, sum_ite_eq, mem_univ, ite_true,
        h.atPair_piece i hi hb hm, hp]
    · simp only [hm, false_and, ite_false, sum_const_zero, sub_zero, imp_false]
      rw [← h.piece_empty i hi hb hm, ← hp]
      exact sum_filter_ne_empty empty_mem_pieceTriples _
  · obtain ⟨X, hX⟩ := nonempty_iff_ne_empty.2 hb
    simp only [hb, ite_false]
    rw [sum_sum_filter_eq, h.bodiesOf_eq_singleton (.inl hi) hX, sum_singleton, sum_singleton,
      h.atPair_body i hi X hX]

/-- The terms (K2) of all index domains. -/
theorem sum_old : ∑ Y, 𝔳.old 𝒳 Y = ∑ i ∈ 𝔳.oldOnly, if 𝔳.bodiesOf 𝒳 i = ∅ then V i else
    ∑ X ∈ 𝔳.bodiesOf 𝒳 i, 𝔳.atChain i (ℓ.bodyRegions X) (ℓ.bodyOnes X) := by
  classical
  unfold old
  rw [sum_comm]
  refine sum_congr rfl fun i hi ↦ ?_
  by_cases hb : 𝔳.bodiesOf 𝒳 i = ∅
  · simp only [hb, ite_true]
    rw [sum_sum_filter_eq, h.sum_pieces i (.inr hi) hb]
  · simp only [hb, ite_false]
    rw [sum_sum_filter_eq]

/-- The terms (K3) of all index domains. -/
theorem sum_new : ∑ Y, 𝔳.new 𝒳 Y = -∑ i ∈ 𝔳.newOnly, V' i := by
  classical
  unfold new
  rw [sum_sum_filter_eq, ← sum_neg_distrib]
  exact sum_congr rfl fun i hi ↦ by rw [h.atPair_new i hi]

/-- The terms (K4) of all index domains. -/
theorem sum_wilsonTerm {P : OperationParams} (h𝒳 : ℓ.AreSmallOld P 𝒳) :
    ∑ Y, 𝔳.wilsonTerm 𝒳 Y = ∑ X ∈ 𝒳, (∑ i ∈ 𝔳.inBody X, (V i -
      𝔳.atChain i (ℓ.bodyRegions X) (ℓ.bodyOnes X)) + w X + w' X) +
        ∑ Δ ∈ 𝔳.outer, (a Δ - a' Δ) := by
  classical
  unfold wilsonTerm
  rw [sum_add_distrib, sum_add_distrib, sum_sum_filter_eq, sum_comm (s := univ) (t := 𝒳),
    sum_comm (s := univ) (t := 𝔳.outer), ← sum_add_distrib]
  refine congrArg₂ (· + ·) (sum_congr rfl fun X hX ↦ ?_) (sum_congr rfl fun Δ hΔ ↦ ?_)
  · rw [sum_sum_filter_and_eq, sum_filter_ne_empty empty_mem_bodyPieceTriples,
      h.sum_bodyPieces X hX, h𝒳.bodyPieceOf_empty hX, bodyFunction, h.wilson_eq X hX,
      sum_sub_distrib]
    ring
  · rw [sum_sum_filter_and_eq, sum_filter_ne_empty empty_mem_pieceTriples,
      h.sum_cubePieces Δ hΔ, h.cubePiece_empty Δ hΔ]

/-- **The terms which the components leave behind add up to the difference of the exponents** (Core
`prop:r-local-terms`(i)): the old terms at the old background, less the new terms at the new one,
with the functions of the components, the Wilson parts and the actions of the cubes outside the
inner parts. -/
theorem sum_term {P : OperationParams} (h𝒳 : ℓ.AreSmallOld P 𝒳)
    (hdisj : Disjoint 𝔳.both 𝔳.oldOnly) :
    ∑ Y, 𝔳.term 𝒳 Y = ∑ i ∈ 𝔳.both, V i + ∑ i ∈ 𝔳.oldOnly, V i -
      (∑ i ∈ 𝔳.both, V' i + ∑ i ∈ 𝔳.newOnly, V' i) +
        ∑ X ∈ 𝒳, (w X + w' X + 𝔳.component X) + ∑ Δ ∈ 𝔳.outer, (a Δ - a' Δ) := by
  classical
  -- a term in a body is split between the bodies and their pieces
  have key (i : ι) (hi : i ∈ 𝔳.both ∨ i ∈ 𝔳.oldOnly) :
      (if 𝔳.bodiesOf 𝒳 i = ∅ then V i else
        ∑ X ∈ 𝔳.bodiesOf 𝒳 i, 𝔳.atChain i (ℓ.bodyRegions X) (ℓ.bodyOnes X)) +
      ∑ X ∈ 𝔳.bodiesOf 𝒳 i, (V i - 𝔳.atChain i (ℓ.bodyRegions X) (ℓ.bodyOnes X)) = V i := by
    by_cases hb : 𝔳.bodiesOf 𝒳 i = ∅
    · simp [hb]
    · obtain ⟨X, hX⟩ := nonempty_iff_ne_empty.2 hb
      rw [ite_eq_right hb, h.bodiesOf_eq_singleton hi hX, sum_singleton, sum_singleton]
      ring
  have hswap : ∑ X ∈ 𝒳, ∑ i ∈ 𝔳.inBody X, (V i -
      𝔳.atChain i (ℓ.bodyRegions X) (ℓ.bodyOnes X)) = ∑ i ∈ 𝔳.both ∪ 𝔳.oldOnly,
        ∑ X ∈ 𝔳.bodiesOf 𝒳 i, (V i - 𝔳.atChain i (ℓ.bodyRegions X) (ℓ.bodyOnes X)) :=
    sum_comm' fun X i ↦ by
      rw [mem_bodiesOf, inBody, mem_filter]
      tauto
  have hboth := sum_congr rfl fun i hi ↦ key i (.inl hi)
  have hold := sum_congr rfl fun i hi ↦ key i (.inr hi)
  rw [sum_add_distrib] at hboth hold
  unfold term
  rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, sum_add_distrib, sum_sum_filter_eq,
    h.sum_common, h.sum_old, h.sum_new, h.sum_wilsonTerm h𝒳]
  simp only [sum_add_distrib, sum_sub_distrib (f := fun i ↦ if 𝔳.bodiesOf 𝒳 i = ∅ then V i else
    ∑ X ∈ 𝔳.bodiesOf 𝒳 i, 𝔳.atChain i (ℓ.bodyRegions X) (ℓ.bodyOnes X))]
  rw [hswap, sum_union hdisj, ← hboth, ← hold]
  ring

end IsAtNewBackground

end LeftBehindValues

end Label

end CoreLean.WilsonLoop
