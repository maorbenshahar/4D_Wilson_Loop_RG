import CoreLean.WilsonLoop.Core.FamilyWord
import CoreLean.WilsonLoop.ForMathlib.Analysis.Normed.Module.PiTensorProduct.ReindexOver

/-!
# The word of a family with arbitrary insertions: the collapsed loops and the splitting

The word of a family `𝔅` of groups has two forms (`Core/FamilyWord.lean`): the word of the loops
with the intervals of the members collapsed, at the transports `1` between the places, whose
factors are the transports along the free bonds and the insertions of the members
(`familyFactors`, on their places `familyFactorPlaces`), and [WL]'s word, in which the transports
along the arcs outside the intervals alternate with the operators at the intervals, at the places
of the splitting of the loops at the intervals (`CyclicArc.IsDisjointArcs.arcSplitting`).  The two
agree for elementary insertions (`IsArcFamily.familyLoopsWord_one_tprod_collapsedFactor`).  This
file extends the identity to arbitrary insertions `Y_W` ([WL] `sec:dressed-loops`(b), (c): "the word
of a family with arbitrary insertions is defined from it by multilinearity").

The places of the splitting on the loop `c` are the arcs of `𝓘` on it, in order (`arcsOn 𝓘 c`); the
place `p` carries the arc `CyclicArc.arcAt 𝓘 p`, and these are all the arcs of `𝓘`, each once.  An
insertion of a member `W` is a tensor `Y_W ∈ ⨂_{I ∈ 𝓘(W)} 𝒜_I` on its intervals ([WL]
`sec:dressed-loops`(b)).  In [WL]'s word it sits on the places which carry the intervals of `W`
(`intervalPlaces`, in bijection with them by `IsArcFamily.arcAtEquiv`); on the collapsed loops, on
the places which lead at their first places (`IsArcFamily.collapsedIntervalPlaceEquiv`), each of
which stands for its interval (`IsArcFamily.leadArcAt_collapsedIntervalPlaceEquiv`).  The tensor
is read on either set of places along these equivalences (`IsArcFamily.intervalInsertion`,
`IsArcFamily.collapsedInsertion`, instances of `PiTensorProduct.reindexOver`, the factor at a place
being an operator on the space of its loop), which preserve the projective norms
(`IsArcFamily.norm_factorTensor_inr`).  The word of the collapsed loops at the transports along the
free bonds and at the insertions is [WL]'s word at the insertions
(`IsArcFamily.familyLoopsWord_one_factorTensor`).

## Main definitions

* `CoreLean.WilsonLoop.CyclicArc.arcAt`: the arc at a place of the splitting;
  `CoreLean.WilsonLoop.CyclicArc.leadArcAt`: the arc which a place of the collapsed sequences
  stands for.
* `CoreLean.WilsonLoop.intervalPlaces`: the places of the intervals of a member in [WL]'s word.
* `CoreLean.WilsonLoop.IsArcFamily.intervalIndexedPartition`: they partition the places of the
  splitting.
* `CoreLean.WilsonLoop.IsArcFamily.arcAtEquiv`: the places of the intervals of a member in [WL]'s
  word are its intervals.
* `CoreLean.WilsonLoop.IsArcFamily.intervalInsertion`,
  `CoreLean.WilsonLoop.IsArcFamily.collapsedInsertion`: an insertion `Y_W ∈ ⨂_{I ∈ 𝓘(W)} 𝒜_I` read
  on the places of [WL]'s word and on the places of the collapsed loops, isometrically.
* `CoreLean.WilsonLoop.IsArcFamily.factorTensor`: the factors of the word of the collapsed loops,
  from the transports along the free bonds and the insertions.

## Main statements

* `CoreLean.WilsonLoop.CyclicArc.arcAt_injective`,
  `CoreLean.WilsonLoop.CyclicArc.IsDisjointArcs.exists_arcAt_eq`: the places of the splitting
  carry the arcs of `𝓘`, each once.
* `CoreLean.WilsonLoop.IsArcFamily.leadArcAt_collapsedIntervalPlaceEquiv`: the place of an interval
  on the collapsed loops stands for the interval.
* `CoreLean.WilsonLoop.IsArcFamily.factorTensor_tprod`: at elementary tensors the factors are
  those of `collapsedFactor`; `CoreLean.WilsonLoop.IsArcFamily.norm_factorTensor_inr`: the
  insertions keep their projective norms.
* `CoreLean.WilsonLoop.IsArcFamily.familyLoopsWord_one_factorTensor`: **the word of the collapsed
  loops is [WL]'s word**, for arbitrary insertions ([WL] `sec:dressed-loops`(c)).

## Implementation notes

* The insertions are indexed by the intervals, `Y : ∀ W : 𝔅, ⨂[𝕜] I : ints W, 𝒜 I.1.1`, as in
  [WL]: their type depends on the member alone, not on the family, and the same insertion serves
  every family which contains its member.  The words `familyLoopsWord` take tensors on the places
  of the words; `IsArcFamily.intervalInsertion` and `IsArcFamily.collapsedInsertion` put them there.
* The factor at an interval is an operator on the space of its loop, so the tensors are moved
  along equivalences of places which keep the loop, through the arcs which the places carry
  (`PiTensorProduct.reindexOver` over the base of the arcs): no cast appears in the statements.

## References

* [WL] (`WILSON_LOOPS_CONTINUUM_LIMIT.tex`), Section `sec:dressed-loops`(a)–(c),
  `eq:projective-norm`; Section `sec:localisation-expansion`, `lem:word-expansion`.
-/

open Finset PiTensorProduct

open scoped TensorProduct

namespace CoreLean.WilsonLoop

namespace CyclicArc

variable {κ : Type*} [DecidableEq κ] {P : κ → ℕ} (𝓘 : Finset (Σ c, CyclicArc (P c)))

/-- **The arc at a place of the splitting**: the place `p = (c, j)` carries the `j`-th arc of `𝓘`
on the sequence `c`. -/
noncomputable def arcAt (p : Σ c, Fin (arcsOn 𝓘 c).length) : Σ c, CyclicArc (P c) :=
  ⟨p.1, (arcsOn 𝓘 p.1)[p.2]⟩

/-- **The arc which a place of the collapsed sequences stands for**: the arc of `𝓘` which begins
at its leading position, or the arc of that position alone. -/
noncomputable def leadArcAt (i : Σ c, Fin (heads 𝓘 c).length) : Σ c, CyclicArc (P c) :=
  ⟨i.1, leadArc 𝓘 i.1 (heads 𝓘 i.1)[i.2]⟩

@[simp]
theorem arcAt_fst (p : Σ c, Fin (arcsOn 𝓘 c).length) : (arcAt 𝓘 p).1 = p.1 :=
  rfl

@[simp]
theorem leadArcAt_fst (i : Σ c, Fin (heads 𝓘 c).length) : (leadArcAt 𝓘 i).1 = i.1 :=
  rfl

variable {𝓘}

/-- **Distinct places of the splitting carry distinct arcs.** -/
theorem arcAt_injective : Function.Injective (arcAt 𝓘) := by
  rintro ⟨c, j⟩ ⟨c', j'⟩ h
  simp only [arcAt, Sigma.mk.inj_iff] at h
  obtain ⟨rfl, h⟩ := h
  rw [Fin.ext ((nodup_arcsOn c).getElem_inj_iff.1 (eq_of_heq h))]

/-- The places of the splitting carry arcs of `𝓘`. -/
theorem IsDisjointArcs.arcAt_mem (h : IsDisjointArcs 𝓘) (p : Σ c, Fin (arcsOn 𝓘 c).length) :
    arcAt 𝓘 p ∈ 𝓘 :=
  h.mem_arcsOn.1 (List.getElem_mem _)

/-- **Every arc of `𝓘` is carried by a place of the splitting.** -/
theorem IsDisjointArcs.exists_arcAt_eq (h : IsDisjointArcs 𝓘) {I : Σ c, CyclicArc (P c)}
    (hI : I ∈ 𝓘) : ∃ p, arcAt 𝓘 p = I := by
  obtain ⟨c, a⟩ := I
  obtain ⟨j, hj, he⟩ := List.getElem_of_mem (h.mem_arcsOn.2 hI)
  exact ⟨⟨c, ⟨j, hj⟩⟩, by rw [← he]; rfl⟩

/-- **A family of values at the places of the splitting is the restriction of a family of values
at the arcs**, the places carrying distinct arcs. -/
theorem exists_comp_arcAt_eq {𝒳 : κ → Type*} [∀ c, Nonempty (𝒳 c)]
    (A : ∀ p : Σ c, Fin (arcsOn 𝓘 c).length, 𝒳 p.1) :
    ∃ B : ∀ I : Σ c, CyclicArc (P c), 𝒳 I.1, ∀ p, B (arcAt 𝓘 p) = A p := by
  refine ⟨fun I ↦ if hI : I.2 ∈ arcsOn 𝓘 I.1 then
    A ⟨I.1, (List.Nodup.getEquiv _ (nodup_arcsOn I.1)).symm ⟨I.2, hI⟩⟩ else Classical.arbitrary _,
    fun ⟨c, j⟩ ↦ ?_⟩
  refine (dite_eq_left (List.getElem_mem _)).trans ?_
  have hj : (List.Nodup.getEquiv _ (nodup_arcsOn c)).symm
      ⟨(arcsOn 𝓘 c)[j], List.getElem_mem _⟩ = j := (Equiv.symm_apply_eq _).2 rfl
  change A ⟨c, (List.Nodup.getEquiv _ (nodup_arcsOn c)).symm
    ⟨(arcsOn 𝓘 c)[j], List.getElem_mem _⟩⟩ = A ⟨c, j⟩
  rw [hj]

omit [DecidableEq κ] in
/-- **The arc of the first position of an arc of `𝓘`** is that arc. -/
theorem IsDisjointArcs.leadArc_start (h : IsDisjointArcs 𝓘) {c : κ} {a : CyclicArc (P c)}
    (ha : ⟨c, a⟩ ∈ 𝓘) : leadArc 𝓘 c a.start = a := by
  simp [leadArc, h.collapsedToken_start ha]

/-- **A place of the collapsed sequences which leads at the first place of an arc of `𝓘` stands
for that arc.** -/
theorem IsDisjointArcs.leadArcAt_eq (h : IsDisjointArcs 𝓘) {I : Σ c, CyclicArc (P c)}
    (hI : I ∈ 𝓘) {i : Σ c, Fin (heads 𝓘 c).length} (hi : headPlace 𝓘 i = head I) :
    leadArcAt 𝓘 i = I := by
  obtain ⟨c, a⟩ := I
  obtain ⟨c', i⟩ := i
  simp only [headPlace, head_mk, Sigma.mk.inj_iff] at hi
  obtain ⟨rfl, hi⟩ := hi
  rw [leadArcAt, ← h.leadArc_start hI]
  exact congrArg (fun p ↦ (⟨c', leadArc 𝓘 c' p⟩ : Σ c, CyclicArc (P c))) (eq_of_heq hi)

section Factor

variable {β : Type*} {γ : κ → List β} {𝒳 : κ → Type*} {𝓘 : Finset (Σ c, CyclicArc (γ c).length)}
  (u : ∀ c, β → 𝒳 c) (B : ∀ I : Σ c, CyclicArc (γ c).length, 𝒳 I.1)

/-- At a place which stands for an arc, the factor of `collapsedFactor` is the value of the arc. -/
theorem collapsedFactor_of_collapsedToken_eq_inr {c : κ} {i : Fin (heads 𝓘 c).length}
    {a : CyclicArc (γ c).length} (ht : collapsedToken 𝓘 c (heads 𝓘 c)[i] = .inr a) :
    collapsedFactor 𝓘 u B ⟨c, i⟩ = B (leadArcAt 𝓘 ⟨c, i⟩) := by
  simp only [collapsedFactor, leadArcAt, leadArc]
  generalize collapsedToken 𝓘 c (heads 𝓘 c)[i] = t at ht ⊢
  subst ht
  rfl

end Factor

end CyclicArc

/-! ### The places of the intervals of a member in [WL]'s word -/

section Places

open CyclicArc

variable {κ : Type*} [Fintype κ] [DecidableEq κ] {P : κ → ℕ} {Q : Type*}
  (ints : Q → Finset (Σ c, CyclicArc (P c))) (𝔅 : Finset Q)

/-- **The places of the intervals of a member in [WL]'s word** ([WL] `sec:dressed-loops`(c)): the
places of the splitting of the loops at the intervals of `𝔅` which carry an interval of `W`. -/
noncomputable def intervalPlaces (W : Q) : Finset (Σ c, Fin (arcsOn (𝔅.biUnion ints) c).length) :=
  univ.filter fun p ↦ arcAt _ p ∈ ints W

variable {ints 𝔅}

@[simp]
theorem mem_intervalPlaces {W : Q} {p : Σ c, Fin (arcsOn (𝔅.biUnion ints) c).length} :
    p ∈ intervalPlaces ints 𝔅 W ↔ arcAt _ p ∈ ints W := by
  simp [intervalPlaces]

/-- **The places of the intervals of the members partition the places of the splitting**: the
index data of [WL]'s word of the family (`familyLoopsWord`). -/
noncomputable def IsArcFamily.intervalIndexedPartition (h : IsArcFamily ints 𝔅) :
    IndexedPartition fun W : 𝔅 ↦
      (intervalPlaces ints 𝔅 W : Set (Σ c, Fin (arcsOn (𝔅.biUnion ints) c).length)) :=
  .mk' _ (fun W W' hne ↦ Set.disjoint_left.2 fun p hp hp' ↦ disjoint_left.1
      (h.pairwiseDisjoint_ints W.2 W'.2 fun he ↦ hne (Subtype.ext he)) (mem_intervalPlaces.1 hp)
      (mem_intervalPlaces.1 hp'))
    (fun W ↦ by
      obtain ⟨I, hI⟩ := h.nonempty W W.2
      obtain ⟨p, hp⟩ := h.isDisjointArcs.exists_arcAt_eq (mem_biUnion.2 ⟨W, W.2, hI⟩)
      exact ⟨p, mem_coe.2 (mem_intervalPlaces.2 (hp ▸ hI))⟩)
    fun p ↦ by
      obtain ⟨W, hW, hp⟩ := mem_biUnion.1 (h.isDisjointArcs.arcAt_mem p)
      exact ⟨⟨W, hW⟩, mem_coe.2 (mem_intervalPlaces.2 hp)⟩

/-- **The places of the intervals of a member are its intervals.** -/
noncomputable def IsArcFamily.arcAtEquiv (h : IsArcFamily ints 𝔅) {W : Q} (hW : W ∈ 𝔅) :
    intervalPlaces ints 𝔅 W ≃ ints W :=
  .ofBijective (fun p ↦ ⟨arcAt _ p.1, mem_intervalPlaces.1 p.2⟩)
    ⟨fun _ _ he ↦ Subtype.ext (arcAt_injective congr($he.1)), fun I ↦ by
      obtain ⟨p, hp⟩ := h.isDisjointArcs.exists_arcAt_eq (mem_biUnion.2 ⟨W, hW, I.2⟩)
      exact ⟨⟨p, mem_intervalPlaces.2 (hp ▸ I.2)⟩, Subtype.ext hp⟩⟩

@[simp]
theorem IsArcFamily.coe_arcAtEquiv (h : IsArcFamily ints 𝔅) {W : Q} (hW : W ∈ 𝔅)
    (p : intervalPlaces ints 𝔅 W) : (h.arcAtEquiv hW p : Σ c, CyclicArc (P c)) =
      arcAt _ p.1 :=
  rfl

/-- **The place of an interval in [WL]'s word carries the interval.** -/
@[simp]
theorem IsArcFamily.arcAt_arcAtEquiv_symm (h : IsArcFamily ints 𝔅) {W : Q} (hW : W ∈ 𝔅)
    (I : ints W) : arcAt _ ((h.arcAtEquiv hW).symm I).1 = I :=
  congrArg Subtype.val ((h.arcAtEquiv hW).apply_symm_apply I)

/-- **The place of an interval on the collapsed loops stands for the interval.** -/
@[simp]
theorem IsArcFamily.leadArcAt_collapsedIntervalPlaceEquiv (h : IsArcFamily ints 𝔅) {W : Q}
    (hW : W ∈ 𝔅) (I : ints W) : leadArcAt _ (h.collapsedIntervalPlaceEquiv hW I).1 = I :=
  h.isDisjointArcs.leadArcAt_eq (mem_biUnion.2 ⟨W, hW, I.2⟩)
    (h.headPlace_collapsedIntervalPlaceEquiv hW I)

end Places

/-! ### The insertions on the places of the words -/

section Insertions

open CyclicArc

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {κ : Type*} [Fintype κ] [DecidableEq κ]
  {P : κ → ℕ} {𝒜 : κ → Type*} [∀ c, SeminormedAddCommGroup (𝒜 c)] [∀ c, NormedSpace 𝕜 (𝒜 c)]
  {Q : Type*} {ints : Q → Finset (Σ c, CyclicArc (P c))} {𝔅 : Finset Q}

variable (𝕜 𝒜) in
/-- **An insertion on the places of its intervals in [WL]'s word**: a tensor
`Y_W ∈ ⨂_{I ∈ 𝓘(W)} 𝒜_I` on the intervals of a member, read on the places of the splitting which
carry them (`IsArcFamily.arcAtEquiv`), with the same projective norm. -/
noncomputable def IsArcFamily.intervalInsertion (h : IsArcFamily ints 𝔅) {W : Q} (hW : W ∈ 𝔅) :
    (⨂[𝕜] I : ints W, 𝒜 I.1.1) ≃ₗᵢ[𝕜] ⨂[𝕜] p : intervalPlaces ints 𝔅 W, 𝒜 p.1.1 :=
  reindexOverIsometry 𝕜 (fun I : Σ c, CyclicArc (P c) ↦ 𝒜 I.1) (f := fun I : ints W ↦ I.1)
    (g := fun p : intervalPlaces ints 𝔅 W ↦ arcAt (𝔅.biUnion ints) p.1) (h.arcAtEquiv hW).symm
    (h.arcAt_arcAtEquiv_symm hW)

variable (𝕜 𝒜) in
/-- **An insertion on the places of its intervals on the collapsed loops**: a tensor
`Y_W ∈ ⨂_{I ∈ 𝓘(W)} 𝒜_I` on the intervals of a member, read on the places of the collapsed loops
which lead at their first places (`IsArcFamily.collapsedIntervalPlaceEquiv`), with the same
projective norm. -/
noncomputable def IsArcFamily.collapsedInsertion (h : IsArcFamily ints 𝔅) {W : Q} (hW : W ∈ 𝔅) :
    (⨂[𝕜] I : ints W, 𝒜 I.1.1) ≃ₗᵢ[𝕜] ⨂[𝕜] i : familyFactorPlaces ints 𝔅 (.inr W), 𝒜 i.1.1 :=
  reindexOverIsometry 𝕜 (fun I : Σ c, CyclicArc (P c) ↦ 𝒜 I.1) (f := fun I : ints W ↦ I.1)
    (g := fun i : familyFactorPlaces ints 𝔅 (.inr W) ↦ leadArcAt (𝔅.biUnion ints) i.1)
    (h.collapsedIntervalPlaceEquiv hW) (h.leadArcAt_collapsedIntervalPlaceEquiv hW)

/-- **An insertion on [WL]'s places at elementary tensors**: `⨂ₜ_I B_I ↦ ⨂ₜ_p B_{I_p}`. -/
@[simp]
theorem IsArcFamily.intervalInsertion_tprod (h : IsArcFamily ints 𝔅) {W : Q} (hW : W ∈ 𝔅)
    (B : ∀ I : Σ c, CyclicArc (P c), 𝒜 I.1) :
    h.intervalInsertion 𝕜 𝒜 hW (⨂ₜ[𝕜] I : ints W, B I.1) =
      ⨂ₜ[𝕜] p : intervalPlaces ints 𝔅 W, B (arcAt _ p.1) :=
  reindexOver_tprod (R := 𝕜) (s := fun I : Σ c, CyclicArc (P c) ↦ 𝒜 I.1)
    (f := fun I : ints W ↦ I.1) (g := fun p : intervalPlaces ints 𝔅 W ↦ arcAt (𝔅.biUnion ints) p.1)
    (h.arcAtEquiv hW).symm (h.arcAt_arcAtEquiv_symm hW) B

/-- **An insertion read back from [WL]'s places at elementary tensors**:
`⨂ₜ_p B_{I_p} ↦ ⨂ₜ_I B_I`. -/
@[simp]
theorem IsArcFamily.intervalInsertion_symm_tprod (h : IsArcFamily ints 𝔅) {W : Q} (hW : W ∈ 𝔅)
    (B : ∀ I : Σ c, CyclicArc (P c), 𝒜 I.1) :
    (h.intervalInsertion 𝕜 𝒜 hW).symm (⨂ₜ[𝕜] p : intervalPlaces ints 𝔅 W, B (arcAt _ p.1)) =
      ⨂ₜ[𝕜] I : ints W, B I.1 :=
  (LinearIsometryEquiv.symm_apply_eq _).2 (h.intervalInsertion_tprod hW B).symm

/-- **An insertion on the collapsed loops at elementary tensors**: `⨂ₜ_I B_I ↦ ⨂ₜ_i B_{I_i}`, the
place `i` of the collapsed loops standing for the interval `I_i`. -/
@[simp]
theorem IsArcFamily.collapsedInsertion_tprod (h : IsArcFamily ints 𝔅) {W : Q} (hW : W ∈ 𝔅)
    (B : ∀ I : Σ c, CyclicArc (P c), 𝒜 I.1) :
    h.collapsedInsertion 𝕜 𝒜 hW (⨂ₜ[𝕜] I : ints W, B I.1) =
      ⨂ₜ[𝕜] i : familyFactorPlaces ints 𝔅 (.inr W), B (leadArcAt _ i.1) :=
  reindexOver_tprod (R := 𝕜) (s := fun I : Σ c, CyclicArc (P c) ↦ 𝒜 I.1)
    (f := fun I : ints W ↦ I.1)
    (g := fun i : familyFactorPlaces ints 𝔅 (.inr W) ↦ leadArcAt (𝔅.biUnion ints) i.1)
    (h.collapsedIntervalPlaceEquiv hW) (h.leadArcAt_collapsedIntervalPlaceEquiv hW) B

end Insertions

/-! ### The factors of the word of the collapsed loops -/

section Factors

open CyclicArc

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {κ : Type*} [Fintype κ] [DecidableEq κ]
  {β : Type*} {γ : κ → List β} {𝒜 : κ → Type*} [∀ c, NormedRing (𝒜 c)]
  [∀ c, NormedAlgebra 𝕜 (𝒜 c)] {Q : Type*} {ints : Q → Finset (Σ c, CyclicArc (γ c).length)}
  {𝔅 : Finset Q}

/-- **The factors of the word of the collapsed loops** ([WL] `sec:dressed-loops`(c)): at a free
place, the transport `u` of the bond there; at a member `W`, its insertion
`Y_W ∈ ⨂_{I ∈ 𝓘(W)} 𝒜_I` ([WL] `sec:dressed-loops`(b)), on its places on the collapsed loops. -/
noncomputable def IsArcFamily.factorTensor (h : IsArcFamily ints 𝔅) (u : ∀ c, β → 𝒜 c)
    (Y : ∀ W : 𝔅, ⨂[𝕜] I : ints W, 𝒜 I.1.1) :
    ∀ a : familyFactors ints 𝔅, ⨂[𝕜] i : familyFactorPlaces ints 𝔅 a, 𝒜 i.1.1
  | ⟨.inl _, _⟩ => ⨂ₜ[𝕜] i, u i.1.1 ((γ i.1.1).get (heads _ i.1.1)[i.1.2])
  | ⟨.inr _, hW⟩ => h.collapsedInsertion 𝕜 𝒜 (inr_mem_familyFactors.1 hW)
      (Y ⟨_, inr_mem_familyFactors.1 hW⟩)

/-- At a member, the factor is its insertion, on its places on the collapsed loops. -/
theorem IsArcFamily.factorTensor_inr (h : IsArcFamily ints 𝔅) (u : ∀ c, β → 𝒜 c)
    (Y : ∀ W : 𝔅, ⨂[𝕜] I : ints W, 𝒜 I.1.1) {W : Q} (hW : W ∈ 𝔅) :
    h.factorTensor u Y ⟨.inr W, inr_mem_familyFactors.2 hW⟩ =
      h.collapsedInsertion 𝕜 𝒜 hW (Y ⟨W, hW⟩) :=
  rfl

/-- **The insertions keep their projective norms** ([WL] `eq:projective-norm`). -/
@[simp]
theorem IsArcFamily.norm_factorTensor_inr (h : IsArcFamily ints 𝔅) (u : ∀ c, β → 𝒜 c)
    (Y : ∀ W : 𝔅, ⨂[𝕜] I : ints W, 𝒜 I.1.1) {W : Q} (hW : W ∈ 𝔅) :
    ‖h.factorTensor u Y ⟨.inr W, inr_mem_familyFactors.2 hW⟩‖ = ‖Y ⟨W, hW⟩‖ :=
  (h.collapsedInsertion 𝕜 𝒜 hW).norm_map _

/-- **The factors depend on one insertion at a time**: changing the insertion of `W` changes the
factor of `W` alone. -/
theorem IsArcFamily.factorTensor_update [DecidableEq 𝔅] [DecidableEq (familyFactors ints 𝔅)]
    (h : IsArcFamily ints 𝔅) (u : ∀ c, β → 𝒜 c) (Y : ∀ W : 𝔅, ⨂[𝕜] I : ints W, 𝒜 I.1.1) (W : 𝔅)
    (y : ⨂[𝕜] I : ints W, 𝒜 I.1.1) :
    h.factorTensor u (Function.update Y W y) = Function.update (h.factorTensor u Y)
      ⟨.inr W.1, inr_mem_familyFactors.2 W.2⟩ (h.collapsedInsertion 𝕜 𝒜 W.2 y) := by
  obtain ⟨W, hW⟩ := W
  funext ⟨a, ha⟩
  rcases a with x | W'
  · rw [Function.update_of_ne (by simp)]
    rfl
  · by_cases hWW : W' = W
    · subst hWW
      simp only [Function.update_self]
      exact congrArg (h.collapsedInsertion 𝕜 𝒜 hW) (Function.update_self ..)
    · rw [Function.update_of_ne (by simp [hWW])]
      exact congrArg (h.collapsedInsertion 𝕜 𝒜 _) (Function.update_of_ne (by simp [hWW]) ..)

/-- **The factors at elementary insertions** are those of `collapsedFactor`: for insertions
`Y_W = ⨂ₜ_I B_I` of the operators `B I` at the intervals, the factors are the elementary tensors
of the transports at the free places and of the operators at the places of the intervals. -/
theorem IsArcFamily.factorTensor_tprod (h : IsArcFamily ints 𝔅) (u : ∀ c, β → 𝒜 c)
    (B : ∀ I : Σ c, CyclicArc (γ c).length, 𝒜 I.1) :
    h.factorTensor u (fun W ↦ ⨂ₜ[𝕜] I : ints W, B I.1) =
      fun a : familyFactors ints 𝔅 ↦
        ⨂ₜ[𝕜] i : familyFactorPlaces ints 𝔅 a, collapsedFactor _ u B i.1 := by
  funext ⟨a, ha⟩
  rcases a with x | W
  · refine congrArg (PiTensorProduct.tprod 𝕜) (funext fun i ↦ ?_)
    obtain ⟨⟨c, i⟩, hi⟩ := i
    have hx := inl_mem_familyFactors.1 ha
    rw [← mem_familyFactorPlaces_inl.1 hi] at hx
    exact (h.isDisjointArcs.collapsedFactor_of_notMem u B hx).symm
  · have hW := inr_mem_familyFactors.1 ha
    change h.collapsedInsertion 𝕜 𝒜 hW _ = _
    refine (h.collapsedInsertion_tprod hW B).trans
      (congrArg (PiTensorProduct.tprod 𝕜) (funext fun i ↦ ?_))
    obtain ⟨⟨c, i⟩, hi⟩ := i
    obtain ⟨I, hI, he⟩ := mem_familyFactorPlaces_inr.1 hi
    have hI' : I ∈ 𝔅.biUnion ints := mem_biUnion.2 ⟨W, hW, hI⟩
    obtain ⟨c', a⟩ := I
    simp only [headPlace, head_mk, Sigma.mk.inj_iff] at he
    obtain ⟨rfl, he⟩ := he
    refine (collapsedFactor_of_collapsedToken_eq_inr (a := a) u B ?_).symm
    rw [show (heads (𝔅.biUnion ints) c')[i] = a.start from (eq_of_heq he).symm]
    exact h.isDisjointArcs.collapsedToken_start hI'

end Factors

/-! ### The word of a family with arbitrary insertions -/

section Word

open CyclicArc

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {κ : Type*} [Fintype κ] [DecidableEq κ]
  {β : Type*} {γ : κ → List β} {𝒜 : κ → Type*} [∀ c, NormedRing (𝒜 c)]
  [∀ c, NormedAlgebra 𝕜 (𝒜 c)] {Q : Type*} {ints : Q → Finset (Σ c, CyclicArc (γ c).length)}
  {𝔅 : Finset Q}

/-- **The word of the collapsed loops is [WL]'s word, for arbitrary insertions**
([WL] `sec:dressed-loops`(c): the word of a family with elementary insertions is linear in each
factor, and the word of a family with arbitrary insertions is defined from it by multilinearity):
the word of the loops with the intervals of the members collapsed, at the transports `1` between
the places and at the factors `factorTensor` (the transport `u` of the bond at a free place, the
insertion `Y_W ∈ ⨂_{I ∈ 𝓘(W)} 𝒜_I` at the places of a member), is the word of the family at the
transports along the arcs outside the intervals of the splitting of the loops at the intervals,
at the insertions `Y_W` read on the places of their intervals (`IsArcFamily.intervalInsertion`). -/
theorem IsArcFamily.familyLoopsWord_one_factorTensor (h : IsArcFamily ints 𝔅)
    (τ : ∀ c, 𝒜 c →L[𝕜] 𝕜) (u : ∀ c, β → 𝒜 c) (Y : ∀ W : 𝔅, ⨂[𝕜] I : ints W, 𝒜 I.1.1) :
    familyLoopsWord τ 1 (familyFactorPlaces ints 𝔅) (familyFactors ints 𝔅) (h.factorTensor u Y) =
      familyLoopsWord τ (fun c j ↦ (((h.isDisjointArcs.arcSplitting c).arc j).map (u c)).prod)
        (intervalPlaces ints 𝔅) 𝔅 fun W ↦ h.intervalInsertion 𝕜 𝒜 W.2 (Y W) := by
  classical
  let ι W := (h.intervalInsertion 𝕜 𝒜 (Subtype.prop W)).symm
  let w : (Π W : 𝔅, ⨂[𝕜] p : intervalPlaces ints 𝔅 W, 𝒜 p.1.1) →ₘₗ[𝕜] 𝕜 :=
    { toFun Z := familyLoopsWord τ 1 _ _ (h.factorTensor u fun W ↦ ι W (Z W))
      map_update_add' Z W y y' := by
        simp only [Function.apply_update (fun W ↦ ⇑(ι W)), h.factorTensor_update, map_add,
          ContinuousMultilinearMap.map_update_add]
      map_update_smul' Z W r y := by
        simp only [Function.apply_update (fun W ↦ ⇑(ι W)), h.factorTensor_update, map_smul,
          ContinuousMultilinearMap.map_update_smul, RingHom.id_apply] }
  have hw := eq_toMultilinearMap_familyLoopsWord_of_tprod (w := w) τ _
    h.intervalIndexedPartition fun A ↦ by
      obtain ⟨B, hB⟩ := exists_comp_arcAt_eq (𝓘 := 𝔅.biUnion ints) A
      obtain rfl : A = fun p ↦ B (arcAt _ p) := funext fun p ↦ (hB p).symm
      refine Eq.trans ?_ (h.familyLoopsWord_one_tprod_collapsedFactor τ u B)
      simp only [w, ι, MultilinearMap.coe_mk, intervalInsertion_symm_tprod, h.factorTensor_tprod]
  refine Eq.trans ?_ congr($hw fun W ↦ h.intervalInsertion 𝕜 𝒜 W.2 (Y W))
  simp only [w, ι, MultilinearMap.coe_mk, LinearIsometryEquiv.symm_apply_apply]

end Word

end CoreLean.WilsonLoop
