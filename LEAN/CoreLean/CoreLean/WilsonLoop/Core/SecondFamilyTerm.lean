module

public import CoreLean.WilsonLoop.Core.EffectiveTerms
public import CoreLean.WilsonLoop.Core.FinerSmoothPair
public import CoreLean.WilsonLoop.Core.PairAnalytic

/-!
# The second family in trivial coordinates — Core `prop:lower-scale-chain`

## Main definitions

* `PairOn.fromFinerPair` reads a torus pair on the domain of a term.
* `PairOn.InFamilyAt` expresses local membership in a class of holomorphic families.
* `IsTrivialCoordinateFamily` records the family inclusion from Core
  `lem:trivial-coordinates`(i) and `cor:sets-second-family`.

## Main statements

`RegularFamily.IsRegularAlong.trivTerm` supplies the term hypotheses of
`prop:finer-second-order` from `def:derived-terms`.

## Implementation notes

The second entry is zero off the interior bonds of the domain. Thus an equality
on precisely those bonds suffices for the gauge identity. Local analytic changes
of parameters allow the same family condition for coordinates and chain parameters.

## References

Core `def:derived-terms`, `lem:trivial-coordinates`, `prop:finer-second-order`,
`prop:lower-scale-chain`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop

open SequenceOperators PairConcrete

variable {N : ℕ} {G : GaugeGroup N} {C : CubeSystem}

namespace PairOn

section Families

variable {n : ℕ} [NeZero n] {X : Finset (Site n)} {V : Type*}
  [NormedAddCommGroup V] [NormedSpace ℂ V] {𝒜 : Set (PolydiscFamily (PairOn N X))}
  {D : Set (PairOn N X)} {q : V → PairOn N X} {x : V}

/-- A map of pairs locally given by a family of the constructions in `D`, up to an
analytic change of parameters (Core `def:derived-terms`(i)). -/
def InFamilyAt (G : GaugeGroup N) (𝒜 : Set (PolydiscFamily (PairOn N X)))
    (D : Set (PairOn N X)) (q : V → PairOn N X) (x : V) : Prop :=
  ∃ φ ∈ 𝒜, φ.IsHolomorphic toAmbient ∧
    Set.MapsTo φ.toFun φ.domain (D ∩ {p | p.MemComplexified G}) ∧
    ∃ v : V → Fin φ.dim → ℂ, AnalyticAt ℂ v x ∧ v x ∈ φ.domain ∧
      φ.toFun ∘ v =ᶠ[𝓝 x] q

theorem InFamilyAt.mem (h : InFamilyAt G 𝒜 D q x) : q x ∈ D ∧ (q x).MemComplexified G := by
  obtain ⟨φ, _, _, hD, v, _, hx, he⟩ := h
  rw [← he.eq_of_nhds]
  exact hD hx

/-- Clause (i) of Core `def:derived-terms` gives analyticity in local parameters. -/
theorem InFamilyAt.analyticAt (h : InFamilyAt G 𝒜 D q x) {f : PairOn N X → ℂ}
    (hf : HolomorphicAlong G 𝒜 D f) : AnalyticAt ℂ (f ∘ q) x := by
  obtain ⟨φ, hφ, ha, hD, v, hv, hx, he⟩ := h
  exact ((hf.analyticOnNhd_comp hφ ha hD _ hx).comp hv).congr (he.fun_comp f)

end Families

local notation "Fine" => Site (SequenceAverages.N0 C.seqDom)

/-- Restrict a torus pair to the domain `X` of Core `def:derived-terms`, retaining
the second entry on the interior bonds only. -/
def fromFinerPair (C : CubeSystem) (X : Finset (Site C.size))
    (q : Config N (SequenceAverages.N0 C.seqDom) × Form1 N (SequenceAverages.N0 C.seqDom)) :
    PairOn N X :=
  (ofConfig X (fun μ x ↦ q.1 μ (x.cast C.size_eq_N0))
    (fun μ x ↦ q.2 μ (x.cast C.size_eq_N0))).interiorPart

@[simp] theorem fromFinerPair_one_zero (X : Finset (Site C.size)) :
    fromFinerPair (N := N) C X (1, 0) = trivial :=
  interiorPart_trivial

/-- Reading a smooth pair back from the fine lattice agrees with its restriction
on the bonds used in Core `def:derived-terms`(i). -/
theorem fromFinerPair_finerPair {X Y : Finset (Site C.size)} (h : X ⊆ Y) (q : PairOn N Y) :
    fromFinerPair C X (q.finerPair C) = (q.restrict h).interiorPart := by
  ext b : 2
  · simp only [fromFinerPair, interiorPart, ofConfig_U, finerPair, Config.cast_apply_cast]
    exact q.toConfig_of_mem (bondsIn_mono h b.2)
  · simp only [fromFinerPair, interiorPart, ofConfig_J, finerPair, Form1.cast_apply_cast]
    split_ifs with hb
    · exact (q.interiorPart.toForm_of_mem (bondsIn_mono h b.2)).trans
        (q.eqOnInterior_interiorPart.2 _ (innerBondsIn_mono h hb)).symm
    · rfl

/-- A pair with values in `G` and `𝔤` is read as a real pair on the domain `X` (Core
`def:derived-terms`(ii)). -/
theorem isReal_fromFinerPair (X : Finset (Site C.size))
    {q : Config N (SequenceAverages.N0 C.seqDom) × Form1 N (SequenceAverages.N0 C.seqDom)}
    (hq : IsRealPair G q) : (fromFinerPair C X q).IsReal G := fun b ↦ by
  refine ⟨hq.cfg _ _, ?_⟩
  simp only [fromFinerPair, interiorPart, ofConfig_J]
  split_ifs
  · exact hq.second _ _
  · exact G.zero_mem_lie

/-- The two gauge identities on `Z` of Core `prop:finer-second-order` imply the
gauge identity on the domain `X` of `def:derived-terms`. -/
theorem fromFinerPair_gauge {X Z : Finset (Site C.size)} (h : X ⊆ Z)
    {q q' : Config N (SequenceAverages.N0 C.seqDom) × Form1 N (SequenceAverages.N0 C.seqDom)}
    {u : Fine → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    (hU : ∀ μ, ∀ x ∈ bondsOf (RetainedSmallField.fineSet C.seqDom (C.toTorus Z)) μ,
      q'.1 μ x = q.1.gauge u μ x)
    (hJ : ∀ μ x, RetainedSmallField.IsInteriorBond C.seqDom
      (RetainedSmallField.fineSet C.seqDom (C.toTorus Z)) μ x → q'.2 μ x = Ad (u x) (q.2 μ x)) :
    fromFinerPair C X q' = (fromFinerPair C X q).gauge (u ∘ Site.cast C.size_eq_N0) := by
  ext b : 2
  · have hb := (cast_mem_supportBondSet_of_eq (C.fineSet_toTorus Z)).2 (bondsIn_mono h b.2)
    simp only [fromFinerPair, interiorPart, gauge_U, ofConfig_U, Function.comp_apply,
      Site.cast_add_unit]
    exact hU _ _ hb
  · simp only [fromFinerPair, interiorPart, gauge_J, ofConfig_J, Function.comp_apply]
    split_ifs with hb
    · exact hJ _ _ (isInteriorBond_fineSet_cast (C.fineSet_toTorus Z) (innerBondsIn_mono h hb))
    · simp [Ad]

end PairOn

variable {hG : G.LieInput} {j : ℕ} {β κ E₀ : ℝ} {Z : Finset (Site C.size)} {w : QWeights}

/-- **Core `lem:trivial-coordinates`(i) and `cor:sets-second-family`**, restricted to
the polydiscs needed for `def:derived-terms`. The pairs in the open unit ball, read
on `X` with the zero boundary representative, locally form families in `𝔓`. -/
def IsTrivialCoordinateFamily (hG : G.LieInput) (C : CubeSystem) (X Z : Finset (Site C.size))
    (j : ℕ) (β : ℝ) (w : QWeights) (𝒜 : Set (PolydiscFamily (PairOn N X)))
    (𝔓 : Set (PairOn N X)) : Prop :=
  ∀ P : QCoord hG C.seqDom, semZ hG C.seqDom (C.toTorus Z) j β w P < 1 →
    PairOn.InFamilyAt G 𝒜 𝔓 (fun Q : QCoord hG C.seqDom ↦ PairOn.fromFinerPair C X
      (Q.toQuint.cfg (aC C.seqDom), Q.toQuint.second (aC C.seqDom) hG)) P

/-- **The families of the pairs of the constructions over one gauge field** (Core
`def:derived-terms`(i)), for the pairs `𝔒 X` with their gauge fields: the families along which the
terms of `RegularFamily.IsRegularAlong` are holomorphic (`RegularFamily.IsRegularAlong.along`), and
the classes `DensitySpaces.families` of a density. -/
def overFamilies {n : ℕ} [NeZero n] {π : CubeGrid n} (𝔒 : PairSetsOver N π) (X : Finset π.Idx) :
    Set (PolydiscFamily (PairOn N (π.unionSites X))) :=
  {φ | ∃ U, ∀ w ∈ φ.domain, (φ.toFun w, U) ∈ 𝔒 X}

/-- **Core `prop:lower-scale-chain`, the second family.** From the coordinate families
and clauses (i)–(iii) of `def:derived-terms`, obtain a `TrivTerm` with the original
exponential bound, before subtracting its value at the trivial pair. -/
theorem RegularFamily.IsRegularAlong.trivTerm {π c : CubeGrid C.size}
    {E : RegularFamily N π c} {𝔒 : PairSetsOver N π}
    (hE : E.IsRegularAlong G 𝔒 E₀ κ) {X : Finset π.Idx} (hX : X ∈ Cubes.domains π.num)
    {z : c.Idx} (hz : z ∈ c.pointsIn (π.unionSites X)) (hZ : π.unionSites X ⊆ Z)
    (h : IsTrivialCoordinateFamily hG C (π.unionSites X) Z j β w (overFamilies 𝔒 X)
      (overPairs 𝔒 X)) :
    TrivTerm (S := C.seqDom) hG (C.toTorus Z) j β w
      (PairOn.fromFinerPair C (π.unionSites X) ⁻¹' overPairs 𝔒 X)
      (fun q ↦ E X (PairOn.fromFinerPair C (π.unionSites X) q) z)
      (E₀ * Real.exp (-(κ * π.linSize X))) where
  mem P hP := (h P hP).mem.1
  holo P hP := (h P hP).analyticAt (hE.along hX hz)
  bound P hP := by
    rw [← neg_mul]
    exact hE.norm_le X hX z hz _ (h P hP).mem.1
  gauge q hq q' hq' hr u hu hU hJ := by
    have he := PairOn.fromFinerPair_gauge hZ hU hJ
    rw [he]
    exact hE.gauge_invariant X hX z hz _ hq (PairOn.isReal_fromFinerPair _ hr) _
      (fun x ↦ hu _) (he ▸
        (show PairOn.fromFinerPair C (π.unionSites X) q' ∈ overPairs 𝔒 X from hq'))

end CoreLean.WilsonLoop

end
