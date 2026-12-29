module

public import CoreLean.WilsonLoop.Core.ChainDomainChange
public import CoreLean.WilsonLoop.Core.LeftBehindAssembly
public import CoreLean.WilsonLoop.Core.PieceCorners

/-!
# The sum of the pieces of a term is its value at the chain on the torus

Let `Φ` be a function of the third configuration `c₁` of the chain.  Its pieces `𝖥_{T;σ}` (Core
`def:term-pieces`(iii)) are formed on the domains `Y₁ ⊂ Y₂(σ₁) ⊂ Y₃(σ₁, σ₂) ⊂ Y(σ)`.  Their sum over
all triples `σ` is the value of `Φ` at the chain with the first domain `Y₁` whose pairs are given on
the torus, at the parameters one (Core `lem:term-pieces`(i)).  The sum over `σ₃` replaces `Y` by the
torus, that over `σ₂` replaces `Y₃` and that over `σ₁` replaces `Y₂`.  At each stage the two chains
are compared at parameters which are zero or one.

## Main definitions

* `Label.ChainRegions.torusPair`, `.torusThird`, `.torusSecond`: the domains with `Y`, with `Y₃` and
  `Y`, and with `Y₂`, `Y₃` and `Y` replaced by the torus.
* `Label.ChainRegions.IsReachedAt`: domains such that the parameters which are reached at each stage
  lie inside the next domain; those of the pieces are of this kind.
* `Label.AreSmallOld.AreComparable`: two chains which are defined, with frames whose transition has
  values in the group.
* `Label.AreSmallOld.FirstConfigRestricts`, `.SecondConfigRestricts`: a configuration of the chain
  on smaller domains is the restriction of that on larger ones.
* `Label.AreSmallOld.SecondCentresAgree`, `.ThirdCentresAgree`: a configuration of the chain does
  not depend on the centre of its link.
* `Label.AreSmallOld.ThirdDomainChange`, `.SecondDomainChange`: what is asked where `Y₃`, and where
  `Y₂`, is replaced by the torus.

## Main statements

* `Label.AreSmallOld.regionConfig_eq_of_areComparable`: the third configurations of two chains with
  the same first domain are equal, if the first two configurations on the smaller domains are the
  restrictions of those on the larger ones.
* `Label.AreSmallOld.sum_pieceOf`: **the sum of the pieces**.

## Implementation notes

* **The centres.**  Every chain has its own centre `𝔷 𝒴`, the regular data and the minimal
  configurations of `def:chain-pair`(ii).  One centre for all domains is the case of a constant
  family, in which the hypotheses on two centres hold by definition; but then a regular centre of
  `c₂` on `Y₂` and on the torus would have on the outer bonds of `Y₂` the averages of the
  configuration `c₃` of the centre, which is so near trivial data only.
* That the configurations `c₃` and `c₂` on the domains are the restrictions of those on the torus at
  the parameters one is a hypothesis of `sum_pieceOf`.  In the Core it is `prop:chain-real` with
  `prop:chain-domains`, for both chains.  `Core/PieceSumCentres.lean` proves it from the conclusion
  of `prop:chain-real`, which is on the supports, for centres which are continued in the same way.

## References

* Core `lem:term-pieces`(i), `def:term-pieces`, `prop:chain-real`, `prop:chain-domains`.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

/-- **The parameters `t` which are reached from `A` lie inside `Y`** with a margin of one cube: they
vanish outside a set `T ⊇ J`, whose components which meet `J` and `A` lie in `Y^{∼-1}`. -/
def Cubes.IsReachedInside {m : ℕ} [NeZero m] (J A Y : Finset (Fin 4 → ZMod m))
    (t : (Fin 4 → ZMod m) → ℂ) : Prop :=
  ∃ T, J ⊆ T ∧ (∀ i ∉ T, t i = 0) ∧ Cubes.reachedPart T J A ⊆ Cubes.shrink 1 Y

theorem Cubes.isReachedInside_univ {m : ℕ} [NeZero m] (J A : Finset (Fin 4 → ZMod m))
    (t : (Fin 4 → ZMod m) → ℂ) : Cubes.IsReachedInside J A univ t :=
  ⟨univ, subset_univ _, fun i hi ↦ absurd (mem_univ i) hi, by simp [Cubes.shrink]⟩

namespace Label

variable {N : ℕ} {C : CubeSystem} {n : ℕ} {ℓ : Label C n}
  {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)}

/-! ### The domains -/

/-- The domains with the pair given on the torus. -/
def ChainRegions.torusPair (𝒴 : ℓ.ChainRegions) : ℓ.ChainRegions :=
  { 𝒴 with pair := univ }

/-- The domains with the pair and the first configuration given on the torus. -/
def ChainRegions.torusThird (𝒴 : ℓ.ChainRegions) : ℓ.ChainRegions :=
  { 𝒴 with third := univ, pair := univ }

/-- The domains with the pair and the first two configurations given on the torus. -/
def ChainRegions.torusSecond (𝒴 : ℓ.ChainRegions) : ℓ.ChainRegions :=
  { 𝒴 with second := univ, third := univ, pair := univ }

/-- The parameters one on the torus. -/
theorem ChainRegions.parameters_torusSecond (𝒴 : ℓ.ChainRegions) :
    𝒴.torusSecond.parameters 1 = ⟨1, 1, 1⟩ := by
  have h {m : ℕ} [NeZero m] : (Cubes.shrink 1 (univ : Finset (Fin 4 → ZMod m))).piecewise
      (1 : (Fin 4 → ZMod m) → ℂ) 0 = 1 := by
    rw [Cubes.shrink, compl_univ, Cubes.enlargeIter_empty, compl_empty, piecewise_univ]
  exact congr (congr (congrArg ChainParameters.mk h) h) h

variable (𝒳) in
/-- **Domains inside which the parameters `t` are reached** (Core, the proof of
`lem:term-pieces`(i)): at each stage the components of the cubes of the parameters which are reached
from a domain lie inside the next one; the domains grow, `Y₁` is a union of cells of `T^{(n)}`, and
`Y₂` and `Y₃` contain every component of `𝒳` with which they share a cube. -/
structure ChainRegions.IsReachedAt (𝒴 : ℓ.ChainRegions)
    (t : Fin 3 → (C.pi n ℓ.ord_le).Idx → ℂ) : Prop where
  /-- `Y₁` is a union of cells of `T^{(n)}`. -/
  isUnion_first : (C.cells n ℓ.ord_le).IsUnion 𝒴.first
  /-- `Y₁ ⊂ Y₂`. -/
  first_subset : 𝒴.first ⊆ (C.pi n ℓ.ord_le).unionSites 𝒴.second
  /-- `Y₂ ⊂ Y₃`. -/
  second_subset : 𝒴.second ⊆ 𝒴.third
  /-- `Y₂` contains the components which it meets. -/
  subset_second : ∀ X ∈ 𝒳, (X ∩ 𝒴.second).Nonempty → X ⊆ 𝒴.second
  /-- `Y₃` contains the components which it meets. -/
  subset_third : ∀ X ∈ 𝒳, (X ∩ 𝒴.third).Nonempty → X ⊆ 𝒴.third
  /-- The parameters of `𝐇₁` which are reached from `Y₁` lie inside `Y₂`. -/
  first : ∃ A, 𝒴.first ⊆ (C.pi n ℓ.ord_le).unionSites A ∧
    Cubes.IsReachedInside (ℓ.interiorCubes 𝒳) A 𝒴.second (t 0)
  /-- The parameters of `𝐇₂` which are reached from `Y₂` lie inside `Y₃`. -/
  second : Cubes.IsReachedInside (ℓ.interiorCubes 𝒳) 𝒴.second 𝒴.third (t 1)
  /-- The parameters of `𝐇₃` which are reached from `Y₃` lie inside `Y`. -/
  third : Cubes.IsReachedInside (ℓ.interiorCubes 𝒳) 𝒴.third 𝒴.pair (t 2)

namespace ChainRegions.IsReachedAt

variable {𝒴 : ℓ.ChainRegions} {t : Fin 3 → (C.pi n ℓ.ord_le).Idx → ℂ}

theorem torusPair (h : 𝒴.IsReachedAt 𝒳 t) : 𝒴.torusPair.IsReachedAt 𝒳 t :=
  { h with third := Cubes.isReachedInside_univ _ _ _ }

theorem torusThird (h : 𝒴.IsReachedAt 𝒳 t) : 𝒴.torusThird.IsReachedAt 𝒳 t :=
  { h with
    second_subset := subset_univ _
    subset_third := fun _ _ _ ↦ subset_univ _
    second := Cubes.isReachedInside_univ _ _ _
    third := Cubes.isReachedInside_univ _ _ _ }

end ChainRegions.IsReachedAt

/-- **The domains of the pieces** depend, with the pair on the torus, on `σ₁` and `σ₂` only. -/
theorem torusPair_pieceRegions_congr {D : Finset (C.pi n ℓ.ord_le).Idx}
    {σ σ' : Fin 3 → Finset (C.pi n ℓ.ord_le).Idx} (h₀ : σ 0 = σ' 0) (h₁ : σ 1 = σ' 1) :
    (ℓ.pieceRegions 𝒳 D σ).torusPair = (ℓ.pieceRegions 𝒳 D σ').torusPair := by
  have h (j : ℕ) (hj : j < 2) : outerCubes σ j = outerCubes σ' j := by
    interval_cases j
    exacts [h₀, h₁]
  exact congrArg₂ (fun a b ↦ (⟨ℓ.fineEnlarge (Cubes.pieceBase (fun X : 𝒳 ↦ X.1) D), a, b, univ⟩ :
    ℓ.ChainRegions)) (Cubes.expansionDomain_congr_of_lt fun j hj ↦ h j (hj.trans one_lt_two))
      (Cubes.expansionDomain_congr_of_lt h)

/-- **The domains of the pieces** depend, with `Y₃` and the pair on the torus, on `σ₁` only. -/
theorem torusThird_pieceRegions_congr {D : Finset (C.pi n ℓ.ord_le).Idx}
    {σ σ' : Fin 3 → Finset (C.pi n ℓ.ord_le).Idx} (h₀ : σ 0 = σ' 0) :
    (ℓ.pieceRegions 𝒳 D σ).torusThird = (ℓ.pieceRegions 𝒳 D σ').torusThird :=
  congrArg (fun a ↦ (⟨ℓ.fineEnlarge (Cubes.pieceBase (fun X : 𝒳 ↦ X.1) D), a, univ, univ⟩ :
    ℓ.ChainRegions)) (Cubes.expansionDomain_congr_of_lt fun j hj ↦ by
      obtain rfl : j = 0 := by omega
      exact h₀)

/-- The domains of the pieces with `Y₂`, `Y₃` and the pair on the torus are those of one piece. -/
theorem torusSecond_pieceRegions (D : Finset (C.pi n ℓ.ord_le).Idx)
    (σ : Fin 3 → Finset (C.pi n ℓ.ord_le).Idx) : (ℓ.pieceRegions 𝒳 D σ).torusSecond =
      (ℓ.pieceRegions 𝒳 D fun _ ↦ ∅).torusSecond := by
  simp only [pieceRegions, expansionRegions, ChainRegions.torusSecond]

/-- **At the corners the parameters of a piece are reached inside its domains** (Core, the proof of
`lem:term-pieces`(i)). -/
theorem AreSmallOld.isReachedAt_pieceRegions {P : OperationParams} (h𝒳 : ℓ.AreSmallOld P 𝒳)
    (hR : 4 < C.R n) (hM : 1 ≤ C.eM) (D : Finset (C.pi n ℓ.ord_le).Idx)
    {σ : Fin 3 → Finset (C.pi n ℓ.ord_le).Idx} {t : Fin 3 → (C.pi n ℓ.ord_le).Idx → ℂ}
    (ht : t ∈ ParamExp.cornerParams ℂ (univ.biUnion fun X : 𝒳 ↦ Cubes.enlargeIter 3 X.1) σ) :
    (ℓ.pieceRegions 𝒳 D σ).IsReachedAt 𝒳 t := by
  have hA := h𝒳.isReadOn_pieceRegions hR hM D σ
  have hsub (i : ℕ) : Cubes.enlarge (Cubes.expansionDomain
      (fun X : 𝒳 ↦ Cubes.enlargeIter 3 X.1) (Cubes.pieceBase (fun X : 𝒳 ↦ X.1) D)
        (outerCubes σ) i) ⊆ Cubes.expansionDomain (fun X : 𝒳 ↦ Cubes.enlargeIter 3 X.1)
          (Cubes.pieceBase (fun X : 𝒳 ↦ X.1) D) (outerCubes σ) (i + 1) :=
    (Cubes.enlarge_mono subset_union_left).trans subset_union_left
  have hJ : ℓ.interiorCubes 𝒳 ⊆ univ.biUnion fun X : 𝒳 ↦ Cubes.enlargeIter 3 X.1 := fun i hi ↦ by
    obtain ⟨X, hX, hiX⟩ := exists_mem_of_mem_interiorCubes hi
    exact mem_biUnion.2 ⟨⟨X, hX⟩, mem_univ _, Cubes.subset_enlargeIter 3 X hiX⟩
  -- the parameters of the stage `j` live on the inner cubes and on `σ_j`
  have key (j : Fin 3) : Cubes.IsReachedInside (ℓ.interiorCubes 𝒳)
      (Cubes.enlarge (Cubes.expansionDomain (fun X : 𝒳 ↦ Cubes.enlargeIter 3 X.1)
        (Cubes.pieceBase (fun X : 𝒳 ↦ X.1) D) (outerCubes σ) j))
      (Cubes.expansionDomain (fun X : 𝒳 ↦ Cubes.enlargeIter 3 X.1)
        (Cubes.pieceBase (fun X : 𝒳 ↦ X.1) D) (outerCubes σ) (j + 1)) (t j) := by
    have hσ : outerCubes σ j = σ j := by simp [outerCubes]
    obtain ⟨τ, hτ, hj⟩ := ht j
    refine ⟨_, hJ.trans subset_union_left, fun i hi ↦ ?_,
      Cubes.reachedPart_subset_shrink_expansionDomain (h𝒳.pairwise_disjoint_enlarge hR) j⟩
    rw [hσ] at hi
    rw [hj, piecewise_eq_of_notMem _ _ _ fun h ↦ hi (union_subset_union_right hτ h), Pi.zero_apply]
  have weaken {A A' Y : Finset (C.pi n ℓ.ord_le).Idx} {q : (C.pi n ℓ.ord_le).Idx → ℂ}
      (h : A ⊆ A') : Cubes.IsReachedInside (ℓ.interiorCubes 𝒳) A' Y q →
        Cubes.IsReachedInside (ℓ.interiorCubes 𝒳) A Y q :=
    fun ⟨T, hJT, hT, hr⟩ ↦ ⟨T, hJT, hT, (Cubes.reachedPart_mono h).trans hr⟩
  exact
    { isUnion_first := hA.isUnion_first
      first_subset := (fineEnlarge_subset_unionSites_enlarge (ℓ := ℓ) _).trans
        (CubeGrid.unionSites_mono (hsub 0))
      second_subset := (Cubes.subset_enlarge _).trans (hsub 1)
      subset_second := hA.subset_second
      subset_third := hA.subset_third
      first := ⟨_, fineEnlarge_subset_unionSites_enlarge (ℓ := ℓ) _, key 0⟩
      second := weaken (Cubes.subset_enlarge _) (key 1)
      third := weaken (Cubes.subset_enlarge _) (key 2) }

/-! ### The comparison of two chains -/

variable {P : ROperationParams} {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N]

namespace AreSmallOld

section Defs

variable (h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳) (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G)
  (R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)) (s : ℝ)
  (𝒵 : ℓ.BodyCentre P.toOperationParams G 𝔫.cubeTest.hG) (𝔷 : ℓ.ChainRegions → ℓ.ChainCentre G)
  {κ : ℝ}
  {𝒟 : FieldDomains C} (E : ChainFamilies h𝒳 hL 𝔫.toBoundaryParams κ 𝒟) (F : PairFrame N C.size)
  (f : Finset (C.pi n ℓ.ord_le).Idx → ComponentFields C n P.toOperationParams G)
  (𝔣 : ℓ.ChainRegions → ℓ.ChainParameters → ChainFrames N C.size)
  (𝒴 𝒴' : ℓ.ChainRegions) (t : Fin 3 → (C.pi n ℓ.ord_le).Idx → ℂ)

/-- **Two chains which can be compared** (for the proof of `lem:term-pieces`(i) of the Core, where
the parameters are real): the chains on `𝒴` and `𝒴'` at the parameters `t` are defined, the frames
are those of their pairs, and on the domains of `𝒴` the transition of the frames has values in `G`,
the configurations in the frames on `𝒴'` have values in `G^c`, and the fields `U₂` by which `c₂` is
continued agree in the components. -/
structure AreComparable : Prop where
  /-- The chain on `𝒴` is defined. -/
  defined : h𝒳.IsRegionDefined hL 𝔫 R s 𝒵 E F f 𝒴 (𝒴.parameters t) (𝔣 𝒴 (𝒴.parameters t)) 16
  /-- The chain on `𝒴'` is defined. -/
  defined' : h𝒳.IsRegionDefined hL 𝔫 R s 𝒵 E F f 𝒴' (𝒴'.parameters t) (𝔣 𝒴' (𝒴'.parameters t)) 16
  /-- The frames are those of the pairs of the chain on `𝒴`. -/
  frames : h𝒳.AreRegionFrames hL 𝔫 R s (𝒵.withChain (𝔷 𝒴)) E F f 𝒴 (𝒴.parameters t)
    (𝔣 𝒴 (𝒴.parameters t))
  /-- The frames are those of the pairs of the chain on `𝒴'`. -/
  frames' : h𝒳.AreRegionFrames hL 𝔫 R s (𝒵.withChain (𝔷 𝒴')) E F f 𝒴' (𝒴'.parameters t)
    (𝔣 𝒴' (𝒴'.parameters t))
  /-- The transition of the frames of `(c₃, 𝕁₃)`. -/
  first_transition : ∀ x ∈ (C.pi n ℓ.ord_le).unionSites 𝒴.third,
    ((𝔣 𝒴' (𝒴'.parameters t)).first.gauge x)⁻¹ * (𝔣 𝒴 (𝒴.parameters t)).first.gauge x ∈ G.carrier
  /-- The configuration in the frame of `(c₃, 𝕁₃)` has values in `G^c`. -/
  first_mem : ∀ b ∈ bondsIn ((C.pi n ℓ.ord_le).unionSites 𝒴.third),
    (𝔣 𝒴' (𝒴'.parameters t)).first.config b.1 b.2 ∈ G.complexified
  /-- The transition of the frames of the pair of the third field. -/
  second_transition : ∀ x ∈ (C.pi n ℓ.ord_le).unionSites 𝒴.second,
    ((𝔣 𝒴' (𝒴'.parameters t)).second.gauge x)⁻¹ * (𝔣 𝒴 (𝒴.parameters t)).second.gauge x ∈
      G.carrier
  /-- The configuration in the frame of the pair of the third field has values in `G^c`. -/
  second_mem : ∀ b ∈ bondsIn ((C.pi n ℓ.ord_le).unionSites 𝒴.second),
    (𝔣 𝒴' (𝒴'.parameters t)).second.config b.1 b.2 ∈ G.complexified
  /-- The fields `U₂` agree in the components. -/
  inner : ∀ X ∈ 𝒳, X ⊆ 𝒴.second → ∀ b ∈ bondsIn ((C.pi n ℓ.ord_le).unionSites X),
    b ∉ bondsIn (ℓ.chainOuterRegion P.toOperationParams 𝒳) →
      (𝔣 𝒴 (𝒴.parameters t)).inner b.1 b.2 = (𝔣 𝒴' (𝒴'.parameters t)).inner b.1 b.2

/-- **The configuration `c₃` on the domains `𝒴` is the restriction of that on `𝒴'`** to the bonds of
`Y₃`, at the parameters `t` (Core `prop:chain-domains`; for the torus at the parameters `s₃ = 1`
both are the restriction of `U_{n,Λ}`, `prop:chain-real`). -/
def FirstConfigRestricts : Prop :=
  EqOnBondsIn ((C.pi n ℓ.ord_le).unionSites 𝒴.third)
    (h𝒳.regionFirstConfig hL 𝔫 R s (𝒵.withChain (𝔷 𝒴)) E F f 𝒴 (𝒴.parameters t))
    (h𝒳.regionFirstConfig hL 𝔫 R s (𝒵.withChain (𝔷 𝒴')) E F f 𝒴' (𝒴'.parameters t))

/-- **The configuration `c₂` on the domains `𝒴` is the restriction of that on `𝒴'`** to the bonds of
`Y₂`, at the parameters `t` (Core `prop:chain-domains`; for the torus at the parameters
`s₂ = s₃ = 1` both are the restriction of `U_1` on `𝒴`, `prop:chain-real`). -/
def SecondConfigRestricts : Prop :=
  EqOnBondsIn ((C.pi n ℓ.ord_le).unionSites 𝒴.second)
    (h𝒳.regionSecondConfig hL 𝔫 R s (𝒵.withChain (𝔷 𝒴)) E F f 𝒴 (𝒴.parameters t)
      (𝔣 𝒴 (𝒴.parameters t)))
    (h𝒳.regionSecondConfig hL 𝔫 R s (𝒵.withChain (𝔷 𝒴')) E F f 𝒴' (𝒴'.parameters t)
      (𝔣 𝒴' (𝒴'.parameters t)))

/-- **The configuration `c₂` on `𝒴` is the same about the centre of `𝒴'`** (Core, the remark after
`def:chain-pair`: at data with values in `G` "it does not depend on `𝖣^r`"). -/
def SecondCentresAgree : Prop :=
  h𝒳.regionSecondConfigAbout hL 𝔫 R s (𝒵.withChain (𝔷 𝒴)) E F f 𝒴 (𝒴.parameters t)
      (𝔣 𝒴 (𝒴.parameters t)) (𝔷 𝒴') =
    h𝒳.regionSecondConfig hL 𝔫 R s (𝒵.withChain (𝔷 𝒴)) E F f 𝒴 (𝒴.parameters t)
      (𝔣 𝒴 (𝒴.parameters t))

/-- **The configuration `c₁` on `𝒴` is the same about the centre of `𝒴'`** (Core, the remark after
`def:chain-pair`). -/
def ThirdCentresAgree : Prop :=
  h𝒳.regionConfigAbout hL 𝔫 R s (𝒵.withChain (𝔷 𝒴)) E F f 𝒴 (𝒴.parameters t)
      (𝔣 𝒴 (𝒴.parameters t)) (𝔷 𝒴') =
    h𝒳.regionConfig hL 𝔫 R s (𝒵.withChain (𝔷 𝒴)) E F f 𝒴 (𝒴.parameters t)
      (𝔣 𝒴 (𝒴.parameters t))

/-- **Two chains with the same `Y₂` and two domains `Y₃`** (the sum over `σ₂` in the proof of
`lem:term-pieces`(i) of the Core): they can be compared, `c₃` on the smaller domain is the
restriction of that on the larger one, and `c₂` and `c₁` do not depend on the centre. -/
structure ThirdDomainChange : Prop extends h𝒳.AreComparable hL 𝔫 R s 𝒵 𝔷 E F f 𝔣 𝒴 𝒴' t where
  /-- The configurations `c₃`. -/
  first_restricts : h𝒳.FirstConfigRestricts hL 𝔫 R s 𝒵 𝔷 E F f 𝒴 𝒴' t
  /-- The configuration `c₂` about the two centres. -/
  second_centres : h𝒳.SecondCentresAgree hL 𝔫 R s 𝒵 𝔷 E F f 𝔣 𝒴 𝒴' t
  /-- The configuration `c₁` about the two centres. -/
  third_centres : h𝒳.ThirdCentresAgree hL 𝔫 R s 𝒵 𝔷 E F f 𝔣 𝒴 𝒴' t

/-- **Two chains with the same `Y₃` and two domains `Y₂`** (the sum over `σ₁` in the proof of
`lem:term-pieces`(i) of the Core): they can be compared, the links of `c₃` have one centre, `c₂` on
the smaller domain is the restriction of that on the larger one, and `c₁` does not depend on the
centre. -/
structure SecondDomainChange : Prop extends h𝒳.AreComparable hL 𝔫 R s 𝒵 𝔷 E F f 𝔣 𝒴 𝒴' t where
  /-- The centres of the links of `c₃`. -/
  first_centres : h𝒳.firstLink 𝔫.toBoundaryParams hL (𝔷 𝒴) =
    h𝒳.firstLink 𝔫.toBoundaryParams hL (𝔷 𝒴')
  /-- The configurations `c₂`. -/
  second_restricts : h𝒳.SecondConfigRestricts hL 𝔫 R s 𝒵 𝔷 E F f 𝔣 𝒴 𝒴' t
  /-- The configuration `c₁` about the two centres. -/
  third_centres : h𝒳.ThirdCentresAgree hL 𝔫 R s 𝒵 𝔷 E F f 𝔣 𝒴 𝒴' t

end Defs

variable {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G}
  {R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)} {s : ℝ}
  {𝒵 : ℓ.BodyCentre P.toOperationParams G 𝔫.cubeTest.hG} {𝔷 : ℓ.ChainRegions → ℓ.ChainCentre G}
  {κ : ℝ}
  {𝒟 : FieldDomains C} {E : ChainFamilies h𝒳 hL 𝔫.toBoundaryParams κ 𝒟} {F : PairFrame N C.size}
  {f : Finset (C.pi n ℓ.ord_le).Idx → ComponentFields C n P.toOperationParams G}
  {𝔣 : ℓ.ChainRegions → ℓ.ChainParameters → ChainFrames N C.size}
  {𝒴 𝒴' : ℓ.ChainRegions} {t : Fin 3 → (C.pi n ℓ.ord_le).Idx → ℂ}

/-- **The third configurations of two chains with one first domain are equal** (Core, the proof of
`lem:term-pieces`(i)): let the domains of `𝒴'` contain those of `𝒴`, and let the parameters `t` be
reached inside the domains of `𝒴`.  At each of the first two stages let the domain be the same and
the link give the same about the two centres, or let the configuration on the smaller domain be the
restriction of that on the larger one; and let `c₁` be the same about the two centres. -/
theorem regionConfig_eq_of_areComparable [ConnectedSpace G.carrier]
    (H : h𝒳.AreComparable hL 𝔫 R s 𝒵 𝔷 E F f 𝔣 𝒴 𝒴' t) (h𝒴 : 𝒴.IsReachedAt 𝒳 t) (hκ : 0 < κ)
    (hE₂ : E.outer.IsPairFunction) (hE₁ : E.label.IsPairFunction) (hE : E.label.HasLocalSources)
    (hfirst : 𝒴.first = 𝒴'.first) (hsecond : 𝒴.second ⊆ 𝒴'.second) (hthird : 𝒴.third ⊆ 𝒴'.third)
    (hpair : 𝒴.pair ⊆ 𝒴'.pair)
    (hc₃ : 𝒴.third = 𝒴'.third ∧ h𝒳.firstLink 𝔫.toBoundaryParams hL (𝔷 𝒴) =
        h𝒳.firstLink 𝔫.toBoundaryParams hL (𝔷 𝒴') ∨
      h𝒳.FirstConfigRestricts hL 𝔫 R s 𝒵 𝔷 E F f 𝒴 𝒴' t)
    (hc₂ : 𝒴.second = 𝒴'.second ∧ h𝒳.SecondCentresAgree hL 𝔫 R s 𝒵 𝔷 E F f 𝔣 𝒴 𝒴' t ∨
      h𝒳.SecondConfigRestricts hL 𝔫 R s 𝒵 𝔷 E F f 𝔣 𝒴 𝒴' t)
    (hc₁ : h𝒳.ThirdCentresAgree hL 𝔫 R s 𝒵 𝔷 E F f 𝔣 𝒴 𝒴' t) :
    h𝒳.regionConfig hL 𝔫 R s (𝒵.withChain (𝔷 𝒴)) E F f 𝒴 (𝒴.parameters t)
        (𝔣 𝒴 (𝒴.parameters t)) =
      h𝒳.regionConfig hL 𝔫 R s (𝒵.withChain (𝔷 𝒴')) E F f 𝒴' (𝒴'.parameters t)
        (𝔣 𝒴' (𝒴'.parameters t)) := by
  obtain ⟨A, hA, T₁, hJ₁, hT₁, hr₁⟩ := h𝒴.first
  obtain ⟨T₂, hJ₂, hT₂, hr₂⟩ := h𝒴.second
  obtain ⟨T₃, hJ₃, hT₃, hr₃⟩ := h𝒴.third
  -- the first configurations agree on `Y₃`
  have H₃ : h𝒳.FirstConfigRestricts hL 𝔫 R s 𝒵 𝔷 E F f 𝒴 𝒴' t :=
    hc₃.elim (fun h _ _ ↦ by
      rw [regionFirstConfig_eq_of_regions h.1 h.2 (regionFirstField_congr_of_regions H.defined
        H.defined' hκ hJ₃ hT₃ hr₃ (hr₃.trans (Cubes.shrink_mono hpair 1)))]) id
  -- the second configurations agree on `Y₂`
  have H₂ : h𝒳.SecondConfigRestricts hL 𝔫 R s 𝒵 𝔷 E F f 𝔣 𝒴 𝒴' t :=
    hc₂.elim (fun h _ _ ↦ by
      rw [regionSecondConfig_eq_of_regions h.1 h.2
        (H₃.mono (CubeGrid.unionSites_mono h𝒴.second_subset))
        (regionSecondField_congr_of_regions H.defined H.defined' hκ hJ₂ H.frames H.frames' hE₂ hT₂
          hthird h𝒴.subset_third hr₂ H₃ H.first_transition H.first_mem)]) id
  exact regionConfig_eq_of_regions hfirst h𝒴.isUnion_first hc₁ (H₂.mono h𝒴.first_subset)
    ((regionThirdField_congr_of_regions H.defined H.defined' hκ hJ₁ H.frames H.frames' hE₁ hE hT₁
      hfirst hsecond h𝒴.subset_second hr₁ H₂ H.inner H.second_transition H.second_mem).mono hA)

/-! ### The sum of the pieces -/

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
  {Φ : ℓ.ChainRegions → ℓ.ChainParameters → V} {D : Finset (C.pi n ℓ.ord_le).Idx} {r : ℝ}

/-- **The sum of the pieces of a term** (Core `lem:term-pieces`(i)): let `Φ` be a function of the
third configuration of the chain, holomorphic in the parameters on the domains of each piece.  The
sum of its pieces over the triples `σ` is its value at the chain with the first domain
`Y₁ = D_*^⊛` whose pairs are given on the torus, at the parameters one.

The chains are compared at the corners `t` of the parameters, in three stages: with the pair of
`𝐇₃` on `Y(σ)` and on the torus; at `s₃ = 1`, with the pair of `𝐇₂` on `Y₃(σ₁, σ₂)` and on the
torus, where the configuration `c₃` on `Y₃` is the restriction of that on the torus; and at
`s₂ = s₃ = 1`, with the pair of `𝐇₁` on `Y₂(σ₁)` and on the torus, where `c₂` on `Y₂` is the
restriction of that on the torus (Core `prop:chain-real`, `prop:chain-domains`).  The centre of a
chain may depend on `Y₁`, `Y₂` and `Y₃`, but not on `Y` (`h𝔷`). -/
theorem sum_pieceOf [ConnectedSpace G.carrier] (hκ : 0 < κ) (hR : 4 < C.R n)
    (hE₂ : E.outer.IsPairFunction) (hE₁ : E.label.IsPairFunction) (hE : E.label.HasLocalSources)
    (h𝔷 : ∀ 𝒴 : ℓ.ChainRegions, 𝔷 𝒴.torusPair = 𝔷 𝒴)
    (hΦ : ∀ 𝒴 𝒴' : ℓ.ChainRegions, ∀ t, 𝒴.first = 𝒴'.first →
      h𝒳.regionConfig hL 𝔫 R s (𝒵.withChain (𝔷 𝒴)) E F f 𝒴 (𝒴.parameters t)
          (𝔣 𝒴 (𝒴.parameters t)) =
        h𝒳.regionConfig hL 𝔫 R s (𝒵.withChain (𝔷 𝒴')) E F f 𝒴' (𝒴'.parameters t)
          (𝔣 𝒴' (𝒴'.parameters t)) →
      Φ 𝒴 (𝒴.parameters t) = Φ 𝒴' (𝒴'.parameters t))
    (hr : 1 < r)
    (hf : ∀ σ ∈ ℓ.pieceTriples 𝒳, AnalyticOnNhd ℂ (fun t ↦ Φ (ℓ.pieceRegions 𝒳 D σ)
      ((ℓ.pieceRegions 𝒳 D σ).parameters t)) (Metric.ball 0 r))
    (H₃ : ∀ σ ∈ ℓ.pieceTriples 𝒳, ∀ t ∈ ParamExp.cornerParams ℂ
      (univ.biUnion fun X : 𝒳 ↦ Cubes.enlargeIter 3 X.1) σ,
      h𝒳.AreComparable hL 𝔫 R s 𝒵 𝔷 E F f 𝔣 (ℓ.pieceRegions 𝒳 D σ)
        (ℓ.pieceRegions 𝒳 D σ).torusPair t)
    (H₂ : ∀ σ ∈ ℓ.pieceTriples 𝒳, ∀ t ∈ ParamExp.cornerParams ℂ
      (univ.biUnion fun X : 𝒳 ↦ Cubes.enlargeIter 3 X.1) σ, t 2 = 1 →
      h𝒳.ThirdDomainChange hL 𝔫 R s 𝒵 𝔷 E F f 𝔣 (ℓ.pieceRegions 𝒳 D σ).torusPair
        (ℓ.pieceRegions 𝒳 D σ).torusThird t)
    (H₁ : ∀ σ ∈ ℓ.pieceTriples 𝒳, ∀ t ∈ ParamExp.cornerParams ℂ
      (univ.biUnion fun X : 𝒳 ↦ Cubes.enlargeIter 3 X.1) σ, t 1 = 1 → t 2 = 1 →
      h𝒳.SecondDomainChange hL 𝔫 R s 𝒵 𝔷 E F f 𝔣 (ℓ.pieceRegions 𝒳 D σ).torusThird
        (ℓ.pieceRegions 𝒳 D σ).torusSecond t) :
    ∑ σ ∈ ℓ.pieceTriples 𝒳, ℓ.pieceOf 𝒳 D σ Φ =
      Φ (ℓ.pieceRegions 𝒳 D fun _ ↦ ∅).torusSecond ⟨1, 1, 1⟩ := by
  set I := univ.biUnion fun X : 𝒳 ↦ Cubes.enlargeIter 3 X.1 with hI
  have hM : 1 ≤ C.eM := by
    have := 𝔫.toBoundaryParams.eMc_add_two_le
    omega
  -- a set of outer cubes and the parameter one, added at the end
  have hsnoc {k : ℕ} {σ : Fin k → Finset (C.pi n ℓ.ord_le).Idx}
      (hσ : σ ∈ Fintype.piFinset fun _ ↦ Iᶜ.powerset) :
      (Fin.snoc σ Iᶜ : Fin (k + 1) → Finset (C.pi n ℓ.ord_le).Idx) ∈
        Fintype.piFinset fun _ ↦ Iᶜ.powerset :=
    Fintype.mem_piFinset.2 (Fin.lastCases (by simp) fun j ↦ by
      simpa only [Fin.snoc_castSucc] using Fintype.mem_piFinset.1 hσ j)
  have htsnoc {k : ℕ} {σ : Fin k → Finset (C.pi n ℓ.ord_le).Idx}
      {t : Fin k → (C.pi n ℓ.ord_le).Idx → ℂ} (ht : t ∈ ParamExp.cornerParams ℂ I σ) :
      (Fin.snoc t 1 : Fin (k + 1) → (C.pi n ℓ.ord_le).Idx → ℂ) ∈ ParamExp.cornerParams ℂ I
        (Fin.snoc σ Iᶜ : Fin (k + 1) → Finset (C.pi n ℓ.ord_le).Idx) :=
    Fin.lastCases ⟨Iᶜ, by simp, by rw [Fin.snoc_last, union_compl, piecewise_univ]⟩ fun j ↦ by
      simpa only [Fin.snoc_castSucc] using ht j
  have key := ParamExp.sum_stagesCoeff_three_of_corners (N := I) hr
    (f₃ := fun σ t ↦ Φ (ℓ.pieceRegions 𝒳 D σ) ((ℓ.pieceRegions 𝒳 D σ).parameters t))
    (f₂ := fun σ t ↦ Φ (ℓ.pieceRegions 𝒳 D (Fin.snoc σ Iᶜ)).torusPair
      ((ℓ.pieceRegions 𝒳 D (Fin.snoc σ Iᶜ)).torusPair.parameters t))
    (f₁ := fun σ t ↦ Φ (ℓ.pieceRegions 𝒳 D
        (Fin.snoc (Fin.snoc σ Iᶜ : Fin 2 → Finset (C.pi n ℓ.ord_le).Idx) Iᶜ)).torusThird
      ((ℓ.pieceRegions 𝒳 D
        (Fin.snoc (Fin.snoc σ Iᶜ : Fin 2 → Finset (C.pi n ℓ.ord_le).Idx) Iᶜ)).torusThird.parameters
          t))
    (f₀ := fun t ↦ Φ (ℓ.pieceRegions 𝒳 D fun _ ↦ ∅).torusSecond
      ((ℓ.pieceRegions 𝒳 D fun _ ↦ ∅).torusSecond.parameters t)) hf
    (fun σ hσ t ht ↦ ?_) (fun σ hσ t ht ↦ ?_) (fun σ hσ t ht ↦ ?_)
  · exact key.trans (congrArg _ (ChainRegions.parameters_torusSecond _))
  · rw [torusPair_pieceRegions_congr (σ := Fin.snoc (Fin.init σ) Iᶜ) (σ' := σ) rfl rfl]
    exact hΦ _ _ t rfl (regionConfig_eq_of_areComparable (H₃ σ hσ t ht)
      (h𝒳.isReachedAt_pieceRegions hR hM D ht) hκ hE₂ hE₁ hE rfl Subset.rfl Subset.rfl
      (subset_univ _) (.inl ⟨rfl, by rw [h𝔷]⟩) (.inl ⟨rfl, by rw [SecondCentresAgree, h𝔷]; rfl⟩)
      (by rw [ThirdCentresAgree, h𝔷]; rfl))
  · have h := H₂ _ (hsnoc hσ) _ (htsnoc ht) rfl
    rw [torusThird_pieceRegions_congr (σ := Fin.snoc (Fin.snoc (Fin.init σ) Iᶜ :
      Fin 2 → Finset (C.pi n ℓ.ord_le).Idx) Iᶜ) (σ' := Fin.snoc σ Iᶜ) rfl]
    exact hΦ _ _ _ rfl (regionConfig_eq_of_areComparable h.toAreComparable
      (h𝒳.isReachedAt_pieceRegions hR hM D (htsnoc ht)).torusPair hκ hE₂ hE₁ hE rfl Subset.rfl
      (subset_univ _) Subset.rfl (.inr h.first_restricts) (.inl ⟨rfl, h.second_centres⟩)
      h.third_centres)
  · have ht' := htsnoc (htsnoc ht)
    have h := H₁ _ (hsnoc (hsnoc hσ)) _ ht' rfl rfl
    rw [torusSecond_pieceRegions] at h
    exact hΦ _ _ _ rfl (regionConfig_eq_of_areComparable h.toAreComparable
      (h𝒳.isReachedAt_pieceRegions hR hM D ht').torusThird hκ hE₂ hE₁ hE rfl
      (subset_univ _) Subset.rfl Subset.rfl (.inl ⟨rfl, h.first_centres⟩) (.inr h.second_restricts)
      h.third_centres)

end AreSmallOld

end Label

end CoreLean.WilsonLoop
