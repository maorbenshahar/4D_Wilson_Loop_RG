module

public import CoreLean.WilsonLoop.Core.ExplicitConditionsStep
public import CoreLean.WilsonLoop.Proof.LowerScaleActualBase

/-!
# Domains of the lower readings

## Main statements

* `IsConstructionPair.mem_lowerRegular` gives the first-family domain on
  the part of the cell in Λⱼ.
* `IsConstructionPair.mem_lowerSecond` gives both the scaled construction
  and the second-family domain on the union of the cubes of X.
* `IsConstructionPair.baseRead_on_cell` works with roots on a larger set.

## Implementation notes

The set Q_* need not be a union of cubes. We take the formation on a larger
domain and restrict its representative and its interior current separately.
The conditions of the space on boxes up to side 20 L M aⱼ and the derived
charts are the additional inputs of the inclusion in the first family
(`HasLowerRegularGauges`; over regular fields they are proved in
`Proof/LowerBoxGaugesDomains.lean`).

## References

Core `prop:lower-scale-chain`, `lem:sets-in-spaces`, `prop:chain-membership`,
`cor:sets-second-family`, `lem:base-current`.
-/

@[expose] public section

noncomputable section

open Finset

namespace CoreLean.WilsonLoop

open LatticePaths CubeGrid

variable {N j n m : ℕ} [NeZero N] {G : GaugeGroup N} {C : CubeSystem}
  {P : PairSpaceParams N C G} {𝓚 : ConstructionClasses C G} {R : EvaluationRadii}
  {D : ℕ → Set (Finset (Site C.size))} {ℓ : Label C n} {ℓ' : Label C (m + 1)}
  {X Y : Finset (Site C.size)} {q : PairOn N X} {U : SupportField G Y}
  {o : ℕ∞} {κ : ConstructionKind} {B : Form1 N C.size} {α₀ α₁ : ℝ}
  {hj : j ≤ C.k} {b : (C.pi j hj).Idx} {Pe : Type*} {A : TermArgument N C.size Pe}

/-- Inputs of Core `lem:sets-in-spaces` on a reading set. The gauges are
required also on boxes not tested by (E2). Condition (iv) concerns the same
real field as the one in the formation. -/
structure HasLowerRegularGauges (P : PairSpaceParams N C G) (j : ℕ)
    (q : PairOn N X) (V : SupportField G X) (α₀ : ℝ) : Prop where
  box : ∀ H : CoverBox, H.IsUnionOfCubes (C.L ^ (C.eM + j)) →
    H.side ≤ 20 * C.L * C.M * C.L ^ j → (∀ z ∈ H.sites, ofs 0 z ∈ X) →
    HasGaugeOn G (C.spacing 0) (V.extend 1).toConfig H.sites (C.spacing j)
      (H.side * C.spacing 0 / C.spacing j * P.Br * α₀)
  derived : P.setting.Derived j X α₀ (V.extend 1).toConfig q.toConfig

/-- The additional inputs hold at the trivial root for every nonnegative radius. -/
theorem HasLowerRegularGauges.trivial (h : 0 ≤ α₀) :
    HasLowerRegularGauges P j (PairOn.trivial : PairOn N X) 1 α₀ := by
  constructor
  · exact (isPairSpaceRep_trivial (C := C) (G := G) (j := j) (X := X) (βd := P.βd)
      P.Br_nonneg h h h).box
  · rw [SupportField.toConfig_extend_one_one, PairOn.toConfig_trivial]
    exact P.setting.derived_one _ _ h

namespace IsConstructionPair

/-- The shallow alternatives of Core `prop:lower-scale-chain`, both for Q_*
and for the set of a coupling term. -/
theorem mem_lowerLayer (h : IsConstructionPair P D R 𝓚 o κ ℓ.Ω j Y (A.pairOn Y) U B)
    (hXY : X ⊆ Y) : A.pairOn X ∈ layerPairSpace P ℓ.Ω j X R.ρ₀ R.ρ₁ :=
  PairOn.restrict_mem_layerPairSpace
    (constructionPairs_subset_layerPairSpace
      (show A.pairOn Y ∈ constructionPairs P D R 𝓚 ℓ.Ω j Y from ⟨_, _, _, _, h⟩)) hXY h.le_k

/-- The conditions (i)–(iii) of Core `def:pair-space` on a subset of Ωⱼ, for the real part of the
actual formation. All the bounds apart from the gauges of the large boxes follow from (E1)–(E4). -/
theorem exists_isPairSpaceRep_on_subset
    (h : IsConstructionPair P D R 𝓚 o κ ℓ.Ω j Y (A.pairOn Y) U B)
    (hXY : X ⊆ Y) (hX : X ⊆ ℓ.Ω j) (h₀ : R.ρ₀ j ≤ α₀) (h₁ : R.ρ₁ j ≤ α₁)
    (hbox : ∀ H : CoverBox, H.IsUnionOfCubes (C.L ^ (C.eM + j)) →
      H.side ≤ 20 * C.L * C.M * C.L ^ j → (∀ z ∈ H.sites, ofs 0 z ∈ X) →
      HasGaugeOn G (C.spacing 0) ((SupportField.restrict X (U.extend 1)).extend 1).toConfig
        H.sites (C.spacing j) (H.side * C.spacing 0 / C.spacing j * P.Br * α₀)) :
    ∃ F, IsPairSpaceRep C G P.βd P.Br j α₀ α₁ α₀ (A.pairOn X)
      (SupportField.restrict X (U.extend 1)) F := by
  obtain ⟨F, K, hr⟩ := h.hasExplicitConditions
  have hm := (hr.restrict hXY h.le_k).mono P.Br_nonneg
    (R.plusBounds_leUpTo_ofRadii P.β_pos.le P.β_lt_one.le)
  have he := hm.mono P.Br_nonneg (LayerBounds.leUpTo_ofRadii P.β_lt_one.le
    (fun l _ ↦ le_max_left (R.ρ₀ l) α₀) (fun l _ ↦ le_max_left (R.ρ₁ l) α₁))
  refine ⟨F, ?_⟩
  simpa only [max_eq_right h₀, max_eq_right h₁, TermArgument.pairOn, PairOn.restrict_ofConfig] using
    he.isPairSpaceRep_of_subset hX (by simpa only [max_eq_right h₀] using hbox)

/-- Core `lem:sets-in-spaces` on a subset of Ωⱼ. Use the representative
of the actual formation. All the bounds apart from the large boxes and the
derived charts follow from (E1)–(E4). -/
theorem mem_pairSpace_on_subset
    (h : IsConstructionPair P D R 𝓚 o κ ℓ.Ω j Y (A.pairOn Y) U B)
    (hXY : X ⊆ Y) (hX : X ⊆ ℓ.Ω j) (h₀ : R.ρ₀ j ≤ α₀) (h₁ : R.ρ₁ j ≤ α₁)
    (hg : HasLowerRegularGauges P j (A.pairOn X) (SupportField.restrict X (U.extend 1)) α₀) :
    A.pairOn X ∈ pairSpace P j X α₀ α₁ α₀ := by
  obtain ⟨F, hF⟩ := h.exists_isPairSpaceRep_on_subset hXY hX h₀ h₁ hg.box
  exact ⟨_, F, hF, hg.derived⟩

/-- The regular part of the cell is read only in Λⱼ, including in the collar. -/
theorem mem_lowerRegular (T : TermAction N C Pe)
    (h : IsConstructionPair P D R 𝓚 o κ ℓ.Ω j Y (A.pairOn Y) U B)
    (hY : ℓ.lowerCellCube hj b ⊆ Y) (h₀ : R.ρ₀ j ≤ α₀) (h₁ : R.ρ₁ j ≤ α₁)
    (hg : HasLowerRegularGauges P j (A.pairOn (ℓ.lowerCellCube hj b ∩ ℓ.Λ j))
      (SupportField.restrict _ (U.extend 1)) α₀) :
    A.pairOn _ ∈ pairSpace P j (T.termSites ℓ (.cell j hj b) ∩ ℓ.Λ j) α₀ α₁ α₀ :=
  h.mem_pairSpace_on_subset (inter_subset_left.trans hY)
    (inter_subset_right.trans (ℓ.Λ_subset_Ω j)) h₀ h₁ hg


/-- A minimiser formation can be read with any family of domains containing
its own domain. It has no earlier domains in its formation. This covers the
background when its original domains were cut down to the support. -/
theorem minimiser_changeDomains {D' : ℕ → Set (Finset (Site C.size))}
    {Ω : ℕ → Finset (Site C.size)} {p : PairOn N Y}
    (h : IsConstructionPair P D R 𝓚 o κ Ω j Y p U B) (hk : κ = .minimiser)
    (hY : Y ∈ D' j) : IsConstructionPair P D' R 𝓚 o κ Ω j Y p U B := by
  induction h with
  | trivial _ hj => exact .trivial hY hj
  | minimiser _ hj hr he => exact .minimiser hY hj hr he
  | chain => contradiction
  | step _ _ _ _ hs => cases hs <;> contradiction
  | gauge _ u ih => exact .gauge (ih hk hY) u

/-- The formation may be on the domain of the chain, with only Q_* used
for its gauge. Restrict the equality of the currents to the interior bonds
of Q_* before applying `lem:base-smooth`. -/
theorem baseRead_on_cell [CompactSpace G.carrier] [ConnectedSpace G.carrier]
    {s t β' : ℝ} {Ω : ℕ → Finset (Site C.size)}
    (h : IsConstructionPair P D R 𝓚 o κ Ω m Y (A.pairOn Y) U B)
    (hc : 𝓚.HasRootCurrents P) (hk : κ.IsRoot) (hY : ℓ.lowerCellCube hj b ⊆ Y)
    (hr : (A.pairOn (ℓ.lowerCellCube hj b)).IsReal G)
    (hi : j + 2 ≤ ℓ.cellLayer hj b) (hT : 32 * C.M * C.L ^ C.k ≤ C.size)
    (hs : s ∈ Set.Ioc (0 : ℝ) (1 / 32))
    (ht : (base_smooth P.setting.hG).choose * (s + s + s) ≤ t)
    (hβ : β' ∈ Set.Ioc 0 P.βd)
    (hg : ℓ.HasCurrentGauge hj b P.setting.hG (A.pairOn (ℓ.lowerCellCube hj b)).toConfig s β') :
    Nonempty (A.BaseRead (C := C) P.setting.hG (ℓ.lowerCellCube hj b) j
      (ℓ.cellLayer hj b) P.βd t β') := by
  have he := (h.eqOnInterior_basePair_of_isRoot hc hk).restrict_basePair hY
  rw [h.moveField_eq_zero hk] at he
  have hji : j ≤ ℓ.cellLayer hj b := by omega
  refine TermArgument.baseRead_of_current hr he
    (isGeodesicallyConvexAt_siteBox _ (Label.lowerCellCube_small hi hT) _) hs ht ?_
    (hg.norm_current_le hji hs.1.le)
  rw [C.spacing_div_spacing_eq_inv_pow hji]
  exact hg.isSmoothPair hr.isGField_toConfig hs.1.le hβ

/-- Core `prop:lower-scale-chain`, the second family at an interior domain.
Both roots and moves are allowed on the coarser domain. The separate
gauge input is (E2) on X from `lem:layer-gauges`. The second inclusion is
`cor:sets-second-family` at this very X. -/
theorem mem_lowerSecond {S : DensitySpaces N C} {Cα c : ℝ} {z : (C.cells j hj).Idx}
    {Z : Finset (C.pi j hj).Idx} (T : TermAction N C Pe)
    (h : IsConstructionPair P C.domainSites R 𝓚 o κ ℓ'.Ω (m + 1) Y (A.pairOn Y) U B)
    (hR : (R.toStepRadii P.β Cα c).IsValid N C.L) (hComplex : G.carrier ≤ G.complexified)
    (hL : 28 ≤ C.L) (hj₁ : 1 ≤ j) (hjn : j < n) (hjm : j ≤ m)
    (hZ : Z ∈ ℓ.baseDomains hj z) (hY : (C.pi j hj).unionSites Z ⊆ Y)
    (hΩ : ∀ l ≤ j, ℓ.Ω l ⊆ ℓ'.Ω l)
    (hE₂ : HasLayerGauges C G P.Br ℓ.Ω j ((C.pi j hj).unionSites Z)
      (R.scaledBounds P.β j).box
      ((SupportField.restrict ((C.pi j hj).unionSites Z) (U.extend 1)).extend 1).toConfig)
    (hS : S.ContainsLowerPairs ℓ P R 𝓚) :
    A.pairOn _ ∈ scaledConstructionPairs P C.domainSites R 𝓚 ℓ.Ω j
        (T.termSites ℓ (.second j hj z Z)) ∧
      A.pairOn _ ∈ S.derived j hj Z := by
  obtain ⟨hD, -, hΛ⟩ := mem_filter.1 hZ
  have hX := (C.unionSites_mem_domainSites hj).2 (Cubes.mem_domains.1 hD)
  have hm := h.restrict_mem_scaledConstructionPairs_of_stepRadii hR hComplex hL hjm hY hX
    ℓ'.isStepSeparated ℓ.Ω_zero hΩ hE₂
  exact ⟨hm, hS j hj hj₁ hjn Z hD hΛ hm⟩

end IsConstructionPair

end CoreLean.WilsonLoop

end
