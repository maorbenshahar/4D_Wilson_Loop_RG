module

public import CoreLean.WilsonLoop.Proof.InteriorConstituents
public import CoreLean.WilsonLoop.Proof.StepGroup
public import CoreLean.WilsonLoop.Proof.TermFactors

/-!
# Interior groups and groups at the collar — [WL] `sec:new-region`

## Main definitions

* `StepGroup.IsInterior` and `StepGroup.IsAtCollar` test the entire domain against the
  `2q` layers about the complement of the integration region (`def:interior-groups`).
* `StepGroup.toFlat` reads the same constituents on the term without large-field regions.

## Main statements

* `StepGroup.toInsertionGroup_toFlat` preserves the geometry, including the intervals,
  size and extent. `StepGroup.IsInterior.numericalFactor_toFlat` compares all scalar factors
  given the interior activity equalities at the configuration and reference data.
* `StepGroup.IsInterior.numericalFactor_smul_eq` transfers the scalar multiple of a common
  contraction when the marked tensors agree off the collar.
* `StepGroup.tsum_interior_le` and `StepGroup.tsum_production_interior_le` compare sums over
  interior groups with the flat majorants of `prop:interior-groups`(iii).

## Implementation notes

The old form is common to the two terms. Their vacuum polymers are the connected unions
meeting `Λ` and all connected unions, respectively. `StepGroup` records links and vacuum
occurrences. Collar occurrences are separate in [WL]. A domain containing one must meet
the collar, so the interior groups use just the existing data. The injection of these data
works even without the collar test. The comparison of factors uses that test.

## References

[WL] `lem:interior-constituents`, `def:interior-groups`, `prop:interior-groups`(i), (iii).
-/

@[expose] public section

open Finset
open scoped ENNReal

noncomputable section

namespace CoreLean.WilsonLoop

open TermConstituent

variable {C : CubeSystem} {κ : Type*} [DecidableEq κ] {γ : κ → List (Bond C.size)}
  {k : ℕ} {hk : k ≤ C.k} {hk' : k + 1 ≤ C.k}

/-- Changing the vacuum gas preserves a term if every admissible cluster remains admissible.
This is the validity step of [WL] `prop:interior-groups`(i). -/
theorem TermConstituent.IsTerm.mono_vacuum
    {Inc : TermGroup C γ hk → TermGroup C γ hk → Prop}
    {Old : Multiset (TermGroup C γ hk) → Prop}
    {V V' : Multiset (Finset (C.pi (k + 1) hk').Idx) → Prop}
    {s : Finset (TermConstituent γ hk hk')} (hs : IsTerm Inc Old V s)
    (h : ∀ Γ, V Γ → V' Γ) : IsTerm Inc Old V' s := by
  refine ⟨hs.toIsValidTerm, ?_, hs.touchingValid⟩
  rintro (a | M) ha
  · cases a <;> exact hs.isValidConstituent _ ha
  · exact ⟨hs.isMarked ha, fun _ hl ↦ h _ (hs.isVac_of_mem_links ha hl),
      fun _ hΓ ↦ h _ (hs.isVac_of_mem_vacuum ha hΓ)⟩

namespace StepGroup

variable {N : ℕ} {G : GaugeGroup N} {t : CoreTerm C G k} {d : κ → ℕ}
  {F : DressedLoopForm t γ (d := d)}
  {P : Finset (Finset (C.pi (k + 1) hk').Idx)}
  {U : Finset (C.pi (k + 1) hk').Idx}

/-- [WL] `prop:interior-groups`(i), the group on `ℓ₀`. Every polymer meeting `U` is a
connected union. Changing the gas leaves the singleton merge class and all its ties intact. -/
def toFlat (A : StepGroup hk' F (Cubes.polymersMeeting U)) :
    StepGroup hk' F (Cubes.domains (C.pi (k + 1) hk').num) where
  constituents := A.constituents
  isGroup := {
    isMergeConnected := A.isGroup.isMergeConnected
    pairwise_admissible := A.isGroup.pairwise_admissible
    valid := fun s hs ↦ (A.isGroup.valid s hs).mono_vacuum fun _ hΓ ↦
      ⟨hΓ.1, fun _ hZ ↦ Cubes.polymersMeeting_subset_domains _ (hΓ.2 _ hZ)⟩
    pairwise := A.isGroup.pairwise }
  mem_groups := A.mem_groups

@[simp]
theorem constituents_toFlat (A : StepGroup hk' F (Cubes.polymersMeeting U)) :
    A.toFlat.constituents = A.constituents := rfl

/-- The comparison of [WL] `prop:interior-groups`(iii) counts no flat group twice,
even when several groups have the same geometry. -/
theorem toFlat_injective :
    Function.Injective (toFlat (hk' := hk') (F := F) (U := U)) := by
  intro A B h
  have he := congrArg StepGroup.constituents h
  exact StepGroup.ext he

variable [Finite κ]

/-- [WL] `prop:interior-groups`(i). The predicate choosing the geometry uses only the old
form and the constituents, so both choices agree by proof irrelevance. -/
@[simp]
theorem toInsertionGroup_toFlat (A : StepGroup hk' F (Cubes.polymersMeeting U)) :
    A.toFlat.toInsertionGroup = A.toInsertionGroup := rfl

/-- An interior group of [WL] `def:interior-groups`. Take `Λ = ℓ.Λ (k + 1)` and
`q = stepRange rm RK C.M`. -/
def IsInterior (A : StepGroup hk' F P) (Λ : Finset (Site C.size)) (q : ℕ) : Prop :=
  Disjoint A.toInsertionGroup.domain (collarCubes (C.pi (k + 1) hk') Λᶜ (2 * q))

/-- A group at the collar of [WL] `def:interior-groups`. -/
def IsAtCollar (A : StepGroup hk' F P) (Λ : Finset (Site C.size)) (q : ℕ) : Prop :=
  ¬A.IsInterior Λ q

variable {A : StepGroup hk' F P} {Λ : Finset (Site C.size)} {q : ℕ}
  {M : MarkedConstituent (C.pi k t.label.ord_le) (C.pi (k + 1) hk')
    (TermGroup C γ t.label.ord_le)}

theorem isAtCollar_iff :
    A.IsAtCollar Λ q ↔
      ∃ c ∈ A.toInsertionGroup.domain, c ∈ collarCubes (C.pi (k + 1) hk') Λᶜ (2 * q) :=
  not_disjoint_iff

/-- Every group is interior on the flat term ([WL] `def:interior-groups`). -/
@[simp]
theorem isInterior_univ (A : StepGroup hk' F P) (q : ℕ) : A.IsInterior univ q := by
  simp [IsInterior]

/-- The domain, including all cubes of the intervals, lies in the integration region
with a margin of `2q` cube sides ([WL] after `def:interior-groups`). -/
theorem IsInterior.siteNbhd_domain_subset (hA : A.IsInterior Λ q) :
    siteNbhd ((C.pi (k + 1) hk').unionSites A.toInsertionGroup.domain)
      (2 * q * (C.pi (k + 1) hk').side) ⊆ Λ :=
  CubeGrid.disjoint_collarCubes_iff.1 hA

/-- The marked polymer and its links and vacuum occurrences avoid the collar together
([WL] after `def:interior-groups`). -/
theorem IsInterior.disjoint_support (hA : A.IsInterior Λ q) (hM : .inr M ∈ A.constituents) :
    Disjoint M.support (collarCubes (C.pi (k + 1) hk') Λᶜ (2 * q)) := by
  apply Disjoint.mono_left _ hA
  exact (Cubes.subset_enlarge _).trans (subset_union_left.trans (A.bodyCubes_subset_domain hM))

/-- The marked polymer itself avoids the collar ([WL] `prop:interior-groups`(i)). -/
theorem IsInterior.disjoint_polymer (hA : A.IsInterior Λ q) (hM : .inr M ∈ A.constituents) :
    Disjoint M.polymer (collarCubes (C.pi (k + 1) hk') Λᶜ (2 * q)) :=
  (hA.disjoint_support hM).mono_left (M.polymer_subset_domain.trans subset_union_left)

/-- The scalar part of a group insertion ([WL] `def:groups-of-step`). The activities `H`
are taken at the evaluation point, `R` at the reference data. The factors `exp(-Ψ⁰)`
belong to the marked tensors. -/
def numericalFactor (A : StepGroup hk' F P) (H R : P → ℂ) : ℂ :=
  termFactor (linkFactor (Cubes.clusterWeight P H) (Cubes.clusterWeight P R))
    (vacuumOccurrenceFactor (Cubes.clusterWeight P R)) F.clusterNumber A.constituents

variable {H R : Cubes.polymersMeeting ((C.pi (k + 1) hk').inner Λ) → ℂ}
  {H₀ R₀ : Cubes.domains (C.pi (k + 1) hk').num → ℂ}

/-- If the support of a collar occurrence lies in the domain, the group is at the collar
([WL] after `def:interior-groups`). The criterion also applies to additional occurrences
whose supports are included in the domain. -/
theorem isAtCollar_of_sub_ne_zero
    (hR : (C.pi (k + 1) hk').InteriorAgreement Λ (2 * q) R R₀)
    {Γ : Multiset (Finset (C.pi (k + 1) hk').Idx)}
    (hΓ : Γ.sup ⊆ A.toInsertionGroup.domain)
    (hne : Cubes.clusterWeight _ R Γ - Cubes.clusterWeight _ R₀ Γ ≠ 0) :
    A.IsAtCollar Λ q := by
  obtain ⟨Z, hZ, c, hc, hcoll⟩ := hR.exists_mem_collar_of_sub_ne_zero hne
  exact isAtCollar_iff.2 ⟨c, hΓ (Multiset.le_sup hZ hc), hcoll⟩

/-- [WL] `prop:interior-groups`(i) for the numerical factors. This includes the carrier
multiplicities, as the set of marked polymers is unchanged. -/
theorem IsInterior.numericalFactor_toFlat
    {B : StepGroup hk' F (Cubes.polymersMeeting ((C.pi (k + 1) hk').inner Λ))}
    (hB : B.IsInterior Λ q)
    (hH : (C.pi (k + 1) hk').InteriorAgreement Λ (2 * q) H H₀)
    (hR : (C.pi (k + 1) hk').InteriorAgreement Λ (2 * q) R R₀) :
    B.toFlat.numericalFactor H₀ R₀ = B.numericalFactor H R := by
  unfold numericalFactor termFactor
  rw [constituents_toFlat]
  refine prod_congr rfl ?_
  rintro ((W | o) | M) hM <;> simp only [constituentFactor]
  have hd := hB.disjoint_support hM
  apply congrArg₂ (· * ·)
  · refine prod_congr rfl fun l hl ↦ ?_
    have hΓ := fun Z hZ ↦ hd.mono_left ((M.subset_domain_of_mem_links hl (Z := Z) hZ).trans
      subset_union_left)
    rw [linkFactor, linkFactor, hH.clusterWeight_eq hΓ, hR.clusterWeight_eq hΓ]
  · refine prod_congr rfl fun Γ hΓ ↦ ?_
    have hc := fun Z (hZ : Z ∈ Γ) ↦ hd.mono_left ((Multiset.le_sup hZ).trans
      ((le_sup (f := Multiset.sup) hΓ).trans subset_union_right))
    rw [vacuumOccurrenceFactor, vacuumOccurrenceFactor, hR.clusterWeight_eq hc]

/-- The comparison of [WL] `prop:interior-groups`(i) through a common contraction. Freeze
the transports, untouched insertions and flat normalisations in `word`. The remaining
inputs are the marked tensors, which may have different types for different polymers.
The contraction itself can be arbitrary. -/
theorem IsInterior.numericalFactor_smul_eq
    {B : StepGroup hk' F (Cubes.polymersMeeting ((C.pi (k + 1) hk').inner Λ))}
    (hB : B.IsInterior Λ q)
    (hH : (C.pi (k + 1) hk').InteriorAgreement Λ (2 * q) H H₀)
    (hR : (C.pi (k + 1) hk').InteriorAgreement Λ (2 * q) R R₀)
    {E : B.constituents.toRight → Type*} {V : Type*} [SMul ℂ V]
    (word : (∀ M, E M) → V) {Y Y₀ : ∀ M, E M}
    (hY : ∀ M : B.constituents.toRight,
      Disjoint M.val.polymer (collarCubes (C.pi (k + 1) hk') Λᶜ (2 * q)) → Y M = Y₀ M) :
    B.numericalFactor H R • word Y = B.toFlat.numericalFactor H₀ R₀ • word Y₀ := by
  have h : Y = Y₀ := funext fun M ↦ hY M (hB.disjoint_polymer (mem_toRight.1 M.property))
  rw [hB.numericalFactor_toFlat hH hR, h]

/-- Transfer of a flat majorant to any selection of interior groups
([WL] `prop:interior-groups`(iii)). The selection can test the place, the species and
the constituents of the flat group. The weights can include the extra size exponential
of `eq:size-bound`. No summability assumption is needed. -/
theorem tsum_interior_le (Λ : Finset (Site C.size)) (q : ℕ)
    (s : Set (StepGroup hk' F (Cubes.domains (C.pi (k + 1) hk').num)))
    (f : StepGroup hk' F (Cubes.polymersMeeting U) → ℝ≥0∞)
    (f₀ : StepGroup hk' F (Cubes.domains (C.pi (k + 1) hk').num) → ℝ≥0∞)
    (h : ∀ B, B.IsInterior Λ q → B.toFlat ∈ s → f B ≤ f₀ B.toFlat) :
    ∑' B, {B | B.IsInterior Λ q ∧ B.toFlat ∈ s}.indicator f B ≤
      ∑' B, s.indicator f₀ B := by
  refine le_trans ?_ (tsum_comp_le_tsum_of_injective
    (toFlat_injective (U := U)) (s.indicator f₀))
  refine tsum_le_tsum fun B ↦ ?_
  by_cases hB : B.IsInterior Λ q ∧ B.toFlat ∈ s
  · rw [Set.indicator_of_mem hB]
    exact (h B hB.1 hB.2).trans_eq (Set.indicator_of_mem hB.2 f₀).symm
  · rw [Set.indicator_of_notMem hB]
    exact zero_le

/-- The production sum over the present interior groups is bounded by the flat sum
with suprema over the union of the two spaces ([WL] `prop:interior-groups`(ii)–(iii)).
Here `Y` and `c` are the common insertion after subtraction and the common subtracted
number from (i). Index the spaces and the tensors by the flat group so the domain and
intervals can vary. Take `W` to be the exponential weight and `s`
to select the groups made at a place, optionally restricted to a species. -/
theorem tsum_production_interior_le (Λ : Finset (Site C.size)) (q : ℕ)
    (s : Set (StepGroup hk' F (Cubes.domains (C.pi (k + 1) hk').num)))
    {X E : StepGroup hk' F (Cubes.domains (C.pi (k + 1) hk').num) → Type*}
    [∀ B, NormedAddCommGroup (E B)]
    (S S₀ : ∀ B, Set (X B)) (Y : ∀ B, X B → E B)
    (c : StepGroup hk' F (Cubes.domains (C.pi (k + 1) hk').num) → ℂ)
    (W : StepGroup hk' F (Cubes.domains (C.pi (k + 1) hk').num) → ℝ≥0∞) :
    ∑' B,
      {B : StepGroup hk' F (Cubes.polymersMeeting ((C.pi (k + 1) hk').inner Λ)) |
        B.IsInterior Λ q ∧ B.toFlat ∈ s}.indicator (fun B ↦
        W B.toFlat * #B.toInsertionGroup.domain *
        ((⨆ p ∈ S B.toFlat, ‖Y B.toFlat p‖ₑ) + ‖c B.toFlat‖ₑ)) B ≤
    ∑' B, s.indicator (fun B ↦ W B * #B.toInsertionGroup.domain *
      ((⨆ p ∈ S₀ B ∪ S B, ‖Y B p‖ₑ) + ‖c B‖ₑ)) B := by
  refine tsum_interior_le Λ q s _ _ fun B _ _ ↦ ?_
  rw [toInsertionGroup_toFlat]
  exact mul_le_mul' le_rfl (add_le_add (biSup_mono Set.subset_union_right) le_rfl)

end StepGroup

end CoreLean.WilsonLoop
