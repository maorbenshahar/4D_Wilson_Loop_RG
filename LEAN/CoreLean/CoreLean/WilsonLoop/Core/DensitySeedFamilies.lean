module

public import CoreLean.WilsonLoop.Core.ConnectedRefinement
public import CoreLean.WilsonLoop.Core.DensitySeeds
public import CoreLean.WilsonLoop.Core.SeedData

/-!
# The seeds of a local density and their admissible families

The operation `𝐑` of the order `n` is exponentiated about a term `t₀` (the Core's `𝔫`) of a density
which is indexed by histories (`Continuum Limit Drafts/BALABAN_CORE.tex`, `lem:operation-seeds`).
By `lem:local-density-seeds`(i) the small and old components of the terms of the density with their
marks, their bodies, and the families which may be put into `t₀` satisfy the conditions (i), (ii) of
`def:seed-data`.  This file forms them as `Cubes.SeedFamilies` in the grid `π_n`.

## Main definitions

* `CoreLean.WilsonLoop.Density.HistoryIndexing.IsSeed`, `HistoryIndexing.Seed`: the seeds, which are
  the small and old components of the terms of the density with their marks.
* `HistoryIndexing.seedFamilies`: the seeds with their bodies and the admissible families over `t₀`.

## Main statements

* `HistoryIndexing.mem_admissible`, `HistoryIndexing.IsSeedFamily.exists_map_eq`: the admissible
  families are the families of `lem:local-density-seeds`.

## Implementation notes

* **Finite marks.**  The Core's marks are a finite set, which makes the seeds a finite set.
* **The set `𝒮`** of the seeds with the condition (iv) of `def:treated-components` is an argument
  which the caller fixes, as in `HistoryIndexing.IsSeedTerm`.

## References

* Core, `def:seed-data`, `lem:operation-seeds`, `lem:local-density-seeds`.
-/

@[expose] public section

open Finset

namespace CoreLean.WilsonLoop

open Cubes CubeGrid
open PolymerGrid (NotSim)

variable {N : ℕ}

/-! ### The bodies -/

namespace CubeSystem.HistorySeed

variable {C : CubeSystem} {n : ℕ} {hn : n ≤ C.k} {A : Type*}

/-- Finitely many marks give finitely many seeds. -/
instance [Finite A] : Finite (C.HistorySeed n hn A) :=
  Finite.of_injective (β := Σ K : Finset (C.r n hn).Idx,
    {q : C.HistorySlot n hn // q.sites ⊆ (C.r n hn).unionSites K} → A)
    (fun σ ↦ ⟨σ.cubes, σ.marks⟩) fun _ _ h ↦ by
      obtain ⟨h₁, h₂⟩ := Sigma.mk.inj_iff.1 h
      exact HistorySeed.ext h₁ h₂

variable {σ : C.HistorySeed n hn A}

/-- The body of a connected component is connected (Core, `lem:operation-seeds`, the proof of
(i)). -/
theorem isConn_body (h : IsConn σ.cubes) (w : ℕ) : IsConn (σ.body w) :=
  IsConn.refine (C.pi_side_dvd_r hn) (h.enlargeIter _)

end CubeSystem.HistorySeed

namespace Label.IsSmallOld

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : OperationParams}
  {X : Finset (C.pi n ℓ.ord_le).Idx}

/-- A small and old component as a union of cubes of `𝗋_n` is connected. -/
theorem isConn_cover (hX : ℓ.IsSmallOld P X) :
    Cubes.IsConn (cover (C.pi n ℓ.ord_le) (C.r n ℓ.ord_le) X) :=
  IsConn.cover (C.pi_side_dvd_r ℓ.ord_le) (isConn_of_mem_largeComponents hX.mem_largeComponents)

end Label.IsSmallOld

namespace Density.HistoryIndexing

variable {C : CubeSystem} {G : GaugeGroup N} {n : ℕ} {ϱ : Density C G n} {hn : n ≤ C.k} {A : Type}
  (I : ϱ.HistoryIndexing hn A)

/-! ### The seeds -/

/-- **A seed of a density** (Core, `lem:local-density-seeds`, `lem:operation-seeds`): a small and
old component of a term with the marks of its index at the slots in it, which belongs to the set `𝒮`
of the seeds with the condition (iv) of `def:treated-components`. -/
def IsSeed (P : OperationParams) (𝒮 : Set (C.HistorySeed n hn A)) (σ : C.HistorySeed n hn A) :
    Prop :=
  σ ∈ 𝒮 ∧ ∃ t, (ϱ.term t).label.IsSmallOld P σ.component ∧
    ∀ q (hq : q.sites ⊆ (C.r n hn).unionSites σ.cubes), I.index t q = σ.marks ⟨q, hq⟩

/-- The type of the seeds of a density. -/
def Seed (P : OperationParams) (𝒮 : Set (C.HistorySeed n hn A)) : Type := {σ // I.IsSeed P 𝒮 σ}

variable {I} {P : OperationParams} {𝒮 : Set (C.HistorySeed n hn A)} {t₀ t t' : ϱ.Index}

/-- The seeds of the family of a term `t_F` are seeds. -/
theorem IsSeedTerm.isSeed {F : Finset (C.HistorySeed n hn A)} (h : I.IsSeedTerm P 𝒮 t₀ F t)
    {σ : C.HistorySeed n hn A} (hσ : σ ∈ F) : I.IsSeed P 𝒮 σ :=
  ⟨h.mem_seeds σ hσ, t, h.isSmallOld σ hσ, h.index_of_mem σ hσ⟩

namespace Seed

noncomputable instance : DecidableEq (I.Seed P 𝒮) := Classical.decEq _

noncomputable instance [Finite A] : Fintype (I.Seed P 𝒮) :=
  have : Finite (I.Seed P 𝒮) := Subtype.finite
  Fintype.ofFinite _

variable (I P 𝒮) in
/-- The component with its marks of a seed. -/
def toHistorySeed : I.Seed P 𝒮 ↪ C.HistorySeed n hn A := Function.Embedding.subtype _

variable (σ : I.Seed P 𝒮)

theorem isConn_cubes : IsConn (toHistorySeed I P 𝒮 σ).cubes := by
  obtain ⟨-, t, h, -⟩ := σ.2
  exact CubeSystem.HistorySeed.cover_component (σ := σ.1) ▸ h.isConn_cover

end Seed

open Seed (toHistorySeed)

/-! ### The admissible families -/

section Families

variable [Finite A]

open Classical in
variable (P 𝒮 t₀) in
/-- **The seeds of a local density with the admissible families over a term `t₀`** (Core,
`def:seed-data`(i), (ii), `lem:operation-seeds`), in the grid `π_n`, with the bodies
`X^{∼(2w+2)}`. -/
noncomputable def seedFamilies (hL : I.LabelsLocal P.width) (hG : I.Glues P.width) :
    SeedFamilies (C.pi n hn).num (I.Seed P 𝒮) where
  body σ := (toHistorySeed I P 𝒮 σ).body P.width
  isConn_body σ := CubeSystem.HistorySeed.isConn_body σ.isConn_cubes _
  admissible := univ.filter fun F ↦ I.IsSeedFamily P 𝒮 t₀ (F.map (toHistorySeed I P 𝒮))
  empty_mem := by simpa using I.isSeedFamily_empty P 𝒮 t₀
  union_mem_iff F₁ F₂ hF := by
    simp only [mem_filter, mem_univ, true_and]
    rw [← isSeedFamily_union_iff hL hG (F₁ := F₁.map _) (F₂ := F₂.map _), ← map_union]
    simpa using hF

variable {hL : I.LabelsLocal P.width} {hG : I.Glues P.width}

@[simp]
theorem seedFamilies_body (σ : I.Seed P 𝒮) :
    (seedFamilies P 𝒮 t₀ hL hG).body σ = (toHistorySeed I P 𝒮 σ).body P.width := rfl

@[simp]
theorem mem_admissible {F : Finset (I.Seed P 𝒮)} : F ∈ (seedFamilies P 𝒮 t₀ hL hG).admissible ↔
    I.IsSeedFamily P 𝒮 t₀ (F.map (toHistorySeed I P 𝒮)) := by
  simp [seedFamilies]

/-- Every admissible family of `lem:local-density-seeds` is a family of seeds of the density. -/
theorem IsSeedFamily.exists_map_eq {F : Finset (C.HistorySeed n hn A)}
    (h : I.IsSeedFamily P 𝒮 t₀ F) :
    ∃ F' : Finset (I.Seed P 𝒮), F'.map (toHistorySeed I P 𝒮) = F := by
  classical
  obtain ⟨t, h⟩ := h
  refine ⟨univ.filter fun σ ↦ toHistorySeed I P 𝒮 σ ∈ F, ?_⟩
  ext σ
  simp only [mem_map, mem_filter, mem_univ, true_and]
  exact ⟨fun ⟨_, hσ, he⟩ ↦ he ▸ hσ, fun hσ ↦ ⟨⟨σ, h.isSeed hσ⟩, hσ, rfl⟩⟩

end Families

end Density.HistoryIndexing

end CoreLean.WilsonLoop
