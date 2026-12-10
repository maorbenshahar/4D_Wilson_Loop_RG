import CoreLean.WilsonLoop.Core.BoundaryChangeRegion

/-!
# The inner and outer bonds of a step

The proof of `lem:step-term` (Core, `Continuum Limit Drafts/BALABAN_CORE.tex`, "The change of
variables") changes the variables of the integral of a union `Λ = Λ_{n+1}` of cubes of `𝗋_{n+1}`
by `Ψ_{n+1}` and splits the variable `A'` on the bonds `𝖻^*(Ω_{n+1})` into the inner variable on
`𝖡^in = 𝖻^*(Λ)` and the outer variable on `𝖡^out = 𝖻^*(Ω_{n+1}) \ 𝖻^*(Λ)` (`def:step-operation`,
`Scales.unitStarBondsIn`, `Scales.unitStarBondsOut`). This file proves the facts about the bonds
behind the split, and that the tests of the fluctuation read the field on their own bonds only:

* the bonds `𝖲` of the boundary field are outer bonds (`def:step-operation`: "the bonds of `𝖲` are
  among these bonds"): `S_{n+1}^{∼2}` shares no site with `Λ`;
* an inner bond is a bond of the test of a cube of `𝗌_{n+1}` in `Λ` (the remark after
  `def:step-operation`);
* the tests of the cubes of `𝖱` read no inner bond.

The facts hold for the unions `Λ` in the start `Ω^{∼-2}_{n+1} \ 𝖱'^∼` of the cascade
(`CubeSystem.cascadeStart`), which contains every value of the cascade; for every other union `𝟏_Λ`
vanishes (`CubeSystem.regionIndicator_eq_zero_of_not_subset`), and so does its term
(`HistoryTests.BoundaryChangeStep.regionChangeIntegral_eq_zero_of_not_subset`).
`Core/StepOuterFactors.lean` draws the consequences for the factors of the term.

## Main statements

* `Label.enlargedS_eq_biUnion_cubeSupport`: `S_i^{∼2}` is the union of the sets `□^{∼2}` of the
  cubes `□` of `𝗌_i` in `S_i`; `Label.enlargedS_subset_unionSites_enlarge_cover`: it lies in the
  cubes of `𝗋_i` touching a cube which contains one of them.
* `Label.disjoint_enlargedS_step_unionSites`: `S_{n+1}^{∼2}` shares no site with `Λ`;
  `Label.unitBond_mem_unitStarBondsOut_of_mem_stepBoundaryBonds`: `𝖲 ⊆ 𝖡^out`.
* `CubeSystem.regionIndicator_eq_zero_of_not_subset`: `𝟏_Λ ≡ 0` off the start of the cascade.
* `mem_deviationBonds_of_mem_stepStarBonds`, `exists_mem_refine_mem_deviationBonds`: a bond of
  `𝖻^*(Ω_{n+1})` with an end in a cube `□''` of `𝗌_{n+1}` is a bond of `(□''^{∼2})^*`; an inner
  bond is one of a cube of `𝗌_{n+1}` in `Λ`.
* `CubeSystem.notMem_bondsWithin_of_mem_deviationBonds`: the test of a cube whose cube of
  `𝗋_{n+1}` touches no cube of `Λ` reads no inner bond.
* `fluctuationTest_lt_iff_of_forall_lt_iff`, `fluctPassProduct_congr`, `fluctFailProduct_congr`,
  `localDeviationProduct_congr`: the tests read the field on their bonds only, and the sharp tests
  only whether it passes there.

## Implementation notes

* The Core's justification of the remark after `def:step-operation`, "`□''^{∼2}` lies in
  `Ω_{n+1}`", is not needed: a bond of `𝖻^*(Ω_{n+1})` is no central bond at all
  (`Scales.centralBondAt_ne_of_mem_stepStarBonds`).
* The congruences of the tests and `CubeGrid.disjoint_unionSites_iff`,
  `Cubes.disjoint_enlargeIter_comm` belong next to their definitions (`Core/StepTests.lean`,
  `Proof/SoftTestFunction.lean`, `Core/LocalDeviationTest.lean`, `Core/Grid.lean`,
  `Core/Localisation.lean`); they are here while those files are edited elsewhere, or to spare
  their many dependents a rebuild.
-/

open Finset

open scoped ENNReal

noncomputable section

namespace CoreLean

namespace WilsonLoop

open Cubes CubeGrid GaugeGroup

variable {N : ℕ}

/-! ### The grids -/

namespace Cubes

variable {m : ℕ} [NeZero m]

/-- Disjointness from an enlargement is symmetric: `X^{∼k} ∩ Y = ∅` iff `X ∩ Y^{∼k} = ∅`. -/
theorem disjoint_enlargeIter_comm {k : ℕ} {X Y : Finset (Fin 4 → ZMod m)} :
    Disjoint (enlargeIter k X) Y ↔ Disjoint X (enlargeIter k Y) := by
  refine ⟨fun h ↦ disjoint_left.2 fun c hc hcY ↦ ?_, fun h ↦ disjoint_left.2 fun c' hc' hc'Y ↦ ?_⟩
  · obtain ⟨d, hd, hn⟩ := mem_enlargeIter.1 hcY
    exact disjoint_left.1 h (mem_enlargeIter.2 ⟨c, hc, hn.symm⟩) hd
  · obtain ⟨c, hc, hn⟩ := mem_enlargeIter.1 hc'
    exact disjoint_left.1 h hc (mem_enlargeIter.2 ⟨c', hc'Y, hn.symm⟩)

/-- `X^∼ ∩ Y = ∅` iff `X ∩ Y^∼ = ∅`. -/
theorem disjoint_enlarge_comm {X Y : Finset (Fin 4 → ZMod m)} :
    Disjoint (enlarge X) Y ↔ Disjoint X (enlarge Y) :=
  disjoint_enlargeIter_comm (k := 1)

/-- **No cube of a union `Λ ⊆ X^{∼-2}` touches a cube of the boundary layer `X \ X^{∼-1}`.** -/
theorem disjoint_enlarge_sdiff_shrink_one {X Λ : Finset (Fin 4 → ZMod m)}
    (h : Λ ⊆ shrink 2 X) : Disjoint (enlarge (X \ shrink 1 X)) Λ := by
  have hΛ : enlarge Λ ⊆ shrink 1 X := by
    rw [← enlargeIter_one, enlargeIter_subset_iff, shrink_shrink]
    exact h
  rw [disjoint_enlarge_comm]
  exact disjoint_left.2 fun _ hc hc' ↦ (mem_sdiff.1 hc).2 (hΛ hc')

end Cubes

namespace CubeGrid

variable {n : ℕ} [NeZero n] (g : CubeGrid n)

/-- **Two unions of cubes share no site iff they share no cube.** -/
@[simp]
theorem disjoint_unionSites_iff {X Y : Finset g.Idx} :
    Disjoint (g.unionSites X) (g.unionSites Y) ↔ Disjoint X Y := by
  refine ⟨fun h ↦ disjoint_left.2 fun c hc hc' ↦ disjoint_left.1 h
      (show g.centre c ∈ g.unionSites X by rwa [mem_unionSites, cubeOf_centre])
      (show g.centre c ∈ g.unionSites Y by rwa [mem_unionSites, cubeOf_centre]),
    fun h ↦ disjoint_left.2 fun x hx hx' ↦
      disjoint_left.1 h (mem_unionSites.1 hx) (mem_unionSites.1 hx')⟩

end CubeGrid

/-! ### `S_i^{∼2}` on the grid `𝗆_i` -/

/-- **`□^{∼2}` lies in the cubes of `𝗋_j` touching the cube of `𝗋_j` which contains `□`**
(`cubeSupport_subset_unionSites_enlarge`: `(L + 2) M₂ ≤ L² M₂ ≤ M`). -/
theorem cubeSupport_two_subset_unionSites_enlarge (C : CubeSystem) (j : ℕ) (hj : j ≤ C.k)
    (c : (C.s j hj).Idx) :
    cubeSupport C j hj c 2 ⊆ (C.r j hj).unionSites (enlarge {parent (C.s j hj) (C.r j hj) c}) :=
  cubeSupport_subset_unionSites_enlarge C j hj c (by have := C.three_le_L; nlinarith)

namespace Label

variable {C : CubeSystem} {ord : ℕ} (ℓ : Label C ord)

/-- **`S_i^{∼2}` is the union of the sets `□^{∼2}` of the cubes `□` of `𝗌_i` in `S_i`**
(`cubeSupport`; Core, `def:parameters`(ii): both are enlargements in the grid `𝗆_i`). -/
theorem enlargedS_eq_biUnion_cubeSupport (i : ℕ) (hi : i ≤ C.k) :
    ℓ.enlargedS i hi = ((C.s i hi).inner (ℓ.S i)).biUnion fun c ↦ cubeSupport C i hi c 2 := by
  rw [enlargedS, unionSites_enlargeIter_refine (C.m_side_dvd_s hi)]
  refine biUnion_congr rfl fun c _ ↦ ?_
  rw [cubeSupport, unionSites_enlargeIter_refine (C.m_side_dvd_s hi), singleton_biUnion]

/-- `□^{∼2} ⊆ S_i^{∼2}` for a cube `□` of `𝗌_i` in `S_i`. -/
theorem cubeSupport_subset_enlargedS {i : ℕ} {hi : i ≤ C.k} {c : (C.s i hi).Idx}
    (hc : c ∈ (C.s i hi).inner (ℓ.S i)) : cubeSupport C i hi c 2 ⊆ ℓ.enlargedS i hi := by
  rw [enlargedS_eq_biUnion_cubeSupport]
  exact subset_biUnion_of_mem (fun c ↦ cubeSupport C i hi c 2) hc

/-- **`S_i^{∼2}` lies in the cubes of `𝗋_i` touching a cube of `𝗋_i` which contains a cube of `𝗌_i`
in `S_i`** (`cubeSupport_two_subset_unionSites_enlarge`). -/
theorem enlargedS_subset_unionSites_enlarge_cover (i : ℕ) (hi : i ≤ C.k) :
    ℓ.enlargedS i hi ⊆ (C.r i hi).unionSites
      (enlarge (cover (C.s i hi) (C.r i hi) ((C.s i hi).inner (ℓ.S i)))) := by
  rw [enlargedS_eq_biUnion_cubeSupport]
  exact biUnion_subset.2 fun c hc ↦ (cubeSupport_two_subset_unionSites_enlarge C i hi c).trans
    (unionSites_mono (enlarge_mono (singleton_subset_iff.2 (mem_cover.2 ⟨c, hc, rfl⟩))))

end Label

/-! ### `𝖲 ⊆ 𝖡^out` -/

namespace Label.StepChoice

variable {C : CubeSystem} {ord : ℕ} {ℓ : Label C ord} {hk : ord < C.k} (σ : ℓ.StepChoice hk)

/-- **A cube of `𝗌_{n+1}` in `S_{n+1} = (Ω_{n+1} \ Ω_{n+1}^{∼-1}) ∪ 𝖱` lies in a cube of
`Ω_{n+1} \ Ω_{n+1}^{∼-1}` or in a cube of `𝖱'`** (`eq:new-s`). -/
theorem cover_inner_newS_subset :
    cover (C.s (ord + 1) hk) (C.r (ord + 1) hk) ((C.s (ord + 1) hk).inner σ.newS) ⊆
      (↑σ.region \ shrink 1 ↑σ.region) ∪ meet (C.s (ord + 1) hk) (C.r (ord + 1) hk) σ.R := by
  intro P hP
  obtain ⟨c, hc, rfl⟩ := mem_cover.1 hP
  rcases mem_union.1 (mem_inner.1 hc (centre_mem_sites c)) with hx | hx
  · rw [mem_unionSites, cubeOf_centre_eq_parent (C.s_side_dvd_r hk)] at hx
    exact mem_union_left _ hx
  · rw [mem_unionSites, cubeOf_centre] at hx
    exact mem_union_right _ (cover_subset_meet _ (mem_cover.2 ⟨c, hx, rfl⟩))

/-- **No cube of a union `Λ` in the start of the cascade touches a cube of `𝗋_{n+1}` which contains
a cube of `𝗌_{n+1}` in `S_{n+1}`.** -/
theorem disjoint_enlarge_cover_inner_newS {Λ : Finset (C.r (ord + 1) hk).Idx}
    (hΛ : Λ ⊆ C.cascadeStart hk σ.region σ.R) :
    Disjoint
      (enlarge (cover (C.s (ord + 1) hk) (C.r (ord + 1) hk) ((C.s (ord + 1) hk).inner σ.newS)))
      Λ := by
  refine Disjoint.mono_left (enlarge_mono σ.cover_inner_newS_subset) ?_
  rw [enlarge_union, disjoint_union_left]
  exact ⟨disjoint_enlarge_sdiff_shrink_one (hΛ.trans CubeSystem.cascadeStart_subset_shrink_two),
    CubeSystem.disjoint_cascadeStart_enlarge_meet.symm.mono_right hΛ⟩

end Label.StepChoice

namespace Scales

variable {S : Scales}

/-- **A bond with an end in `X` and both ends in `Y` has an end in `X ∩ Y`**: the bonds meeting
`X` and the bonds within `Y` are disjoint if `X` and `Y` are. -/
theorem disjoint_bondsMeeting_bondsWithin {j : ℕ} {hj : j ≤ S.k} {X Y : Finset (Site S.size)}
    (h : Disjoint X Y) :
    Disjoint (S.bondsMeeting j hj X) (S.bondsWithin j hj Y) := by
  refine disjoint_left.2 fun b hbX hbY ↦ ?_
  obtain ⟨h₁, h₂⟩ := mem_bondsWithin.1 hbY
  rcases mem_bondsMeeting.1 hbX with hb | hb
  exacts [disjoint_left.1 h hb h₁, disjoint_left.1 h hb h₂]

variable {n : ℕ} {hn : n + 1 ≤ S.k}

/-- `𝖡^out ⊆ 𝖻^*(Ω)`. -/
theorem unitStarBondsOut_subset (n : ℕ) (hn : n + 1 ≤ S.k) (Ω Λ : Finset (Site S.size)) :
    S.unitStarBondsOut n hn Ω Λ ⊆ S.unitStarBonds n hn Ω :=
  sdiff_subset

/-- **The outer bonds `𝖡^out`** are the bonds of `𝖻^*(Ω)` which do not have both ends in `Λ`. -/
theorem mem_unitStarBondsOut {Ω Λ : Finset (Site S.size)} {b : Fin 4 × Site (S.cellNum n)} :
    S.unitBond n hn b ∈ S.unitStarBondsOut n hn Ω Λ ↔
      b ∈ S.stepStarBonds n hn Ω ∧ b ∉ S.bondsWithin n (by omega) Λ := by
  rw [unitStarBondsOut, mem_sdiff, mem_unitStarBonds, mem_unitStarBondsIn]
  tauto

end Scales

namespace Label

variable {C : CubeSystem} {ord : ℕ} {ℓ : Label C ord} {hk : ord < C.k} (σ : ℓ.StepChoice hk)
  (hLR : 27 < 8 * C.L * C.R (ord + 1)) {Λ : Finset (C.r (ord + 1) hk).Idx}

/-- **`S_{n+1}^{∼2}` shares no site with a union `Λ` of cubes of `𝗋_{n+1}` in the start
`Ω^{∼-2}_{n+1} \ 𝖱'^∼` of the cascade** (Core, `def:step-operation`: the bonds of `𝖲` are outer
bonds). The Core states it for every value `Λ_{n+1}` of the cascade, and these lie in its start
(`Cubes.cascadeLimit_subset`). -/
theorem disjoint_enlargedS_step_unionSites (hΛ : Λ ⊆ C.cascadeStart hk σ.region σ.R) :
    Disjoint ((ℓ.step σ hLR).enlargedS (ord + 1) hk) ((C.r (ord + 1) hk).unionSites Λ) := by
  refine Disjoint.mono_left ((ℓ.step σ hLR).enlargedS_subset_unionSites_enlarge_cover _ _) ?_
  rw [step_S_succ, disjoint_unionSites_iff]
  exact σ.disjoint_enlarge_cover_inner_newS hΛ

/-- **A bond of `𝖲` does not have both ends in `Λ`**, for `Λ` in the start of the cascade. -/
theorem notMem_bondsWithin_of_mem_stepBoundaryBonds (hΛ : Λ ⊆ C.cascadeStart hk σ.region σ.R)
    {b : Fin 4 × Site (C.cellNum ord)} (hb : b ∈ (ℓ.step σ hLR).stepBoundaryBonds ord hk) :
    b ∉ C.bondsWithin ord hk.le ((C.r (ord + 1) hk).unionSites Λ) := by
  have h := hb
  rw [stepBoundaryBonds, Set.mem_preimage,
    (ℓ.step σ hLR).boundaryBonds_of_one_le (Nat.succ_pos ord) hk] at h
  obtain ⟨b', hb', he⟩ := h.2
  rw [C.fineBond_injective _ _ he] at hb'
  exact disjoint_left.1
    (Scales.disjoint_bondsMeeting_bondsWithin (disjoint_enlargedS_step_unionSites σ hLR hΛ)) hb'

/-- **`𝖲 ⊆ 𝖡^out`** (Core, `def:step-operation`: "the bonds of `𝖲` are among these bonds"): the
bonds of `𝖲` are bonds of `𝖻^*(Ω_{n+1})` which do not have both ends in `Λ`, for `Λ` in the start
of the cascade. -/
theorem unitBond_mem_unitStarBondsOut_of_mem_stepBoundaryBonds
    (hΛ : Λ ⊆ C.cascadeStart hk σ.region σ.R) {b : Fin 4 × Site (C.cellNum ord)}
    (hb : b ∈ (ℓ.step σ hLR).stepBoundaryBonds ord hk) :
    C.unitBond ord hk b ∈ C.unitStarBondsOut ord hk ((C.r (ord + 1) hk).unionSites σ.region)
      ((C.r (ord + 1) hk).unionSites Λ) := by
  refine (Scales.mem_unitStarBondsOut (hn := hk) (b := b)).2
    ⟨?_, notMem_bondsWithin_of_mem_stepBoundaryBonds σ hLR hΛ hb⟩
  have h := (ℓ.step σ hLR).stepBoundaryBonds_subset_stepStarBonds hk hb
  rwa [ℓ.step_Ω_succ σ hLR] at h

end Label

/-! ### The unions outside the start of the cascade -/

namespace CubeSystem

variable {C : CubeSystem} {ord : ℕ} {hk : ord < C.k} {Ω : Finset (C.r (ord + 1) hk).Idx}
  {R R' : Finset (C.s (ord + 1) hk).Idx} {Λ : Finset (C.r (ord + 1) hk).Idx}

/-- The start of the cascade shrinks as `𝖱` grows. -/
theorem cascadeStart_anti (h : R ⊆ R') : C.cascadeStart hk Ω R' ⊆ C.cascadeStart hk Ω R :=
  sdiff_subset_sdiff Subset.rfl (enlarge_mono (meet_mono h))

/-- **`𝟏_Λ ≡ 0` for a union `Λ` outside the start `Ω^{∼-2}_{n+1} \ 𝖱'^∼` of the cascade**: every
value of the cascade lies in its start (`Cubes.cascadeLimit_subset`). -/
theorem regionIndicator_eq_zero_of_not_subset {t : ℝ≥0∞} {a : Fin 4 × Site (C.cellNum ord) → ℝ≥0∞}
    (hΛ : ¬Λ ⊆ C.cascadeStart hk Ω R) : C.regionIndicator hk Ω R t Λ a = 0 := by
  rw [regionIndicator, ite_eq_right_iff]
  rintro rfl
  exact absurd cascadeLimit_subset hΛ

end CubeSystem

namespace HistoryTests.BoundaryChangeStep

variable {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} {H : HistoryTests C G}
  {eM₁ R₂ : ℕ} (S : H.BoundaryChangeStep eM₁ R₂) {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E]

/-- **The integral of a union `Λ` outside the start of the cascade vanishes**: its indicator is
zero (`CubeSystem.regionIndicator_eq_zero_of_not_subset`). So the facts of the split, which hold for
the unions in the start, cover every term of the sum over `Λ`. -/
theorem regionChangeIntegral_eq_zero_of_not_subset {R : Finset (C.s (S.n + 1) S.hk).Idx}
    {Λ : Finset (C.r (S.n + 1) S.hk).Idx} (hΛ : ¬Λ ⊆ C.cascadeStart S.hk S.σ.region R)
    (t t' : ℝ≥0∞) (X : Finset (C.s (S.n + 1) S.hk).Idx) (F : (S.unitBonds → LieSpace S.P.hG) → E) :
    S.regionChangeIntegral t t' X R Λ F = 0 := by
  simp [regionChangeIntegral, CubeSystem.regionIndicator_eq_zero_of_not_subset hΛ]

end HistoryTests.BoundaryChangeStep

/-! ### The tests read the bonds of their cubes -/

section Tests

variable {C : CubeSystem} {n : ℕ} {hk : n < C.k}

/-- `□ ⊆ □^{∼l}` for a cube `□` of `𝗌_j`. -/
theorem sites_subset_cubeSupport (j : ℕ) (hj : j ≤ C.k) (c : (C.s j hj).Idx) (l : ℕ) :
    (C.s j hj).sites c ⊆ cubeSupport C j hj c l := by
  rw [← unionSites_singleton, ← unionSites_refine (C.m_side_dvd_s hj)]
  exact unionSites_mono (subset_enlargeIter l _)

/-- **A bond of `𝖻^*(X)` with an end in a cube `□''` of `𝗌_{n+1}` is a bond of `(□''^{∼2})^*`**,
for a union `X` of cells of `T^{(n+1)}` (Core, the remark after `def:step-operation`, with
`X = Ω_{n+1}`; the Core's reason "`□''^{∼2}` lies in `Ω_{n+1}`" is not needed). -/
theorem mem_deviationBonds_of_mem_stepStarBonds {X : Finset (Site C.size)}
    (hX : (C.cells (n + 1) hk).IsUnion X) {b : Fin 4 × Site (C.cellNum n)}
    (hb : b ∈ C.stepStarBonds n hk X) {c : (C.s (n + 1) hk).Idx}
    (hc : b ∈ C.bondsMeeting n hk.le ((C.s (n + 1) hk).sites c)) : b ∈ deviationBonds n hk c :=
  Scales.mem_stepStarBonds_of_mem_bondsMeeting hX hb
    (C.bondsMeeting_mono (sites_subset_cubeSupport _ _ c 2) hc)

/-- **An inner bond is a bond of the test of a cube of `𝗌_{n+1}` in `Λ`** (Core, the remark after
`def:step-operation`): a bond of `𝖻^*(Ω_{n+1})` with both ends in `Λ` is a bond of `(□''^{∼2})^*`
for the cube `□''` of `𝗌_{n+1}` of its first end, a cube of `Λ`. -/
theorem exists_mem_refine_mem_deviationBonds {Ω Λ : Finset (C.r (n + 1) hk).Idx}
    {b : Fin 4 × Site (C.cellNum n)}
    (hb : b ∈ C.stepStarBonds n hk ((C.r (n + 1) hk).unionSites Ω))
    (hbΛ : b ∈ C.bondsWithin n hk.le ((C.r (n + 1) hk).unionSites Λ)) :
    ∃ c ∈ refine (C.s (n + 1) hk) (C.r (n + 1) hk) Λ, b ∈ deviationBonds n hk c := by
  set x := (C.cells n hk.le).centre b.2
  refine ⟨(C.s (n + 1) hk).cubeOf x, ?_, mem_deviationBonds_of_mem_stepStarBonds
    ((isUnion_unionSites _).of_dvd (C.cells_side_dvd_r hk)) hb
    (Scales.mem_bondsMeeting.2 (Or.inl (mem_sites.2 rfl)))⟩
  rw [mem_refine, parent_cubeOf (C.s_side_dvd_r hk), ← mem_unionSites]
  exact (Scales.mem_bondsWithin.1 hbΛ).1

variable {a a' : Fin 4 × Site (C.cellNum n) → ℝ≥0∞} {t : ℝ≥0∞} {c : (C.s (n + 1) hk).Idx}
  {X Y : Finset (C.s (n + 1) hk).Idx}

/-- **The product of the sharp test functions depends only on which tests pass.** -/
theorem sharpProduct_congr {ι : Type*} {f f' : ι → ℝ≥0∞} {s : Finset ι}
    (h : ∀ i ∈ s, f i < t ↔ f' i < t) : sharpProduct t f s = sharpProduct t f' s :=
  prod_congr rfl fun i hi ↦ if_congr (h i hi) rfl rfl

/-- **The product of the complementary sharp test functions depends only on which tests pass.** -/
theorem sharpFailProduct_congr {ι : Type*} {f f' : ι → ℝ≥0∞} {s : Finset ι}
    (h : ∀ i ∈ s, f i < t ↔ f' i < t) : sharpFailProduct t f s = sharpFailProduct t f' s :=
  prod_congr rfl fun i hi ↦ if_congr (by simpa only [not_lt] using not_congr (h i hi)) rfl rfl

/-- **The tests agree where the magnitudes pass together**: two magnitudes which, at every bond of
`(□'^{∼2})^*`, are both below `t` or both not, pass and fail the test of `□'` together. -/
theorem fluctuationTest_lt_iff_of_forall_lt_iff
    (h : ∀ b ∈ deviationBonds n hk c, a b < t ↔ a' b < t) :
    fluctuationTest hk a c < t ↔ fluctuationTest hk a' c < t := by
  rcases eq_or_ne t ⊥ with rfl | ht
  · simp
  · rw [fluctuationTest_lt_iff (bot_lt_iff_ne_bot.2 ht),
      fluctuationTest_lt_iff (bot_lt_iff_ne_bot.2 ht)]
    exact forall₂_congr h

/-- **The test `f''_{□'}` reads the magnitudes at the bonds of `(□'^{∼2})^*` only.** -/
theorem fluctuationTest_congr (h : ∀ b ∈ deviationBonds n hk c, a b = a' b) :
    fluctuationTest hk a c = fluctuationTest hk a' c :=
  sup_congr rfl h

/-- **`χ^{(n)}(X)` depends only on which bonds of the tests of `X` pass.** -/
theorem fluctPassProduct_congr (h : ∀ c ∈ X, ∀ b ∈ deviationBonds n hk c, a b < t ↔ a' b < t) :
    fluctPassProduct hk t a X = fluctPassProduct hk t a' X :=
  sharpProduct_congr fun c hc ↦ fluctuationTest_lt_iff_of_forall_lt_iff (h c hc)

/-- **`χ^{(n)c}(X)` depends only on which bonds of the tests of `X` pass.** -/
theorem fluctFailProduct_congr (h : ∀ c ∈ X, ∀ b ∈ deviationBonds n hk c, a b < t ↔ a' b < t) :
    fluctFailProduct hk t a X = fluctFailProduct hk t a' X :=
  sharpFailProduct_congr fun c hc ↦ fluctuationTest_lt_iff_of_forall_lt_iff (h c hc)

section LocalDeviation

variable {G : GaugeGroup N} {hG : G.LieInput} {g : ℝ}
  {A A' : Fin 4 × Site (C.cellNum n) → LieSpace hG} {VY : GField G (C.cellNum n)}
  {Vref : (C.s (n + 1) hk).Idx → GField G (C.cellNum n)}

/-- **The local test `f'^{loc}_{□'}` reads the fluctuation at the bonds of `(□'^{∼2})^*` only.** -/
theorem localDeviationTest_congr (h : ∀ b ∈ deviationBonds n hk c, A b = A' b) :
    localDeviationTest hk g A VY Vref c = localDeviationTest hk g A' VY Vref c := by
  rw [localDeviationTest_eq_sup, localDeviationTest_eq_sup]
  exact sup_congr rfl fun b hb ↦ by simp only [bondDeviation, fluctuatedField_apply, h b hb]

/-- **`χ'^{loc}_n(X)` reads the fluctuation at the bonds of the tests of the cubes of `X` only.** -/
theorem localDeviationProduct_congr {κ : ℝ} {ϑ : ℝ≥0∞}
    (h : ∀ c ∈ X, ∀ b ∈ deviationBonds n hk c, A b = A' b) :
    localDeviationProduct hk κ ϑ g A VY Vref X = localDeviationProduct hk κ ϑ g A' VY Vref X :=
  prod_congr rfl fun c hc ↦ by rw [localDeviationTest_congr (h c hc)]

end LocalDeviation

end Tests

namespace CubeSystem

variable {C : CubeSystem} {n : ℕ} {hk : n < C.k} {Ω Λ : Finset (C.r (n + 1) hk).Idx}
  {R : Finset (C.s (n + 1) hk).Idx}

/-- **The cubes of `𝗌_{n+1}` in a union `Λ` in the start of the cascade are cubes of
`Ω^{∼-1}_{n+1} \ 𝖱`.** -/
theorem refine_subset_innerCubes_sdiff (hΛ : Λ ⊆ C.cascadeStart hk Ω R) :
    refine (C.s (n + 1) hk) (C.r (n + 1) hk) Λ ⊆ C.innerCubes hk Ω \ R := by
  intro c hc
  have hP := hΛ (mem_refine.1 hc)
  refine mem_sdiff.2 ⟨mem_innerCubes.2 (shrink_anti_left (by omega) _
    (cascadeStart_subset_shrink_two hP)), fun hcR ↦ ?_⟩
  exact disjoint_left.1 disjoint_cascadeStart_enlarge_meet hP
    (subset_enlarge _ (cover_subset_meet _ (mem_cover.2 ⟨c, hcR, rfl⟩)))

/-- **A bond of the test of a cube `□'` of `𝗌_{n+1}` does not have both ends in `Λ` if the cube of
`𝗋_{n+1}` which contains `□'` touches no cube of `Λ`**: its end in `□'^{∼2}` lies in the cubes
touching that cube (`cubeSupport_two_subset_unionSites_enlarge`). -/
theorem notMem_bondsWithin_of_mem_deviationBonds {c : (C.s (n + 1) hk).Idx}
    (hc : Disjoint (enlarge {parent (C.s (n + 1) hk) (C.r (n + 1) hk) c}) Λ)
    {b : Fin 4 × Site (C.cellNum n)} (hb : b ∈ deviationBonds n hk c) :
    b ∉ C.bondsWithin n hk.le ((C.r (n + 1) hk).unionSites Λ) :=
  disjoint_left.1 (Scales.disjoint_bondsMeeting_bondsWithin
    (((disjoint_unionSites_iff _).2 hc).mono_left
      (cubeSupport_two_subset_unionSites_enlarge C (n + 1) hk c)))
    (C.stepStarBonds_subset _ _ _ hb)

end CubeSystem

end WilsonLoop

end CoreLean
