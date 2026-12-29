module

public import CoreLean.WilsonLoop.Core.ComponentIntegralComplexAttached
public import CoreLean.WilsonLoop.Core.BoundarySupport
public import CoreLean.WilsonLoop.Core.ComponentInputsBoundary
public import CoreLean.WilsonLoop.Core.StepCounts

/-!
# The lower boundary sum of a component — Core `prop:lumped-real`

`IsAttachedBoundaryRead` uses the old action, the reading set of `def:term-pieces`
and an argument in the domain. For order at most `h`, the support in the body
cannot leave the component. We charge the domain at a cube near `Z_i ∩ Z`,
then use `eq:countable`. The count uses the cubes meeting
the intersection before enlargement, with no alignment assumption on its faces.
-/

@[expose] public section

noncomputable section

open Finset

namespace CoreLean.WilsonLoop

open Blocks CubeGrid Cubes Label LeftBehindValues

variable {C : CubeSystem} {N n : ℕ} {G : GaugeGroup N}
  [CompactSpace G.carrier] [NeZero N] {P : OperationParams}
  {t : CoreTerm C G n} {X : Finset (C.pi n t.label.ord_le).Idx}
  {v : t.label.LeftBehindValues (TermIndex C)} {J : Finset (TermIndex C)}
  {d : DensityConstants C G} {D : DensityCouplings N C} {𝔖 : DensitySpaces N C}

namespace CoreTerm

/-- A boundary reading in (K1) or (K2) at the body. The argument may vary with
the term. Attachment and the reading set are those of `def:component-cost`
and `def:term-pieces`, for the old label. -/
def IsAttachedBoundaryRead (t : CoreTerm C G n) (P : OperationParams)
    (d : DensityConstants C G) (D : DensityCouplings N C) (𝔖 : DensitySpaces N C)
    (X : Finset (C.pi n t.label.ord_le).Idx) (k : TermIndex C) (z : ℂ) : Prop :=
  ∃ (j : Fin n) (Y : Finset (C.pi (j + 1) (t.label.succ_le_k j)).Idx),
    k = .boundary _ (t.label.succ_le_k j) Y ∧ Y ∈ t.label.boundaryDomains j ∧
    t.attachedToOld P X k ∧
    (∃ K, t.action.readingSet t.label K k ⊆ t.label.bodyCubes X 0) ∧
    ∃ A, t.action.IsTermDefinedAt t.label (𝔖.regularPairs d) 𝔖.derived k A ∧
      z = t.action.termAt D t.label (C.spacing 0) d.hG k A

end CoreTerm

namespace Label

variable {ℓ : Label C n} {Y : Finset (C.pi n ℓ.ord_le).Idx}

/-- The enlarged cubes in the boundary allowance of `def:relative-factor`.
On unions of grid cubes, meeting and containment give the same cubes. -/
def attachedBoundaryCubes (ℓ : Label C n) (P : OperationParams)
    (X : Finset (C.pi n ℓ.ord_le).Idx) {i : ℕ} (hi : i ≤ n) :=
  enlargeIter 2 ((C.r i (hi.trans ℓ.ord_le)).meeting
    (ℓ.Z i ∩ (ℓ.Z (P.oldOrder n) ∩ (C.pi n ℓ.ord_le).unionSites X)))

/-- The boundary allowance of Core `def:relative-factor` for the ancestor.
The empty scale zero contributes zero. -/
def attachedBoundaryCost (ℓ : Label C n) (P : OperationParams)
    (X : Finset (C.pi n ℓ.ord_le).Idx) (B₀ : ℝ) : ℝ :=
  2 * 104 ^ 4 * PolymerGrid.D7 * B₀ *
    ∑ i : Fin (n + 1) with i.val ≤ P.oldOrder n, (C.R i : ℝ) ^ 4 *
      #(ℓ.attachedBoundaryCubes P X (Nat.lt_succ_iff.mp i.2))

/-- A small and old component has the distance `2 M R_n a_n` from the rest of `Z_n`, by the
freeness (v): twice that of `distGE_Z_sdiff`. -/
theorem IsSmallOld.distGE_two_mul_Z_sdiff (hX : ℓ.IsSmallOld P Y) :
    DistGE (2 * (C.M * C.R n * C.L ^ n)) ((C.pi n ℓ.ord_le).unionSites Y)
      (ℓ.Z n \ (C.pi n ℓ.ord_le).unionSites Y) := by
  intro x hx y hy
  obtain ⟨hyZ, hyX⟩ := mem_sdiff.mp hy
  have hc : (C.pi n ℓ.ord_le).cubeOf y ∈ ℓ.largeCubes n ℓ.ord_le :=
    ℓ.mem_largeCubes.mpr ((ℓ.isUnion_Λ n le_rfl).compl y hyZ)
  have hyX' := mem_unionSites.mpr (self_mem_touchComponent hc)
  have key := distGE_unionSites (g := C.r n ℓ.ord_le) (r := 2) fun c hc' c' hc'' hnear ↦
    disjoint_left.mp (hX.free _ (mem_touchComponents.mpr ⟨_, hc, rfl⟩)
      fun h ↦ hyX (mem_unionSites.mpr (h ▸ self_mem_touchComponent hc)))
      (mem_enlargeIter.mpr ⟨c, hc', hnear.mono (by omega)⟩) (subset_enlargeIter _ _ hc'')
  rw [CubeSystem.r_side] at key
  exact key x (unionSites_subset_cover (C.pi_side_dvd_r ℓ.ord_le) Y hx) y
    (unionSites_subset_cover (C.pi_side_dvd_r ℓ.ord_le) _ hyX')

/-- A domain point in the body at order at most `h` and in `Z_j^∼`, so within two sides of
`𝗋_j` of `Z_j`, charges a cube of the enlargement in `prop:lumped-real`. -/
theorem IsSmallOld.mem_attachedBoundaryCubes (hX : ℓ.IsSmallOld P Y)
    {i j : ℕ} (hi : i ≤ n) (hji : j ≤ i) (hih : i ≤ P.oldOrder n)
    {x : Site C.size} (hb : x ∈ ℓ.bodyDomain Y 0) (ho : x ∉ ℓ.Ω n)
    (hz : x ∈ ℓ.enlargedZ j (hji.trans (hi.trans ℓ.ord_le))) :
    (C.pi i (hi.trans ℓ.ord_le)).cubeOf x ∈
      refine _ (C.r i (hi.trans ℓ.ord_le)) (ℓ.attachedBoundaryCubes P Y hi) := by
  have hx := by_contra fun hn ↦ ho (hX.mem_Ω_of_mem_bodyDomain_of_notMem (by norm_num) hb hn)
  obtain ⟨z, hzj, hxz⟩ := ℓ.exists_dinf_le_of_mem_enlargedZ hz
  have hzi := ℓ.Z_mono hji hzj
  have hzX : z ∈ (C.pi n ℓ.ord_le).unionSites Y := by
    by_contra h
    have hfar := hX.distGE_two_mul_Z_sdiff x hx z (mem_sdiff.mpr ⟨ℓ.Z_mono hi hzi, h⟩)
    have hle := C.M_mul_R_mul_pow_le (hji.trans hi) ℓ.ord_le
    have hpos := C.one_le_M_mul_R_mul_pow n
    omega
  have hdist := hxz.trans (Nat.mul_le_mul_left 2 (C.M_mul_R_mul_pow_le hji (hi.trans ℓ.ord_le)))
  rw [mem_refine, parent_cubeOf (C.pi_side_dvd_r _)]
  exact mem_enlargeIter.mpr ⟨_, mem_meeting_iff_exists_cubeOf_eq.mpr
    ⟨z, mem_inter.mpr ⟨hzi, mem_inter.mpr ⟨ℓ.Z_mono hih hzi, hzX⟩⟩, rfl⟩,
    near_of_dinf_le ((dinf_comm z x).le.trans (hdist.trans_eq (by rw [CubeSystem.r_side])))⟩

end Label

namespace CoreTerm


/-- The actual charged cube of `eq:countable` for a nonvanishing attached
reading of order at most `h`, together with its estimate at this argument. -/
theorem IsAttachedBoundaryRead.exists_counted {k : TermIndex C} {z : ℂ}
    (h : t.IsAttachedBoundaryRead P d D 𝔖 X k z) (ht : t.IsDensityTerm d D 𝔖)
    (hκ : kappaC + 1 ≤ d.κ) (hX : t.label.IsSmallOld P X)
    (hi : t.boundaryOrder k ≤ P.oldOrder n) (hz : z ≠ 0) :
    (∃ i : Fin (n + 1), i.val ≤ P.oldOrder n ∧
      ∃ Δ ∈ refine (C.pi i ((Nat.lt_succ_iff.mp i.2).trans t.label.ord_le))
        (C.r i ((Nat.lt_succ_iff.mp i.2).trans t.label.ord_le))
        (t.label.attachedBoundaryCubes P X (Nat.lt_succ_iff.mp i.2)),
        k ∈ t.countedIndices (Nat.lt_succ_iff.mp i.2) Δ) ∧
      ‖z‖ ≤ d.B₀ * boundaryIndexWeight k := by
  classical
  obtain ⟨j, Y, rfl, hY, -, ⟨K, hr⟩, A, ha, rfl⟩ := h
  obtain ⟨hv, hb⟩ := ht.boundary_reading hκ hY ha (C.spacing 0) d.hG
  refine ⟨?_, hb⟩
  let i := t.label.layerIndex ((t.bFamily j).support Y) (j + 1)
  change i ≤ P.oldOrder n at hi
  have hin := hi.trans (P.oldOrder_le n)
  have hji : (j : ℕ) + 1 ≤ i := le_max_right _ _
  obtain ⟨x, hx, hxz⟩ := not_disjoint_iff.mp (mem_filter.mp hY).2.2
  obtain ⟨_, hB, -⟩ := ht.boundary j
  have hs := hB.enlarge_subset_support Y hY (unionSites_mono (subset_enlargeIter _ _) hx)
  have hbody : (t.bFamily j).support Y ⊆ t.label.bodyDomain X 0 :=
    (TermAction.termSites_subset_readingSet _).trans
      ((unionSites_mono hr).trans unionSites_bodyCubes.subset)
  have ho : x ∉ t.label.Ω n := fun hx' ↦ hX.oldOrder_lt.not_ge
    ((t.label.le_topLayer le_rfl (not_disjoint_iff.mpr ⟨x, hs, hx'⟩)).trans
      ((le_max_left _ _).trans hi))
  refine ⟨⟨i, Nat.lt_succ_of_le hin⟩, hi, _,
    hX.mem_attachedBoundaryCubes hin hji hi (hbody hs) ho hxz, ?_⟩
  refine mem_image.mpr ⟨⟨j, Y⟩, mem_sigma.mpr ⟨mem_univ _, mem_filter.mpr
    ⟨(mem_filter.mp hY).1, hji, hY, fun he ↦ hz (hv he), rfl, ?_⟩⟩, rfl⟩
  exact mem_cover.mpr ⟨_, mem_unionSites.mp hx, parent_cubeOf
    (C.pi_side_dvd_pi_of_le hji (hin.trans t.label.ord_le)) x⟩

/-- Core `prop:lumped-real`, the part with `ī ≤ h`. This holds at either
configuration of `prop:component-integral-complex`(ii). -/
theorem sum_attachedBoundary_le (ht : t.IsDensityTerm d D 𝔖)
    (hκ : kappaC + 1 ≤ d.κ) (hb : 0 ≤ d.B₀) (hX : t.label.IsSmallOld P X)
    (hc : t.HasCountableBoundaryTerms)
    (hr : ∀ k ∈ J, t.IsAttachedBoundaryRead P d D 𝔖 X k (v.bodyRead X k)) :
    ∑ k ∈ J with t.boundaryOrder k ≤ P.oldOrder n, ‖v.bodyRead X k‖ ≤
      t.label.attachedBoundaryCost P X d.B₀ := by
  classical
  let I := univ.filter fun i : Fin (n + 1) ↦ i.val ≤ P.oldOrder n
  let U := I.sigma fun i ↦ refine (C.pi i ((Nat.lt_succ_iff.mp i.2).trans t.label.ord_le))
    (C.r i ((Nat.lt_succ_iff.mp i.2).trans t.label.ord_le))
    (t.label.attachedBoundaryCubes P X (Nat.lt_succ_iff.mp i.2))
  refine (sum_boundaryCover_le hc hb U ?_).trans ?_
  · intro k hk hz
    obtain ⟨hk, hi⟩ := mem_filter.mp hk
    obtain ⟨⟨i, hi, Δ, hΔ, hcount⟩, hle⟩ :=
      (hr k hk).exists_counted ht hκ hX hi hz
    exact ⟨⟨⟨i, Δ⟩, mem_sigma.mpr ⟨mem_filter.mpr ⟨mem_univ _, hi⟩, hΔ⟩, hcount⟩, hle⟩
  have he (i : Fin (n + 1)) (hi : i.val ≤ C.k) :
      (C.r i hi).side / (C.pi i hi).side = C.R i := by
    rw [C.r_side, C.pi_side, show C.M * C.R i * C.L ^ (i : ℕ) =
      C.M * C.L ^ (i : ℕ) * C.R i by ring,
      Nat.mul_div_cancel_left _ (C.pi_side hi ▸ (C.pi i hi).side_pos)]
  simp only [U, I, attachedBoundaryCost, card_sigma, card_refine (C.pi_side_dvd_r _),
    he, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow, mul_comm (↑(#_) : ℝ)]
  have := PolymerGrid.D7_pos
  nlinarith [show (0 : ℝ) ≤ d.B₀ * PolymerGrid.D7 *
    ∑ i ∈ I, (C.R i : ℝ) ^ 4 *
      #(t.label.attachedBoundaryCubes P X (Nat.lt_succ_iff.mp i.2)) by positivity]

end CoreTerm

end CoreLean.WilsonLoop
