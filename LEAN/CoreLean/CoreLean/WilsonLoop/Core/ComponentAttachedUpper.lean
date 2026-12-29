module

public import CoreLean.WilsonLoop.Core.ComponentAttachedReach
public import CoreLean.WilsonLoop.Core.LumpedOscillationExterior
public import CoreLean.WilsonLoop.Core.LastTestsConditions

/-!
# The upper boundary sum of a component — Core `prop:lumped-real`

Charge the indices of order above `h` to the refinements of the body at
these orders. The spare exponential from `eq:countable` and the size estimate
put their sum under the last summand of `lumpedExteriorSum`. This gives
every power of the coupling before the label or the old readings are chosen.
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

/-- A charge at the actual order `ī`, with the exponential left over from
`eq:countable` for the error in `prop:lumped-real`. -/
theorem IsAttachedBoundaryRead.exists_counted_above {k : TermIndex C} {z : ℂ}
    (h : t.IsAttachedBoundaryRead P d D 𝔖 X k z) (ht : t.IsDensityTerm d D 𝔖)
    (hκ : kappaC + 2 ≤ d.κ) (hb : 0 ≤ d.B₀) (hX : t.label.IsSmallOld P X)
    (hs : t.label.Separated) (hr : t.label.IsolatedRelics) (hR : 11 ≤ C.R n)
    (hi : P.oldOrder n < t.boundaryOrder k) (hz : z ≠ 0) :
    (∃ i : Fin (n + 1), P.oldOrder n < i.val ∧
      ∃ Δ ∈ refine (C.pi i ((Nat.lt_succ_iff.mp i.2).trans t.label.ord_le))
        (C.pi n t.label.ord_le) (t.label.bodyCubes X 0),
        k ∈ t.countedIndices (Nat.lt_succ_iff.mp i.2) Δ) ∧
      ‖z‖ ≤ d.B₀ * Real.exp (-4 * C.R n) * boundaryIndexWeight k := by
  classical
  obtain ⟨j, Y, rfl, hY, ha, ⟨K, hread⟩, A, hA, rfl⟩ := h
  let B := t.bFamily j
  let i := t.label.layerIndex (B.support Y) (j + 1)
  change P.oldOrder n < i at hi
  have hin : i ≤ n := max_le (t.label.topLayer_le _) j.2
  have hji : (j : ℕ) + 1 ≤ i := le_max_right _ _
  obtain ⟨_, hB, -⟩ := ht.boundary j
  constructor
  · have hv := (ht.boundary_reading (by linarith only [hκ]) hY hA (C.spacing 0) d.hG).1
    obtain ⟨x, hx, -⟩ := not_disjoint_iff.mp (mem_filter.mp hY).2.1
    have hxB : x ∈ (C.pi n t.label.ord_le).unionSites (t.label.bodyCubes X 0) :=
      unionSites_mono hread (TermAction.termSites_subset_readingSet _
        (hB.enlarge_subset_support Y hY (unionSites_mono (subset_enlargeIter _ _) hx)))
    refine ⟨⟨i, Nat.lt_succ_of_le hin⟩, hi, (C.pi i (hin.trans t.label.ord_le)).cubeOf x, ?_, ?_⟩
    · rw [mem_refine, parent_cubeOf (C.pi_side_dvd_pi_of_le hin t.label.ord_le)]
      exact mem_unionSites.mp hxB
    refine mem_image.mpr ⟨⟨j, Y⟩, mem_sigma.mpr ⟨mem_univ _, mem_filter.mpr
      ⟨(mem_filter.mp hY).1, hji, hY, fun he ↦ hz (hv he), rfl, ?_⟩⟩, rfl⟩
    exact mem_cover.mpr ⟨_, mem_unionSites.mp hx, parent_cubeOf
      (C.pi_side_dvd_pi_of_le hji (hin.trans t.label.ord_le)) x⟩
  have hw : B.width ≤ 3 := by rcases hB.width_eq with h | h <;> exact h.le.trans (by decide)
  have hk : B.range ≤ C.R (j + 1) / 8 + 4 := hB.range_le
  have he : B.support Y = t.label.boundarySupport _ (t.label.succ_le_k j) B.width B.range Y :=
    hB.support_eq Y hY
  have hsize := hX.linSize_of_attached hs hr hR j hY hw hk
    (by rw [← he]; exact ha) (by rw [← he]; exact hi)
  have hRad : (C.R n : ℝ) ≤ C.R (max (P.oldOrder n) j.val + 1) :=
    Nat.cast_le.mpr (C.R_le_R (max_lt hX.oldOrder_lt j.2) t.label.ord_le)
  let q := (A.pairOn (B.support Y), A.rotation, fun i : Fin (j + 1) ↦ A.boundary (i + 1))
  refine (hB.norm_le Y hY A.fields A.pending q hA).trans ?_
  rw [boundaryIndexWeight, mul_assoc, ← Real.exp_add]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
    linarith only [hRad, hsize, mul_le_mul_of_nonneg_right hκ (linSize_nonneg Y)])) hb

/-- The finite sum above `h` in `prop:lumped-real`, including all orders
of the count through `n`. -/
theorem sum_upperBoundary_le (ht : t.IsDensityTerm d D 𝔖)
    (hκ : kappaC + 2 ≤ d.κ) (hb : 0 ≤ d.B₀) (hX : t.label.IsSmallOld P X)
    (hs : t.label.Separated) (hi : t.label.IsolatedRelics) (hR : 11 ≤ C.R n)
    (hc : t.HasCountableBoundaryTerms)
    (hr : ∀ k ∈ J, t.IsAttachedBoundaryRead P d D 𝔖 X k (v.bodyRead X k)) :
    ∑ k ∈ J with P.oldOrder n < t.boundaryOrder k, ‖v.bodyRead X k‖ ≤
      d.B₀ * (2 * PolymerGrid.D7) * lumpedExteriorSum C n (P.oldOrder n) P.depth := by
  classical
  let I : Finset (Fin (n + 1)) := Ici ⟨P.oldOrder n + 1, Nat.lt_succ_of_le hX.oldOrder_lt⟩
  let U := I.sigma fun i ↦ refine (C.pi i ((Nat.lt_succ_iff.mp i.2).trans t.label.ord_le))
    (C.pi n t.label.ord_le) (t.label.bodyCubes X 0)
  have hD := PolymerGrid.D7_pos
  refine (sum_boundaryCover_le hc (mul_nonneg hb (Real.exp_pos (-4 * C.R n)).le) U ?_).trans ?_
  · intro k hk hz
    obtain ⟨hk, hh⟩ := mem_filter.mp hk
    obtain ⟨⟨i, hi, Δ, hΔ, hcount⟩, hle⟩ :=
      (hr k hk).exists_counted_above ht hκ hb hX hs hi hR hh hz
    exact ⟨⟨⟨i, Δ⟩, mem_sigma.mpr ⟨mem_Ici.mpr (Fin.le_def.mpr hi), hΔ⟩, hcount⟩, hle⟩
  have hI : #I ≤ P.depth := by
    simp only [I, Fin.card_Ici, OperationParams.oldOrder]
    omega
  have hU : #U ≤ P.depth * ((104 * C.R n) ^ 4 * C.L ^ (4 * P.depth)) := by
    unfold U
    rw [card_sigma]
    refine (sum_le_card_nsmul _ _ _ (fun i hi ↦ ?_)).trans
      (Nat.mul_le_mul_right _ hI)
    have hin := Nat.lt_succ_iff.mp i.2
    have hh : P.oldOrder n + 1 ≤ i.val := Fin.le_def.mp (mem_Ici.mp hi)
    rw [card_refine (C.pi_side_dvd_pi_of_le hin t.label.ord_le), C.pi_side_div hin,
      ← pow_mul, mul_comm (n - i.val)]
    refine Nat.mul_le_mul hX.card_bodyCubes_le (Nat.pow_le_pow_right C.L_pos ?_)
    unfold OperationParams.oldOrder at hh
    omega
  calc
    _ ≤ d.B₀ * Real.exp (-4 * C.R n) *
        ((P.depth * ((104 * C.R n) ^ 4 * C.L ^ (4 * P.depth)) : ℕ) * (2 * PolymerGrid.D7)) := by
      gcongr
    _ = d.B₀ * (2 * PolymerGrid.D7) * ((104 * (C.R n : ℝ)) ^ 4 *
        (P.depth * (C.L : ℝ) ^ (4 * P.depth) * Real.exp (-4 * C.R n))) := by
      push_cast
      ring
    _ ≤ _ := by
      unfold lumpedExteriorSum
      gcongr
      exact le_add_of_nonneg_left (by positivity)

end CoreTerm

open Filter
open scoped Topology

/-- The threshold in `prop:lumped-real` and `prop:component-integral-complex`(ii).
Fix any power and tolerance before choosing the system, label or readings. -/
theorem AdmissibleConstants.eventually_hasBoundarySplit (a : AdmissibleConstants)
    {L : ℕ} (hL : 28 ≤ L) {B η p : ℝ} (hb : 0 ≤ B) (hη : 0 < η) (hp : 0 ≤ p) :
    ∀ᶠ γ in 𝓝[>] (0 : ℝ), ∀ ⦃S : ParameterSystem⦄ ⦃ĝ : ℕ → ℝ⦄, S.IsAdmissible a ĝ →
      ĝ S.k ≤ γ → S.L = L →
    ∀ {N n : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N]
      {t : CoreTerm S.toCubeSystem G n} {P : OperationParams}
      {X : Finset (S.pi n t.label.ord_le).Idx}
      {d : DensityConstants S.toCubeSystem G} {D : DensityCouplings N S.toCubeSystem}
      {𝔖 : DensitySpaces N S.toCubeSystem} {J : Finset (TermIndex S.toCubeSystem)}
      {v : t.label.LeftBehindValues (TermIndex S.toCubeSystem)},
      t.IsDensityTerm d D 𝔖 → d.B₀ = B → kappaC + 2 ≤ d.κ →
      t.label.IsSmallOld P X → P.depth = S.depth a ĝ n →
      t.label.Separated → t.label.IsolatedRelics →
      (∀ k ∈ J, t.IsAttachedBoundaryRead P d D 𝔖 X k (v.bodyRead X k)) →
      (∀ k ∈ J, v.pairRead X k = 0) →
      HasBoundarySplit t v X J (P.oldOrder n) (t.label.attachedBoundaryCost P X B)
        (η * ĝ n ^ p) := by
  have := PolymerGrid.D7_pos
  filter_upwards [a.eventually_lumpedExteriorSum_le (by omega : 1 < L)
      (C := B * (2 * PolymerGrid.D7)) (by positivity) hη hp,
    a.eventually_forall_log_ref (eventually_gt_atTop 1)]
    with γ H Hlog S ĝ ha hg hSL N n G _ _ t P X d D 𝔖 J v ht hB hκ hX hN hs hi hr ho
  subst B
  have hR := ha.L_le_R_of_one_lt_log t.label.ord_le (Hlog ha hg n t.label.ord_le)
  have hLR : 27 < S.L * S.R n :=
    lt_of_lt_of_le (by omega : 27 < S.L) (Nat.le_mul_of_pos_right _ (by omega))
  refine ⟨ho, fun hc ↦ CoreTerm.sum_attachedBoundary_le ht (by linarith only [hκ]) hb
    hX hLR hc hr, fun hc ↦ ?_⟩
  refine (CoreTerm.sum_upperBoundary_le ht hκ hb hX hs hi (by omega) hc hr).trans ?_
  rw [hN]
  exact H ha hg hSL n t.label.ord_le _ (P.oldOrder_le n) (by
    unfold OperationParams.oldOrder
    omega)

end CoreLean.WilsonLoop
