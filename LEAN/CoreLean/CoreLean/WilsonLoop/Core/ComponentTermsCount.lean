module

public import CoreLean.WilsonLoop.Core.ComponentCubes
public import CoreLean.WilsonLoop.Core.LabelTerms
public import CoreLean.WilsonLoop.Core.LayerCounts
public import CoreLean.WilsonLoop.Core.OldOperationComponents
public import CoreLean.WilsonLoop.Core.TreatedMeasureMassBound
public import CoreLean.WilsonLoop.Core.WilsonBodyOuter
public import CoreLean.WilsonLoop.Core.WilsonPartFields
public import CoreLean.WilsonLoop.ForMathlib.Algebra.Order.BigOperators.Group.FinsetCover

/-!
# Counting the terms of a component — Core `lem:component-cost`

The cubes used for `eq:countable` are the body at the last scale and the cubes in
`Z_{i+1} ∩ X` below it. The latter also count layer points, by `eq:layers`. We use the
successor, since the layer is outside `Ω_{i+1}`. The predecessor in the printed proof
would miss just those points.

`componentTermVolume` counts the base points, layer points and boundary cubes together.
-/

@[expose] public section

noncomputable section

open Finset Filter
open scoped Topology

namespace CoreLean.WilsonLoop

open CubeGrid

variable {C : CubeSystem} {n N : ℕ} {ℓ : Label C n} {P : OperationParams}
  {X : Finset (C.pi n ℓ.ord_le).Idx}

namespace Label

/-- Core `lem:component-cost`, the cubes at which to use `eq:countable` at layer `i`. -/
def componentTermCubes (ℓ : Label C n) (X : Finset (C.pi n ℓ.ord_le).Idx)
    (i : ℕ) (hi : i ≤ n) : Finset (C.pi i (hi.trans ℓ.ord_le)).Idx :=
  (C.pi i (hi.trans ℓ.ord_le)).inner
    (if i < n then ℓ.Z (i + 1) ∩ (C.pi n ℓ.ord_le).unionSites X else ℓ.bodyDomain X 0)

@[simp] theorem componentTermCubes_self :
    ℓ.componentTermCubes X n le_rfl = ℓ.bodyCubes X 0 := by
  rw [componentTermCubes, ite_eq_right (lt_irrefl _), ← unionSites_bodyCubes, inner_unionSites]

/-- The layers of the body above and including the old order (Core `lem:component-cost`). -/
def componentLayers (P : OperationParams) (n : ℕ) : Finset (Fin (n + 1)) :=
  Ici ⟨P.oldOrder n, Nat.lt_succ_of_le (P.oldOrder_le n)⟩

/-- The three counts in "The terms of the label" of Core `lem:component-cost`.
The top layer can be counted twice. -/
def componentTermVolume (ℓ : Label C n) (P : OperationParams)
    (X : Finset (C.pi n ℓ.ord_le).Idx) : ℝ :=
  (#(ℓ.bodyCubes X 0) : ℝ) * C.M ^ 4 +
    (∑ i ∈ componentLayers P n, (ℓ.toDomainSeq.layerCount
      ((Nat.lt_succ_iff.1 i.2).trans ℓ.ord_le)
      ((C.pi n ℓ.ord_le).unionSites X \ ℓ.Z (P.oldOrder n)) : ℝ)) +
    ∑ i ∈ componentLayers P n, (#(ℓ.componentTermCubes X i (Nat.lt_succ_iff.1 i.2)) : ℝ)

namespace IsSmallOld

variable (hX : ℓ.IsSmallOld P X)

include hX

/-- Exactly the body estimate of Core `lem:component-cost`, in cubes of `π_n`. -/
theorem card_bodyCubes_le : #(ℓ.bodyCubes X 0) ≤ (104 * C.R n) ^ 4 := by
  have he : ℓ.bodyCubes X 0 = refine (C.pi n ℓ.ord_le) (C.r n ℓ.ord_le)
      (Cubes.enlargeIter 2 (cover (C.pi n ℓ.ord_le) (C.r n ℓ.ord_le) X)) := by
    apply unionSites_injective
    rw [unionSites_bodyCubes, bodyDomain_zero, componentNbhd, ← hX.unionSites_cover,
      enlargeSites_unionSites, unionSites_refine (C.pi_side_dvd_r ℓ.ord_le)]
  rw [he]
  refine (card_refine_enlargeIter_le (C.pi_side_dvd_r ℓ.ord_le) hX.isSmall_cover 2).trans_eq ?_
  rw [C.r_side, C.pi_side, show C.M * C.R n * C.L ^ n = C.M * C.L ^ n * C.R n by ring,
    Nat.mul_div_cancel_left _ (C.pi_side ℓ.ord_le ▸ (C.pi n ℓ.ord_le).side_pos)]

/-- Base points at scale `n` and layer points below scale `n` are counted by the same
cubes (Core `eq:layers`, `lem:component-cost`). -/
theorem layerCount_le_card_componentTermCubes {i : ℕ} (hi : i ≤ n) (hh : P.oldOrder n ≤ i) :
    ℓ.toDomainSeq.layerCount (hi.trans ℓ.ord_le) ((C.pi n ℓ.ord_le).unionSites X) ≤
      #(ℓ.componentTermCubes X i hi) * C.M ^ 4 := by
  let A := if i < n then ℓ.Z (i + 1) ∩ (C.pi n ℓ.ord_le).unionSites X else ℓ.bodyDomain X 0
  have hu : (C.pi i (hi.trans ℓ.ord_le)).IsUnion A := by
    unfold A
    split
    · rename_i h
      rw [hX.Z_inter i hh h]
      exact (isUnion_oldNbhd h 10).of_dvd (C.pi_side_dvd_r_succ (h.trans_le ℓ.ord_le))
    · obtain rfl := le_antisymm hi (by omega)
      exact isUnion_bodyDomain
  refine le_trans (b := #((C.cells i (hi.trans ℓ.ord_le)).pointsIn A)) (card_le_card ?_) ?_
  · intro y hy
    obtain ⟨hy, hx⟩ := mem_inter.1 hy
    rw [mem_pointsIn] at hx ⊢
    unfold A
    split
    · exact mem_inter.2 ⟨ℓ.compl_Ω_subset_Z _ (mem_compl.2
        (mem_sdiff.1 (ℓ.toDomainSeq.mem_layer.1 hy)).2), hx⟩
    · exact unionSites_subset_bodyDomain hx
  rw [hu.card_pointsIn (C.cells_side_dvd_pi _), C.pi_side, Scales.cells_side,
    Nat.mul_div_cancel _ (pow_pos C.L_pos _)]
  exact le_rfl

/-- One layer of the count in Core `lem:component-cost`, including the top layer.
The bound uses `R_{h+1}`, at most `L R_n` in the admissible regime. -/
theorem card_componentTermCubes_mul_le {i : ℕ} (hi : i ≤ n) (hh : P.oldOrder n ≤ i) :
    (#(ℓ.componentTermCubes X i hi) : ℝ) * C.M ^ 4 ≤
      (104 * (C.L * C.M * C.R (P.oldOrder n + 1)) : ℝ) ^ 4 := by
  rcases hi.lt_or_eq with h | he
  · have hb := card_inner_mul_le_card_pointsIn (C.cells_side_dvd_pi (hi.trans ℓ.ord_le))
      (ℓ.Z (i + 1) ∩ (C.pi n ℓ.ord_le).unionSites X)
    rw [C.pi_side, Scales.cells_side, Nat.mul_div_cancel _ (pow_pos C.L_pos _)] at hb
    rw [componentTermCubes, ite_eq_left h]
    have hb' := Nat.cast_le (α := ℝ) |>.2 hb
    push_cast at hb'
    refine hb'.trans ((hX.card_pointsIn_inter_Z_le hh h (hi.trans ℓ.ord_le) le_rfl
      i.le_succ).trans ?_)
    · gcongr
      norm_num
  subst i
  rw [componentTermCubes_self]
  have hR := C.R_le_R hX.oldOrder_lt ℓ.ord_le
  have hL := C.L_pos
  calc
    _ ≤ ((104 : ℝ) * C.R n) ^ 4 * C.M ^ 4 := by
      exact_mod_cast Nat.mul_le_mul_right (C.M ^ 4) hX.card_bodyCubes_le
    _ ≤ _ := by
      rw [← mul_pow, mul_assoc, mul_comm (C.R n : ℝ)]
      gcongr
      · exact_mod_cast Nat.le_mul_of_pos_left C.M hL

/-- Total count before the admissible radius estimate in Core `lem:component-cost`. -/
theorem componentTermVolume_le :
    ℓ.componentTermVolume P X ≤
      5 * P.depth * (104 * (C.L * C.M * C.R (P.oldOrder n + 1)) : ℝ) ^ 4 := by
  let b := (104 * (C.L * C.M * C.R (P.oldOrder n + 1)) : ℝ) ^ 4
  have hb : 0 ≤ b := by unfold b; positivity
  have hM : (1 : ℝ) ≤ C.M := by exact_mod_cast (pow_pos C.L_pos C.eM : 0 < C.M)
  have hcard : #(componentLayers P n) ≤ 2 * P.depth := by
    rw [componentLayers, Fin.card_Ici]
    simp only [OperationParams.oldOrder]
    have := P.one_le_depth
    omega
  have H (f : Fin (n + 1) → ℝ) (hf : ∀ i ∈ componentLayers P n, f i ≤ b) :
      ∑ i ∈ componentLayers P n, f i ≤ 2 * P.depth * b := by
    refine (sum_le_card_nsmul _ _ _ hf).trans ?_
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hb
  have ht := hX.card_componentTermCubes_mul_le le_rfl (P.oldOrder_le n)
  rw [componentTermCubes_self] at ht
  unfold componentTermVolume
  refine (add_le_add (add_le_add ht (H _ ?_)) (H _ ?_)).trans ?_
  · intro i hi
    have hh : P.oldOrder n ≤ i := Fin.le_def.1 (mem_Ici.1 hi)
    have hin := Nat.lt_succ_iff.1 i.2
    refine le_trans ?_ (hX.card_componentTermCubes_mul_le hin hh)
    exact_mod_cast (ℓ.toDomainSeq.layerCount_mono (hin.trans ℓ.ord_le)
      (sdiff_subset (t := ℓ.Z (P.oldOrder n)))).trans
      (hX.layerCount_le_card_componentTermCubes hin hh)
  · intro i hi
    exact (le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ hM)).trans
      (hX.card_componentTermCubes_mul_le (Nat.lt_succ_iff.1 i.2) (Fin.le_def.1 (mem_Ici.1 hi)))
  · change b + 2 * P.depth * b + 2 * P.depth * b ≤ 5 * P.depth * b
    have hN : (1 : ℝ) ≤ P.depth := by exact_mod_cast P.one_le_depth
    nlinarith

end IsSmallOld
end Label
namespace CoreTerm

open Label

variable {G : GaugeGroup N} (t : CoreTerm C G n)

open Classical in
/-- Boundary indices charged to a given cube in Core `eq:countable`. The larger sum
`boundaryCount` also includes domains with a nonzero relic term. -/
def countedIndices {i : ℕ} (hi : i ≤ n) (Δ : (C.pi i (hi.trans t.label.ord_le)).Idx) :
    Finset (TermIndex C) :=
  (univ.sigma fun j : Fin n ↦
    (Cubes.domains (C.pi (j + 1) (t.label.succ_le_k j)).num).filter fun Y ↦
      (j : ℕ) + 1 ≤ i ∧ t.CountsBoundary i (hi.trans t.label.ord_le) Δ j Y).image
        fun q ↦ .boundary _ (t.label.succ_le_k q.1) q.2

/-- One nonzero boundary term of Core `lem:component-cost`, with its family bound after
extracting the weight of `eq:countable`. The domain must contribute a site to the support. -/
def IsBodyBoundary (P : OperationParams) (X : Finset (C.pi n t.label.ord_le).Idx)
    (B : ℝ) (k : TermIndex C) (v : ℝ) : Prop :=
  ∃ (j : Fin n) (Y : Finset (C.pi (j + 1) (t.label.succ_le_k j)).Idx),
    k = .boundary _ (t.label.succ_le_k j) Y ∧ Y ∈ t.label.boundaryDomains j ∧
    ¬ (t.bFamily j).VanishesAt Y ∧
    (t.bFamily j).support Y ⊆ t.label.bodyDomain X 0 ∧
    ¬ Disjoint ((t.bFamily j).support Y) (t.label.bodyDomain X 0 \
      (t.label.Z (P.oldOrder n) ∩ (C.pi n t.label.ord_le).unionSites X)) ∧
    ¬ Disjoint ((C.pi (j + 1) (t.label.succ_le_k j)).unionSites Y)
      ((t.bFamily j).support Y) ∧
    v ≤ B * Real.exp (-(kappaC + 1) * (C.pi (j + 1) (t.label.succ_le_k j)).linSize Y)

variable {t} {X : Finset (C.pi n t.label.ord_le).Idx} {B : ℝ}

/-- Every support in the body meeting `𝖻_X ∖ Z` has a charge at a cube of the count.
The layer used is exactly `max {i(Y), j}` of Core `eq:countable`. -/
theorem IsBodyBoundary.exists_counted {k : TermIndex C} {v : ℝ}
    (h : t.IsBodyBoundary P X B k v) (hX : t.label.IsSmallOld P X) :
    ∃ i ∈ componentLayers P n, ∃ Δ ∈ t.label.componentTermCubes X i (Nat.lt_succ_iff.1 i.2),
      k ∈ t.countedIndices (Nat.lt_succ_iff.1 i.2) Δ := by
  classical
  obtain ⟨j, Y, rfl, hY, hv, hs, hmeet, hdom, -⟩ := h
  let A := (t.bFamily j).support Y
  let i := t.label.layerIndex A (j + 1)
  have hji : (j : ℕ) + 1 ≤ i := le_max_right _ _
  have hi : i ≤ n := max_le (t.label.topLayer_le _) j.2
  have hl {l : ℕ} (hl : l ≤ n) {x} (hx : x ∈ A) (ho : x ∈ t.label.Ω l) : l ≤ i :=
    (t.label.le_topLayer hl (not_disjoint_iff.2 ⟨x, hx, ho⟩)).trans (le_max_left _ _)
  have hh : P.oldOrder n ≤ i := by
    obtain ⟨x, hx, hx'⟩ := not_disjoint_iff.1 hmeet
    obtain ⟨hb, hz⟩ := mem_sdiff.1 hx'
    by_cases hxX : x ∈ (C.pi n t.label.ord_le).unionSites X
    · refine hl (P.oldOrder_le n) hx (by_contra fun h' ↦ hz (mem_inter.2 ⟨?_, hxX⟩))
      exact t.label.compl_Ω_subset_Z _ (mem_compl.2 h')
    exact (P.oldOrder_le n).trans (hl le_rfl hx
      (hX.mem_Ω_of_mem_bodyDomain_of_notMem (by norm_num) hb hxX))
  obtain ⟨x, hx, hxA⟩ := not_disjoint_iff.1 hdom
  refine ⟨⟨i, Nat.lt_succ_of_le hi⟩, mem_Ici.2 (Fin.le_def.2 hh),
    (C.pi i (hi.trans t.label.ord_le)).cubeOf x, ?_, ?_⟩
  · change _ ∈ t.label.componentTermCubes X i hi
    rw [componentTermCubes]
    split
    · rename_i hin
      have hU := (isUnion_oldNbhd (ℓ := t.label) (X := X) hin 10).of_dvd
        (C.pi_side_dvd_r_succ (hin.trans_le t.label.ord_le))
      rw [← hX.Z_inter i hh hin] at hU
      refine mem_inner.2 <| hU x
        (mem_inter.2 ⟨t.label.compl_Ω_subset_Z _ (mem_compl.2 fun ho ↦ ?_), ?_⟩)
      · exact (Nat.lt_irrefl i) (hl hin hxA ho)
      · exact by_contra fun hn ↦ hin.not_ge (hl le_rfl hxA
          (hX.mem_Ω_of_mem_bodyDomain_of_notMem (by norm_num) (hs hxA) hn))
    · apply mem_inner.2
      exact (isUnion_bodyDomain.of_dvd
        (C.pi_side_dvd_pi_of_le hi t.label.ord_le)) x (hs hxA)
  · refine mem_image.2 ⟨⟨j, Y⟩, mem_sigma.2 ⟨mem_univ _, mem_filter.2
      ⟨(mem_filter.1 hY).1, hji, hY, hv, rfl, ?_⟩⟩, rfl⟩
    exact mem_cover.2 ⟨_, mem_unionSites.1 hx, parent_cubeOf
      (C.pi_side_dvd_pi_of_le hji (hi.trans t.label.ord_le)) x⟩

/-- The exponential weight of Core `eq:countable` on boundary indices. -/
def boundaryIndexWeight : TermIndex C → ℝ
  | .boundary j hj Y => Real.exp (-(kappaC + 1) * (C.pi j hj).linSize Y)
  | _ => 0

/-- Restricting `eq:countable` to ordinary boundary indices drops only nonnegative
weights, including those of domains counted solely for a relic. -/
theorem sum_countedIndices_le (ht : t.HasCountableBoundaryTerms)
    {i : ℕ} (hi : i ≤ n) (Δ : (C.pi i (hi.trans t.label.ord_le)).Idx) :
    ∑ k ∈ t.countedIndices hi Δ, boundaryIndexWeight k ≤ 2 * PolymerGrid.D7 := by
  classical
  refine le_trans ?_ (ht i hi Δ)
  unfold countedIndices
  refine le_trans (sum_image_le_of_nonneg (f := boundaryIndexWeight (C := C)) ?_) ?_
  · intro k _
    cases k <;> simp [boundaryIndexWeight, (Real.exp_pos _).le]
  rw [sum_sigma]
  refine sum_le_sum fun j _ ↦ sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ ↦ (Real.exp_pos _).le
  intro Y hY
  obtain ⟨hY, hj, hc⟩ := mem_filter.1 hY
  exact mem_filter.2 ⟨hY, hj, Or.inl hc⟩

/-- Core `lem:component-cost`, the boundary sum extracted from `eq:countable`.
The indices are distinct, even if several cubes count the same domain. -/
theorem sum_bodyBoundary_le (ht : t.HasCountableBoundaryTerms)
    (hX : t.label.IsSmallOld P X) (hB : 0 ≤ B) {I : Finset (TermIndex C)}
    {f : TermIndex C → ℝ} (hf : ∀ k ∈ I, t.IsBodyBoundary P X B k (f k)) :
    ∑ k ∈ I, f k ≤ B * (2 * PolymerGrid.D7) * t.label.componentTermVolume P X := by
  classical
  let U := (componentLayers P n).sigma fun i ↦
    t.label.componentTermCubes X i (Nat.lt_succ_iff.1 i.2)
  have hle : ∑ k ∈ I, f k ≤ B * ∑ k ∈ I, boundaryIndexWeight k := by
    rw [mul_sum]
    refine sum_le_sum fun k hk ↦ ?_
    obtain ⟨j, Y, rfl, -, -, -, -, -, hb⟩ := hf k hk
    exact hb
  refine hle.trans ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hB
  refine (sum_le_sum_sum_of_forall_exists_mem (t := U)
    (u := fun q ↦ t.countedIndices (Nat.lt_succ_iff.1 q.1.2) q.2) ?_ ?_).trans ?_
  · intro k hk
    obtain ⟨i, hi, Δ, hΔ, hk⟩ := (hf k hk).exists_counted hX
    exact ⟨⟨i, Δ⟩, mem_sigma.2 ⟨hi, hΔ⟩, hk⟩
  · intro q _ k hk
    obtain ⟨y, _, rfl⟩ := mem_image.1 hk
    exact (Real.exp_pos _).le
  · refine (sum_le_card_nsmul _ _ _ (fun q _ ↦ sum_countedIndices_le ht _ q.2)).trans ?_
    rw [nsmul_eq_mul, mul_comm, componentTermVolume, card_sigma, Nat.cast_sum]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity))
      (mul_nonneg (by norm_num) PolymerGrid.D7_pos.le)

end CoreTerm

/-- The three counts total at most `C ℓ_n^{4r} N` for small last coupling, uniformly in
the label and component (Core `lem:component-cost`). -/
theorem AdmissibleConstants.eventually_componentTermVolume_le (a : AdmissibleConstants)
    {L : ℕ} (hL : 1 < L) (M : ℕ) :
    ∀ᶠ γ in 𝓝[>] (0 : ℝ), ∀ ⦃S : ParameterSystem⦄ ⦃ĝ : ℕ → ℝ⦄, S.IsAdmissible a ĝ →
      ĝ S.k ≤ γ → S.L = L → S.M = M →
    ∀ {n : ℕ} {ℓ : Label S.toCubeSystem n} {P : OperationParams}
      {X : Finset (S.pi n ℓ.ord_le).Idx}, ℓ.IsSmallOld P X → P.depth = S.depth a ĝ n →
      ℓ.componentTermVolume P X ≤ 5 * (104 * (L * M * (L : ℝ) ^ 2)) ^ 4 *
        Real.log (ĝ n ^ (-2 : ℤ)) ^ (4 * a.r) * P.depth := by
  filter_upwards [a.eventually_R_le_sq_mul_log_rpow hL,
    a.eventually_forall_log_ref (eventually_ge_atTop 1)]
    with γ H Hx S ĝ h hg hSL hSM n ℓ P X hX hN
  have hx := zero_le_one.trans (Hx h hg n ℓ.ord_le)
  have hR := H h hg hSL n ℓ.ord_le _ hX.oldOrder_lt (by rw [← hN]; exact Nat.lt_succ_self _)
  refine hX.componentTermVolume_le.trans ?_
  rw [hSL, hSM, mul_comm 4 a.r, show (4 : ℝ) = ↑(4 : ℕ) from by norm_num,
    Real.rpow_mul_natCast hx]
  calc
    _ ≤ 5 * P.depth * (104 * (L * M * ((L : ℝ) ^ 2 *
        Real.log (ĝ n ^ (-2 : ℤ)) ^ a.r))) ^ 4 := by gcongr
    _ = _ := by ring

end CoreLean.WilsonLoop
