module

public import CoreLean.WilsonLoop.Core.LeftBehindAssembly
public import CoreLean.WilsonLoop.Core.LumpedOscillationExterior
public import CoreLean.WilsonLoop.Core.LumpedOscillationLayers
public import CoreLean.WilsonLoop.Core.TreatedMeasureMassBound
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Complex.Schwarz

/-!
# Change of the lumped term from a real pair — Core `lem:lumped-oscillation`

## Main definitions

* `Label.LeftBehindValues.lumpedCore` removes (K5) and the attached (K1) and (K2)
  entries from `def:left-behind`.
* `componentChange` is the number `D_X` of `prop:component-integral-complex`(i).

## Main statements

* `lumped_eq_core_add` separates the reads at the pair from those at the chain.
* `AdmissibleConstants.eventually_norm_lumped_sub_le` gives `eq:lumped-oscillation`
  from the estimates at one field. The analytic input includes the discs in (5).
  Their construction and the domain counts remain hypotheses.
-/

@[expose] public section

noncomputable section

open Filter Finset Metric
open scoped Topology

namespace CoreLean.WilsonLoop

/-- The number `D_X` of Core `prop:component-integral-complex`(i), with `x = ℓ_n`. -/
def componentChange (Cstar C₁₄ x r : ℝ) (N M : ℕ) : ℝ :=
  2 * Cstar * x ^ (4 * r + 1) * N + 2 * C₁₄ * M ^ 5 + 1

namespace Label.LeftBehindValues

variable {S : CubeSystem} {n : ℕ} {ℓ : Label S n} {ι : Type*}
  {X : Finset (S.pi n ℓ.ord_le).Idx} {𝒳 : Finset (Finset (S.pi n ℓ.ord_le).Idx)}
  {v v₀ : ℓ.LeftBehindValues ι} {A : Finset ι}

open Classical in
/-- The attached terms of (K1) read at the pair in Core `lem:lumped-oscillation`(3),
before the minus sign. -/
def attachedAtPair (v : ℓ.LeftBehindValues ι) (X : Finset (S.pi n ℓ.ord_le).Idx)
    (A : Finset ι) : ℂ :=
  ∑ i ∈ v.both ∩ A, v.atPair i (ℓ.bodyRegions X)

/-- The read of an old term on the third configuration at parameters one
(Core `def:left-behind`, (K1) and (K2)). -/
def bodyRead (v : ℓ.LeftBehindValues ι) (X : Finset (S.pi n ℓ.ord_le).Idx) (i : ι) : ℂ :=
  v.atChain i (ℓ.bodyRegions X) (ℓ.bodyOnes X)

open Classical in
/-- Core `prop:component-integral-complex`(i), `𝖥°_X`. Here `A` lists the attached indices
in the body and `w` is (K5). In particular (K4) uses the original body functions. -/
def lumpedCore (v : ℓ.LeftBehindValues ι) (𝒳 : Finset (Finset (S.pi n ℓ.ord_le).Idx))
    (X : Finset (S.pi n ℓ.ord_le).Idx) (A : Finset ι) (w : ℂ) : ℂ :=
  let u := { v with both := v.both \ A, oldOnly := v.oldOnly \ A }
  (∑ Y ∈ (ℓ.bodyCubes X 0).powerset,
    (u.common 𝒳 Y + u.old 𝒳 Y + v.new 𝒳 Y + v.wilsonTerm 𝒳 Y +
      ∑ U ∈ 𝒳.filter (fun U ↦ ℓ.bodyCubes U 0 = Y), v.component U)) - w

open Classical in
/-- The indices removed in `def:component-cost` that occur at this body, with the old
lists disjoint and the reading set in exactly this body (Core `lem:lumped-oscillation`). -/
structure InBody (v : ℓ.LeftBehindValues ι) (𝒳 : Finset (Finset (S.pi n ℓ.ord_le).Idx))
    (X : Finset (S.pi n ℓ.ord_le).Idx) (A : Finset ι) : Prop where
  disjoint : Disjoint v.both v.oldOnly
  old : A ⊆ v.both ∪ v.oldOnly
  unique : ∀ i ∈ A, v.bodiesOf 𝒳 i = {X}

/-- The four parts of Core `lem:lumped-oscillation` at one evaluation. The two old lists
supply all the chain reads. Only the common list supplies a pair read. -/
theorem lumped_eq_core_add (ha : v.InBody 𝒳 X A) (w : ℂ) :
    v.lumped 𝒳 X = v.lumpedCore 𝒳 X A w + w - v.attachedAtPair X A + ∑ i ∈ A, v.bodyRead X i := by
  classical
  let u := { v with both := v.both \ A, oldOnly := v.oldOnly \ A }
  have hc (Y) : v.common 𝒳 Y = u.common 𝒳 Y +
      ∑ i ∈ v.both ∩ A, if ℓ.bodyCubes X 0 = Y then
        v.bodyRead X i - v.atPair i (ℓ.bodyRegions X) else 0 := by
    unfold common
    rw [← sum_sdiff (inter_subset_left (s₁ := v.both) (s₂ := A)), sdiff_inter_self_left]
    refine congrArg (_ + ·) (sum_congr rfl fun i hi ↦ ?_)
    rw [ha.unique i (mem_inter.mp hi).2, ite_eq_right (singleton_ne_empty X)]
    by_cases hy : ℓ.bodyCubes X 0 = Y <;> simp [sum_filter, hy, bodyRead]
  have ho (Y) : v.old 𝒳 Y = u.old 𝒳 Y +
      ∑ i ∈ v.oldOnly ∩ A, if ℓ.bodyCubes X 0 = Y then v.bodyRead X i else 0 := by
    unfold old
    rw [← sum_sdiff (inter_subset_left (s₁ := v.oldOnly) (s₂ := A)), sdiff_inter_self_left]
    refine congrArg (_ + ·) (sum_congr rfl fun i hi ↦ ?_)
    rw [ha.unique i (mem_inter.mp hi).2, ite_eq_right (singleton_ne_empty X)]
    simp [sum_filter, bodyRead]
  have hsum (T : Finset ι) (g : ι → ℂ) :
      ∑ Y ∈ (ℓ.bodyCubes X 0).powerset, ∑ i ∈ T, (if ℓ.bodyCubes X 0 = Y then g i else 0) =
        ∑ i ∈ T, g i := by rw [sum_comm]; simp
  have he : (∑ i ∈ v.both ∩ A, v.bodyRead X i) + ∑ i ∈ v.oldOnly ∩ A, v.bodyRead X i =
      ∑ i ∈ A, v.bodyRead X i := by
    rw [← sum_union (ha.disjoint.mono inter_subset_left inter_subset_left),
      ← union_inter_distrib_right, inter_eq_right.mpr ha.old]
  unfold lumped term
  simp_rw [hc, ho]
  simp only [sum_add_distrib, hsum, sum_sub_distrib]
  unfold lumpedCore attachedAtPair
  simp only [sum_add_distrib]
  linear_combination he

/-- Analytic and counting inputs for the terms with sets in `Y_h⁻` (Core
`lem:lumped-oscillation`(4)–(6)). The layer is that of the shallowest site.
The bound on differences from the centre covers both ordinary terms (twice the
supremum bound) and relics (oscillation). The number `b` is `b⋆ / ρ₀,n`. -/
def HasLayerDiscs (v v₀ : ℓ.LeftBehindValues ι) (X : Finset (S.pi n ℓ.ord_le).Idx)
    (I : Finset ι) (h : ℕ) (C b : ℝ) : Prop :=
  ∃ (l : ι → ℕ) (B : ι → ℝ),
    (∀ i ∈ I, l i ≤ h ∧ 0 ≤ B i ∧ ∃ (Z : ℝ) (T : ℂ → ℂ),
      2 ≤ Z ∧ Z⁻¹ ≤ C * b * S.R (h + 1) * √((n - l i : ℕ) : ℝ) * oldLayerDecay S.L h (l i) ∧
      T 0 = v₀.bodyRead X i ∧ T 1 = v.bodyRead X i ∧ DifferentiableOn ℂ T (ball 0 Z) ∧
      ∀ z ∈ ball (0 : ℂ) Z, ‖T z - T 0‖ ≤ 2 * B i) ∧
    ∀ j ≤ h, ∑ i ∈ I.filter (fun i ↦ l i = j), B i ≤
      C * ((S.L : ℝ) ^ 2 * S.M * S.R h) ^ 4 * (S.R h : ℝ) ^ 5 * (S.L : ℝ) ^ (5 * (h - j))

/-- Apply Schwarz on the discs of (5), then sum on the fibres of the shallowest layer
as in (6) of Core `lem:lumped-oscillation`. Schwarz gives `2‖T‖/Z` here. -/
theorem HasLayerDiscs.norm_sum_sub_le {I : Finset ι} {h : ℕ} {C b : ℝ}
    (H : v.HasLayerDiscs v₀ X I h C b) (hC : 0 ≤ C) (hb : 0 ≤ b) :
    ‖∑ i ∈ I, (v.bodyRead X i - v₀.bodyRead X i)‖ ≤ lumpedLayerSum S n h (2 * C ^ 2) b := by
  obtain ⟨l, B, ht, hc⟩ := H
  refine (norm_sum_le _ _).trans ?_
  rw [← sum_fiberwise_of_maps_to (g := l) (t := range (h + 1))
    (fun i hi ↦ mem_range.mpr (Nat.lt_succ_of_le (ht i hi).1)), lumpedLayerSum, mul_sum]
  refine sum_le_sum fun j hj ↦ ?_
  let d := C * b * S.R (h + 1) * √((n - j : ℕ) : ℝ) * oldLayerDecay S.L h j
  have hd : 0 ≤ d := by
    have := oldLayerDecay_nonneg S.L h j
    unfold d
    positivity
  calc
    _ ≤ ∑ i ∈ I.filter (fun i ↦ l i = j), 2 * B i * d := by
      refine sum_le_sum fun i hi ↦ ?_
      obtain ⟨hiI, rfl⟩ := mem_filter.mp hi
      obtain ⟨-, hB, Z, T, hZ, hZ', h₀, h₁, hT, hM⟩ := ht i hiI
      have hmem : (1 : ℂ) ∈ ball (0 : ℂ) Z := by
        rw [mem_ball, dist_zero_right, norm_one]
        linarith
      have h := Complex.norm_sub_le_div_mul_norm_sub_of_mapsTo_ball_of_mem_closedBall hT hM
        (ball_subset_closedBall hmem) (hM 1 hmem)
      rw [sub_zero, norm_one, mul_one, h₁, h₀, div_eq_mul_inv] at h
      exact h.trans (mul_le_mul_of_nonneg_left hZ' (by positivity))
    _ ≤ 2 * (C * ((S.L : ℝ) ^ 2 * S.M * S.R h) ^ 4 * (S.R h : ℝ) ^ 5 *
        (S.L : ℝ) ^ (5 * (h - j))) * d := by
      rw [← sum_mul, ← mul_sum]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hc j (Nat.lt_succ_iff.mp (mem_range.mp hj))) two_pos.le) hd
    _ = _ := by unfold d; ring

/-- The estimate of Core `prop:component-integral-complex`(i), extended as in
`lem:lumped-oscillation`(1) to a real pair over the same gauge field. -/
def HasComponentChange (v v₀ : ℓ.LeftBehindValues ι) (𝒳 : Finset (Finset (S.pi n ℓ.ord_le).Idx))
    (X : Finset (S.pi n ℓ.ord_le).Idx) (A : Finset ι) (w w₀ : ℂ) (D : ℝ) : Prop :=
  ‖v.lumpedCore 𝒳 X A w - v₀.lumpedCore 𝒳 X A w₀‖ ≤ D

/-- The box, label, stage and remaining action estimates needed in Core
`prop:component-integral-complex`(i), reserving `u` of the unit error for the Wilson part.
The pair-independent numbers cancel in the difference. -/
structure HasComponentRemainder (v v₀ : ℓ.LeftBehindValues ι)
    (𝒳 : Finset (Finset (S.pi n ℓ.ord_le).Idx)) (X : Finset (S.pi n ℓ.ord_le).Idx)
    (A : Finset ι) (w w₀ I I₀ : ℂ) (Cstar C₁₄ x r : ℝ) (N : ℕ) (u : ℝ) : Prop where
  box : ‖I‖ ≤ C₁₄ * S.M ^ 5
  realBox : ‖I₀‖ ≤ C₁₄ * S.M ^ 5
  rest : ‖(v.lumpedCore 𝒳 X A w - v.wilson X - I) -
      (v₀.lumpedCore 𝒳 X A w₀ - v₀.wilson X - I₀)‖ ≤
        2 * Cstar * x ^ (4 * r + 1) * N + (1 - u)

/-- Combine `prop:wilson-local-complex` and `lem:wilson-tail-complex` with the
non-Wilson estimates in Core `prop:component-integral-complex`(i). Here `L,L₀`
are the values of `localWilsonPartInner`, so the subtractions in `ht` are exactly
the tails of `Label.AreSmallOld.wilsonTail` for the entries of `def:left-behind`. -/
theorem HasComponentRemainder.hasComponentChange {w w₀ I I₀ L L₀ : ℂ}
    {u t Cstar C₁₄ x r : ℝ} {N : ℕ}
    (H : v.HasComponentRemainder v₀ 𝒳 X A w w₀ I I₀ Cstar C₁₄ x r N (u + t))
    (hl : ‖L - L₀‖ ≤ u) (ht : ‖(v.wilson X - L) - (v₀.wilson X - L₀)‖ ≤ t) :
    v.HasComponentChange v₀ 𝒳 X A w w₀ (componentChange Cstar C₁₄ x r N S.M) := by
  unfold HasComponentChange componentChange
  have hw := (norm_add_le _ _).trans (add_le_add hl ht)
  have h := (norm_add_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add H.rest hw))
    ((norm_sub_le _ _).trans (add_le_add H.box H.realBox)))
  ring_nf at h ⊢
  exact h

end Label.LeftBehindValues

namespace Label.IsSmallOld

variable {S : CubeSystem} {n : ℕ} {ℓ : Label S n} {P : OperationParams}
  {X : Finset (S.pi n ℓ.ord_le).Idx}

/-- Analytic and cutoff inputs of Core `lem:lumped-oscillation`(2). The function
`q` represents the squared field at each bond of step `j + 1`. The kernel bound
includes the factor `8 C𝔨 ρc / r⋄`, with its fixed multiplier absorbed in `K`. -/
def HasOuterWeightChange (hX : ℓ.IsSmallOld P X) (w w₀ : ℂ) (K D t x p q₁ : ℝ) : Prop :=
  ∃ q : ∀ m : Fin P.depth, ℓ.componentOuterBonds X (P.oldOrder n + m)
      (hX.isActive.oldOrder_add_lt m.2) → ℝ,
    (∀ m b, q m b ≤ D * x ^ (2 * p)) ∧
      ‖w - w₀‖ ≤ K * √t * x ^ q₁ * ∑ m, ∑ b, q m b

/-- Sum the kernel estimate over the actual outer bonds, including the crossings.
The sharper count with `100` of `lem:component-cost` suffices for the factor `102`
in Core `lem:lumped-oscillation`(2). -/
theorem HasOuterWeightChange.norm_sub_le {hX : ℓ.IsSmallOld P X} {w w₀ : ℂ}
    {K D t x p q₁ : ℝ} (H : hX.HasOuterWeightChange w w₀ K D t x p q₁)
    (hK : 0 ≤ K) (hD : 0 ≤ D) (hx : 0 < x) (hR : S.R (P.oldOrder n + 1) ≤ S.L * S.R n) :
    ‖w - w₀‖ ≤ K * 8 * (100 * ((S.L : ℝ) ^ 2 * S.M)) ^ 4 * D *
      √t * P.depth * (S.R n : ℝ) ^ 4 * x ^ (2 * p + q₁) := by
  obtain ⟨q, hq, hw⟩ := H
  have hcard (m : Fin P.depth) : (∑ b, q m b) ≤
      8 * (100 * ((S.L : ℝ) * S.M * (S.L * S.R n))) ^ 4 * (D * x ^ (2 * p)) := by
    refine (sum_le_card_nsmul _ _ _ (fun b _ ↦ hq m b)).trans ?_
    rw [nsmul_eq_mul, card_univ, Fintype.card_coe]
    refine mul_le_mul_of_nonneg_right ((hX.card_componentOuterBonds_le (Nat.le_add_right _ _)
      (hX.isActive.oldOrder_add_lt m.2)).trans ?_) (by positivity)
    have h : (S.R (P.oldOrder n + 1) : ℝ) ≤ S.L * S.R n := by exact_mod_cast hR
    gcongr
  refine hw.trans ((mul_le_mul_of_nonneg_left (sum_le_card_nsmul _ _ _ (fun m _ ↦ hcard m))
    (by positivity)).trans_eq ?_)
  rw [card_univ, Fintype.card_fin, nsmul_eq_mul, Real.rpow_add hx]
  ring

end Label.IsSmallOld

namespace Label.LeftBehindValues

variable {S : ParameterSystem} {n : ℕ} {ℓ : Label S.toCubeSystem n} {ι : Type*}
  {X : Finset (S.pi n ℓ.ord_le).Idx} {𝒳 : Finset (Finset (S.pi n ℓ.ord_le).Idx)}
  {v v₀ : ℓ.LeftBehindValues ι} {A I : Finset ι} {w w₀ : ℂ}

open Classical in
/-- The outstanding inputs to Core `lem:lumped-oscillation` at one field.
`A` lists attached terms in the body, `I` the ones treated on discs, `w,w₀` the
weights (K5). A single upper bound `C` suffices for the fixed multipliers, including
`M⁷` in the bound on `b = b⋆ / ρ₀,n`. The complex integral comparison is separate
from the estimates on the terms which it omits. -/
structure HasLumpedBounds (v v₀ : ℓ.LeftBehindValues ι)
    (𝒳 : Finset (Finset (S.pi n ℓ.ord_le).Idx)) (X : Finset (S.pi n ℓ.ord_le).Idx)
    (A I : Finset ι) (w w₀ : ℂ) (a : AdmissibleConstants) (ĝ : ℕ → ℝ) (h : ℕ)
    (C Cstar C₁₄ b : ℝ) : Prop where
  body : v.InBody 𝒳 X A
  realBody : v₀.InBody 𝒳 X A
  inside : I ⊆ A
  /-- (1) The part excluding (K5) and the attached terms. -/
  core : v.HasComponentChange v₀ 𝒳 X A w w₀
    (componentChange Cstar C₁₄ (Real.log (ĝ n ^ (-2 : ℤ))) a.r (S.depth a ĝ n) S.M)
  /-- (2) Kernel variation times the sum of the squared outer fields. -/
  weight : ‖w - w₀‖ ≤ C * √(ĝ n) * S.depth a ĝ n * (S.R n : ℝ) ^ 4 *
    Real.log (ĝ n ^ (-2 : ℤ)) ^ (2 * a.p₀ + a.q₁)
  /-- (3) The two evaluations of the terms of the new label. -/
  pair : ∀ u ∈ ({v, v₀} : Set _), ‖u.attachedAtPair X A‖ ≤ C * Real.log (ĝ n ^ (-2 : ℤ)) ^
    (4 * a.r)
  /-- (4) The displacement relative to the radius. -/
  nonneg : 0 ≤ b
  move : b ≤ C * Real.log (ĝ n ^ (-2 : ℤ)) ^ (a.q₁ - a.q₀) *
    ((S.L : ℝ) ^ S.depth a ĝ n)⁻¹ + ĝ n ^ (1 / 4 : ℝ)
  /-- (5) and (6) The discs, radii and counts within the inner neighbourhood. -/
  discs : v.HasLayerDiscs v₀ X I h C b
  /-- (6) The large-domain estimate before bounding the scale sum. -/
  exterior : ‖∑ i ∈ A \ I, (v.bodyRead X i - v₀.bodyRead X i)‖ ≤
    C * lumpedExteriorSum S.toCubeSystem n h (S.depth a ĝ n)

variable {a : AdmissibleConstants} {ĝ : ℕ → ℝ} {h : ℕ} {C Cstar C₁₄ b : ℝ}

/-- The four comparisons in Core `eq:lumped-oscillation`, with a half unit each
for the weights and the two parts of the chain together. -/
theorem HasLumpedBounds.norm_lumped_sub_le
    (H : v.HasLumpedBounds v₀ 𝒳 X A I w w₀ a ĝ h C Cstar C₁₄ b) (hC : 0 ≤ C)
    (hx : 1 ≤ Real.log (ĝ n ^ (-2 : ℤ))) (hw : ‖w - w₀‖ ≤ 1 / 2)
    (hi : lumpedLayerSum S.toCubeSystem n h (2 * C ^ 2) b ≤ 1 / 4)
    (he : C * lumpedExteriorSum S.toCubeSystem n h (S.depth a ĝ n) ≤ 1 / 4) :
    ‖v.lumped 𝒳 X - v₀.lumped 𝒳 X‖ ≤
      componentChange Cstar C₁₄ (Real.log (ĝ n ^ (-2 : ℤ))) a.r (S.depth a ĝ n) S.M +
        (1 + 2 * C) * Real.log (ĝ n ^ (-2 : ℤ)) ^ (4 * a.r + 1) := by
  classical
  set x := Real.log (ĝ n ^ (-2 : ℤ))
  have hc : ‖(∑ i ∈ A, v.bodyRead X i) - ∑ i ∈ A, v₀.bodyRead X i‖ ≤ 1 / 2 := by
    rw [← sum_sub_distrib, ← sum_sdiff H.inside]
    exact (norm_add_le _ _).trans ((add_le_add (H.exterior.trans he)
      ((H.discs.norm_sum_sub_le hC H.nonneg).trans hi)).trans (by norm_num))
  have hp := (norm_sub_le _ _).trans
    (add_le_add (H.pair v (by simp)) (H.pair v₀ (by simp)))
  have hx' := Real.one_le_rpow hx (show 0 ≤ 4 * a.r + 1 by linarith [a.two_le_r])
  have hm := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx
    (show 4 * a.r ≤ 4 * a.r + 1 by linarith)) hC
  rw [lumped_eq_core_add H.body w, lumped_eq_core_add H.realBody w₀,
    add_sub_add_comm, sub_sub_sub_comm, add_sub_add_comm]
  have hcore := H.core
  unfold HasComponentChange at hcore
  refine (norm_add_le _ _).trans ((add_le_add ((norm_sub_le _ _).trans
    (add_le_add ((norm_add_le _ _).trans (add_le_add hcore hw)) hp)) hc).trans ?_)
  linarith only [hx', hm]

/-- At identical evaluations without attached indices the comparisons of
`lem:lumped-oscillation` hold even with zero error coefficients. -/
theorem hasLumpedBounds_empty (hd : Disjoint v.both v.oldOnly) (hg : 0 ≤ ĝ n) :
    v.HasLumpedBounds v 𝒳 X ∅ ∅ w w a ĝ h 0 0 0 0 := by
  classical
  have he : v.InBody 𝒳 X ∅ := ⟨hd, empty_subset _, by simp⟩
  refine ⟨he, he, Subset.rfl, ?_, ?_, ?_, le_rfl, ?_, ?_, ?_⟩
  · simp [HasComponentChange, componentChange]
  · simp
  · simp [attachedAtPair]
  · simpa using Real.rpow_nonneg hg (1 / 4 : ℝ)
  · exact ⟨fun _ ↦ 0, fun _ ↦ 0, by simp, by simp⟩
  · simp

end Label.LeftBehindValues

/-- **Core `eq:lumped-oscillation`**, with `Cosc = 1 + 2C` and a common threshold for all
admissible systems of blocking factors `L,M`, all orders and all evaluations satisfying
the inputs at a field of the component. -/
theorem AdmissibleConstants.eventually_norm_lumped_sub_le (a : AdmissibleConstants)
    {L : ℕ} (hL : 1 < L) (M : ℕ) (hp : 3 * a.r < a.p₀ + a.q₀) {C : ℝ} (hC : 0 ≤ C) :
    ∀ᶠ γ in 𝓝[>] (0 : ℝ), ∀ ⦃S : ParameterSystem⦄ ⦃ĝ : ℕ → ℝ⦄, S.IsAdmissible a ĝ →
      ĝ S.k ≤ γ → S.L = L → S.M = M →
    ∀ {n h : ℕ} {ℓ : Label S.toCubeSystem n} {ι : Type*}
      {v v₀ : ℓ.LeftBehindValues ι} {𝒳 : Finset (Finset (S.pi n ℓ.ord_le).Idx)}
      {X : Finset (S.pi n ℓ.ord_le).Idx} {A I : Finset ι} {w w₀ : ℂ} {Cstar C₁₄ b : ℝ},
      h < n → n - h ≤ S.depth a ĝ n →
      v.HasLumpedBounds v₀ 𝒳 X A I w w₀ a ĝ h C Cstar C₁₄ b →
      ‖v.lumped 𝒳 X - v₀.lumped 𝒳 X‖ ≤
        componentChange Cstar C₁₄ (Real.log (ĝ n ^ (-2 : ℤ))) a.r (S.depth a ĝ n) S.M +
          (1 + 2 * C) * Real.log (ĝ n ^ (-2 : ℤ)) ^ (4 * a.r + 1) := by
  have hq : (0 : ℝ) < 1 / 4 := by norm_num
  filter_upwards [a.eventually_lumpedLayerSum_le hL M hp hC
      (show 0 ≤ 2 * C ^ 2 by positivity) hq,
    a.eventually_lumpedExteriorSum_le hL hC hq (le_refl 0),
    a.eventually_lumpedWeight_le hL (2 * a.p₀ + a.q₁) hC (by norm_num : (0 : ℝ) < 1 / 2),
    a.eventually_forall_log_ref (eventually_ge_atTop 1)]
    with γ hi he hw hx S ĝ hs hg hSL hSM n h ℓ ι v v₀ 𝒳 X A I w w₀ Cstar C₁₄ b hh hd H
  have hn := ℓ.ord_le
  refine H.norm_lumped_sub_le hC (hx hs hg n hn) (H.weight.trans (hw hs hg hSL n hn))
    (hi hs hg hSL hSM n hn h hh hd b H.nonneg (by rw [← hSL]; exact H.move)) ?_
  simpa using he hs hg hSL n hn h hh.le hd

end CoreLean.WilsonLoop
