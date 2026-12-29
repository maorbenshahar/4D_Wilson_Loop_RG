module

public import CoreLean.WilsonLoop.Core.ComponentIntegralComplex

/-!
# Attached readings at a complex pair — Core `prop:component-integral-complex`(ii)

`HasAttachedEstimates` records the counting cover, the two lower-scale estimates,
and the relic families with their real centres. `re_attachedPart_le` sums these
bounds with the signs in (K1) and (K2).

The cover must account for **all** nonzero boundary readings in the budget `B`.
The proof of `prop:lumped-real` assigns terms of shallowest layer above `h` to
`ω′`. That argument alone would leave an extra error in the printed (ii).
-/

@[expose] public section

noncomputable section

open Finset

namespace CoreLean.WilsonLoop.Label.LeftBehindValues

variable {C : CubeSystem} {N n : ℕ} {G : GaugeGroup N}
  {t : CoreTerm C G n} {X : Finset (C.pi n t.label.ord_le).Idx}
  {A : Finset (TermIndex C)} {v v₀ : t.label.LeftBehindValues (TermIndex C)}

open Classical in
/-- The reading subtracted in (K1), zero in (K2) of Core `def:left-behind`. -/
def pairRead {ℓ : Label C n} {ι : Type*} (v : ℓ.LeftBehindValues ι)
    (X : Finset (C.pi n ℓ.ord_le).Idx) (i : ι) : ℂ :=
  if i ∈ v.both then v.atPair i (ℓ.bodyRegions X) else 0

/-- A relic reading at rotation one in Core `def:component-factor`. The centre
reads the term over `P₀` at the same fields and the same pending variables.
`c` can be the bound for the supremum over all fields with these component data. -/
def IsRelicReading (t : CoreTerm C G n) (𝔖 : DensitySpaces N C)
    (i : TermIndex C) (z z₀ : ℂ) (c : ℝ) : Prop :=
  ∃ (r : ℕ × Finset (Site C.size)) (hr : r ∈ t.label.relics),
    i = .relic r (t.label.relic_scale_le_k hr) ∧
    ∃ (F : ScaleForms N C.size) (p : t.Pending),
    ∃ ψ ∈ 𝔖.relicFamiliesIn r.1 t.label.support
        ((t.relicTerm r hr).term.support {(t.relicTerm r hr).cube}),
      IsReadFamily G ((t.relicTerm r hr).term.domain {(t.relicTerm r hr).cube} F p) F ψ ∧
      (∃ s ∈ ψ.domain, z = (t.relicTerm r hr).term {(t.relicTerm r hr).cube}
        (ψ.toFun s).1 F p 1 (ψ.toFun s).2.2) ∧
      z₀ = (t.relicTerm r hr).term {(t.relicTerm r hr).cube}
        (ψ.toFun ψ.centre).1 F p 1 (ψ.toFun ψ.centre).2.2 ∧
      relicReadSup G ((t.relicTerm r hr).term.domain {(t.relicTerm r hr).cube} F p)
        (𝔖.relicFamiliesIn r.1 t.label.support
          ((t.relicTerm r hr).term.support {(t.relicTerm r hr).cube})) F
        (fun q h ↦ (t.relicTerm r hr).term {(t.relicTerm r hr).cube} q F p 1 h) ≤ c

/-- The whole family enters the supremum in `def:component-factor`, including
its complex values. No absolute bound on a relic term is required. -/
theorem IsRelicReading.re_le {𝔖 : DensitySpaces N C} {i : TermIndex C} {z z₀ : ℂ} {c : ℝ}
    (h : IsRelicReading t 𝔖 i z z₀ c) : z.re ≤ c := by
  obtain ⟨r, hr, -, F, p, ψ, hψ, h, ⟨s, hs, rfl⟩, -, hc⟩ := h
  apply EReal.coe_le_coe_iff.mp
  refine le_trans ?_ hc
  refine re_le_relicReadSup
    (v := fun q k ↦ (t.relicTerm r hr).term {(t.relicTerm r hr).cube} q F p 1 k)
    (q := (ψ.toFun s).1) (h := (ψ.toFun s).2.2) ?_
  refine Or.inr ⟨ψ, hψ, h, s, hs, ?_⟩
  exact Prod.ext rfl (Prod.ext (h.rotation_eq s hs) rfl)

open Classical in
/-- Core `prop:component-integral-complex`(ii), data for summing the three families
on the body. `V` is the cell count, `U` the cubes charged under `eq:countable`.
The cell hypotheses are the sums on the two domains in `prop:lower-scale-chain`.
The boundary budget uses the ordinary boundary indices of the old label. -/
def HasAttachedEstimates (t : CoreTerm C G n) (𝔖 : DensitySpaces N C)
    (v v₀ : t.label.LeftBehindValues (TermIndex C)) (X : Finset (C.pi n t.label.ord_le).Idx)
    (A : Finset (TermIndex C)) (B E Ĉ : ℝ) : Prop :=
  ∃ J K T : Finset (TermIndex C),
    A = J ∪ K ∪ T ∧ Disjoint J K ∧ Disjoint (J ∪ K) T ∧
    (∃ (U : Finset (Σ i : Fin (n + 1), (C.pi i ((Nat.lt_succ_iff.mp i.2).trans
        t.label.ord_le)).Idx)) (B₀ : ℝ), 0 ≤ B₀ ∧ B₀ * (#U * (2 * PolymerGrid.D7)) ≤ B ∧
      ∀ i ∈ J, v.pairRead X i = 0 ∧ (v.bodyRead X i ≠ 0 →
        (∃ q ∈ U, i ∈ t.countedIndices (Nat.lt_succ_iff.mp q.1.2) q.2) ∧
        ‖v.bodyRead X i‖ ≤ B₀ * CoreTerm.boundaryIndexWeight i)) ∧
    (∃ V low E₁ : ℝ, 0 ≤ V ∧ 2 * low ≤ E₁ ∧ E₁ * V ≤ E ∧
      ∑ i ∈ K, ‖v.bodyRead X i‖ ≤ low * V ∧ ∑ i ∈ K, ‖v.pairRead X i‖ ≤ low * V) ∧
    ∃ c : TermIndex C → ℝ, (∑ i ∈ T, c i) ≤ Ĉ ∧
      ∀ i ∈ T, v.pairRead X i = 0 ∧
        IsRelicReading t 𝔖 i (v.bodyRead X i) (v₀.bodyRead X i) (c i)

/-- Core `prop:component-integral-complex`(ii), the sum attached to the old region. -/
theorem HasAttachedEstimates.re_attachedPart_le {𝔖 : DensitySpaces N C} {B E Ĉ : ℝ}
    (h : HasAttachedEstimates t 𝔖 v v₀ X A B E Ĉ) (ht : t.HasCountableBoundaryTerms) :
    (v.attachedPart X A).re ≤ B + E + Ĉ := by
  classical
  obtain ⟨J, K, T, rfl, hd, hd', ⟨U, B₀, hb, hB, hj⟩,
    ⟨V, low, E₁, hv, he, hE, hc, hp⟩, c, hC, hr⟩ := h
  have heq (I : Finset (TermIndex C)) :
      v.attachedAtPair X I = ∑ i ∈ I, v.pairRead X i := by
    rw [attachedAtPair, inter_comm, ← filter_mem_eq_inter, sum_filter]
    rfl
  rw [attachedPart, heq, ← sum_sub_distrib, sum_union hd', sum_union hd,
    Complex.add_re, Complex.add_re]
  refine add_le_add (add_le_add ?_ ?_) ?_
  · refine (Complex.re_le_norm _).trans ((norm_sum_le _ _).trans ?_)
    rw [← sum_filter_of_ne (p := fun i ↦ v.bodyRead X i ≠ 0) (by
      intro i hi hne
      exact fun hz ↦ hne (by rw [hz, (hj i hi).1, sub_zero, norm_zero]))]
    refine (sum_le_sum (g := fun i ↦ B₀ * CoreTerm.boundaryIndexWeight i)
      fun i hi ↦ ?_).trans (le_trans ?_ hB)
    · obtain ⟨hi, hne⟩ := mem_filter.mp hi
      rw [(hj i hi).1, sub_zero]
      exact ((hj i hi).2 hne).2
    rw [← mul_sum]
    refine mul_le_mul_of_nonneg_left ((sum_le_sum_sum_of_forall_exists_mem
      (u := fun q ↦ t.countedIndices (Nat.lt_succ_iff.mp q.1.2) q.2)
      (t := U) (fun i hi ↦ ((hj i (mem_filter.mp hi).1).2 (mem_filter.mp hi).2).1)
      ?_).trans ?_) hb
    · intro _ _ k _
      cases k <;> simp [CoreTerm.boundaryIndexWeight, (Real.exp_pos _).le]
    simpa only [nsmul_eq_mul] using sum_le_card_nsmul U _ _ (fun q _ ↦
      CoreTerm.sum_countedIndices_le ht (Nat.lt_succ_iff.mp q.1.2) q.2)
  · rw [sum_sub_distrib]
    refine (Complex.re_le_norm _).trans ((norm_sub_le _ _).trans
      ((add_le_add ((norm_sum_le _ _).trans hc) ((norm_sum_le _ _).trans hp)).trans ?_))
    linarith only [mul_le_mul_of_nonneg_right he hv, hE]
  · rw [Complex.re_sum]
    refine (sum_le_sum fun i hi ↦ ?_).trans hC
    rw [(hr i hi).1, sub_zero]
    exact (hr i hi).2.re_le

end CoreLean.WilsonLoop.Label.LeftBehindValues
