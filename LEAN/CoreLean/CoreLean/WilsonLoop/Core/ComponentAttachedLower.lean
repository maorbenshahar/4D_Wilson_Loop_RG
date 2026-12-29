module

public import CoreLean.WilsonLoop.Core.ComponentAttachedUpper
public import CoreLean.WilsonLoop.Core.ComponentAttachedRelic
public import CoreLean.WilsonLoop.Core.ComponentInputsTerms

/-!
# The lower scales attached to the ancestor — Core `prop:component-integral-complex`(ii)

The input is the local sum on the positive layers of the ancestor at each
of the two readings, as used after `prop:lower-scale-chain`. A whole cube
estimate alone need not localize to these cells. The term list includes the
uncollected remainders of `prop:lumped-real`.

We compare the count of layer points with the full allowance of
`def:relative-factor`, and combine the lists of (K1) and (K2). There are
no relics of the new label in these lists.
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

namespace Label

variable {ℓ : Label C n} {Y : Finset (C.pi n ℓ.ord_le).Idx}

/-- The positive-layer count used for the cells of `Z` after `prop:lower-scale-chain`.
For a small old component all terms above `h` vanish. -/
def attachedLayerCount (ℓ : Label C n) (P : OperationParams)
    (X : Finset (C.pi n ℓ.ord_le).Idx) : ℝ :=
  ∑ i : Fin (n + 1) with 1 ≤ i.val, (ℓ.toDomainSeq.layerCount
    ((Nat.lt_succ_iff.mp i.2).trans ℓ.ord_le)
    (ℓ.Z (P.oldOrder n) ∩ (C.pi n ℓ.ord_le).unionSites X) : ℝ)

/-- The number `E_h(Z)` of Core `def:relative-factor`, including the collar
terms. Here `Ec` and `ϱ` are the second-family and remainder bounds. -/
def attachedLowerCost (ℓ : Label C n) (P : OperationParams)
    (X : Finset (C.pi n ℓ.ord_le).Idx) (E₁ β : ℝ) (ĝ Ec ϱ : ℕ → ℝ) : ℝ :=
  let Z := ℓ.Z (P.oldOrder n) ∩ (C.pi n ℓ.ord_le).unionSites X
  let I := univ.filter fun i : Fin (n + 1) ↦ 1 ≤ i.val ∧ i.val ≤ P.oldOrder n
  E₁ * (∑ i ∈ I, ((1 - (C.L : ℝ) ^ (-β))⁻¹ +
    ∑ l ∈ Icc 1 i.val, (ĝ l ^ 2)⁻¹ * (Ec l + ϱ l)) *
      ℓ.toDomainSeq.layerCellCount ((Nat.lt_succ_iff.mp i.2).trans ℓ.ord_le) Z) +
  E₁ * ∑ l ∈ I, ∑ i ∈ I with l ≤ i,
    (ℓ.toDomainSeq.layerCellCount ((Nat.lt_succ_iff.mp i.2).trans ℓ.ord_le)
      (Z ∩ (ℓ.Λ l \ ℓ.innerΛ l ((Nat.lt_succ_iff.mp l.2).trans ℓ.ord_le))) : ℝ)

/-- At a point of the ancestor the layer index is at most the old order,
by `eq:old-component`. The count in `prop:lower-scale-chain` on these
cells is therefore paid for by the first sum of `def:relative-factor`. -/
theorem IsSmallOld.attachedLayerCount_le (hX : ℓ.IsSmallOld P Y) {E₁ β : ℝ}
    (hE : 0 ≤ E₁) (hβ : 0 < β) {ĝ Ec ϱ : ℕ → ℝ}
    (he : ∀ l ∈ Icc 1 (P.oldOrder n), 0 ≤ Ec l + ϱ l) :
    E₁ * ℓ.attachedLayerCount P Y ≤ ℓ.attachedLowerCost P Y E₁ β ĝ Ec ϱ := by
  let Z := ℓ.Z (P.oldOrder n) ∩ (C.pi n ℓ.ord_le).unionSites Y
  let I := univ.filter fun i : Fin (n + 1) ↦ 1 ≤ i.val ∧ i.val ≤ P.oldOrder n
  have hcount : ℓ.attachedLayerCount P Y = ∑ i ∈ I, (ℓ.toDomainSeq.layerCount
      ((Nat.lt_succ_iff.mp i.2).trans ℓ.ord_le) Z : ℝ) := by
    symm
    refine sum_subset (fun i hi ↦ mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi).2.1⟩) ?_
    intro i hi hn
    have hlt : P.oldOrder n < i.val := lt_of_not_ge fun h ↦
      hn (mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi).2, h⟩)
    unfold DomainSeq.layerCount
    rw [card_eq_zero.mpr (eq_empty_of_forall_notMem ?_), Nat.cast_zero]
    intro y hy
    obtain ⟨hy, hz⟩ := mem_inter.mp hy
    have hΩ := (mem_sdiff.mp (ℓ.toDomainSeq.mem_layer.mp hy)).1
    have hh := inter_Z_subset_oldNbhd (ℓ := ℓ) (X := Y) hX.oldOrder_lt 8
      (mem_pointsIn.mp hz)
    rw [← hX.sdiff_Ω _ le_rfl hX.oldOrder_lt] at hh
    exact (mem_sdiff.mp hh).2 (ℓ.toDomainSeq.Ω_anti hlt hΩ)
  rw [hcount]
  unfold attachedLowerCost
  refine le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left (sum_le_sum ?_) hE) (by positivity)
  intro i hi
  have hp := sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg
    (by exact_mod_cast C.one_lt_L : (1 : ℝ) < C.L) (neg_neg_of_pos hβ))
  have ha : 1 ≤ (1 - (C.L : ℝ) ^ (-β))⁻¹ :=
    one_le_inv₀ hp |>.mpr (sub_le_self _ (by positivity))
  have hb : 0 ≤ ∑ l ∈ Icc 1 i.val, (ĝ l ^ 2)⁻¹ * (Ec l + ϱ l) := by
    refine sum_nonneg fun l hl ↦ mul_nonneg (by positivity) (he l ?_)
    exact mem_Icc.mpr ⟨(mem_Icc.mp hl).1, (mem_Icc.mp hl).2.trans (mem_filter.mp hi).2.2⟩
  exact (Nat.cast_le.mpr (ℓ.toDomainSeq.layerCount_le_layerCellCount _)).trans
    (le_mul_of_one_le_left (Nat.cast_nonneg _) (le_add_of_le_of_nonneg ha hb))

end Label

namespace CoreTerm

/-- The localized input to `prop:lumped-real`, for a sublist of the actual
attached lower indices. These are the cell, regular, second family, coupling
and remainder cases of `def:component-cost`. Use it once per configuration. -/
def HasAttachedLowerSum (t : CoreTerm C G n) (P : OperationParams)
    (X : Finset (C.pi n t.label.ord_le).Idx) (K : Finset (TermIndex C))
    (value : TermIndex C → ℂ) (low : ℝ) : Prop :=
  K ⊆ lowerReadings n (t.attachedTerms P X) ∧
    ∑ k ∈ K, ‖value k‖ ≤ low * t.label.attachedLayerCount P X

end CoreTerm


namespace Label.LeftBehindValues

open DensityTerm.ComponentForm

variable {K : Finset (TermIndex C)} {v₀ : t.label.LeftBehindValues (TermIndex C)}

open Classical in
/-- Assemble the actual attached lists of `prop:lumped-real` and
`prop:component-integral-complex`(ii). Use `eventually_hasBoundarySplit`
at the chosen error, and the localized sum at the chain and at the subtracted
reading separately. The relic list is the ancestor's, read at order `n`. -/
theorem hasAttachedEstimates_of_readings {f : t.ComponentForm} {Y : t.label.largeComponents}
    {h : ℕ} {u : CoreTerm C G h} {g : u.ComponentForm} {Z : u.label.largeComponents}
    {p : f.Φ Y → g.Φ Z} {y : g.Φ Z} {ω low E₁ β : ℝ} {ĝ : ℕ → ℝ}
    (ht : t.IsDensityTerm d D 𝔖) (hX : t.label.IsSmallOld P Y.val)
    (hJ : ∀ k ∈ J, t.IsAttachedBoundaryRead P d D 𝔖 Y.val k (v.bodyRead Y.val k))
    (hb : HasBoundarySplit t v Y.val J (P.oldOrder n)
      (t.label.attachedBoundaryCost P Y.val d.B₀) ω)
    (hc : t.HasAttachedLowerSum P Y.val K (v.bodyRead Y.val) low)
    (hp : t.HasAttachedLowerSum P Y.val K (v.pairRead Y.val) low)
    (hl : 0 ≤ low) (hE : 2 * low ≤ E₁) (hβ : 0 < β)
    (he : ∀ l ∈ Icc 1 (P.oldOrder n), 0 ≤ d.Ec l + d.ϱ l)
    (hk : KeepsRelicTerms g f Z Y p)
    (hB : ∀ r ∈ relicsIn Z, 0 ≤ d.B₀ * 𝔖.relicNumber r)
    (hv : ∀ r (hr : r ∈ relicsIn Z),
      f.ReadsRelic 𝔖 Y p y r (mem_filter.mp (hk.mem_relicsIn r hr)).1
        (v.bodyRead Y.val (.relic r (u.label.relic_scale_le_k (mem_filter.mp hr).1)))
        (v₀.bodyRead Y.val (.relic r (u.label.relic_scale_le_k (mem_filter.mp hr).1))))
    (ho : ∀ i ∈ attachedRelicIndices Z, v.pairRead Y.val i = 0) :
    HasAttachedEstimates t 𝔖 v v₀ Y.val (J ∪ K ∪ attachedRelicIndices Z)
      (t.label.attachedBoundaryCost P Y.val d.B₀ + ω)
      (t.label.attachedLowerCost P Y.val E₁ β ĝ d.Ec d.ϱ)
      (∑ i ∈ attachedRelicIndices Z, f.relicAllowance 𝔖 Y p y i) := by
  classical
  have hj (i) (hi : i ∈ J) : CoreTerm.boundaryIndexWeight i ≠ 0 := by
    obtain ⟨j, A, rfl, -⟩ := hJ i hi
    exact (Real.exp_pos _).ne'
  have hs (i) (hi : i ∈ K) := (mem_filter.mp (hc.1 hi)).2
  refine ⟨J, K, attachedRelicIndices Z, rfl, disjoint_left.mpr (fun i h h' ↦
    hj i h (hs i h').2.2), ?_, ⟨_, _, _, le_rfl, hb⟩,
    ⟨_, low, E₁, ?_, hE, hX.attachedLayerCount_le
      ((mul_nonneg zero_le_two hl).trans hE) hβ he, hc.2, hp.2⟩,
    f.relicAllowance 𝔖 Y p y, le_rfl, fun i hi ↦ ⟨ho i hi, ?_⟩⟩
  · refine disjoint_left.mpr fun i hi hr ↦ ?_
    obtain ⟨r, -, rfl⟩ := mem_image.mp hr
    rcases mem_union.mp hi with h | h
    · exact hj _ h rfl
    · exact (lt_irrefl 0) (hs _ h).1
  · unfold attachedLayerCount
    positivity
  · exact (hk.attached_relic_bounds (v := v.bodyRead Y.val) (v₀ := v₀.bodyRead Y.val)
      ht hB hv).1 i hi

omit [CompactSpace G.carrier] [NeZero N] in
/-- Empty attached lists need no allowance, at arbitrary readings
(`prop:component-integral-complex`(ii)). -/
theorem hasAttachedEstimates_empty :
    HasAttachedEstimates t 𝔖 v v₀ X ∅ 0 0 0 := by
  classical
  refine ⟨∅, ∅, ∅, by simp, by simp, by simp,
    ⟨n, 0, 0, by simp, ⟨by simp, by simp, by simp⟩⟩,
    ⟨0, 0, 0, by simp⟩, fun _ ↦ 0, by simp⟩

end Label.LeftBehindValues

end CoreLean.WilsonLoop
