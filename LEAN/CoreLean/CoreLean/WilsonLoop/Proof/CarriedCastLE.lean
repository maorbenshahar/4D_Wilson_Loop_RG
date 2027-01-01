module

public import CoreLean.WilsonLoop.Proof.CarriedTail
public import CoreLean.WilsonLoop.Proof.FlatCarriedData
public import CoreLean.WilsonLoop.Proof.FlatDeviationSplit

/-!
# The deviation tail of a form with carried groups

## Main definition

* `DressedLoopForm.deviationTail` selects the deviation groups meeting the traversal
  whose reach meets the threshold in [WL] `eq:tail-clause`.

## Main statements

* `TermGroup.stepReachIndex_castLE` compares the same traversal at the same scale.
* `FullDressedLoopForm.flatCarriedData_carries` supplies the hypotheses on the old groups
  of [WL] `prop:carried-real` concerning the insertion, its weight and its coefficient.
* `FullDressedLoopForm.tsum_tailCoeff_range_castLE` identifies the carried contribution.
* `FullDressedLoopForm.hasSum_tailCoeff_flatCarriedData_iff` identifies the entire tail
  with the disjoint sum in `ParameterConstants.TubeSetting.tsum_carriedTail_add_made_le`.

## Implementation notes

`Carries` alone allows the coefficient to increase. The flat construction keeps it fixed.
We split the sum at the production index. Only the first part is in the range of the
embedding, and only selected old groups contribute there.

## References

[WL] `def:dressed-loop`(ii)–(iii), `eq:tail-clause`, `prop:carried-real`,
`eq:deviation-recursion`, `thm:inductive-step`.
-/

@[expose] public section

noncomputable section

namespace CoreLean.WilsonLoop

variable {N k n : ℕ} {C : CubeSystem} {G : GaugeGroup N} {κ : Type*}
  {γ : κ → List (Bond C.size)} {d : κ → ℕ} {Λ : ℝ}

namespace TermGroup

variable {hk : k ≤ C.k} {hn : n ≤ C.k}

/-- Split a sum at production step `k` ([WL] `eq:deviation-recursion`). The later summand
is extended by zero on the range of the earlier groups, as in the disjoint sum of
`tsum_carriedTail_add_made_le`. -/
theorem hasSum_iff_castLE {M : Type*} [AddCommMonoid M] [TopologicalSpace M]
    (h : k ≤ n) (hk : k ≤ C.k) (f : TermGroup C γ hn → M) {b : M} :
    HasSum f b ↔ HasSum (Sum.elim (f ∘ castLE h hk hn)
      ({V : TermGroup C γ hn | k < V.1.val + 1}.indicator f)) b := by
  classical
  let e := castLE (γ := γ) h hk hn
  let R := Set.range e
  -- Split the later type into the old type and the complement of its image.
  let p := (Equiv.sumCongr (Equiv.ofInjective e e.injective) (Equiv.refl ↥Rᶜ)).trans
    (Equiv.Set.sumCompl R)
  -- Include that complement back into the full index type of the second summand.
  have hj : Function.Injective (Sum.map (@id (TermGroup C γ hk)) (Subtype.val : ↥Rᶜ → _)) :=
    Function.injective_id.sumMap Subtype.val_injective
  rw [← p.hasSum_iff, ← hj.hasSum_iff]
  · apply Iff.of_eq
    congr 1
    funext i
    cases i with
    | inl W => rfl
    | inr V =>
      have hV : k < V.val.1.val + 1 :=
        lt_of_not_ge fun hv ↦ V.property ((mem_range_castLE h).2 hv)
      exact (Set.indicator_of_mem (s := {V : TermGroup C γ hn | k < V.1.val + 1}) hV f).symm
  · rintro (W | V) hi
    · exact (hi ⟨.inl W, rfl⟩).elim
    · apply Set.indicator_of_notMem
      intro hV
      exact hi ⟨.inr ⟨V, fun hv ↦ not_lt_of_ge ((mem_range_castLE h).1 hv) hV⟩, rfl⟩

/-- Viewing a group at a later order preserves its reach at any fixed traversal and
scale ([WL] `eq:contraction-first`). -/
@[simp] theorem stepReachIndex_castLE [DecidableEq κ] (h : k ≤ n) (W : TermGroup C γ hk)
    (s : ℕ) (𝔫 : κ × ℕ) :
    (W.castLE h hk hn).stepReachIndex s 𝔫 = W.stepReachIndex s 𝔫 := by
  rfl

end TermGroup

variable [DecidableEq κ] {t : CoreTerm C G k}

namespace DressedLoopForm

/-- Groups in the sum of [WL] `eq:tail-clause` at a traversal of the current order. -/
def deviationTail (F : DressedLoopForm t γ (d := d)) (𝔫 : κ × ℕ) (r : ℕ) :
    Set (TermGroup C γ t.label.ord_le) :=
  {W | W ∈ F.deviationGroups 𝔫 ∧ r ≤ W.stepReachIndex (C.L ^ k) 𝔫}

@[simp] theorem mem_deviationTail {F : DressedLoopForm t γ (d := d)}
    {W : TermGroup C γ t.label.ord_le} {𝔫 : κ × ℕ} {r : ℕ} :
    W ∈ F.deviationTail 𝔫 r ↔ W ∈ F.deviationGroups 𝔫 ∧ r ≤ W.stepReachIndex (C.L ^ k) 𝔫 := by
  rfl

/-- The weight of [WL] `eq:tail-clause` is unchanged when the coefficient `b_W` is kept
fixed as in `def:dressed-loop`(ii). The equality is assumed here for arbitrary forms and
proved below for the flat construction. -/
theorem tailCoeff_castLE {u : CoreTerm C G n} {F : DressedLoopForm t γ (d := d)}
    {H : DressedLoopForm u γ (d := d)} (c : DressedLoopConstants Λ) (h : k ≤ n)
    {W : TermGroup C γ t.label.ord_le}
    (hb : H.perInsertionCoeff (W.castLE h _ u.label.ord_le) = F.perInsertionCoeff W) :
    H.tailCoeff c (W.castLE h _ u.label.ord_le) = F.tailCoeff c W := by
  rw [tailCoeff, tailCoeff, hb, TermGroup.sizeWeight_castLE]
  rfl

end DressedLoopForm

namespace FullDressedLoopForm

variable {u : CoreTerm C G (k + 1)} (F : FullDressedLoopForm t γ (d := d))
  (A : FullDressedLoopForm u γ (d := d)) {S : Set (TermGroup C γ t.label.ord_le)}

/-- Any selection of old groups gives the carrying relation of [WL] `prop:carried-real`.
The choice of the surviving groups in `prop:regrouping` is arbitrary here. -/
theorem flatCarriedData_carries (hS : S ⊆ F.groups) :
    (F.flatCarriedData A S).toDressedLoopForm.Carries F.toDressedLoopForm (Nat.le_succ k) where
  mem_groups W hW := hS ((F.cast_mem_flatCarriedData_groups A S W).mp hW)
  insertion_eq W _ q o := congrFun (congrFun (F.flatCarriedData_insertion_cast A S W) q) o
  θ_le W _ := (F.flatCarriedData_θ_cast A S W).le
  perInsertionCoeff_le W _ := (F.flatCarriedData_perInsertionCoeff_cast A S W).ge

/-- The flat construction keeps the weighted coefficient of [WL] `eq:tail-clause` at
every old index, including indices outside the selected family. -/
@[simp] theorem flatCarriedData_tailCoeff_castLE (S : Set (TermGroup C γ t.label.ord_le))
    (c : DressedLoopConstants Λ) (W : TermGroup C γ t.label.ord_le) :
    (F.flatCarriedData A S).tailCoeff c (W.castLE (Nat.le_succ k) _ u.label.ord_le) =
      F.tailCoeff c W :=
  DressedLoopForm.tailCoeff_castLE c (Nat.le_succ k)
    (F.flatCarriedData_perInsertionCoeff_cast A S W)

variable (hS : S ⊆ F.groups) (hF : F.attached = ∅)

include hS hF

/-- Among the old indices precisely the selected deviation groups survive as deviation
groups ([WL] `def:dressed-loop`(ii)). The earlier form has no attached groups, as on the
term without large-field regions in `prop:carried-real`. -/
theorem isDeviationSpecies_flatCarriedData_castLE (W : TermGroup C γ t.label.ord_le) :
    (F.flatCarriedData A S).IsDeviationSpecies (W.castLE (Nat.le_succ k) _ u.label.ord_le) ↔
      W ∈ S ∧ F.IsDeviationSpecies W := by
  have hm := F.cast_mem_flatCarriedData_groups A S W
  constructor
  · exact fun hW ↦ ⟨hm.mp hW.1, (F.flatCarriedData_carries A hS).isDeviationSpecies hF hW⟩
  · rintro ⟨hW, _, _, he⟩
    exact ⟨hm.mpr hW, by simp, (W.embeds_castLE _).2 he⟩

/-- Pulling the successor tail back along the embedding gives the selected part of
[WL] `eq:contraction-first` on a form without attached groups. -/
theorem mem_deviationTail_flatCarriedData_castLE (𝔫 : κ × ℕ) (r : ℕ)
    (W : TermGroup C γ t.label.ord_le) :
    W.castLE (Nat.le_succ k) _ u.label.ord_le ∈ (F.flatCarriedData A S).deviationTail 𝔫 r ↔
      W ∈ S ∩ F.carriedTail 𝔫 r := by
  simp only [DressedLoopForm.mem_deviationTail, DressedLoopForm.deviationGroups,
    Set.mem_ofPred_eq, F.isDeviationSpecies_flatCarriedData_castLE A hS hF,
    TermGroup.castLE_snd, TermGroup.stepReachIndex_castLE, Set.mem_inter_iff,
    DressedLoopForm.mem_carriedTail, and_assoc]
  rfl

variable (c : DressedLoopConstants Λ) (𝔫 : κ × ℕ) (r : ℕ)

/-- The carried summand of [WL] `eq:deviation-recursion` for a selection from a form
without attached groups, in the original indexing. -/
theorem indicator_tailCoeff_flatCarriedData_comp_castLE :
    ((F.flatCarriedData A S).deviationTail 𝔫 r).indicator ((F.flatCarriedData A S).tailCoeff c) ∘
      TermGroup.castLE (Nat.le_succ k) t.label.ord_le u.label.ord_le =
        (S ∩ F.carriedTail 𝔫 r).indicator (F.tailCoeff c) := by
  classical
  funext W
  simp only [Function.comp_apply, Set.indicator_apply,
    F.mem_deviationTail_flatCarriedData_castLE A hS hF, flatCarriedData_tailCoeff_castLE]

/-- [WL] `eq:contraction-first` on the range of the embedding equals the selected old
tail when the earlier form has no attached groups. No summability is needed. -/
theorem tsum_tailCoeff_range_castLE :
    ∑' V : Set.range (TermGroup.castLE (γ := γ) (Nat.le_succ k) t.label.ord_le u.label.ord_le),
      ((F.flatCarriedData A S).deviationTail 𝔫 r).indicator
        ((F.flatCarriedData A S).tailCoeff c) V =
      ∑' W, (S ∩ F.carriedTail 𝔫 r).indicator (F.tailCoeff c) W := by
  rw [tsum_range _ (TermGroup.castLE (Nat.le_succ k) t.label.ord_le u.label.ord_le).injective,
    ← F.indicator_tailCoeff_flatCarriedData_comp_castLE A hS hF c 𝔫 r]
  rfl

/-- [WL] `eq:deviation-recursion` for the flat construction. With no earlier attached
groups, the successor tail has the same sums as the disjoint family of the selected old
tail and the newly made deviation groups. Membership on the new part is tested in the
candidate, so the template may have arbitrary attached groups. -/
theorem hasSum_tailCoeff_flatCarriedData_iff {b : ℝ} :
    HasSum (((F.flatCarriedData A S).deviationTail 𝔫 r).indicator
      ((F.flatCarriedData A S).tailCoeff c)) b ↔
    HasSum (Sum.elim ((S ∩ F.carriedTail 𝔫 r).indicator (F.tailCoeff c))
      ((A.madeGroups ∩ (F.flatCarriedData A S).deviationTail 𝔫 r).indicator
        (A.tailCoeff c))) b := by
  have hmade : {V : TermGroup C γ u.label.ord_le | k < V.1.val + 1} ∩
      (F.flatCarriedData A S).deviationTail 𝔫 r =
      A.madeGroups ∩ (F.flatCarriedData A S).deviationTail 𝔫 r := by
    rw [← F.flatCarriedData_madeGroups A S]
    ext V
    constructor
    · rintro ⟨h, ht⟩
      exact ⟨⟨ht.1.1.1, le_antisymm V.1.isLt h⟩, ht⟩
    · rintro ⟨⟨_, h⟩, ht⟩
      exact ⟨Nat.lt_of_succ_le h.ge, ht⟩
  rw [TermGroup.hasSum_iff_castLE (Nat.le_succ k) t.label.ord_le,
    F.indicator_tailCoeff_flatCarriedData_comp_castLE A hS hF, Set.indicator_indicator, hmade]
  have heq : (A.madeGroups ∩ (F.flatCarriedData A S).deviationTail 𝔫 r).indicator
      ((F.flatCarriedData A S).tailCoeff c) =
      (A.madeGroups ∩ (F.flatCarriedData A S).deviationTail 𝔫 r).indicator (A.tailCoeff c) := by
    refine Set.indicator_congr fun V hV ↦ ?_
    rw [DressedLoopForm.tailCoeff, DressedLoopForm.tailCoeff,
      F.flatCarriedData_perInsertionCoeff_of_mem_madeGroups A S V hV.1]
  rw [heq]

end FullDressedLoopForm

end CoreLean.WilsonLoop
