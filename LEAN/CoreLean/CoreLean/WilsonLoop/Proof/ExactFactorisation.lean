module

public import CoreLean.WilsonLoop.Cluster.FamilySplit
public import CoreLean.WilsonLoop.Proof.ArcWordSplit
public import CoreLean.WilsonLoop.Proof.GroupSum
public import CoreLean.WilsonLoop.Proof.OccurrenceRegrouping
public import CoreLean.WilsonLoop.Proof.OccurrenceVertices

/-!
# Exact factorisation of a dressed loop

## Main definitions

* `DressedLoopForm.extendedReferenceGas` gives zero activity to every group outside the made groups.
* `DressedLoopForm.unsplitInsertionAt` restores the scalar transport on each made group.
* `DressedLoopForm.unsplitWord` evaluates the resulting word, extended by zero off families.

## Main statements

* `DressedLoopForm.unsplitWord_eq_sum_powerset` splits the word over deviation subfamilies.
* `DressedLoopForm.tsum_unsplitWord_eq` factors out the partition function of the reference gas.
* `DressedLoopForm.tsum_unsplitWord_eq_of_subgas` transfers the estimates from a trivial term.

## Implementation notes

The reference gas extended by zero to all groups has cluster weights `clusterNumber`.
Extending the Kotecký–Preiss bound to the extra groups lets the deviation family contain
carried groups. The same argument applies to the inactive groups of a labelled term.

## References

[WL] `eq:regrouped`, `eq:multilinear-split`, `eq:exact-factorisation`, `eq:interaction-ratio`,
`lem:reference-gas-term`.
-/

@[expose] public section

open Finset PiTensorProduct
open scoped TensorProduct Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

/-- Extend the Kotecký–Preiss estimate from any subtype containing the support of the
activities ([WL] `lem:reference-gas-term`, `eq:interaction-ratio`). Outside the subtype
one can take the total weighted mass as the bound on the incompatible sum. -/
theorem HardCoreGas.exists_kp_of_comap_subtype {Q : Type*} (H : HardCoreGas Q)
    (S : Set Q) (hS : ∀ q, q ∉ S → H.activity q = 0) {w r : S → ℝ}
    (hc : ∀ q : S, ‖H.activity q‖ ≤ w q) (hKP : (H.comap Subtype.val).KP w r)
    (hs : Summable fun q ↦ w q * Real.exp (r q)) :
    ∃ b : Q → ℝ, H.KP (fun q ↦ ‖H.activity q‖) b ∧
      Summable fun q ↦ ‖H.activity q‖ * Real.exp (b q) := by
  classical
  let m (q : S) := ‖H.activity q‖ * Real.exp (r q)
  let b (q : Q) := if h : q ∈ S then r ⟨q, h⟩ else ∑' p, m p
  let f (q : Q) := ‖H.activity q‖ * Real.exp (b q)
  have hf (q : S) : f q = m q := by simp [f, b, q.2, m]
  have hz (q : Q) (h : q ∉ S) : f q = 0 := by simp [f, hS q h]
  -- Off the support the choice of bound has no effect on the weighted activity.
  have hsum : Summable f := by
    refine (Subtype.val_injective (p := (· ∈ S))).summable_iff
      (fun q h ↦ hz q fun hq ↦ h ⟨⟨q, hq⟩, rfl⟩) |>.mp ?_
    refine hs.of_nonneg_of_le (fun _ ↦ by dsimp [f]; positivity) fun q ↦ ?_
    rw [Function.comp_apply, hf]
    exact mul_le_mul_of_nonneg_right (hc q) (Real.exp_pos _).le
  refine ⟨b, fun q ↦ ⟨hsum.subtype _, ?_⟩, hsum⟩
  change ∑' p : {p // H.Incompatible p q}, f p ≤ b q
  by_cases hq : q ∈ S
  · have hk := hKP.mono (fun p ↦ norm_nonneg (H.activity p)) hc
    rw [show b q = r ⟨q, hq⟩ from dite_eq_left hq]
    refine le_trans (le_of_eq ?_) (hk ⟨q, hq⟩).2
    change _ = ∑' p : {p : S // H.Incompatible p q}, m p
    simp_rw [← hf]
    rw [tsum_subtype_subtype S (fun p ↦ H.Incompatible p q) f]
    refine (_root_.tsum_subtype {p | H.Incompatible p q} f).trans (tsum_congr fun p ↦ ?_)
    by_cases hp : p ∈ S
    · simp [Set.indicator, hp]
    · simp [Set.indicator, hp, hz p hp]
  · refine (Summable.tsum_subtype_le f {p | H.Incompatible p q}
      (fun p ↦ by dsimp [f]; positivity) hsum).trans_eq ?_
    rw [show b q = ∑' p, m p from dite_eq_right hq]
    simp_rw [← hf]
    rw [_root_.tsum_subtype]
    exact tsum_congr fun p ↦ by
      by_cases hp : p ∈ S <;> simp [hp, hz]

namespace DressedLoopForm

variable {N : ℕ} {C : CubeSystem} {G : GaugeGroup N} {k : ℕ} {t : CoreTerm C G k}
  {κ : Type*} [DecidableEq κ] {γ : κ → List (Bond C.size)} {d : κ → ℕ}
  (F : DressedLoopForm t γ (d := d)) (π : ∀ c, UnitaryRep G (d c))

/-- The reference gas on all groups, as in `clusterNumber`. Carried groups have activity
zero in [WL] `eq:multilinear-split`. -/
def extendedReferenceGas : HardCoreGas (TermGroup C γ t.label.ord_le) :=
  F.incompatibilityGas.withActivity (F.madeGroups.indicator F.subtracted)

/-- Only groups made at this step can supply a scalar in [WL] `eq:multilinear-split`. -/
@[simp]
theorem extendedReferenceGas_activity_of_notMem (W : TermGroup C γ t.label.ord_le)
    (hW : W ∉ F.madeGroups) : F.extendedReferenceGas.activity W = 0 :=
  Set.indicator_of_notMem hW _

/-- Restriction to the made groups recovers the reference gas ([WL] `eq:interaction-ratio`). -/
@[simp]
theorem extendedReferenceGas_comap :
    F.extendedReferenceGas.comap Subtype.val = F.referenceGas := by
  ext1
  · rfl
  · funext W
    exact Set.indicator_of_mem W.2 _

/-- The insertion of [WL] `eq:regrouped` reconstructed from the two summands of
`eq:multilinear-split`. On carried groups the insertion is unchanged. -/
def unsplitInsertionAt (a : ℂ) (hG : G.LieInput) (x : t.Field)
    (W : TermGroup C γ t.label.ord_le) :
    ⨂[ℂ] I : W.2.intervals, Matrix (Fin (d I.1.1)) (Fin (d I.1.1)) ℂ :=
  F.madeGroups.indicator F.subtracted W • transportTensor ℂ (t.loopTransport π x) W.2.intervals
    + F.insertionAt a hG x W

/-- The majorant of the unsplit insertion in [WL] `eq:exact-factorisation`. -/
theorem norm_unsplitInsertionAt_le (a : ℂ) (hG : G.LieInput) (x : t.Field)
    (W : TermGroup C γ t.label.ord_le) :
    ‖F.unsplitInsertionAt π a hG x W‖ ≤
      ‖F.extendedReferenceGas.activity W‖ + ‖F.insertionAt a hG x W‖ := by
  refine (norm_add_le _ _).trans (add_le_add_left ?_ _)
  rw [norm_smul]
  exact mul_le_of_le_one_right (norm_nonneg _)
    (norm_transportTensor_le_one ℂ (t.norm_prod_map_loopTransport_le_one π x) _)

variable [Fintype κ]

open scoped Classical in
/-- The word before [WL] `eq:multilinear-split`, zero off the families. -/
def unsplitWord (a : ℂ) (hG : G.LieInput) (x : t.Field)
    (B : Finset (TermGroup C γ t.label.ord_le)) : ℂ :=
  if h : F.IsFamily B then
    h.isArcFamily.word (fun _ ↦ ntrL) (t.loopTransport π x)
      fun W ↦ F.unsplitInsertionAt π a hG x W
  else 0

/-- [WL] `eq:multilinear-split` on a family. The empty subfamily carries the leading word. -/
theorem unsplitWord_eq_sum_powerset [DecidableEq (TermGroup C γ t.label.ord_le)]
    (a : ℂ) (hG : G.LieInput) (x : t.Field) {B : Finset (TermGroup C γ t.label.ord_le)}
    (h : F.IsFamily B) :
    F.unsplitWord π a hG x B = ∑ D ∈ B.powerset,
      (∏ W ∈ B \ D, F.extendedReferenceGas.activity W) * F.familyWord π a hG x D := by
  rw [unsplitWord, dite_eq_left h, ← sum_coe_sort]
  refine (h.isArcFamily.word_smul_transportTensor_add (fun _ ↦ ntrL)
    (fun _ ↦ ntr_mul_comm) (t.loopTransport π x) F.extendedReferenceGas.activity
    (F.insertionAt a hG x)).trans ?_
  refine sum_congr rfl fun D _ ↦ ?_
  rw [familyWord, dite_eq_left (h.mono (mem_powerset.mp D.2))]
  rfl

omit [Fintype κ] in
/-- The product majorant of [WL] `eq:exact-factorisation` applies to both words. -/
private theorem summable_norm_of_le_family_prod
    {f : Finset (TermGroup C γ t.label.ord_le) → ℂ} {y : TermGroup C γ t.label.ord_le → ℝ}
    (hy : Summable fun W : F.groups ↦ y W) (h₀ : ∀ W, 0 ≤ y W)
    (hf : ∀ B, F.IsFamily B → ‖f B‖ ≤ ∏ W ∈ B, y W)
    (hz : ∀ B, ¬F.IsFamily B → f B = 0) : Summable fun B ↦ ‖f B‖ := by
  have hpos := fun W ↦ Set.indicator_nonneg (s := F.groups) (fun W _ ↦ h₀ W) W
  refine (summable_finsetProd_of_summable_nonneg hpos
    (summable_subtype_iff_indicator.mp hy)).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun B ↦ ?_
  by_cases h : F.IsFamily B
  · exact (hf B h).trans_eq (prod_congr rfl fun W hW ↦ (Set.indicator_of_mem (h.1 hW) y).symm)
  · rw [hz B h, norm_zero]
    exact prod_nonneg fun W _ ↦ hpos W

/-- Absolute convergence of the deviation words in [WL] `eq:exact-factorisation` from
summable insertion norms, assumed here (expected from `eq:size-bound`). -/
theorem summable_norm_familyWord (a : ℂ) (hG : G.LieInput) (x : t.Field)
    (hy : Summable fun W : F.groups ↦ ‖F.insertionAt a hG x W‖) :
    Summable fun B ↦ ‖F.familyWord π a hG x B‖ := by
  refine F.summable_norm_of_le_family_prod (y := fun W ↦ ‖F.insertionAt a hG x W‖)
    hy (fun _ ↦ norm_nonneg _) ?_ ?_
  · intro B h
    rw [familyWord, dite_eq_left h]
    exact F.norm_word_le a hG x h
  · intro B h
    rw [familyWord, dite_eq_right h]

/-- Absolute convergence before the split in [WL] `eq:exact-factorisation` from summable
activity and insertion norms, assumed here (expected from `eq:size-bound`). -/
theorem summable_norm_unsplitWord (a : ℂ) (hG : G.LieInput) (x : t.Field)
    (hc : Summable fun W ↦ ‖F.referenceGas.activity W‖)
    (hy : Summable fun W : F.groups ↦ ‖F.insertionAt a hG x W‖) :
    Summable fun B ↦ ‖F.unsplitWord π a hG x B‖ := by
  have hs : Summable fun W ↦ ‖F.extendedReferenceGas.activity W‖ :=
    summable_norm_indicator_iff_subtype.mpr hc
  refine F.summable_norm_of_le_family_prod (y := fun W ↦
    ‖F.extendedReferenceGas.activity W‖ + ‖F.insertionAt a hG x W‖)
    ((hs.subtype _).add hy) (fun _ ↦ by positivity) ?_ ?_
  · intro B h
    rw [unsplitWord, dite_eq_left h, ← prod_coe_sort B]
    refine (h.isArcFamily.norm_word_apply_le_of_norm_le_one (fun _ ↦ norm_ntrL_le_one)
      (fun c _ ↦ t.norm_prod_map_loopTransport_le_one π x c _) _).trans ?_
    exact prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun W _ ↦ F.norm_unsplitInsertionAt_le π a hG x W
  · intro B h
    rw [unsplitWord, dite_eq_right h]

/-- In the hard-core sum for [WL] `eq:exact-factorisation`, any group outside the form
kills either the deviation word or the product of activities. -/
private theorem unsplitWord_eq_indicator [DecidableEq (TermGroup C γ t.label.ord_le)]
    (a : ℂ) (hG : G.LieInput) (x : t.Field) (B : Finset (TermGroup C γ t.label.ord_le)) :
    F.unsplitWord π a hG x B = {B | Cluster.Compat F.extendedReferenceGas.Incompatible B}.indicator
      (fun B ↦ ∑ D ∈ B.powerset,
        (∏ W ∈ B \ D, F.extendedReferenceGas.activity W) • F.familyWord π a hG x D) B := by
  by_cases h : F.IsFamily B
  · rw [Set.indicator_of_mem (by exact h.2.compat), F.unsplitWord_eq_sum_powerset π a hG x h]
    rfl
  rw [unsplitWord, dite_eq_right h]
  symm
  refine Set.indicator_apply_eq_zero.mpr fun hB ↦ sum_eq_zero fun D _ ↦ ?_
  by_cases hD : F.IsFamily D
  · have hout : ¬(B : Set _) ⊆ F.groups := by
      intro hsub
      refine h ⟨hsub, fun W hW V hV hne ↦ ?_⟩
      have hinc := Cluster.compat_iff_pairwise.mp hB hW hV hne
      exact ⟨hinc, of_not_not fun hn ↦ hinc (F.incompatible_of_not_disjoint W V hn)⟩
    obtain ⟨W, hW, hw⟩ := Set.not_subset.mp hout
    have hmem : W ∈ B \ D := mem_sdiff.mpr ⟨hW, fun hd ↦ hw (hD.1 hd)⟩
    have hz : F.extendedReferenceGas.activity W = 0 :=
      F.extendedReferenceGas_activity_of_notMem W (fun hm ↦ hw (F.madeGroups_subset hm))
    rw [prod_eq_zero hmem hz, zero_smul]
  · rw [familyWord, dite_eq_right hD, smul_zero]

/-- The total absolute cluster mass bounds the exponent uniformly in the family
([WL] `eq:interaction-ratio`). -/
private theorem summable_familyTerm_of_clusterNumber (a : ℂ) (hG : G.LieInput) (x : t.Field)
    (hφ : Summable fun Γ ↦ ‖F.clusterNumber Γ‖)
    (hy : Summable fun B ↦ ‖F.familyWord π a hG x B‖) :
    Summable (F.familyTerm π a hG x) := by
  refine (hy.mul_left (Real.exp (∑' Γ, ‖F.clusterNumber Γ‖))).of_norm_bounded fun B ↦ ?_
  rw [familyTerm_eq_interaction_mul, norm_mul]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  rw [interaction_eq_exp_tsum_oldClusters]
  refine (Complex.norm_exp_le_exp_norm _).trans (Real.exp_le_exp.mpr ?_)
  rw [norm_neg]
  exact (norm_tsum_le_tsum_norm (hφ.subtype _)).trans
    (Summable.tsum_subtype_le _ _ (fun _ ↦ norm_nonneg _) hφ)

omit [Fintype κ] in
/-- Extend the estimates to the gas used in [WL] `eq:exact-factorisation`. -/
private theorem exists_kp_extendedReferenceGas
    {w r : F.madeGroups → ℝ} (hc : ∀ W, ‖F.referenceGas.activity W‖ ≤ w W)
    (hKP : F.referenceGas.KP w r) (hs : Summable fun W ↦ w W * Real.exp (r W)) :
    ∃ b, F.extendedReferenceGas.KP (fun W ↦ ‖F.extendedReferenceGas.activity W‖) b ∧
      Summable fun W ↦ ‖F.extendedReferenceGas.activity W‖ * Real.exp (b W) := by
  have hc' (W : F.madeGroups) : ‖F.extendedReferenceGas.activity W‖ ≤ w W := by
    change ‖(F.extendedReferenceGas.comap Subtype.val).activity W‖ ≤ w W
    rw [extendedReferenceGas_comap]
    exact hc W
  exact F.extendedReferenceGas.exists_kp_of_comap_subtype F.madeGroups
    F.extendedReferenceGas_activity_of_notMem hc' (by rwa [extendedReferenceGas_comap]) hs

omit [Fintype κ] in
/-- [WL] `eq:interaction-ratio` in multiplicative form, including families with carried
groups. The Kotecký–Preiss estimate and weighted summability are assumed here (expected
from `lem:root-bound`). -/
theorem partitionFunction_compatibleWith_eq_mul_interaction
    {w r : F.madeGroups → ℝ} (hc : ∀ W, ‖F.referenceGas.activity W‖ ≤ w W)
    (hKP : F.referenceGas.KP w r) (hs : Summable fun W ↦ w W * Real.exp (r W))
    (D : Finset (TermGroup C γ t.label.ord_le)) :
    (F.extendedReferenceGas.compatibleWith D).partitionFunction =
      F.referenceGas.partitionFunction * F.interaction D := by
  obtain ⟨b, hk, hb⟩ := F.exists_kp_extendedReferenceGas hc hKP hs
  rw [F.extendedReferenceGas.partitionFunction_compatibleWith_eq_mul_exp
    (fun _ ↦ le_rfl) hk hb,
    ← F.extendedReferenceGas.partitionFunction_comap_subtype_of_activity_eq_zero
      (· ∈ F.madeGroups) F.extendedReferenceGas_activity_of_notMem, extendedReferenceGas_comap]
  rfl

/-- [WL] `eq:exact-factorisation` for any labelled term. The Kotecký–Preiss estimate and
weighted summability on the made groups are assumed here (expected from `lem:root-bound`),
as is absolute convergence of the deviation words (expected from `eq:size-bound`). -/
theorem tsum_unsplitWord_eq (a : ℂ) (hG : G.LieInput) (x : t.Field)
    {w r : F.madeGroups → ℝ} (hc : ∀ W, ‖F.referenceGas.activity W‖ ≤ w W)
    (hKP : F.referenceGas.KP w r) (hs : Summable fun W ↦ w W * Real.exp (r W))
    (hy : Summable fun B ↦ ‖F.familyWord π a hG x B‖) :
    ∑' B, F.unsplitWord π a hG x B =
      F.referenceGas.partitionFunction * (t.leadingWord π γ x + F.familySum π a hG x) := by
  classical
  obtain ⟨b, hk, hb⟩ := F.exists_kp_extendedReferenceGas hc hKP hs
  have hact : Summable fun W ↦ ‖F.extendedReferenceGas.activity W‖ :=
    hb.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun W ↦
      le_mul_of_one_le_right (norm_nonneg _) (Real.one_le_exp (hk.nonneg (fun _ ↦ norm_nonneg _) W))
  -- Summability allows the empty family to be taken out of the sum.
  have hφ := F.extendedReferenceGas.summable_norm_clusterWeight (fun _ ↦ le_rfl) hk hb
  rw [F.leadingWord_add_familySum_eq_tsum a hG x
    (F.summable_familyTerm_of_clusterNumber π a hG x hφ hy), ← tsum_mul_left,
    tsum_congr (F.unsplitWord_eq_indicator π a hG x),
    F.extendedReferenceGas.tsum_compat_sum_powerset _ hact (hy.indicator _)]
  refine tsum_congr fun D ↦ ?_
  rw [familyTerm_eq_interaction_mul]
  by_cases h : Cluster.Compat F.extendedReferenceGas.Incompatible D
  · rw [Set.indicator_of_mem (by exact h), smul_eq_mul,
      F.partitionFunction_compatibleWith_eq_mul_interaction hc hKP hs, mul_assoc]
  · have hn : ¬F.IsFamily D := fun hD ↦ h hD.2.compat
    rw [Set.indicator_of_notMem (by exact h), familyWord, dite_eq_right hn, mul_zero, mul_zero]

variable {Λ : ℝ} {c : DressedLoopConstants Λ} {b : DressedLoopBounds}

/-- [WL] `eq:exact-factorisation` via the trivial term. The inclusion preserving activities
and incompatibility on a set containing all active groups is assumed here (expected from
`lem:reference-gas-term`), as are the smallness condition of `lem:root-bound` and summable
insertion norms on the given term (expected from `eq:size-bound`). -/
theorem tsum_unsplitWord_eq_of_subgas (a : ℂ) (hG : G.LieInput) (x : t.Field)
    {t₀ : CoreTerm C G k} {F₀ : DressedLoopForm t₀ γ (d := d)}
    (h₀ : F₀.IsDressed π c b a hG) (hZ : t₀.label.NoLargeFields)
    (hρ : 5184 * unitConstant Λ * Real.exp (1 / 60) * b.productionBound ≤ c.ν)
    (S : Set F.madeGroups) (hS : ∀ W, W ∉ S → F.referenceGas.activity W = 0)
    (i : S ↪ F₀.madeGroups) (hi : F.referenceGas.comap Subtype.val = F₀.referenceGas.comap i)
    (hy : Summable fun W : F.groups ↦ ‖F.insertionAt a hG x W‖) :
    ∑' B, F.unsplitWord π a hG x B =
      F.referenceGas.partitionFunction * (t.leadingWord π γ x + F.familySum π a hG x) := by
  have hk := (h₀.kp_referenceGas hZ hρ).comap (fun _ ↦ by positivity) i.injective
  rw [← hi] at hk
  have he (W : S) : F.referenceGas.activity W = F₀.subtracted (i W) :=
    congrArg (fun H ↦ HardCoreGas.activity H W) hi
  have hs := (h₀.summable_subtracted_mul_exp hZ).comp_injective i.injective
  have hc (W : S) : ‖F.referenceGas.activity W‖ ≤
      ‖F₀.subtracted (i W)‖ * Real.exp (1 / 60 + c.ν / 32 * (i W).1.2.size) := by
    rw [he]
    have := c.ν_pos
    have := (i W).1.2.size_pos
    exact le_mul_of_one_le_right (norm_nonneg _) (Real.one_le_exp (by positivity))
  obtain ⟨r, hkr, hsr⟩ := F.referenceGas.exists_kp_of_comap_subtype S hS hc hk
    (hs.congr fun W ↦ by
      dsimp only [Function.comp_apply]
      rw [Real.exp_add, mul_comm (Real.exp _), mul_assoc])
  exact F.tsum_unsplitWord_eq π a hG x (fun _ ↦ le_rfl) hkr hsr
    (F.summable_norm_familyWord π a hG x hy)

variable {F π} in
/-- [WL] `eq:exact-factorisation` on the support of a term without large fields.
The smallness condition for `lem:root-bound` is assumed here. -/
theorem IsDressed.tsum_unsplitWord_eq_of_noLargeFields {a : ℂ} {hG : G.LieInput}
    (h : F.IsDressed π c b a hG) (hZ : t.label.NoLargeFields)
    (hρ : 5184 * unitConstant Λ * Real.exp (1 / 60) * b.productionBound ≤ c.ν)
    {x : t.Field} (hx : t.integrand x ≠ 0) :
    ∑' B, F.unsplitWord π a hG x B =
      F.referenceGas.partitionFunction * (t.leadingWord π γ x + F.familySum π a hG x) := by
  refine F.tsum_unsplitWord_eq_of_subgas π a hG x h hZ hρ Set.univ
    (fun W hW ↦ (hW (Set.mem_univ W)).elim) ⟨Subtype.val, Subtype.val_injective⟩ rfl ?_
  have hs := (h.summable_and_tsum_groups_le_of_noLargeFields hZ hx).1
  exact (summable_subtype_iff_indicator.mpr hs).of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    fun W ↦ le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_exp (h.θ_nonneg W W.2))

end DressedLoopForm

end CoreLean.WilsonLoop
