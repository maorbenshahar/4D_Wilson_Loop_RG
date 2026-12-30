module

public import CoreLean.WilsonLoop.Core.StepRelativeCosts
public import CoreLean.WilsonLoop.Proof.ConstructionGenealogy
public import CoreLean.WilsonLoop.Proof.HistoryWeight

/-!
# The difference of the constants in the common normalisation

The normalisation in the proof of [WL] `prop:large-field-weight` compares the real constants
of two terms using the numbers `Ẽ` of Core `def:local-density`.

## Main definitions

* `CoreTerm.signedNumbersSum` sums the differences in Core `def:relative-factor` over the
  slots meeting the large-field region of their order.
* `Label.regularTrivialValue` and `TermAction.rTrivialValue` split the correction `Ẽ - E`
  into the values of the two regular families and of the uncollected 𝐑-terms.

## Main statements

* `CoreTerm.abs_sum_le_sum_numbersCost` bounds the signed sum by the costs of the final
  components. Their sets of slots can overlap.
* `StepFrame.Run.abs_const_sub_le_historyVolume` gives [WL] `eq:constant-difference` on
  the last density, conditional on the identification of the local numbers and the estimates
  of the values at the trivial pair.

## Implementation notes

The regular estimate is per order. Collection at a later order can affect which 𝐑-domains
survive, so the estimate for these domains is on the total difference. Both estimates use
the label volume, which is at most the volume by descent through the second class.

## References

* [WL] `prop:large-field-weight`, `eq:constant-difference`, `eq:history-quantities`.
* Core `def:relative-factor`, `def:local-density`, `lem:numbers-form`, `def:collection`.
-/

@[expose] public section

noncomputable section

open Finset

namespace CoreLean.WilsonLoop

variable {N : ℕ} {C : CubeSystem} {G : GaugeGroup N} {n : ℕ}

namespace CoreTerm

variable [CompactSpace G.carrier] [NeZero N] (t : CoreTerm C G n)
  (c : DensityConstants C G) (g : ℕ → ℝ) (op : ℕ → ROperationParams) (γr : ℝ)

open Classical in
/-- The signed sum for [WL] `eq:constant-difference`. Use the step number at the full torus
as the reference in every slot, with exactly the conventions of Core `def:relative-factor`. -/
def signedNumbersSum : ℝ :=
  ∑ j : Fin n, ∑ q : (C.s (j + 1) (t.label.succ_le_k j)).Idx with
      ¬ Disjoint ((C.s (j + 1) (t.label.succ_le_k j)).unionSites (Cubes.enlarge {q}))
        (t.label.Z (j + 1)),
    (t.constantAt c g op γr j q - stepNumber c g γr (t.label.succ_le_k j) q univ univ)

/-- **The costs of the final components cover the signed sum** ([WL] `eq:constant-difference`).
A site of the meeting belongs to a final component by monotonicity of the regions. More
than one component can pay for the same slot. -/
theorem abs_sum_le_sum_numbersCost :
    |t.signedNumbersSum c g op γr| ≤
      ∑ X : t.label.largeComponents,
        t.numbersCost c g op γr ((C.pi n t.label.ord_le).unionSites X.val) := by
  classical
  unfold signedNumbersSum numbersCost
  rw [sum_comm]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ ↦ ?_)
  refine (abs_sum_le_sum_abs _ _).trans
    (sum_le_sum_sum_of_cover (fun _ ↦ abs_nonneg _) fun q hq ↦ ?_)
  obtain ⟨x, hx, hxZ⟩ := not_disjoint_iff.1 (mem_filter.1 hq).2
  have hxFinal := t.label.Z_mono j.isLt hxZ
  refine ⟨⟨t.label.compAt x, Label.compAt_mem_largeComponents hxFinal⟩, mem_univ _,
    mem_filter.2 ⟨mem_univ _, not_disjoint_iff.2 ⟨x, hx, ?_⟩⟩⟩
  exact mem_inter.2 ⟨hxZ, Label.mem_unionSites_compAt hxFinal⟩

end CoreTerm

namespace Label

variable (ℓ : Label C n)

/-- The volume of [WL] `eq:history-quantities` read from the label, indexed as in
Core `def:local-density`. Order zero contributes nothing. -/
theorem historyVolume_eq_sum_fin (X : Finset (Site C.size)) :
    ℓ.historyVolume X =
      ∑ j : Fin n, C.L ^ 4 * C.pointCount (j + 1) (ℓ.Z (j + 1) ∩ X) := by
  rw [historyVolume, sum_range_succ', ℓ.Z_zero, empty_inter, Scales.pointCount_empty,
    mul_zero, add_zero, Fin.sum_univ_eq_sum_range
      (fun j ↦ C.L ^ 4 * C.pointCount (j + 1) (ℓ.Z (j + 1) ∩ X))]

/-- Summing an estimate per order in [WL] `eq:constant-difference` costs at most the
corresponding multiple of the total label volume. -/
theorem norm_sum_le_mul_historyVolume {E : Type*} [SeminormedAddCommGroup E] {f : Fin n → E}
    {b : ℝ} (hf : ∀ j : Fin n,
      ‖f j‖ ≤ b * (C.L : ℝ) ^ 4 * C.pointCount (j + 1) (ℓ.Z (j + 1))) :
    ‖∑ j, f j‖ ≤ b * ℓ.historyVolume univ := by
  rw [historyVolume_eq_sum_fin, Nat.cast_sum, mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun j _ ↦ ?_)
  rw [inter_univ, Nat.cast_mul, Nat.cast_pow, ← mul_assoc]
  exact hf j

/-- The two regular families at the trivial pair at order `j + 1`, evaluated on `Λ` and
summed over its inner region (Core `def:local-density`, [WL] `eq:constant-difference`). -/
def regularTrivialValue (D : DensityCouplings N C) (a : ℂ) (hG : G.LieInput) (j : Fin n) : ℂ :=
  ∑ z ∈ (C.cells (j + 1) (ℓ.succ_le_k j)).pointsIn (ℓ.innerΛ (j + 1) (ℓ.succ_le_k j)),
    ((D.E (j + 1) (ℓ.succ_le_k j)).sumIn a hG (ℓ.Λ (j + 1)) 1 z +
      (D.Ec (j + 1) (ℓ.succ_le_k j)).sumIn a hG (ℓ.Λ (j + 1)) 1 z)

end Label

namespace TermAction

variable {P P₀ : Type*} (T : TermAction N C P) (D : DensityCouplings N C) (ℓ : Label C n)
  (a : ℂ) (hG : G.LieInput)

/-- The 𝐑-terms at the trivial pair, summed over the domains in the inner region which
have escaped collection (Core `def:local-density`, `def:collection`). -/
def rTrivialValue : ℂ :=
  ∑ j : Fin n, ∑ X ∈ T.rDomains ℓ j,
    T.R (j + 1) (ℓ.succ_le_k j) X (PairOn.ofCurrent a hG _ 1)

/-- The two contributions to `Ẽ - E` in Core `def:local-density`. -/
theorem tildeConst_sub_const :
    T.tildeConst D ℓ a hG - T.const =
      (∑ j, ℓ.regularTrivialValue D a hG j) + T.rTrivialValue ℓ a hG := by
  rw [tildeConst, add_assoc, add_sub_cancel_left]
  rfl

variable (T₀ : TermAction N C P₀) (ℓ₀ : Label C n)

/-- **The change in the values at the trivial pair** ([WL] `eq:constant-difference`).
The 𝐑 estimate can charge a change due to collection to the volume at the collection order. -/
theorem norm_tildeConst_sub_const_sub_le {Creg Cr : ℝ}
    (hreg : ∀ j : Fin n,
      ‖ℓ.regularTrivialValue D a hG j - ℓ₀.regularTrivialValue D a hG j‖ ≤
        Creg * (C.L : ℝ) ^ 4 * C.pointCount (j + 1) (ℓ.Z (j + 1)))
    (hr : ‖T.rTrivialValue ℓ a hG - T₀.rTrivialValue ℓ₀ a hG‖ ≤ Cr * ℓ.historyVolume univ) :
    ‖(T.tildeConst D ℓ a hG - T.const) - (T₀.tildeConst D ℓ₀ a hG - T₀.const)‖ ≤
      (Creg + Cr) * ℓ.historyVolume univ := by
  rw [tildeConst_sub_const, tildeConst_sub_const, add_sub_add_comm, ← sum_sub_distrib, add_mul]
  exact (norm_add_le _ _).trans (add_le_add (ℓ.norm_sum_le_mul_historyVolume hreg) hr)

/-- **Removing the values at the trivial pair** ([WL] `eq:constant-difference`).
Only the real part of the difference of the local numbers is needed. -/
theorem abs_const_sub_le :
    |T₀.const - T.const| ≤ |(T.tildeConst D ℓ a hG - T₀.tildeConst D ℓ₀ a hG).re| +
      ‖(T.tildeConst D ℓ a hG - T.const) - (T₀.tildeConst D ℓ₀ a hG - T₀.const)‖ := by
  have he : T.const - T₀.const = (T.tildeConst D ℓ a hG - T₀.tildeConst D ℓ₀ a hG).re -
      ((T.tildeConst D ℓ a hG - T.const) - (T₀.tildeConst D ℓ₀ a hG - T₀.const)).re := by
    rw [sub_sub_sub_comm, ← Complex.sub_re, sub_sub_cancel, Complex.sub_re,
      Complex.ofReal_re, Complex.ofReal_re]
  rw [abs_sub_comm, he]
  exact (abs_sub _ _).trans (add_le_add le_rfl (Complex.abs_re_le_norm _))

end TermAction

namespace StepFrame.Run

variable [NeZero N] [CompactSpace G.carrier] {Φ : StepFrame C G}
  {op : ℕ → ROperationParams} {hL : 28 ≤ C.L} {s₀ : LumpedNumbers} {K : StepConsts G} {hn : n ≤ C.k}
  (𝓡 : Φ.Run op hL s₀ K n hn)

/-- The total volume read from the label is covered by the component histories of the
last density, continuing through the second class ([WL] `eq:history-quantities`). -/
theorem historyVolume_univ_le_sum_historyVolume (i : 𝓡.last.density.Index) :
    (𝓡.last.density.term i).label.historyVolume univ ≤
      ∑ X : (𝓡.last.density.term i).label.largeComponents, 𝓡.historyVolume i X.val := by
  let ℓ := (𝓡.last.density.term i).label
  rw [← ℓ.historyVolume_Z, ← ℓ.sum_historyVolume_largeComponents,
    ← sum_coe_sort ℓ.largeComponents (fun X ↦ ℓ.historyVolume ((C.pi n hn).unionSites X))]
  exact sum_le_sum fun X _ ↦ 𝓡.historyVolume_label_le_historyVolume i X.property

/-- **The difference of the constants** ([WL] `eq:constant-difference`), with
`C_V = Creg + Cr`. In the application `i₀` is the trivial index and `i` has large fields.
It suffices that the indicated identity and estimates hold for the two terms.

The identity uses the actual numbers of Core `def:relative-factor`. The existential
numbers in `Density.HistoryIndexing.SatisfiesL` still need to be identified with these
numbers (Core `lem:numbers-form`). -/
theorem abs_const_sub_le_historyVolume (i₀ i : 𝓡.last.density.Index)
    {Creg Cr : ℝ} (hCreg : 0 ≤ Creg) (hCr : 0 ≤ Cr)
    (hslots : ((𝓡.last.density.term i).action.tildeConst 𝓡.last.density.couplings
        (𝓡.last.density.term i).label (C.spacing 0) Φ.c.hG -
      (𝓡.last.density.term i₀).action.tildeConst 𝓡.last.density.couplings
        (𝓡.last.density.term i₀).label (C.spacing 0) Φ.c.hG).re =
      (𝓡.last.density.term i).signedNumbersSum Φ.c Φ.s.g op K.𝔫.F.γr)
    (hreg : ∀ j : Fin n,
      ‖(𝓡.last.density.term i).label.regularTrivialValue 𝓡.last.density.couplings
          (C.spacing 0) Φ.c.hG j -
        (𝓡.last.density.term i₀).label.regularTrivialValue 𝓡.last.density.couplings
          (C.spacing 0) Φ.c.hG j‖ ≤
        Creg * (C.L : ℝ) ^ 4 * C.pointCount (j + 1) ((𝓡.last.density.term i).label.Z (j + 1)))
    (hr : ‖(𝓡.last.density.term i).action.rTrivialValue (𝓡.last.density.term i).label
          (C.spacing 0) Φ.c.hG -
        (𝓡.last.density.term i₀).action.rTrivialValue (𝓡.last.density.term i₀).label
          (C.spacing 0) Φ.c.hG‖ ≤
        Cr * (𝓡.last.density.term i).label.historyVolume univ) :
    |(𝓡.last.density.term i₀).action.const - (𝓡.last.density.term i).action.const| ≤
      ∑ X : (𝓡.last.density.term i).label.largeComponents,
        ((𝓡.last.density.term i).numbersCost Φ.c Φ.s.g op K.𝔫.F.γr
          ((C.pi n hn).unionSites X.val) + (Creg + Cr) * (𝓡.historyVolume i X.val : ℝ)) := by
  let t := 𝓡.last.density.term i
  let t₀ := 𝓡.last.density.term i₀
  refine (t.action.abs_const_sub_le 𝓡.last.density.couplings t.label (C.spacing 0)
    Φ.c.hG t₀.action t₀.label).trans ?_
  rw [hslots, sum_add_distrib, ← mul_sum, ← Nat.cast_sum]
  refine add_le_add (t.abs_sum_le_sum_numbersCost Φ.c Φ.s.g op K.𝔫.F.γr) ?_
  refine (t.action.norm_tildeConst_sub_const_sub_le 𝓡.last.density.couplings t.label
    (C.spacing 0) Φ.c.hG t₀.action t₀.label hreg hr).trans ?_
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.2 (𝓡.historyVolume_univ_le_sum_historyVolume i))
    (add_nonneg hCreg hCr)

end StepFrame.Run

end CoreLean.WilsonLoop
