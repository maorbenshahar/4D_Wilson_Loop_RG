module

public import CoreLean.WilsonLoop.Core.FullSeqLayers

/-!
# The constraint field of a step on the full sequence

## Main definitions

* `IsFull.localisationRows` places a form on the bonds of the step on the single layer of the
  old sequence, in the units of Core `prop:parameter-field`. The map is complex linear on the
  whole space of matrices used by `WilsonLoop.LocalisationField`.

## Main statements

* `IsFull.localisationRows_apply` and `IsFull.ac_mul_norm_localisationRows_le` give the formula
  on Lie-valued inputs and the bound on arbitrary inputs.

## Implementation notes

The projection is the identity on the complex Lie algebra. On the ambient matrix ball its
operator norm costs at most `√N` (Core `lem:norms`), independently of the sequence and region.

## References

* [WL] `sec:localisation-expansion` (b), (c).
* Core `eq:layers`, `lem:norms`, `prop:parameter-field`, `lem:step-field`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.Lattices.SeqDom.IsFull

open SequenceAverages SequenceIndex MultiscaleAverages

variable {T : SeqDom} {n : ℕ} (h : T.IsFull n)

variable {N l : ℕ} [NeZero l] {G : GaugeGroup N} (hG : G.LieInput)
  (hl : nn (hS T) T.mT T.k n = l) (E : Finset (Fin 4 × Site l))

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- The constraint field `𝔟` of [WL] `sec:localisation-expansion` for the set of step bonds `E`,
extended to arbitrary matrices by the complex Lie projection (Core `lem:norms`). -/
def localisationRows : Form1 N l →L[ℂ] (LBond T → Mat) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun B c ↦
        let b := h.lbondEquiv c
        if (b.1, b.2.cast hl) ∈ E then
          (c.ac : ℂ)⁻¹ • piProj hG (B b.1 (b.2.cast hl))
        else 0
      map_add' := by
        intro B B'
        funext c
        simp only [Pi.add_apply, proj_add, smul_add]
        split <;> simp
      map_smul' := by
        intro z B
        funext c
        simp only [Pi.smul_apply, RingHom.id_apply, proj_smul]
        split <;> simp [smul_comm z] }

/-- The row on a layer bond is the projected input in units of `a_c⁻¹` on the selected
bonds and zero off them ([WL] `sec:localisation-expansion`). -/
theorem localisationRows_eq (B : Form1 N l) (c : LBond T) :
    h.localisationRows hG hl E B c =
      if ((h.lbondEquiv c).1, (h.lbondEquiv c).2.cast hl) ∈ E then
        (c.ac : ℂ)⁻¹ • piProj hG (B (h.lbondEquiv c).1 ((h.lbondEquiv c).2.cast hl))
      else 0 := rfl

/-- On `𝔤^c`, the row is precisely `a_n⁻¹B'(b)` on `E` and zero elsewhere
([WL] `sec:localisation-expansion`). -/
theorem localisationRows_apply [NeZero N] (B : Form1 N l) (hB : ∀ μ x, B μ x ∈ G.lieC)
    (c : LBond T) :
    h.localisationRows hG hl E B c =
      if ((h.lbondEquiv c).1, (h.lbondEquiv c).2.cast hl) ∈ E then
        (sp T.L T.k n : ℂ)⁻¹ • B (h.lbondEquiv c).1 ((h.lbondEquiv c).2.cast hl)
      else 0 := by
  rw [h.localisationRows_eq, h.ac_eq, RelativeAverage.piProj_self hG (hB _ _)]

/-- Every row belongs to `𝔤^c` as required in Core `prop:parameter-field`(iii). -/
theorem localisationRows_mem (B : Form1 N l) (c : LBond T) :
    h.localisationRows hG hl E B c ∈ G.lieC := by
  rw [h.localisationRows_eq]
  split
  · exact (G.lieCSubmodule hG).smul_mem _ (proj_mem hG _)
  · exact (G.lieCSubmodule hG).zero_mem

/-- The weight of a row cancels the change of units (Core `lem:step-field`(i)).
Only the extension to the ambient matrices costs `√N`. -/
theorem ac_mul_norm_localisationRows_le [NeZero N] (B : Form1 N l) (c : LBond T) :
    c.ac * ‖h.localisationRows hG hl E B c‖ ≤ Real.sqrt N * ‖B‖ := by
  rw [h.localisationRows_eq]
  split
  · rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos c.ac_pos,
      ← mul_assoc, mul_inv_cancel₀ c.ac_pos.ne', one_mul]
    exact (opNorm_proj_le hG _).trans (mul_le_mul_of_nonneg_left
      ((norm_le_pi_norm _ _).trans (norm_le_pi_norm _ _)) (Real.sqrt_nonneg _))
  · rw [norm_zero, mul_zero]
    positivity

end CoreLean.Lattices.SeqDom.IsFull
