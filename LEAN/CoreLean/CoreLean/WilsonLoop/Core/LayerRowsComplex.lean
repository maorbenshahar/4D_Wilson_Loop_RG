module

public import CoreLean.WilsonLoop.Core.LayerRowsTranslation
public import CoreLean.WilsonLoop.Core.PolarisationDictionary

/-!
# Complex fields on a set of bonds as rows

The background theorem of upstream takes its data on all the bonds of the layers of a sequence
(`LBond D.toSeqDom → M_N(ℂ)`), on a polydisc of `𝔤^c`.  A field which moves only some bonds of one
lattice `T^{(j)}`, as the field `B` on the bonds `𝖡` of Core `prop:box-denominator`, enters it
through a complex linear map from the functions `𝖡 → 𝔤^c`.  `DomainSeq.layerRows` is the map on the
fields of `𝔤` on all the bonds of `T^{(j)}`.

## Main definitions

* `CoreLean.WilsonLoop.DomainSeq.lieCRows`: the rows of a field on a finite set of bonds with
  values in `𝔤^c`, zero at the other bonds of the layers.

## Main statements

* `CoreLean.WilsonLoop.DomainSeq.lieCRows_toLieC`: at a field with values in `𝔤` these are the rows
  of its extension by zero.
* `CoreLean.WilsonLoop.DomainSeq.lieCRows_toLBond`, `lieCRows_single_of_ne`: a field at one bond
  has its value as the row there, and no other row.

## References

* Core, `thm:background-field`, `prop:box-denominator` ("The exponent").
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop.DomainSeq

open Lattices SequenceIndex _root_.CoreLean.GaugeGroup

variable {N : ℕ} {G : GaugeGroup N} {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R]
  (D : DomainSeq S e he R) (hG : G.LieInput) (j : ℕ) (s : Finset (Fin 4 × Site (S.cellNum j)))

/-- **A field with values in `𝔤^c` on a finite set `s` of bonds of `T^{(j)}` as upstream's rows**:
the row at a bond of `s` in the layer `Γ_j` is the value of the field, and the other rows are zero.
A continuous complex linear map. -/
def lieCRows :
    (↥s → G.lieCSubmodule hG) →L[ℂ] (LBond D.toSeqDom → Matrix (Fin N) (Fin N) ℂ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A c ↦
        (Pi.single (M := fun i ↦ Fin 4 × Site (S.cellNum i) → G.lieCSubmodule hG) j
          (Function.ExtendByZero.linearMap ℂ _ Subtype.val A) c.scale (c.1.2.2, D.lbondSite c) :
            G.lieCSubmodule hG)
      map_add' := fun A B ↦ by funext c; simp only [map_add, Pi.single_add]; rfl
      map_smul' := fun z A ↦ by funext c; simp only [map_smul, Pi.single_smul]; rfl }

variable {D hG j s}

/-- The row at the bond `c`: the extension of the field by zero, placed at the order `j`, read at
the order, the direction and the site of `c`. -/
theorem lieCRows_apply (A : ↥s → G.lieCSubmodule hG) (c : LBond D.toSeqDom) :
    D.lieCRows hG j s A c =
      (Pi.single (M := fun i ↦ Fin 4 × Site (S.cellNum i) → G.lieCSubmodule hG) j
        (Function.extend Subtype.val A 0) c.scale (c.1.2.2, D.lbondSite c) : G.lieCSubmodule hG) :=
  rfl

/-- The row at a bond of the layer `Γ_j` is the value there of the extension by zero. -/
theorem lieCRows_apply_of_scale_eq (A : ↥s → G.lieCSubmodule hG) {c : LBond D.toSeqDom}
    (hc : c.scale = j) : D.lieCRows hG j s A c =
      (Function.extend Subtype.val A 0 (c.1.2.2, (D.lbondSite c).cast (congrArg _ hc)) :
        G.lieCSubmodule hG) := by
  subst hc
  rw [lieCRows_apply, Pi.single_eq_same, Site.cast_rfl]

/-- The rows vanish on the layers `Γ_i`, `i ≠ j`. -/
theorem lieCRows_apply_of_scale_ne (A : ↥s → G.lieCSubmodule hG) {c : LBond D.toSeqDom}
    (hc : c.scale ≠ j) : D.lieCRows hG j s A c = 0 := by
  rw [lieCRows_apply, Pi.single_eq_of_ne hc]
  rfl

/-- The rows have their values in `𝔤^c`. -/
theorem lieCRows_mem_lieC (A : ↥s → G.lieCSubmodule hG) (c : LBond D.toSeqDom) :
    D.lieCRows hG j s A c ∈ G.lieC :=
  Subtype.prop _

/-- The rows are bounded by the supremum norm of the field. -/
theorem norm_lieCRows_le (A : ↥s → G.lieCSubmodule hG) : ‖D.lieCRows hG j s A‖ ≤ ‖A‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun c ↦ ?_
  obtain hc | hc := ne_or_eq c.scale j
  · rw [lieCRows_apply_of_scale_ne _ hc]
    exact norm_zero.trans_le (norm_nonneg _)
  rw [lieCRows_apply_of_scale_eq _ hc]
  by_cases hb : (c.1.2.2, (D.lbondSite c).cast (congrArg _ hc)) ∈ s
  · rw [Function.extend_val_apply hb]
    exact norm_le_pi_norm A _
  · rw [Function.extend_val_apply' hb]
    exact norm_zero.trans_le (norm_nonneg _)

/-- The rows of a field with values in `𝔤` are the rows of its extension by zero. -/
theorem lieCRows_toLieC (B : ↥s → LieSpace hG) :
    D.lieCRows hG j s (fun b ↦ LieSpace.toLieC hG (B b)) =
      D.layerRows hG j (Function.extend Subtype.val B 0) := by
  funext c
  obtain hc | hc := ne_or_eq c.scale j
  · rw [lieCRows_apply_of_scale_ne _ hc, layerRows_apply_of_scale_ne _ hc]
  rw [lieCRows_apply_of_scale_eq _ hc, layerRows_apply_of_scale_eq _ hc]
  by_cases hb : (c.1.2.2, (D.lbondSite c).cast (congrArg _ hc)) ∈ s
  · rw [Function.extend_val_apply hb, Function.extend_val_apply hb, LieSpace.coe_toLieC]
  · rw [Function.extend_val_apply' hb, Function.extend_val_apply' hb]
    simp

/-- The row at a bond of `s` in the layer `Γ_j` is the value of the field. -/
theorem lieCRows_toLBond (A : ↥s → G.lieCSubmodule hG) (hj : j ≤ S.k) (b : ↥s)
    (hb : b.1 ∈ D.layerBonds j hj) : D.lieCRows hG j s A (D.toLBond hj b.1 hb) = A b := by
  rw [lieCRows_apply_of_scale_eq A (D.toLBond_scale hj b.1 hb), lbondSite_toLBond]
  exact congrArg _ (Subtype.val_injective.extend_apply A 0 b)

/-- A field at one bond has no row at another bond of the layers. -/
theorem lieCRows_single_of_ne (hj : j ≤ S.k) (b : ↥s) (hb : b.1 ∈ D.layerBonds j hj)
    (w : G.lieCSubmodule hG) {c : LBond D.toSeqDom} (hc : c ≠ D.toLBond hj b.1 hb) :
    D.lieCRows hG j s (Pi.single b w) c = 0 := by
  obtain ⟨⟨i, b', hb'⟩, rfl⟩ := D.layerBondEquiv.surjective c
  rw [layerBondEquiv_apply] at hc ⊢
  obtain hi | rfl := ne_or_eq i.1 j
  · exact lieCRows_apply_of_scale_ne _ hi
  rw [lieCRows_apply_of_scale_eq _ (D.toLBond_scale hj b' hb'), lbondSite_toLBond]
  change ((Function.extend Subtype.val (Pi.single b w) 0 b' : G.lieCSubmodule hG) :
    Matrix (Fin N) (Fin N) ℂ) = 0
  by_cases hs : b' ∈ s
  · rw [Function.extend_val_apply hs, Pi.single_eq_of_ne, Submodule.coe_zero]
    rintro rfl
    exact hc rfl
  · rw [Function.extend_val_apply' hs, Pi.zero_apply, Submodule.coe_zero]

/-- The rows of a field at one bond of the layer `Γ_j` have the norm of its value. -/
theorem norm_lieCRows_single (hj : j ≤ S.k) (b : ↥s) (hb : b.1 ∈ D.layerBonds j hj)
    (w : G.lieCSubmodule hG) : ‖D.lieCRows hG j s (Pi.single b w)‖ = ‖w‖ := by
  refine le_antisymm ((norm_lieCRows_le _).trans_eq
    (Pi.norm_single (G := fun _ : ↥s ↦ G.lieCSubmodule hG) w)) ?_
  have := norm_le_pi_norm (D.lieCRows hG j s (Pi.single b w)) (D.toLBond hj b.1 hb)
  rwa [lieCRows_toLBond, Pi.single_eq_same] at this

end CoreLean.WilsonLoop.DomainSeq
