module

public import CoreLean.SS7a
public import CoreLean.WilsonLoop.Core.DataActionPlaquettes
public import CoreLean.WilsonLoop.Core.LayerRowsComplex
public import CoreLean.WilsonLoop.Core.SupportFieldCast
public import CoreLean.WilsonLoop.Core.SupportedMinimiserFamily
public import CoreLean.WilsonLoop.Lattice.ConfigCastMove

/-!
# The family of the minimisers for a field on some bonds of one lattice

A holomorphic family `φ` of minimisers (`IsSupportedMinimiserFamily`) takes rows on all the bonds
of the layers.  Core `prop:box-denominator`, "The exponent", moves the data on a set `𝖡` of bonds of
the top layer only, and reads the fluctuation on the lattice of the fine sites.  This file gives
the family as a function on the finite dimensional complex space `𝖡 → 𝔤^c`, on which the actions
with a weight are holomorphic and the bound of `lem:data-action`(ii) is one for each coordinate.

## Main definitions

* `CoreLean.WilsonLoop.DomainSeq.familyOn`: the forms `A ↦ φ(A)`, `A` on a finite set of bonds.

## Main statements

* `CoreLean.WilsonLoop.DomainSeq.analyticOnNhd_familyOn`,
  `CoreLean.WilsonLoop.DomainSeq.fderiv_familyOn`: the forms are holomorphic on `‖A‖_∞ ≤ r`, and
  their derivative is that of `φ` along the rows.
* `CoreLean.WilsonLoop.DomainSeq.analyticOnNhd_plaquetteActionOn_familyOn`: the weighted actions of
  `e^{ia₀φ(A)} U` are holomorphic on `‖A‖_∞ ≤ r`.
* `CoreLean.WilsonLoop.DomainSeq.dataAction_lieCRows`: the function `Φ` of `eq:data-action` is the
  increment of the action with the weight `1`.
* `CoreLean.WilsonLoop.DomainSeq.norm_fderiv_plaquetteActionOn_familyOn_single_le`: its derivative
  in the direction of one bond.
* `CoreLean.WilsonLoop.DomainSeq.derivativeBounds_familyOn_single`: the decay of the derivative of
  the fluctuation away from the bond.

## References

* Core, `prop:box-denominator` ("The exponent"), `lem:data-action`(i)–(ii), `eq:data-action`,
  `eq:background-derivative`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SequenceIndex PairConcrete RetainedVariational _root_.CoreLean.GaugeGroup

/-- The weighted action of a transported configuration on the transported support. -/
theorem plaquetteActionOn_cast {N n n' : ℕ} [NeZero n] [NeZero n'] (e : n = n')
    (W : Finset (Site n)) (ζ : Site n × Fin 4 × Fin 4 → ℝ) (U : Config N n) :
    plaquetteActionOn (W.map (Site.castEquiv e).toEmbedding) (fun p ↦ ζ (p.1.cast e.symm, p.2))
      (U.cast e) = plaquetteActionOn W ζ U := by
  subst e
  rw [show (Site.castEquiv (rfl : n = n)).toEmbedding = Function.Embedding.refl _ from rfl,
    Finset.map_refl]
  rfl

namespace DomainSeq

variable {N : ℕ} {G : GaugeGroup N} {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R]
  (D : DomainSeq S e he R) (hG : G.LieInput) (j : ℕ) (s : Finset (Fin 4 × Site (S.cellNum j)))

/-- **A family of fluctuations for the fields on a set `s` of bonds of `T^{(j)}`** (Core
`prop:box-denominator`, "The exponent"): `A ↦ φ(A)`, with the field `A : s → 𝔤^c` read as rows
on the layers and the form read on the fine lattice of the scales. -/
def familyOn
    (φ : (LBond D.toSeqDom → Matrix (Fin N) (Fin N) ℂ) →
      Form1 N (SequenceAverages.N0 D.toSeqDom)) (A : ↥s → G.lieCSubmodule hG) : Form1 N S.size :=
  Form1.cast D.size_eq_N0.symm (φ (D.lieCRows hG j s A))

variable {D hG j s}
  {φ : (LBond D.toSeqDom → Matrix (Fin N) (Fin N) ℂ) → Form1 N (SequenceAverages.N0 D.toSeqDom)}
  {r : ℝ} {A : ↥s → G.lieCSubmodule hG}

/-- The rows of a field in the polydisc lie in the polydisc of the rows. -/
theorem lieCRows_mem_rowPolydiscC (hA : ‖A‖ ≤ r) :
    D.lieCRows hG j s A ∈ rowPolydiscC G (LBond D.toSeqDom) r :=
  ⟨lieCRows_mem_lieC A, (norm_lieCRows_le A).trans hA⟩

/-- The family vanishes at the field `0` if `φ(0) = 0` (`IsSupportedMinimiserFamily.zero`). -/
theorem familyOn_zero (h : φ 0 = 0) : D.familyOn hG j s φ 0 = 0 := by
  rw [familyOn, map_zero, h]
  exact map_zero (Form1.castₗ _)

/-- The fluctuation has values in `𝔤^c` if `φ` does (`IsSupportedMinimiserFamily.mem_lieC`). -/
theorem familyOn_mem_lieC (h : ∀ B ∈ rowPolydiscC G (LBond D.toSeqDom) r, ∀ μ x, φ B μ x ∈ G.lieC)
    (hA : ‖A‖ ≤ r) (μ : Fin 4) (x : Site S.size) : D.familyOn hG j s φ A μ x ∈ G.lieC := by
  rw [familyOn, ← Site.cast_cast_symm D.size_eq_N0.symm x, Form1.cast_apply_cast]
  exact h _ (lieCRows_mem_rowPolydiscC hA) μ _

section Analytic

variable (h : AnalyticOnNhd ℂ φ (rowPolydiscC G (LBond D.toSeqDom) r))
include h

/-- The fluctuation is holomorphic on the closed polydisc if `φ` is
(`IsSupportedMinimiserFamily.analytic`). -/
theorem analyticOnNhd_familyOn :
    AnalyticOnNhd ℂ (D.familyOn hG j s φ) (Metric.closedBall 0 r) := fun A hA ↦
  ((Form1.castL D.size_eq_N0.symm).analyticAt _).comp <|
    (h _ (lieCRows_mem_rowPolydiscC (mem_closedBall_zero_iff.1 hA))).comp
      ((D.lieCRows hG j s).analyticAt A)

/-- **The weighted actions are holomorphic in the field** (Core `prop:box-denominator`, "The
exponent"): both `Φ` and `Φ_{1-ζ}` are of this form. -/
theorem analyticOnNhd_plaquetteActionOn_familyOn (Z : Finset (Site S.size))
    (ζ : Site S.size × Fin 4 × Fin 4 → ℝ) (b : ℂ) (U : Config N S.size) :
    AnalyticOnNhd ℂ (fun A ↦ plaquetteActionOn Z ζ (expMul b (D.familyOn hG j s φ A) U))
      (Metric.closedBall 0 r) :=
  analyticOnNhd_plaquetteActionOn Z ζ fun μ x _ A hA ↦
    RetainedSmallField.expMul_family_analyticAt b (fun _ ↦ U) _ (fun _ _ ↦ analyticAt_const)
      (fun μ x ↦ analyticAt_pi_iff.1 (analyticAt_pi_iff.1 (analyticOnNhd_familyOn h A hA) μ) x) μ x

/-- The derivative of the family is that of `φ` along the rows. -/
theorem fderiv_familyOn (hA : ‖A‖ ≤ r) (δ : ↥s → G.lieCSubmodule hG) :
    fderiv ℂ (D.familyOn hG j s φ) A δ = Form1.cast D.size_eq_N0.symm
      (fderiv ℂ φ (D.lieCRows hG j s A) (D.lieCRows hG j s δ)) := by
  have hφ := (h _ (lieCRows_mem_rowPolydiscC hA)).differentiableAt.hasFDerivAt
  have := ((Form1.castL D.size_eq_N0.symm).hasFDerivAt.comp _ hφ).comp A
    (D.lieCRows hG j s).hasFDerivAt
  exact congrArg (· δ) this.fderiv

end Analytic

/-- **The derivative in the direction of one bond decays away from the bond** (Core
`eq:background-derivative`). -/
theorem derivativeBounds_familyOn_single
    {W : Set (Site (SequenceAverages.N0 D.toSeqDom))} {a C C' δ₂ β : ℝ}
    {V₀ : LBond D.toSeqDom → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    {U₀ : Config N (SequenceAverages.N0 D.toSeqDom)}
    (h : IsSupportedMinimiserFamily D.toSeqDom hG W a V₀ U₀ r C C' δ₂ β φ) (hj : j ≤ S.k)
    (hj₀ : 0 < j) (hA : ‖A‖ ≤ r) (b : ↥s) (hb : b.1 ∈ D.layerBonds j hj) (w : G.lieCSubmodule hG) :
    let K := fderiv ℂ φ (D.lieCRows hG j s A) (D.lieCRows hG j s (Pi.single b w))
    (∀ μ x, (μ, x) ∉ supportInteriorBonds D.toSeqDom → K μ x = 0) ∧
      RetainedBackgroundDerivativeBounds U₀ (D.toLBond hj b.1 hb) δ₂ β C C' ‖w‖ K := by
  have := h.derivative _ (lieCRows_mem_rowPolydiscC hA) (D.toLBond hj b.1 hb) hj₀
    (D.lieCRows hG j s (Pi.single b w)) (lieCRows_mem_lieC _)
    (fun _ hc ↦ lieCRows_single_of_ne hj b hb w hc)
  rwa [norm_lieCRows_single hj b hb] at this

variable {Z : Finset (Site S.size)} {U : Config N S.size}

variable (φ) in
/-- The configuration moved by the family, read on the two fine lattices. -/
theorem expMul_lieCRows (U : Config N S.size) (A : ↥s → G.lieCSubmodule hG) :
    expMul (aC D.toSeqDom) (φ (D.lieCRows hG j s A)) (U.cast D.size_eq_N0) =
      (expMul (S.spacing 0) (D.familyOn hG j s φ A) U).cast D.size_eq_N0 := by
  have ha : aC D.toSeqDom = (S.spacing 0 : ℂ) := congrArg _ (a0_toSeqDom D)
  rw [expMul_cast, familyOn, Form1.cast_cast, ha]
  rfl

/-- **`Φ` is the increment of the action on the support** (Core `eq:data-action`), read on the fine
lattice of the scales. -/
theorem dataAction_lieCRows (A : ↥s → G.lieCSubmodule hG) :
    dataAction (Site.cast D.size_eq_N0 '' (Z : Set (Site S.size))) (U.cast D.size_eq_N0) φ
        (D.lieCRows hG j s A) =
      plaquetteActionOn Z 1 (expMul (S.spacing 0) (D.familyOn hG j s φ A) U) -
        plaquetteActionOn Z 1 U := by
  have hW : Site.cast D.size_eq_N0 '' (Z : Set (Site S.size)) =
      (Z.map (Site.castEquiv D.size_eq_N0).toEmbedding : Finset _) := by
    rw [Finset.coe_map]
    rfl
  rw [hW, dataAction_eq_plaquetteActionOn_sub, expMul_lieCRows]
  exact congrArg₂ _ (plaquetteActionOn_cast D.size_eq_N0 Z 1 _)
    (plaquetteActionOn_cast D.size_eq_N0 Z 1 _)

/-- **The derivative of the least action in the direction of one bond** (Core
`lem:data-action`(ii)): `|DΦ(A)[w]| ≤ C (α + ‖A‖_∞) ‖w‖` for `w` at one bond of a layer above the
layer zero. -/
theorem norm_fderiv_plaquetteActionOn_familyOn_single_le
    {V : LBond D.toSeqDom → (Matrix (Fin N) (Fin N) ℂ)ˣ} {a α C : ℝ}
    (h : IsDataAction hG (Site.cast D.size_eq_N0 '' (Z : Set (Site S.size)))
      (U.cast D.size_eq_N0) V a α r C φ) (hC : 0 ≤ C) (hj : j ≤ S.k) (hj₀ : 0 < j)
    (hA : ‖A‖ ≤ r) (b : ↥s) (hb : b.1 ∈ D.layerBonds j hj) (w : G.lieCSubmodule hG) :
    ‖fderiv ℂ (fun A ↦ plaquetteActionOn Z 1 (expMul (S.spacing 0) (D.familyOn hG j s φ A) U)) A
      (Pi.single b w)‖ ≤ C * (α + ‖A‖) * ‖w‖ := by
  have hrow := lieCRows_mem_rowPolydiscC (D := D) hA
  have hd := ((h.analytic _ hrow).differentiableAt.hasFDerivAt.comp A
    (D.lieCRows hG j s).hasFDerivAt).add_const (plaquetteActionOn Z 1 U)
  have he : (fun A ↦ plaquetteActionOn Z 1 (expMul (S.spacing 0) (D.familyOn hG j s φ A) U)) =
      fun A ↦ dataAction (Site.cast D.size_eq_N0 '' (Z : Set (Site S.size)))
        (U.cast D.size_eq_N0) φ (D.lieCRows hG j s A) + plaquetteActionOn Z 1 U := by
    funext A
    rw [dataAction_lieCRows, sub_add_cancel]
  rw [he]
  refine (congrArg (fun L ↦ ‖L (Pi.single b w)‖) hd.fderiv).trans_le <|
    (h.gradient _ hrow (D.toLBond hj b.1 hb) hj₀ _ (lieCRows_mem_lieC _)
      fun _ hc ↦ lieCRows_single_of_ne hj b hb w hc).trans ?_
  rw [lieCRows_toLBond, Pi.single_eq_same]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (add_le_add_right (norm_lieCRows_le (D := D) A) α) hC) (norm_nonneg w)

end DomainSeq

end CoreLean.WilsonLoop
