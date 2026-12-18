import CoreLean.WilsonLoop.Core.SequenceOperatorsStar
import CoreLean.WilsonLoop.Core.StepOperators

/-!
# The operators of a step for a gauge parameter, and the regular gauge parameter

The operators `h`, `K(U, j)`, `X(U, j)`, `G₁(U, j)⁻¹` and `G₁(U, j)` of a step (Supplement
`S-prop:current-terms`, `S-eq:g-one-inverse`; `Core/StepOperators.lean`) are built from the gauge
parameter `φ = (D^*D)ᴰ D^*` (`PairConcrete.Data.gaugeParameter`).  This file builds them for an
arbitrary linear map `φ` from the `1`-forms to the `0`-forms in its place, and proves the identity
`G₁(U, J(U)) = G₁` (`S-eq:g-one-inverse`) for every `φ` with values in `𝔤^c`: on the compressed
forms `h + K(U, J(U))` is the Hessian whatever `φ` is, by the gauge invariance of the action
(`S-eq:hessian-defect`).  At `φ = (D^*D)ᴰ D^*` these are the operators of the step
(`Data.stepG1With_gaugeParameter`, by definition).

**The regular gauge parameter.**  The gauge parameter `φ` jumps at `U = 1`: there the kernel of `D`
consists of the constant `0`-forms (Supplement `S-sec:symbols`, "Cosets"), and the source inverts
`D^*D` only on the cosets `𝒪 ≠ ℤp`, on which the constants have no component.  The regular gauge
parameter `φ̃ = (D^*D + Σ)⁻¹ D^*` (`Data.gaugeParameterReg`) adds to `D^*D` the operator
`Σ λ = (Σ_x λ(x))_y` (`SequenceOperators.sumConst`), `|Λ|` times the projection onto the
constants.  At `U = 1` the compressed `D^*D + Σ` is invertible
(`isUnit_ckern_lap_add_sumConst_one`): its form on `(λ^*, λ)` is
`⟨(Dλ)^*, Dλ⟩ + a⁴ tr((Σλ)^* Σλ)`, which vanishes only for a constant `λ` of sum `0`.  So `φ̃`
is upstream's compressed inverse of an operator invertible near `U = 1`, holomorphic there; and
`Σ` vanishes on the `0`-forms of the cosets `𝒪 ≠ ℤp`, on which `φ̃` is the source's `φ`.

## Main definitions

* `CoreLean.SequenceOperators.sumConst`: `Σ λ`, the constant `0`-form with the sum of `λ`.
* `CoreLean.PairConcrete.Data.gaugeInvariantHessianWith φ`, `Data.hessianDifferenceWith φ`,
  `Data.stepDefectWith φ`, `Data.stepG1InvWith φ`, `Data.stepG1With φ`: `h`, `K(U, j)`, `X(U, j)`,
  `G₁(U, j)⁻¹` and `G₁(U, j)` for the gauge parameter `φ`.
* `CoreLean.PairConcrete.Data.gaugeParameterReg`: `φ̃ = (D^*D + Σ)⁻¹ D^*`, with upstream's
  compressed inverse.

## Main statements

* `CoreLean.SequenceOperators.sumConst_eq_zero_of_translate`: `Σ` vanishes on the `0`-forms on
  which a translation acts by a scalar other than `1`.
* `CoreLean.SequenceOperators.pairForm0_star_lap_add_sumConst_one`,
  `eq_zero_of_pairForm0_star_lap_add_sumConst_one`, `isUnit_ckern_lap_add_sumConst_one`: at
  `U = 1` the compressed `D^*D + Σ` is definite, hence invertible.
* `CoreLean.PairConcrete.Data.pairForm1_hessianDifferenceWith_current`,
  `Data.piF1_comp_gaugeInvariantHessianWith_add_hessianDifferenceWith_current`,
  `Data.ckern_stepG1InvWith_current`, `Data.stepG1With_current`: **`G₁(U, J(U)) = G₁`**
  (`S-eq:g-one-inverse`) for every gauge parameter with values in `𝔤^c`.
* `CoreLean.PairConcrete.Data.gaugeParameterReg_mem_lieC`: `φ̃` has its values in `𝔤^c`.
* `CoreLean.PairConcrete.Data.gaugeParameterReg_apply_eq_gaugeParameter_apply`: `φ̃ = φ` on the
  `1`-forms whose image by `D^*` lies in an invariant subspace on which `Σ` vanishes.
* `CoreLean.CompressedInverse.eq_zero_of_isUnit_ckern`,
  `CompressedInverse.cinv_apply_eq_cdrazin_apply_of_eqOn`: a compressed inverse is the compressed
  Drazin inverse of any operator which agrees with it on an invariant subspace.

## Implementation notes

The operators of `Core/StepOperators.lean` are those of this file at `φ = (D^*D)ᴰ D^*`, by
definition (`Data.gaugeInvariantHessianWith_gaugeParameter`, …); the identities there at the
current are the instances of those here.

## References

* Supplement `S-prop:current-terms`, `S-eq:g-one-inverse`, `S-eq:gauge-invariant-hessian`,
  `S-eq:hessian-defect`, `S-eq:hessian-difference`, `S-sec:symbols` ("Cosets").
* Core `def:landau-operators`, `def:operators`.
-/

open LinearMap (BilinForm)
open scoped ComplexOrder

noncomputable section

namespace CoreLean

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-! ### Compressed inverses and compressed Drazin inverses on an invariant subspace -/

namespace CompressedInverse

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {P T : Module.End ℂ V}

/-- **Where the compressed kernel is a unit, `ΠT` has no kernel on the range of `Π`**: the
converse of `injective_ckern`. -/
theorem eq_zero_of_isUnit_ckern (hK : IsUnit (ckern P T)) {x : V} (hx : P x = x)
    (hTx : P (T x) = 0) : x = 0 := by
  refine ((Module.End.isUnit_iff _).1 hK).injective ?_
  rw [ckern_apply, hx, hTx, sub_self, add_zero, map_zero]

/-- **A compressed inverse is the compressed Drazin inverse of any operator which agrees with it on
an invariant subspace**: where `ΠTΠ + 1 - Π` is a unit, and `T'` agrees with `T` after `Π` on the
compressed vectors of a subspace `W` invariant under `Π`, `T` and `T'`, the compressed inverse of
`T` and the compressed Drazin inverse of `T'` agree on `W` (`cdrazin_apply_eq_of_eqOn`). -/
theorem cinv_apply_eq_cdrazin_apply_of_eqOn [FiniteDimensional ℂ V] (hP : ∀ x, P (P x) = P x)
    (hK : IsUnit (ckern P T)) {T' : Module.End ℂ V} {W : Submodule ℂ V}
    (hPW : ∀ x ∈ W, P x ∈ W) (hTW : ∀ x ∈ W, T x ∈ W) (hT'W : ∀ x ∈ W, T' x ∈ W)
    (heq : ∀ x ∈ W, P x = x → P (T x) = P (T' x)) {y : V} (hy : y ∈ W) :
    cinv P T y = cdrazin P T' y := by
  rw [← cdrazin_eq_cinv_of_isUnit hK]
  exact cdrazin_apply_eq_of_eqOn hP hPW hTW hT'W heq
    (fun _ _ hx hTx ↦ eq_zero_of_isUnit_ckern hK hx hTx) hy

end CompressedInverse

/-! ### The sum of a `0`-form and the definiteness of `D^*D + Σ` at `U = 1` -/

namespace SequenceOperators

open ConcretePairing CompressedInverse

variable {n : ℕ} [NeZero n]

/-- **The constant `0`-form with the sum of a `0`-form**: `(Σ λ)(y) = Σ_x λ(x)`, `|Λ|` times the
projection onto the constant `0`-forms.  It vanishes on the `0`-forms on which a translation acts
by a scalar other than `1` (`sumConst_eq_zero_of_translate`). -/
def sumConst : Module.End ℂ (Form0 N n) where
  toFun l _ := ∑ x, l x
  map_add' l l' := funext fun _ ↦ Finset.sum_add_distrib
  map_smul' c l := funext fun _ ↦ by simp [Finset.smul_sum]

@[simp]
theorem sumConst_apply (l : Form0 N n) (y : Site n) : sumConst l y = ∑ x, l x :=
  rfl

/-- **`Σ` vanishes on the `0`-forms on which a translation acts by a scalar other than `1`**
(Supplement `S-sec:symbols`, "Cosets"): if `λ(x + t) = s λ(x)` for all `x`, with `s ≠ 1`, then
`Σ_x λ(x) = s Σ_x λ(x)`, hence `Σ λ = 0`.  These are the `0`-forms of the characters of a group of
translations nontrivial on `t`, those of the cosets `𝒪 ≠ ℤp`. -/
theorem sumConst_eq_zero_of_translate {l : Form0 N n} {t : Site n} {s : ℂ} (hs : s ≠ 1)
    (hl : ∀ x, l (x + t) = s • l x) : sumConst l = 0 := by
  have h : ∑ x, l x = s • ∑ x, l x := by
    rw [Finset.smul_sum, ← Equiv.sum_comp (Equiv.addRight t)]
    exact Finset.sum_congr rfl fun x _ ↦ hl x
  funext y
  rw [sumConst_apply, Pi.zero_apply]
  have h' : (1 - s) • ∑ x, l x = 0 := by rw [sub_smul, one_smul, ← h, sub_self]
  exact (smul_eq_zero.1 h').resolve_left (sub_ne_zero.2 hs.symm)

/-- **The form of `Σ` on `(λ^*, λ)`**: `⟨λ^*, Σ λ⟩ = a⁴ tr((Σ_x λ(x))^* Σ_x λ(x))`. -/
theorem pairForm0_star_sumConst (a : ℂ) (l : Form0 N n) :
    pairForm0 a (star l) (sumConst l) = a ^ 4 * ntr (star (∑ x, l x) * ∑ x, l x) := by
  simp only [pairForm0, wpair_apply, Pi.star_apply, sumConst_apply, star_sum, Finset.sum_mul,
    ntr, Matrix.trace_sum, Finset.mul_sum]
  exact Finset.sum_comm

variable {G : GaugeGroup N} (hG : G.LieInput)

/-- **The form of `D_1^*D_1 + Σ` on `(λ^*, λ)`**, at a real spacing:
`⟨λ^*, (D_1^*D_1 + Σ)λ⟩ = ⟨(D_1λ)^*, D_1λ⟩ + a⁴ tr((Σλ)^* Σλ)`. -/
theorem pairForm0_star_lap_add_sumConst_one (a : ℝ) (l : Form0 N n) :
    pairForm0 (a : ℂ) (star l)
        ((Ds1L (a : ℂ) 1 ∘ₗ D0L (a : ℂ) 1 + sumConst : Module.End ℂ (Form0 N n)) l) =
      pairForm1 (a : ℂ) (star (D0L (a : ℂ) 1 l)) (D0L (a : ℂ) 1 l) +
        (a : ℂ) ^ 4 * ntr (star (∑ x, l x) * ∑ x, l x) := by
  rw [LinearMap.add_apply, map_add, LinearMap.comp_apply, ← D0L_transpose, D0L_one_star,
    pairForm0_star_sumConst]

/-- **`D_1^*D_1 + Σ` is definite**, at a spacing `a > 0`: `⟨λ^*, (D_1^*D_1 + Σ)λ⟩ = 0` only for
`λ = 0`.  Both parts of `pairForm0_star_lap_add_sumConst_one` vanish: `D_1λ = 0` makes `λ`
constant (`periodic_of_D0_one_eq_zero`), and a constant with sum `0` vanishes. -/
theorem eq_zero_of_pairForm0_star_lap_add_sumConst_one {a : ℝ} (ha : 0 < a) {l : Form0 N n}
    (h : pairForm0 (a : ℂ) (star l)
      ((Ds1L (a : ℂ) 1 ∘ₗ D0L (a : ℂ) 1 + sumConst : Module.End ℂ (Form0 N n)) l) = 0) :
    l = 0 := by
  rw [pairForm0_star_lap_add_sumConst_one] at h
  have ha4 : (0 : ℂ) < (a : ℂ) ^ 4 := by exact_mod_cast pow_pos ha 4
  obtain ⟨hD, hs⟩ := (add_eq_zero_iff_of_nonneg (pairForm1_star_self_nonneg _ _)
    (mul_nonneg ha4.le (ntr_star_mul_self_nonneg _))).1 h
  have hD := (pairForm1_star_self_eq_zero_iff ha).1 hD
  have hs := ntr_star_mul_self_eq_zero_iff.1 ((mul_eq_zero.1 hs).resolve_left ha4.ne')
  have hc : l = fun _ ↦ l 0 := funext fun x ↦ by
    have := periodic_of_periodic_unit
      (periodic_of_D0_one_eq_zero (Complex.ofReal_ne_zero.2 ha.ne') hD) x 0
    rwa [zero_add] at this
  rw [hc, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ] at hs
  rw [hc, (smul_eq_zero.1 hs).resolve_left (Nat.cast_ne_zero.2 Fintype.card_ne_zero)]
  rfl

omit [NeZero n] in
include hG in
/-- **At a configuration in `G^c`, `D_U` maps the `𝔤^c`-valued `0`-forms to `𝔤^c`-valued
`1`-forms**: `(D_Uλ)_μ(x) = a⁻¹(Ad_{U_μ(x)} λ(x + e_μ) - λ(x))`. -/
theorem D0L_apply_mem_lieC {a : ℂ} {U : Config N n} (hU : ∀ μ x, U μ x ∈ G.complexified)
    {l : Form0 N n} (hl : ∀ x, l x ∈ G.lieC) (μ : Fin 4) (x : Site n) :
    D0L a U l μ x ∈ G.lieC :=
  (GaugeGroup.lieCSubmodule hG).smul_mem _
    ((GaugeGroup.lieCSubmodule hG).sub_mem (GaugeGroup.Ad_mem_lieC hG (hU μ x) (hl _)) (hl x))

/-- **The compressed `D_1^*D_1 + Σ` is invertible** at a spacing `a > 0`, on every Dirichlet
domain (`eq_zero_of_pairForm0_star_lap_add_sumConst_one`,
`CompressedInverse.isUnit_ckern_of_star`). -/
theorem isUnit_ckern_lap_add_sumConst_one [NeZero N] {a : ℝ} (ha : 0 < a) (ΩD : Set (Site n)) :
    IsUnit (ckern (piF0 hG ΩD) (Ds1L (a : ℂ) 1 ∘ₗ D0L (a : ℂ) 1 + sumConst (N := N))) :=
  isUnit_ckern_of_star (pairForm0 (a : ℂ)) (piF0_idem hG _) (SequenceSymmetry.piF0_symm hG _ _)
    (piF0_star hG _) fun _ _ h ↦ eq_zero_of_pairForm0_star_lap_add_sumConst_one ha h

end SequenceOperators

/-! ### The operators of a step for a gauge parameter -/

namespace PairConcrete

namespace Data

open Lattices SequenceIndex MultiscaleAverages ConcretePairing SequenceAverages SequenceOperators
  CompressedInverse

variable {S : SeqDom} [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (d : Data S N)

local notation "F0" => Form0 N (SequenceAverages.N0 S)
local notation "F1" => Form1 N (SequenceAverages.N0 S)

variable (φ : Form1 N (SequenceAverages.N0 S) →ₗ[ℂ] Form0 N (SequenceAverages.N0 S))

/-- **The gauge invariant part of the Hessian for a gauge parameter `φ`**:
`h_φ = (1 - Dφ)^T 𝐇 (1 - Dφ)` (Supplement `S-eq:gauge-invariant-hessian` with `φ` in place of
`(D^*D)⁻¹D^*`), the symmetric operator of the form `(A', A) ↦ ⟨(1 - Dφ) A', 𝐇 (1 - Dφ) A⟩`. -/
def gaugeInvariantHessianWith : Module.End ℂ F1 :=
  symOp (pairForm1 (aC S)) (pairForm1_nondegenerate (a0_pos S))
    ((pairForm1 (aC S)).compl₁₂ (1 - D0L (aC S) d.U ∘ₗ φ)
      (hessLin (aC S) hG (aC_ne S) d.U ∘ₗ (1 - D0L (aC S) d.U ∘ₗ φ)))

/-- **The Hessian difference for a gauge parameter `φ`** `K_φ(U, j)` (Supplement
`S-eq:hessian-difference` with `φ` in place of `(D^*D)⁻¹D^*`): the symmetric operator of the form
`β(A', A) = T(j, φ_{A'}, A) + T(j, φ_A, A') - T(j, φ_A, D φ_{A'})`, linear in `j`. -/
def hessianDifferenceWith : F1 →ₗ[ℂ] Module.End ℂ F1 :=
  symOpLinear (pairForm1 (aC S)) (pairForm1_nondegenerate (a0_pos S)) ∘ₗ
    WilsonLoop.hessianDifferenceForm (D0L (aC S) d.U) φ ∘ₗ d.hessianDefectForm

/-- **`X_φ(U, j) = K_φ(U, j) - Δ'_π(U, j) - Δ^{(2)}_π(U, j)`** (Supplement `S-eq:g-one-inverse`
with the gauge parameter `φ`), linear in `j`. -/
def stepDefectWith : F1 →ₗ[ℂ] Module.End ℂ F1 :=
  d.hessianDifferenceWith φ - d.deltaPiAt hG - d.delta2piAt hG

/-- **`G₁(U, j)⁻¹ = h_φ + DRD^* + 𝖺Q^*Q + X_φ(U, j)`** for the gauge parameter `φ` (Supplement
`S-eq:g-one-inverse`). -/
def stepG1InvWith (j : F1) : Module.End ℂ F1 :=
  d.gaugeInvariantHessianWith hG φ + DRD S hG d + constraintOp S d.inN d.log d.U (d.aa : ℂ) +
    d.stepDefectWith hG φ j

/-- **`G₁(U, j)` for the gauge parameter `φ`**: the compressed Drazin inverse of
`h_φ + DRD^* + 𝖺Q^*Q + X_φ(U, j)` (Supplement `S-prop:current-terms`, step (b)). -/
def stepG1With (j : F1) : Module.End ℂ F1 :=
  cdrazin (piF1 hG d.ΩD) (d.stepG1InvWith hG φ j)

/-- At `φ = (D^*D)ᴰ D^*`, `h_φ` is the gauge invariant part of the Hessian of the step. -/
theorem gaugeInvariantHessianWith_gaugeParameter :
    d.gaugeInvariantHessianWith hG (d.gaugeParameter hG) = d.gaugeInvariantHessian hG :=
  rfl

omit [NeZero N] in
/-- At `φ = (D^*D)ᴰ D^*`, `K_φ(U, j)` is the Hessian difference of the step. -/
theorem hessianDifferenceWith_gaugeParameter :
    d.hessianDifferenceWith (d.gaugeParameter hG) = d.hessianDifference hG :=
  rfl

/-- At `φ = (D^*D)ᴰ D^*`, `X_φ(U, j)` is `X(U, j)` of the step. -/
theorem stepDefectWith_gaugeParameter :
    d.stepDefectWith hG (d.gaugeParameter hG) = d.stepDefect hG :=
  rfl

/-- At `φ = (D^*D)ᴰ D^*`, `G₁(U, j)⁻¹` is that of the step. -/
theorem stepG1InvWith_gaugeParameter (j : F1) :
    d.stepG1InvWith hG (d.gaugeParameter hG) j = d.stepG1Inv hG j :=
  rfl

/-- At `φ = (D^*D)ᴰ D^*`, `G₁(U, j)` is that of the step. -/
theorem stepG1With_gaugeParameter (j : F1) :
    d.stepG1With hG (d.gaugeParameter hG) j = d.stepG1 hG j :=
  rfl

/-! ### At the current of the pair, for every gauge parameter with values in `𝔤^c` -/

variable {hG d φ}

/-- **`S-eq:hessian-defect` for a gauge parameter with values in `𝔤^c`**: at a configuration in
`G^c` and its current, `⟨A, 𝐇 D φ B⟩ = T(J(U), φ_B, A)` for every `𝔤^c`-valued `A`, from
upstream's `WalkLocal.retainedLandauPhysicalWard`. -/
theorem pairForm1_hessLin_D0L_apply (hU : ∀ μ x, d.U μ x ∈ G.complexified)
    (hφ : ∀ A x, φ A x ∈ G.lieC) {A : F1} (hA : ∀ μ x, A μ x ∈ G.lieC) (B : F1) :
    pairForm1 (aC S) A (hessLin (aC S) hG (aC_ne S) d.U (D0L (aC S) d.U (φ B))) =
      d.hessianDefectForm (current (aC S) hG d.U) (φ B) A := by
  rw [pairForm1_apply, hessianDefectForm_apply, pairForm1_apply]
  exact (WalkLocal.retainedLandauPhysicalWard (aC S) hG (aC_ne S) d.U hU _ (hφ B) A hA).2

/-- **The Hessian difference at the current, for a gauge parameter with values in `𝔤^c`**
(Supplement `S-eq:hessian-difference`): at a configuration in `G^c`, on the `𝔤^c`-valued forms,
`⟨A', K_φ(U, J(U)) A⟩ = ⟨A', (𝐇 - h_φ) A⟩`. -/
theorem pairForm1_hessianDifferenceWith_current (hU : ∀ μ x, d.U μ x ∈ G.complexified)
    (hφ : ∀ A x, φ A x ∈ G.lieC) {A' A : F1} (hA' : ∀ μ x, A' μ x ∈ G.lieC)
    (hA : ∀ μ x, A μ x ∈ G.lieC) :
    pairForm1 (aC S) A' (d.hessianDifferenceWith φ (current (aC S) hG d.U) A) =
      pairForm1 (aC S) A' (hessLin (aC S) hG (aC_ne S) d.U A) -
        pairForm1 (aC S) A' (d.gaugeInvariantHessianWith hG φ A) := by
  set H := hessLin (aC S) hG (aC_ne S) d.U
  have hH (X) (hX : X ∈ lieForms hG) (Y) (hY : Y ∈ lieForms hG) :
      pairForm1 (aC S) X (H Y) = pairForm1 (aC S) Y (H X) := by
    rw [pairForm1_apply, pairForm1_apply]
    exact pair1_hessOp_symm (aC S) hG (aC_ne S) d.U hX hY
  have hK {X Y : F1} (hX : X ∈ lieForms hG) (hY : Y ∈ lieForms hG) :=
    WilsonLoop.hessianDifferenceForm_eq_sub (pairForm1 (aC S)) H (lieForms hG) hH
      (D0L (aC S) d.U) φ (fun A _ ↦ D0L_apply_mem_lieC hG hU (hφ A))
      (d.hessianDefectForm (current (aC S) hG d.U))
      (fun X hX B _ ↦ pairForm1_hessLin_D0L_apply hU hφ hX B) hX hY
  have hsymm (j A' A : F1) : pairForm1 (aC S) A' (d.hessianDifferenceWith φ j A) =
      2⁻¹ * (WilsonLoop.hessianDifferenceForm (D0L (aC S) d.U) φ (d.hessianDefectForm j) A' A +
        WilsonLoop.hessianDifferenceForm (D0L (aC S) d.U) φ (d.hessianDefectForm j) A A') := by
    rw [pairForm1_symm, hessianDifferenceWith, LinearMap.comp_apply, LinearMap.comp_apply,
      symOpLinear_apply, symOp_spec, add_comm]
  rw [hsymm, hK hA' hA, hK hA hA', pairForm1_symm _ A' (d.gaugeInvariantHessianWith hG φ A),
    gaugeInvariantHessianWith, symOp_spec, hH A hA A' hA']
  simp only [LinearMap.compl₁₂_apply, LinearMap.comp_apply, LinearMap.sub_apply,
    one_apply_eq_self]
  ring

/-- On the compressed forms, `h_φ + K_φ(U, J(U))` is the Hessian, for every gauge parameter `φ`
with values in `𝔤^c`: at a configuration in `G^c`, `π (h_φ + K_φ(U, J(U))) π = π 𝐇 π`. -/
theorem piF1_comp_gaugeInvariantHessianWith_add_hessianDifferenceWith_current
    (hU : ∀ μ x, d.U μ x ∈ G.complexified) (hφ : ∀ A x, φ A x ∈ G.lieC) :
    piF1 hG d.ΩD ∘ₗ (d.gaugeInvariantHessianWith hG φ +
        d.hessianDifferenceWith φ (current (aC S) hG d.U)) ∘ₗ piF1 hG d.ΩD =
      piF1 hG d.ΩD ∘ₗ hessLin (aC S) hG (aC_ne S) d.U ∘ₗ piF1 hG d.ΩD := by
  refine LinearMap.ext fun x ↦ sub_eq_zero.1 ((pairForm1_nondegenerate (a0_pos S)).1 _ fun y ↦ ?_)
  simp only [LinearMap.comp_apply, LinearMap.add_apply, map_sub, LinearMap.sub_apply]
  rw [CriticalSequence.piF1_symm, CriticalSequence.piF1_symm, pairForm1_symm,
    pairForm1_symm (aC S) _ (piF1 hG d.ΩD y), map_add,
    pairForm1_hessianDifferenceWith_current hU hφ (QLieC.piF1_mem hG _ y)
      (QLieC.piF1_mem hG _ x)]
  ring

/-- **`G₁(U, J(U))⁻¹ = Δ_𝖺 - Δ'_π - Δ^{(2)}_π` on the compressed forms, for every gauge parameter
with values in `𝔤^c`** (Supplement `S-eq:g-one-inverse`): at a configuration in `G^c` and its
current, the compressed `h_φ + DRD^* + 𝖺Q^*Q + X_φ(U, J(U))` is the compressed
`Δ_𝖺 - Δ'_π - Δ^{(2)}_π`. -/
theorem ckern_stepG1InvWith_current (hU : ∀ μ x, d.U μ x ∈ G.complexified)
    (hφ : ∀ A x, φ A x ∈ G.lieC) (hJ : d.J = current (aC S) hG d.U) :
    ckern (piF1 hG d.ΩD) (d.stepG1InvWith hG φ d.J) =
      ckern (piF1 hG d.ΩD) (DA S hG d - DeltaPi S hG d - Delta2pi S hG d) := by
  have key := LinearMap.congr_fun
    (piF1_comp_gaugeInvariantHessianWith_add_hessianDifferenceWith_current (hG := hG) hU hφ)
  rw [← hJ] at key
  simp only [LinearMap.comp_apply, LinearMap.add_apply, map_add] at key
  refine LinearMap.ext fun x ↦ ?_
  rw [ckern_apply, ckern_apply]
  congr 1
  simp only [stepG1InvWith, stepDefectWith, DA, DeltaA, LinearMap.add_apply, LinearMap.sub_apply,
    map_add, map_sub, deltaPiAt_current, delta2piAt_current]
  rw [← key x]
  abel

/-- **`G₁(U, J(U)) = G₁` for every gauge parameter with values in `𝔤^c`** (Supplement
`S-eq:g-one-inverse`), both with the compressed Drazin inverse. -/
theorem stepG1With_current (hU : ∀ μ x, d.U μ x ∈ G.complexified)
    (hφ : ∀ A x, φ A x ∈ G.lieC) (hJ : d.J = current (aC S) hG d.U) :
    d.stepG1With hG φ d.J =
      cdrazin (piF1 hG d.ΩD) (DA S hG d - DeltaPi S hG d - Delta2pi S hG d) := by
  rw [stepG1With, cdrazin, cdrazin, ckern_stepG1InvWith_current hU hφ hJ]

/-! ### The regular gauge parameter -/

variable (hG d)

/-- **The regular gauge parameter** `φ̃ = (D^*D + Σ)⁻¹ D^*`, with upstream's compressed inverse on
the compressed `0`-forms and `Σ λ = (Σ_x λ(x))_y` (`SequenceOperators.sumConst`).  The compressed
`D^*D + Σ` is invertible at `U = 1` on the torus (`isUnit_ckern_lap_add_sumConst_one`), so that
`φ̃` is holomorphic near `U = 1`, where `φ = (D^*D)ᴰ D^*` jumps; `Σ` vanishes on the `0`-forms of
the cosets `𝒪 ≠ ℤp` of Supplement `S-sec:symbols` ("Cosets"), on which `φ̃` is `φ`. -/
def gaugeParameterReg : F1 →ₗ[ℂ] F0 :=
  cinv (piF0 hG d.ΩD) (Ds1L (aC S) d.U ∘ₗ D0L (aC S) d.U + sumConst) ∘ₗ Ds1L (aC S) d.U

variable {hG d}

omit [NeZero N] in
/-- `φ̃` takes its values in the `𝔤^c`-valued `0`-forms. -/
theorem gaugeParameterReg_mem_lieC (A : F1) (x : Site (SequenceAverages.N0 S)) :
    d.gaugeParameterReg hG A x ∈ G.lieC := by
  change (piF0 hG d.ΩD * _) _ x ∈ G.lieC
  exact QLieC.piF0_mem hG d.ΩD _ x

omit [NeZero N] in
/-- **`φ̃` is `φ` on the `1`-forms whose image by `D^*` lies where `Σ` vanishes** (Supplement
`S-sec:symbols`, "Cosets"): on a subspace `W` of the `0`-forms invariant under the compression and
under `D^*D`, on which `Σ` vanishes, `D^*D + Σ = D^*D`; where the compressed `D^*D + Σ` is
invertible, its compressed inverse is the compressed Drazin inverse of `D^*D` on `W`
(`CompressedInverse.cinv_apply_eq_cdrazin_apply_of_eqOn`), so that `φ̃ A = φ A` when
`D^* A ∈ W`.  On the torus, with a configuration invariant under a group of translations, the
`0`-forms whose average over the group is `0` are such a subspace. -/
theorem gaugeParameterReg_apply_eq_gaugeParameter_apply {W : Submodule ℂ F0}
    (hPW : ∀ l ∈ W, piF0 hG d.ΩD l ∈ W)
    (hTW : ∀ l ∈ W, Ds1L (aC S) d.U (D0L (aC S) d.U l) ∈ W)
    (hsum : ∀ l ∈ W, SequenceOperators.sumConst l = 0)
    (hK : IsUnit (ckern (piF0 hG d.ΩD)
      (Ds1L (aC S) d.U ∘ₗ D0L (aC S) d.U + SequenceOperators.sumConst)))
    {A : F1} (hA : Ds1L (aC S) d.U A ∈ W) :
    d.gaugeParameterReg hG A = d.gaugeParameter hG A :=
  cinv_apply_eq_cdrazin_apply_of_eqOn (piF0_idem hG d.ΩD) hK hPW
    (fun l hl ↦ by simpa [hsum l hl] using hTW l hl) (fun l hl ↦ by simpa using hTW l hl)
    (fun l hl _ ↦ by simp [hsum l hl]) hA

/-- **`G₁(U, J(U)) = G₁` with the regular gauge parameter** (Supplement `S-eq:g-one-inverse`):
at a configuration in `G^c` and its current, the compressed `G₁(U, J(U))⁻¹` built with `φ̃` is
the compressed `Δ_𝖺 - Δ'_π - Δ^{(2)}_π`. -/
theorem ckern_stepG1InvWith_gaugeParameterReg_current (hU : ∀ μ x, d.U μ x ∈ G.complexified)
    (hJ : d.J = current (aC S) hG d.U) :
    ckern (piF1 hG d.ΩD) (d.stepG1InvWith hG (d.gaugeParameterReg hG) d.J) =
      ckern (piF1 hG d.ΩD) (DA S hG d - DeltaPi S hG d - Delta2pi S hG d) :=
  ckern_stepG1InvWith_current hU gaugeParameterReg_mem_lieC hJ

end Data

end PairConcrete

end CoreLean
