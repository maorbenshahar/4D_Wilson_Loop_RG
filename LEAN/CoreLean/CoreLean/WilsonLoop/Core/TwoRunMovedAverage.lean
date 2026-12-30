module

public import CoreLean.RelAvgLie
public import CoreLean.RelativeAverageKernelsUniform
public import CoreLean.RetainedAdmissibleReal
public import CoreLean.WilsonLoop.Core.AverageOrderMoved
public import CoreLean.WilsonLoop.Core.BlockBoxes
public import CoreLean.WilsonLoop.Core.SequenceSecondOrder
public import CoreLean.WilsonLoop.Core.TwoRunAverages
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Calculus.FDeriv.Equiv

/-!
# One moved average and the shift of the constraint

Supplement `lem:moved-average`, `eq:moved-average-field`, in the torus setting of
`def:two-run-step`. Run B starts one step below run A. We read the common lattice at order
`j + 1` of B as the lattice at order `j` of A by `nn_succ_succ`.

* `firstMovedField` and `firstRemainder` are the dimensionful fields `Y` and `r₁`.
* `Bseq_succ_firstAverage` shifts the dimensionless recursion (Core
  `def:relative-average-order`). Dividing by the common spacing gives the identities for
  the constraint and its remainder (Core `def:constraint-field`).
* `levelC2_succ_firstAverage` gives the bilinear second-order identity. Only here do the
  algebraic identities need analyticity at zero.
* `exists_movedAverageAt` supplies a common radius for the moved configuration, reality
  and the first two estimates, uniform in the direction and independent of the torus.
-/

@[expose] public section

noncomputable section

open Filter
open scoped Topology Matrix.Norms.L2Operator

namespace CoreLean

open MultiscaleAverages RelativeAverage RemainderLink PairConcrete

variable {N h m k : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

namespace MultiscaleAverages

variable (U : Config N (nn h m (k + 1) 0)) (a : ℂ) (X : Form1 N (nn h m (k + 1) 0))

/-- The first field `Y(X)` in Supplement `eq:moved-average-field`, at fine spacing `a`. -/
def firstMovedField : Form1 N (nn h m k 0) :=
  (((2 * h + 1 : ℕ) : ℂ) * a)⁻¹ •
    Form1.castₗ (nn_succ_succ h m k 0) (Phi h m (k + 1) 0 U (a • X))

/-- The first remainder `r₁(X)` in Supplement `eq:moved-average-field`. -/
def firstRemainder : Form1 N (nn h m k 0) :=
  (((2 * h + 1 : ℕ) : ℂ) * a)⁻¹ • Form1.castₗ (nn_succ_succ h m k 0)
    (fun μ y ↦ Crem U (a • X) (up h m (k + 1) 0 y) μ h)

theorem firstMovedField_apply (μ : Fin 4) (y : Site (nn h m (k + 1) 1)) :
    firstMovedField U a X μ (y.cast (nn_succ_succ h m k 0)) =
      (((2 * h + 1 : ℕ) : ℂ) * a)⁻¹ • relLog U (a • X) (up h m (k + 1) 0 y) μ h := by
  rw [firstMovedField, Pi.smul_apply, Pi.smul_apply, Form1.castₗ_apply,
    Form1.cast_apply_cast, Phi]

theorem firstRemainder_apply (μ : Fin 4) (y : Site (nn h m (k + 1) 1)) :
    firstRemainder U a X μ (y.cast (nn_succ_succ h m k 0)) =
      (((2 * h + 1 : ℕ) : ℂ) * a)⁻¹ • Crem U (a • X) (up h m (k + 1) 0 y) μ h := by
  rw [firstRemainder, Pi.smul_apply, Pi.smul_apply, Form1.castₗ_apply, Form1.cast_apply_cast]

@[simp] theorem firstMovedField_zero : firstMovedField U a 0 = 0 := by
  funext μ y
  rw [firstMovedField, Pi.smul_apply, Pi.smul_apply, Form1.castₗ_apply, Form1.cast_apply_eq,
    smul_zero, Phi, relLog_zero, smul_zero]
  rfl

@[simp] theorem firstRemainder_zero : firstRemainder U a 0 = 0 := by
  funext μ y
  rw [firstRemainder, Pi.smul_apply, Pi.smul_apply, Form1.castₗ_apply, Form1.cast_apply_eq,
    smul_zero, Crem_zero, smul_zero]
  rfl

/-- The dimensionless first field of Supplement `eq:moved-average-field`. -/
theorem smul_firstMovedField (ha : a ≠ 0) :
    (((2 * h + 1 : ℕ) : ℂ) * a) • firstMovedField U a X =
      Form1.castₗ (nn_succ_succ h m k 0) (Phi h m (k + 1) 0 U (a • X)) :=
  smul_inv_smul₀ (mul_ne_zero (Lc_ne h) ha) _

/-- The dimensionless first remainder of Supplement `eq:moved-average-field`. -/
theorem smul_firstRemainder (ha : a ≠ 0) :
    (((2 * h + 1 : ℕ) : ℂ) * a) • firstRemainder U a X =
      Form1.castₗ (nn_succ_succ h m k 0)
        (fun μ y ↦ Crem U (a • X) (up h m (k + 1) 0 y) μ h) :=
  smul_inv_smul₀ (mul_ne_zero (Lc_ne h) ha) _

/-- Supplement `eq:moved-average-field` from Core `eq:linear-part` at the fine spacing. -/
theorem firstMovedField_eq (ha : a ≠ 0) :
    firstMovedField U a X = firstQ U X + firstRemainder U a X := by
  apply smul_right_injective _ (mul_ne_zero (Lc_ne h) ha)
  dsimp only
  rw [smul_firstMovedField U a X ha, smul_add, smul_firstRemainder U a X ha, firstQ_apply,
    ← map_smul, ← map_add]
  congr 1
  funext μ y
  rw [Phi, linear_part, Pi.add_apply, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, Qstep_apply,
    map_smul, smul_smul]

/-- One logarithmic step commutes with the identification of shared lattices
(Core `def:relative-average-order`). -/
theorem castₗ_Phi_succ (j : ℕ) (V : Config N (nn h m (k + 1) (j + 1)))
    (B : Form1 N (nn h m (k + 1) (j + 1))) :
    Form1.castₗ (nn_succ_succ h m k (j + 1)) (Phi h m (k + 1) (j + 1) V B) =
      Phi h m k j (V.cast (nn_succ_succ h m k j)) (Form1.castₗ (nn_succ_succ h m k j) B) := by
  have key : ∀ {n₀ n₀' n₁ n₁' : ℕ} [NeZero n₀] [NeZero n₀'] (e₀ : n₀ = n₀') (e₁ : n₁ = n₁')
      (W : Config N n₀) (A : Form1 N n₀),
      Form1.cast e₁ (fun μ (y : Site n₁) ↦ relLog W A
        (fun ν ↦ (((2 * h + 1) * (y ν).val : ℕ) : ZMod n₀)) μ h) =
      fun μ (y : Site n₁') ↦ relLog (W.cast e₀) (Form1.cast e₀ A)
        (fun ν ↦ (((2 * h + 1) * (y ν).val : ℕ) : ZMod n₀')) μ h := by
    intro n₀ n₀' n₁ n₁' _ _ e₀ e₁ W A
    subst e₀ e₁
    rfl
  exact key _ _ V B

end MultiscaleAverages

namespace PairConcrete

variable (inN : (Matrix (Fin N) (Fin N) ℂ)ˣ → Prop)
  (log : (Matrix (Fin N) (Fin N) ℂ)ˣ → Matrix (Fin N) (Fin N) ℂ)

/-- The iterate at a shared order, in dimensionless units (Supplement `lem:moved-average`(ii)).
The recursion alone suffices, even for a general background averaging rule. -/
theorem Bseq_succ_firstAverage (U : Config N (nn h m (k + 1) 0))
    (B : Form1 N (nn h m (k + 1) 0)) (j : ℕ) :
    Form1.castₗ (nn_succ_succ h m k j) (Bseq h m (k + 1) inN log U B (j + 1)) =
      Bseq h m k inN log (firstAverage inN log U)
        (Form1.castₗ (nn_succ_succ h m k 0) (Phi h m (k + 1) 0 U B)) j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    change Form1.castₗ _ (Phi h m (k + 1) (j + 1) (Mpow h m (k + 1) inN log U (j + 1))
      (Bseq h m (k + 1) inN log U B (j + 1))) = _
    rw [castₗ_Phi_succ, Mpow_succ_cast, ih]
    rfl

/-- Core `def:constraint-field`(i), on the full lattice at order `j` with initial spacing `a`. -/
def levelRelativeAverage (U : Config N (nn h m k 0)) (a : ℂ) (j : ℕ)
    (X : Form1 N (nn h m k 0)) : Form1 N (nn h m k j) :=
  (((2 * h + 1 : ℕ) : ℂ) ^ j * a)⁻¹ • Bseq h m k inN log U (a • X) j

/-- Core `eq:sequence-average`, solved for the remainder on the full lattice at order `j`. -/
def levelRemainder (U : Config N (nn h m k 0)) (a : ℂ) (j : ℕ)
    (X : Form1 N (nn h m k 0)) : Form1 N (nn h m k j) :=
  levelRelativeAverage inN log U a j X - Qcomp h m k inN log U j X

variable (U : Config N (nn h m (k + 1) 0)) (a : ℂ) (j : ℕ) (X : Form1 N (nn h m (k + 1) 0))

/-- The identity `𝖷ᴮ(X) = 𝖷ᴬ(Y(X))` of Supplement `lem:moved-average`(ii). -/
theorem levelRelativeAverage_succ_firstAverage (ha : a ≠ 0) :
    Form1.castₗ (nn_succ_succ h m k j) (levelRelativeAverage inN log U a (j + 1) X) =
      levelRelativeAverage inN log (firstAverage inN log U) ((2 * h + 1 : ℕ) * a) j
        (firstMovedField U a X) := by
  rw [levelRelativeAverage, map_smul, Bseq_succ_firstAverage, levelRelativeAverage,
    smul_firstMovedField U a X ha, pow_succ, mul_assoc]

/-- The shift of the remainder, `𝖢ᴮ(X) = 𝖢ᴬ(Y(X)) + Qᴬr₁(X)`
(Supplement `lem:moved-average`(ii)), including the empty product of run A. -/
theorem levelRemainder_succ_firstAverage (ha : a ≠ 0) :
    Form1.castₗ (nn_succ_succ h m k j) (levelRemainder inN log U a (j + 1) X) =
      levelRemainder inN log (firstAverage inN log U) ((2 * h + 1 : ℕ) * a) j
        (firstMovedField U a X) +
      Qcomp h m k inN log (firstAverage inN log U) j (firstRemainder U a X) := by
  rw [levelRemainder, map_sub, levelRelativeAverage_succ_firstAverage inN log U a j X ha,
    castₗ_Qcomp_succ, levelRemainder, firstMovedField_eq U a X ha, map_add]
  abel

/-! ### Second-order parts -/

section Second

variable {inN log} {V : Config N (nn h m k 0)} {a : ℂ} {j : ℕ}

/-- The remainder on a full lattice is analytic at zero (Core `def:relative-average-order`). -/
theorem analyticAt_levelRemainder (hV : ∀ i < j, AnLevel (Mpow h m k inN log V i) h) (a : ℂ) :
    AnalyticAt ℂ (levelRemainder inN log V a j) 0 := by
  let s : Form1 N (nn h m k 0) →L[ℂ] Form1 N (nn h m k 0) := a • .id ℂ _
  have hB := (Bseq_analyticAt h m k inN log V j hV j le_rfl).comp_of_eq
    (s.analyticAt 0) (map_zero s)
  exact (hB.const_smul (c := (((2 * h + 1 : ℕ) : ℂ) ^ j * a)⁻¹)).sub
    ((LinearMap.toContinuousLinearMap (Qcomp h m k inN log V j)).analyticAt 0)

/-- The remainder has zero first derivative (Core `eq:composite-linear-part`). -/
theorem fderiv_levelRemainder_zero (ha : a ≠ 0)
    (hV : ∀ i < j, DiffLevel (Mpow h m k inN log V i) h) :
    fderiv ℂ (levelRemainder inN log V a j) 0 = 0 := by
  let s : Form1 N (nn h m k 0) →L[ℂ] Form1 N (nn h m k 0) := a • .id ℂ _
  let Q := LinearMap.toContinuousLinearMap (Qcomp h m k inN log V j)
  have hB := Bseq_hasFDerivAt h m k inN log V j hV j le_rfl
  rw [← map_zero s] at hB
  have hd := ((hB.comp 0 s.hasFDerivAt).const_smul
    (((2 * h + 1 : ℕ) : ℂ) ^ j * a)⁻¹).sub (Q.hasFDerivAt (x := 0))
  refine hd.fderiv.trans (sub_eq_zero.mpr ?_)
  ext W : 1
  change (((2 * h + 1 : ℕ) : ℂ) ^ j * a)⁻¹ •
    (((2 * h + 1 : ℕ) : ℂ) ^ j • Q (a • W)) = Q W
  rw [map_smul, smul_smul _ a, inv_smul_smul₀ (mul_ne_zero (pow_ne_zero _ (Lc_ne h)) ha)]

/-- The derivative of the first field at zero (Supplement `eq:moved-average-field`). -/
theorem _root_.CoreLean.MultiscaleAverages.hasFDerivAt_firstMovedField
    (ha : a ≠ 0) (hU : DiffLevel U h) :
    HasFDerivAt (firstMovedField U a) (LinearMap.toContinuousLinearMap (firstQ U)) 0 := by
  let s : Form1 N (nn h m (k + 1) 0) →L[ℂ] Form1 N (nn h m (k + 1) 0) := a • .id ℂ _
  let e := (Form1.castₗ (N := N) (nn_succ_succ h m k 0)).toContinuousLinearEquiv
  have hd := Phi_hasFDerivAt h m (k + 1) 0 hU
  rw [← map_zero s] at hd
  refine ((e.hasFDerivAt.comp 0 (hd.comp 0 s.hasFDerivAt)).const_smul
    (((2 * h + 1 : ℕ) : ℂ) * a)⁻¹).congr_fderiv ?_
  ext W : 1
  change (((2 * h + 1 : ℕ) : ℂ) * a)⁻¹ •
    e (((2 * h + 1 : ℕ) : ℂ) • Qstep h m (k + 1) 0 U (a • W)) = e (Qstep h m (k + 1) 0 U W)
  rw [map_smul, map_smul, map_smul, smul_smul _ a, inv_smul_smul₀ (mul_ne_zero (Lc_ne h) ha)]

/-- The regularity used when taking second-order parts in Supplement `lem:moved-average`(ii). -/
theorem _root_.CoreLean.MultiscaleAverages.analyticAt_firstMovedField
    (hU : AnLevel U h) (a : ℂ) :
    AnalyticAt ℂ (firstMovedField U a) 0 := by
  let s : Form1 N (nn h m (k + 1) 0) →L[ℂ] Form1 N (nn h m (k + 1) 0) := a • .id ℂ _
  let e := (Form1.castₗ (N := N) (nn_succ_succ h m k 0)).toContinuousLinearEquiv
  have hΦ := (Phi_analyticAt h m (k + 1) 0 hU).comp_of_eq (s.analyticAt 0) (map_zero s)
  exact ((e.toContinuousLinearMap.analyticAt _).comp hΦ).const_smul
    (c := (((2 * h + 1 : ℕ) : ℂ) * a)⁻¹)

end Second

/-- The bilinear second-order part of the remainder on a full lattice
(Supplement `lem:moved-average`(ii), Core `def:constraint-field`). -/
def levelC2 (V : Config N (nn h m k 0)) (a : ℂ) (j : ℕ) (X Z : Form1 N (nn h m k 0)) :
    Form1 N (nn h m k j) :=
  (2 : ℂ)⁻¹ • fderiv ℂ (fderiv ℂ (levelRemainder inN log V a j)) 0 X Z

open Lattices SequenceAverages SequenceIndex

/-- The dimensionless remainder of Core `def:relative-average-order` is the level remainder
multiplied by the spacing at the bond. -/
theorem Cseq_eq_levelRemainder (S : SeqDom) (V : Config N (SequenceAverages.N0 S))
    (c : LBond S) (A : Form1 N (SequenceAverages.N0 S)) :
    Cseq S inN log V c A = (c.ac : ℂ) •
      levelRemainder inN log V (aC S) c.1.1 A c.1.2.2 (crd S c.1.1 c.1.2.1) := by
  have hc : (c.ac : ℂ) ≠ 0 := by
    rw [ac_eq]
    exact mul_ne_zero (pow_ne_zero _ (Lc_ne _)) (aC_ne S)
  rw [Cseq, Lseq_apply, Qseq_apply]
  simp only [levelRemainder, levelRelativeAverage, Pi.sub_apply, Pi.smul_apply, smul_sub,
    ← ac_eq S c, smul_inv_smul₀ hc, remMap]

/-- Core `def:constraint-field` on a layer bond, with the factor `1/2` of `PairConcrete.C2`. -/
theorem C2_eq_levelC2 (S : SeqDom) (V : Config N (SequenceAverages.N0 S))
    (hV : ∀ i < S.k, AnLevel (Mpow (hS S) S.mT S.k inN log V i) (hS S))
    (c : LBond S) (A B : Form1 N (SequenceAverages.N0 S)) :
    C2 S inN log V A B c =
      levelC2 inN log V (aC S) c.1.1 A B c.1.2.2 (crd S c.1.1 c.1.2.1) := by
  let e : Form1 N (nn (hS S) S.mT S.k c.1.1) →L[ℂ] Mat :=
    (c.ac : ℂ) • (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ ↦ Mat)
      (crd S c.1.1 c.1.2.1)).comp (ContinuousLinearMap.proj (R := ℂ)
        (φ := fun _ : Fin 4 ↦ Site (nn (hS S) S.mT S.k c.1.1) → Mat) c.1.2.2)
  have hc : (c.ac : ℂ) ≠ 0 := by
    rw [ac_eq]
    exact mul_ne_zero (pow_ne_zero _ (Lc_ne _)) (aC_ne S)
  have he : Cseq S inN log V c = fun W ↦ e (levelRemainder inN log V (aC S) c.1.1 W) := by
    exact funext (Cseq_eq_levelRemainder inN log S V c)
  have h := analyticAt_levelRemainder (j := c.1.1) (fun i hi ↦ hV i (hi.trans_le c.2.1)) (aC S)
  rw [C2_eq_remainder_of_levels S inN log V hV, he,
    e.fderiv_fderiv_comp_left_apply h.contDiffAt]
  simp only [e, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply, levelC2, Pi.smul_apply, Complex.ofReal_mul,
    Complex.ofReal_ofNat, mul_inv, smul_smul, mul_assoc, inv_mul_cancel₀ hc, mul_one]

/-- **The shift of the second-order part** (Supplement `lem:moved-average`(ii)), polarised.
The diagonal `Z = X` gives the printed identity. -/
theorem levelC2_succ_firstAverage (ha : a ≠ 0) (hU : AnLevel U h)
    (hA : ∀ i < j, AnLevel (Mpow h m k inN log (firstAverage inN log U) i) h)
    (Z : Form1 N (nn h m (k + 1) 0)) :
    Form1.castₗ (nn_succ_succ h m k j) (levelC2 inN log U a (j + 1) X Z) =
      levelC2 inN log (firstAverage inN log U) ((2 * h + 1 : ℕ) * a) j (firstQ U X) (firstQ U Z) +
      Qcomp h m k inN log (firstAverage inN log U) j
        ((2 : ℂ)⁻¹ • fderiv ℂ (fderiv ℂ (firstRemainder U a)) 0 X Z) := by
  let b := ((2 * h + 1 : ℕ) : ℂ) * a
  let R := levelRemainder inN log (firstAverage inN log U) b j
  let Q := LinearMap.toContinuousLinearMap (Qcomp h m k inN log (firstAverage inN log U) j)
  let e := (Form1.castₗ (N := N) (nn_succ_succ h m k j)).toContinuousLinearEquiv
  have hY : ContDiffAt ℂ 2 (firstMovedField U a) 0 := (analyticAt_firstMovedField U hU a).contDiffAt
  have hr : ContDiffAt ℂ 2 (firstRemainder U a) 0 := by
    have hr' : firstRemainder U a = fun W ↦ firstMovedField U a W - firstQ U W := by
      funext W
      rw [firstMovedField_eq U a W ha, add_sub_cancel_left]
    rw [hr']
    exact hY.sub (LinearMap.toContinuousLinearMap (firstQ U)).contDiff.contDiffAt
  have hR : ContDiffAt ℂ 2 R (firstMovedField U a 0) := by
    rw [firstMovedField_zero]
    exact (analyticAt_levelRemainder hA b).contDiffAt
  -- The outer remainder has no linear term, so the Hessian of Y drops out.
  have hD := fderiv_fderiv_comp_apply hR hY X Z
  rw [firstMovedField_zero, (hasFDerivAt_firstMovedField U ha hU.diffLevel).fderiv,
    fderiv_levelRemainder_zero (mul_ne_zero (Lc_ne h) ha)
      (fun i hi ↦ (hA i hi).diffLevel), zero_apply, add_zero] at hD
  -- Transport the Hessian through the cast and use the exact shift.
  have he : e ∘ levelRemainder inN log U a (j + 1) =
      fun W ↦ (R ∘ firstMovedField U a) W + Q (firstRemainder U a W) :=
    funext fun W ↦ levelRemainder_succ_firstAverage inN log U a j W ha
  have hess := (ContinuousLinearEquiv.refl ℂ _).fderiv_fderiv_comp_comp_symm_apply e
    (levelRemainder inN log U a (j + 1)) 0 X Z
  change fderiv ℂ (fderiv ℂ (e ∘ levelRemainder inN log U a (j + 1))) 0 X Z =
    e (fderiv ℂ (fderiv ℂ (levelRemainder inN log U a (j + 1))) 0 X Z) at hess
  rw [he, fderiv_fderiv_add (g := fun W ↦ Q (firstRemainder U a W))
    (hR.comp 0 hY) (Q.contDiff.contDiffAt.comp 0 hr),
    add_apply, add_apply, hD, Q.fderiv_fderiv_comp_left_apply hr] at hess
  rw [levelC2, map_smul, levelC2, map_smul, ← smul_add]
  exact congrArg ((2 : ℂ)⁻¹ • ·) hess.symm

end PairConcrete

namespace MultiscaleAverages

open AverageHolo LatticeKappa LatticePaths RegularAverages BlockHolonomies

/-- The derivative at a bond of the rescaled remainder in Supplement
`eq:moved-average-field`, on the differentiability domain of Core `prop:relative-average`. -/
theorem hasFDerivAt_firstRemainder_apply (U : Config N (nn h m (k + 1) 0)) (a : ℂ)
    (X : Form1 N (nn h m (k + 1) 0)) (μ : Fin 4) (y : Site (nn h m (k + 1) 1))
    (hd : DifferentiableAt ℂ (fun B ↦ relLog U B (up h m (k + 1) 0 y) μ h) (a • X)) :
    HasFDerivAt (fun W ↦ firstRemainder U a W μ (y.cast (nn_succ_succ h m k 0)))
      ((((2 * h + 1 : ℕ) : ℂ) * a)⁻¹ •
        (fderiv ℂ (fun B ↦ Crem U B (up h m (k + 1) 0 y) μ h) (a • X)).comp
          (a • ContinuousLinearMap.id ℂ _)) X := by
  have hC : DifferentiableAt ℂ (fun W ↦ Crem U W (up h m (k + 1) 0 y) μ h) (a • X) :=
    hd.sub ((Qlin U _ μ h).differentiableAt.const_smul ((2 * h + 1 : ℕ) : ℂ))
  simp_rw [firstRemainder_apply]
  exact (hC.hasFDerivAt.comp X ((hasFDerivAt_id X).const_smul a)).const_smul
    (((2 * h + 1 : ℕ) : ℂ) * a)⁻¹

open Classical in
/-- The one-bond conclusions of Supplement `lem:moved-average`(i) and the first two bounds
of (iii). The background average uses the holomorphic rule of Core `eq:average-of-product`.
Here `a` and `t` denote `a_{-1}` and `a_n`. We retain the sharper factor `L⁻²` in the proof.
The derivative is evaluated on the bond before taking the supremum. -/
structure MovedAverageAt (G : GaugeGroup N) (U : Config N (nn h m (k + 1) 0))
    (a t : ℝ) (X : Form1 N (nn h m (k + 1) 0)) (μ : Fin 4) (y : Site (nn h m (k + 1) 1))
    (C₂ C₃ : ℝ) : Prop where
  move :
    firstAverage (fun _ ↦ True) (fun W ↦ LogM (W : Mat)) (moveC U ((a : ℂ) • X)) μ
        (y.cast (nn_succ_succ h m k 0)) =
      siteFactor U ((a : ℂ) • X) (up h m (k + 1) 0 y) h *
        expU (Complex.I • ((((2 * h + 1 : ℕ) : ℂ) * a) •
          firstMovedField U a X μ (y.cast (nn_succ_succ h m k 0)))) *
        firstAverage (fun _ ↦ True) (fun W ↦ LogM (W : Mat)) U μ (y.cast (nn_succ_succ h m k 0)) *
        (siteFactor U ((a : ℂ) • X) (cPlus (up h m (k + 1) 0 y) μ h) h)⁻¹
  complex : (∀ ν z, X ν z ∈ G.lieC) →
    firstMovedField U a X μ (y.cast (nn_succ_succ h m k 0)) ∈ G.lieC
  real : (∀ ν z, X ν z ∈ G.lie) →
    firstMovedField U a X μ (y.cast (nn_succ_succ h m k 0)) ∈ G.lie ∧
    siteFactor U ((a : ℂ) • X) (up h m (k + 1) 0 y) h ∈ G.carrier ∧
    siteFactor U ((a : ℂ) • X) (cPlus (up h m (k + 1) 0 y) μ h) h ∈ G.carrier
  norm_le :
    t * ‖firstRemainder U a X μ (y.cast (nn_succ_succ h m k 0))‖ ≤
      C₂ * (((2 * h + 1 : ℕ) : ℝ)⁻¹) ^ 2 * ((2 * h + 1 : ℕ) * a / t) *
        (t * ‖restrictBoxL (up h m (k + 1) 0 y) h μ X‖) ^ 2
  diff : DifferentiableAt ℂ
    (fun W ↦ firstRemainder U a W μ (y.cast (nn_succ_succ h m k 0))) X
  deriv_le : ∀ Z,
    t * ‖fderiv ℂ (fun W ↦ firstRemainder U a W μ (y.cast (nn_succ_succ h m k 0))) X Z‖ ≤
      C₃ * ((2 * h + 1 : ℕ) * a / t) * (t * ‖X‖) * (t * ‖Z‖)

/-- Rescaling the quadratic and derivative estimates in Supplement `lem:moved-average`(iii). -/
private theorem rescale_firstRemainder {l : ℕ} (hl : 0 < l) {a t C x z : ℝ} (ha : 0 < a)
    (ht : 0 < t) {M : Mat} (hM : ‖M‖ ≤ C * (a * x) * (a * z)) :
    t * ‖((l : ℂ) * a)⁻¹ • M‖ ≤ C * ((l : ℝ)⁻¹) ^ 2 * (l * a / t) * (t * x) * (t * z) := by
  rw [norm_smul, norm_inv, norm_mul, Complex.norm_natCast, Complex.norm_real,
    Real.norm_of_nonneg ha.le]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hM (by positivity)) ht.le).trans ?_
  exact le_of_eq (by field_simp)

/-- **One moved average**, Supplement `lem:moved-average`(i) and the first two estimates
of (iii). A common Core `prop:relative-average` radius works at every bond in the region
`R`. One can take `ω = α(a/t)²` from `def:two-run-step`(iv) within the common radius.
Only the plaquettes in the box of the bond are used. The torus condition includes
`m = 0` when run A has at least one averaging level. -/
theorem exists_movedAverageAt [NeZero N] (G : GaugeGroup N) (hG : IsClosed G.mats)
    (h : ℕ) (hh : 1 ≤ h) :
    ∃ c C₂ C₃ : ℝ, 0 < c ∧ 0 ≤ C₂ ∧ 0 ≤ C₃ ∧
      ∀ {m k : ℕ}, 1 ≤ m + k → ∀ (U : Config N (nn h m (k + 1) 0)), IsGField G U →
      ∀ (R : Set (Site (nn h m (k + 1) 0))) (ω : ℝ), PlaqBoundHS U R ω → ω ≤ c →
      ∀ (a t : ℝ), 0 < a → 0 < t → ∀ X : Form1 N (nn h m (k + 1) 0), ‖(a : ℂ) • X‖ < c →
      ∀ (μ : Fin 4) (y : Site (nn h m (k + 1) 1)),
        boxR (up h m (k + 1) 0 y) (loD h) (hiD h μ μ) ⊆ R → MovedAverageAt G U a t X μ y C₂ C₃ := by
  classical
  obtain ⟨c₁, hc₁, near⟩ := relAvg_near_uniform (N := N) h
  obtain ⟨c₂, _C₀, _C₁, C₂, C₃, hc₂, -, -, h₂, h₃, bound⟩ := relative_average_box_uniform (N := N) h
  obtain ⟨δ, hδ, site⟩ := RetainedGauge.siteFactor_mem_of_real G hG
  choose r hr real using relative_average_lie G hG h
  choose r' hr' cplx using relative_average_lieC G hG h
  choose d hd diff using relLog_core_differentiableAt (N := N) h
  -- There are only four directions, so we can shrink all the radii simultaneously.
  let L : ℝ := (2 * h + 1 : ℕ)
  have hL : 0 < L := by unfold L; positivity
  have hsmall (μ : Fin 4) : ∀ᶠ c : ℝ in 𝓝[>] 0, c ≤ r μ ∧ c ≤ r' μ ∧ c ≤ d μ := by
    filter_upwards [Ioo_mem_nhdsGT (hr μ), Ioo_mem_nhdsGT (hr' μ), Ioo_mem_nhdsGT (hd μ)]
      with c hr hr' hd using ⟨hr.2.le, hr'.2.le, hd.2.le⟩
  have hN : 0 < N := NeZero.pos N
  have hπ := Real.pi_pos
  have hs : ∀ᶠ c : ℝ in 𝓝[>] 0, 0 < c ∧ c ≤ c₁ ∧ c ≤ c₂ ∧
      c ≤ δ / (200 * Real.sqrt N * L ^ 2) ∧ c ≤ δ / (48 * Real.pi * L) ∧
      ∀ μ, c ≤ r μ ∧ c ≤ r' μ ∧ c ≤ d μ := by
    filter_upwards [Ioo_mem_nhdsGT hc₁, Ioo_mem_nhdsGT hc₂,
      Ioo_mem_nhdsGT (show 0 < δ / (200 * Real.sqrt N * L ^ 2) by positivity),
      Ioo_mem_nhdsGT (show 0 < δ / (48 * Real.pi * L) by positivity), eventually_all.2 hsmall]
      with c h₁ h₂ h₃ h₄ h₅ using ⟨h₁.1, h₁.2.le, h₂.2.le, h₃.2.le, h₄.2.le, h₅⟩
  obtain ⟨c, hc, hc₁', hc₂', hp, hb, hμ⟩ := hs.exists
  refine ⟨c, C₂, C₃ * (L⁻¹) ^ 2, hc, h₂, by positivity, ?_⟩
  intro m k hmk U hU R ω hP hω a t ha ht X hX μ y hy
  have hn : 4 * h + 4 ≤ nn h m (k + 1) 0 := by
    simpa only [nn, Nat.sub_zero, Nat.add_assoc] using
      four_mul_add_four_le_nn hh hmk (Nat.succ_pos 0)
  -- Apply Core `prop:relative-average` at zero background perturbation.
  let w := up h m (k + 1) 0 y
  let B := (a : ℂ) • X
  have hB : ‖restrictF B (InBoxB w h μ)‖ < c := (norm_restrictF_le B _).trans_lt hX
  have hbox := hP.mono hy hω
  have hz : ∀ ρ z, BoxBond w h μ ρ z → ‖(0 : Form1 N (nn h m (k + 1) 0)) ρ z‖ ≤ 0 :=
    fun _ _ _ ↦ norm_zero.le
  have hnear := near μ U hU.gauge hn w c 0 hc.le le_rfl hc₁' hc₁.le hbox 0 hz B
    (hB.trans_le hc₁')
  have hdiff := diff μ U hU.gauge hn w c 0 hc.le le_rfl (hμ μ).2.2 (hd μ).le hbox 0 hz B
    (hB.trans_le (hμ μ).2.2)
  have hbd := (bound μ U hU.gauge hn w c 0 hc.le le_rfl hc₂' hc₂.le hbox 0 hz B).2.2
    (hB.trans_le hc₂')
  rw [RelativeAverage.moveC_zero] at hnear hdiff hbd
  have hD := hasFDerivAt_firstRemainder_apply U a X μ y hdiff
  constructor
  · rw [firstAverage, Config.cast_apply_cast, Mcfg_LogM, firstAverage, Config.cast_apply_cast,
      Mcfg_LogM, firstMovedField_apply,
      smul_inv_smul₀ (mul_ne_zero (Lc_ne h) (Complex.ofReal_ne_zero.mpr ha.ne'))]
    exact avgM_moveC _ _ _ _ _ hnear
  · intro hcomplex
    let 𝔤 := G.lieCSubmodule (GaugeGroup.lieInput_of_isClosed hG)
    have hY := cplx μ U hU hn w c 0 hc.le le_rfl (hμ μ).2.1 (hr' μ).le hbox 0
      (fun _ _ ↦ 𝔤.zero_mem) hz B (fun ρ z ↦ 𝔤.smul_mem (a : ℂ) (hcomplex ρ z))
      (hB.trans_le (hμ μ).2.1)
    rw [RelativeAverage.moveC_zero] at hY
    rw [firstMovedField_apply]
    exact 𝔤.smul_mem _ hY
  · intro hreal
    have hBr : ∀ ρ z, B ρ z ∈ G.lie := fun ρ z ↦ G.smul_mem_lie (hreal ρ z) a
    have hY := real μ U hU hn w c 0 hc.le le_rfl (hμ μ).1 (hr μ).le hbox 0
      (fun _ _ ↦ G.zero_mem_lie) hz B hBr (hB.trans_le (hμ μ).1)
    rw [RelativeAverage.moveC_zero] at hY
    have hv (x) (hx : RegB x h ⊆ boxR w (loD h) (hiD h μ μ)) :
        siteFactor U B x h ∈ G.carrier :=
      site U hU B hBr x h hh (hbox.mono hx hp) fun ρ z _ _ ↦
        ((norm_le_pi_norm (B ρ) z).trans (norm_le_pi_norm B ρ)).trans (hX.le.trans hb)
    refine ⟨?_, hv w (regB_subset_boxR w μ), hv _ (regB_cPlus_subset_boxR w μ)⟩
    rw [firstMovedField_apply]
    simpa only [L, Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_natCast] using
      G.smul_mem_lie hY (L * a)⁻¹
  · rw [firstRemainder_apply, sq (t * _), ← mul_assoc]
    apply rescale_firstRemainder (by omega) ha ht
    have heq : ‖restrictF B (InBoxB w h μ)‖ = a * ‖restrictBoxL w h μ X‖ := by
      rw [← restrictBoxL_apply, show B = (a : ℂ) • X from rfl, map_smul, norm_smul,
        Complex.norm_real, Real.norm_of_nonneg ha.le]
    simpa only [heq, sq, mul_assoc] using hbd.1
  · exact hD.differentiableAt
  · intro Z
    rw [hD.fderiv]
    have hz' (W : Form1 N (nn h m (k + 1) 0)) :
        ‖restrictF ((a : ℂ) • W) (InBoxB w h μ)‖ ≤ a * ‖W‖ := by
      apply (norm_restrictF_le _ _).trans
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg ha.le]
    have hZ := (hbd.2 ((a : ℂ) • Z)).trans
      (mul_le_mul (mul_le_mul_of_nonneg_left (hz' X) h₃) (hz' Z) (norm_nonneg _) (by positivity))
    exact rescale_firstRemainder (l := 2 * h + 1) (by omega) ha ht hZ

variable {G : GaugeGroup N} {U : Config N (nn h m (k + 1) 0)} {a t C₂ C₃ : ℝ}
  {X : Form1 N (nn h m (k + 1) 0)}

open Classical in
/-- The looser `L²` bound printed in Supplement `lem:moved-average`(iii). -/
theorem MovedAverageAt.norm_le_sq {μ : Fin 4} {y : Site (nn h m (k + 1) 1)}
    (H : MovedAverageAt G U a t X μ y C₂ C₃) (ha : 0 < a) (ht : 0 < t) (hC : 0 ≤ C₂) :
    t * ‖firstRemainder U a X μ (y.cast (nn_succ_succ h m k 0))‖ ≤
      C₂ * ((2 * h + 1 : ℕ) : ℝ) ^ 2 * ((2 * h + 1 : ℕ) * a / t) *
        (t * ‖restrictBoxL (up h m (k + 1) 0 y) h μ X‖) ^ 2 := by
  have hl : (1 : ℝ) ≤ (2 * h + 1 : ℕ) := by exact_mod_cast (by omega : 1 ≤ 2 * h + 1)
  have hle := (inv_le_one_of_one_le₀ hl).trans hl
  refine H.norm_le.trans ?_
  gcongr

/-- The derivative estimate of Supplement `lem:moved-average`(iii), in the supremum norm. -/
theorem norm_fderiv_firstRemainder (H : ∀ μ y, MovedAverageAt G U a t X μ y C₂ C₃)
    (ht : 0 < t) (Z : Form1 N (nn h m (k + 1) 0)) :
    t * ‖fderiv ℂ (firstRemainder U a) X Z‖ ≤
      C₃ * ((2 * h + 1 : ℕ) * a / t) * (t * ‖X‖) * (t * ‖Z‖) := by
  have hd (μ : Fin 4) (y : Site (nn h m k 0)) :
      DifferentiableAt ℂ (fun W ↦ firstRemainder U a W μ y) X := by
    obtain ⟨z, rfl⟩ := Site.cast_surjective (nn_succ_succ h m k 0) y
    exact (H μ z).diff
  rw [← le_div_iff₀' ht, pi_norm_le_iff_of_nonempty]
  intro μ
  rw [pi_norm_le_iff_of_nonempty]
  intro y
  obtain ⟨z, rfl⟩ := Site.cast_surjective (nn_succ_succ h m k 0) y
  have hd' (ν : Fin 4) : DifferentiableAt ℂ (fun W ↦ firstRemainder U a W ν) X :=
    differentiableAt_pi.mpr (hd ν)
  change ‖fderiv ℂ (fun W ν ↦ firstRemainder U a W ν) X Z μ _‖ ≤ _
  rw [fderiv_pi hd', ContinuousLinearMap.pi_apply, fderiv_pi (hd μ),
    ContinuousLinearMap.pi_apply, le_div_iff₀' ht]
  exact (H μ z).deriv_le Z

end MultiscaleAverages
end CoreLean
