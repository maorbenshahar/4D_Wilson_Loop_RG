import CoreLean.WilsonLoop.Core.HessianBondStencil
import CoreLean.WilsonLoop.ForMathlib.Analysis.Calculus.Deriv.Mul

/-!
# The derivative of the quadratic form of the Hessian on a plaquette at `U = 1`

Core `def:hessian`, `eq:hessian-form`; Supplement `S-lem:naive-continuum` ("Linear parts").  The
summand of the quadratic form of the Hessian at one plaquette (`plaqHessForm`),

`q(u; α, α') = tr(F' F) + tr(½ (F F' + F' F)(Re U_p - 1)) + i tr(C_p(α, α') Im U_p)`,

is differentiated along a curve `t ↦ u(t)` of values on the four bonds of the plaquette through
`u(t₀) = 1`, with the tangent `A_j = u_j'(t₀)` on the bond `j`.  At `u = 1`:

* the twists `Ad(u₀)`, `Ad(u₃)` of the curvature `F = Ad(u₀) α₁ - α₃ - Ad(u₃) α₂ + α₀` (`plaqD1`)
  have the derivatives `[A₀, ·]`, `[A₃, ·]` (`hasDerivAt_Ad_of_eq_one`,
  `hasDerivAt_plaqD1_of_eq_one`);
* the holonomy `U_p = u₀ u₁ u₂⁻¹ u₃⁻¹` (`plaqHol`) has the derivative `A₀ + A₁ - A₂ - A₃`
  (`hasDerivAt_plaqHol_of_eq_one`), so that `Re U_p - 1` vanishes to second order
  (`hasDerivAt_reW_of_eq_one`) and `Im U_p` has the derivative `-i(A₀ + A₁ - A₂ - A₃)`
  (`hasDerivAt_imW_of_eq_one`).

Hence the derivative of `q(u(t); α, α')` at `t₀` is (`hasDerivAt_plaqHessForm_of_eq_one`)

`tr(F'₀ δF + δF' F₀) + tr(C_p(α, α')|_{u=1} (A₀ + A₁ - A₂ - A₃))`,

with `F₀ = α₀ + α₁ - α₂ - α₃` the curvature at `u = 1` and `δF = [A₀, α₁] - [A₃, α₂]`
(`plaqHessFormDeriv`).  Along the exponential chart `t ↦ e^{itβ}` the tangent is `A = iβ`
(`LieSpace.hasDerivAt_coe_expChart_smul`), which gives the derivative at `0` of the coefficients
`C_{kl}(e^{iβ})` of the stencil of the level Hessian against two vectors of `𝔤`
(`inner_fderiv_plaqHessOp_plaqExpChart_zero_apply`).

## Main definitions

* `plaqHessFormDeriv A α α'`: the derivative of `q(u; α, α')` at `u = 1` in the tangent direction
  `A`.

## Main statements

* `LieSpace.hasDerivAt_coe_expChart_smul`: `d/dt e^{itZ}|_{t=0} = iZ`.
* `hasDerivAt_Ad_of_eq_one`, `hasDerivAt_plaqD1_of_eq_one`, `hasDerivAt_plaqHol_of_eq_one`,
  `hasDerivAt_reW_of_eq_one`, `hasDerivAt_imW_of_eq_one`: the derivatives of the pieces of `q` at
  `u = 1`.
* `hasDerivAt_plaqHessForm_of_eq_one`: the derivative of `q` along a curve through `u = 1`;
  `hasDerivAt_plaqHessForm_plaqExpChart_smul`: along the exponential chart.
* `inner_fderiv_plaqHessOp_plaqExpChart_zero_apply`: the derivative at `β = 0` of
  `β ↦ C_{kl}(e^{iβ})`, read against two vectors of `𝔤`.

## Implementation notes

The statements about curves of matrices use the operator norm of `Matrix.Norms.L2Operator`, as
in `HessianBondStencil.lean`; the derivatives do not depend on the norm.  The factors `Re U_p - 1`
and `Im U_p` vanish at `u = 1`, so the other factor of each product need only be continuous
(`ContinuousAt.hasDerivAt_mul_of_eq_zero`).  The evaluation on single bonds, with the signs of the
plaquette, is in `HessianPlaquetteVertex.lean` (`plaqHessFormDeriv_single`).

## References

* Core `def:hessian`, `eq:hessian-form`.
* Supplement `S-lem:naive-continuum`.
-/

open Filter Function
open scoped Topology Matrix.Norms.L2Operator RealInnerProductSpace

noncomputable section

namespace CoreLean.GaugeGroup.LieSpace

variable {N : ℕ} {G : GaugeGroup N} {hG : G.LieInput}

/-- **The derivative of the exponential chart at `0`**: `d/dt e^{itZ}|_{t=0} = iZ`, as a curve of
matrices (`expChart`, `coe_expChart_smul`). -/
theorem hasDerivAt_coe_expChart_smul (Z : LieSpace hG) :
    HasDerivAt (fun t : ℝ ↦ (((expChart (t • Z) : G.carrier) : (Matrix (Fin N) (Fin N) ℂ)ˣ) :
      Matrix (Fin N) (Fin N) ℂ)) (Complex.I • val Z) 0 := by
  have h := hasDerivAt_exp_smul_const (𝕂 := ℝ) (Complex.I • val Z) 0
  simp only [zero_smul, NormedSpace.exp_zero, one_mul] at h
  refine h.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ ?_)
  dsimp only
  rw [coe_expChart_smul, expU_val, mul_comm, ← smul_smul, Complex.coe_smul]

end CoreLean.GaugeGroup.LieSpace

namespace CoreLean.WilsonLoop

open _root_.CoreLean.GaugeGroup

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-! ### The pieces of the form at `u = 1` -/

section One

/-- The curvature of a plaquette at `u = 1`: `F = α₀ + α₁ - α₂ - α₃`. -/
@[simp]
theorem plaqD1_one (α : Fin 4 → Mat) : plaqD1 1 α = α 0 + α 1 - α 2 - α 3 := by
  simp only [plaqD1, Pi.one_apply, Ad_one]
  abel

/-- The exponents of a plaquette at `u = 1`: `(α₀, α₁, -α₂, -α₃)`. -/
theorem plaqExp_one (α : Fin 4 → Mat) : plaqExp 1 α = ![α 0, α 1, -α 2, -α 3] := by
  simp [plaqExp]

@[simp]
theorem plaqHol_one : plaqHol (1 : Fin 4 → GLN) = 1 := by
  simp [plaqHol]

end One

/-! ### Derivatives along a curve through `u = 1` -/

section Deriv

variable {t₀ : ℝ}

/-- **The derivative of a twist at `1`**: along a curve `t ↦ u(t)` of invertible matrices with
`u(t₀) = 1` and tangent `A`, `d/dt Ad(u(t)) Y|_{t₀} = [A, Y]` (`brk`). -/
theorem hasDerivAt_Ad_of_eq_one {u : ℝ → GLN} {A : Mat} (hu1 : u t₀ = 1)
    (hu : HasDerivAt (fun t ↦ (u t : Mat)) A t₀) (Y : Mat) :
    HasDerivAt (fun t ↦ Ad (u t) Y) (brk A Y) t₀ := by
  convert (hu.mul_const Y).fun_mul hu.val_units_inv using 1
  · rfl
  · simp [hu1, brk, sub_eq_add_neg]

variable {u : ℝ → Fin 4 → (Matrix (Fin N) (Fin N) ℂ)ˣ} {A : Fin 4 → Matrix (Fin N) (Fin N) ℂ}

/-- **The derivative of the curvature of a plaquette at `u = 1`**: along a curve through `u = 1`
with tangent `A`, the twists `Ad(u₀)`, `Ad(u₃)` of `F = Ad(u₀) α₁ - α₃ - Ad(u₃) α₂ + α₀`
(`plaqD1`) give `δF = [A₀, α₁] - [A₃, α₂]`. -/
theorem hasDerivAt_plaqD1_of_eq_one (hu1 : u t₀ = 1)
    (hu : ∀ j, HasDerivAt (fun t ↦ (u t j : Mat)) (A j) t₀) (α : Fin 4 → Mat) :
    HasDerivAt (fun t ↦ plaqD1 (u t) α) (brk (A 0) (α 1) - brk (A 3) (α 2)) t₀ := by
  have h j := hasDerivAt_Ad_of_eq_one (congrFun hu1 j) (hu j)
  convert ((h 0 (α 1)).sub_const (α 3)).fun_sub ((h 3 (α 2)).sub_const (α 0)) using 1
  rfl

/-- **The derivative of the holonomy of a plaquette at `u = 1`**: along a curve through `u = 1`
with tangent `A`, `U_p = u₀ u₁ u₂⁻¹ u₃⁻¹` (`plaqHol`) has the derivative `A₀ + A₁ - A₂ - A₃`. -/
theorem hasDerivAt_plaqHol_of_eq_one (hu1 : u t₀ = 1)
    (hu : ∀ j, HasDerivAt (fun t ↦ (u t j : Mat)) (A j) t₀) :
    HasDerivAt (fun t ↦ (plaqHol (u t) : Mat)) (A 0 + A 1 - A 2 - A 3) t₀ := by
  have h := ((((hu 0).fun_mul (hu 1)).fun_mul (hu 2).val_units_inv).fun_mul
    (hu 3).val_units_inv)
  simp only [hu1, Pi.one_apply, inv_one, Units.val_one, one_mul, mul_one] at h
  convert h using 1
  · funext t
    simp [plaqHol]
  · abel

/-- **`Re W - 1` vanishes to second order at `W = 1`**: along a curve of invertible matrices
through `W(t₀) = 1`, `Re W = ½ (W + W⁻¹)` (`reW`) has the derivative `0` at `t₀`. -/
theorem hasDerivAt_reW_of_eq_one {W : ℝ → GLN} {B : Mat} (hW1 : W t₀ = 1)
    (hW : HasDerivAt (fun t ↦ (W t : Mat)) B t₀) :
    HasDerivAt (fun t ↦ reW (W t)) 0 t₀ := by
  have h := (hW.add hW.val_units_inv).const_smul (1 / 2 : ℂ)
  simp only [hW1, inv_one, Units.val_one, one_mul, mul_one, add_neg_cancel, smul_zero] at h
  convert h using 1
  · rfl

/-- **`Im W` to first order at `W = 1`**: along a curve of invertible matrices through
`W(t₀) = 1` with tangent `B`, `Im W = (2i)⁻¹ (W - W⁻¹)` (`imW`) has the derivative `-iB` at `t₀`. -/
theorem hasDerivAt_imW_of_eq_one {W : ℝ → GLN} {B : Mat} (hW1 : W t₀ = 1)
    (hW : HasDerivAt (fun t ↦ (W t : Mat)) B t₀) :
    HasDerivAt (fun t ↦ imW (W t)) (-(Complex.I • B)) t₀ := by
  have h := (hW.sub hW.val_units_inv).const_smul (1 / (2 * Complex.I))
  simp only [hW1, inv_one, Units.val_one, one_mul, mul_one, sub_neg_eq_add] at h
  convert h using 1
  · rfl
  · rw [← two_smul ℂ B, smul_smul, ← neg_smul]
    congr 1
    field_simp
    rw [Complex.I_sq]
    ring

/-- `(B, B') ↦ C_p(B, B')`, upstream's symmetrised commutator form of the exponents of a
plaquette (`commPBil`), is continuous. -/
theorem continuous_commPBil :
    Continuous fun B : (Fin 4 → Mat) × (Fin 4 → Mat) ↦ CoreLean.commPBil B.1 B.2 := by
  simp only [CoreLean.commPBil, plaqPairs, brk, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, add_zero]
  fun_prop

/-- **The derivative of the quadratic form of the Hessian on a plaquette at `u = 1`** in the
tangent direction `A` (Core `def:hessian`, `eq:hessian-form`):
`tr(F'₀ δF + δF' F₀) + tr(C_p(α, α')|_{u=1} (A₀ + A₁ - A₂ - A₃))`, with the curvatures
`F₀ = F(α)`, `F'₀ = F(α')` at `u = 1` (`plaqD1`), their derivatives `δF = [A₀, α₁] - [A₃, α₂]`
and `δF'`, the exponents at `u = 1` (`plaqExp`), and the derivative `A₀ + A₁ - A₂ - A₃` of the
holonomy (`hasDerivAt_plaqHessForm_of_eq_one`).  The term with `Re U_p - 1` does not contribute;
the term `i tr(C_p Im U_p)` contributes through `Im U_p = -i(A₀ + A₁ - A₂ - A₃) + O(t²)`. -/
def plaqHessFormDeriv (A α α' : Fin 4 → Mat) : ℂ :=
  ntr (plaqD1 1 α' * (brk (A 0) (α 1) - brk (A 3) (α 2)) +
      (brk (A 0) (α' 1) - brk (A 3) (α' 2)) * plaqD1 1 α) +
    ntr (CoreLean.commPBil (plaqExp 1 α) (plaqExp 1 α') * (A 0 + A 1 - A 2 - A 3))

/-- **The derivative of the quadratic form of the Hessian on a plaquette along a curve through
`u = 1`** (Core `def:hessian`, `eq:hessian-form`): if `u(t₀) = 1` and `t ↦ u_j(t)` has the
derivative `A_j` at `t₀` on each bond `j`, then `t ↦ q(u(t); α, α')` (`plaqHessForm`) has the
derivative `plaqHessFormDeriv A α α'` at `t₀`. -/
theorem hasDerivAt_plaqHessForm_of_eq_one (hu1 : u t₀ = 1)
    (hu : ∀ j, HasDerivAt (fun t ↦ (u t j : Mat)) (A j) t₀) (α α' : Fin 4 → Mat) :
    HasDerivAt (fun t ↦ plaqHessForm (u t) α α') (plaqHessFormDeriv A α α') t₀ := by
  have hntr {f : ℝ → Mat} {f' : Mat} (hf : HasDerivAt f f' t₀) :
      HasDerivAt (fun t ↦ ntr (f t)) (ntr f') t₀ := by
    convert ((ntrL (N := N)).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t₀ hf using 1
    · funext t
      simp [ntrL_apply]
    · simp [ntrL_apply]
  have hD := hasDerivAt_plaqD1_of_eq_one hu1 hu
  have hH := hasDerivAt_plaqHol_of_eq_one hu1 hu
  have hH1 : plaqHol (u t₀) = 1 := by rw [hu1, plaqHol_one]
  -- the curvature term
  have h₁ := hntr ((hD α').fun_mul (hD α))
  have hc : ContinuousAt (fun t ↦ (2 : ℂ)⁻¹ • (plaqD1 (u t) α * plaqD1 (u t) α' +
      plaqD1 (u t) α' * plaqD1 (u t) α)) t₀ :=
    ((((hD α).fun_mul (hD α')).fun_add ((hD α').fun_mul (hD α))).const_smul
      (2 : ℂ)⁻¹).continuousAt
  -- the term with `Re U_p - 1`, which vanishes to second order
  have hre1 : reW (plaqHol (u t₀)) - 1 = 0 := by
    rw [hH1, reW, sub_eq_zero, inv_one, Units.val_one, ← two_smul ℂ (1 : Mat), smul_smul]
    norm_num
  have h₂ := hntr (hc.hasDerivAt_mul_of_eq_zero
    ((hasDerivAt_reW_of_eq_one hH1 hH).sub_const 1) hre1)
  -- the commutator term, against `Im U_p`
  have hE (α : Fin 4 → Mat) (k : Fin 4) : ContinuousAt (fun t ↦ plaqExp (u t) α k) t₀ := by
    fin_cases k
    · exact continuousAt_const
    · exact (hasDerivAt_Ad_of_eq_one (congrFun hu1 0) (hu 0) _).continuousAt
    · exact (hasDerivAt_Ad_of_eq_one (congrFun hu1 3) (hu 3) _).continuousAt
    · exact continuousAt_const
  have h₃ := (hntr (ContinuousAt.hasDerivAt_mul_of_eq_zero
    (continuous_commPBil.continuousAt.comp
      ((continuousAt_pi.2 (hE α)).prodMk (continuousAt_pi.2 (hE α'))))
    (hasDerivAt_imW_of_eq_one hH1 hH) (by rw [hH1, imW_one]))).const_mul Complex.I
  convert h₁.add (h₂.add h₃) using 1
  · funext t
    rw [plaqHessForm_apply]
    rfl
  · have h0 : ntr (0 : Mat) = 0 := by simp [ntr]
    simp only [plaqHessFormDeriv, hu1, comp_apply, mul_zero, h0, zero_add, ntr_neg,
      Matrix.mul_smul, ntr_smul, ← mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, one_mul, neg_mul]
    rw [add_comm (plaqD1 1 α' * _)]

end Deriv

/-! ### Along the exponential chart -/

section ExpChart

variable {G : GaugeGroup N} (hG : G.LieInput)

/-- **The derivative of the quadratic form of the Hessian on a plaquette along the exponential
chart** (Core `def:hessian`, `eq:hessian-form`): along `t ↦ e^{itβ}` (`plaqExpChart`), whose
tangent at `0` is `iβ` (`LieSpace.hasDerivAt_coe_expChart_smul`), the derivative of
`q(e^{itβ}; α, α')` at `0` is `plaqHessFormDeriv (iβ) α α'`. -/
theorem hasDerivAt_plaqHessForm_plaqExpChart_smul (β : Fin 4 → LieSpace hG)
    (α α' : Fin 4 → Mat) :
    HasDerivAt (fun t : ℝ ↦ plaqHessForm (plaqExpChart hG (t • β)) α α')
      (plaqHessFormDeriv (fun j ↦ Complex.I • LieSpace.val (β j)) α α') 0 :=
  hasDerivAt_plaqHessForm_of_eq_one (funext fun j ↦ by simp)
    (fun j ↦ LieSpace.hasDerivAt_coe_expChart_smul (β j)) α α'

/-- **The derivative at `0` of the coefficients of the Hessian on a plaquette** (Core
`def:hessian`, `eq:hessian-form`): in the direction `β` of the field on the bonds, the derivative of
`β ↦ C_{kl}(e^{iβ})` (`plaqHessOp`, `plaqExpChart`) at `0`, applied to `Y` and read against `Z`,
is the real part of the derivative of the form `q` at `u = 1` in the direction `iβ`, at
`Y e_l` and `Z e_k` (`plaqHessFormDeriv`). -/
theorem inner_fderiv_plaqHessOp_plaqExpChart_zero_apply (k l : Fin 4) (β : Fin 4 → LieSpace hG)
    (Y Z : LieSpace hG) :
    ⟪fderiv ℝ (fun β ↦ plaqHessOp hG k l (plaqExpChart hG β)) 0 β Y, Z⟫ =
      (plaqHessFormDeriv (fun j ↦ Complex.I • LieSpace.val (β j))
        (Pi.single l (LieSpace.val Y)) (Pi.single k (LieSpace.val Z))).re := by
  set F := fun β ↦ plaqHessOp hG k l (plaqExpChart hG β)
  have hF : HasFDerivAt F (fderiv ℝ F 0) 0 :=
    ((contDiffAt_plaqHessOp (n := 1) hG k l 0).differentiableAt one_ne_zero).hasFDerivAt
  have hline : HasDerivAt (fun t : ℝ ↦ t • β) β 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const β
  have h₁ : HasDerivAt (fun t : ℝ ↦ ⟪F (t • β) Y, Z⟫) ⟪fderiv ℝ F 0 β Y, Z⟫ 0 := by
    have h := ((hF.comp_hasDerivAt_of_eq (0 : ℝ) hline (by simp)).clm_apply
      (hasDerivAt_const (0 : ℝ) Y)).inner ℝ (hasDerivAt_const (0 : ℝ) Z)
    simpa using h
  have h₂ : HasDerivAt (fun t : ℝ ↦ ⟪F (t • β) Y, Z⟫)
      (plaqHessFormDeriv (fun j ↦ Complex.I • LieSpace.val (β j))
        (Pi.single l (LieSpace.val Y)) (Pi.single k (LieSpace.val Z))).re 0 := by
    simp only [F, inner_plaqHessOp_apply]
    exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
      (hasDerivAt_plaqHessForm_plaqExpChart_smul hG β _ _)
  exact h₁.unique h₂

end ExpChart

end CoreLean.WilsonLoop
