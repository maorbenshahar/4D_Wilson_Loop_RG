module

public import CoreLean.WilsonLoop.Core.BoundaryTransportLie
public import CoreLean.WilsonLoop.Core.TranslatedTransports
public import CoreLean.WilsonLoop.ForMathlib.Topology.MetricSpace.BiInvariant
public import CoreLean.WilsonLoop.GaugeGroup.AdUnitary

/-!
# The bond variable of a boundary field — its discrepancy along two runs

Let `h` be the boundary field at a bond `b = (x, x')` and `P = M^{i-1}(U)(b)` the average of the
configuration there. The boundary fields of two runs are compared through the bond variable
`Z = e^{-ih} P` (Supplement, `eq:frame-axial`). A step of the renormalisation group transforms it
as a gauge field, and an operation outside the components of its region does so after the
replacement of one average by another. If `s`, `s'` are the values at `x`, `x'` of the
transformation aligning the second run with the first, the discrepancy
`‖Z_A - s Z_B s'⁻¹‖` is therefore unchanged by a step, grows at an operation by the discrepancies
of the averages and of the transformations, and starts again inside a component. It is converted
to `‖h_A - Ad_s h_B‖` at the two ends of a branch only, so that the constant does not depend on the
number of moves (`eq:frame-error`).

## Main definitions

* `boundaryBond h P`: the bond variable `e^{-ih} P`.
* `opTwist T T' κ Z P C`: the bond variable `T κ Z P⁻¹ κ⁻¹ C T'⁻¹` after an operation.
* `GaugeGroup.toUnitary`: the gauge group in the unitary matrices, through which the estimates for
  unitary elements of a C⋆-ring are applied to its elements.

## Main statements

* `boundaryBond_boundaryTransport`, `boundaryBond_Ad_eq_opTwist`: the two lines of
  `eq:frame-axial`.
* `boundaryBond_boundaryValue`: `eq:outer-two`.
* `norm_step_twist_sub`, `norm_opTwist_sub_le`, `norm_restart_twist_sub_le`: the discrepancy of the
  bond variable at a step, at an operation and inside a component.
* `norm_step_anchor_sub`, `norm_anchor_sub_le`, `norm_Ad_inv_sub_Ad_mul_inv_le`: the discrepancy of
  the rotations, and the boundary fields in the coordinates of the integration variables.
* `norm_sub_Ad_le_of_boundaryBond`, `norm_boundaryBond_sub_le`: the conversion between `Z` and `h`.
* `norm_sub_Ad_le_add_sum`: `eq:frame-error`.

## Implementation notes

All estimates are at real arguments, where the configurations and the transformations are unitary.
The discrepancies of the averages and of the transformations enter as they are: the bound of
`‖κ_A s - s̄ κ_B‖` by the discrepancy of the averages on a block (from Core, `eq:argument-gauge`)
is not proved here.

## References

* Supplement (`BALABAN_SUPPLEMENT.tex`), `eq:frame-axial`, `eq:outer-two`, `eq:frame-error`.
* Core (`BALABAN_CORE.tex`), `lem:boundary-transport`, `eq:boundary-transport`,
  `eq:read-boundary-field`, `eq:covariant-boundary-field`.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- The inclusion of the gauge group into the unitary matrices. -/
def GaugeGroup.toUnitary (G : GaugeGroup N) : G.carrier →* _root_.unitary Mat where
  toFun g := ⟨(g : GLN), G.unitary g g.2⟩
  map_one' := rfl
  map_mul' _ _ := rfl

@[simp]
theorem GaugeGroup.coe_toUnitary (G : GaugeGroup N) (g : G.carrier) :
    (G.toUnitary g : Mat) = ((g : GLN) : Mat) := rfl

namespace WilsonLoop

open LatticePaths RelativeAverage

/-! ### The bond variable -/

/-- **The bond variable of a boundary field** `h` over the average `P` of the configuration at the
bond: `Z = e^{-ih} P` (Supplement, `eq:frame-axial`). -/
def boundaryBond (h : Mat) (P : GLN) : GLN := (expU (Complex.I • h))⁻¹ * P

/-- The boundary field is recovered from `P Z⁻¹ = e^{ih}`. -/
theorem mul_inv_boundaryBond (h : Mat) (P : GLN) :
    P * (boundaryBond h P)⁻¹ = expU (Complex.I • h) := by
  simp [boundaryBond]

theorem expU_I_smul_Ad (u : GLN) (h : Mat) :
    expU (Complex.I • Ad u h) = u * expU (Complex.I • h) * u⁻¹ := by
  rw [← Ad_smul, expU_Ad]

/-- The bond variable transforms as a gauge field. -/
theorem boundaryBond_Ad (u v : GLN) (h : Mat) (P : GLN) :
    boundaryBond (Ad u h) (u * P * v⁻¹) = u * boundaryBond h P * v⁻¹ := by
  simp only [boundaryBond, expU_I_smul_Ad]
  group

/-- The exponential of the transported boundary field is the product of `eq:boundary-transport`
(Core, `lem:boundary-transport`). -/
theorem expU_boundaryTransport {m' m um up : GLN} {h : Mat}
    (hnear : ‖((m' * up⁻¹ * m⁻¹ * expU (Complex.I • h) * um : GLN) : Mat) - 1‖ < 1) :
    expU (Complex.I • boundaryTransport m' m um up h) =
      m' * up⁻¹ * m⁻¹ * expU (Complex.I • h) * um :=
  Units.ext (exp_I_boundaryTransport hnear)

/-- **The bond variable at a step** (Supplement, the first line of `eq:frame-axial`):
`Z' = u(x)⁻¹ Z u(x')`. -/
theorem boundaryBond_boundaryTransport {m' m um up : GLN} {h : Mat}
    (hnear : ‖((m' * up⁻¹ * m⁻¹ * expU (Complex.I • h) * um : GLN) : Mat) - 1‖ < 1) :
    boundaryBond (boundaryTransport m' m um up h) m' = um⁻¹ * boundaryBond h m * up := by
  simp only [boundaryBond, expU_boundaryTransport hnear]
  group

/-- **The bond variable inside a component** (Supplement, `eq:outer-two`): the boundary field of
Core `eq:covariant-boundary-field` has the bond variable `τ(x)⁻¹ V τ(x')`. -/
theorem boundaryBond_boundaryValue {τm τp M V : GLN}
    (hnear : ‖((τm * M * τp⁻¹ * V⁻¹ : GLN) : Mat) - 1‖ < 1) :
    boundaryBond (boundaryValue τm τp M V) M = τm⁻¹ * V * τp := by
  have h : expU (Complex.I • ((-Complex.I) • Average.logU (τm * M * τp⁻¹ * V⁻¹))) =
      τm * M * τp⁻¹ * V⁻¹ := by
    refine Units.ext ?_
    rw [smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul]
    exact exp_LogM hnear
  simp only [boundaryBond, boundaryValue, expU_I_smul_Ad, h]
  group

/-- **The bond variable after an operation** (Supplement, the second line of `eq:frame-axial`):
`(Z P⁻¹ C^{κ⁻¹})^{Tκ}` at a bond, with `T`, `κ` the values at the first end and `T'` at the last;
the value of `κ` at the last end cancels. Here `P` is the average of the old configuration and `C`
that of the third configuration of the plain chain. -/
def opTwist {M : Type*} [Group M] (T T' κ Z P C : M) : M :=
  T * (κ * (Z * P⁻¹) * κ⁻¹ * C) * T'⁻¹

/-- The value of `κ` at the last end of the bond cancels in `eq:frame-axial`. -/
theorem opTwist_eq {M : Type*} [Group M] (T T' κ κ' Z P C : M) :
    opTwist T T' κ Z P C = T * κ * (Z * P⁻¹ * (κ⁻¹ * C * κ')) * (T' * κ')⁻¹ := by
  simp only [opTwist]
  group

theorem map_opTwist {M M' : Type*} [Group M] [Group M'] (f : M →* M') (T T' κ Z P C : M) :
    f (opTwist T T' κ Z P C) = opTwist (f T) (f T') (f κ) (f Z) (f P) (f C) := by
  simp [opTwist]

@[simp, norm_cast]
theorem coe_opTwist {M : Type*} [Group M] {S : Subgroup M} (T T' κ Z P C : S) :
    ((opTwist T T' κ Z P C : S) : M) = opTwist (T : M) T' κ Z P C :=
  map_opTwist S.subtype T T' κ Z P C

/-- **The bond variable at an operation** (Supplement, the second line of `eq:frame-axial`). If
`h'` is the boundary field of Core `eq:read-boundary-field`, `e^{ih'} = c C⁻¹ e^{i Ad_κ h}` with the
averages `c`, `C` of the third configurations of the chain and of the plain chain, the boundary
field `Ad_T h'` of the transformed configuration has the bond variable `opTwist`, which does not
contain `c`. -/
theorem boundaryBond_Ad_eq_opTwist {h h' : Mat} {c C κ : GLN} (T T' P : GLN)
    (hh' : expU (Complex.I • h') = c * C⁻¹ * expU (Complex.I • Ad κ h)) :
    boundaryBond (Ad T h') (T * c * T'⁻¹) = opTwist T T' κ (boundaryBond h P) P C := by
  rw [boundaryBond_Ad]
  simp only [boundaryBond, hh', expU_I_smul_Ad, opTwist]
  group

/-! ### The discrepancy of the bond variables -/

section Unitary

variable {A : Type*} [NormedRing A] [StarRing A] [CStarRing A]

open _root_.Unitary

/-- **The discrepancy at a step** (Supplement, before `eq:frame-error`): with the alignment
`u_A⁻¹ s u_B` it is unchanged. With `u_X = w_X⁻¹` it is also unchanged when the two runs are
transformed by gauges `w_A`, `w_B`. Here `s`, `t` are the values of the alignment at the two ends
of the bond. -/
theorem norm_step_twist_sub (Z Z' : A) (s t u u' v v' : unitary A) :
    ‖((u⁻¹ : unitary A) : A) * Z * v -
      ((u⁻¹ * s * u' : unitary A) : A) * (((u'⁻¹ : unitary A) : A) * Z' * v') *
        (((v⁻¹ * t * v')⁻¹ : unitary A) : A)‖ =
      ‖Z - (s : A) * Z' * ((t⁻¹ : unitary A) : A)‖ := by
  have hu : ((u' : unitary A) : A) * ((u'⁻¹ : unitary A) : A) = 1 := by
    rw [← Submonoid.coe_mul, mul_inv_cancel, Submonoid.coe_one]
  have hv : ((v' : unitary A) : A) * ((v'⁻¹ : unitary A) : A) = 1 := by
    rw [← Submonoid.coe_mul, mul_inv_cancel, Submonoid.coe_one]
  have e : ((u⁻¹ : unitary A) : A) * Z * v -
      ((u⁻¹ * s * u' : unitary A) : A) * (((u'⁻¹ : unitary A) : A) * Z' * v') *
        (((v⁻¹ * t * v')⁻¹ : unitary A) : A) =
      ((u⁻¹ : unitary A) : A) * (Z - (s : A) * Z' * ((t⁻¹ : unitary A) : A)) * v := by
    simp only [mul_inv_rev, inv_inv, Submonoid.coe_mul, mul_sub, sub_mul, mul_assoc]
    rw [← mul_assoc (u' : A), hu, one_mul, ← mul_assoc (v' : A), hv, one_mul]
  rw [e, CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul]

/-- **A different alignment** costs its distance at the two ends of the bond (Supplement, after
`eq:frame-error`). -/
theorem norm_sub_twist_le_add (Z Z' s s' t t' : unitary A) :
    ‖(Z : A) - (t * Z' * t'⁻¹ : unitary A)‖ ≤
      ‖(Z : A) - (s * Z' * s'⁻¹ : unitary A)‖ + (‖(s : A) - t‖ + ‖(s' : A) - t'‖) := by
  simp only [← dist_eq_norm_coe]
  exact (dist_triangle _ _ _).trans (by gcongr; exact dist_mul_mul_inv_le _ _ _ _ _)

/-- **The discrepancy at an operation** (Supplement, before `eq:frame-error`), outside the
components. With the alignment `T_A p T_B⁻¹` the transformations `T` cancel. The added error
consists of the discrepancies of the averages `P` and `C`, of the distance of `p` from the
alignment `σ` of the averages `C`, and of `‖κ_A s - σ κ_B‖`. In the source `σ` is the value of the
alignment `s` at the centres of the blocks. -/
theorem norm_opTwist_sub_le
    (T₁ T₁' T₂ T₂' κ₁ κ₂ Z₁ Z₂ P₁ P₂ C₁ C₂ s s' p p' σ σ' : unitary A) :
    ‖((opTwist T₁ T₁' κ₁ Z₁ P₁ C₁ : unitary A) : A) -
      ((T₁ * p * T₂⁻¹ * opTwist T₂ T₂' κ₂ Z₂ P₂ C₂ * (T₁' * p' * T₂'⁻¹)⁻¹ : unitary A) : A)‖ ≤
    ‖(Z₁ : A) - (s * Z₂ * s'⁻¹ : unitary A)‖ + ‖(P₁ : A) - (s * P₂ * s'⁻¹ : unitary A)‖ +
      ‖(C₁ : A) - (σ * C₂ * σ'⁻¹ : unitary A)‖ +
      2 * ‖((κ₁ * s : unitary A) : A) - (σ * κ₂ : unitary A)‖ +
      3 * ‖(p : A) - σ‖ + ‖(p' : A) - σ'‖ := by
  simp only [← dist_eq_norm_coe]
  -- Cancel the transformations `T` and split into a conjugation and the average `C`.
  have e : T₁ * p * T₂⁻¹ * opTwist T₂ T₂' κ₂ Z₂ P₂ C₂ * (T₁' * p' * T₂'⁻¹)⁻¹ =
      T₁ * ((p * κ₂ * s⁻¹) * ((s * Z₂ * s'⁻¹) * (s * P₂ * s'⁻¹)⁻¹) * (p * κ₂ * s⁻¹)⁻¹ *
        (p * C₂ * p'⁻¹)) * T₁'⁻¹ := by
    simp only [opTwist]
    group
  have hκ : dist κ₁ (p * κ₂ * s⁻¹) ≤ dist (κ₁ * s) (σ * κ₂) + dist p σ := by
    rw [← dist_mul_right κ₁ _ s, inv_mul_cancel_right]
    refine (dist_triangle _ (σ * κ₂) _).trans ?_
    rw [dist_mul_right, dist_comm σ p]
  have hZP : dist (Z₁ * P₁⁻¹) ((s * Z₂ * s'⁻¹) * (s * P₂ * s'⁻¹)⁻¹) ≤
      dist Z₁ (s * Z₂ * s'⁻¹) + dist P₁ (s * P₂ * s'⁻¹) :=
    (dist_mul_mul_le_add _ _ _ _).trans_eq (by rw [dist_inv_inv])
  have hC : dist C₁ (p * C₂ * p'⁻¹) ≤ dist C₁ (σ * C₂ * σ'⁻¹) + (dist p σ + dist p' σ') := by
    refine (dist_triangle _ (σ * C₂ * σ'⁻¹) _).trans ?_
    gcongr
    rw [dist_comm p σ, dist_comm p' σ']
    exact dist_mul_mul_inv_le _ _ _ _ _
  rw [e, opTwist, dist_mul_right, dist_mul_left]
  refine (dist_mul_mul_le_add _ _ _ _).trans ?_
  have hconj := dist_conj_conj_le κ₁ (p * κ₂ * s⁻¹) (Z₁ * P₁⁻¹)
    ((s * Z₂ * s'⁻¹) * (s * P₂ * s'⁻¹)⁻¹)
  linarith

/-- **The discrepancy inside a component** (Supplement, before `eq:frame-error`): the bond variable
`T C T'⁻¹` of `eq:outer-two` is compared with the alignment `T_A p T_B⁻¹`, without reference to the
preceding boundary field. -/
theorem norm_restart_twist_sub_le (T₁ T₁' T₂ T₂' C₁ C₂ p p' σ σ' : unitary A) :
    ‖((T₁ * C₁ * T₁'⁻¹ : unitary A) : A) -
      (T₁ * p * T₂⁻¹ * (T₂ * C₂ * T₂'⁻¹) * (T₁' * p' * T₂'⁻¹)⁻¹ : unitary A)‖ ≤
      ‖(C₁ : A) - (σ * C₂ * σ'⁻¹ : unitary A)‖ + (‖(p : A) - σ‖ + ‖(p' : A) - σ'‖) := by
  have h := norm_step_twist_sub (C₁ : A) C₂ p p' T₁⁻¹ T₂⁻¹ T₁'⁻¹ T₂'⁻¹
  simp only [inv_inv, ← Submonoid.coe_mul] at h
  rw [h, norm_sub_rev (p : A), norm_sub_rev (p' : A)]
  exact norm_sub_twist_le_add _ _ _ _ _ _

/-- **The discrepancy `e = ‖s g_B - g_A a‖` of the rotations at a step** is unchanged (Supplement,
the paragraph on boundary fields in the coordinates of the integration variables). -/
theorem norm_step_anchor_sub (u₁ u₂ g₁ g₂ s a : unitary A) :
    ‖((u₁⁻¹ * s * u₂ * (u₂⁻¹ * g₂) : unitary A) : A) - (u₁⁻¹ * g₁ * a : unitary A)‖ =
      ‖((s * g₂ : unitary A) : A) - (g₁ * a : unitary A)‖ := by
  simp only [← dist_eq_norm_coe]
  rw [← dist_mul_left u₁⁻¹ (s * g₂)]
  congr 1 <;> group

/-- **The discrepancy of the rotations at an operation** outside the components (Supplement, the
paragraph on boundary fields in the coordinates of the integration variables): with the alignment
`T_A p T_B⁻¹` and the rotations `T κ g` it grows by at most `‖p - σ‖ + ‖κ_A s - σ κ_B‖`. -/
theorem norm_anchor_sub_le (T₁ T₂ κ₁ κ₂ g₁ g₂ s p σ a : unitary A) :
    ‖((T₁ * p * T₂⁻¹ * (T₂ * κ₂ * g₂) : unitary A) : A) - (T₁ * κ₁ * g₁ * a : unitary A)‖ ≤
      ‖((s * g₂ : unitary A) : A) - (g₁ * a : unitary A)‖ + ‖(p : A) - σ‖ +
        ‖((κ₁ * s : unitary A) : A) - (σ * κ₂ : unitary A)‖ := by
  simp only [← dist_eq_norm_coe]
  have e₁ : T₁ * p * T₂⁻¹ * (T₂ * κ₂ * g₂) = T₁ * (p * (κ₂ * g₂)) := by group
  have e₂ : T₁ * κ₁ * g₁ * a = T₁ * (κ₁ * (g₁ * a)) := by group
  rw [e₁, e₂, dist_mul_left]
  have h₁ : dist (p * (κ₂ * g₂)) (σ * κ₂ * g₂) = dist p σ := by
    rw [mul_assoc σ, dist_mul_right]
  have h₂ : dist (σ * κ₂ * g₂) (κ₁ * s * g₂) = dist (κ₁ * s) (σ * κ₂) := by
    rw [dist_mul_right, dist_comm]
  have h₃ : dist (κ₁ * s * g₂) (κ₁ * (g₁ * a)) = dist (s * g₂) (g₁ * a) := by
    rw [mul_assoc κ₁, dist_mul_left]
  have h := dist_triangle4 (p * (κ₂ * g₂)) (σ * κ₂ * g₂) (κ₁ * s * g₂) (κ₁ * (g₁ * a))
  linarith

end Unitary

/-! ### The conversion between the bond variable and the boundary field -/

/-- `Ad_u h` is self-adjoint for a unitary `u` and a self-adjoint `h`. -/
theorem isSelfAdjoint_Ad {u : GLN} (hu : IsU u) {h : Mat} (hh : IsSelfAdjoint h) :
    IsSelfAdjoint (Ad u h) := by
  rw [Ad, inv_val_eq_star hu]
  exact hh.conjugate _

/-- **The boundary fields in the coordinates of the integration variables** (Supplement, the
paragraph with this title): with `ĥ_X = Ad_{g_X}⁻¹ h_X` and `e = ‖s g_B - g_A a‖`,
`‖ĥ_A - Ad_a ĥ_B‖ ≤ ‖h_A - Ad_s h_B‖ + 2 e ‖h_B‖`. -/
theorem norm_Ad_inv_sub_Ad_mul_inv_le {g₁ g₂ s a : GLN} (hg₁ : IsU g₁) (hg₂ : IsU g₂)
    (hs : IsU s) (ha : IsU a) (h₁ h₂ : Mat) :
    ‖Ad g₁⁻¹ h₁ - Ad a (Ad g₂⁻¹ h₂)‖ ≤
      ‖h₁ - Ad s h₂‖ + 2 * ‖((s * g₂ : GLN) : Mat) - (g₁ * a : GLN)‖ * ‖h₂‖ := by
  have hdist : ‖((g₁⁻¹ * s : GLN) : Mat) - (a * g₂⁻¹ : GLN)‖ =
      ‖((s * g₂ : GLN) : Mat) - (g₁ * a : GLN)‖ := by
    rw [← CStarRing.norm_mem_unitary_mul _ hg₁, ← CStarRing.norm_mul_mem_unitary _ hg₂, mul_sub,
      sub_mul, ← Units.val_mul, ← Units.val_mul, ← Units.val_mul, ← Units.val_mul,
      mul_inv_cancel_left, ← mul_assoc, inv_mul_cancel_right]
  rw [← Ad_mul, ← hdist]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (Ad (g₁⁻¹ * s) h₂) _).trans (add_le_add ?_ ?_)
  · rw [Ad_mul, ← Ad_sub, SupportCont.opNorm_Ad_unitary hg₁.inv]
  · exact norm_Ad_sub_Ad_le (hg₁.inv.mul hs) (ha.mul hg₂.inv) h₂

/-- On the chart `‖h‖ ≤ 1/2` of self-adjoint matrices, `h` is a Lipschitz function of `e^{ih}`. -/
theorem norm_sub_le_norm_expU_sub_expU {h k : Mat} (hsa : IsSelfAdjoint h) (ksa : IsSelfAdjoint k)
    (hh : ‖h‖ ≤ 1 / 2) (hk : ‖k‖ ≤ 1 / 2) :
    ‖h - k‖ ≤ 12 * ‖((expU (Complex.I • h) : GLN) : Mat) - expU (Complex.I • k)‖ := by
  have hlog : (1 : ℝ) / 2 < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have e : h - k = (-Complex.I) • (LogM ((expU (Complex.I • h) : GLN) : Mat) -
      LogM ((expU (Complex.I • k) : GLN) : Mat)) := by
    rw [smul_sub, neg_I_smul_LogM_expU (hh.trans_lt hlog), neg_I_smul_LogM_expU (hk.trans_lt hlog)]
  rw [e, norm_smul, norm_neg, Complex.norm_I, one_mul]
  exact LogM_lip ((norm_expU_I_smul_sub_one_le hsa).trans hh)
    ((norm_expU_I_smul_sub_one_le ksa).trans hk)

theorem isU_boundaryBond {h : Mat} (hh : IsSelfAdjoint h) {P : GLN} (hP : IsU P) :
    IsU (boundaryBond h P) := (isU_expU_I_smul hh).inv.mul hP

/-- **From the bond variable to the boundary field** (Supplement, before `eq:frame-error`): on the
logarithm chart `‖h_A - Ad_s h_B‖` is at most twelve times the sum of the discrepancies of the bond
variables and of the averages. -/
theorem norm_sub_Ad_le_of_boundaryBond {h₁ h₂ : Mat} {P₁ P₂ s s' : GLN}
    (hP₁ : IsU P₁) (hP₂ : IsU P₂) (hs : IsU s) (hs' : IsU s')
    (hsa₁ : IsSelfAdjoint h₁) (hsa₂ : IsSelfAdjoint h₂) (hh₁ : ‖h₁‖ ≤ 1 / 2) (hh₂ : ‖h₂‖ ≤ 1 / 2) :
    ‖h₁ - Ad s h₂‖ ≤
      12 * (‖(boundaryBond h₁ P₁ : Mat) - (s * boundaryBond h₂ P₂ * s'⁻¹ : GLN)‖ +
        ‖(P₁ : Mat) - (s * P₂ * s'⁻¹ : GLN)‖) := by
  have hsP := (hs.mul hP₂).mul hs'.inv
  have hsa := isSelfAdjoint_Ad hs hsa₂
  refine (norm_sub_le_norm_expU_sub_expU hsa₁ hsa hh₁
    ((SupportCont.opNorm_Ad_unitary hs h₂).trans_le hh₂)).trans ?_
  have hZ := isU_boundaryBond hsa hsP
  rw [← mul_inv_boundaryBond h₁ P₁, ← mul_inv_boundaryBond (Ad s h₂) (s * P₂ * s'⁻¹)]
  gcongr
  refine (norm_mul_sub_mul_le_of_isU hP₁ hZ.inv).trans_eq ?_
  rw [norm_inv_sub_inv_of_isU (isU_boundaryBond hsa₁ hP₁) hZ, boundaryBond_Ad, add_comm]

/-- **From the boundary field to the bond variable** (Supplement, before `eq:frame-error`). -/
theorem norm_boundaryBond_sub_le {h₁ h₂ : Mat} {P₁ P₂ s s' : GLN}
    (hP₂ : IsU P₂) (hs : IsU s) (hs' : IsU s')
    (hsa₁ : IsSelfAdjoint h₁) (hsa₂ : IsSelfAdjoint h₂) :
    ‖(boundaryBond h₁ P₁ : Mat) - (s * boundaryBond h₂ P₂ * s'⁻¹ : GLN)‖ ≤
      ‖h₁ - Ad s h₂‖ + ‖(P₁ : Mat) - (s * P₂ * s'⁻¹ : GLN)‖ := by
  have hsa := isSelfAdjoint_Ad hs hsa₂
  rw [← boundaryBond_Ad]
  refine (norm_mul_sub_mul_le_of_isU (isU_expU_I_smul hsa₁).inv
    ((hs.mul hP₂).mul hs'.inv)).trans ?_
  rw [norm_inv_sub_inv_of_isU (isU_expU_I_smul hsa₁) (isU_expU_I_smul hsa)]
  gcongr
  exact norm_expU_sub_expU_le hsa₁ hsa

/-! ### The sum along a branch -/

/-- A sequence which at each index grows by at most `E k`, or starts again with at most `E k`, is at
most its first value plus the sum of the errors. -/
theorem le_add_sum_of_step_or_restart {z E : ℕ → ℝ} {n : ℕ} (h₀ : 0 ≤ z 0)
    (hE : ∀ k < n, 0 ≤ E k) (h : ∀ k < n, z (k + 1) ≤ z k + E k ∨ z (k + 1) ≤ E k) :
    z n ≤ z 0 + ∑ k ∈ range n, E k := by
  induction n with
  | zero => simp
  | succ n ih =>
    have ih := ih (fun k hk ↦ hE k (hk.trans n.lt_succ_self))
      fun k hk ↦ h k (hk.trans n.lt_succ_self)
    have hsum : 0 ≤ ∑ k ∈ range n, E k :=
      sum_nonneg fun k hk ↦ hE k ((mem_range.1 hk).trans n.lt_succ_self)
    rw [sum_range_succ]
    rcases h n n.lt_succ_self with h | h <;> linarith

/-- **The boundary fields of two runs along a branch** (Supplement, `eq:frame-error`), with the
constant `12` for every number `n` of moves. For `k ≤ n` let `h₁ k`, `h₂ k` be the boundary fields
of the two runs at the bond read after `k` moves, `P₁ k`, `P₂ k` the averages there and `s k`,
`s' k` the alignment at its ends. Assumed here is that each move adds at most `E k` to the
discrepancy of the bond variables, or starts again with at most `E k`; this is the conclusion of
`norm_step_twist_sub` (with `E k = 0`), `norm_opTwist_sub_le` and `norm_restart_twist_sub_le`. The
discrepancies of the averages at the two ends of the branch come from the conversion between `Z`
and `h`; the source adds them to the errors. -/
theorem norm_sub_Ad_le_add_sum {n : ℕ} {h₁ h₂ : ℕ → Mat} {P₁ P₂ s s' : ℕ → GLN} {E : ℕ → ℝ}
    (hP₁ : IsU (P₁ n)) (hP₂ : ∀ k ∈ ({0, n} : Set ℕ), IsU (P₂ k))
    (hs : ∀ k ∈ ({0, n} : Set ℕ), IsU (s k)) (hs' : ∀ k ∈ ({0, n} : Set ℕ), IsU (s' k))
    (hsa₁ : ∀ k ∈ ({0, n} : Set ℕ), IsSelfAdjoint (h₁ k))
    (hsa₂ : ∀ k ∈ ({0, n} : Set ℕ), IsSelfAdjoint (h₂ k))
    (hh₁ : ‖h₁ n‖ ≤ 1 / 2) (hh₂ : ‖h₂ n‖ ≤ 1 / 2) (hE : ∀ k < n, 0 ≤ E k)
    (hmove : ∀ k < n,
      ‖(boundaryBond (h₁ (k + 1)) (P₁ (k + 1)) : Mat) -
          (s (k + 1) * boundaryBond (h₂ (k + 1)) (P₂ (k + 1)) * (s' (k + 1))⁻¹ : GLN)‖ ≤
        ‖(boundaryBond (h₁ k) (P₁ k) : Mat) -
          (s k * boundaryBond (h₂ k) (P₂ k) * (s' k)⁻¹ : GLN)‖ + E k ∨
      ‖(boundaryBond (h₁ (k + 1)) (P₁ (k + 1)) : Mat) -
          (s (k + 1) * boundaryBond (h₂ (k + 1)) (P₂ (k + 1)) * (s' (k + 1))⁻¹ : GLN)‖ ≤ E k) :
    ‖h₁ n - Ad (s n) (h₂ n)‖ ≤
      12 * (‖h₁ 0 - Ad (s 0) (h₂ 0)‖ + ∑ k ∈ range n, E k +
        ‖(P₁ 0 : Mat) - (s 0 * P₂ 0 * (s' 0)⁻¹ : GLN)‖ +
        ‖(P₁ n : Mat) - (s n * P₂ n * (s' n)⁻¹ : GLN)‖) := by
  have h0 : 0 ∈ ({0, n} : Set ℕ) := by simp
  have hn : n ∈ ({0, n} : Set ℕ) := by simp
  have hfirst := norm_boundaryBond_sub_le (P₁ := P₁ 0) (hP₂ 0 h0) (hs 0 h0) (hs' 0 h0)
    (hsa₁ 0 h0) (hsa₂ 0 h0)
  have hlast := norm_sub_Ad_le_of_boundaryBond hP₁ (hP₂ n hn) (hs n hn) (hs' n hn)
    (hsa₁ n hn) (hsa₂ n hn) hh₁ hh₂
  have hsum := le_add_sum_of_step_or_restart
    (z := fun k ↦ ‖(boundaryBond (h₁ k) (P₁ k) : Mat) -
      (s k * boundaryBond (h₂ k) (P₂ k) * (s' k)⁻¹ : GLN)‖) (norm_nonneg _) hE hmove
  refine hlast.trans ?_
  gcongr
  linarith

end WilsonLoop

end CoreLean
