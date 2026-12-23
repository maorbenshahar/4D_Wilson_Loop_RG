import CoreLean.WilsonLoop.Core.CompressedInverseAnalytic
import CoreLean.WilsonLoop.ForMathlib.Analysis.Calculus.FDeriv.BorderedInverse

/-!
# The derivatives of a compressed Drazin inverse of `Q G Q^*`

For compressed inverses `G(c) = Π (Π (T₀ + A c) Π + 1 - Π)⁻¹` along a linear perturbation `A` of
`T₀`, the inverse `S(c) = (Q G(c) Q^*)⁻¹` on the range of a second projection `Π_F` has at `c = 0`
the derivatives

`DS[u] = H^T A[u] H`,
`D²S[u, v] = -(H^T A[u] C_G A[v] H) - H^T A[v] C_G A[u] H`,

with `G = G(0)`, `S = S(0)`, `H = G Q^* S`, `H^T = S Q G` and `C_G = G - G Q^* S Q G`.  In
Supplement `S-prop:current-terms`(d) these are the parts linear and quadratic in the current `j` of
the form `⟨B', ((Q G₁(1, j) Q^*)⁻¹ - 𝖺) B'⟩` of the step, whose operator is
`T₀ + X(1, j) = G₁(1, j)⁻¹`; the operator `C_G` is the covariance of the constrained Gaussian.

## Main definitions

* `CoreLean.CompressedInverse.hdrazinT`: `H^T = (Q G Q^*)⁻¹ Q G`, the transpose of `hdrazin`.
* `CoreLean.CompressedInverse.constrainedGreen`: `C_G = G - G Q^* (Q G Q^*)⁻¹ Q G`.

## Main statements

* `CoreLean.CompressedInverse.analyticAt_cdrazin_add_apply`: `S(c) w` is analytic at `0`.
* `CoreLean.CompressedInverse.fderiv_cdrazin_add_apply`,
  `CoreLean.CompressedInverse.fderiv_fderiv_cdrazin_add_apply`: the two derivatives, on a vector.

* `CoreLean.CompressedInverse.apply_hdrazinT`, `CoreLean.CompressedInverse.constrainedGreen_symm`:
  `H^T` is the transpose of `H` and `C_G` is symmetric, for two symmetric pairings.
* `CoreLean.CompressedInverse.hdrazinT_conj`, `CoreLean.CompressedInverse.constrainedGreen_conj`:
  the two operators at conjugated data.

## Implementation notes

The operators are complex linear and the parameter is real.  The derivatives are those of the
inverse of the Schur complement of a bordered operator
(`fderiv_fderiv_schurInverse_add_apply`) for the real linear maps of the compressed operators.

## References

* Supplement `S-prop:current-terms`(d), `S-eq:theta-trace`.
-/

open Filter ContinuousLinearMap
open scoped Topology

noncomputable section

namespace CoreLean.CompressedInverse

section Definitions

variable {E F : Type*} [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]
  [FiniteDimensional ℂ F]
  (PF : Module.End ℂ F) (G : Module.End ℂ E) (Q : E →ₗ[ℂ] F) (Qs : F →ₗ[ℂ] E)

/-- `H^T = (Q G Q^*)ᴰ Q G`, the transpose of `H = G Q^* (Q G Q^*)ᴰ` (`hdrazin`) for the pairings
for which `Qs` is the transpose of `Q` and `G` is symmetric. -/
def hdrazinT : E →ₗ[ℂ] F :=
  cdrazin PF (Q ∘ₗ G ∘ₗ Qs) ∘ₗ Q ∘ₗ G

/-- **The covariance of the constrained Gaussian** `C_G = G - G Q^* (Q G Q^*)ᴰ Q G`
(Supplement `S-prop:current-terms`(d)), with the compressed Drazin inverse. -/
def constrainedGreen : Module.End ℂ E :=
  G - hdrazin PF G Q Qs ∘ₗ Q ∘ₗ G

end Definitions

section Transpose

variable {E F : Type*} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E] [AddCommGroup F]
  [Module ℂ F] [FiniteDimensional ℂ F] {BE : LinearMap.BilinForm ℂ E}
  {BF : LinearMap.BilinForm ℂ F} {PF : Module.End ℂ F} {G : Module.End ℂ E} {Q : E →ₗ[ℂ] F}
  {Qs : F →ₗ[ℂ] E}

omit [FiniteDimensional ℂ E] in
/-- **`H^T` is the transpose of `H`** for two symmetric pairings, where `Q^*` is the transpose of
`Q`, `G` and `Π_F` are symmetric and `Q G Q^*` is invertible on the range of `Π_F`. -/
theorem apply_hdrazinT (hBE : ∀ x y, BE x y = BE y x) (hBF : ∀ x y, BF x y = BF y x)
    (hPF : ∀ y, PF (PF y) = PF y) (hPFs : ∀ x y, BF (PF x) y = BF x (PF y))
    (hG : ∀ x y, BE (G x) y = BE x (G y)) (hQ : ∀ μ x, BE (Qs μ) x = BF μ (Q x))
    (hS : IsUnit (ckern PF (Q ∘ₗ G ∘ₗ Qs))) (μ : F) (x : E) :
    BF μ (hdrazinT PF G Q Qs x) = BE (hdrazin PF G Q Qs μ) x := by
  have hT (a b : F) : BF ((Q ∘ₗ G ∘ₗ Qs) a) b = BF a ((Q ∘ₗ G ∘ₗ Qs) b) := by
    simp only [LinearMap.comp_apply]
    rw [hBF, ← hQ, ← hG, hBE, hQ]
  simp only [hdrazinT, hdrazin, LinearMap.comp_apply, cdrazin_eq_cinv_of_isUnit hS]
  rw [← cinv_symm BF hPF hPFs (fun a b _ _ ↦ hT a b) hS, ← hQ, ← hG]

omit [FiniteDimensional ℂ E] in
/-- **`C_G` is symmetric** for two symmetric pairings, under the hypotheses of
`apply_hdrazinT`. -/
theorem constrainedGreen_symm (hBE : ∀ x y, BE x y = BE y x) (hBF : ∀ x y, BF x y = BF y x)
    (hPF : ∀ y, PF (PF y) = PF y) (hPFs : ∀ x y, BF (PF x) y = BF x (PF y))
    (hG : ∀ x y, BE (G x) y = BE x (G y)) (hQ : ∀ μ x, BE (Qs μ) x = BF μ (Q x))
    (hS : IsUnit (ckern PF (Q ∘ₗ G ∘ₗ Qs))) (x y : E) :
    BE (constrainedGreen PF G Q Qs x) y = BE x (constrainedGreen PF G Q Qs y) := by
  have h (x y : E) : BE (hdrazin PF G Q Qs (Q (G x))) y = BF (Q (G x)) (hdrazinT PF G Q Qs y) :=
    (apply_hdrazinT hBE hBF hPF hPFs hG hQ hS _ _).symm
  have h' : BE x (hdrazin PF G Q Qs (Q (G y))) = BF (hdrazinT PF G Q Qs x) (Q (G y)) := by
    rw [hBE, h, hBF]
  have hT (a b : F) : BF ((Q ∘ₗ G ∘ₗ Qs) a) b = BF a ((Q ∘ₗ G ∘ₗ Qs) b) := by
    simp only [LinearMap.comp_apply]
    rw [hBF, ← hQ, ← hG, hBE, hQ]
  simp only [constrainedGreen, LinearMap.sub_apply, LinearMap.comp_apply, map_sub]
  rw [hG, h, h']
  simp only [hdrazinT, LinearMap.comp_apply, cdrazin_eq_cinv_of_isUnit hS]
  rw [cinv_symm BF hPF hPFs (fun a b _ _ ↦ hT a b) hS]

end Transpose

section Conj

variable {V V' W W' : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V']
  [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W] [AddCommGroup W'] [Module ℂ W']
  [FiniteDimensional ℂ W'] (e : V ≃ₗ[ℂ] V') (f : W ≃ₗ[ℂ] W') (PF : Module.End ℂ W)
  (G : Module.End ℂ V) (Q : V →ₗ[ℂ] W) (Qs : W →ₗ[ℂ] V)

/-- `H^T` at the conjugated operators is the conjugate of `H^T` (as `hdrazin_conj`). -/
theorem hdrazinT_conj :
    hdrazinT (f.conj PF) (e.conj G) (e.arrowCongr f Q) (f.arrowCongr e Qs) =
      e.arrowCongr f (hdrazinT PF G Q Qs) := by
  have hM : e.arrowCongr f Q ∘ₗ e.conj G ∘ₗ f.arrowCongr e Qs = f.conj (Q ∘ₗ G ∘ₗ Qs) := by
    ext; simp
  ext; simp [hdrazinT, hM, cdrazin_conj]

/-- `C_G` at the conjugated operators is the conjugate of `C_G` (as `hdrazin_conj`). -/
theorem constrainedGreen_conj :
    constrainedGreen (f.conj PF) (e.conj G) (e.arrowCongr f Q) (f.arrowCongr e Qs) =
      e.conj (constrainedGreen PF G Q Qs) := by
  rw [constrainedGreen, hdrazin_conj]
  ext; simp [constrainedGreen]

end Conj

/-! ### The derivatives -/

variable {X V W : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V] [NormedAddCommGroup W]
  [NormedSpace ℂ W] [FiniteDimensional ℂ W]

/-- A complex linear map as a continuous real linear map. -/
private def realClm {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] [NormedAddCommGroup W] [NormedSpace ℂ W] (f : V →ₗ[ℂ] W) :
    V →L[ℝ] W :=
  (LinearMap.toContinuousLinearMap f).restrictScalars ℝ

omit [FiniteDimensional ℂ W] in
private theorem realClm_apply (f : V →ₗ[ℂ] W) (v : V) : realClm f v = f v :=
  rfl

private theorem isInvertible_realClm {f : Module.End ℂ V} (hf : IsUnit f) :
    (realClm f).IsInvertible ∧ (realClm f).inverse = realClm (Ring.inverse f) := by
  have h₁ : realClm f ∘L realClm (Ring.inverse f) = .id ℝ V :=
    ContinuousLinearMap.ext fun v ↦ LinearMap.congr_fun (Ring.mul_inverse_cancel _ hf) v
  have h₂ : realClm (Ring.inverse f) ∘L realClm f = .id ℝ V :=
    ContinuousLinearMap.ext fun v ↦ LinearMap.congr_fun (Ring.inverse_mul_cancel _ hf) v
  exact ⟨.of_inverse h₁ h₂, inverse_eq h₁ h₂⟩

variable {P T₀ : Module.End ℂ V} {PF : Module.End ℂ W} {Q : V →ₗ[ℂ] W} {Qs : W →ₗ[ℂ] V}
  (hP : ∀ x, P (P x) = P x)

/-- The compressed perturbation, as a linear family of continuous real linear maps. -/
private def compressClm (P : Module.End ℂ V) (A : X →ₗ[ℝ] Module.End ℂ V) :
    X →L[ℝ] V →L[ℝ] V :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ realClm (P * A x * P)
      map_add' := fun x y ↦ by ext v; simp [realClm_apply]
      map_smul' := fun r x ↦ by ext v; simp [realClm_apply] }

private theorem compressClm_apply (A : X →ₗ[ℝ] Module.End ℂ V) (x : X) (v : V) :
    compressClm P A x v = P (A x (P v)) :=
  rfl

omit [FiniteDimensional ℂ V] in
private theorem ckern_add (T : Module.End ℂ V) : ckern P (T₀ + T) = ckern P T₀ + P * T * P := by
  simp only [ckern, mul_add, add_mul]
  abel

include hP

/-- The inverse of the Schur complement of the compressed operators is the inverse in the
compressed Drazin inverse of `Q G Q^*`. -/
private theorem schurInverse_realClm {T : Module.End ℂ V} (hT : IsUnit (ckern P T)) :
    realClm (1 - PF) + realClm (PF ∘ₗ Q ∘ₗ P) ∘L (realClm (ckern P T)).inverse ∘L
        realClm (P ∘ₗ Qs ∘ₗ PF) = realClm (ckern PF (Q ∘ₗ cdrazin P T ∘ₗ Qs)) := by
  rw [(isInvertible_realClm hT).2, cdrazin_eq_cinv_of_isUnit hT]
  ext w
  have h (v : V) : P (Ring.inverse (ckern P T) (P v)) = cinv P T v := by
    rw [P_inv_comm hP, hP, ← P_inv_comm hP]
    rfl
  simp only [_root_.add_apply, ContinuousLinearMap.comp_apply, realClm_apply,
    LinearMap.comp_apply, LinearMap.sub_apply, one_apply_eq_self, ckern_apply, h]
  abel

variable (hPF : ∀ x, PF (PF x) = PF x) (A : X →ₗ[ℝ] Module.End ℂ V) (hT : IsUnit (ckern P T₀))
  (hS : IsUnit (ckern PF (Q ∘ₗ cdrazin P T₀ ∘ₗ Qs)))
include hPF hT hS

omit hP hPF hS [FiniteDimensional ℂ W] in
/-- The perturbed operators and `Q G(c) Q^*` are analytic. -/
private theorem analyticAt_add_apply :
    (∀ v, AnalyticAt ℝ (fun c ↦ (T₀ + A c) v) 0) ∧
      ∀ y, AnalyticAt ℝ (fun c ↦ (Q ∘ₗ cdrazin P (T₀ + A c) ∘ₗ Qs) y) 0 := by
  have hA (v : V) : AnalyticAt ℝ (fun c ↦ (T₀ + A c) v) 0 :=
    analyticAt_const.add ((LinearMap.toContinuousLinearMap (𝕜 := ℝ)
      { toFun := fun c ↦ A c v
        map_add' := fun c c' ↦ by simp
        map_smul' := fun r c ↦ by simp }).analyticAt 0)
  exact ⟨hA, fun y ↦ ((realClm Q).analyticAt _).comp
    (analyticAt_cdrazin_apply P hA (by rwa [map_zero, add_zero]) (Qs y))⟩

omit hP hPF in
/-- `c ↦ (Q G(c) Q^*)⁻¹ w` is analytic at `0`, for the compressed inverses `G(c)` of `T₀ + A c`. -/
theorem analyticAt_cdrazin_add_apply (w : W) :
    AnalyticAt ℝ (fun c ↦ cdrazin PF (Q ∘ₗ cdrazin P (T₀ + A c) ∘ₗ Qs) w) 0 :=
  analyticAt_cdrazin_apply PF (analyticAt_add_apply A hT).2 (by simpa using hS) w

omit hPF in
/-- Near `0`, `S(c)` is `Π_F` after the inverse of the Schur complement. -/
private theorem eventuallyEq_cdrazin_add (w : W) :
    (fun c ↦ cdrazin PF (Q ∘ₗ cdrazin P (T₀ + A c) ∘ₗ Qs) w) =ᶠ[𝓝 0] fun c ↦
      realClm PF (schurInverse (realClm (ckern P T₀) + compressClm P A c)
        (realClm (PF ∘ₗ Q ∘ₗ P)) (realClm (P ∘ₗ Qs ∘ₗ PF)) (realClm (1 - PF)) w) := by
  obtain ⟨hA, hG⟩ := analyticAt_add_apply (Q := Q) (Qs := Qs) A hT
  have hT' : IsUnit (ckern P (T₀ + A 0)) := by rwa [map_zero, add_zero]
  filter_upwards [eventually_isUnit_ckern_of_analyticAt P hA hT',
    eventually_isUnit_ckern_of_analyticAt PF hG (by simpa using hS)] with c h₁ h₂
  have he : realClm (ckern P T₀) + compressClm P A c = realClm (ckern P (T₀ + A c)) := by
    ext v
    simp only [_root_.add_apply, realClm_apply, compressClm_apply, ckern_apply, LinearMap.add_apply,
      map_add]
    abel
  rw [he, schurInverse, schurInverse_realClm hP h₁, (isInvertible_realClm h₂).2,
    cdrazin_eq_cinv_of_isUnit h₂]
  rfl

omit [FiniteDimensional ℝ X] [FiniteDimensional ℂ W] hPF hS in
private theorem ringInverse_ckern_P (v : V) :
    Ring.inverse (ckern P T₀) (P v) = cdrazin P T₀ v := by
  rw [cdrazin_eq_cinv_of_isUnit hT, cinv_apply, P_inv_comm hP]

omit [FiniteDimensional ℝ X] hPF in
private theorem isInvertible_schur_realClm :
    (realClm (1 - PF) + realClm (PF ∘ₗ Q ∘ₗ P) ∘L (realClm (ckern P T₀)).inverse ∘L
      realClm (P ∘ₗ Qs ∘ₗ PF)).IsInvertible := by
  rw [schurInverse_realClm hP hT]
  exact (isInvertible_realClm hS).1

/-- The blocks of the bordered operator of the compressed operators. -/
private theorem schur_realClm :
    (∀ w, schurLift (realClm (ckern P T₀)) (realClm (PF ∘ₗ Q ∘ₗ P)) (realClm (P ∘ₗ Qs ∘ₗ PF))
        (realClm (1 - PF)) w = hdrazin PF (cdrazin P T₀) Q Qs w) ∧
      (∀ v, PF (schurColift (realClm (ckern P T₀)) (realClm (PF ∘ₗ Q ∘ₗ P))
        (realClm (P ∘ₗ Qs ∘ₗ PF)) (realClm (1 - PF)) (P v)) =
          hdrazinT PF (cdrazin P T₀) Q Qs v) ∧
      ∀ v, schurCovariance (realClm (ckern P T₀)) (realClm (PF ∘ₗ Q ∘ₗ P))
        (realClm (P ∘ₗ Qs ∘ₗ PF)) (realClm (1 - PF)) (P v) =
          constrainedGreen PF (cdrazin P T₀) Q Qs v := by
  have hi := (isInvertible_realClm hT).2
  have hG := ringInverse_ckern_P hP hT
  have hs (w : W) : PF (schurInverse (realClm (ckern P T₀)) (realClm (PF ∘ₗ Q ∘ₗ P))
      (realClm (P ∘ₗ Qs ∘ₗ PF)) (realClm (1 - PF)) w) =
        cdrazin PF (Q ∘ₗ cdrazin P T₀ ∘ₗ Qs) w := by
    rw [schurInverse, schurInverse_realClm hP hT, (isInvertible_realClm hS).2,
      cdrazin_eq_cinv_of_isUnit hS]
    rfl
  refine ⟨fun w ↦ ?_, fun v ↦ ?_, fun v ↦ ?_⟩
  · simp only [schurLift, hi, ContinuousLinearMap.comp_apply, realClm_apply, LinearMap.comp_apply,
      hs, hG, hdrazin]
  · simp only [schurColift, hi, ContinuousLinearMap.comp_apply, realClm_apply,
      LinearMap.comp_apply, hs, hG, hdrazinT, P_cdrazin hP, cdrazin_P hPF]
  · simp only [schurCovariance, hi, _root_.sub_apply, ContinuousLinearMap.comp_apply,
      realClm_apply, LinearMap.comp_apply, hs, hG, constrainedGreen, hdrazin, LinearMap.sub_apply,
      P_cdrazin hP, cdrazin_P hPF]

/-- **The first derivative of `(Q G(c) Q^*)⁻¹`** along `G(c) = (T₀ + A c)⁻¹`, the inverses
compressed: `DS[u] = H^T A[u] H` (Supplement `S-prop:current-terms`(d), the part `V` linear in the
current). -/
theorem fderiv_cdrazin_add_apply (w : W) (u : X) :
    fderiv ℝ (fun c ↦ cdrazin PF (Q ∘ₗ cdrazin P (T₀ + A c) ∘ₗ Qs) w) 0 u =
      hdrazinT PF (cdrazin P T₀) Q Qs (A u (hdrazin PF (cdrazin P T₀) Q Qs w)) := by
  have hu := (isInvertible_realClm hT).1
  have hs := isInvertible_schur_realClm hP hT hS
  obtain ⟨hH, hL, -⟩ := schur_realClm hP hPF hT hS
  have hd := ContDiffAt.schurInverse (n := 1) (x := (0 : X))
    (T := fun c ↦ realClm (ckern P T₀) + compressClm P A c) (by fun_prop) contDiffAt_const
    contDiffAt_const contDiffAt_const (by simpa using hu) (by simpa using hs)
  rw [(eventuallyEq_cdrazin_add hP A hT hS w).fderiv_eq]
  refine congr($(((realClm PF ∘L ContinuousLinearMap.apply ℝ W w).hasFDerivAt.comp (0 : X)
    (hd.differentiableAt one_ne_zero).hasFDerivAt).fderiv) u).trans ?_
  rw [ContinuousLinearMap.comp_apply, fderiv_schurInverse_add_apply hu hs]
  simp only [ContinuousLinearMap.comp_apply, apply_apply, realClm_apply, compressClm_apply, hL, hH,
    hdrazin, LinearMap.comp_apply, P_cdrazin hP]

/-- **The second derivative of `(Q G(c) Q^*)⁻¹`** along `G(c) = (T₀ + A c)⁻¹`, the inverses
compressed: `D²S[u, v] = -(H^T A[u] C_G A[v] H) - H^T A[v] C_G A[u] H`, each order of the two
insertions once (Supplement `S-prop:current-terms`(d), the part `V_2` quadratic in the current). -/
theorem fderiv_fderiv_cdrazin_add_apply (w : W) (u v : X) :
    fderiv ℝ (fderiv ℝ fun c ↦ cdrazin PF (Q ∘ₗ cdrazin P (T₀ + A c) ∘ₗ Qs) w) 0 u v =
      -hdrazinT PF (cdrazin P T₀) Q Qs (A u (constrainedGreen PF (cdrazin P T₀) Q Qs
          (A v (hdrazin PF (cdrazin P T₀) Q Qs w)))) -
        hdrazinT PF (cdrazin P T₀) Q Qs (A v (constrainedGreen PF (cdrazin P T₀) Q Qs
          (A u (hdrazin PF (cdrazin P T₀) Q Qs w)))) := by
  have hu := (isInvertible_realClm hT).1
  have hs := isInvertible_schur_realClm hP hT hS
  obtain ⟨hH, hL, hC⟩ := schur_realClm hP hPF hT hS
  have hPC (v : V) : P (constrainedGreen PF (cdrazin P T₀) Q Qs v) =
      constrainedGreen PF (cdrazin P T₀) Q Qs v := by
    simp only [constrainedGreen, hdrazin, LinearMap.sub_apply, LinearMap.comp_apply, map_sub,
      P_cdrazin hP]
  have hd := ContDiffAt.schurInverse (n := 2) (x := (0 : X))
    (T := fun c ↦ realClm (ckern P T₀) + compressClm P A c) (by fun_prop) contDiffAt_const
    contDiffAt_const contDiffAt_const (by simpa using hu) (by simpa using hs)
  rw [(eventuallyEq_cdrazin_add hP A hT hS w).fderiv.fderiv_eq]
  refine ((realClm PF ∘L ContinuousLinearMap.apply ℝ W w).fderiv_fderiv_comp_left_apply
    hd u v).trans ?_
  rw [fderiv_fderiv_schurInverse_add_apply hu hs]
  simp only [ContinuousLinearMap.comp_apply, apply_apply, realClm_apply, compressClm_apply, hL, hH,
    hC, map_sub, map_neg, hdrazin, LinearMap.comp_apply,
    P_cdrazin hP, hPC]

end CoreLean.CompressedInverse
