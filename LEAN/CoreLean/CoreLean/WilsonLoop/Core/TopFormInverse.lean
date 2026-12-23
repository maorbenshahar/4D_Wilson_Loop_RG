import CoreLean.WilsonLoop.Core.LandauSystemOneKernel
import CoreLean.WilsonLoop.Core.LevelOperatorsSpacing
import CoreLean.WilsonLoop.Core.LevelTopSplitIntegrand
import CoreLean.WilsonLoop.Core.TopFormComparison
import CoreLean.WilsonLoop.Core.TopGaugeSymbol
import CoreLean.WilsonLoop.Core.TowerFeynmanSymbol
import CoreLean.WilsonLoop.ForMathlib.Analysis.InnerProductSpace.InverseBounds
import CoreLean.WilsonLoop.ForMathlib.RepresentationTheory.BlochCoercive

/-!
# The inverse of the top transverse form at the trivial configuration

## Main statements

* `eventually_mul_inner_hodge_le_inner_cosetLevelSplitForm` bounds the completed transverse form
  below by the coarse Hodge Laplacian.
* `eventually_norm_blochFibre_ringInverse_levelSplitFormFamily_zero_le` bounds the fibres of
  its inverse by `C L^(2(n+1)) d(p)⁻²`.

## Implementation notes

The transverse part of the Laplacian is `S-eq:coarse-action-bounds`, the longitudinal part is
the completion by the projection onto the gradients. Together they are the Laplacian
of the components, whose fibre on a cell with one site is a scalar. We compare the real forms
on the whole torus, so the bound also holds on the excluded coset, where the regularising
projections are nonnegative.

## References

Supplement `S-prop:top-level` (b)–(c), `S-eq:coarse-action-bounds`, `S-lem:alias-summability`
(i)–(ii), `S-eq:feynman-functional`.
-/

open Filter Finset Representation CoreLean.MomentumSymbols
open scoped RealInnerProductSpace Real Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

/-- The square of the norm of a forward difference is at most `4d` times that of the function. -/
theorem sum_norm_sq_bondGradient_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {d n : ℕ} [NeZero n] (l : (Fin d → ZMod n) → E) :
    ∑ b, ‖bondGradient E l b‖ ^ 2 ≤ 4 * d * ∑ x, ‖l x‖ ^ 2 := by
  have h (μ : Fin d) : ∑ x, ‖bondGradient E l (μ, x)‖ ^ 2 ≤ 4 * ∑ x, ‖l x‖ ^ 2 := by
    have hs : ∑ x, ‖l (x + Pi.single μ 1)‖ ^ 2 = ∑ x, ‖l x‖ ^ 2 :=
      Fintype.sum_equiv (Equiv.addRight (Pi.single μ 1)) _ _ fun _ ↦ rfl
    calc
      _ ≤ ∑ x, (2 * ‖l (x + Pi.single μ 1)‖ ^ 2 + 2 * ‖l x‖ ^ 2) := by
        refine sum_le_sum fun x _ ↦ ?_
        rw [bondGradient_apply]
        nlinarith [norm_sub_le (l (x + Pi.single μ 1)) (l x), norm_nonneg
          (l (x + Pi.single μ 1) - l x), sq_nonneg (‖l (x + Pi.single μ 1)‖ - ‖l x‖)]
      _ = _ := by rw [sum_add_distrib, ← mul_sum, ← mul_sum, hs]; ring
  rw [Fintype.sum_prod_type]
  refine (sum_le_sum fun μ _ ↦ h μ).trans_eq ?_
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

namespace ZeroCouplingSetting

open GaugeGroup
open scoped TowerAction

attribute [local instance] AddAction.prodSnd

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}

local notation "lie" => G.lieInput_of_compactSpace
local notation "𝔤ᶜ" => G.lieCSubmodule lie
local notation "cellForm" D => RealForm.piLp (fun _ : D ↦ LieSpace.realForm lie) 2
local notation "scale" n:max => ((L : ℝ) ^ (n + 1))
local notation:max "hodge" P:max n:max m:max =>
  (levelHessian lie (1 : Config N (ZeroCouplingSetting.levelSize P n m (n + 1))) +
    covariantDerivative lie 1 (1 : Config N (ZeroCouplingSetting.levelSize P n m (n + 1))) ∘ₗ
      LinearMap.adjoint
        (covariantDerivative lie 1 (1 : Config N (ZeroCouplingSetting.levelSize P n m (n + 1)))))

/-- The coarse gauge action at `U = 1` is bounded by the inverse spacing. -/
theorem norm_sq_chainLevelGaugeAction_one_le (P : ZeroCouplingSetting G L) {n m j : ℕ}
    (hj : j ≤ n + 1) (w : LieSpace.L2 lie (Site (P.levelSize n m j))) :
    ‖P.chainLevelGaugeAction n m 1 j w‖ ^ 2 ≤ 16 * ((L : ℝ) ^ j)⁻¹ ^ 2 * ‖w‖ ^ 2 := by
  have h := sum_norm_sq_bondGradient_le w.ofLp
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
  simp only [P.ofLp_chainLevelGaugeAction_one hj, Pi.smul_apply, norm_smul, mul_pow,
    Real.norm_eq_abs, sq_abs, ← mul_sum]
  refine (mul_le_mul_of_nonneg_left h (sq_nonneg _)).trans_eq ?_
  push_cast
  ring

/-- The completion on the gradients dominates `D̄ D̄ᵀ`: the regularised Laplacian
`D̄ᵀ D̄ + P₀` is at most `17` at every level. -/
theorem norm_sq_adjoint_le_inner_cosetLevelRangeProj_one {H : Type*} [AddCommGroup H] [Fintype H]
    (P : ZeroCouplingSetting G L) {n m j : ℕ} (hj : j ≤ n + 1)
    (θ : H →+ Site ((P.chainScales n m).cellNum (n + 1))) (ψ : AddChar H ℂ)
    (z : LieSpace.L2 lie (Fin 4 × Site (P.levelSize n m j))) :
    17⁻¹ * ‖(P.chainLevelGaugeAction n m 1 j).adjoint z‖ ^ 2 ≤
      ⟪z, P.cosetLevelRangeProj n m θ ψ 1 j z⟫ := by
  have hP := (P.isUnitary_levelSiteRep n m θ j).inner_realBlochProj_self (ψ₀ := ψ) (ψ.blochPair 0)
  rw [cosetLevelRangeProj, LinearMap.comp_apply, LinearMap.comp_apply,
    ← LinearMap.adjoint_inner_left (P.chainLevelGaugeAction n m 1 j)]
  refine (isPositive_cosetLevelLaplacian j).mul_norm_sq_le_re_inner_ringInverse
    (isUnit_cosetLevelLaplacian_one θ ψ hj) (by norm_num) (fun w ↦ ?_) _
  have ha : ((L : ℝ) ^ j)⁻¹ ^ 2 ≤ 1 := pow_le_one₀ (by positivity)
    (inv_le_one_of_one_le₀ (one_le_pow₀ (Nat.one_le_cast.2 P.odd_L.pos)))
  have hD := (P.norm_sq_chainLevelGaugeAction_one_le hj w).trans
    (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by norm_num) ha) (sq_nonneg _))
  have hw : ‖(P.levelSiteRep n m θ j).realBlochProj ψ (ψ.blochPair 0) w‖ ≤ ‖w‖ := by
    by_contra! h
    have hi := real_inner_le_norm w ((P.levelSiteRep n m θ j).realBlochProj ψ (ψ.blochPair 0) w)
    rw [hP w, sq] at hi
    exact hi.not_gt (mul_lt_mul_of_pos_right h ((norm_nonneg _).trans_lt h))
  rw [RCLike.re_to_real, cosetLevelLaplacian, LinearMap.add_apply, inner_add_right, hP w,
    LinearMap.comp_apply, LinearMap.adjoint_inner_right, real_inner_self_eq_norm_sq]
  nlinarith [pow_le_pow_left₀ (norm_nonneg _) hw 2]

/-- **The completed transverse form dominates the coarse Hodge Laplacian** (`S-prop:top-level`
(c)). On the transverse fields this is `S-eq:coarse-action-bounds`; on the gradients the form
is the identity. -/
theorem eventually_mul_inner_hodge_le_inner_cosetLevelSplitForm [ConnectedSpace G.carrier] :
    ∀ᶠ P in regime G L, ∀ n m : ℕ, ∀ q : Site ((P.chainScales n m).cellNum (n + 1)),
      ∀ z : LieSpace.L2 lie (Fin 4 × Site (P.levelSize n m (n + 1))),
        min minimalFormLowerConst 17⁻¹ * (scale n)⁻¹ ^ 2 * ⟪z, (hodge P n m) z⟫ ≤
          ⟪z, P.cosetLevelSplitForm n m (AddMonoidHom.id _) (planeWave q) 1 (n + 1) z⟫ := by
  filter_upwards [eventually_mul_inner_levelHessian_le_inner_cosetLevelTransverseForm]
    with P hP n m q z
  have hQ : (P.cosetLevelRangeProj n m (AddMonoidHom.id _) (planeWave q) 1 (n + 1)).IsPositive :=
    (isPositive_cosetLevelLaplacian (n + 1)).ringInverse.conj_adjoint _
  have h₁ := hP n m q (z - P.cosetLevelRangeProj n m (AddMonoidHom.id _) (planeWave q) 1 _ z)
  rw [show ⟪z - P.cosetLevelRangeProj n m (AddMonoidHom.id _) (planeWave q) 1 _ z,
      levelHessian lie 1 (z - P.cosetLevelRangeProj n m (AddMonoidHom.id _) (planeWave q) 1 _ z)⟫ =
        ⟪z, levelHessian lie 1 z⟫ from inner_levelHessian_sub_chainLevelGaugeAction P le_rfl z _,
    inner_sub_left, hQ.isSymmetric, ← inner_sub_right] at h₁
  have h₂ := P.norm_sq_adjoint_le_inner_cosetLevelRangeProj_one le_rfl (AddMonoidHom.id _)
    (planeWave q) z
  rw [P.chainLevelGaugeAction_one le_rfl, covariantDerivative_ofReal_eq_inv_smul, map_smulₛₗ,
    LinearMap.smul_apply, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs] at h₂
  have hH := (isPositive_levelHessian_one (N := N) (n := P.levelSize n m (n + 1)) lie
    ).inner_nonneg_right z
  have hD (D : LieSpace.L2 lie (Site (P.levelSize n m (n + 1))) →ₗ[ℝ]
      LieSpace.L2 lie (Fin 4 × Site (P.levelSize n m (n + 1)))) :
      ⟪z, (D ∘ₗ D.adjoint) z⟫ = ‖D.adjoint z‖ ^ 2 := by
    rw [LinearMap.comp_apply, ← LinearMap.adjoint_inner_left, real_inner_self_eq_norm_sq]
  rw [LinearMap.add_apply, inner_add_right, hD, mul_add, cosetLevelSplitForm,
    LinearMap.add_apply, inner_add_right]
  refine add_le_add ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (min_le_left _ _)
    (by positivity)) hH).trans h₁) (le_trans ?_ h₂)
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)

/-- The fibres of the coarse Hodge Laplacian at the top level are the scalars `s(p)`
(`S-eq:feynman-functional`), the cell having one site. -/
theorem hasFibreSymbol_levelHessian_add_covariantDerivative_comp_adjoint_top
    (P : ZeroCouplingSetting G L) (n : ℕ) :
    HasFibreSymbol atTop (fun m ↦ P.towerBondChart n m (n + 1) le_rfl)
      (fun m ↦ P.towerBondChart n m (n + 1) le_rfl)
      (fun m ↦ (cellForm (Fin 4 × Site (P.levelSize n m (n + 1)))).extend (hodge P n m))
      fun p ↦ (Del0 p.ofLp : ℂ) • 1 := by
  have := P.neZero_pow (n + 1 - (n + 1))
  have ha : (L : ℝ) ^ (n + 1) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 P.odd_L.pos.ne')
  filter_upwards [P.hasFibreSymbol_adjoint_comp_chainLevelGaugeAction_one n (n + 1) le_rfl]
    with m hm q
  have hD : (covariantDerivative lie 1 (1 : Config N (P.levelSize n m (n + 1)))).adjoint ∘ₗ
      covariantDerivative lie 1 1 = (scale n) ^ 2 •
        ((P.chainLevelGaugeAction n m 1 (n + 1)).adjoint ∘ₗ
          P.chainLevelGaugeAction n m 1 (n + 1)) := by
    rw [P.chainLevelGaugeAction_one le_rfl, covariantDerivative_ofReal_eq_inv_smul, map_smulₛₗ,
      LinearMap.smul_comp, LinearMap.comp_smul, smul_smul, smul_smul, conj_trivial,
      show (scale n) ^ 2 * (scale n)⁻¹ * (scale n)⁻¹ = 1 by field_simp, one_smul]
  rw [extend_levelHessian_one_add_covariantDerivative_comp_adjoint_one, hD, RealForm.extend_smul,
    map_smul, towerBondChart, blochFibre_smul, blochFibre_prodSndMap, hm q, levelGaugeSymbol,
    adjoint_comp_boxGradientSymbol_of_one _ (by simp), map_smul, smul_smul, Module.End.one_eq_id,
    LinearMap.prodSndMap_id, ← Complex.ofReal_mul]
  congr 2
  field_simp

/-- **The inverse of the top form at the trivial configuration** (`S-prop:top-level` (c),
`S-eq:coarse-action-bounds`): in fine units its fibre at a momentum `p ≢ 0` is at most
`C L^(2(n+1)) d(p)⁻²`. The constant is chosen before the setting, the level and the torus. This
is the field `propagator` of `HasTopFibreBoundsAlong`, on the excluded coset as well. -/
theorem exists_eventually_norm_blochFibre_ringInverse_levelSplitFormFamily_zero_le
    [ConnectedSpace G.carrier] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ P in regime G L, ∀ n : ℕ, ∀ᶠ m in atTop,
      ∀ q q' : Site ((P.chainScales n m).cellNum (n + 1)), q' ≠ 0 →
        ‖LinearMap.toContinuousLinearMap
          (blochFibre (P.towerBondChart n m (n + 1) le_rfl) (P.towerBondChart n m (n + 1) le_rfl)
            (planeWave q') ((cellForm (Fin 4 × Site (P.levelSize n m (n + 1)))).extend
              ((Ring.inverse (P.levelSplitFormFamily n m q (n + 1) 0) :
                LieSpace.L2 lie (Fin 4 × Site (P.levelSize n m (n + 1))) →L[ℝ]
                  LieSpace.L2 lie (Fin 4 × Site (P.levelSize n m (n + 1)))) :
                LieSpace.L2 lie (Fin 4 × Site (P.levelSize n m (n + 1))) →ₗ[ℝ]
                  LieSpace.L2 lie (Fin 4 × Site (P.levelSize n m (n + 1))))))‖ ≤
          C * (scale n) ^ 2 * momentumDist (torusMomentum q') ^ (-2 : ℝ) := by
  obtain ⟨C, hC, hI⟩ := (cellForm (Fin 4 × (Fin 4 → Fin 1))).exists_norm_ringInverse_le
  have hI' (n : ℕ) : ∀ (T : Module.End ℂ (Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - (n + 1)))) → 𝔤ᶜ))
      (c : ℝ), 0 < c → (∀ v, c * ((cellForm (Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - (n + 1)))))
        ).sesqExtend (innerₗ _) v v).re ≤
          ((cellForm (Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - (n + 1)))))).sesqExtend
            (innerₗ _) (T v) v).re) →
        ‖LinearMap.toContinuousLinearMap (Ring.inverse T)‖ ≤ C * c⁻¹ := by
    rw [Nat.sub_self, pow_zero]
    exact hI
  have hk : 0 < min minimalFormLowerConst 17⁻¹ := lt_min minimalFormLowerConst_pos (by norm_num)
  refine ⟨C * ((min minimalFormLowerConst 17⁻¹)⁻¹ * (π ^ 2 / 4)), by positivity, ?_⟩
  filter_upwards [eventually_mul_inner_hodge_le_inner_cosetLevelSplitForm,
    eventually_analyticAt_chainLandauConfig] with P hP hA n
  filter_upwards [P.hasFibreSymbol_levelHessian_add_covariantDerivative_comp_adjoint_top n]
    with m hm q q' hq'
  have hd : 0 < momentumDist (torusMomentum q') := momentumDist_torusMomentum_pos_iff.mpr hq'
  have ha : 0 < scale n := pow_pos (Nat.cast_pos.mpr P.odd_L.pos) _
  have hA₁ := (P.isTranslationCovariant_cosetLevelSplitForm (n := n) (m := m)
    (AddMonoidHom.id _) (planeWave q) le_rfl).isIntertwiningMap_apply_one
  have hH := (isTranslationCovariant_levelHessian lie
    ((P.towerTranslationHom n m (n + 1)).comp (AddMonoidHom.id _))).isIntertwiningMap_apply_one
  have hD := isTranslationCovariant_covariantDerivative lie
    ((P.towerTranslationHom n m (n + 1)).comp (AddMonoidHom.id _)) 1
  have hDD := (hD.comp (hD.adjoint isUnitary_siteTranslationRep isUnitary_bondTranslationRep)
    ).isIntertwiningMap_apply_one
  have hc := isComplexification_bondTranslationRep (P.towerTranslationHom n m (n + 1)) lie
  have hT : (translation ℂ 𝔤ᶜ _ _).IsIntertwiningMap (translation ℂ 𝔤ᶜ _ _)
      ((cellForm (Fin 4 × Site (P.levelSize n m (n + 1)))).extend
        (P.cosetLevelSplitForm n m (AddMonoidHom.id _) (planeWave q) 1 (n + 1))) :=
    hc.isIntertwiningMap_extend hA₁
  have hU : IsUnit ((cellForm (Fin 4 × Site (P.levelSize n m (n + 1)))).extend
      (P.cosetLevelSplitForm n m (AddMonoidHom.id _) (planeWave q) 1 (n + 1))) := by
    rw [← RealForm.extendAlgHom_apply]
    exact (isUnit_cosetLevelSplitForm_one _ _ le_rfl).map _
  rw [coe_ringInverse_configFamily, (hA n m).1, RealForm.extend_ringInverse,
    hT.blochFibre_ringInverse hU]
  refine (hI' n _ (min minimalFormLowerConst 17⁻¹ * (scale n)⁻¹ ^ 2 *
    Del0 (torusMomentum q').ofLp) (by have := Del0_ofLp_pos hd; positivity) fun v ↦ ?_).trans ?_
  · have h := mul_re_sesqExtend_le_re_sesqExtend_blochFibre_extend
      (P.towerBondChart n m (n + 1) le_rfl) (LieSpace.realForm lie)
      (hc.isIntertwiningMap_extend (hA₁.sub ((hH.add hDD).smul
        (min minimalFormLowerConst 17⁻¹ * (scale n)⁻¹ ^ 2)))) (r := 0) (fun f ↦ by
          rw [zero_mul, LinearMap.sub_apply, inner_sub_right, LinearMap.smul_apply,
            inner_smul_right, sub_nonneg]
          exact hP n m q f) (planeWave q') v
    rw [zero_mul, RealForm.extend_sub, RealForm.extend_smul, blochFibre_sub, blochFibre_smul,
      hm q', smul_smul, LinearMap.sub_apply, map_sub, LinearMap.sub_apply, Complex.sub_re,
      sub_nonneg, LinearMap.smul_apply, one_apply_eq_self, map_smul, LinearMap.smul_apply,
      smul_eq_mul, ← Complex.ofReal_mul, Complex.re_ofReal_mul] at h
    exact h
  · rw [Real.rpow_neg hd.le, Real.rpow_two, mul_inv, mul_inv, inv_pow, inv_inv]
    have h := mul_le_mul_of_nonneg_left (inv_Del0_ofLp_le (torusMomentum q'))
      (show 0 ≤ C * ((min minimalFormLowerConst 17⁻¹)⁻¹ * (scale n) ^ 2) by positivity)
    linarith

end ZeroCouplingSetting

end CoreLean.WilsonLoop
