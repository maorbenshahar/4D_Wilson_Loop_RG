import CoreLean.WilsonLoop.Core.AliasGaugeParameter
import CoreLean.WilsonLoop.Core.CurvaturePairing
import CoreLean.WilsonLoop.Core.FineMinimiser
import CoreLean.WilsonLoop.Core.PlaneWaveSymbol
import Mathlib.Analysis.Normed.Module.DoubleDual

/-!
# The gauge parameter of the Landau minimiser on the torus

The trivial Landau minimiser `A = H₀ z` of a plane wave `z e^{ip·y}` of `T^{(k)}` on the fine
lattice, and its gauge parameter `φ = (∂^*∂)⁻¹ ∂^* A`: the supremum bound
`‖φ‖ + ‖∂φ‖ ≤ C |z|`, for transverse `z` and `p ≠ 0`, uniformly in the scales.

## Main definitions

* `bondDivergence`: the transpose `∂^*` of the gradient `bondGradient` of the torus.
* `Scales.IsLandauMinimiser`: the first-order conditions which characterise the fields `H₀ B`,
  tested against real scalar fields, for the values in any real vector space.

## Main statements

* `Scales.IsLandauMinimiser.isLandauFibreMinimiser`: the Fourier coefficients of a Landau minimiser
  on each coarse fibre form an `IsLandauFibreMinimiser`.
* `Scales.exists_norm_gaugeParameter_le`: the supremum bound of `S-lem:gauge-parameter`.

## Implementation notes

The conditions are tested with real scalar fields, so that they pass through real linear maps of the
values (`Scales.IsLandauMinimiser.map`): the bound for the values in a complex normed space
follows from the scalar one by the continuous linear functionals.

## References

* Supplement `S-lem:gauge-parameter`, `S-eq:gauge-parameter-symbol`; Core `def:landau-gauge`,
  `prop:momentum-space`.
-/

open Finset CoreLean.MomentumMinimal CoreLean.MomentumSymbols
open scoped Real ComplexConjugate

noncomputable section

namespace CoreLean.WilsonLoop

/-! ### The divergence -/

section Divergence

variable {d n : ℕ} {M : Type*} [AddCommGroup M] [Module ℝ M]

variable (M) in
/-- **The divergence** `(∂^*A)(x) = Σ_μ (A(μ, x - e_μ) - A(μ, x))` of a field on the bonds of the
torus, the transpose of `bondGradient` (Core `def:differences`(i) at `U = 1`, on the unit
lattice). -/
def bondDivergence : (Fin d × (Fin d → ZMod n) → M) →ₗ[ℝ] ((Fin d → ZMod n) → M) where
  toFun A x := ∑ μ, (A (μ, x - Pi.single μ 1) - A (μ, x))
  map_add' A B := by
    funext x
    simp only [Pi.add_apply, ← sum_add_distrib]
    exact sum_congr rfl fun _ _ ↦ by abel
  map_smul' c A := by
    funext x
    simp only [Pi.smul_apply, RingHom.id_apply, ← smul_sub, smul_sum]

theorem bondDivergence_apply (A : Fin d × (Fin d → ZMod n) → M) (x : Fin d → ZMod n) :
    bondDivergence M A x = ∑ μ, (A (μ, x - Pi.single μ 1) - A (μ, x)) :=
  rfl

/-- **The divergence commutes with the additive maps of the values.** -/
theorem bondDivergence_comp {N F : Type*} [AddCommGroup N] [Module ℝ N] [FunLike F M N]
    [AddMonoidHomClass F M N] (f : F) (A : Fin d × (Fin d → ZMod n) → M) (x : Fin d → ZMod n) :
    bondDivergence N (fun b ↦ f (A b)) x = f (bondDivergence M A x) := by
  simp only [bondDivergence_apply, map_sum, map_sub]

/-- The divergence of a transported field is the transported divergence. -/
theorem bondDivergence_formCast {n' : ℕ} (h : n = n') (A : Fin 4 × Site n → M) (x : Site n') :
    bondDivergence M (formCast M h A) x = bondDivergence M A (x.cast h.symm) := by
  subst h
  rfl

/-- The gradient of a transported function is the transported gradient. -/
theorem bondGradient_comp_cast {n' : ℕ} (h : n = n') (l : Site n → M) :
    bondGradient M (fun x : Site n' ↦ l (x.cast h.symm)) = formCast M h (bondGradient M l) := by
  subst h
  rfl

/-- **The divergence is the transpose of the gradient.** -/
theorem sum_inner_bondGradient [NeZero n] {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (l : (Fin d → ZMod n) → E) (A : Fin d × (Fin d → ZMod n) → E) :
    ∑ b, inner ℝ (bondGradient E l b) (A b) = ∑ x, inner ℝ (l x) (bondDivergence E A x) := by
  simp only [Fintype.sum_prod_type, bondGradient_apply, bondDivergence_apply, inner_sum,
    inner_sub_left, inner_sub_right]
  rw [sum_comm (γ := Fin d → ZMod n)]
  refine sum_congr rfl fun μ _ ↦ ?_
  have h := Equiv.sum_comp (Equiv.addRight (Pi.single μ 1 : Fin d → ZMod n))
    fun x ↦ inner ℝ (l x) (A (μ, x - Pi.single μ 1))
  simp only [Equiv.coe_addRight, add_sub_cancel_right] at h
  rw [sum_sub_distrib, sum_sub_distrib, h]

variable {K : ℕ} [NeZero K]

/-- **The divergence in momentum space**: multiplication by the conjugate gradient symbol. -/
theorem hat_bondDivergence (A : Fin 4 × Site K → ℂ) (θ : Site K) :
    TorusFourier.hat (bondDivergence ℂ A) θ =
      ip (d1sym (momentum θ)) (bondTransform A θ) := by
  have h (μ : Fin 4) : TorusFourier.hat (fun x ↦ A (μ, x + -Pi.single μ 1) - A (μ, x)) θ =
      conj (d1sym (momentum θ) μ) * bondTransform A θ μ := by
    simp only [TorusFourier.hat_sub]
    rw [TorusFourier.hat_shift fun x ↦ A (μ, x),
      ← gradientSymbol_planeWave_eq_d1sym, gradientSymbol, planeWave_apply_eq_ch, map_sub,
      TorusFourier.conj_ch, TorusFourier.ch_neg_left, map_one, sub_mul, one_mul]
    rfl
  rw [ip, ← sum_congr rfl fun μ _ ↦ h μ]
  simp only [TorusFourier.hat, bondDivergence_apply, sub_eq_add_neg, mul_sum]
  exact sum_comm

private theorem ip_smul_left (a : ℂ) (x y : Fin 4 → ℂ) : ip (a • x) y = conj a * ip x y := by
  simp only [ip, mul_sum, Pi.smul_apply, smul_eq_mul, map_mul, mul_assoc]

private theorem ip_smul_right (a : ℂ) (x y : Fin 4 → ℂ) : ip x (a • y) = a * ip x y := by
  simp only [ip, mul_sum, Pi.smul_apply, smul_eq_mul, mul_left_comm]

private theorem nsq_smul (a : ℂ) (x : Fin 4 → ℂ) : nsq (a • x) = ‖a‖ ^ 2 * nsq x := by
  simp only [nsq, mul_sum, Pi.smul_apply, norm_smul, mul_pow]

private theorem ip_self (x : Fin 4 → ℂ) : ip x x = nsq x := by
  simp [ip, nsq, Complex.conj_mul']

/-- The values of a function on the torus are bounded by the mean of the norms of its transform. -/
theorem norm_apply_le_sum_norm_hat (f : Site K → ℂ) (x : Site K) :
    ‖f x‖ ≤ ((K : ℝ) ^ 4)⁻¹ * ∑ θ, ‖TorusFourier.hat f θ‖ := by
  conv_lhs => rw [← TorusFourier.inv_hat f, TorusFourier.inv, norm_mul, norm_inv, norm_pow,
    Complex.norm_natCast]
  gcongr
  exact (norm_sum_le _ _).trans_eq (sum_congr rfl fun θ _ ↦ by
    rw [norm_mul, TorusFourier.norm_ch, one_mul])

/-- **The normal equation of the gauge parameter in momentum space.** -/
theorem nsq_mul_hat_eq_ip {A : Fin 4 × Site K → ℂ} {φ : Site K → ℂ}
    (h : bondDivergence ℂ (bondGradient ℂ φ) = bondDivergence ℂ A) (θ : Site K) :
    (nsq (d1sym (momentum θ)) : ℂ) * TorusFourier.hat φ θ =
      ip (d1sym (momentum θ)) (bondTransform A θ) := by
  rw [← hat_bondDivergence, ← h, hat_bondDivergence, bondTransform_bondGradient,
    gradientSymbol_planeWave_eq_d1sym, ip_smul_right, ip_self, mul_comm]

/-- The divergence of a plane wave. -/
theorem bondDivergence_planeWaveField (θ : Site K) (c : Fin 4 → ℂ) (x : Site K) :
    bondDivergence ℂ (planeWaveField θ c) x = ip (d1sym (momentum θ)) c * planeWave θ x := by
  simp only [bondDivergence_apply, planeWaveField, ip, sum_mul, ← gradientSymbol_planeWave_eq_d1sym,
    gradientSymbol, sub_eq_add_neg, AddChar.map_add_eq_mul, planeWave_apply_eq_ch, map_add, map_neg,
    map_one, TorusFourier.conj_ch, TorusFourier.ch_neg_left]
  exact sum_congr rfl fun μ _ ↦ by ring

end Divergence

/-! ### The aliases on the fine lattice -/

namespace Scales

variable (S : Scales) {k : ℕ}

/-- The gradient symbol of the fine lattice at an alias is `L^{-k}` times that in the units of
`T^{(k)}`. -/
theorem d1sym_momentum_aliasLabel (hk : k ≤ S.mT + S.k) (q : Site (S.cellNum k))
    (m : box (Blocks.half S.L k)) :
    d1sym (momentum (aliasLabel S.size q m)) =
      ((S.L ^ k : ℕ) : ℂ)⁻¹ • aliasDsym (Blocks.half S.L k) (momentum q) m := by
  funext μ
  have hn : ((S.L ^ k : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (pow_pos S.L_pos _).ne'
  have hK : ((S.cellNum k : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne _)
  have hq : (S.cellNum k : ℝ) / S.size = 1 / ((S.L ^ k : ℕ) : ℝ) := by
    rw [← S.L_pow_mul_cellNum hk, Nat.cast_mul]
    field_simp
  rw [d1sym, exp_momentum_aliasLabel, hq, Pi.smul_apply, aliasDsym, dsym,
    Blocks.two_half_add_one S.odd_L, smul_eq_mul]
  push_cast at hn ⊢
  field_simp

/-- The sums over the momenta of the fine lattice, fibre by fibre. -/
theorem sum_eq_sum_aliasLabel (hk : k ≤ S.mT + S.k) {M : Type*} [AddCommMonoid M]
    (f : Site S.size → M) :
    ∑ θ, f θ = ∑ q : Site (S.cellNum k), ∑ m : box (Blocks.half S.L k),
      f (aliasLabel S.size q m) := by
  rw [← Fintype.sum_prod_type', ← (Site.castAddEquiv (S.nn_half_cellNum hk)).toEquiv.sum_comp f,
    ← (MomentumTorus.Phi_bij (Blocks.half S.L k) (S.cellNum k)).sum_comp]
  exact sum_congr rfl fun p _ ↦ congrArg f (Site.cast_intCast _ _)

/-- **The Fourier coefficients on the coarse fibre of `q`** of a field `A` of the fine lattice, in
the normalisation of the averages: `l ↦ L^{-4k} Ǎ(q̃ + Kl)`, upstream's `MomentumTorus.fam`
(`fam_eq_bondTransform`) read on the fine lattice of the scales. -/
def fibreCoeff (k : ℕ) (A : Fin 4 × Site S.size → ℂ) (q : Site (S.cellNum k))
    (l : box (Blocks.half S.L k)) (μ : Fin 4) : ℂ :=
  (((S.L ^ k : ℕ) : ℂ) ^ 4)⁻¹ * bondTransform A (aliasLabel S.size q l) μ

theorem fam_eq_fibreCoeff (hk : k ≤ S.mT + S.k) (A : Fin 4 × Site S.size → ℂ)
    (q : Site (S.cellNum k)) :
    MomentumTorus.fam (Blocks.half S.L k) (S.cellNum k)
      (fun ν z ↦ A (ν, Site.cast (S.nn_half_cellNum hk) z)) q = S.fibreCoeff k A q :=
  funext₂ fun l μ ↦ S.fam_eq_bondTransform hk A q l μ

/-- The average of the coefficients on a fibre is the transform of `Q_k A`
(`bondTransform_levelAverage`). -/
theorem adm_fibreCoeff (hk : k ≤ S.mT + S.k) (A : Fin 4 × Site S.size → ℂ)
    (q : Site (S.cellNum k)) :
    Adm (aliasWeight (Blocks.half S.L k) (momentum q))
      (bondTransform (S.levelAverage ℂ k hk A) q) (S.fibreCoeff k A q) := fun μ ↦ by
  rw [← S.fam_eq_fibreCoeff hk, S.bondTransform_levelAverage hk]
  rfl

/-- The energy of a field of the fine lattice, fibre by fibre. -/
theorem curvatureEnergy_eq_sum_Fq (hk : k ≤ S.mT + S.k) (A : Fin 4 × Site S.size → ℂ) :
    (((S.L ^ k : ℕ) : ℝ) ^ 2)⁻¹ * curvatureEnergy A = ((S.cellNum k : ℝ) ^ 4)⁻¹ *
      ∑ q, Fq (aliasDsym (Blocks.half S.L k) (momentum q)) (S.fibreCoeff k A q) := by
  rw [← Blocks.two_half_add_one S.odd_L, ← MomentumTorus.energy0_cast _ _ (S.nn_half_cellNum hk),
    MomentumTorus.energy0_eq_sum_Fq]
  simp only [S.fam_eq_fibreCoeff hk]
  rfl

/-- Adding the field of the amplitudes `a` at the aliases of `q` changes the coefficients on the
fibre of `q` alone, by `K⁴ a`. -/
theorem fibreCoeff_add_aliasField (hk : k ≤ S.mT + S.k) (A : Fin 4 × Site S.size → ℂ)
    (q q' : Site (S.cellNum k)) (a : (Fin 4 → ℤ) → Fin 4 → ℂ) (l : box (Blocks.half S.L k)) :
    S.fibreCoeff k (A + aliasField (Blocks.half S.L k) S.size q a) q' l =
      S.fibreCoeff k A q' l + if q = q' then ((S.cellNum k : ℂ) ^ 4) • a l else 0 := by
  have hn : ((S.L ^ k : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (pow_pos S.L_pos _).ne'
  have hs : (S.size : ℂ) = (S.L ^ k : ℕ) * S.cellNum k := by
    rw [← Nat.cast_mul, S.L_pow_mul_cellNum hk]
  funext μ
  rw [fibreCoeff, bondTransform_add, Pi.add_apply, Pi.add_apply, Pi.add_apply, mul_add,
    S.bondTransform_aliasField_aliasLabel_eq_ite hk q q' a l.2, fibreCoeff]
  congr 1
  split_ifs
  · rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, hs, mul_pow, mul_assoc,
      inv_mul_cancel_left₀ (pow_ne_zero 4 hn)]
  · rw [Pi.zero_apply, mul_zero]

/-- **A minimiser of the energy under its average minimises on every fibre** (Core
`prop:momentum-space`(iv)): compare `A` with the field whose coefficients on the fibre of `q` are
replaced. -/
theorem isMinOn_Fq_fibreCoeff (hk : k ≤ S.mT + S.k) {A : Fin 4 × Site S.size → ℂ}
    (h : IsMinOn curvatureEnergy {A' | S.levelAverage ℂ k hk A' = S.levelAverage ℂ k hk A} A)
    (q : Site (S.cellNum k)) :
    IsMinOn (Fq (aliasDsym (Blocks.half S.L k) (momentum q)))
      {B | Adm (aliasWeight (Blocks.half S.L k) (momentum q))
        (bondTransform (S.levelAverage ℂ k hk A) q) B} (S.fibreCoeff k A q) := by
  intro B (hB : Adm _ _ B)
  have hK : 0 < (S.cellNum k : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne _))
  have hK' : (S.cellNum k : ℂ) ^ 4 ≠ 0 := pow_ne_zero 4 (Nat.cast_ne_zero.2 (NeZero.ne _))
  obtain ⟨a, ha⟩ : ∃ a : (Fin 4 → ℤ) → Fin 4 → ℂ, ∀ l : box (Blocks.half S.L k),
      a l = ((S.cellNum k : ℂ) ^ 4)⁻¹ • (B l - S.fibreCoeff k A q l) :=
    ⟨Function.extend Subtype.val _ 0, Subtype.val_injective.extend_apply _ _⟩
  have hav : fibreAverage (Blocks.half S.L k) (momentum q) a = 0 := by
    funext μ
    rw [fibreAverage, ← sum_coe_sort]
    calc
      _ = ((S.cellNum k : ℂ) ^ 4)⁻¹ *
          (∑ l, aliasWeight (Blocks.half S.L k) (momentum q) l μ * B l μ -
            ∑ l, aliasWeight (Blocks.half S.L k) (momentum q) l μ * S.fibreCoeff k A q l μ) := by
        rw [← sum_sub_distrib, mul_sum]
        refine sum_congr rfl fun l _ ↦ ?_
        rw [ha, aliasWeight, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
        ring
      _ = 0 := by rw [hB μ, S.adm_fibreCoeff hk A q μ, sub_self, mul_zero]
  have hle := h (show A + aliasField (Blocks.half S.L k) S.size q a ∈ _ by
    change S.levelAverage ℂ k hk _ = _
    rw [map_add, S.levelAverage_aliasField_self hk, hav]
    exact funext fun b ↦ by simp [planeWaveField])
  have hF := S.fibreCoeff_add_aliasField hk A q (a := a)
  set A' := A + aliasField (Blocks.half S.L k) S.size q a
  have hq : S.fibreCoeff k A' q = B := funext fun l ↦ by
    rw [hF, ite_eq_left rfl, ha, smul_inv_smul₀ hK', add_sub_cancel]
  have hq' (q' : Site (S.cellNum k)) (h' : q' ∈ univ.erase q) :
      S.fibreCoeff k A' q' = S.fibreCoeff k A q' := funext fun l ↦ by
    rw [hF, ite_eq_right (ne_of_mem_erase h').symm, add_zero]
  have h1 := mul_le_mul_of_nonneg_left hle
    (by positivity : 0 ≤ (((S.L ^ k : ℕ) : ℝ) ^ 2)⁻¹)
  rw [S.curvatureEnergy_eq_sum_Fq hk, S.curvatureEnergy_eq_sum_Fq hk] at h1
  have h2 := le_of_mul_le_mul_left h1 (by positivity)
  rw [← add_sum_erase _ _ (mem_univ q), ← add_sum_erase _ _ (mem_univ q), hq,
    sum_congr rfl fun q' h' ↦ by rw [← hq' q' h']] at h2
  exact le_of_add_le_add_right h2

/-! ### The Landau minimisers -/

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]

/-- **The first-order conditions of the Landau minimiser** on the fine lattice, tested with real
scalar fields (`S-lem:gauge-parameter`): `⟨∂w, ∂A⟩ = 0` where `Q_k w = 0`, and the Landau condition
`R ∂^*A = 0`, `⟨∂^*∂l, ∂^*A⟩ = 0` where `Q_k ∂l = 0`; the last constraint says that `Q'_k l` is
constant, and `l` may be taken in `ker Q'_k`. -/
structure IsLandauMinimiser (hk : k ≤ S.mT + S.k) (A : Fin 4 × Site S.size → E) : Prop where
  critical (w : Fin 4 × Site S.size → ℝ) : S.levelAverage ℝ k hk w = 0 →
    ∑ x, ∑ μ, ∑ ν, bondCurvature w μ ν x • bondCurvature A μ ν x = 0
  landau (l : Site S.size → ℝ) : S.levelAverage ℝ k hk (bondGradient ℝ l) = 0 →
    ∑ x, bondDivergence ℝ (bondGradient ℝ l) x • bondDivergence E A x = 0

namespace IsLandauMinimiser

variable {S} {hk : k ≤ S.mT + S.k} {A B : Fin 4 × Site S.size → E}

/-- The Landau minimisers are preserved by the real linear maps of the values. -/
theorem map (h : S.IsLandauMinimiser hk A) (f : E →ₗ[ℝ] F) :
    S.IsLandauMinimiser hk fun b ↦ f (A b) where
  critical w hw := by
    simpa only [bondCurvature_comp, map_sum, map_smul, map_zero] using congrArg f (h.critical w hw)
  landau l hl := by
    simpa only [bondDivergence_comp, map_sum, map_smul, map_zero] using congrArg f (h.landau l hl)

/-- The sums of Landau minimisers are Landau minimisers. -/
theorem add (h : S.IsLandauMinimiser hk A) (h' : S.IsLandauMinimiser hk B) :
    S.IsLandauMinimiser hk (A + B) where
  critical w hw := by
    simp only [bondCurvature_add, Pi.add_apply, smul_add, sum_add_distrib, h.critical w hw,
      h'.critical w hw, add_zero]
  landau l hl := by
    simp only [map_add, Pi.add_apply, smul_add, sum_add_distrib, h.landau l hl, h'.landau l hl,
      add_zero]

/-- **The first-order conditions tested with fields with values in `E`**: it is enough to test with
the fields `w X` of one direction `X ∈ E`. -/
theorem of_forall_inner {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {A : Fin 4 × Site S.size → E}
    (h₁ : ∀ δ, S.levelAverage E k hk δ = 0 → curvaturePairing E δ A = 0)
    (h₂ : ∀ l, S.levelAverage E k hk (bondGradient E l) = 0 →
      ∑ x, inner ℝ (bondDivergence E (bondGradient E l) x) (bondDivergence E A x) = 0) :
    S.IsLandauMinimiser hk A where
  critical w hw := by
    refine ext_inner_left ℝ fun X ↦ ?_
    have h := h₁ (fun b ↦ w b • X) ((S.comp_levelAverage (LinearMap.toSpanSingleton ℝ E X) hk
      w).symm.trans (by rw [hw]; exact funext fun _ ↦ zero_smul ℝ X))
    simp only [curvaturePairing_apply, bondCurvature_smul_const, real_inner_smul_left,
      ← mul_sum] at h
    simpa only [inner_sum, inner_smul_right, inner_zero_right] using
      (mul_eq_zero.1 h).resolve_left (by norm_num)
  landau l hl := by
    refine ext_inner_left ℝ fun X ↦ ?_
    let g := LinearMap.toSpanSingleton ℝ E X
    have e : bondGradient E (fun x ↦ g (l x)) = fun b ↦ g (bondGradient ℝ l b) :=
      funext fun b ↦ bondGradient_comp g l b
    have h := h₂ (fun x ↦ g (l x)) (by
      rw [e]
      exact (S.comp_levelAverage g hk _).symm.trans
        (by rw [hl]; exact funext fun _ ↦ zero_smul ℝ X))
    simp only [e, bondDivergence_comp] at h
    simpa only [g, LinearMap.toSpanSingleton_apply, real_inner_smul_left, inner_sum,
      inner_smul_right, inner_zero_right] using h

variable {A : Fin 4 × Site S.size → ℂ}

/-- A complex Landau minimiser minimises `⟨∂A, ∂A⟩` under its average. -/
theorem isMinOn_curvatureEnergy (h : S.IsLandauMinimiser hk A) :
    IsMinOn curvatureEnergy {A' | S.levelAverage ℂ k hk A' = S.levelAverage ℂ k hk A} A := by
  refine (isMinOn_curvatureEnergy_iff _ A).2 fun δ hδ ↦ ?_
  rw [curvaturePairing_eq_sum_inner (stdOrthonormalBasis ℝ ℂ)]
  refine sum_eq_zero fun i _ ↦ ?_
  let f : ℂ →ₗ[ℝ] ℝ := (innerSL ℝ (stdOrthonormalBasis ℝ ℂ i)).toLinearMap
  have hw : S.levelAverage ℝ k hk (f ∘ δ) = 0 := by
    rw [← S.comp_levelAverage, hδ]
    exact funext fun _ ↦ map_zero f
  have := (h.map f).critical _ hw
  simp only [smul_eq_mul] at this
  rw [curvaturePairing_apply]
  simp only [conj_trivial, RCLike.inner_apply, ← mul_sum]
  exact mul_eq_zero_of_right _ this

/-- The Landau condition of a complex Landau minimiser, tested with complex fields. -/
theorem sum_conj_mul_bondDivergence_eq_zero (h : S.IsLandauMinimiser hk A) {l : Site S.size → ℂ}
    (hl : S.levelAverage ℂ k hk (bondGradient ℂ l) = 0) :
    ∑ x, conj (bondDivergence ℂ (bondGradient ℂ l) x) * bondDivergence ℂ A x = 0 := by
  have key (f : ℂ →ₗ[ℝ] ℝ) :
      ∑ x, (f (bondDivergence ℂ (bondGradient ℂ l) x) : ℂ) * bondDivergence ℂ A x = 0 := by
    have hf : S.levelAverage ℝ k hk (bondGradient ℝ fun x ↦ f (l x)) = 0 := by
      rw [show bondGradient ℝ (fun x ↦ f (l x)) = f ∘ bondGradient ℂ l from
        funext fun b ↦ bondGradient_comp f l b, ← S.comp_levelAverage, hl]
      exact funext fun _ ↦ map_zero f
    refine Eq.trans (sum_congr rfl fun x _ ↦ ?_) (h.landau _ hf)
    rw [← bondDivergence_comp f, ← Complex.real_smul]
    simp only [← bondGradient_comp]
  have h₁ := key Complex.reLm
  have h₂ := key Complex.imLm
  calc
    _ = ∑ x, (((Complex.reLm (bondDivergence ℂ (bondGradient ℂ l) x) : ℝ) : ℂ) *
          bondDivergence ℂ A x - Complex.I *
        (((Complex.imLm (bondDivergence ℂ (bondGradient ℂ l) x) : ℝ) : ℂ) *
          bondDivergence ℂ A x)) := sum_congr rfl fun x _ ↦ by
      have (w : ℂ) : conj w = (w.re : ℂ) - Complex.I * w.im := by apply Complex.ext <;> simp
      rw [this, sub_mul, mul_assoc]
      rfl
    _ = 0 := by rw [sum_sub_distrib, ← mul_sum, h₁, h₂, mul_zero, sub_zero]

/-- **The Fourier coefficients of a Landau minimiser on a coarse fibre** (`S-lem:gauge-parameter`):
the fibre of `q` satisfies the constraint with the transform of `Q_k A` at `q`, has the least energy
and satisfies the Landau condition. -/
theorem isLandauFibreMinimiser (h : S.IsLandauMinimiser hk A) (q : Site (S.cellNum k)) :
    IsLandauFibreMinimiser (Blocks.half S.L k) (momentum q)
      (bondTransform (S.levelAverage ℂ k hk A) q)
      (S.fibreCoeff k A q) := by
  refine ⟨S.adm_fibreCoeff hk A q, S.isMinOn_Fq_fibreCoeff hk h.isMinOn_curvatureEnergy q,
    fun t ht ↦ ?_⟩
  -- the test with `l = Σ_m t̄_m e^{i(p + 2πm)·x}`
  obtain ⟨s, hs⟩ : ∃ s : (Fin 4 → ℤ) → ℂ, ∀ l : box (Blocks.half S.L k), s l = conj (t l) :=
    ⟨Function.extend Subtype.val _ 0, Subtype.val_injective.extend_apply _ _⟩
  set l₀ : Site S.size → ℂ :=
    ∑ m ∈ box (Blocks.half S.L k), s m • ⇑(planeWave (aliasLabel S.size q m))
  have hg : bondGradient ℂ l₀ = aliasField (Blocks.half S.L k) S.size q
      (fun m ↦ s m • d1sym (momentum (aliasLabel S.size q m))) := by
    rw [map_sum]
    refine sum_congr rfl fun m _ ↦ ?_
    rw [bondGradient_smul, bondGradient_planeWave, smul_planeWaveField]
  have h0 := h.sum_conj_mul_bondDivergence_eq_zero (l := l₀) (by
    have : fibreAverage (Blocks.half S.L k) (momentum q)
        (fun m ↦ s m • d1sym (momentum (aliasLabel S.size q m))) = 0 := by
      funext μ
      rw [fibreAverage, ← sum_coe_sort]
      calc
        _ = ((S.L ^ k : ℕ) : ℂ)⁻¹ * d1sym (momentum q) μ * conj (∑ l, t l *
            uk (2 * Blocks.half S.L k + 1) (shift (momentum q) l)) := by
          rw [map_sum, mul_sum]
          refine sum_congr rfl fun l _ ↦ ?_
          have hw := aliasWeight_mul_aliasDsym (p := momentum q) l μ
          rw [aliasWeight] at hw
          rw [hs, S.d1sym_momentum_aliasLabel hk, Pi.smul_apply, Pi.smul_apply, smul_eq_mul,
            smul_eq_mul, map_mul, Complex.conj_ofReal]
          linear_combination ((S.L ^ k : ℕ) : ℂ)⁻¹ * conj (t l) * hw
        _ = 0 := by rw [ht, map_zero, mul_zero]
    rw [hg, S.levelAverage_aliasField_self hk, this]
    exact funext fun b ↦ by simp [planeWaveField])
  have hn : ((S.L ^ k : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (pow_pos S.L_pos _).ne'
  have hd (x : Site S.size) : bondDivergence ℂ (bondGradient ℂ l₀) x =
      ∑ l : box (Blocks.half S.L k), conj (t l) *
        (nsq (d1sym (momentum (aliasLabel S.size q l))) * planeWave (aliasLabel S.size q l) x) := by
    rw [hg, aliasField, map_sum, Finset.sum_apply, ← sum_coe_sort]
    refine sum_congr rfl fun l _ ↦ ?_
    rw [bondDivergence_planeWaveField, hs, ip_smul_right, ip_self, mul_assoc]
  calc
    _ = ((S.L ^ k : ℕ) : ℂ)⁻¹ * ∑ l, t l * (nsq (d1sym (momentum (aliasLabel S.size q l))) *
          ip (d1sym (momentum (aliasLabel S.size q l)))
            (bondTransform A (aliasLabel S.size q l))) := by
      rw [mul_sum]
      refine sum_congr rfl fun l _ ↦ ?_
      rw [S.d1sym_momentum_aliasLabel hk, nsq_smul, ip_smul_left,
        show S.fibreCoeff k A q l = (((S.L ^ k : ℕ) : ℂ) ^ 4)⁻¹ •
          bondTransform A (aliasLabel S.size q l) from rfl, ip_smul_right]
      simp only [map_inv₀, norm_inv, Complex.norm_natCast, map_natCast]
      push_cast at hn ⊢
      field_simp
    _ = ((S.L ^ k : ℕ) : ℂ)⁻¹ *
          ∑ x, conj (bondDivergence ℂ (bondGradient ℂ l₀) x) * bondDivergence ℂ A x := by
      congr 1
      simp only [hd, map_sum, sum_mul]
      rw [sum_comm]
      refine sum_congr rfl fun l _ ↦ ?_
      rw [← hat_bondDivergence, TorusFourier.hat, mul_sum, mul_sum]
      refine sum_congr rfl fun x _ ↦ ?_
      rw [map_mul, map_mul, Complex.conj_conj, Complex.conj_ofReal, planeWave_apply_eq_ch,
        TorusFourier.conj_ch]
      ring
    _ = 0 := by rw [h0, mul_zero]

end IsLandauMinimiser

/-! ### The supremum bound -/

/-- The scalar case of `exists_norm_gaugeParameter_le`. -/
private theorem exists_norm_gaugeParameter_le_scalar :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (S : Scales) {k : ℕ} (hk : k ≤ S.mT + S.k) {q : Site (S.cellNum k)}, q ≠ 0 →
      ∀ {z : Fin 4 → ℂ}, ip (d1sym (momentum q)) z = 0 →
      ∀ {A : Fin 4 × Site S.size → ℂ}, S.IsLandauMinimiser hk A →
        S.levelAverage ℂ k hk A = planeWaveField q z →
      ∀ {φ : Site S.size → ℂ}, bondDivergence ℂ (bondGradient ℂ φ) = bondDivergence ℂ A →
        ∑ x, φ x = 0 →
        (∀ x, ((S.L ^ k : ℕ) : ℝ)⁻¹ * ‖φ x‖ ≤ C * √(nsq z)) ∧
          ∀ b, ‖bondGradient ℂ φ b‖ ≤ C * √(nsq z) := by
  obtain ⟨C, hC, hs⟩ := exists_sum_norm_fibrePotential_le
  refine ⟨C, hC, fun S k hk q hq z hz A hA hQ φ hφ h0 ↦ ?_⟩
  have hn : 0 < ((S.L ^ k : ℕ) : ℝ) := Nat.cast_pos.2 (pow_pos S.L_pos _)
  have hK : 0 < (S.cellNum k : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne _))
  have hN : (S.size : ℝ) = (S.L ^ k : ℕ) * S.cellNum k := by
    rw [← Nat.cast_mul, S.L_pow_mul_cellNum hk]
  -- the coefficients of `φ` on the fibres
  have hc (q' : Site (S.cellNum k)) (l : box (Blocks.half S.L k)) :
      ip (aliasDsym (Blocks.half S.L k) (momentum q') l) (S.fibreCoeff k A q' l) =
        (((S.L ^ k : ℕ) : ℂ) ^ 5)⁻¹ * (nsq (aliasDsym (Blocks.half S.L k) (momentum q') l) *
          TorusFourier.hat φ (aliasLabel S.size q' l)) := by
    have := nsq_mul_hat_eq_ip hφ (aliasLabel S.size q' l)
    have hn' : ((S.L ^ k : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.cast_ne_zero.1 hn.ne')
    rw [S.d1sym_momentum_aliasLabel hk, nsq_smul, ip_smul_left] at this
    rw [show S.fibreCoeff k A q' l = (((S.L ^ k : ℕ) : ℂ) ^ 4)⁻¹ •
      bondTransform A (aliasLabel S.size q' l) from rfl, ip_smul_right]
    simp only [map_inv₀, norm_inv, Complex.norm_natCast, map_natCast] at this
    push_cast at hn' this ⊢
    field_simp at this ⊢
    linear_combination -this
  have hoff (q' : Site (S.cellNum k)) (hq' : q' ≠ q) (l : box (Blocks.half S.L k)) :
      TorusFourier.hat φ (aliasLabel S.size q' l) = 0 := by
    have h' := hA.isLandauFibreMinimiser q'
    rw [hQ, bondTransform_planeWaveField, ite_eq_right hq'] at h'
    have h1 := h'.ip_eq_zero (abs_momentum_le q') l
    rw [hc, mul_eq_zero, mul_eq_zero, Complex.ofReal_eq_zero] at h1
    refine (h1.resolve_left (inv_ne_zero (pow_ne_zero 5
      (Nat.cast_ne_zero.2 (Nat.cast_ne_zero.1 hn.ne'))))).elim (fun h2 ↦ ?_) id
    have h3 : aliasLabel S.size q' l = 0 := by
      by_contra h4
      refine (Del0_pos (abs_momentum_le _) fun h ↦ h4 (momentum_eq_zero_iff.1 h)).ne' ?_
      rw [← nsq_d1sym, S.d1sym_momentum_aliasLabel hk, nsq_smul, h2, mul_zero]
    simpa [h3, TorusFourier.hat, TorusFourier.ch_zero_left] using h0
  have key : ∑ θ, (((S.L ^ k : ℕ) : ℝ)⁻¹ + √(nsq (d1sym (momentum θ)))) *
      ‖TorusFourier.hat φ θ‖ ≤ (S.size : ℝ) ^ 4 * (C * √(nsq z)) := by
    rw [S.sum_eq_sum_aliasLabel hk, sum_eq_single_of_mem q (mem_univ q) fun q' _ hq' ↦
      sum_eq_zero fun l _ ↦ by rw [hoff q' hq', norm_zero, mul_zero]]
    have hz' : ip (d1sym (momentum q)) (((S.cellNum k : ℂ) ^ 4) • z) = 0 := by
      rw [ip_smul_right, hz, mul_zero]
    have h' := hA.isLandauFibreMinimiser q
    rw [hQ, bondTransform_planeWaveField, ite_eq_left rfl] at h'
    have hp0 : momentum q ≠ 0 := fun h ↦ hq (momentum_eq_zero_iff.1 h)
    have h1 := hs _ (abs_momentum_le q) hp0 hz' h'
    rw [nsq_smul, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _), norm_pow,
      Complex.norm_natCast] at h1
    calc
      _ = ((S.L ^ k : ℕ) : ℝ) ^ 4 * ∑ l, (1 + √(nsq (aliasDsym (Blocks.half S.L k)
            (momentum q) l))) * ‖fibrePotential (aliasDsym (Blocks.half S.L k) (momentum q) l)
              (S.fibreCoeff k A q l)‖ := by
        rw [mul_sum]
        refine sum_congr rfl fun l _ ↦ ?_
        have hD := nsq_aliasDsym_pos (Blocks.half S.L k) (abs_momentum_le q) hp0 l
        rw [fibrePotential, hc, S.d1sym_momentum_aliasLabel hk, nsq_smul,
          Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _), norm_div, norm_mul, norm_mul,
          Complex.norm_real, Real.norm_of_nonneg hD.le]
        simp only [norm_inv, norm_pow, Complex.norm_natCast]
        field_simp
      _ ≤ ((S.L ^ k : ℕ) : ℝ) ^ 4 * (C * ((S.cellNum k : ℝ) ^ 4 * √(nsq z))) := by gcongr
      _ = _ := by rw [hN]; ring
  have hS : 0 < ((S.size : ℝ) ^ 4) := by rw [hN]; positivity
  rw [← inv_mul_le_iff₀ hS] at key
  refine ⟨fun x ↦ le_trans ?_ key, fun b ↦ le_trans ?_ key⟩
  · refine (mul_le_mul_of_nonneg_left (norm_apply_le_sum_norm_hat φ x) (by positivity)).trans ?_
    rw [mul_left_comm, mul_sum]
    gcongr
    exact le_add_of_nonneg_right (Real.sqrt_nonneg _)
  · refine (norm_apply_le_sum_norm_hat (fun x ↦ bondGradient ℂ φ (b.1, x)) b.2).trans ?_
    gcongr with θ
    have h1 : TorusFourier.hat (fun x ↦ bondGradient ℂ φ (b.1, x)) θ =
        TorusFourier.hat φ θ * d1sym (momentum θ) b.1 := by
      have := congrFun (bondTransform_bondGradient φ θ) b.1
      rwa [gradientSymbol_planeWave_eq_d1sym] at this
    rw [h1, norm_mul, mul_comm]
    gcongr
    refine le_add_of_nonneg_of_le (by positivity) (Real.le_sqrt_of_sq_le ?_)
    exact single_le_sum (f := fun μ ↦ ‖d1sym (momentum θ) μ‖ ^ 2) (fun _ _ ↦ sq_nonneg _)
      (mem_univ b.1)

/-- **The gauge parameter of the trivial minimiser is bounded in the supremum norm, with its
gradient** (Supplement `S-lem:gauge-parameter`), with a constant which depends on nothing: for a
label `q ≠ 0` of `T^{(k)}` and a transverse amplitude `z`, let `A` be the Landau minimiser with the
average `z e^{ip·y}`, and `φ` its gauge parameter, `∂^*∂φ = ∂^*A` with mean `0`.  Then
`L^{-k} ‖φ‖_∞ + ‖∂φ‖_∞ ≤ C |z|`, `φ` and `∂` in the units of the fine lattice. -/
theorem exists_norm_gaugeParameter_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (S : Scales) {k : ℕ} (hk : k ≤ S.mT + S.k) {q : Site (S.cellNum k)}, q ≠ 0 →
      ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {z : Fin 4 → E},
        ∑ μ, conj (d1sym (momentum q) μ) • z μ = 0 →
      ∀ {A : Fin 4 × Site S.size → E}, S.IsLandauMinimiser hk A →
        S.levelAverage E k hk A = (fun b ↦ planeWave q b.2 • z b.1) →
      ∀ {φ : Site S.size → E}, bondDivergence E (bondGradient E φ) = bondDivergence E A →
        ∑ x, φ x = 0 →
        ((S.L ^ k : ℕ) : ℝ)⁻¹ * ‖φ‖ + ‖bondGradient E φ‖ ≤ C * √(∑ μ, ‖z μ‖ ^ 2) := by
  obtain ⟨C, hC, hs⟩ := exists_norm_gaugeParameter_le_scalar
  refine ⟨2 * C, by positivity, fun S k hk q hq E _ _ z hz A hA hQ φ hφ h0 ↦ ?_⟩
  have key (f : StrongDual ℂ E) :
      (∀ x, ((S.L ^ k : ℕ) : ℝ)⁻¹ * ‖f (φ x)‖ ≤ C * √(∑ μ, ‖z μ‖ ^ 2) * ‖f‖) ∧
        ∀ b, ‖f (bondGradient E φ b)‖ ≤ C * √(∑ μ, ‖z μ‖ ^ 2) * ‖f‖ := by
    let g : E →ₗ[ℝ] ℂ := f.toLinearMap.restrictScalars ℝ
    have hb : √(nsq fun μ ↦ f (z μ)) ≤ √(∑ μ, ‖z μ‖ ^ 2) * ‖f‖ := by
      rw [← Real.sqrt_sq (norm_nonneg f), ← Real.sqrt_mul (by positivity), sum_mul]
      refine Real.sqrt_le_sqrt (sum_le_sum fun μ _ ↦ ?_)
      rw [← mul_pow, mul_comm]
      exact pow_le_pow_left₀ (norm_nonneg _) (f.le_opNorm _) 2
    have h := hs S hk hq (z := fun μ ↦ f (z μ)) (A := fun b ↦ g (A b)) (φ := fun x ↦ g (φ x))
      (by simpa [ip] using congrArg f hz) (hA.map g)
      ((S.comp_levelAverage g hk A).symm.trans (by
        rw [hQ]; funext b; simp [g, planeWaveField, mul_comm]))
      (funext fun x ↦ by
        rw [bondDivergence_comp, ← congrFun hφ x, ← bondDivergence_comp]
        simp only [← bondGradient_comp])
      (by rw [← map_sum, h0, map_zero])
    refine ⟨fun x ↦ (h.1 x).trans ?_, fun b ↦ ?_⟩
    · rw [mul_assoc]; gcongr
    · have := h.2 b
      rw [bondGradient_comp] at this
      exact this.trans (by rw [mul_assoc]; gcongr)
  have hn : 0 < ((S.L ^ k : ℕ) : ℝ) := Nat.cast_pos.2 (pow_pos S.L_pos _)
  have h₁ : ‖φ‖ ≤ ((S.L ^ k : ℕ) : ℝ) * (C * √(∑ μ, ‖z μ‖ ^ 2)) :=
    (pi_norm_le_iff_of_nonneg (by positivity)).2 fun x ↦
      NormedSpace.norm_le_dual_bound ℂ _ (by positivity) fun f ↦ by
        have := (key f).1 x
        rw [inv_mul_le_iff₀ hn] at this
        exact this.trans_eq (by ring)
  have h₂ : ‖bondGradient E φ‖ ≤ C * √(∑ μ, ‖z μ‖ ^ 2) :=
    (pi_norm_le_iff_of_nonneg (by positivity)).2 fun b ↦
      NormedSpace.norm_le_dual_bound ℂ _ (by positivity) fun f ↦ (key f).2 b
  rw [← inv_mul_le_iff₀ hn] at h₁
  linarith

end Scales

end CoreLean.WilsonLoop
