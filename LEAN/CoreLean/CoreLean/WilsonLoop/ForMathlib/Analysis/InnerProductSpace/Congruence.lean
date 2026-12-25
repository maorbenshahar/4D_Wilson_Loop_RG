module

public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Positive definite forms of the same dimension are congruent

Two positive definite operators `Γ` of `S` and `M` of `E`, finite-dimensional inner product spaces
of the same dimension over `𝕜 = ℝ` or `ℂ`, are congruent: there is a linear equivalence
`C : S ≃ E` with `Γ = Cᴴ M C`.  It maps an orthonormal eigenbasis `eᵢ` of `Γ` (eigenvalues `γᵢ`)
to the rescaled orthonormal eigenbasis `√(γᵢ / μᵢ) fᵢ` of `M` (eigenvalues `μᵢ`).

This is how a parametrisation of the kernel of a constraint is fitted to a given positive form:
`LinearMap.IsSymmetric.exists_linearEquiv_adjoint_comp_comp_eq_compress` gives `C : S → E` onto a
subspace `K` with `Γ = Cᴴ M C` whenever `M` is positive definite on `K`.

## Main statements

* `LinearMap.IsSymmetric.exists_linearEquiv_adjoint_comp_comp_eq`: the congruence.
* `LinearMap.IsSymmetric.exists_adjoint_comp_comp_eq_of_range_eq`: the congruence onto a subspace.

## Implementation notes

A Mathlib candidate, for `Mathlib/Analysis/InnerProductSpace/Spectrum.lean`.
-/

@[expose] public section

open Module Submodule
open scoped ComplexOrder

namespace LinearMap

variable {𝕜 S E : Type*} [RCLike 𝕜]
  [NormedAddCommGroup S] [InnerProductSpace 𝕜 S] [FiniteDimensional 𝕜 S]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]

/-- **The eigenvalues of a positive definite operator are positive**: `0 < ⟪x, A x⟫` for all
`x ≠ 0` (over `ℂ` in the order `ComplexOrder`) gives `0 < λᵢ`. -/
theorem IsSymmetric.eigenvalues_pos_of_forall_inner_self_pos {A : E →ₗ[𝕜] E} (hA : A.IsSymmetric)
    (h : ∀ x, x ≠ 0 → 0 < inner 𝕜 x (A x)) {n : ℕ} (hn : finrank 𝕜 E = n) (i : Fin n) :
    0 < hA.eigenvalues hn i := by
  have hv := h _ ((hA.eigenvectorBasis hn).orthonormal.ne_zero i)
  rw [hA.apply_eigenvectorBasis, inner_smul_right, inner_self_eq_norm_sq_to_K,
    (hA.eigenvectorBasis hn).orthonormal.1 i, RCLike.ofReal_one, one_pow, mul_one] at hv
  exact RCLike.ofReal_pos.1 hv

/-- **Positive definite operators of spaces of the same dimension are congruent**: for `Γ` and
`M` symmetric with `0 < ⟪x, Γ x⟫` and `0 < ⟪y, M y⟫` for `x, y ≠ 0`, and `dim S = dim E`, there is
a linear equivalence `C : S ≃ E` with `Γ = Cᴴ M C`. -/
theorem IsSymmetric.exists_linearEquiv_adjoint_comp_comp_eq {Γ : S →ₗ[𝕜] S} (hΓ : Γ.IsSymmetric)
    (hΓ' : ∀ x, x ≠ 0 → 0 < inner 𝕜 x (Γ x)) {M : E →ₗ[𝕜] E} (hM : M.IsSymmetric)
    (hM' : ∀ y, y ≠ 0 → 0 < inner 𝕜 y (M y)) (hd : finrank 𝕜 S = finrank 𝕜 E) :
    ∃ C : S ≃ₗ[𝕜] E, Γ = (C : S →ₗ[𝕜] E).adjoint ∘ₗ M ∘ₗ C := by
  set e := hΓ.eigenvectorBasis rfl
  set f := hM.eigenvectorBasis hd.symm
  have hγ := hΓ.eigenvalues_pos_of_forall_inner_self_pos hΓ' rfl
  have hμ := hM.eigenvalues_pos_of_forall_inner_self_pos hM' hd.symm
  -- `C eᵢ = √(γᵢ / μᵢ) fᵢ`
  set c : Fin (finrank 𝕜 S) → ℝ := fun i ↦ √(hΓ.eigenvalues rfl i / hM.eigenvalues hd.symm i)
  set C₀ : S →ₗ[𝕜] E := e.toBasis.constr 𝕜 fun i ↦ (c i : 𝕜) • f i
  have hC₀ (i) : C₀ (e i) = (c i : 𝕜) • f i := by
    rw [← e.coe_toBasis, e.toBasis.constr_basis]
  have hc (i) : c i * c i * hM.eigenvalues hd.symm i = hΓ.eigenvalues rfl i := by
    rw [Real.mul_self_sqrt (div_pos (hγ i) (hμ i)).le, div_mul_cancel₀ _ (hμ i).ne']
  have key : Γ = C₀.adjoint ∘ₗ M ∘ₗ C₀ := by
    refine e.toBasis.ext fun j ↦ InnerProductSpace.ext_inner_left_basis e.toBasis fun i ↦ ?_
    rw [e.coe_toBasis, comp_apply, comp_apply, adjoint_inner_right, hC₀, hC₀, map_smul,
      hM.apply_eigenvectorBasis, hΓ.apply_eigenvectorBasis, inner_smul_left, inner_smul_right,
      inner_smul_right, inner_smul_right, RCLike.conj_ofReal]
    rw [orthonormal_iff_ite.1 e.orthonormal, orthonormal_iff_ite.1 f.orthonormal]
    split_ifs with hij
    · subst hij
      have h := congrArg (fun r : ℝ ↦ (r : 𝕜)) (hc i)
      push_cast at h
      linear_combination -h
    · simp
  have hinj : Function.Injective C₀ := by
    refine (injective_iff_map_eq_zero _).2 fun x hx ↦ by_contra fun hx0 ↦ (hΓ' x hx0).ne' ?_
    rw [key, comp_apply, comp_apply, hx, map_zero, map_zero, inner_zero_right]
  exact ⟨C₀.linearEquivOfInjective hinj hd, key⟩

/-- **A positive definite operator is congruent to the compression of a form to a subspace of the
same dimension on which it is positive definite**: for `Γ` symmetric and positive definite, `M`
symmetric with `0 < ⟪y, M y⟫` for `0 ≠ y ∈ K`, and `dim S = dim K`, there is an injective
`C : S → E` with range `K` and `Γ = Cᴴ M C`. -/
theorem IsSymmetric.exists_adjoint_comp_comp_eq_of_range_eq {Γ : S →ₗ[𝕜] S} (hΓ : Γ.IsSymmetric)
    (hΓ' : ∀ x, x ≠ 0 → 0 < inner 𝕜 x (Γ x)) {M : E →ₗ[𝕜] E} (hM : M.IsSymmetric)
    {K : Submodule 𝕜 E} (hM' : ∀ y ∈ K, y ≠ 0 → 0 < inner 𝕜 y (M y))
    (hd : finrank 𝕜 S = finrank 𝕜 K) :
    ∃ C : S →ₗ[𝕜] E, Function.Injective C ∧ range C = K ∧ Γ = C.adjoint ∘ₗ M ∘ₗ C := by
  set MK : K →ₗ[𝕜] K := K.subtype.adjoint ∘ₗ M ∘ₗ K.subtype
  have hMK : MK.IsSymmetric := fun x y ↦ by
    simp only [MK, comp_apply, adjoint_inner_left, adjoint_inner_right, coe_subtype]
    exact hM x y
  have hMK' (y : K) (hy : y ≠ 0) : 0 < inner 𝕜 y (MK y) := by
    simp only [MK, comp_apply, adjoint_inner_right, coe_subtype]
    exact hM' y y.2 (by simpa using hy)
  obtain ⟨C, hC⟩ := hΓ.exists_linearEquiv_adjoint_comp_comp_eq hΓ' hMK hMK' hd
  refine ⟨K.subtype ∘ₗ C, K.injective_subtype.comp C.injective, ?_, ?_⟩
  · rw [range_comp, LinearEquiv.range, Submodule.map_top, range_subtype]
  · rw [hC, adjoint_comp]
    rfl

end LinearMap
