import CoreLean.WilsonLoop.ForMathlib.Analysis.InnerProductSpace.ConstrainedMinimum
import CoreLean.WilsonLoop.ForMathlib.Analysis.InnerProductSpace.ProjCompress
import CoreLean.WilsonLoop.ForMathlib.Analysis.InnerProductSpace.SchurDeterminant

/-!
# Determinants on a fixed transverse space

Let `X` be an operator of a finite-dimensional inner product space `E` which lives on a subspace
`R` (`P_R X P_R = X`), and `T` a subspace of the same dimension as `R`.  The compression of `X`
to `T` is the congruence `Mᵀ X|_R M` by the map `M = P_R|_T : T → R`, so that

`det (X|_T) = det (P_R|_T) · det (X|_R)`

(`LinearMap.det_compress_eq_det_compress_starProjection_mul`), the factor `det (P_R|_T)` being the
determinant of the Gram operator `Mᵀ M` (`LinearMap.det_adjoint_comp_comp_of_finrank_eq`).  Read on
the whole space, with the operators completed by the identity on `Tᗮ`
(`LinearMap.det_projCompress_add_starProjection_orthogonal`), this is

`det (P_T X P_T + P_{Tᗮ}) = det (X|_R) · det (P_T P_R P_T + P_{Tᗮ})`.

This is how Supplement `S-prop:top-level` (a) moves the form `Δ_k` of the level, which lives on
the moving space `R = (ran D̄_V)^⊥`, to the fixed transverse space `T₀ = (ran D̄₀)^⊥`
(`S-eq:top-split`).

The form `Δ_k` itself is a Schur complement: for a symmetric `M` and an injective `D̄` with
`D̄ᵀ M D̄` invertible, `X = M - M D̄ (D̄ᵀ M D̄)⁻¹ D̄ᵀ M` vanishes on `ran D̄`, lives on
`R = (ran D̄)^⊥` (`LinearMap.IsSymmetric.projCompress_sub_comp_ringInverse_comp_adjoint`), and
`det M · det (D̄ᵀ D̄) = det (D̄ᵀ M D̄) · det (X|_R)`
(`LinearMap.IsSymmetric.det_mul_det_adjoint_comp_self`), the block determinant of `M` for
`E = ran D̄ ⊕ (ran D̄)^⊥`.  Together:

`det M · det (D̄ᵀ D̄) · det (P_T Π P_T + P_{Tᗮ}) = det (D̄ᵀ M D̄) · det (P_T X P_T + P_{Tᗮ})`,

`Π = P_R` the projection onto `(ran D̄)^⊥`
(`LinearMap.IsSymmetric.det_mul_det_mul_det_projCompress`), the identity `S-eq:top-split`
between the second bracket of `S-eq:two-brackets` and the split of `S-prop:top-level`.

## Main statements

* `LinearMap.det_adjoint_comp_comp_of_finrank_eq`: `det (Mᵀ A M) = det (Mᵀ M) det A` for
  `M : E → F` between spaces of the same dimension.
* `LinearMap.det_projCompress_add_starProjection_orthogonal`:
  `det (P_K A P_K + P_{Kᗮ}) = det (A|_K)`.
* `LinearMap.det_compress_eq_det_compress_starProjection_mul`:
  `det (X|_T) = det (P_R|_T) det (X|_R)` for `X` living on `R`, `dim T = dim R`.
* `LinearMap.IsSymmetric.det_mul_det_adjoint_comp_self`: the block determinant
  `det M det (D̄ᵀ D̄) = det (D̄ᵀ M D̄) det (X|_{(ran D̄)^⊥})`.
* `LinearMap.IsSymmetric.det_mul_det_mul_det_projCompress`: the identity `S-eq:top-split`.

## References

* Supplement (`BALABAN_SUPPLEMENT.tex`) `S-prop:top-level` (a), `S-eq:top-split`,
  `S-eq:two-brackets`.
-/

open Function Module Submodule
open scoped InnerProductSpace Ring

namespace LinearMap

section RCLike

variable {𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [FiniteDimensional 𝕜 E] [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]

/-- **The determinant of a congruence between spaces of the same dimension**:
`det (Mᵀ A M) = det (Mᵀ M) det A` for any `M : E → F` with `dim E = dim F`.  For `M` injective it
is an isomorphism (`LinearMap.det_adjoint_comp_comp`); otherwise both sides vanish, a nonzero
vector of the kernel of `M` lying in the kernels of `Mᵀ A M` and `Mᵀ M`. -/
theorem det_adjoint_comp_comp_of_finrank_eq (M : E →ₗ[𝕜] F) (A : F →ₗ[𝕜] F)
    (h : finrank 𝕜 E = finrank 𝕜 F) :
    LinearMap.det (M.adjoint ∘ₗ A ∘ₗ M) = LinearMap.det (M.adjoint ∘ₗ M) * LinearMap.det A := by
  by_cases hM : Injective M
  · have hb : Bijective M := ⟨hM, (M.injective_iff_surjective_of_finrank_eq_finrank h).1 hM⟩
    exact det_adjoint_comp_comp (LinearEquiv.ofBijective M hb) A
  · obtain ⟨x, hx, hx0⟩ : ∃ x, M x = 0 ∧ x ≠ 0 := by
      by_contra! hne
      exact hM ((injective_iff_map_eq_zero M).2 hne)
    have hdet (B : F →ₗ[𝕜] F) : LinearMap.det (M.adjoint ∘ₗ B ∘ₗ M) = 0 := by
      refine by_contra fun hne ↦ hx0 ?_
      have hu := (LinearMap.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hne)
      exact ((Module.End.isUnit_iff _).1 hu).1 (by simp [hx])
    have h1 := hdet LinearMap.id
    rw [LinearMap.id_comp] at h1
    rw [hdet A, h1, zero_mul]

/-- **The determinant of an operator completed by the identity off a subspace**:
`det (P_K A P_K + P_{Kᗮ}) = det (A|_K)`.  The operator is `A|_K` on `K`, read through
`ι_Kᵀ`, and the identity on `Kᗮ = ker ι_Kᵀ` (`LinearMap.det_eq_det_mul_det_of_surjective`). -/
theorem det_projCompress_add_starProjection_orthogonal (A : E →ₗ[𝕜] E) (K : Submodule 𝕜 E) :
    LinearMap.det (A.projCompress K + (Kᗮ.starProjection : E →ₗ[𝕜] E)) =
      LinearMap.det (A.compress K) := by
  set q := K.subtype.adjoint
  have hq : Surjective q := fun k ↦ ⟨k, Submodule.adjoint_subtype_apply_coe K k⟩
  have hker : ker q = Kᗮ := Submodule.ker_adjoint_subtype K
  rw [det_eq_det_mul_det_of_surjective hq (e' := LinearMap.id) (f := A.compress K), det_id,
    one_mul]
  · ext ⟨x, hx⟩
    rw [hker] at hx
    simp [projCompress_apply, Submodule.starProjection_orthogonal_val,
      (Submodule.starProjection_apply_eq_zero_iff K).2 hx]
  · ext x
    simp [q, projCompress_apply, compress_apply, Submodule.adjoint_subtype,
      Submodule.starProjection_orthogonal_val,
      Submodule.starProjection_eq_self_iff.2 (Submodule.starProjection_apply_mem _ _)]

/-- **The compression of an operator living on `R` to a subspace `T` of the same dimension**:
if `P_R X P_R = X` and `dim T = dim R`, then `det (X|_T) = det (P_R|_T) det (X|_R)`.  With
`M = P_R|_T : T → R`, `X|_T = Mᵀ X|_R M` and `P_R|_T = Mᵀ M`
(`LinearMap.det_adjoint_comp_comp_of_finrank_eq`). -/
theorem det_compress_eq_det_compress_starProjection_mul {X : E →ₗ[𝕜] E} {R : Submodule 𝕜 E}
    (hX : X.projCompress R = X) {T : Submodule 𝕜 E} (h : finrank 𝕜 T = finrank 𝕜 R) :
    LinearMap.det (X.compress T) =
      LinearMap.det ((R.starProjection : E →ₗ[𝕜] E).compress T) *
        LinearMap.det (X.compress R) := by
  have hP : (R.starProjection : E →ₗ[𝕜] E) = R.subtype ∘ₗ R.subtype.adjoint := by
    ext x
    rw [comp_apply, Submodule.adjoint_subtype]
    rfl
  set M : T →ₗ[𝕜] R := R.subtype.adjoint ∘ₗ T.subtype
  have hM : M.adjoint = T.subtype.adjoint ∘ₗ R.subtype := by
    rw [adjoint_comp, adjoint_adjoint]
  have hXT : X.compress T = M.adjoint ∘ₗ X.compress R ∘ₗ M := by
    conv_lhs => rw [← hX]
    rw [hM, compress, compress, projCompress, hP]
    simp only [LinearMap.comp_assoc]
    rfl
  have hPT : (R.starProjection : E →ₗ[𝕜] E).compress T = M.adjoint ∘ₗ M := by
    rw [hM, compress, hP]
    simp only [LinearMap.comp_assoc]
    rfl
  rw [hXT, hPT, det_adjoint_comp_comp_of_finrank_eq M _ h]

/-- **`S-eq:top-split` for the operators living on a subspace**: if `P_R X P_R = X` and
`dim T = dim R`, then `det (P_T X P_T + P_{Tᗮ}) = det (X|_R) det (P_T P_R P_T + P_{Tᗮ})`
(`LinearMap.det_compress_eq_det_compress_starProjection_mul`,
`LinearMap.det_projCompress_add_starProjection_orthogonal`). -/
theorem det_projCompress_add_starProjection_of_projCompress_eq {X : E →ₗ[𝕜] E}
    {R : Submodule 𝕜 E} (hX : X.projCompress R = X) {T : Submodule 𝕜 E}
    (h : finrank 𝕜 T = finrank 𝕜 R) :
    LinearMap.det (X.projCompress T + (Tᗮ.starProjection : E →ₗ[𝕜] E)) =
      LinearMap.det (X.compress R) *
        LinearMap.det ((R.starProjection : E →ₗ[𝕜] E).projCompress T +
          (Tᗮ.starProjection : E →ₗ[𝕜] E)) := by
  rw [det_projCompress_add_starProjection_orthogonal,
    det_projCompress_add_starProjection_orthogonal,
    det_compress_eq_det_compress_starProjection_mul hX h, mul_comm]

/-! ### The Schur complement of the block on the range of an injective map -/

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [FiniteDimensional 𝕜 V]
  {M : E →ₗ[𝕜] E} {D : V →ₗ[𝕜] E}

/-- **The Schur complement of the block on `ran D` vanishes on `ran D`**:
`(M - M D (Dᵀ M D)⁻¹ Dᵀ M) D = 0` where `Dᵀ M D` is invertible. -/
theorem sub_comp_ringInverse_comp_adjoint_comp_self (hu : IsUnit (D.adjoint ∘ₗ M ∘ₗ D)) :
    (M - M ∘ₗ D ∘ₗ (D.adjoint ∘ₗ M ∘ₗ D)⁻¹ʳ ∘ₗ D.adjoint ∘ₗ M) ∘ₗ D = 0 := by
  have h : (D.adjoint ∘ₗ M ∘ₗ D)⁻¹ʳ ∘ₗ D.adjoint ∘ₗ M ∘ₗ D = LinearMap.id := by
    rw [← Module.End.mul_eq_comp, Ring.inverse_mul_cancel _ hu, Module.End.one_eq_id]
  simp only [sub_comp, LinearMap.comp_assoc, h, LinearMap.comp_id, sub_self]

/-- **The values of the Schur complement of the block on `ran D` are orthogonal to `ran D`**:
`Dᵀ (M - M D (Dᵀ M D)⁻¹ Dᵀ M) = 0` where `Dᵀ M D` is invertible. -/
theorem adjoint_comp_sub_comp_ringInverse_comp_adjoint (hu : IsUnit (D.adjoint ∘ₗ M ∘ₗ D)) :
    D.adjoint ∘ₗ (M - M ∘ₗ D ∘ₗ (D.adjoint ∘ₗ M ∘ₗ D)⁻¹ʳ ∘ₗ D.adjoint ∘ₗ M) = 0 := by
  have h : (D.adjoint ∘ₗ M ∘ₗ D) ∘ₗ (D.adjoint ∘ₗ M ∘ₗ D)⁻¹ʳ = LinearMap.id := by
    rw [← Module.End.mul_eq_comp, Ring.mul_inverse_cancel _ hu, Module.End.one_eq_id]
  rw [comp_sub, sub_eq_zero]
  simp only [← LinearMap.comp_assoc] at h ⊢
  rw [h, LinearMap.id_comp]

/-- **The Schur complement of the block on `ran D` lives on `(ran D)^⊥`**: it vanishes on `ran D`
and its values are orthogonal to `ran D`, so that `P X P = X` for `P` the projection onto
`(ran D)^⊥` (`sub_comp_ringInverse_comp_adjoint_comp_self`,
`adjoint_comp_sub_comp_ringInverse_comp_adjoint`). -/
theorem projCompress_sub_comp_ringInverse_comp_adjoint (hu : IsUnit (D.adjoint ∘ₗ M ∘ₗ D)) :
    (M - M ∘ₗ D ∘ₗ (D.adjoint ∘ₗ M ∘ₗ D)⁻¹ʳ ∘ₗ D.adjoint ∘ₗ M).projCompress (range D)ᗮ =
      M - M ∘ₗ D ∘ₗ (D.adjoint ∘ₗ M ∘ₗ D)⁻¹ʳ ∘ₗ D.adjoint ∘ₗ M := by
  set X := M - M ∘ₗ D ∘ₗ (D.adjoint ∘ₗ M ∘ₗ D)⁻¹ʳ ∘ₗ D.adjoint ∘ₗ M
  have hXD (v : V) : X (D v) = 0 :=
    LinearMap.congr_fun (sub_comp_ringInverse_comp_adjoint_comp_self hu) v
  have hDX (x : E) : D.adjoint (X x) = 0 :=
    LinearMap.congr_fun (adjoint_comp_sub_comp_ringInverse_comp_adjoint hu) x
  ext x
  have hx : X ((range D)ᗮ.starProjection x) = X x := by
    obtain ⟨_, ⟨v, rfl⟩, hv⟩ : ∃ y ∈ range D, x = y + (range D)ᗮ.starProjection x :=
      ⟨_, (range D).starProjection_apply_mem x,
        ((range D).starProjection_add_starProjection_orthogonal x).symm⟩
    conv_rhs => rw [hv, map_add, hXD, zero_add]
  have hmem : X x ∈ (range D)ᗮ := by
    refine (Submodule.mem_orthogonal _ _).2 ?_
    rintro _ ⟨v, rfl⟩
    rw [← adjoint_inner_right, hDX, inner_zero_right]
  rw [projCompress_apply, hx, Submodule.starProjection_eq_self_iff.2 hmem]

/-- **The block determinant of a symmetric operator on `ran D ⊕ (ran D)^⊥`**: for a symmetric `M`,
an injective `D` and `Dᵀ M D` invertible,

`det M · det (Dᵀ D) = det (Dᵀ M D) · det (X|_{(ran D)^⊥})`,  `X = M - M D (Dᵀ M D)⁻¹ Dᵀ M`,

`X` the Schur complement of the block of `M` on `ran D`.  The right inverse
`a = (1 - D (Dᵀ M D)⁻¹ Dᵀ M) ι` of the projection onto `(ran D)^⊥` has values `M`-orthogonal to
`ran D` and `aᵀ M a = X|_{(ran D)^⊥}` (`LinearMap.IsSymmetric.det_eq_det_compress_ker_mul_det`),
and `det (Dᵀ M D) = det (Dᵀ D) det (M|_{ran D})`
(`LinearMap.det_adjoint_comp_comp_of_injective`). -/
theorem IsSymmetric.det_mul_det_adjoint_comp_self (hM : M.IsSymmetric) (hD : Injective D)
    (hu : IsUnit (D.adjoint ∘ₗ M ∘ₗ D)) :
    LinearMap.det M * LinearMap.det (D.adjoint ∘ₗ D) =
      LinearMap.det (D.adjoint ∘ₗ M ∘ₗ D) * LinearMap.det
        ((M - M ∘ₗ D ∘ₗ (D.adjoint ∘ₗ M ∘ₗ D)⁻¹ʳ ∘ₗ D.adjoint ∘ₗ M).compress (range D)ᗮ) := by
  set G := (D.adjoint ∘ₗ M ∘ₗ D)⁻¹ʳ
  set X := M - M ∘ₗ D ∘ₗ G ∘ₗ D.adjoint ∘ₗ M
  set W := (range D)ᗮ
  set q := W.subtype.adjoint
  have hker : ker q = range D := by
    rw [Submodule.ker_adjoint_subtype, Submodule.orthogonal_orthogonal]
  set a : W →ₗ[𝕜] E := (LinearMap.id - D ∘ₗ G ∘ₗ D.adjoint ∘ₗ M) ∘ₗ W.subtype
  have hMa (w : W) : M (a w) = X w := by
    simp [a, X, map_sub]
  have hDX (x : E) : D.adjoint (X x) = 0 :=
    LinearMap.congr_fun (adjoint_comp_sub_comp_ringInverse_comp_adjoint hu) x
  have hqa : q ∘ₗ a = LinearMap.id := by
    ext w : 1
    have hD : q (D (G (D.adjoint (M w)))) = 0 := by
      rw [← mem_ker, hker]
      exact mem_range_self _ _
    simp [a, map_sub, hD, q]
  have haT : range (M ∘ₗ a) ≤ (ker q)ᗮ := by
    rintro _ ⟨w, rfl⟩
    rw [hker]
    refine (Submodule.mem_orthogonal _ _).2 ?_
    rintro _ ⟨v, rfl⟩
    rw [comp_apply, hMa, ← adjoint_inner_right, hDX, inner_zero_right]
  have haMa : a.adjoint ∘ₗ M ∘ₗ a = X.compress W := by
    refine LinearMap.ext fun w ↦ ext_inner_left 𝕜 fun w' ↦ ?_
    rw [comp_apply, comp_apply, adjoint_inner_right, hMa, inner_compress]
    simp only [a, comp_apply, Submodule.subtype_apply]
    rw [LinearMap.sub_apply, id_apply, inner_sub_left, comp_apply, ← adjoint_inner_right D, hDX,
      inner_zero_right, sub_zero]
  have hdet := hM.det_eq_det_compress_ker_mul_det hqa haT
  rw [adjoint_adjoint, Submodule.adjoint_subtype_comp_subtype, det_id, one_mul, hker, haMa]
    at hdet
  rw [hdet, det_adjoint_comp_comp_of_injective M hD]
  ring

/-- **`S-eq:top-split`**: for a symmetric `M`, an injective `D` with `Dᵀ M D` invertible, and a
subspace `T` of the dimension of `(ran D)^⊥`,

`det M · det (Dᵀ D) · det (P_T Π P_T + P_{Tᗮ}) = det (Dᵀ M D) · det (P_T X P_T + P_{Tᗮ})`,

with `Π` the projection onto `(ran D)^⊥` and `X = M - M D (Dᵀ M D)⁻¹ Dᵀ M`
(`LinearMap.IsSymmetric.det_mul_det_adjoint_comp_self`,
`LinearMap.det_projCompress_add_starProjection_of_projCompress_eq`).  With `M = S⁻¹`, `D = D̄_V`
and `T = (ran D̄₀)^⊥`, the second bracket `-½ log det S - ½ log det(D̄ᵀ S⁻¹ D̄)` of
`S-eq:two-brackets` is `½ log det_{T₀}(P_T Δ_k P_T) - ½ log det_{T₀}(P_T Π_V P_T) -
½ log det(D̄ᵀ D̄)` (Supplement `S-prop:top-level` (a)). -/
theorem IsSymmetric.det_mul_det_mul_det_projCompress (hM : M.IsSymmetric) (hD : Injective D)
    (hu : IsUnit (D.adjoint ∘ₗ M ∘ₗ D)) {T : Submodule 𝕜 E}
    (h : finrank 𝕜 T = finrank 𝕜 (range D)ᗮ) :
    LinearMap.det M * LinearMap.det (D.adjoint ∘ₗ D) *
        LinearMap.det (((range D)ᗮ.starProjection : E →ₗ[𝕜] E).projCompress T +
          (Tᗮ.starProjection : E →ₗ[𝕜] E)) =
      LinearMap.det (D.adjoint ∘ₗ M ∘ₗ D) *
        LinearMap.det ((M - M ∘ₗ D ∘ₗ (D.adjoint ∘ₗ M ∘ₗ D)⁻¹ʳ ∘ₗ D.adjoint ∘ₗ M).projCompress T +
          (Tᗮ.starProjection : E →ₗ[𝕜] E)) := by
  rw [det_projCompress_add_starProjection_of_projCompress_eq
      (projCompress_sub_comp_ringInverse_comp_adjoint hu) h,
    hM.det_mul_det_adjoint_comp_self hD hu]
  ring

end RCLike

end LinearMap
