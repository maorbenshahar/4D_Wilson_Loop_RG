import CoreLean.WilsonLoop.Core.CosetOperators
import CoreLean.WilsonLoop.ForMathlib.RepresentationTheory.BlochRestrict
import CoreLean.WilsonLoop.Lattice.ConfigCastGroup

/-!
# The functional of the level `0` on coarse cosets, as a sum over the fine cosets

Supplement `S-prop:one-loop-window`, Step 2: "the fields of a level decompose under the translations
of `T^{(k)}` … each coset of `T^{(k)}` is a union of fibres of that level".  Let `φ : H →+ (ℤ/n)^4`
read the translations of a coarse lattice `T^{(k)}` on the torus `(ℤ/n)^4`, and `ψ₀` a character of
the torus (the plane wave of a momentum `θ`), whose restriction `ψ₀ ∘ φ` is the plane wave of the
coarse momentum `p` of which `θ` is an alias.  At a configuration `V` fixed by the translations
`T_θ = ker ψ₀`, the gauge invariant Hessian `h` and the covariant derivative `D` commute with `T_θ`,
so their blocks on a coarse pair `{𝒪, -𝒪}` of cosets of `ℤ(ψ₀ ∘ φ)` are the direct sums of their
blocks on the fine pairs of cosets of `ℤψ₀` above it.

The functional of the level `0` on a block is
`F_{0,𝒪} = ½ log det (h + D Dᵀ)_𝒪 - log det (Dᵀ D)_𝒪` wherever these determinants do not vanish
(`blochLevelFunctional_zero_eq_log_det_feynmanForm`, the first bracket of `S-eq:two-brackets`
without the regularisations of the cosets), and the determinants of the coarse blocks are the
products of those of the fine blocks above them
(`Representation.IsKerIntertwining.det_blochBlockMap_comp`).  So the coarse functional is the sum of
the fine ones above it (`blochLevelFunctional_zero_comp_eq_sum`), and the coarse coset sum over the
pairs `𝒪 ≠ ℤp` is the fine coset sum over the fine pairs above them
(`sum_blochLevelFunctional_zero_comp_eq_sum`), all of which are pairs `𝒪' ≠ ℤψ₀`.  Near `U = 1` the
determinants do not vanish: there the blocks of `h + D Dᵀ` and `Dᵀ D` on the pairs `𝒪' ≠ ℤψ₀` are
those of the Feynman and ghost operators of the cosets (`det_blochBlockMap_ne_zero_of_isUnit`).

## Main statements

* `isKerIntertwining_gaugeInvariantHessian`: `h(V)` commutes with the translations which fix `V`.
* `blochLevelFunctional_zero_eq_log_det_feynmanForm`:
  `F_{0,𝒪} = ½ log det (h + D Dᵀ)_𝒪 - log det (Dᵀ D)_𝒪`.
* `blochLevelFunctional_zero_comp_eq_sum`: **the coarse functional of a pair is the sum of the fine
  functionals of the pairs above it.**
* `sum_blochLevelFunctional_zero_comp_eq_sum`: the same for the coset sums over the pairs
  `𝒪 ≠ ℤp`.
* `blochLevelFunctional_zero_cast`: the functional of the level `0` is invariant under the
  transport of the lattice along an equality of sides.

## References

* Supplement `S-sec:symbols` ("Cosets"), `S-eq:two-brackets`, `S-prop:one-loop-window` (Step 2).
-/

open Finset Function LinearMap Representation

noncomputable section

namespace CoreLean.WilsonLoop

open _root_.CoreLean.GaugeGroup

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) {n : ℕ} [NeZero n]

/-! ### The functional of a block without regularisation -/

section Block

variable {H : Type*} [AddCommGroup H] [Fintype H] {φ : H →+ Site n} {ψ₀ : AddChar H ℂ}
  {V : Config N n}

omit [Fintype H] in
/-- **The gauge invariant part `h(V)` of the Hessian commutes with the translations `T_p = ker ψ₀`
which fix `V`** (`isIntertwiningMap_gaugeInvariantHessian`). -/
theorem isKerIntertwining_gaugeInvariantHessian
    (hV : ∀ y ∈ ψ₀.ker, StraightExtension.translate V (φ y) = V) :
    (bondTranslationRep φ hG).IsKerIntertwining (bondTranslationRep φ hG) ψ₀
      (gaugeInvariantHessian hG V) :=
  isIntertwiningMap_gaugeInvariantHessian _ fun k' ↦ hV _ (Multiplicative.toAdd k').2

/-- **The block of `h + D Dᵀ` is the Feynman form of the blocks** `h_𝒪 + D_𝒪 D_𝒪ᵀ`, for `V` fixed
by `T_p`. -/
theorem blochBlockMap_gaugeInvariantHessian_add
    (hV : ∀ y ∈ ψ₀.ker, StraightExtension.translate V (φ y) = V)
    (O : Finset (AddChar H ℂ ⧸ AddSubgroup.zmultiples ψ₀)) :
    blochBlockMap (bondTranslationRep φ hG) (bondTranslationRep φ hG) ψ₀
        (gaugeInvariantHessian hG V + covariantDerivative hG 1 V ∘ₗ
          (covariantDerivative hG 1 V).adjoint) O =
      feynmanForm (blochBlockMap (siteTranslationRep φ hG) (bondTranslationRep φ hG) ψ₀
          (covariantDerivative hG 1 V) O)
        (blochBlockMap (bondTranslationRep φ hG) (bondTranslationRep φ hG) ψ₀
          (gaugeInvariantHessian hG V) O) := by
  have hD := isKerIntertwining_covariantDerivative (hG := hG) (a := 1) hV
  rw [blochBlockMap_add, (IsKerIntertwining.adjoint hD isUnitary_siteTranslationRep
    isUnitary_bondTranslationRep).blochBlockMap_comp, ← adjoint_blochBlockMap, feynmanForm]

omit [NeZero N] in
/-- **The block of `Dᵀ D` is `D_𝒪ᵀ D_𝒪`**, for `V` fixed by `T_p`. -/
theorem blochBlockMap_adjoint_comp_covariantDerivative
    (hV : ∀ y ∈ ψ₀.ker, StraightExtension.translate V (φ y) = V)
    (O : Finset (AddChar H ℂ ⧸ AddSubgroup.zmultiples ψ₀)) :
    blochBlockMap (siteTranslationRep φ hG) (siteTranslationRep φ hG) ψ₀
        ((covariantDerivative hG 1 V).adjoint ∘ₗ covariantDerivative hG 1 V) O =
      (blochBlockMap (siteTranslationRep φ hG) (bondTranslationRep φ hG) ψ₀
          (covariantDerivative hG 1 V) O).adjoint ∘ₗ
        blochBlockMap (siteTranslationRep φ hG) (bondTranslationRep φ hG) ψ₀
          (covariantDerivative hG 1 V) O := by
  rw [(isKerIntertwining_covariantDerivative (hG := hG) (a := 1) hV).blochBlockMap_comp,
    adjoint_blochBlockMap]

/-- **The functional of the level `0` on a block** (Supplement `S-eq:two-brackets`, the first
bracket, `levelFunctional_id_eq_of_det_ne_zero`): for `V` fixed by `T_p`, on every block where
`(h + D Dᵀ)_𝒪` and `(Dᵀ D)_𝒪` are invertible,
`F_{0,𝒪} = ½ log det (h + D Dᵀ)_𝒪 - log det (Dᵀ D)_𝒪`.  Unlike
`blochLevelFunctional_zero_eq_log_det` it is read on the operators `h + D Dᵀ` and `Dᵀ D`
themselves, without the regularisations of the cosets, so that it holds for the blocks of any group
of translations which fixes `V`. -/
theorem blochLevelFunctional_zero_eq_log_det_feynmanForm
    (hV : ∀ y ∈ ψ₀.ker, StraightExtension.translate V (φ y) = V)
    (Qs : ∀ _ : ℕ, LieSpace.L2 hG (Fin 4 × Site n) →ₗ[ℝ] LieSpace.L2 hG (Fin 4 × Site n))
    {O : Finset (AddChar H ℂ ⧸ AddSubgroup.zmultiples ψ₀)}
    (hΓ : LinearMap.det (blochBlockMap (siteTranslationRep φ hG) (siteTranslationRep φ hG) ψ₀
      ((covariantDerivative hG 1 V).adjoint ∘ₗ covariantDerivative hG 1 V) O) ≠ 0)
    (hΔ : LinearMap.det (blochBlockMap (bondTranslationRep φ hG) (bondTranslationRep φ hG) ψ₀
      (gaugeInvariantHessian hG V + covariantDerivative hG 1 V ∘ₗ
        (covariantDerivative hG 1 V).adjoint) O) ≠ 0) :
    blochLevelFunctional (fun _ ↦ bondTranslationRep φ hG) (fun _ ↦ siteTranslationRep φ hG) ψ₀
        (gaugeInvariantHessian hG V) (fun _ ↦ covariantDerivative hG 1 V) Qs 0 O =
      Real.log (LinearMap.det (blochBlockMap (bondTranslationRep φ hG) (bondTranslationRep φ hG)
          ψ₀ (gaugeInvariantHessian hG V + covariantDerivative hG 1 V ∘ₗ
            (covariantDerivative hG 1 V).adjoint) O)) / 2 -
        Real.log (LinearMap.det (blochBlockMap (siteTranslationRep φ hG)
          (siteTranslationRep φ hG) ψ₀
          ((covariantDerivative hG 1 V).adjoint ∘ₗ covariantDerivative hG 1 V) O)) := by
  rw [blochBlockMap_adjoint_comp_covariantDerivative hG hV] at hΓ ⊢
  rw [blochBlockMap_gaugeInvariantHessian_add hG hV] at hΔ ⊢
  simp only [blochLevelFunctional, seqComp_zero, blochBlockMap_id]
  have hinj : Injective (blochBlockMap (siteTranslationRep φ hG) (bondTranslationRep φ hG) ψ₀
      (covariantDerivative hG 1 V) O) :=
    Injective.of_comp (f := (blochBlockMap (siteTranslationRep φ hG) (bondTranslationRep φ hG) ψ₀
      (covariantDerivative hG 1 V) O).adjoint)
      ((Module.End.isUnit_iff _).1
        ((LinearMap.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hΓ))).injective
  refine levelFunctional_id_eq_of_det_ne_zero ?_ ?_ hinj hΔ
  · exact (isSymmetric_gaugeInvariantHessian hG V).blochBlockMap _
  · rw [blochBlockMap_gaugeInvariantHessian hG hV O]
    exact projCompress_comp_eq_zero _ _ (Submodule.le_orthogonal_orthogonal _)

/-- **Near `U = 1` the determinants of the blocks `𝒪 ≠ ℤp` do not vanish**: for `V` fixed by `T_p`
with the ghost and Feynman operators of the cosets invertible, the blocks of `Dᵀ D` and of
`h + D Dᵀ` on a pair `𝒪 ≠ ℤp` are those of these operators (`blochBlockMap_cosetGhostOperator`,
`blochBlockMap_cosetFeynmanOperator`), hence invertible. -/
theorem det_blochBlockMap_ne_zero_of_isUnit
    (hV : ∀ y ∈ ψ₀.ker, StraightExtension.translate V (φ y) = V)
    (hu : IsUnit (cosetGhostOperator hG φ ψ₀ V)) (hF : IsUnit (cosetFeynmanOperator hG φ ψ₀ V))
    {O : Finset (AddChar H ℂ ⧸ AddSubgroup.zmultiples ψ₀)} (hO : O ≠ ψ₀.blochPair 0) :
    LinearMap.det (blochBlockMap (siteTranslationRep φ hG) (siteTranslationRep φ hG) ψ₀
        ((covariantDerivative hG 1 V).adjoint ∘ₗ covariantDerivative hG 1 V) O) ≠ 0 ∧
      LinearMap.det (blochBlockMap (bondTranslationRep φ hG) (bondTranslationRep φ hG) ψ₀
        (gaugeInvariantHessian hG V + covariantDerivative hG 1 V ∘ₗ
          (covariantDerivative hG 1 V).adjoint) O) ≠ 0 := by
  rw [blochBlockMap_adjoint_comp_covariantDerivative hG hV,
    ← blochBlockMap_cosetGhostOperator hG hV hO, blochBlockMap_gaugeInvariantHessian_add hG hV,
    ← blochBlockMap_cosetFeynmanOperator hG hV hu hO]
  exact ⟨((LinearMap.isUnit_iff_isUnit_det _).1
      ((isKerIntertwining_cosetGhostOperator hG hV).isUnit_blochBlockMap hu O)).ne_zero,
    ((LinearMap.isUnit_iff_isUnit_det _).1
      ((isKerIntertwining_cosetFeynmanOperator hG hV).isUnit_blochBlockMap hF O)).ne_zero⟩

end Block

/-! ### Transport along an equality of sides -/

/-- **The functional of the level `0` is invariant under the transport of the lattice along an
equality of sides** `n₁ = n₂`: the configuration `U.cast h` with the translations `φ` read through
`Site.castAddEquiv h` has the functionals of `U` with the translations `φ`.  This identifies the
fine lattice of a chain of scales with the lattice `T^{(0)}` of upstream's tower. -/
theorem blochLevelFunctional_zero_cast {n₁ n₂ : ℕ} [NeZero n₁] [NeZero n₂] (h : n₁ = n₂)
    {H : Type*} [AddCommGroup H] [Fintype H] (φ : H →+ Site n₁) (ψ₀ : AddChar H ℂ)
    (U : Config N n₁)
    (Qs : ∀ _ : ℕ, LieSpace.L2 hG (Fin 4 × Site n₂) →ₗ[ℝ] LieSpace.L2 hG (Fin 4 × Site n₂))
    (Qs' : ∀ _ : ℕ, LieSpace.L2 hG (Fin 4 × Site n₁) →ₗ[ℝ] LieSpace.L2 hG (Fin 4 × Site n₁))
    (O : Finset (AddChar H ℂ ⧸ AddSubgroup.zmultiples ψ₀)) :
    blochLevelFunctional
        (fun _ ↦ bondTranslationRep ((Site.castAddEquiv h).toAddMonoidHom.comp φ) hG)
        (fun _ ↦ siteTranslationRep ((Site.castAddEquiv h).toAddMonoidHom.comp φ) hG) ψ₀
        (gaugeInvariantHessian hG (U.cast h)) (fun _ ↦ covariantDerivative hG 1 (U.cast h)) Qs 0 O =
      blochLevelFunctional (fun _ ↦ bondTranslationRep φ hG) (fun _ ↦ siteTranslationRep φ hG) ψ₀
        (gaugeInvariantHessian hG U) (fun _ ↦ covariantDerivative hG 1 U) Qs' 0 O := by
  subst h
  simp only [blochLevelFunctional, seqComp_zero]
  rfl

/-! ### The coarse functional as a sum of fine functionals -/

section Comp

variable {H : Type*} [AddCommGroup H] [Fintype H] (φ : H →+ Site n) {ψ₀ : AddChar (Site n) ℂ}
  {V : Config N n}

local notation "L2B" => LieSpace.L2 hG (Fin 4 × Site n)

omit [NeZero N] [NeZero n] [Fintype H] in
/-- The translations of `ker (ψ₀ ∘ φ)` read through `φ` fix a configuration fixed by `ker ψ₀`. -/
theorem translate_comp_eq_of_mem_ker (hV : ∀ y ∈ ψ₀.ker, StraightExtension.translate V y = V)
    {y : H} (hy : y ∈ (ψ₀.compAddMonoidHom φ).ker) : StraightExtension.translate V (φ y) = V :=
  hV _ (AddChar.mem_ker.2 (AddChar.mem_ker.1 hy))

/-- **The coarse functional of the level `0` on a pair is the sum of the fine functionals of the
pairs above it** (Supplement `S-prop:one-loop-window`, Step 2: "each coset of `T^{(k)}` is a union
of fibres of that level"): for `V` fixed by the translations `ker ψ₀` of the torus, a pair `j` of
cosets of `ℤ(ψ₀ ∘ φ)`, and the blocks of `Dᵀ D` and `h + D Dᵀ` invertible on the pairs of cosets of
`ℤψ₀` above `j`, `F_{0,j} = Σ_{j'} F_{0,j'}` over these pairs: the determinants of the blocks on `j`
are the products of those on the `j'` (`Representation.IsKerIntertwining.det_blochBlockMap_comp`),
and `F_0` is a difference of their logarithms (`blochLevelFunctional_zero_eq_log_det_feynmanForm`).
The averages `Qs`, `Qs'` do not enter at the level `0`. -/
theorem blochLevelFunctional_zero_comp_eq_sum
    (hV : ∀ y ∈ ψ₀.ker, StraightExtension.translate V y = V) (Qs Qs' : ∀ _ : ℕ, L2B →ₗ[ℝ] L2B)
    (j : Finset (AddChar H ℂ ⧸ AddSubgroup.zmultiples (ψ₀.compAddMonoidHom φ)))
    (hdet : ∀ j' ∈ AddChar.blochPairsAbove φ ψ₀ {j},
      LinearMap.det (blochBlockMap (siteTranslationRep (AddMonoidHom.id (Site n)) hG)
          (siteTranslationRep (AddMonoidHom.id (Site n)) hG) ψ₀
          ((covariantDerivative hG 1 V).adjoint ∘ₗ covariantDerivative hG 1 V) j') ≠ 0 ∧
        LinearMap.det (blochBlockMap (bondTranslationRep (AddMonoidHom.id (Site n)) hG)
          (bondTranslationRep (AddMonoidHom.id (Site n)) hG) ψ₀
          (gaugeInvariantHessian hG V + covariantDerivative hG 1 V ∘ₗ
            (covariantDerivative hG 1 V).adjoint) j') ≠ 0) :
    blochLevelFunctional (fun _ ↦ bondTranslationRep φ hG) (fun _ ↦ siteTranslationRep φ hG)
        (ψ₀.compAddMonoidHom φ) (gaugeInvariantHessian hG V)
        (fun _ ↦ covariantDerivative hG 1 V) Qs 0 j =
      ∑ j' ∈ AddChar.blochPairsAbove φ ψ₀ {j},
        blochLevelFunctional (fun _ ↦ bondTranslationRep (AddMonoidHom.id (Site n)) hG)
          (fun _ ↦ siteTranslationRep (AddMonoidHom.id (Site n)) hG) ψ₀ (gaugeInvariantHessian hG V)
          (fun _ ↦ covariantDerivative hG 1 V) Qs' 0 j' := by
  have hVf : ∀ y ∈ ψ₀.ker, StraightExtension.translate V (AddMonoidHom.id (Site n) y) = V := hV
  have hD := isKerIntertwining_covariantDerivative (hG := hG) (a := 1) hVf
  have hDa := IsKerIntertwining.adjoint hD isUnitary_siteTranslationRep
    isUnitary_bondTranslationRep
  have hfib : AddChar.blochPairsAbove φ ψ₀ {j} =
      (univ.image ψ₀.blochPair).filter (·.image (AddChar.restrictCoset φ ψ₀) = j) := by
    simp [AddChar.blochPairsAbove]
  have eX : LinearMap.det (blochBlockMap (bondTranslationRep φ hG) (bondTranslationRep φ hG)
      (ψ₀.compAddMonoidHom φ) (gaugeInvariantHessian hG V + covariantDerivative hG 1 V ∘ₗ
        (covariantDerivative hG 1 V).adjoint) j) = ∏ j' ∈ AddChar.blochPairsAbove φ ψ₀ {j},
      LinearMap.det (blochBlockMap (bondTranslationRep (AddMonoidHom.id (Site n)) hG)
        (bondTranslationRep (AddMonoidHom.id (Site n)) hG) ψ₀ (gaugeInvariantHessian hG V +
          covariantDerivative hG 1 V ∘ₗ (covariantDerivative hG 1 V).adjoint) j') := by
    rw [hfib]
    exact IsKerIntertwining.det_blochBlockMap_comp
      (IsIntertwiningMap.add (isKerIntertwining_gaugeInvariantHessian hG hVf) (hD.comp hDa)) j
  have eY : LinearMap.det (blochBlockMap (siteTranslationRep φ hG) (siteTranslationRep φ hG)
      (ψ₀.compAddMonoidHom φ) ((covariantDerivative hG 1 V).adjoint ∘ₗ
        covariantDerivative hG 1 V) j) = ∏ j' ∈ AddChar.blochPairsAbove φ ψ₀ {j},
      LinearMap.det (blochBlockMap (siteTranslationRep (AddMonoidHom.id (Site n)) hG)
        (siteTranslationRep (AddMonoidHom.id (Site n)) hG) ψ₀
        ((covariantDerivative hG 1 V).adjoint ∘ₗ covariantDerivative hG 1 V) j') := by
    rw [hfib]
    exact IsKerIntertwining.det_blochBlockMap_comp (IsIntertwiningMap.comp hDa hD) j
  rw [blochLevelFunctional_zero_eq_log_det_feynmanForm hG
      (fun _ ↦ translate_comp_eq_of_mem_ker φ hV) Qs
      (eY ▸ prod_ne_zero_iff.2 fun j' hj' ↦ (hdet j' hj').1)
      (eX ▸ prod_ne_zero_iff.2 fun j' hj' ↦ (hdet j' hj').2), eX, eY,
    Real.log_prod fun j' hj' ↦ (hdet j' hj').2, Real.log_prod fun j' hj' ↦ (hdet j' hj').1,
    sum_div, ← sum_sub_distrib]
  exact sum_congr rfl fun j' hj' ↦ (blochLevelFunctional_zero_eq_log_det_feynmanForm hG hVf Qs'
    (hdet j' hj').1 (hdet j' hj').2).symm

/-- **The coarse coset sum of the functional of the level `0` is the fine coset sum over the pairs
above the coarse pairs `𝒪 ≠ ℤp`** (Supplement `S-prop:one-loop-window`, Step 2: "the sum over the
cosets of `T^{(k)}` is the sum over `l` of the sums of the level … over the quasi-momenta of the
level which lie above the quasi-momenta of `T^{(k)}` outside `ℤp₀`"): for `V` fixed by `ker ψ₀`,
with the blocks of `Dᵀ D` and `h + D Dᵀ` invertible on the fine pairs above the pairs `𝒪 ≠ ℤp`,
`Σ_{𝒪 ≠ ℤp} F_{0,𝒪} = Σ_{𝒪'} F_{0,𝒪'}` over these fine pairs
(`blochLevelFunctional_zero_comp_eq_sum` pair by pair), which are pairs `𝒪' ≠ ℤψ₀`
(`AddChar.blochPairsAbove_nonzeroBlochPairs_subset`). -/
theorem sum_blochLevelFunctional_zero_comp_eq_sum
    (hV : ∀ y ∈ ψ₀.ker, StraightExtension.translate V y = V) (Qs Qs' : ∀ _ : ℕ, L2B →ₗ[ℝ] L2B)
    (hdet : ∀ j' ∈ AddChar.blochPairsAbove φ ψ₀ (ψ₀.compAddMonoidHom φ).nonzeroBlochPairs,
      LinearMap.det (blochBlockMap (siteTranslationRep (AddMonoidHom.id (Site n)) hG)
          (siteTranslationRep (AddMonoidHom.id (Site n)) hG) ψ₀
          ((covariantDerivative hG 1 V).adjoint ∘ₗ covariantDerivative hG 1 V) j') ≠ 0 ∧
        LinearMap.det (blochBlockMap (bondTranslationRep (AddMonoidHom.id (Site n)) hG)
          (bondTranslationRep (AddMonoidHom.id (Site n)) hG) ψ₀
          (gaugeInvariantHessian hG V + covariantDerivative hG 1 V ∘ₗ
            (covariantDerivative hG 1 V).adjoint) j') ≠ 0) :
    ∑ j ∈ (ψ₀.compAddMonoidHom φ).nonzeroBlochPairs,
        blochLevelFunctional (fun _ ↦ bondTranslationRep φ hG) (fun _ ↦ siteTranslationRep φ hG)
          (ψ₀.compAddMonoidHom φ) (gaugeInvariantHessian hG V)
          (fun _ ↦ covariantDerivative hG 1 V) Qs 0 j =
      ∑ j' ∈ AddChar.blochPairsAbove φ ψ₀ (ψ₀.compAddMonoidHom φ).nonzeroBlochPairs,
        blochLevelFunctional (fun _ ↦ bondTranslationRep (AddMonoidHom.id (Site n)) hG)
          (fun _ ↦ siteTranslationRep (AddMonoidHom.id (Site n)) hG) ψ₀ (gaugeInvariantHessian hG V)
          (fun _ ↦ covariantDerivative hG 1 V) Qs' 0 j' := by
  classical
  have habove (j) (hj : j ∈ (ψ₀.compAddMonoidHom φ).nonzeroBlochPairs) :
      AddChar.blochPairsAbove φ ψ₀ {j} =
        (AddChar.blochPairsAbove φ ψ₀ (ψ₀.compAddMonoidHom φ).nonzeroBlochPairs).filter
          (·.image (AddChar.restrictCoset φ ψ₀) = j) := by
    ext j'
    simp only [AddChar.mem_blochPairsAbove, mem_singleton, mem_filter]
    exact ⟨fun h ↦ ⟨⟨h.1, h.2 ▸ hj⟩, h.2⟩, fun h ↦ ⟨h.1.1, h.2⟩⟩
  rw [← sum_fiberwise_of_maps_to (g := (·.image (AddChar.restrictCoset φ ψ₀)))
    fun j' hj' ↦ (AddChar.mem_blochPairsAbove.1 hj').2]
  refine sum_congr rfl fun j hj ↦ ?_
  rw [← habove j hj]
  exact blochLevelFunctional_zero_comp_eq_sum hG φ hV Qs Qs' j fun j' hj' ↦
    hdet j' (by rw [habove j hj] at hj'; exact (mem_filter.1 hj').1)

end Comp

end CoreLean.WilsonLoop
