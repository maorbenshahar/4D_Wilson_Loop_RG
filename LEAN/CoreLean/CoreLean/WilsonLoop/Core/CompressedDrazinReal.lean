module

public import CoreLean.WilsonLoop.Core.CompressedDrazin
public import CoreLean.WilsonLoop.Core.LieCCompression

/-!
# The compressed inverse of an operator with a real form

An operator `T` of matrix-valued functions with a real form `T_ℝ`, `π T f = T_ℝ f` on the `𝔤`-valued
functions, is invertible on the compressed functions where `T_ℝ` is invertible, and its compressed
inverse there has the real form `T_ℝ⁻¹`.  The operator `T` itself need not preserve the values in
`𝔤`.

## Main statements

* `GaugeGroup.LieSpace.isUnit_ckern_piFun_of_valL2`, `GaugeGroup.LieSpace.cdrazin_piFun_valL2`: on
  functions.
* `GaugeGroup.LieSpace.cdrazin_piF1_valForm1L2`: on the `1`-forms of a torus.
* `GaugeGroup.LieSpace.cdrazin_piFun_comp_cdrazin_comp_valL2`,
  `GaugeGroup.LieSpace.compressL2_cdrazin_piFun_comp_cdrazin_comp`: `(Q T^♯ Q^*)^♯` has the real
  form `(Q_ℝ T_ℝ⁻¹ (π Q^*)_ℝ)⁻¹` where `Q` and `π Q^*` preserve `𝔤`.

## References

Core `def:landau-operators`(iv); Supplement `S-eq:g-one-inverse`, `S-sec:symbols` ("Symbols").
-/

@[expose] public section

open scoped Ring

noncomputable section

namespace CoreLean.GaugeGroup.LieSpace

open CompressedInverse SequenceOperators WilsonLoop

variable {N : ℕ} {G : GaugeGroup N} (hG : G.LieInput)

section Functions

variable {ι : Type*} [Finite ι] {T : Module.End ℂ (ι → Matrix (Fin N) (Fin N) ℂ)}
  {Tr : Module.End ℝ (LieSpace.L2 hG ι)}

omit [Finite ι] in
/-- The compression of an operator with the real form `T_ℝ` is the complex extension of `T_ℝ`. -/
theorem compressLieC_eq_extend_of_valL2
    (h : ∀ f, piFun hG ι (T (valL2 hG ι f)) = valL2 hG ι (Tr f)) :
    compressLieC hG T = (RealForm.piLp (fun _ : ι ↦ realForm hG) 2).extend Tr := by
  have hT : PreservesLie G (piFun hG ι ∘ₗ T) := (preservesLie_iff_valL2 hG).2 fun f k ↦ by
    rw [LinearMap.comp_apply, h]
    exact valL2_apply_mem _ k
  have hr : compressL2 hG ((piFun hG ι ∘ₗ T).restrictScalars ℝ) = Tr := LinearMap.ext fun f ↦ by
    rw [compressL2_apply, LinearMap.restrictScalars_apply, LinearMap.comp_apply, h, projL2_valL2]
  rw [← compressLieC_piFun_comp, ← extendHom_compressL2_eq_compressLieC hG hT, hr,
    RealForm.extendHom_self]

omit [Finite ι] in
/-- **An operator with an invertible real form is invertible on the compressed functions.** -/
theorem isUnit_ckern_piFun_of_valL2
    (h : ∀ f, piFun hG ι (T (valL2 hG ι f)) = valL2 hG ι (Tr f)) (hu : IsUnit Tr) :
    IsUnit (ckern (piFun hG ι) T) := by
  refine (isUnit_ckern_iff_isUnit_comp_of_eq (projLieC_comp_valLieC hG)
    (valLieC_comp_projLieC hG) T).2 ?_
  change IsUnit (compressLieC hG T)
  rw [compressLieC_eq_extend_of_valL2 hG h]
  exact hu.map (RealForm.extendAlgHom _)

/-- **The compressed inverse of an operator with an invertible real form** (Core
`def:landau-operators`(iv)) has the inverse real form. -/
theorem cdrazin_piFun_valL2
    (h : ∀ f, piFun hG ι (T (valL2 hG ι f)) = valL2 hG ι (Tr f)) (hu : IsUnit Tr)
    (f : LieSpace.L2 hG ι) :
    cdrazin (piFun hG ι) T (valL2 hG ι f) = valL2 hG ι (Tr⁻¹ʳ f) := by
  rw [cdrazin_eq_cinv_of_isUnit (isUnit_ckern_piFun_of_valL2 hG h hu), cinv_piFun_eq_valLieC_comp,
    compressLieC_eq_extend_of_valL2 hG h, LinearMap.comp_apply, LinearMap.comp_apply,
    ← valLieC_piLp_incl, projLieC_valLieC, ← RealForm.extend_ringInverse, RealForm.extend_incl,
    valLieC_piLp_incl]

/-- **The compressed inverse of `Q T^♯ Q^*` for an operator `T` with an invertible real form**
(Core `def:landau-operators`(iv), `(Q G_1 Q^*)⁻¹` with `G_1 = T^♯`): where `T` has the invertible
real form `T_ℝ`, `Q` preserves `𝔤` and `π Q^*` does, `Q T^♯ Q^*` (`T^♯` the compressed inverse of
`T`) has the real form `Q_ℝ T_ℝ⁻¹ (π Q^*)_ℝ`, and its compressed inverse has the inverse real form
where that is invertible.  `T^♯` factors through `π` (`CompressedInverse.cdrazin_P`), so only
`π Q^*` needs to preserve `𝔤`. -/
theorem cdrazin_piFun_comp_cdrazin_comp_valL2 {κ : Type*} [Finite κ]
    {Q : (ι → Matrix (Fin N) (Fin N) ℂ) →ₗ[ℂ] (κ → Matrix (Fin N) (Fin N) ℂ)}
    {Qs : (κ → Matrix (Fin N) (Fin N) ℂ) →ₗ[ℂ] (ι → Matrix (Fin N) (Fin N) ℂ)}
    (h : ∀ f, piFun hG ι (T (valL2 hG ι f)) = valL2 hG ι (Tr f)) (hu : IsUnit Tr)
    (hQ : PreservesLie G Q) (hQs : PreservesLie G (piFun hG ι ∘ₗ Qs))
    (hu' : IsUnit (compressL2 hG (Q.restrictScalars ℝ) ∘ₗ Tr⁻¹ʳ ∘ₗ
      compressL2 hG ((piFun hG ι ∘ₗ Qs).restrictScalars ℝ)))
    (f : LieSpace.L2 hG κ) :
    cdrazin (piFun hG κ) (Q ∘ₗ cdrazin (piFun hG ι) T ∘ₗ Qs) (valL2 hG κ f) =
      valL2 hG κ ((compressL2 hG (Q.restrictScalars ℝ) ∘ₗ Tr⁻¹ʳ ∘ₗ
        compressL2 hG ((piFun hG ι ∘ₗ Qs).restrictScalars ℝ))⁻¹ʳ f) := by
  refine cdrazin_piFun_valL2 hG (fun g ↦ ?_) hu' f
  have hs : piFun hG ι (Qs (valL2 hG κ g)) =
      valL2 hG ι (compressL2 hG ((piFun hG ι ∘ₗ Qs).restrictScalars ℝ) g) :=
    (valL2_compressL2_of_mapsTo (T := (piFun hG ι ∘ₗ Qs).restrictScalars ℝ)
      ((preservesLie_iff_valL2 hG).1 hQs) g).symm
  have hq (u : LieSpace.L2 hG ι) :
      Q (valL2 hG ι u) = valL2 hG κ (compressL2 hG (Q.restrictScalars ℝ) u) :=
    (valL2_compressL2_of_mapsTo (T := Q.restrictScalars ℝ)
      ((preservesLie_iff_valL2 hG).1 hQ) u).symm
  rw [LinearMap.comp_apply, LinearMap.comp_apply, ← cdrazin_P (piFun_idem hG ι), hs,
    cdrazin_piFun_valL2 hG h hu, hq, piFun_valL2]
  rfl

/-- **The real compression of the compressed inverse of `Q T^♯ Q^*`** is
`(Q_ℝ T_ℝ⁻¹ (π Q^*)_ℝ)⁻¹` (`cdrazin_piFun_comp_cdrazin_comp_valL2`). -/
theorem compressL2_cdrazin_piFun_comp_cdrazin_comp {κ : Type*} [Finite κ]
    {Q : (ι → Matrix (Fin N) (Fin N) ℂ) →ₗ[ℂ] (κ → Matrix (Fin N) (Fin N) ℂ)}
    {Qs : (κ → Matrix (Fin N) (Fin N) ℂ) →ₗ[ℂ] (ι → Matrix (Fin N) (Fin N) ℂ)}
    (h : ∀ f, piFun hG ι (T (valL2 hG ι f)) = valL2 hG ι (Tr f)) (hu : IsUnit Tr)
    (hQ : PreservesLie G Q) (hQs : PreservesLie G (piFun hG ι ∘ₗ Qs))
    (hu' : IsUnit (compressL2 hG (Q.restrictScalars ℝ) ∘ₗ Tr⁻¹ʳ ∘ₗ
      compressL2 hG ((piFun hG ι ∘ₗ Qs).restrictScalars ℝ))) :
    compressL2 hG ((cdrazin (piFun hG κ) (Q ∘ₗ cdrazin (piFun hG ι) T ∘ₗ Qs)).restrictScalars ℝ) =
      (compressL2 hG (Q.restrictScalars ℝ) ∘ₗ Tr⁻¹ʳ ∘ₗ
        compressL2 hG ((piFun hG ι ∘ₗ Qs).restrictScalars ℝ))⁻¹ʳ :=
  LinearMap.ext fun f ↦ by
    rw [compressL2_apply, LinearMap.restrictScalars_apply,
      cdrazin_piFun_comp_cdrazin_comp_valL2 hG h hu hQ hQs hu', projL2_valL2]

end Functions

/-- **The compressed inverse of an operator of the `1`-forms of a torus with an invertible real
form** (Core `def:landau-operators`(iv)) has the inverse real form. -/
theorem cdrazin_piF1_valForm1L2 {n : ℕ} [NeZero n] {T : Module.End ℂ (Form1 N n)}
    {Tr : Module.End ℝ (LieSpace.L2 hG (Fin 4 × Site n))}
    (h : ∀ A, piF1 hG Set.univ (T (valForm1L2 hG n A)) = valForm1L2 hG n (Tr A)) (hu : IsUnit Tr)
    (A : LieSpace.L2 hG (Fin 4 × Site n)) :
    cdrazin (piF1 hG Set.univ) T (valForm1L2 hG n A) = valForm1L2 hG n (Tr⁻¹ʳ A) := by
  let e := LinearEquiv.curry ℂ (Matrix (Fin N) (Fin N) ℂ) (Fin 4) (Site n)
  have h' (f : LieSpace.L2 hG (Fin 4 × Site n)) :
      piFun hG _ (e.symm.conj T (valL2 hG _ f)) = valL2 hG _ (Tr f) := by
    refine e.injective (Eq.trans ?_ (h f))
    rw [piF1_univ_eq_conj]
    rfl
  have hT : T = e.conj (e.symm.conj T) := by
    ext
    simp
  rw [piF1_univ_eq_conj, hT]
  exact (LinearMap.congr_fun (cdrazin_conj e _ _) _).trans
    (congrArg e (cdrazin_piFun_valL2 hG h' hu A))

end CoreLean.GaugeGroup.LieSpace
