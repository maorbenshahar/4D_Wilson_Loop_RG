import CoreLean.WilsonLoop.Core.BareFibreIntegrand
import CoreLean.WilsonLoop.Core.FormPullbackL2
import CoreLean.WilsonLoop.Core.HessianLatticeSymmStabilizer
import CoreLean.WilsonLoop.Core.LatticeSymmSignedPerm
import CoreLean.WilsonLoop.Core.PlaneWaveSymbolSymmetry
import CoreLean.WilsonLoop.ForMathlib.RepresentationTheory.BlochBlockAddEquiv

/-!
# The coset sums of `log det` under the symmetries of the lattice

The coset sum `Σ_{𝒪 ≠ ℤp} log det A(e^{i P_q b})_𝒪` of an operator of the configurations
(`cosetLogDet`, Supplement `S-sec:symbols`, "Cosets") is invariant under the isometries which
carry the translations of `ker ψ_q` to those of `ker ψ_{q'}` along an automorphism `R` of the
torus with `ψ_{q'} ∘ R = ψ_q`, and the operator at `e^{i P_q b}` to the operator at
`e^{i P_{q'} b'}` (`cosetLogDet_eq_of_isometry`): such an isometry carries the Bloch blocks of `q`
onto those of `q'`, with the same determinants (`Representation.sum_nonzeroBlochPairs_of_addEquiv`).
The isometry may depend on the configuration, and the operators need not commute with the
translations.

This is how the functionals of the cosets are invariant under the symmetries `h : x ↦ R x + t` of
the lattice (Supplement, the remark after `S-lem:angular-coefficient`: "`B_F` is invariant under
the lattice symmetries"; Core `prop:polarisation`(ii)): the label `q` goes to `R q`
(`planeWave_piLinearEquiv`), and the operators at the transported configuration are conjugate to
those at `e^{i P_q b}` by the pull-back of the forms along `h⁻¹` at that configuration.  For the
Feynman gauge and ghost operators of the cosets this conjugation is stated here
(`exists_isometry_cosetFeynmanGaugeOperator_fieldEquiv`,
`exists_isometry_cosetGhostOperator_fieldEquiv`), and its proof is to be written.

## Main statements

* `cosetLogDet_eq_of_isometry`: **the coset sums of `log det` are invariant under the isometries
  which carry the translations and the operators**.
* `exists_isometry_cosetFeynmanGaugeOperator_fieldEquiv`,
  `exists_isometry_cosetGhostOperator_fieldEquiv`: the Feynman gauge and ghost operators of the
  cosets at the transported fields are conjugate to those at the fields.

## References

* Supplement (`BALABAN_SUPPLEMENT.tex`), `S-sec:symbols` ("Cosets"), the remark after
  `S-lem:angular-coefficient`; Core `def:grid-maps`(iii), `prop:polarisation`(ii).
-/

open Representation

noncomputable section

namespace CoreLean.WilsonLoop

open _root_.CoreLean.GaugeGroup

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) {K : ℕ} [NeZero K]

local notation "L2B" => LieSpace.L2 hG (Fin 4 × Site K)
local notation "L2S" => LieSpace.L2 hG (Site K)

section General

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {ρ : Representation ℝ (Multiplicative (Site K)) V} {A A' : Config N K → Module.End ℝ V}
  {q q' : Site K} {x x' : Fin 4 × Site K → LieSpace hG}

omit [NeZero N] in
/-- **The coset sums of `log det` are invariant under the isometries which carry the translations
and the operators** (Supplement `S-sec:symbols`, "Cosets"): let `R` be an automorphism of the
torus with `ψ_{q'} ∘ R = ψ_q`, and `e` a linear isometry with `e T_s = T_{R s} e` for the
translations `s ∈ ker ψ_q` and `A'(e^{i P_{q'} b'}) e = e A(e^{i P_q b})`.  Then
`Σ_{𝒪 ≠ ℤp'} log det A'(e^{i P_{q'} b'})_𝒪 = Σ_{𝒪 ≠ ℤp} log det A(e^{i P_q b})_𝒪`
(`Representation.sum_nonzeroBlochPairs_of_addEquiv`). -/
theorem cosetLogDet_eq_of_isometry (R : Site K ≃+ Site K)
    (hq : (planeWave q').compAddMonoidHom R = planeWave q) (e : V ≃ₗᵢ[ℝ] V)
    (he : ρ.IsKerIntertwining (ρ.comp (R : Site K →+ Site K).toMultiplicative) (planeWave q)
      (e.toLinearEquiv : V →ₗ[ℝ] V))
    (hA : ∀ v, A' (bareCosetConfig hG q' x') (e v) = e (A (bareCosetConfig hG q x) v)) :
    cosetLogDet hG ρ A' q' x' = cosetLogDet hG ρ A q x := by
  rw [cosetLogDet_apply, cosetLogDet_apply]
  exact sum_nonzeroBlochPairs_of_addEquiv Real.log e hq he hA

end General

/-! ### The operators of the cosets under the symmetries of the lattice -/

section Symmetry

variable (h : LatticeSymm K)

/-- The plane waves along the linear part `R` of a symmetry of the lattice: `ψ_{Rq} ∘ R = ψ_q`
(`planeWave_piLinearEquiv`; Supplement `S-sec:symbols`, "Cosets", along the symmetries of
`S-lem:angular-coefficient`). -/
@[simp]
theorem compAddMonoidHom_planeWave_linearPart (q : Site K) :
    (planeWave (h.linearPart.piLinearEquiv (ZMod K) (ZMod K) q)).compAddMonoidHom
        (h.linearPart.piLinearEquiv (ZMod K) (ZMod K)).toAddEquiv = planeWave q :=
  AddChar.ext _ _ fun x ↦ planeWave_piLinearEquiv h.linearPart q x

/-- **The Feynman gauge operator of the cosets is covariant under the symmetries of the lattice**
(Core `prop:polarisation`(ii), the proof; Supplement, the remark after
`S-lem:angular-coefficient`): for a symmetry `h : x ↦ R x + t` of the torus, a label `q` and a
field `b`, there is a linear isometry `e` of the `𝔤`-valued `1`-forms with `e T_s = T_{R s} e` for
the translations `s ∈ ker ψ_q`, which carries `𝐇 + D Dᵀ + Q₀` at `U = e^{i P_q b}` and the label
`q` to `𝐇 + D Dᵀ + Q₀` at `e^{i P_{Rq} h b}` and the label `R q`.

The proof to be written.  The configuration `e^{i P_{Rq} h b}` is the pull-back of `U` along
`h⁻¹`: `P_{Rq} h = h P_q` (the symmetry conjugates the translations, `h T_s h⁻¹ = T_{R s}`, and
`R ker ψ_q = ker ψ_{Rq}`), and `e^{i h b}` is the pull-back of `e^{ib}`
(`GField.toConfig_pullback_eq_config`).  The isometry is the pull-back of the `1`-forms along
`h⁻¹` at `U`, upstream's `isoForm P t U` (`LatticeSymm.formPullback_eq_isoForm`), whose weight on
a bond which `h` reverses is `-Ad(U_b)⁻¹` (`LatticeSymm.formWeight_eq_negAdEquiv`); it is not
`fieldEquiv`, which is this isometry at `U = 1` only.  It carries `𝐇` (upstream's
`SignedPerm.hessOp_compress_config_of_mem_lieCStabilizer`, `U` having its values in `G`) and,
with the permutation of the sites on the `0`-forms, `D` (`SignedPerm.D0_config`), hence `D Dᵀ`.
The weights are invariant under the translations of `ker ψ_q`, which fix `U`
(`translate_bareCosetConfig`), so `e T_s = T_{R s} e` for these; then `e` carries `Q₀`, the real
Bloch projection of the coset `ℤp`, to that of `ℤ(Rp)`
(`Representation.comp_realBlochProj_of_addEquiv`). -/
theorem exists_isometry_cosetFeynmanGaugeOperator_fieldEquiv (q : Site K)
    (b : Fin 4 × Site K → LieSpace hG) :
    ∃ e : L2B ≃ₗᵢ[ℝ] L2B,
      (bondTranslationRep (AddMonoidHom.id (Site K)) hG).IsKerIntertwining
        ((bondTranslationRep (AddMonoidHom.id (Site K)) hG).comp
          ((h.linearPart.piLinearEquiv (ZMod K) (ZMod K)).toAddEquiv :
            Site K →+ Site K).toMultiplicative) (planeWave q)
        (e.toLinearEquiv : L2B →ₗ[ℝ] L2B) ∧
      ∀ v, cosetFeynmanGaugeOperator hG (AddMonoidHom.id (Site K))
          (planeWave (h.linearPart.piLinearEquiv (ZMod K) (ZMod K) q))
          (bareCosetConfig hG (h.linearPart.piLinearEquiv (ZMod K) (ZMod K) q)
            (h.fieldEquiv (LieSpace hG) b)) (e v) =
        e (cosetFeynmanGaugeOperator hG (AddMonoidHom.id (Site K)) (planeWave q)
          (bareCosetConfig hG q b) v) := by
  -- the route: the pull-back of the forms along `h⁻¹` at `U`, which carries `𝐇` and `D`
  have _ := @LatticeSymm.levelHessian_act_formPullbackL2
  have _ := @LatticeSymm.covariantDerivative_act_sitePullbackL2
  have _ := @LatticeSymm.adjoint_covariantDerivative_act_formPullbackL2
  have _ := @LatticeSymm.formPullbackL2_bondTranslationRep
  have _ := @GField.toConfig_pullback_eq_config
  have _ := @comp_realBlochProj_of_addEquiv.{0, 0, 0, 0}
  sorry

/-- **The ghost operator of the cosets is covariant under the symmetries of the lattice** (Core
`prop:polarisation`(ii), the proof): for a symmetry `h : x ↦ R x + t` of the torus, a label `q`
and a field `b`, there is a linear isometry `e` of the `𝔤`-valued `0`-forms with
`e T_s = T_{R s} e` for the translations `s ∈ ker ψ_q`, which carries `Dᵀ D + P₀` at
`U = e^{i P_q b}` and the label `q` to `Dᵀ D + P₀` at `e^{i P_{Rq} h b}` and the label `R q`.

The proof to be written: `e` is the permutation `λ ↦ λ ∘ h⁻¹` of the sites, which commutes with
the translations along `R` (`e T_s = T_{R s} e` for every `s`); `D` at the pull-back of `U` along
`h⁻¹` is the pull-back of the `1`-forms (see `exists_isometry_cosetFeynmanGaugeOperator_fieldEquiv`)
composed with `D` at `U` and `e⁻¹` (`SignedPerm.D0_config`), so `Dᵀ D` is carried by `e`, and so
is `P₀` (`Representation.comp_realBlochProj_of_addEquiv`). -/
theorem exists_isometry_cosetGhostOperator_fieldEquiv (q : Site K)
    (b : Fin 4 × Site K → LieSpace hG) :
    ∃ e : L2S ≃ₗᵢ[ℝ] L2S,
      (siteTranslationRep (AddMonoidHom.id (Site K)) hG).IsKerIntertwining
        ((siteTranslationRep (AddMonoidHom.id (Site K)) hG).comp
          ((h.linearPart.piLinearEquiv (ZMod K) (ZMod K)).toAddEquiv :
            Site K →+ Site K).toMultiplicative) (planeWave q)
        (e.toLinearEquiv : L2S →ₗ[ℝ] L2S) ∧
      ∀ v, cosetGhostOperator hG (AddMonoidHom.id (Site K))
          (planeWave (h.linearPart.piLinearEquiv (ZMod K) (ZMod K) q))
          (bareCosetConfig hG (h.linearPart.piLinearEquiv (ZMod K) (ZMod K) q)
            (h.fieldEquiv (LieSpace hG) b)) (e v) =
        e (cosetGhostOperator hG (AddMonoidHom.id (Site K)) (planeWave q)
          (bareCosetConfig hG q b) v) := by
  -- the route: the permutation of the sites, and `D` carried by the pull-back of the forms
  have _ := @LatticeSymm.covariantDerivative_act_sitePullbackL2
  have _ := @LatticeSymm.adjoint_covariantDerivative_act_formPullbackL2
  have _ := @LatticeSymm.sitePullbackL2_symm_siteTranslationRep
  have _ := @GField.toConfig_pullback_eq_config
  have _ := @comp_realBlochProj_of_addEquiv.{0, 0, 0, 0}
  sorry

end Symmetry

end CoreLean.WilsonLoop
