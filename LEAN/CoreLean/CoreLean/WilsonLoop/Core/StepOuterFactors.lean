import CoreLean.WilsonLoop.Core.StepGaussian
import CoreLean.WilsonLoop.Core.StepInnerOuter
import CoreLean.WilsonLoop.Core.StepTestsPass
import CoreLean.WilsonLoop.ForMathlib.Analysis.Calculus.FDeriv.Add

/-!
# The factors of a step as functions of the outer variable

The proof of `lem:step-term` (Core, `Continuum Limit Drafts/BALABAN_CORE.tex`, "The change of
variables") writes the variable of the integral of a union `Λ = Λ_{n+1}` as
`A' = A^in + A'^out`, the inner variable on `𝖡^in = 𝖻^*(Λ)` and the outer variable on
`𝖡^out = 𝖻^*(Ω_{n+1}) \ 𝖻^*(Λ)`, and reads the factors of the term, but `χ^{(n)}(Λ)` and `F`, as
functions of the outer variable. (`def:step-operation` splits the field `A = Ψ_{n+1}(A')` in the
same way, `A = A^in + A^out`, with the outer field `A^out`.) This file proves this at the level of
the fields and of their magnitudes, for a union `Λ` in the start of the cascade
(`Core/StepInnerOuter.lean`):

* `Ψ_{n+1}` commutes with the translations by inner fields, and its derivative is invariant under
  them, so that the Jacobian is a function of the outer variable;
* `𝟏_Λ`, `χ^{(n)c}(𝖱)` and `χ'^{loc}_n(S_{n+1})` read the field at outer bonds only
  (`lem:region-cascade`(iii), the remark after `def:step-operation`);
* `χ^{(n)}((Ω^{∼-1}_{n+1} \ 𝖱) \ Λ)` reads inner bonds too, but the product
  `χ^{(n)}((Ω^{∼-1}_{n+1} \ 𝖱) \ Λ) χ^{(n)}(Λ)` does not change when the first factor is read at
  the outer variable (the remark after `def:step-operation`).

## Main definitions

* `Scales.innerOuterFluct`: the sum on `𝖻^*(Ω_{n+1})` of a function on the inner bonds and one on
  the outer bonds, each extended by zero (`extendFluct`): the split `A' = A^in + A'^out` of the
  variable of `lem:step-term`, and the split `A = A^in + A^out` of the field of
  `def:step-operation`.

## Main statements

* `fluctPassProduct_mul_fluctPassProduct_eq_of_le`, `fluctPassProduct_eq_sdiff_mul_of_le`: the
  remark after `def:step-operation`, for magnitudes;
  `CubeSystem.fluctPassProduct_innerOuterFluct_eq_mul`: at the step,
  `χ_t(Ω^{∼-1} \ 𝖱)(a) = χ_t((Ω^{∼-1} \ 𝖱) \ Λ)(a^out) χ_t(Λ)(a)`, for every threshold `t`.
* `CubeSystem.regionIndicator_innerOuterFluct`, `CubeSystem.fluctFailProduct_innerOuterFluct`,
  `Label.StepChoice.localDeviationProduct_innerOuterFluct`: `𝟏_Λ`, `χ^{(n)c}(𝖱)` and
  `χ'^{loc}_n(S_{n+1})` are functions of the outer variable.
* `boundaryChange_add_of_forall_mem_eq_zero`, `HistoryTests.stepChange_add_extendFluct`:
  `Ψ_{n+1}` commutes with the translations by the fields which vanish on `𝖲`, among them the
  inner fields; `HistoryTests.fderiv_stepChange_add_extendFluct`: its derivative is invariant
  under them; `HistoryTests.stepChange_innerOuterFluct`,
  `HistoryTests.fderiv_stepChange_innerOuterFluct`: the same at `A^in + A'^out`.

## Implementation notes

* The outer part of `A^in + A'^out`, read on the bonds of `T^{(n)}`, is `A'^out` read there
  (`Scales.fluctOnBonds_extendFluct`), a function of the outer variable alone; its magnitudes are
  at most those of `A^in + A'^out` and differ from them only at inner bonds.
* `Ψ_{n+1}` has no differentiability hypothesis in the invariance of its derivative: a map which
  commutes with a translation has an invariant derivative (`fderiv_add_eq_of_forall_add`).
* The remark is stated for every threshold `t`; the Core's is `ϑ_n`.
-/

open Finset Function

open scoped ENNReal Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace WilsonLoop

open Cubes CubeGrid GaugeGroup

variable {N : ℕ}

/-! ### The remark after `def:step-operation` -/

section Remark

variable {C : CubeSystem} {n : ℕ} {hk : n < C.k} {a a' : Fin 4 × Site (C.cellNum n) → ℝ≥0∞}
  {t : ℝ≥0∞} {X Y : Finset (C.s (n + 1) hk).Idx}

/-- **The remark after `def:step-operation`, for magnitudes**: in the product `χ(X) χ(Y)`, the
factor `χ(X)` may be read at magnitudes `a' ≤ a` which differ from `a` only at bonds of the tests
of `Y`. Where `χ(Y)(a) ≠ 0`, these bonds pass at `a`, hence at `a'`. -/
theorem fluctPassProduct_mul_fluctPassProduct_eq_of_le (hle : a' ≤ a)
    (h : ∀ b, a' b ≠ a b → ∃ c ∈ Y, b ∈ deviationBonds n hk c) :
    fluctPassProduct hk t a X * fluctPassProduct hk t a Y =
      fluctPassProduct hk t a' X * fluctPassProduct hk t a Y := by
  rcases eq_or_ne (fluctPassProduct hk t a Y) 0 with hY | hY
  · rw [hY, mul_zero, mul_zero]
  refine congrArg (· * _) (fluctPassProduct_congr fun _ _ b _ ↦ ?_)
  rcases eq_or_ne (a' b) (a b) with hb | hb
  · rw [hb]
  obtain ⟨c, hc, hbc⟩ := h b hb
  have hlt := (le_sup hbc).trans_lt (sharpProduct_ne_zero_iff.1 hY c hc)
  exact iff_of_true hlt ((hle b).trans_lt hlt)

/-- **The remark after `def:step-operation`, for magnitudes**: for `Y ⊆ X`,
`χ(X)(a) = χ(X \ Y)(a') χ(Y)(a)` for magnitudes `a' ≤ a` which differ from `a` only at bonds of
the tests of `Y`. -/
theorem fluctPassProduct_eq_sdiff_mul_of_le (hYX : Y ⊆ X) (hle : a' ≤ a)
    (h : ∀ b, a' b ≠ a b → ∃ c ∈ Y, b ∈ deviationBonds n hk c) :
    fluctPassProduct hk t a X = fluctPassProduct hk t a' (X \ Y) * fluctPassProduct hk t a Y := by
  rw [← fluctPassProduct_mul_fluctPassProduct_eq_of_le hle h]
  exact (prod_sdiff hYX).symm

end Remark

/-! ### The field of the inner and outer variables -/

namespace Scales

variable {S : Scales} {n : ℕ} {hn : n + 1 ≤ S.k}
  {T T₁ : Finset (Fin 4 × Site (S.L * S.cellNum (n + 1)))}

/-- Reading a field on the bonds of `T^{(n)}` is additive. -/
theorem fluctOnBonds_add {E : Type*} [AddZeroClass E] (A B : T → E) :
    S.fluctOnBonds n hn T (A + B) = S.fluctOnBonds n hn T A + S.fluctOnBonds n hn T B := by
  simp only [fluctOnBonds_eq_extend, ← extend_add, add_zero]

variable {G : GaugeGroup N} {hG : G.LieInput}

/-- **A field extended by zero from `T₁ ⊆ T`, read on the bonds of `T^{(n)}`, is the field read
there.** -/
@[simp]
theorem fluctOnBonds_extendFluct (h : T₁ ⊆ T) (B : T₁ → LieSpace hG) :
    S.fluctOnBonds n hn T (extendFluct hG h B) = S.fluctOnBonds n hn T₁ B := by
  rw [fluctOnBonds_eq_extend, fluctOnBonds_eq_extend]
  exact ((injective_bondInclusion h).extend_comp
    ((S.unitBond n hn).symm.injective.comp Subtype.val_injective) B 0).symm

variable (S n hn hG) in
/-- **The sum `A^in + A^out` of an inner and an outer function**, for a region `Ω` and a union `Λ`:
`Ain` on `𝖡^in = 𝖻^*(Λ)` and `Aout` on `𝖡^out = 𝖻^*(Ω) \ 𝖻^*(Λ)`, each extended by zero to
`𝖻^*(Ω)`. With `Aout` the outer variable `A'^out`, it is the split `A' = A^in + A'^out` of the
variable of `lem:step-term` (Core, "The change of variables"), at which `𝟏_Λ`, the factors `χ`
and `χ'^{loc}` are read; with `Aout` the restriction of `Ψ_{n+1}(A')` to `𝖡^out`, it is the split
`A = A^in + A^out` of the field of `def:step-operation`, with the outer field `A^out`. -/
def innerOuterFluct (Ω Λ : Finset (Site S.size)) (Ain : S.unitStarBondsIn n hn Ω Λ → LieSpace hG)
    (Aout : S.unitStarBondsOut n hn Ω Λ → LieSpace hG) : S.unitStarBonds n hn Ω → LieSpace hG :=
  extendFluct hG (S.unitStarBondsIn_subset n hn Ω Λ) Ain +
    extendFluct hG (S.unitStarBondsOut_subset n hn Ω Λ) Aout

variable {Ω Λ : Finset (Site S.size)} (Ain : S.unitStarBondsIn n hn Ω Λ → LieSpace hG)
  (Aout : S.unitStarBondsOut n hn Ω Λ → LieSpace hG)

/-- **At an outer bond the fluctuation is the outer variable**: off the bonds with both ends in
`Λ`, `A^in + A^out` read on the bonds of `T^{(n)}` is `A^out` read there. -/
theorem fluctOnBonds_innerOuterFluct_of_notMem {b : Fin 4 × Site (S.cellNum n)}
    (hb : b ∉ S.bondsWithin n (by omega) Λ) :
    S.fluctOnBonds n hn _ (S.innerOuterFluct n hn hG Ω Λ Ain Aout) b =
      S.fluctOnBonds n hn _ Aout b := by
  rw [innerOuterFluct, fluctOnBonds_add, Pi.add_apply, fluctOnBonds_extendFluct,
    fluctOnBonds_extendFluct, fluctOnBonds_of_notMem _ fun h ↦ hb (mem_unitStarBondsIn.1 h).2,
    zero_add]

/-- **At an outer bond the magnitude of the fluctuation is that of the outer variable.** -/
theorem fluctMagnitude_innerOuterFluct_of_notMem (g : ℝ) {b : Fin 4 × Site (S.cellNum n)}
    (hb : b ∉ S.bondsWithin n (by omega) Λ) :
    fluctMagnitude g (S.fluctOnBonds n hn _ (S.innerOuterFluct n hn hG Ω Λ Ain Aout)) b =
      fluctMagnitude g (S.fluctOnBonds n hn _ Aout) b := by
  unfold fluctMagnitude
  rw [fluctOnBonds_innerOuterFluct_of_notMem Ain Aout hb]

/-- **The outer variable vanishes at the inner bonds.** -/
theorem fluctOnBonds_unitStarBondsOut_of_mem {b : Fin 4 × Site (S.cellNum n)}
    (hb : S.unitBond n hn b ∈ S.unitStarBondsIn n hn Ω Λ) : S.fluctOnBonds n hn _ Aout b = 0 :=
  fluctOnBonds_of_notMem _
    (disjoint_left.1 (S.disjoint_unitStarBondsIn_unitStarBondsOut n hn Ω Λ) hb)

/-- **The magnitudes of the outer variable are at most those of the fluctuation.** -/
theorem fluctMagnitude_outer_le_innerOuterFluct (g : ℝ) :
    fluctMagnitude g (S.fluctOnBonds n hn _ Aout) ≤
      fluctMagnitude g (S.fluctOnBonds n hn _ (S.innerOuterFluct n hn hG Ω Λ Ain Aout)) := by
  intro b
  unfold fluctMagnitude
  by_cases hb : S.unitBond n hn b ∈ S.unitStarBondsOut n hn Ω Λ
  · rw [fluctOnBonds_innerOuterFluct_of_notMem Ain Aout (mem_unitStarBondsOut.1 hb).2]
  · simp [fluctOnBonds_of_notMem _ hb]

/-- **The magnitudes of the outer variable differ from those of the fluctuation only at inner
bonds**: bonds of `𝖻^*(Ω)` with both ends in `Λ`. -/
theorem unitBond_mem_unitStarBondsIn_of_fluctMagnitude_ne {g : ℝ}
    {b : Fin 4 × Site (S.cellNum n)}
    (h : fluctMagnitude g (S.fluctOnBonds n hn _ Aout) b ≠
      fluctMagnitude g (S.fluctOnBonds n hn _ (S.innerOuterFluct n hn hG Ω Λ Ain Aout)) b) :
    S.unitBond n hn b ∈ S.unitStarBondsIn n hn Ω Λ := by
  rw [mem_unitStarBondsIn]
  by_contra hb
  refine h ?_
  unfold fluctMagnitude
  by_cases hΛ : b ∈ S.bondsWithin n (by omega) Λ
  · have hT : S.unitBond n hn b ∉ S.unitStarBonds n hn Ω := fun hT ↦
      hb ⟨mem_unitStarBonds.1 hT, hΛ⟩
    rw [fluctOnBonds_of_notMem _ hT,
      fluctOnBonds_of_notMem _ fun hO ↦ hT (S.unitStarBondsOut_subset n hn Ω Λ hO)]
  · rw [fluctOnBonds_innerOuterFluct_of_notMem Ain Aout hΛ]

end Scales

/-! ### The factors as functions of the outer variable -/

namespace CubeSystem

variable {C : CubeSystem} {n : ℕ} {hk : n < C.k} {Ω Λ : Finset (C.r (n + 1) hk).Idx}
  {R : Finset (C.s (n + 1) hk).Idx} {G : GaugeGroup N} {hG : G.LieInput}
  (Ain : C.unitStarBondsIn n hk ((C.r (n + 1) hk).unionSites Ω) ((C.r (n + 1) hk).unionSites Λ) →
    LieSpace hG)
  (Aout : C.unitStarBondsOut n hk ((C.r (n + 1) hk).unionSites Ω)
    ((C.r (n + 1) hk).unionSites Λ) → LieSpace hG) (g : ℝ) (t : ℝ≥0∞)

/-- **The remark after `def:step-operation`**: for a union `Λ` in the start of the cascade and a
threshold `t`, `χ_t(Ω^{∼-1}_{n+1} \ 𝖱)` at the fluctuation `A^in + A^out` is
`χ_t((Ω^{∼-1}_{n+1} \ 𝖱) \ Λ)` at the outer variable times `χ_t(Λ)` at the fluctuation: the
factors of the cubes outside `Λ` may be read at the outer bonds only. The Core's threshold is
`t = ϑ_n`. -/
theorem fluctPassProduct_innerOuterFluct_eq_mul (hΛ : Λ ⊆ C.cascadeStart hk Ω R) :
    fluctPassProduct hk t
        (fluctMagnitude g (C.fluctOnBonds n hk _ (C.innerOuterFluct n hk hG _ _ Ain Aout)))
        (C.innerCubes hk Ω \ R) =
      fluctPassProduct hk t (fluctMagnitude g (C.fluctOnBonds n hk _ Aout))
          ((C.innerCubes hk Ω \ R) \ CubeGrid.refine (C.s (n + 1) hk) (C.r (n + 1) hk) Λ) *
        fluctPassProduct hk t
          (fluctMagnitude g (C.fluctOnBonds n hk _ (C.innerOuterFluct n hk hG _ _ Ain Aout)))
          (refine (C.s (n + 1) hk) (C.r (n + 1) hk) Λ) :=
  fluctPassProduct_eq_sdiff_mul_of_le (refine_subset_innerCubes_sdiff hΛ)
    (Scales.fluctMagnitude_outer_le_innerOuterFluct Ain Aout g) fun _ hb ↦
      have h := Scales.mem_unitStarBondsIn.1
        (Scales.unitBond_mem_unitStarBondsIn_of_fluctMagnitude_ne Ain Aout hb)
      exists_mem_refine_mem_deviationBonds h.1 h.2

/-- **`𝟏_Λ` is a function of the outer variable** (Core, the remark after `def:step-operation`, by
`lem:region-cascade`(iii)). -/
theorem regionIndicator_innerOuterFluct :
    C.regionIndicator hk Ω R t Λ
        (fluctMagnitude g (C.fluctOnBonds n hk _ (C.innerOuterFluct n hk hG _ _ Ain Aout))) =
      C.regionIndicator hk Ω R t Λ (fluctMagnitude g (C.fluctOnBonds n hk _ Aout)) := by
  unfold regionIndicator
  exact if_congr (cascadeRegion_failingBonds_eq_iff_of_eqOn fun b _ hb ↦
    Scales.fluctMagnitude_innerOuterFluct_of_notMem Ain Aout g hb) rfl rfl

/-- **`χ^{(n)c}_t(𝖱)` is a function of the outer variable**, for a union `Λ` in the start of the
cascade: the tests of the cubes of `𝖱` read no inner bond, since `Λ` touches no cube of `𝖱'`. -/
theorem fluctFailProduct_innerOuterFluct (hΛ : Λ ⊆ C.cascadeStart hk Ω R) :
    fluctFailProduct hk t
        (fluctMagnitude g (C.fluctOnBonds n hk _ (C.innerOuterFluct n hk hG _ _ Ain Aout))) R =
      fluctFailProduct hk t (fluctMagnitude g (C.fluctOnBonds n hk _ Aout)) R :=
  fluctFailProduct_congr fun c hc b hb ↦ by
    rw [Scales.fluctMagnitude_innerOuterFluct_of_notMem Ain Aout g
      (notMem_bondsWithin_of_mem_deviationBonds
        (disjoint_cascadeStart_enlarge_meet.symm.mono (enlarge_mono (singleton_subset_iff.2
          (cover_subset_meet _ (mem_cover.2 ⟨c, hc, rfl⟩)))) hΛ) hb)]

end CubeSystem

namespace Label.StepChoice

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {hk : n < C.k} (σ : ℓ.StepChoice hk)
  {Λ : Finset (C.r (n + 1) hk).Idx} {G : GaugeGroup N} {hG : G.LieInput}

/-- **`χ'^{loc}_n(S_{n+1})` is a function of the outer variable** (Core, `def:step-operation`, the
proof of `lem:step-term`: "`χ'^{loc}_n(S_{n+1})` … are functions of the outer variable"), for a
union `Λ` in the start of the cascade: the local tests of `def:boundary-field`(v) of the cubes of
`S_{n+1}` read the field on `S_{n+1}^{∼2}`, which shares no site with `Λ`. -/
theorem localDeviationProduct_innerOuterFluct (hΛ : Λ ⊆ C.cascadeStart hk σ.region σ.R)
    (Ain : C.unitStarBondsIn n hk ((C.r (n + 1) hk).unionSites σ.region)
      ((C.r (n + 1) hk).unionSites Λ) → LieSpace hG)
    (Aout : C.unitStarBondsOut n hk ((C.r (n + 1) hk).unionSites σ.region)
      ((C.r (n + 1) hk).unionSites Λ) → LieSpace hG)
    (κ : ℝ) (ϑ : ℝ≥0∞) (g : ℝ) (VY : GField G (C.cellNum n))
    (Vref : (C.s (n + 1) hk).Idx → GField G (C.cellNum n)) :
    localDeviationProduct hk κ ϑ g
        (C.fluctOnBonds n hk _ (C.innerOuterFluct n hk hG _ _ Ain Aout)) VY Vref
        ((C.s (n + 1) hk).inner σ.newS) =
      localDeviationProduct hk κ ϑ g (C.fluctOnBonds n hk _ Aout) VY Vref
        ((C.s (n + 1) hk).inner σ.newS) :=
  localDeviationProduct_congr fun c hc _ hb ↦ Scales.fluctOnBonds_innerOuterFluct_of_notMem Ain
    Aout (CubeSystem.notMem_bondsWithin_of_mem_deviationBonds
      ((σ.disjoint_enlarge_cover_inner_newS hΛ).mono_left
        (enlarge_mono (singleton_subset_iff.2 (mem_cover.2 ⟨c, hc, rfl⟩)))) hb)

end Label.StepChoice

/-! ### `Ψ_{n+1}` and the inner variable -/

section BoundaryChange

variable {G : GaugeGroup N} {hG : G.LieInput} {β : Type*} {g ϑ : ℝ} {Sb Tb : Set β}
  {H : β → LieSpace hG}

/-- **`Ψ_{n+1}` commutes with the translations by the fields which vanish on `𝖲`**: it acts on the
variable of each bond separately, as the identity off `𝖲`. -/
theorem boundaryChange_add_of_forall_mem_eq_zero {v : β → LieSpace hG} (hv : ∀ b ∈ Sb, v b = 0)
    (A : β → LieSpace hG) :
    boundaryChange g ϑ Sb Tb H (A + v) = boundaryChange g ϑ Sb Tb H A + v := by
  funext b
  by_cases hb : b ∈ Sb
  · simp only [boundaryChange_apply, Pi.add_apply, hv b hb, add_zero]
  · rw [Pi.add_apply, boundaryChange_apply_of_notMem hb, boundaryChange_apply_of_notMem hb,
      Pi.add_apply]

end BoundaryChange

namespace HistoryTests

variable {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} (H : HistoryTests C G)
  (P : BoundaryParams C G) {n : ℕ} {ℓ : Label C n} {hk : n < C.k} (σ : ℓ.StepChoice hk)
  (hLR : 27 < 8 * C.L * C.R (n + 1)) (W : Finset (Site C.size)) (V : Data G C.toScales)
  (Vn : GField G (C.cellNum n)) (g : ℝ) {Λ : Finset (C.r (n + 1) hk).Idx}

/-- **`Ψ_{n+1}` commutes with the translations by the inner fields** (Core, `def:step-operation`:
`Ψ_{n+1}` acts on the outer variable): for a union `Λ` in the start of the cascade and a field `v`
on `𝖡^in = 𝖻^*(Λ)`, extended by zero, `Ψ_{n+1}(A' + v) = Ψ_{n+1}(A') + v`, since `𝖲 ⊆ 𝖡^out`. -/
theorem stepChange_add_extendFluct (hΛ : Λ ⊆ C.cascadeStart hk σ.region σ.R)
    (A' : ℓ.stepUnitBonds σ → LieSpace P.hG)
    (v : C.unitStarBondsIn n hk ((C.r (n + 1) hk).unionSites σ.region)
      ((C.r (n + 1) hk).unionSites Λ) → LieSpace P.hG) :
    H.stepChange P ℓ σ hLR W V Vn g
        (A' + extendFluct P.hG (T := ℓ.stepUnitBonds σ) (C.unitStarBondsIn_subset n hk _ _) v) =
      H.stepChange P ℓ σ hLR W V Vn g A' +
        extendFluct P.hG (T := ℓ.stepUnitBonds σ) (C.unitStarBondsIn_subset n hk _ _) v := by
  refine boundaryChange_add_of_forall_mem_eq_zero (fun u hu ↦ ?_) A'
  have hout := Label.unitBond_mem_unitStarBondsOut_of_mem_stepBoundaryBonds σ hLR hΛ hu
  rw [Scales.unitBond_bondOfUnitBond] at hout
  exact extendFluct_apply_of_notMem _ _ fun hin ↦
    disjoint_left.1 (C.disjoint_unitStarBondsIn_unitStarBondsOut n hk _ _) hin hout

/-- **The derivative of `Ψ_{n+1}` is invariant under the translations by the inner fields**, so
that the Jacobian `|det DΨ_{n+1}(A')|` is a function of the outer variable (Core, the proof of
`lem:step-term`, "The change of variables"); no differentiability is needed
(`fderiv_add_eq_of_forall_add`). -/
theorem fderiv_stepChange_add_extendFluct (hΛ : Λ ⊆ C.cascadeStart hk σ.region σ.R)
    (A' : ℓ.stepUnitBonds σ → LieSpace P.hG)
    (v : C.unitStarBondsIn n hk ((C.r (n + 1) hk).unionSites σ.region)
      ((C.r (n + 1) hk).unionSites Λ) → LieSpace P.hG) :
    fderiv ℝ (H.stepChange P ℓ σ hLR W V Vn g)
        (A' + extendFluct P.hG (T := ℓ.stepUnitBonds σ) (C.unitStarBondsIn_subset n hk _ _) v) =
      fderiv ℝ (H.stepChange P ℓ σ hLR W V Vn g) A' :=
  fderiv_add_eq_of_forall_add (fun A ↦ H.stepChange_add_extendFluct P σ hLR W V Vn g hΛ A v) A'

variable (Ain : C.unitStarBondsIn n hk ((C.r (n + 1) hk).unionSites σ.region)
    ((C.r (n + 1) hk).unionSites Λ) → LieSpace P.hG)
  (Aout : C.unitStarBondsOut n hk ((C.r (n + 1) hk).unionSites σ.region)
    ((C.r (n + 1) hk).unionSites Λ) → LieSpace P.hG)

/-- **`Ψ_{n+1}` at `A' = A^in + A'^out` is `Ψ_{n+1}(A'^out) + A^in`**, for a union `Λ` in the start
of the cascade (Core, the proof of `lem:step-term`, "The change of variables"). -/
theorem stepChange_innerOuterFluct (hΛ : Λ ⊆ C.cascadeStart hk σ.region σ.R) :
    H.stepChange P ℓ σ hLR W V Vn g (C.innerOuterFluct n hk P.hG _ _ Ain Aout) =
      H.stepChange P ℓ σ hLR W V Vn g
          (extendFluct P.hG (T := ℓ.stepUnitBonds σ) (C.unitStarBondsOut_subset n hk _ _) Aout) +
        extendFluct P.hG (T := ℓ.stepUnitBonds σ) (C.unitStarBondsIn_subset n hk _ _) Ain :=
  (congrArg (H.stepChange P ℓ σ hLR W V Vn g) (add_comm _ _)).trans
    (H.stepChange_add_extendFluct P σ hLR W V Vn g hΛ _ Ain)

/-- **The derivative of `Ψ_{n+1}` at `A' = A^in + A'^out` is its derivative at `A'^out`**, for a
union `Λ` in the start of the cascade: the Jacobian `|det DΨ_{n+1}(A')|` is a function of the outer
variable (Core, the proof of `lem:step-term`, "The change of variables"). -/
theorem fderiv_stepChange_innerOuterFluct (hΛ : Λ ⊆ C.cascadeStart hk σ.region σ.R) :
    fderiv ℝ (H.stepChange P ℓ σ hLR W V Vn g) (C.innerOuterFluct n hk P.hG _ _ Ain Aout) =
      fderiv ℝ (H.stepChange P ℓ σ hLR W V Vn g)
        (extendFluct P.hG (T := ℓ.stepUnitBonds σ) (C.unitStarBondsOut_subset n hk _ _) Aout) :=
  (congrArg (fderiv ℝ (H.stepChange P ℓ σ hLR W V Vn g)) (add_comm _ _)).trans
    (H.fderiv_stepChange_add_extendFluct P σ hLR W V Vn g hΛ _ Ain)

end HistoryTests

end WilsonLoop

end CoreLean
