import CoreLean.WilsonLoop.Core.StepWalksUpstream
import CoreLean.WilsonLoop.Core.WalkFamilyIntegral
import CoreLean.WilsonLoop.Core.BlockSeminormKinds

/-!
# Integrals of the families of the resolvents of a step

The families of `lem:square-root-walks` and `lem:logarithm-walks` (Core,
`Continuum Limit Drafts/BALABAN_CORE.tex`) are integrals, over the parameter `x`, of weighted
families of the resolvents `(x + Γ_S(𝐔, 𝐉))^{-1}`: `Γ^{-1/2} = π^{-1}∫_0^∞ x^{-1/2}(x + Γ)^{-1} dx`
and `log(Γ/γ_r) = -∫_0^{γ_r}(x + Γ)^{-1} dx - ∫_{γ_r}^∞((x + Γ)^{-1} - x^{-1}) dx`.  The Core
integrates on `[0, γ_r]` the family of `lem:unit-second-entry`(iii) (`IsResolventWalks`) and on
`[γ_r, ∞)` a family built by Neumann series, whose constants decrease like `x^{-1}`.

This file integrates a family of the resolvents on a set `s` of parameters, with constants `B(x)`
depending on `x` (`IsResolventWalksOn`, `Core/StepWalks.lean`), against a weight
(`IsResolventWalksOn.isDataFamilyOn_integral`, `IsResolventWalksOn.isExpansion_integral`), by the
general integrals of families of walk terms (`ParamWalkTermFamily.integral`).

## Main statements

* `IsDataFamilyOn.integral`: the integral of families on the data on `S` is one, with the
  integrated constant.
* `IsResolventWalksOn.isDataFamilyOn_integral`, `IsResolventWalksOn.isPairFunction_integral`,
  `IsResolventWalksOn.isExpansion_integral`: the integral of a weighted family of the resolvents is
  a family on the data on `S`, with `lem:second-entry`(i), and an expansion of the integral of the
  weighted resolvents.

## References

* Core, `lem:unit-second-entry`(iii), `lem:square-root-walks`, `lem:logarithm-walks`.
-/

open scoped Matrix.Norms.L2Operator
open MeasureTheory Set

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal WalkFamilies RetainedUnit
  MultiscaleAverages ContinuousLinearMap

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) {S : SeqDom} {n mw : ℕ}
  {hmw : mw ≤ S.mM} {hC : RetainedBaseCells (oldSeq S n) mw}
  {hM : 12 ≤ (retainedBaseReblock (oldSeq S n) mw hmw hC).L ^
    (retainedBaseReblock (oldSeq S n) mw hmw hC).mM}
  {hR : 12 * (retainedBaseReblock (oldSeq S n) mw hmw hC).L ≤
    (retainedBaseReblock (oldSeq S n) mw hmw hC).R}
  {hD : GridDirichlet (retainedBaseReblock (oldSeq S n) mw hmw hC) hM hR Set.univ} {RW : ℕ}
  {Sb : Set (Fin 4 × Site (nn (hS S) S.mT S.k n))}
  {𝔔 : DomFamily (S := retainedBaseReblock (oldSeq S n) mw hmw hC) (hM := hM) (hR := hR)
    (N := N)} {aw rM : ℝ}

/-! ### Integrals of the families on the data on `S` -/

omit [NeZero N] in
/-- **The data with values in `𝔤^c` form a closed set**: a subspace of a finite-dimensional
space. -/
theorem isClosed_lieCData (T : SeqDom) :
    IsClosed (lieCData hG T : Set (LBond T → Matrix (Fin N) (Fin N) ℂ)) :=
  have := IsBoundedSMul.continuousSMul (α := ℂ) (β := LBond T → Matrix (Fin N) (Fin N) ℂ)
  Submodule.isClosed_of_finiteDimensional _

section Integral

variable {s : Set ℝ} {B : ℝ → ℝ} {δ : ℝ} {F : DataParamFamily hD RW N}

/-- **The integral of families on the data on `S` is a family on the data on `S`** (Core, the proof
of `lem:square-root-walks`, "The integral"): if the family at each `x` of a measurable set `s` is a
family on the data on `S` with the constants `(B(x), 0, δ)`, with `B` integrable on `s`, `δ ≥ 0`
and terms continuous on `s`, its integral over `s` is one with the constants `(∫_s B, 0, δ)`. -/
theorem IsDataFamilyOn.integral (hs : MeasurableSet s)
    (hF : ∀ x ∈ s, IsDataFamilyOn hG Sb 𝔔 (B x) δ (F.eval x)) (hB : IntegrableOn B s)
    (hcont : ∀ ι Φ, ContinuousOn (fun x ↦ F.term x ι Φ) s) (hδ : 0 ≤ δ)
    (h𝔔 : IsLocalDomains G 𝔔) :
    IsDataFamilyOn hG Sb 𝔔 (∫ x in s, B x) δ (F.integral (volume.restrict s)) where
  isFamily := F.isFamily_integral hs (fun x hx ↦ (hF x hx).isFamily) hB hcont hδ h𝔔
    (dataKind_isBlockSeminorm _).toIsBlockNorm dataKind_isLocallyUniform
    (dataKind_isBlockSeminorm _) dataKind_isLocallyUniform dataKind_isLinearAction
  mapsToOn := F.mapsToOn_integral hs (isClosed_lieCData hG _)
    (fun x hx ↦ (hF x hx).mapsToOn) fun _ Φ hadm ↦ F.integrableOn_term hs
      (fun x hx ↦ (hF x hx).isFamily) hB hcont hδ (dataKind_isBlockSeminorm _).toIsBlockNorm
      (dataKind_isBlockSeminorm _).toIsBlockNorm hadm
      (dataKind_isLocallyUniform.exists_le_mul_norm Φ.U)
  isCompressedBy := F.isCompressedBy_integral hs fun x hx ↦ (hF x hx).isCompressedBy

omit [NeZero N] in
/-- **The union of two families on the data on `S` is one**, with the sum of the constants
(`WalkTermFamily.IsFamily.union`). -/
theorem IsDataFamilyOn.union {B B' δ : ℝ} {F F' : DataFamily hD RW N}
    (h : IsDataFamilyOn hG Sb 𝔔 B δ F) (h' : IsDataFamilyOn hG Sb 𝔔 B' δ F') :
    IsDataFamilyOn hG Sb 𝔔 (B + B') δ (F.union F') where
  isFamily := h.isFamily.union h'.isFamily
  mapsToOn := h.mapsToOn.union h'.mapsToOn
  isCompressedBy := h.isCompressedBy.union h'.isCompressedBy

namespace IsResolventWalksOn

variable {w : ℝ → ℂ}

/-- **The weighted family of the resolvents is a family on the data on `S`** at each `x ∈ s`, with
the constants `(|w(x)|B(x), 0, δ)`. -/
theorem isDataFamilyOn_smul (h : IsResolventWalksOn hG Sb 𝔔 aw rM s B δ F) {x : ℝ} (hx : x ∈ s) :
    IsDataFamilyOn hG Sb 𝔔 (‖w x‖ * B x) δ ((F.smul w).eval x) where
  isFamily := (h.isDataFamilyOn x hx).isFamily.smul (dataKind_isBlockSeminorm _).toIsBlockNorm
    dataKind_isLinearAction (w x)
  mapsToOn := (h.isDataFamilyOn x hx).mapsToOn.smul (w x)
  isCompressedBy := (h.isDataFamilyOn x hx).isCompressedBy.smul (w x)

/-- **The integral of a weighted family of the resolvents is a family on the data on `S`** (Core,
the proof of `lem:square-root-walks`, "The integral"), with the constants `(∫_s |w|B, 0, δ)`, for a
weight `w` continuous on a measurable set `s` with `|w|B` integrable on `s`. -/
theorem isDataFamilyOn_integral (h : IsResolventWalksOn hG Sb 𝔔 aw rM s B δ F)
    (hs : MeasurableSet s) (hw : ContinuousOn w s) (hB : IntegrableOn (fun x ↦ ‖w x‖ * B x) s)
    (hδ : 0 ≤ δ) (h𝔔 : IsLocalDomains G 𝔔) :
    IsDataFamilyOn hG Sb 𝔔 (∫ x in s, ‖w x‖ * B x) δ ((F.smul w).integral (volume.restrict s)) :=
  by
  have h1 := ParamWalkTermFamily.continuousOn_smul_term hw h.continuousOn
  have h2 : ∀ x ∈ s, IsDataFamilyOn hG Sb 𝔔 (‖w x‖ * B x) δ ((F.smul w).eval x) :=
    fun _ hx ↦ h.isDataFamilyOn_smul hG hx
  exact IsDataFamilyOn.integral hG hs h2 hB h1 hδ h𝔔

/-- **The integral of a weighted family of the resolvents depends on the second entry only**
(`lem:second-entry`(i)). -/
theorem isPairFunction_integral (h : IsResolventWalksOn hG Sb 𝔔 aw rM s B δ F)
    (hs : MeasurableSet s) :
    ((F.smul w).integral (volume.restrict s)).IsPairFunction 𝔔 :=
  ParamWalkTermFamily.isPairFunction_integral hs fun x hx ↦
    (h.isPairFunction x hx).smul (w x)

/-- **The integral of a weighted family of the resolvents is an expansion of the integral of the
weighted resolvents** (Core, the proof of `lem:square-root-walks`: "summation and integration may
be exchanged"): at every quadruple admissible for `𝔔` whose configuration is as in `thm:walks`
and every coordinate setting of the step there, there are inverses `X(x)` of `x + Γ_S(𝐔, 𝐉)` on
the data on `S` with values in `𝔤^c` for `x ∈ s` such that `w X` is integrable on `s` and the
integral of the family is an expansion of `∫_s w(x)X(x) dx`.  The separation of the walk sequence
gives the convergence of the series of the norms of the terms. -/
theorem isExpansion_integral (h : IsResolventWalksOn hG Sb 𝔔 aw rM s B δ F)
    (hs : MeasurableSet s) (hw : ContinuousOn w s) (hB : IntegrableOn (fun x ↦ ‖w x‖ * B x) s)
    (hδ : 0 ≤ δ) (hsep : 27 * ((20 + 2 * RW) * (retainedBaseReblock (oldSeq S n) mw hmw hC).L) ≤
      (retainedBaseReblock (oldSeq S n) mw hmw hC).R)
    {Φ : Quad (retainedBaseReblock (oldSeq S n) mw hmw hC) N} (hΦ : IsWalkQuad G hD RW 𝔔 aw Φ)
    {σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n} (hσ : IsStepCoord S n rM Φ.U σ) :
    ∃ X : ℝ → _, (∀ x ∈ s, IsInverseOn (restrS S n Sb) (lieCData hG (oldSeq S n) : Set _)
      ((x : ℂ) • restrS S n Sb + GammaS hG S n Set.univ Φ.U Φ.J σ Sb) (X x)) ∧
      IntegrableOn (fun x ↦ w x • X x) s ∧
      ((F.smul w).integral (volume.restrict s)).IsExpansion Φ (∫ x in s, w x • X x) := by
  have hX : ∀ x, ∃ X, x ∈ s → IsInverseOn (restrS S n Sb) (lieCData hG (oldSeq S n) : Set _)
      ((x : ℂ) • restrS S n Sb + GammaS hG S n Set.univ Φ.U Φ.J σ Sb) X ∧
      (F.eval x).IsExpansion Φ X := fun x ↦ by
    by_cases hx : x ∈ s
    · obtain ⟨X, hX⟩ := h.isExpansion x hx Φ hΦ σ hσ
      exact ⟨X, fun _ ↦ hX⟩
    · exact ⟨0, fun h ↦ (hx h).elim⟩
  choose X hX using hX
  have h1 := ParamWalkTermFamily.continuousOn_smul_term hw h.continuousOn
  have h2 : ∀ x ∈ s, IsDataFamilyOn hG Sb 𝔔 (‖w x‖ * B x) δ ((F.smul w).eval x) :=
    fun _ hx ↦ h.isDataFamilyOn_smul hG hx
  have h3 : ∀ x ∈ s, ((F.smul w).eval x).IsExpansion Φ (w x • X x) :=
    fun x hx ↦ (hX x hx).2.smul (w x)
  obtain ⟨hint, hexp⟩ := ParamWalkTermFamily.isExpansion_integral hs
    (fun x hx ↦ (h2 x hx).isFamily) hB h1 hδ (dataKind_isBlockSeminorm _).toIsBlockNorm
    (dataKind_isBlockSeminorm _).toIsBlockNorm hsep
    (fun _ ↦ hΦ.admissible.mono (subset_univ _))
    (dataKind_isLocallyUniform.exists_le_mul_norm Φ.U) h3
  exact ⟨X, fun x hx ↦ (hX x hx).1, hint, hexp⟩

end IsResolventWalksOn

end Integral

end CoreLean.WilsonLoop
