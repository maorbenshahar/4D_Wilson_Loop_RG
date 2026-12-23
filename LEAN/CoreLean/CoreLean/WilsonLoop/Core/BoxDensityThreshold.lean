import CoreLean.WilsonLoop.Core.BoxDensityBound

/-!
# The couplings at which the densities of the boxes are bounded — `prop:box-denominator`

By `prop:box-denominator` of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`) the density
`w^r_X/𝒩^r_X` of the law of a box is bounded for couplings below a number `γ₀`, which depends on the
constants of the system, on the block size `M` and on `M₀`, and not on the system, its order or the
term.  This file names that property of a number `γ₀`, so that it can be a clause on the numbers of
a run, and derives it from the proposition.

The constants of an admissible system contain the bound `γ` of the couplings, which is chosen after
`γ₀`.  Since `γ` enters `def:admissible` only as a bound of the couplings, a number `γ₀` for some
`γ` serves for every smaller one.

## Main definitions

* `AdmissibleConstants.withGamma`: the constants with another bound `γ` of the couplings.
* `MinimiserConstants.IsBoxDensityThreshold`: below `γ₀` the densities of the boxes of an operation
  have a common bound.

## Main statements

* `exists_isBoxDensityThreshold`: there is such a number, a corollary of `box_denominator`.
* `MinimiserConstants.IsBoxDensityThreshold.withGamma`: it serves for every smaller `γ`.

## References

* Core, `prop:box-denominator`, `lem:r-term`, `eq:box-density`, `def:admissible`.
-/

open Finset

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N]

/-- **The constants of an admissible system with another bound `γ` of the couplings** (Core,
`def:admissible`). -/
@[simps]
def AdmissibleConstants.withGamma (a : AdmissibleConstants) (γ : ℝ) (hγ : 0 < γ) :
    AdmissibleConstants :=
  { a with
    γ := γ
    γ_pos := hγ }

/-- The number `γ` enters Core `def:admissible` only as a bound of the reference couplings: a system
which is admissible for some `γ` is admissible for every other bound of its couplings. -/
theorem ParameterSystem.IsAdmissible.withGamma {a : AdmissibleConstants} {P : ParameterSystem}
    {ĝ : ℕ → ℝ} (h : P.IsAdmissible a ĝ) {γ : ℝ} (hγ : 0 < γ) (hle : ĝ P.k ≤ γ) :
    P.IsAdmissible (a.withGamma γ hγ) ĝ :=
  { h with ref_k_le_gamma := hle }

variable {r : ℝ} {L : ℕ}

/-- **Below the coupling `γ₀` the densities of the boxes of an operation are bounded** (Core,
`prop:box-denominator`, `lem:r-term`, `eq:box-density`), at the block size `M`, the number `M₀` of
the cut-off functions of the boxes and the smallness `s` of the box measures: in the setting of the
proposition (`Label.DenominatorNumbers`), for every system with the constants `a` whose reference
couplings are at most `γ₀`, every label, every isometry of every box and every set `𝒳` of small and
old components, the densities of their boxes have a common bound (`Label.HasBoxDensityBound`).  The
bound may depend on the system, on the label and on `𝒳`; the number `γ₀` does not. -/
def MinimiserConstants.IsBoxDensityThreshold (K : MinimiserConstants G r L) (hr : G.IsLogRadius r)
    (hG : G.LieInput) (eMc : ℕ) (a : AdmissibleConstants) (M : ℕ) (M₀ s γ₀ : ℝ) : Prop :=
  ∀ (S : ParameterSystem) (ĝ : ℕ → ℝ) (𝔫 : StageNumbers S.toCubeSystem G) (n : ℕ)
    (ℓ : Label S.toCubeSystem n) (P : ROperationParams)
    (R : Finset (S.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4))
    (𝒳 : Finset (Finset (S.pi n ℓ.ord_le).Idx)), S.M = M → P.M₀ = M₀ →
    Label.DenominatorNumbers K hr hG eMc a γ₀ S ĝ 𝔫 n →
    (∀ X ∈ 𝒳, ℓ.IsSmallOld P.toOperationParams X) → ∃ k, ℓ.HasBoxDensityBound P 𝔫 R s 𝒳 k

/-- **The number `γ₀` serves for every smaller bound `γ` of the couplings**, although the regime of
the proposition names `γ` among the constants on which `γ₀` depends: the systems for a smaller `γ`
are systems for the larger one (`ParameterSystem.IsAdmissible.withGamma`). -/
theorem MinimiserConstants.IsBoxDensityThreshold.withGamma {K : MinimiserConstants G r L}
    {hr : G.IsLogRadius r} {hG : G.LieInput} {eMc : ℕ} {a : AdmissibleConstants} {M : ℕ}
    {M₀ s γ₀ : ℝ} (h : K.IsBoxDensityThreshold hr hG eMc a M M₀ s γ₀) {γ : ℝ} (hγ : 0 < γ)
    (hle : γ ≤ a.γ) : K.IsBoxDensityThreshold hr hG eMc (a.withGamma γ hγ) M M₀ s γ₀ :=
  fun S ĝ 𝔫 n ℓ P R 𝒳 hM hM₀ hn h𝒳 ↦ h S ĝ 𝔫 n ℓ P R 𝒳 hM hM₀
    { hn with
      isAdmissible := hn.isAdmissible.withGamma a.γ_pos
        (hn.isAdmissible.ref_k_le_gamma.trans hle) } h𝒳

/-- **The densities of the boxes of an operation have a common bound at small couplings** (Core,
`prop:box-denominator`, `lem:r-term`, `eq:box-density`; a corollary of `box_denominator`), with the
smallness `s = c₉ M^{-10}`, at given numbers `c₉`, `B₈` of `prop:free-data` at which the critical
small fields form a closed set: the largest of the numbers of `exists_boxDensity_le` for the small
and old components in `𝒳`.  The numbers `Mmin`, `ρmin`, `γ₀` are those of the regime of the
proposition (`MinimiserConstants.HoldsInDenominatorRegime`). -/
theorem exists_isBoxDensityThreshold [ConnectedSpace G.carrier] (hr : G.IsLogRadius r)
    (hG : G.LieInput) (K : MinimiserConstants G r L) (hK : K.IsMinimalOrbit hr hG) (eMc : ℕ)
    (hMc : K.R₂ * K.M₁ ≤ L ^ eMc) {c₉ B₈ : ℝ} (hc : K.IsFreeDataConstants hr hG eMc c₉ B₈)
    (hcrit : K.IsCriticalClosedConstants hr hG eMc c₉) :
    ∃ (Mmin : ℕ) (ρmin : ℕ → ℝ), ∀ M ≥ Mmin, ∀ M₀ > (0 : ℝ), ∀ a : AdmissibleConstants,
      0 < a.p₀ ∨ a.p₀ = 0 ∧ ρmin M ≤ M₀ * a.A₀ → ∃ γ₀ > (0 : ℝ),
        K.IsBoxDensityThreshold hr hG eMc a M M₀ (c₉ * (M : ℝ)⁻¹ ^ 10) γ₀ := by
  obtain ⟨Cd, Mmin, ρmin, h⟩ := exists_boxDensity_le hr hG K hK eMc hMc hc hcrit
  refine ⟨Mmin, ρmin, fun M hM M₀ hM₀ a ha ↦ ?_⟩
  obtain ⟨γ₀, hγ₀, h⟩ := h M hM M₀ hM₀ a ha
  refine ⟨γ₀, hγ₀, fun S ĝ 𝔫 n ℓ P R 𝒳 hSM hP h𝔫 h𝒳 ↦ ?_⟩
  obtain ⟨k, hk⟩ := (𝒳.image fun X ↦
    ℓ.boxDensityBound P X 𝔫 (R X) hG (Cd * (S.M : ℝ) ^ 5)).exists_le
  subst hSM
  exact ⟨k, fun X hX V hV ↦ (h S ĝ 𝔫 n ℓ P X V rfl hP
    { toDenominatorNumbers := h𝔫, toIsBoxTested := hV, isSmallOld := h𝒳 X hX } (R X)).trans
      (hk _ (mem_image_of_mem _ hX))⟩

end WilsonLoop

end CoreLean
