module

public import CoreLean.WilsonLoop.Core.SupportBackgroundField

/-!
# The background field on the supports of a sequence — `thm:background-field` with `thm:support`

The Core (`Continuum Limit Drafts/BALABAN_CORE.tex`) states `thm:background-field` on a support
`W` of a sequence (`thm:support`): at a minimal configuration `U₀` on `W` of data `V₀` regular on
`W` with a constant `ε` (`C'_dε ≤ a^v_1`), given with a continuation off `W`
(`lem:support-continuation`), the function `B ↦ 𝓗(𝔟_B)` exists on the polydisc `‖B‖_∞ ≤ C_dε`, is
bounded by `B₆‖B‖`, and the transform `(e^{ia₀𝓗(𝔟_B)}U₀)^{w_B}` is the minimal configuration on
`W` for `e^{iB}V₀` (`eq:moved-minimiser`).  The identities of the chain
(`prop:chain-identities`(i), (ii)) are this statement read at the members of the chain.

This file states the conclusion at one base (`DomainSeq.IsSupportBackgroundBase`) and the theorem
for all the supports of all the sequences with fixed numbers (`HasSupportBackgroundField`, a named
`Prop`, as `MinimalOrbit` is for `thm:minimiser`), and proves that at such a base the moved
configuration of the chosen field at the rows of data `V` is minimal for `V`.

## Main definitions

* `CoreLean.WilsonLoop.DomainSeq.IsSupportBackgroundBase D hG W a^v_0 V₀ U₀ r B₆`: at the base
  `(V₀, U₀)` (`U₀` a field of the fine lattice, the continuation) on the support `W`, there is a
  Landau family on the polydisc of radius `r`, it is unique, and the moved configuration of every
  such family at the real rows of the polydisc is minimal on `W` in `𝔘_W(a^v_0)` for the moved data.
* `CoreLean.WilsonLoop.HasSupportBackgroundField hr hG L M_c eM₁ R₂ a^v_0 a^v_1 C_d C'_d B₆`:
  `thm:background-field`(ii), (iii) with `thm:support` with these numbers.

## Main statements

* `CoreLean.WilsonLoop.DomainSeq.IsSupportBackgroundBase.supportedMinimalField`: at such a base, for
  data `V` near `V₀` whose rows lie in the polydisc, the moved configuration of the chosen field
  (`supportBackgroundField`) at these rows is minimal on `W` for `V`, in the axial gauge of `U₀`.

## Implementation notes

* **The continuation.**  The Core forms the operators of `thm:background-field` on a support at a
  continuation of `U₀` to a neighbourhood of `W` with the bounds of `lem:base-setting`
  (`lem:support-continuation`); `HasSupportBackgroundField` asserts that some continuation of the
  minimal configuration is such a base, which is what the identities of the chain use (their
  assertions do not depend on the continuation: the moved configuration on `W` is minimal for the
  moved data whichever it is).
* **The supports** are those of `def:support` (`DomainSeq.Support`, with the numbers `M₁ = L^{eM₁}`
  and `R₂`), so that the collar of upstream's supported theorems is available.

## References

* Core, `thm:background-field`(ii), (iii), `eq:moved-minimiser`, `thm:support`,
  `lem:support-continuation`, `thm:critical`(ii), `prop:chain-identities`.
-/

@[expose] public section

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open RetainedVariational SequenceIndex PairConcrete RetainedGauge

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ}
  [NeZero R]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

namespace DomainSeq

variable (D : DomainSeq S e he R)

/-- **The background field at one base on a support** (Core, `thm:background-field`(ii), (iii) on
the support `W`, `thm:support`, `thm:critical`(ii)): at the data `V₀` and the field `U₀` of the
fine lattice (the base on `W` with its continuation), with the closed union of the cells of `W` as
the Dirichlet domain,

* there is a Landau family on the polydisc `‖B‖_∞ ≤ r` with the constant `B₆`;
* the Landau critical field with the bound `B₆‖B‖` is unique at the real rows of the polydisc;
* for every such family `φ` and every real row `B` of the polydisc, the transform of
  `e^{ia₀φ(B)}U₀` by the principal admissible transformation is minimal on `W` in the class
  `𝔘_W(a^v_0)` for the moved data `e^{iB}V₀`, and in the axial gauge of `U₀`
  (`eq:moved-minimiser`). -/
structure IsSupportBackgroundBase (hG : G.LieInput) (W : Finset (Site S.size)) (a₀v : ℝ)
    (V₀ : Data G S) (U₀ : GField G S.size) (r B₆ : ℝ) : Prop where
  /-- There is a Landau family on the polydisc. -/
  exists_isLandauFamilyOn : ∃ φ, IsLandauFamilyOn D.toSeqDom hG (S.toTorus W) (V₀.toLayer D)
    (U₀.toConfig.cast D.size_eq_N0) r B₆ φ
  /-- The uniqueness of `thm:critical`(ii) on the polydisc. -/
  isLandauUniqueOn : IsLandauUniqueOn D.toSeqDom hG (S.toTorus W) (V₀.toLayer D)
    (U₀.toConfig.cast D.size_eq_N0) r B₆
  /-- The moved configuration of a Landau family is minimal on `W` for the moved data. -/
  supportedMinimalField : ∀ φ, IsLandauFamilyOn D.toSeqDom hG (S.toTorus W) (V₀.toLayer D)
      (U₀.toConfig.cast D.size_eq_N0) r B₆ φ → ∀ B ∈ rowPolydisc G (LBond D.toSeqDom) r,
    SupportedMinimalField D.toSeqDom hG (Site.cast D.size_eq_N0 '' (W : Set (Site S.size))) a₀v
        (retainedBackgroundMovedData (V₀.toLayer D) B)
        (restrictSupport D.toSeqDom (Site.cast D.size_eq_N0 '' (W : Set (Site S.size)))
          (constraintChartMove D.toSeqDom (U₀.toConfig.cast D.size_eq_N0) (φ B))) ∧
      InAxialGauge D.toSeqDom .mean (U₀.toConfig.cast D.size_eq_N0)
        (constraintChartMove D.toSeqDom (U₀.toConfig.cast D.size_eq_N0) (φ B))

variable {D} {hG : G.LieInput} {W : Finset (Site S.size)} {a₀v : ℝ} {V₀ V : Data G S}
  {U₀ : GField G S.size} {r B₆ : ℝ}

/-- **At a base the chosen field is a Landau family.** -/
theorem IsSupportBackgroundBase.isLandauFamilyOn_supportBackgroundField
    (h : D.IsSupportBackgroundBase hG W a₀v V₀ U₀ r B₆) :
    IsLandauFamilyOn D.toSeqDom hG (S.toTorus W) (V₀.toLayer D) (U₀.toConfig.cast D.size_eq_N0) r
      B₆ (D.supportBackgroundField hG W V₀ U₀ r B₆) :=
  isLandauFamilyOn_backgroundFieldOn h.exists_isLandauFamilyOn

/-- **The moved configuration of the chosen field at the rows of data `V` is minimal for `V`**
(Core, `eq:moved-minimiser` on a support): at a base, if the rows `B = (1/i) log(V V₀⁻¹)` lie in the
real polydisc and `‖V(c)V₀(c)⁻¹ - 1‖ < 1` on the bonds of the layers (so that `e^{iB}V₀ = V`), the
transform of `e^{ia₀𝓗(𝔟_B)}U₀` by the principal admissible transformation is minimal on `W` for `V`
and in the axial gauge of `U₀`. -/
theorem IsSupportBackgroundBase.supportedMinimalField_dataRows
    (h : D.IsSupportBackgroundBase hG W a₀v V₀ U₀ r B₆)
    (hB : D.dataRows V V₀ ∈ rowPolydisc G (LBond D.toSeqDom) r)
    (hV : ∀ c, ‖((V.toLayer D c * (V₀.toLayer D c)⁻¹ : Matˣ) : Mat) - 1‖ < 1) :
    SupportedMinimalField D.toSeqDom hG (Site.cast D.size_eq_N0 '' (W : Set (Site S.size))) a₀v
        (V.toLayer D)
        (restrictSupport D.toSeqDom (Site.cast D.size_eq_N0 '' (W : Set (Site S.size)))
          (constraintChartMove D.toSeqDom (U₀.toConfig.cast D.size_eq_N0)
            (D.supportBackgroundField hG W V₀ U₀ r B₆ (D.dataRows V V₀)))) ∧
      InAxialGauge D.toSeqDom .mean (U₀.toConfig.cast D.size_eq_N0)
        (constraintChartMove D.toSeqDom (U₀.toConfig.cast D.size_eq_N0)
          (D.supportBackgroundField hG W V₀ U₀ r B₆ (D.dataRows V V₀))) := by
  have hm := h.supportedMinimalField _ h.isLandauFamilyOn_supportBackgroundField _ hB
  rwa [show retainedBackgroundMovedData (V₀.toLayer D) (D.dataRows V V₀) = V.toLayer D from
    funext fun c ↦ retainedBackgroundMovedData_dataRows (hV c)] at hm

end DomainSeq

/-- **The background field on the supports of the sequences** (Core, `thm:background-field`(ii),
(iii) with `thm:support`, `lem:support-continuation`, `thm:critical`(ii)), with the radius `r_G`
of the logarithm, the numbers `L`, `M_c`, the numbers `M₁ = L^{eM₁}`, `R₂` of the supports, the
classes `a^v_0`, `a^v_1`, and the constants `C_d`, `C'_d`, `B₆`: on every sequence with `L`, block
size `M ≥ M_c` and separation `R ≥ 27`, at every support `W` of `def:support`, data `V₀` regular on
`W` with a constant `ε ≥ 0` with `C'_dε ≤ a^v_1`, and minimal configuration `U₀` on `W` of `V₀` in
the class `𝔘_W(a^v_0)`, some continuation of `U₀` off `W` is a base of the background field on the
polydisc `‖B‖_∞ ≤ C_dε` with the constant `B₆` (`DomainSeq.IsSupportBackgroundBase`).

A named `Prop`, as `MinimalOrbit` is for `thm:minimiser`.  Upstream's
`retained_support_with_continuation` gives the continued background field of
`lem:support-continuation` for its own sequences and numbers
(`RetainedSupportContinuedBackgroundAtScales`); its transfer to the sequences `DomainSeq`, and the
existence of the numbers here, are not made here. -/
def HasSupportBackgroundField [CompactSpace G.carrier] {r : ℝ} (hr : G.IsLogRadius r)
    (hG : G.LieInput) (L Mc eM₁ R₂ : ℕ) (a₀v a₁v Cd Cd' B₆ : ℝ) : Prop :=
  ∀ ⦃S : Scales⦄ ⦃e : ℕ⦄ ⦃he : e ≤ S.mT⦄ ⦃R : ℕ⦄ [NeZero R] (D : DomainSeq S e he R)
    (heM₁ : eM₁ ≤ S.mT + S.k), S.L = L → Mc ≤ S.L ^ e → 27 ≤ R →
    ∀ (W : D.Support eM₁ heM₁ R₂) (V₀ : Data G S) (U₀ : SupportField G W.sites) (ε : ℝ),
      0 ≤ ε → Cd' * ε ≤ a₁v → IsRegularData hr D W.sites V₀ ε →
      IsMinimal hr D W.sites hG a₀v V₀ U₀ →
      ∃ U : GField G S.size, SupportField.restrict W.sites U = U₀ ∧
        D.IsSupportBackgroundBase hG W.sites a₀v V₀ U (Cd * ε) B₆

end CoreLean.WilsonLoop
