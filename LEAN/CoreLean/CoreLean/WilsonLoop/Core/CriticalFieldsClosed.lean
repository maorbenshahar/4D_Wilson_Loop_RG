import CoreLean.WilsonLoop.Core.AxialMinimiser
import CoreLean.WilsonLoop.Core.CriticalFields
import CoreLean.WilsonLoop.Core.SupportedCriticalClosed

/-!
# The critical fields form a closed set — `def:minimal`(i)

A field `U` is critical in `𝔘_W(ε₀) ∩ 𝔙_W(V)` (Core, `def:minimal`(i), `def:support`(iii);
`CoreLean.WilsonLoop.IsCritical`) if it lies in this set and its current annihilates the real
`1`-forms of `W` in the kernel of `Q(U)`.  The first condition is closed in the pair `(V, U)`
(`isClosed_minimiserGraph`), on the range `ε₀ ≤ c₂` where the constraint set lies in the domain of
the averages (`constraintSet_subset_avgDomainOn`).  The second does not involve the data: it is a
condition on `U ∈ 𝔘_W(ε₀)` alone, closed on the small fields
(`RetainedVariational.exists_isClosed_inter_setOf_supportedCriticalField`,
`Core/SupportedCriticalClosed.lean`).

## Main definitions

* `CoreLean.WilsonLoop.regularCriticalFields`: the fields of `𝔘_W(ε₀)` whose supported
  configuration is upstream's `SupportedCriticalField`, the part of the definition of the critical
  fields which does not involve the data.

## Main statements

* `CoreLean.WilsonLoop.isClosed_regularCriticalFields_of_le`: if these fields form a closed set
  for one constant, they do for every smaller one.
* `CoreLean.WilsonLoop.exists_isClosed_setOf_supportedCriticalField`: for `ε₀` below a number
  depending on `L` and `G` only, `regularCriticalFields D W hG ε₀` is closed, on every set `W` with
  upstream's `SupportCollar`.
* `CoreLean.WilsonLoop.exists_isClosed_setOf_isCritical`: the critical pairs `(V, U)` form a
  closed set, for `ε₀` below a number depending on `L`, `G` and the log radius `r`.
* `CoreLean.WilsonLoop.DomainSeq.Support.exists_isClosed_setOf_isCritical`: the same on the
  supports of `def:support` with `R₂ M₁ ≥ 2`.

## Implementation notes

`exists_isClosed_setOf_supportedCriticalField` is upstream's form of the statement on the supported
configurations (`RetainedVariational.exists_isClosed_inter_setOf_supportedCriticalField`), on the
image of `𝔘_W(ε₀)`, which is compact and consists of small fields
(`supportedRegularField_toSupported_iff`).  There, at small plaquettes, `Q(U)` maps the real forms
of `W` onto the real data of the layers (Core, `prop:constraint-chart`(iii), carried to `W` by
(v)), and `Q(U)` and the supported current depend continuously on `U`; at a limit `U` of critical
fields `Uₙ`, every real form `A` with `Q(U) A = 0` is the limit of forms `Aₙ` in the kernel of
`Q(Uₙ)`, and `⟨A, J(U)⟩ = lim ⟨Aₙ, J(Uₙ)⟩ = 0`.

## References

* Core, `def:minimal`(i), `def:support`(iii), `prop:constraint-chart`(iii), (v).
-/

noncomputable section

namespace CoreLean

namespace WilsonLoop

open RetainedVariational

variable {N : ℕ} {G : GaugeGroup N}

section RegularCriticalFields

variable {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R]

/-- **The regular critical fields**: the fields `U ∈ 𝔘_W(ε₀)` whose current `J_W(U)` annihilates the
real `1`-forms of `W` in the kernel of `Q(U)` (Core, `def:minimal`(i), `def:support`(iii);
upstream's `SupportedCriticalField` of the supported configuration of `U`).  The Core defines the
critical fields for given data `V`; they are the regular critical fields in `𝔙_W(V)`
(`isCritical_iff_mem_regularCriticalFields`), so this set is the part of the definition which does
not involve the data. -/
def regularCriticalFields (D : DomainSeq S e he R) (W : Finset (Site S.size)) (hG : G.LieInput)
    (ε₀ : ℝ) : Set (SupportField G W) :=
  {U | U ∈ regularFields D W hG ε₀ ∧
    SupportedCriticalField D.toSeqDom hG (Site.cast D.size_eq_N0 '' (W : Set (Site S.size)))
      (U.toSupported D.toSeqDom D.size_eq_N0)}

variable {D : DomainSeq S e he R} {W : Finset (Site S.size)} {hG : G.LieInput} {ε ε₀ : ℝ}

/-- Unfolding `regularCriticalFields`: the bounds of `𝔘_W(ε₀)` and upstream's
`SupportedCriticalField`. -/
theorem mem_regularCriticalFields_iff {U : SupportField G W} :
    U ∈ regularCriticalFields D W hG ε₀ ↔ U ∈ regularFields D W hG ε₀ ∧
      SupportedCriticalField D.toSeqDom hG (Site.cast D.size_eq_N0 '' (W : Set (Site S.size)))
        (U.toSupported D.toSeqDom D.size_eq_N0) :=
  Iff.rfl

/-- **The critical fields for the data `V` are the regular critical fields in `𝔙_W(V)`** (Core,
`def:minimal`(i), `def:support`(iii)). -/
theorem isCritical_iff_mem_regularCriticalFields [CompactSpace G.carrier] {r : ℝ}
    {hr : G.IsLogRadius r} {V : Data G S} {U : SupportField G W} :
    IsCritical hr D W hG ε₀ V U ↔
      U ∈ regularCriticalFields D W hG ε₀ ∧ U ∈ fieldsWithData hr D W V :=
  and_right_comm

/-- **If the regular critical fields form a closed set for one constant, they do for every smaller
one**: the condition of criticality does not depend on the constant, and `𝔘_W(ε)` is closed
(`isClosed_regularFields`). -/
theorem isClosed_regularCriticalFields_of_le (h : ε ≤ ε₀)
    (hC : IsClosed (regularCriticalFields D W hG ε₀)) :
    IsClosed (regularCriticalFields D W hG ε) := by
  have : regularCriticalFields D W hG ε =
      regularFields D W hG ε ∩ regularCriticalFields D W hG ε₀ :=
    Set.ext fun _ ↦ ⟨fun hU ↦ ⟨hU.1, regularFields_mono h hU.1, hU.2⟩, fun hU ↦ ⟨hU.1, hU.2.2⟩⟩
  exact this ▸ (isClosed_regularFields D W hG ε).inter hC

end RegularCriticalFields

variable [CompactSpace G.carrier] [NeZero N]

/-- **The critical condition is closed on small regular fields** (Core, `def:minimal`(i),
`def:support`(iii), with the surjectivity of `Q(U)` on the real forms of
`prop:constraint-chart`(iii), carried to `W` by (v)): for every `L` there is a number `c > 0`,
depending on `L` and `G` only, such that for every sequence of domains with the scale factor `L`
and `RM ≥ 4L`, every set `W` of fine sites with upstream's `SupportCollar` and every
`0 ≤ ε₀ ≤ c`, the fields `U ∈ 𝔘_W(ε₀)` whose supported configuration is upstream's
`SupportedCriticalField` (the current annihilates the real forms of `W` in the kernel of `Q(U)`)
form a closed set (`regularCriticalFields`).

The Core does not state it; it is the closedness on which the continuity of the minimiser
(`MinimiserConstants.IsMinimalOrbit.exists_continuousOn_axialMinimiser`) rests.  It is upstream's
form on the supported configurations,
`RetainedVariational.exists_isClosed_inter_setOf_supportedCriticalField`, on the image of
`𝔘_W(ε₀)`, a compact set of small configurations.  The group need not be connected. -/
theorem exists_isClosed_setOf_supportedCriticalField (hG : G.LieInput) (L : ℕ) :
    ∃ c > (0 : ℝ), ∀ ⦃S : Scales⦄ ⦃e : ℕ⦄ ⦃he : e ≤ S.mT⦄ ⦃R : ℕ⦄ [NeZero R]
      (D : DomainSeq S e he R), S.L = L → 4 * S.L ≤ R * S.L ^ e →
      ∀ ⦃W : Finset (Site S.size)⦄,
        SupportCollar D.toSeqDom (Site.cast D.size_eq_N0 '' (W : Set (Site S.size))) →
      ∀ ⦃ε₀ : ℝ⦄, 0 ≤ ε₀ → ε₀ ≤ c →
        IsClosed (regularCriticalFields D W hG ε₀) := by
  obtain ⟨c, hc, H⟩ := exists_isClosed_inter_setOf_supportedCriticalField hG G.isClosed_mats L
  refine ⟨c, hc, fun S e he R _ D hSL hRM W hW ε₀ hε hεc ↦ ?_⟩
  -- the regular fields, as upstream's supported configurations: a compact set of small fields
  let s := SupportField.toSupported D.toSeqDom D.size_eq_N0 '' regularFields D W hG ε₀
  have hs : IsClosed s := ((isCompact_regularFields D W hG ε₀).image
    (SupportField.continuous_toSupported _ _)).isClosed
  have hsmall : ∀ V ∈ s, (∀ b, V b ∈ G.carrier) ∧ SupportedChartPlaquettes D.toSeqDom
      (Site.cast D.size_eq_N0 '' (W : Set (Site S.size))) V ε₀ := by
    rintro _ ⟨U, hU, rfl⟩
    exact ⟨SupportField.toSupported_mem _ _ U,
      ((supportedRegularField_toSupported_iff hG ε₀ U hε).2 hU).supportedChartPlaquettes⟩
  have e : regularCriticalFields D W hG ε₀ =
      SupportField.toSupported D.toSeqDom D.size_eq_N0 ⁻¹'
        (s ∩ {V | SupportedCriticalField D.toSeqDom hG
          (Site.cast D.size_eq_N0 '' (W : Set (Site S.size))) V}) := by
    ext U
    simp only [mem_regularCriticalFields_iff, Set.mem_ofPred_eq, Set.mem_preimage,
      Set.mem_inter_iff, s,
      (SupportField.toSupported_injective _ _).mem_set_image]
  rw [e]
  exact (H D.toSeqDom hSL hRM _ hW hε hεc hs hsmall).preimage
    (SupportField.continuous_toSupported _ _)

variable {r : ℝ}

/-- **The critical fields form a closed set** (Core, `def:minimal`(i), `def:support`(iii)): for a
compact `G` and every `L` there is a number `c > 0`, depending on `L`, `G` and the log radius
`r`, such that for every sequence of domains with the scale factor `L` and `RM ≥ 4L`, every set
`W` of fine sites with upstream's `SupportCollar` and every `0 ≤ ε₀ ≤ c`, the pairs `(V, U)` with
`U` critical in `𝔘_W(ε₀) ∩ 𝔙_W(V)` form a closed set.  For `ε₀ ≤ c₂` the constraint set is the
fibre of the closed graph of the variational problem (`isClosed_minimiserGraph`,
`mk_mem_minimiserGraph_iff`, `constraintSet_subset_avgDomainOn`), and the condition on the forms
is closed by `exists_isClosed_setOf_supportedCriticalField`. -/
theorem exists_isClosed_setOf_isCritical (hr : G.IsLogRadius r)
    (hG : G.LieInput) (L : ℕ) :
    ∃ c > (0 : ℝ), ∀ ⦃S : Scales⦄ ⦃e : ℕ⦄ ⦃he : e ≤ S.mT⦄ ⦃R : ℕ⦄ [NeZero R]
      (D : DomainSeq S e he R), S.L = L → 4 * S.L ≤ R * S.L ^ e →
      ∀ ⦃W : Finset (Site S.size)⦄,
        SupportCollar D.toSeqDom (Site.cast D.size_eq_N0 '' (W : Set (Site S.size))) →
      ∀ ⦃ε₀ : ℝ⦄, 0 ≤ ε₀ → ε₀ ≤ c →
        IsClosed {p : Data G S × SupportField G W | IsCritical hr D W hG ε₀ p.1 p.2} := by
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · exact ⟨1, one_pos, fun S _ _ _ _ _ hSL ↦ absurd hSL S.L_pos.ne'⟩
  obtain ⟨c₁, hc₁, H⟩ := exists_isClosed_setOf_supportedCriticalField hG L
  refine ⟨min c₁ (regAvgSmallConst G r L), lt_min hc₁ (regAvgSmallConst_pos G hr.pos hL),
    fun S e he R _ D hSL hRM W hW ε₀ hε hc ↦ ?_⟩
  have hRM₂ : 2 * S.L ≤ R * S.L ^ e := le_trans (by omega) hRM
  have hO := constraintSet_subset_avgDomainOn (hr := hr) (hG := hG) hRM₂
    (DomainSeq.containsLayerBlocks_of_supportCollar hRM₂ hW) hε
    (hSL ▸ hc.trans (min_le_right _ _))
  have e : {p : Data G S × SupportField G W | IsCritical hr D W hG ε₀ p.1 p.2} =
      minimiserGraph hr D W hG ε₀ ∩ Prod.snd ⁻¹' regularCriticalFields D W hG ε₀ := by
    ext ⟨V, U⟩
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage,
      mk_mem_minimiserGraph_iff (hO V), isCritical_iff, mem_regularCriticalFields_iff]
    exact ⟨fun h ↦ ⟨h.1, h.1.1, h.2⟩, fun h ↦ ⟨h.1, h.2.2⟩⟩
  rw [e]
  exact (isClosed_minimiserGraph hr D W hG ε₀).inter
    ((H D hSL hRM hW hε (hc.trans (min_le_left _ _))).preimage continuous_snd)

/-- **The critical fields on a support form a closed set** (`exists_isClosed_setOf_isCritical` on
the supports of `def:support` with `R₂ M₁ ≥ 2`, which have upstream's collar,
`DomainSeq.Support.supportCollar`). -/
theorem DomainSeq.Support.exists_isClosed_setOf_isCritical
    (hr : G.IsLogRadius r) (hG : G.LieInput) (L : ℕ) :
    ∃ c > (0 : ℝ), ∀ ⦃S : Scales⦄ ⦃e : ℕ⦄ ⦃he : e ≤ S.mT⦄ ⦃R : ℕ⦄ [NeZero R]
      (D : DomainSeq S e he R), S.L = L → 4 * S.L ≤ R * S.L ^ e →
      ∀ ⦃eM₁ : ℕ⦄ ⦃heM₁ : eM₁ ≤ S.mT + S.k⦄ ⦃R₂ : ℕ⦄ (W : D.Support eM₁ heM₁ R₂),
      2 ≤ R₂ * S.L ^ eM₁ → ∀ ⦃ε₀ : ℝ⦄, 0 ≤ ε₀ → ε₀ ≤ c →
        IsClosed {p : Data G S × SupportField G W.sites |
          IsCritical hr D W.sites hG ε₀ p.1 p.2} := by
  obtain ⟨c, hc, H⟩ := WilsonLoop.exists_isClosed_setOf_isCritical hr hG L
  exact ⟨c, hc, fun S e he R _ D hSL hRM eM₁ heM₁ R₂ W hM ε₀ hε hcε ↦
    H D hSL hRM (W.supportCollar hM) hε hcε⟩

end WilsonLoop

end CoreLean
