import CoreLean.WilsonLoop.Core.AxialMinimiser
import CoreLean.WilsonLoop.Core.CriticalFields

/-!
# The critical fields form a closed set — `def:minimal`(i)

A field `U` is critical in `𝔘_W(ε₀) ∩ 𝔙_W(V)` (Core, `def:minimal`(i), `def:support`(iii);
`CoreLean.WilsonLoop.IsCritical`) if it lies in this set and its current annihilates the real
`1`-forms of `W` in the kernel of `Q(U)`.  The first condition is closed in the pair `(V, U)`
(`isClosed_minimiserGraph`), on the range `ε₀ ≤ c₂` where the constraint set lies in the domain of
the averages (`constraintSet_subset_avgDomainOn`).  The second does not involve the data: it is a
condition on `U ∈ 𝔘_W(ε₀)` alone, and its closedness is the open step here.

## Main statements

* `CoreLean.WilsonLoop.exists_isClosed_setOf_supportedCriticalField`: for `ε₀` below a number
  depending on `L` and `G` only, the fields of `𝔘_W(ε₀)` whose supported configuration is
  upstream's `SupportedCriticalField` form a closed set, on every set `W` with upstream's
  `SupportCollar`; a named theorem with a `sorry`.
* `CoreLean.WilsonLoop.exists_isClosed_setOf_isCritical`: the critical pairs `(V, U)` form a
  closed set, for `ε₀` below a number depending on `L`, `G` and the log radius `r`.
* `CoreLean.WilsonLoop.DomainSeq.Support.exists_isClosed_setOf_isCritical`: the same on the
  supports of `def:support` with `R₂ M₁ ≥ 2`.

## Implementation notes

The proof owed for `exists_isClosed_setOf_supportedCriticalField`: at small plaquettes `Q(U)` maps
the real forms of `W` onto the real data of the layers (Core, `prop:constraint-chart`(iii), carried
to `W` by (v); upstream's `RetainedVariational.retained_supported_constraint_tangents`, which gives
`SupportedConstraintTangents`, real and surjective), and `Q(U)` depends continuously on `U`
(upstream's `RetainedVariational.complexCurrent_Qseq_analyticAt_of_row_chart`).  At a limit `U` of
critical fields `Uₙ`, every real form `A` with `Q(U) A = 0` is then the limit of the forms
`Aₙ = A - S (Q(Uₙ) S)⁻¹ Q(Uₙ) A` in the kernel of `Q(Uₙ)`, `S` a right inverse of `Q(U)`, and
`⟨A, J(U)⟩ = lim ⟨Aₙ, J(Uₙ)⟩ = 0`.  The continuity of the supported current in `U` needs its own
lemma.

## References

* Core, `def:minimal`(i), `def:support`(iii), `prop:constraint-chart`(iii), (v).
-/

noncomputable section

namespace CoreLean

namespace WilsonLoop

open RetainedVariational

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N]

/-- **The critical condition is closed on small regular fields** (Core, `def:minimal`(i),
`def:support`(iii), with the surjectivity of `Q(U)` on the real forms of
`prop:constraint-chart`(iii), carried to `W` by (v)): for a connected `G` and every `L` there is a
number `c > 0`, depending on `L` and `G` only, such that for every sequence of domains with the
scale factor `L` and `RM ≥ 4L`, every set `W` of fine sites with upstream's `SupportCollar` and
every `0 ≤ ε₀ ≤ c`, the fields `U ∈ 𝔘_W(ε₀)` whose supported configuration is upstream's
`SupportedCriticalField` (the current annihilates the real forms of `W` in the kernel of `Q(U)`)
form a closed set.

The Core does not state it; it is the closedness on which the continuity of the minimiser
(`MinimiserConstants.IsMinimalOrbit.exists_continuousOn_axialMinimiser`) rests.  The proof owed is
in the module docstring: the surjectivity is upstream's
`RetainedVariational.retained_supported_constraint_tangents`, the continuity of `Q` its
`RetainedVariational.complexCurrent_Qseq_analyticAt_of_row_chart`; the continuity of the supported
current in `U` needs its own lemma. -/
theorem exists_isClosed_setOf_supportedCriticalField [ConnectedSpace G.carrier]
    (hG : G.LieInput) (L : ℕ) :
    ∃ c > (0 : ℝ), ∀ ⦃S : Scales⦄ ⦃e : ℕ⦄ ⦃he : e ≤ S.mT⦄ ⦃R : ℕ⦄ [NeZero R]
      (D : DomainSeq S e he R), S.L = L → 4 * S.L ≤ R * S.L ^ e →
      ∀ ⦃W : Finset (Site S.size)⦄,
        SupportCollar D.toSeqDom (Site.cast D.size_eq_N0 '' (W : Set (Site S.size))) →
      ∀ ⦃ε₀ : ℝ⦄, 0 ≤ ε₀ → ε₀ ≤ c →
        IsClosed {U : SupportField G W | U ∈ regularFields D W hG ε₀ ∧
          SupportedCriticalField D.toSeqDom hG (Site.cast D.size_eq_N0 '' (W : Set (Site S.size)))
            (U.toSupported D.toSeqDom D.size_eq_N0)} := by
  sorry

variable {r : ℝ}

/-- **The critical fields form a closed set** (Core, `def:minimal`(i), `def:support`(iii)): for a
connected `G` and every `L` there is a number `c > 0`, depending on `L`, `G` and the log radius
`r`, such that for every sequence of domains with the scale factor `L` and `RM ≥ 4L`, every set
`W` of fine sites with upstream's `SupportCollar` and every `0 ≤ ε₀ ≤ c`, the pairs `(V, U)` with
`U` critical in `𝔘_W(ε₀) ∩ 𝔙_W(V)` form a closed set.  For `ε₀ ≤ c₂` the constraint set is the
fibre of the closed graph of the variational problem (`isClosed_minimiserGraph`,
`mk_mem_minimiserGraph_iff`, `constraintSet_subset_avgDomainOn`), and the condition on the forms
is closed by `exists_isClosed_setOf_supportedCriticalField`. -/
theorem exists_isClosed_setOf_isCritical [ConnectedSpace G.carrier] (hr : G.IsLogRadius r)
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
      minimiserGraph hr D W hG ε₀ ∩ Prod.snd ⁻¹' {U : SupportField G W |
        U ∈ regularFields D W hG ε₀ ∧ SupportedCriticalField D.toSeqDom hG
          (Site.cast D.size_eq_N0 '' (W : Set (Site S.size))) (U.toSupported D.toSeqDom
            D.size_eq_N0)} := by
    ext ⟨V, U⟩
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage,
      mk_mem_minimiserGraph_iff (hO V), isCritical_iff]
    exact ⟨fun h ↦ ⟨h.1, h.1.1, h.2⟩, fun h ↦ ⟨h.1, h.2.2⟩⟩
  rw [e]
  exact (isClosed_minimiserGraph hr D W hG ε₀).inter
    ((H D hSL hRM hW hε (hc.trans (min_le_left _ _))).preimage continuous_snd)

/-- **The critical fields on a support form a closed set** (`exists_isClosed_setOf_isCritical` on
the supports of `def:support` with `R₂ M₁ ≥ 2`, which have upstream's collar,
`DomainSeq.Support.supportCollar`). -/
theorem DomainSeq.Support.exists_isClosed_setOf_isCritical [ConnectedSpace G.carrier]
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
