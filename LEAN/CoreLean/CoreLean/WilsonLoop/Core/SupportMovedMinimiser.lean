module

public import CoreLean.NearDerivIIIOrbit
public import CoreLean.WilsonLoop.Core.AxialMinimiser
public import CoreLean.WilsonLoop.Core.HistoryRegular
public import CoreLean.WilsonLoop.Core.SupportBackgroundBase
public import CoreLean.WilsonLoop.Core.SupportComparisonCritical

/-!
# Every minimal configuration is a gauge transform of the moved configuration

At a base of the background field on a support `W` (`DomainSeq.IsSupportBackgroundBase`), the move
`e^{ia₀𝓗(𝔟)}U₀` of `eq:moved-minimiser` at the rows `𝔟 = 𝖻(V, V₀)` of data `V` close to `V₀`,
transformed by the gauge transformation `w_B` of `thm:background-field`(iii), is minimal on `W`
for `V` (`IsSupportBackgroundBase.supportedMinimalField_dataRows`).  Under `thm:minimiser` on `W`
(`DomainSeq.MinimiserUniquenessHyp`) the minimal configurations for regular data form one orbit of
`𝒢_𝐁`.  So every minimal configuration on `W` for `V` is, on the bonds of `W`, the transform of the
move by a gauge transformation with values in `G`: the composite of `w_B` and an element of
`𝒢_𝐁`.  This is the step of the proof of `prop:chain-identities` "two minimal configurations of
one sequence for the same data differ by a gauge transformation which is trivial on the
determining set … in each part we find a configuration of the asserted form in the minimal orbit
of the member on the left".

## Main statements

* `CoreLean.WilsonLoop.MinimalOrbit.isMinimal_restrict_extend`: the restriction of a minimal
  configuration to a smaller support, continued by the datum, is minimal there.
* `CoreLean.WilsonLoop.DomainSeq.IsSupportBackgroundBase.exists_toSupported_eq_gauge`: every
  minimal configuration on `W` for `V` is, on the bonds of `W`, a gauge transform of the moved
  configuration `DomainSeq.supportMovedConfig` with values in `G`.

## References

* Core, `thm:background-field`(iii), `eq:moved-minimiser`, `thm:minimiser`(ii), `thm:support`,
  `lem:support`, `prop:comparison`(i), the proof of `prop:chain-identities`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open RetainedVariational SequenceIndex PairConcrete RetainedGauge

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ}
  {hr : G.IsLogRadius r} {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R]
  {D : DomainSeq S e he R} {hG : G.LieInput} {W : Finset (Site S.size)} {a₀v a₁v B₃ : ℝ}
  {V₀ V : Data G S} {U₀ : GField G S.size} {ρ B₆ : ℝ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **The restriction of a minimal configuration to a smaller support is minimal** (Core,
`lem:support`, `prop:comparison`(i) for one sequence): for `W ⊆ W₁` with the collar of
`def:support`, `W` containing the blocks of the bonds of the layers which it reads, data `V` regular
on `W₁` with a constant `ε₁ ≤ a^v_1`, and `thm:minimiser` on `W₁` (`MinimalOrbit`) and on `W`
(`CriticalOrbit`), the restriction to `W` of a minimal configuration on `W₁` for `V`, continued by
the datum, is minimal on `W` for `V`: it is critical on `W₁` by `thm:minimiser`(ii), hence on `W`
(`IsCritical.restrict_of_Ω_subset`), hence minimal on `W` by `thm:minimiser`(ii) there. -/
theorem MinimalOrbit.isMinimal_restrict_extend {W₁ : Finset (Site S.size)} {ε₁ : ℝ}
    (H₁ : MinimalOrbit hr D W₁ hG a₀v a₁v B₃) (H : CriticalOrbit hr D W hG a₀v a₁v B₃)
    (hRM : 2 * S.L ≤ R * S.L ^ e) (hW₁ : D.HasCollar W₁) (hW : D.HasCollar W) (hWW : W ⊆ W₁)
    (hWL : D.ContainsLayerBlocks W) (hε₁₀ : 0 ≤ ε₁) (hε₁ : ε₁ ≤ a₁v)
    (hreg : IsRegularData hr D W₁ V ε₁) {X : SupportField G W₁}
    (hX : IsMinimal hr D W₁ hG a₀v V X) :
    IsMinimal hr D W hG a₀v V (SupportField.restrict W (X.extend V.background)) := by
  have hcrit : IsCritical hr D W₁ hG a₀v V
      (SupportField.restrict W₁ (X.extend V.background)) := by
    rw [SupportField.restrict_extend]
    exact H₁.isCritical_of_isMinimal hε₁₀ hε₁ hreg hX
  exact H.isMinimal_restrict_of_Ω_subset (fun _ ↦ subset_rfl) hRM hRM hW₁ hW hWW hWL hcrit
    (hWL.restrict_extend_mem_fieldsWithData hr hWW hX.1.2) hε₁₀ hε₁ (hreg.mono_set hWW)

namespace DomainSeq.IsSupportBackgroundBase

/-- **Every minimal configuration is a gauge transform of the moved configuration** (Core,
`thm:background-field`(iii) with `thm:minimiser`(ii) on the support `W`; the proof of
`prop:chain-identities`): at a base of the background field on `W` on the polydisc `‖B‖_∞ ≤ ρ`,
under `thm:minimiser` on `W` (`MinimiserUniquenessHyp`, with the collar of `def:support`), for
data `V` regular on `W` with a constant `ε ≤ a^v_1` whose rows `𝔟 = (1/i) log(V V₀⁻¹)` lie in the
real polydisc, with `‖V(c)V₀(c)⁻¹ - 1‖ < 1` on the bonds of the layers, every minimal
configuration `X` on `W` for `V` is, on the bonds of `W`, `(e^{ia₀𝓗(𝔟)}U₀)^w` for a gauge
transformation `w` with values in `G`.  The transformation `w` is the composite of the
transformation `w_B` of `thm:background-field`(iii) (the principal admissible transformation of
the move) and an element of `𝒢_𝐁`. -/
theorem exists_toSupported_eq_gauge (h : D.IsSupportBackgroundBase hG W a₀v V₀ U₀ ρ B₆)
    (HU : D.MinimiserUniquenessHyp hr W hG a₀v a₁v B₃) (hW : D.HasCollar W) {ε : ℝ}
    (hε₀ : 0 ≤ ε) (hε : ε ≤ a₁v) (hV : IsRegularData hr D W V ε)
    (hB : D.dataRows V V₀ ∈ rowPolydisc G (LBond D.toSeqDom) ρ)
    (hdev : ∀ c, ‖((V.toLayer D c * (V₀.toLayer D c)⁻¹ : Matˣ) : Mat) - 1‖ < 1)
    {X : SupportField G W} (hX : IsMinimal hr D W hG a₀v V X) :
    ∃ w : Site (SequenceAverages.N0 D.toSeqDom) → Matˣ, (∀ x, w x ∈ G.carrier) ∧
      X.toSupported D.toSeqDom D.size_eq_N0 =
        restrictSupport D.toSeqDom (Site.cast D.size_eq_N0 '' (W : Set (Site S.size)))
          ((D.supportMovedConfig hG W V V₀ U₀ ρ B₆).gauge w) := by
  set W' := Site.cast D.size_eq_N0 '' (W : Set (Site S.size))
  set p := principalAdmissibleTransformation D.toSeqDom .mean (U₀.toConfig.cast D.size_eq_N0)
    (D.supportMovedConfig hG W V V₀ U₀ ρ B₆)
  have hp : ∀ x, p x ∈ G.carrier := h.principalAdmissibleTransformation_mem_dataRows hB
  -- the moved minimiser `(e^{ia₀𝓗(𝔟)}U₀)^{w_B}` on `W`
  have hM := (h.supportedMinimalField_dataRows hB hdev).1
  change SupportedMinimalField D.toSeqDom hG W' a₀v (V.toLayer D)
    (restrictSupport D.toSeqDom W' ((D.supportMovedConfig hG W V V₀ U₀ ρ B₆).gauge p)) at hM
  obtain ⟨Y, hY⟩ : restrictSupport D.toSeqDom W' ((D.supportMovedConfig hG W V V₀ U₀ ρ B₆).gauge p)
      ∈ Set.range (SupportField.toSupported (G := G) (D := W) D.toSeqDom D.size_eq_N0) :=
    (SupportField.range_toSupported D.toSeqDom D.size_eq_N0).symm ▸ hM.2.1.1
  have hYmin : IsMinimal hr D W hG a₀v V Y :=
    (supportedMinimalField_toSupported_iff hr HU.two_mul_L_le (DomainSeq.supportCollar_iff.2 hW)
      hG HU.a₀v_nonneg HU.a₀v_le).1 (hY ▸ hM)
  -- `X` is in the orbit of the moved minimiser under `𝒢_𝐁`
  obtain ⟨g, rfl⟩ := HU.minimalOrbit.isMinimal_orbit V ε hε₀ hε hV Y X hYmin hX
  refine ⟨(fun y ↦ ((g : GaugeTransform G.carrier S.size) (y.cast D.size_eq_N0.symm) : Matˣ)) * p,
    fun x ↦ G.carrier.mul_mem (Subtype.prop _) (hp x), ?_⟩
  change SupportField.toSupported D.toSeqDom D.size_eq_N0
    ((g : GaugeTransform G.carrier S.size) • Y) = _
  rw [SupportField.toSupported_smul, hY]
  change gaugeSupportedConfig D.toSeqDom W' _ (restrictSupport D.toSeqDom W' _) = _
  rw [RetainedSmallField.restrictSupport_gauge _ _ _ p, gaugeSupportedConfig_gaugeSupportedConfig]
  exact (RetainedSmallField.restrictSupport_gauge _ _ _ _).symm

end DomainSeq.IsSupportBackgroundBase

end CoreLean.WilsonLoop
