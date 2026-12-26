module

public import CoreLean.WilsonLoop.Core.MinimiserLocality
public import CoreLean.WilsonLoop.Core.SupportComparisonCritical

/-!
# The minimiser on a smaller support, and the criticality for the averages

Two consequences of `prop:comparison`(i) on supports (Core, `Continuum Limit
Drafts/BALABAN_CORE.tex`; `Core/SupportComparisonCritical.lean`) in the form in which the Core uses
them.

* The Core states `prop:comparison`(i) for the averages: the restriction to `W ⊂ W₁` of a field
  critical on `W₁` for a sequence `D` is critical on `W` for a sequence `D'` with smaller domains,
  "for its averages `V'` on the layers of `D'`".  The proof of `prop:history-regular`(ii) applies it
  with the new and the old sequence of a step (`Core/StepComparison.lean`).
* For one sequence, the minimal configuration in the axial gauge on a smaller support is the
  restriction of that on a larger one (the last remark after `lem:old-tests`: "A minimal
  configuration on a support equals the data on the bonds with no end in `Ω₁`, and the conditions
  which define it concern the bonds with an end in `Ω₁` only, so that, as in `lem:support`, the
  minimal configuration on the smaller support is the restriction of that on the larger one").  The
  restriction is minimal (`MinimalOrbit.isMinimal_restrict_extend`) and in the axial gauge, which
  reads the field on `W ⊇ Ω₁` only (`DomainSeq.isAxialGauge_congr`), so it is the minimiser by the
  uniqueness of `thm:minimiser`(ii) (`eq_axialMinimiser`).

## Main statements

* `CoreLean.WilsonLoop.IsCritical.restrict_averages_of_Ω_subset`: `prop:comparison`(i) with the
  averages as the data of the second sequence.
* `CoreLean.WilsonLoop.DomainSeq.IsAxialGaugeOn.restrict_extend`: the restriction of a field in the
  axial gauge to a set `W ⊇ Ω₁` is in the axial gauge.
* `CoreLean.WilsonLoop.axialMinimiser_eq_restrict_extend`: the minimiser on a smaller support is
  the restriction of the minimiser on a larger one.

## References

* Core, `prop:comparison`(i), `lem:support`, `lem:old-tests` (the remarks after it),
  `thm:minimiser`(ii), `def:axial-gauge`.
-/

@[expose] public section

open Finset

namespace CoreLean.WilsonLoop

variable {N : ℕ}

open SupportField

section Restrict

variable {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N] {r : ℝ} {hr : G.IsLogRadius r}
  {S : Scales} {e e' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT} {R R' : ℕ} [NeZero R] [NeZero R']
  {D : DomainSeq S e he R} {D' : DomainSeq S e' he' R'} {hG : G.LieInput} {α : ℝ}
  {V : Data G S} {W₁ W : Finset (Site S.size)} {U : GField G S.size}

/-- **`prop:comparison`(i) for the averages** (Core): in the setting of
`IsCritical.restrict_of_Ω_subset` (`Ω'_j ⊂ Ω_j`, `W ⊂ W₁` with the collars of `def:support`), the
restriction to `W` of a field critical on `W₁` for `D` is critical on `W` for `D'` for its averages
`M^j(U)` on the layers of `D'`, which it has on every set
(`restrict_mem_fieldsWithData_averages`). -/
theorem IsCritical.restrict_averages_of_Ω_subset (hΩ : ∀ j, D'.Ω j ⊆ D.Ω j)
    (hRM : 2 * S.L ≤ R * S.L ^ e) (hRM' : 2 * S.L ≤ R' * S.L ^ e') (hW₁ : D.HasCollar W₁)
    (hW : D'.HasCollar W) (hWW : W ⊆ W₁) (h : IsCritical hr D W₁ hG α V (restrict W₁ U)) :
    IsCritical hr D' W hG α (Data.averages hr U) (restrict W U) :=
  h.restrict_of_Ω_subset hΩ hRM hRM' hW₁ hW hWW (restrict_mem_fieldsWithData_averages hr D' W U)

end Restrict

section AxialMinimiser

variable {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} {hr : G.IsLogRadius r}
  {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} {D : DomainSeq S e he R} {hG : G.LieInput}
  {𝔱 : TransportRule G S} {V : Data G S} {W₁ W : Finset (Site S.size)}

/-- **The restriction of a field in the axial gauge is in the axial gauge** (Core,
`def:axial-gauge` on a support): for `Ω₁ ⊆ W ⊆ W₁`, the restriction to `W` of a field on `W₁` in
the axial gauge, continued by the datum, is in the axial gauge: the axial gauge reads the field on
`W` only (`DomainSeq.isAxialGauge_congr`). -/
theorem DomainSeq.IsAxialGaugeOn.restrict_extend (hΩ1 : D.Ω 1 ⊆ W) {X : SupportField G W₁}
    (hX : D.IsAxialGaugeOn W₁ 𝔱 hr V X) :
    D.IsAxialGaugeOn W 𝔱 hr V (restrict W (X.extend V.background)) := by
  refine (D.isAxialGauge_congr hΩ1 fun b hb ↦ ?_).2 hX
  rw [extend_congr _ (X.extend V.background) _ hb, extend_restrict]

variable [NeZero R] [NeZero N] {a₀v a₁v B₃ : ℝ}

/-- **The minimiser on a smaller support is the restriction of the minimiser on a larger one**
(Core, the last remark after `lem:old-tests`, `lem:support`): for `W ⊆ W₁` with the collar of
`def:support` (`DomainSeq.HasCollar`), `2L ≤ RM`, `thm:minimiser` on both sets (`MinimalOrbit`)
and data regular on `W₁` with the constant `a^v_1 ≥ 0`, the minimiser in the axial gauge on `W` is
the restriction of that on `W₁`, continued by the datum.  The restriction is minimal
(`MinimalOrbit.isMinimal_restrict_extend`) and in the axial gauge
(`DomainSeq.IsAxialGaugeOn.restrict_extend`), hence the minimiser by the uniqueness of
`thm:minimiser`(ii) (`eq_axialMinimiser`). -/
theorem axialMinimiser_eq_restrict_extend (H₁ : MinimalOrbit hr D W₁ hG a₀v a₁v B₃)
    (H : MinimalOrbit hr D W hG a₀v a₁v B₃) (hRM : 2 * S.L ≤ R * S.L ^ e)
    (hW₁ : D.HasCollar W₁) (hW : D.HasCollar W) (hWW : W ⊆ W₁) (ha₁ : 0 ≤ a₁v)
    (hV : IsRegularData hr D W₁ V a₁v) :
    axialMinimiser hr D W hG 𝔱 a₀v a₁v V =
      restrict W ((axialMinimiser hr D W₁ hG 𝔱 a₀v a₁v V).extend V.background) := by
  have hWL := hW.containsLayerBlocks hRM
  have hW₁L := hW₁.containsLayerBlocks hRM
  obtain ⟨hmin, hax⟩ := axialMinimiser_isMinimal_isAxialGaugeOn (𝔱 := 𝔱) hRM hW₁L
    hW₁.containsΩOneBonds H₁ ha₁ hV
  exact (eq_axialMinimiser hRM hWL hW.containsΩOneBonds H ha₁
    (hV.of_forall_mem_Ω_iff (fun _ _ _ ↦ Iff.rfl) hWW)
    (H₁.isMinimal_restrict_extend H.criticalOrbit hRM hW₁ hW hWW hWL ha₁ le_rfl hV hmin)
    (hax.restrict_extend hW.Ω_one_subset)).symm

end AxialMinimiser

end CoreLean.WilsonLoop
