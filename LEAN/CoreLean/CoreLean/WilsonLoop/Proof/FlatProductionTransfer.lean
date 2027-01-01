module

public import CoreLean.WilsonLoop.Proof.InductiveStepAssembly

/-!
# Production transferred from the flat witness — [WL] `prop:old-regions`(ii)

[WL] (`Continuum Limit Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex`) bounds the production of
the regular groups of a term with large-field regions by that of the term `ℓ₀` without them: the
regular groups are among the groups of `ℓ₀`, with the same data, and satisfy
`eq:production-clause` and `eq:species-production` with the constants of `ℓ₀`
(`prop:old-regions`(ii)).  The first part of this file transfers the sums of the weights
`e^{ν σ(W) + ν_e ext(W)} S_W ℓ_W` along `FullDressedLoopForm.RegularPartIn`, for an arbitrary
multiplier `w(W)` in the place of `e^{θ(W)}`.  The second part splits the conclusion of
`thm:inductive-step` at one new term into the flat case and the case with large-field regions.

## Main statements

* `FullDressedLoopForm.RegularPartIn.tsum_mul_madeWeight_le`: the comparison of the two sums, for
  every set of groups and every multiplier.
* `FullDressedLoopForm.RegularPartIn.tsum_mul_madeWeight_le_productionBound`, with its versions
  for the cross and the wrapping species: the bounds of the flat form at every step `j ≤ k`, for a
  multiplier at most `e^{θ₀(W)}`, with `θ₀` the exponent of the flat form.
* `InductiveStepData.exists_newForm_iff_flat_and_attached`: the conclusion of the inductive step
  at one new term is the existence of a new form on a flat term, and on the other terms that of a
  new form whose regular part lies in a new form at a flat term.
* `TubeSetting.newLoopFor_iff_flat_and_attached`: the same under the quantifiers of
  `thm:inductive-step`, with one family of constants and one stopping bound for both cases.

## Implementation notes

`RegularPartIn` does not compare the exponents `θ` of the two forms, so the bounds ask for a
domination of the multiplier by the exponential of the flat form.  For forms with the choice
`θ(W) = ν σ(W)/16` of `sec:assembly` it holds with equality (`RegularPartIn.θ_eq`), and
`HasNewFlatRegularPart.tsum_mul_madeWeight_le` states the bound with this exponent, which reads
nothing of the form on the term with large-field regions but its regular part.

## References

* [WL] `prop:old-regions`(ii), `eq:production-clause`, `eq:species-production`,
  `thm:inductive-step`, `prop:interior-groups`, `sec:assembly`, `app:constants`.
-/

@[expose] public section

open scoped ENNReal

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ} {G : GaugeGroup N}

/-! ### Transfer of the production weights -/

namespace FullDressedLoopForm.RegularPartIn

variable {C : CubeSystem} {Λ : ℝ} {k : ℕ} {t t₀ : CoreTerm C G k} {κ : Type*} [DecidableEq κ]
  {d : κ → ℕ} {γ : κ → List (Bond C.size)} {F : FullDressedLoopForm t γ (d := d)}
  {F₀ : FullDressedLoopForm t₀ γ (d := d)}

/-- Regular parts compose ([WL] `prop:old-regions`(ii), the induction on the step). -/
theorem trans {t₁ : CoreTerm C G k} {F₁ : FullDressedLoopForm t₁ γ (d := d)}
    (h : F.RegularPartIn F₀) (h₀ : F₀.RegularPartIn F₁) : F.RegularPartIn F₁ where
  regularGroups_subset := h.regularGroups_subset.trans h₀.regularGroups_subset
  insertion_eq W hW := (h.insertion_eq W hW).trans (h₀.insertion_eq W (h.regularGroups_subset hW))
  subtracted_eq W hW :=
    (h.subtracted_eq W hW).trans (h₀.subtracted_eq W (h.regularGroups_subset hW))
  perInsertionCoeff_eq W hW :=
    (h.perInsertionCoeff_eq W hW).trans (h₀.perInsertionCoeff_eq W (h.regularGroups_subset hW))
  madeSize_eq W hW := (h.madeSize_eq W hW).trans (h₀.madeSize_eq W (h.regularGroups_subset hW))

variable (c : DressedLoopConstants Λ) (h : F.RegularPartIn F₀)

include h

/-- The factor `e^{ν σ(W) + ν_e ext(W)} S_W ℓ_W` of [WL] `eq:production-clause` is the same in
the two forms at a regular group (`prop:old-regions`(ii)).  The exponents `θ` do not enter. -/
theorem madeWeight_eq {W : TermGroup C γ t.label.ord_le} (hW : W ∈ F.regularGroups) :
    F.madeWeight c W = F₀.madeWeight c W := by
  rw [madeWeight, madeWeight, h.madeSize_eq W hW]

/-- **The production of the regular groups is at most that of the flat form** ([WL]
`prop:old-regions`(ii)), over the groups of any set `P` and with any multiplier `w`. -/
theorem tsum_mul_madeWeight_le (P : Set (TermGroup C γ t.label.ord_le))
    (w : TermGroup C γ t.label.ord_le → ℝ≥0∞) :
    ∑' W, (F.regularGroups ∩ P).indicator (fun W ↦ w W * F.madeWeight c W) W ≤
      ∑' W, (F₀.regularGroups ∩ P).indicator (fun W ↦ w W * F₀.madeWeight c W) W := by
  refine tsum_le_tsum (Set.indicator_le' (fun W hW ↦ ?_) fun _ _ ↦ zero_le)
  have hW₀ : W ∈ F₀.regularGroups ∩ P := ⟨h.regularGroups_subset hW.1, hW.2⟩
  rw [Set.indicator_of_mem hW₀, h.madeWeight_eq c hW.1]

/-- The comparison with the full weight of the flat form, for a multiplier at most `e^{θ₀(W)}`
on the groups of the sum and a set `B` of groups of the flat form containing them. -/
theorem tsum_mul_madeWeight_le_productionMadeWeight {P B : Set (TermGroup C γ t.label.ord_le)}
    (hB : F₀.regularGroups ∩ P ⊆ B) {w : TermGroup C γ t.label.ord_le → ℝ≥0∞}
    (hw : ∀ W ∈ F.regularGroups, W ∈ P → w W ≤ ENNReal.ofReal (Real.exp (F₀.θ W))) :
    ∑' W, (F.regularGroups ∩ P).indicator (fun W ↦ w W * F.madeWeight c W) W ≤
      ∑' W, B.indicator (F₀.productionMadeWeight c) W := by
  refine tsum_le_tsum (Set.indicator_le' (fun W hW ↦ ?_) fun _ _ ↦ zero_le)
  rw [Set.indicator_of_mem (hB ⟨h.regularGroups_subset hW.1, hW.2⟩), h.madeWeight_eq c hW.1]
  exact mul_le_mul_left (hw W hW.1 hW.2) _

variable {c} [Fintype κ] {π : ∀ c, UnitaryRep G (d c)} {bs : ℕ → DressedLoopBounds} {a : ℂ}
  {hG : G.LieInput} (h₀ : F₀.IsFullyDressed π c bs a hG) (hZ : t₀.label.NoLargeFields)
  {w : TermGroup C γ t.label.ord_le → ℝ≥0∞}
  (hw : ∀ W ∈ F.regularGroups, w W ≤ ENNReal.ofReal (Real.exp (F₀.θ W)))

include h₀ hZ hw

/-- **[WL] `eq:production-clause` for the regular groups of any term, with the flat bound**
(`prop:old-regions`(ii)): at every step `j ≤ k`, every traversal and every cube of `π_j`, for a
multiplier at most `e^{θ₀(W)}`, with `θ₀` the exponent of the flat form, which may be any choice
in the interval of `def:dressed-loop`(i). -/
theorem tsum_mul_madeWeight_le_productionBound (j : ℕ) (hj : j ≤ k) (p) :
    ∑' W, (F.regularGroups ∩ {W | W.IsMadeAtStep j (hj.trans t.label.ord_le) p}).indicator
      (fun W ↦ w W * F.madeWeight c W) W ≤ ENNReal.ofReal (bs j).productionBound := by
  refine le_trans ?_ (h₀.tsum_madeWeight_le hZ j hj p)
  refine h.tsum_mul_madeWeight_le_productionMadeWeight c ?_ fun W hW _ ↦ hw W hW
  exact fun _ hW ↦ ⟨F₀.regularGroups_subset hW.1, hW.2⟩

/-- The cross part of [WL] `eq:species-production` for the regular groups of any term, with the
flat bound (`prop:old-regions`(ii)) and a multiplier at most `e^{θ₀(W)}`. -/
theorem tsum_mul_madeWeight_le_crossProductionBound (j : ℕ) (hj : j ≤ k) (p) :
    ∑' W, (F.regularGroups ∩
        {W | W.2.IsCross ∧ W.IsMadeAtStep j (hj.trans t.label.ord_le) p}).indicator
      (fun W ↦ w W * F.madeWeight c W) W ≤ ENNReal.ofReal (bs j).crossProductionBound := by
  refine le_trans ?_ (h₀.tsum_madeWeight_cross_le hZ j hj p)
  refine h.tsum_mul_madeWeight_le_productionMadeWeight c ?_ fun W hW _ ↦ hw W hW
  exact fun _ hW ↦ ⟨⟨hW.1.1, hW.1.2, hW.2.1⟩, hW.2.2⟩

/-- The wrapping part of [WL] `eq:species-production` for the regular groups of any term, with
the flat bound (`prop:old-regions`(ii)) and a multiplier at most `e^{θ₀(W)}`. -/
theorem tsum_mul_madeWeight_le_wrapProductionBound (j : ℕ) (hj : j ≤ k) (p) :
    ∑' W, (F.regularGroups ∩ {W | (¬W.2.IsCross ∧ ¬W.Embeds) ∧
        W.IsMadeAtStep j (hj.trans t.label.ord_le) p}).indicator
      (fun W ↦ w W * F.madeWeight c W) W ≤ ENNReal.ofReal (bs j).wrapProductionBound := by
  refine le_trans ?_ (h₀.tsum_madeWeight_wrapping_le hZ j hj p)
  refine h.tsum_mul_madeWeight_le_productionMadeWeight c ?_ fun W hW _ ↦ hw W hW
  exact fun _ hW ↦ ⟨⟨hW.1.1, hW.1.2, hW.2.1⟩, hW.2.2⟩

end FullDressedLoopForm.RegularPartIn

variable [CompactSpace G.carrier] [NeZero N]

/-! ### The two cases of the inductive step -/

namespace ParameterConstants.ChainRunSetting.InductiveStepData

variable {L : ℕ} [NeZero L] {PC : ParameterConstants L} {P : ZeroCouplingSetting G L} {eMc : ℕ}
  {O : OldTestsConstants} {Hc : HistoryPlaquetteConstants} {Z : PC.ChainRunSetting G P eMc O Hc}
  {Λstar : ℝ} {γs : StoppingCouplingBound} {c : DressedRunConstants Λstar PC.A₁ PC.p₀} {q : ℕ}
  {E : Ensemble (Z.setting.cubeSystem.cellNum (Z.setting.K - q)) G} {n : ℕ} {h : n + 1 ≤ Z.k}

section

variable {D : Z.InductiveStepData Λstar γs c q E n h} {F : D.NewForm}

/-- **The production of the regular groups of the new term at every step `j ≤ n + 1`** ([WL]
`prop:old-regions`(ii), `eq:production-clause`): a form with a flat witness at the new step has
the bounds of the run for its regular groups, for a multiplier at most `e^{ν σ(W)/16}`, the
exponential which `sec:assembly` fixes at production.  The form itself need not be in the
strong class. -/
theorem HasNewFlatRegularPart.tsum_mul_madeWeight_le (hF : D.HasNewFlatRegularPart F)
    {w : TermGroup Z.setting.cubeSystem (Z.setting.loopPath D.isLevel.le E)
      D.newTerm.label.ord_le → ℝ≥0∞}
    (hw : ∀ W ∈ F.regularGroups, w W ≤ ENNReal.ofReal (Real.exp (c.ν * W.2.size / 16)))
    (j : ℕ) (hj : j ≤ n + 1) (p) :
    ∑' W, (F.regularGroups ∩
        {W | W.IsMadeAtStep j (hj.trans D.newTerm.label.ord_le) p}).indicator
      (fun W ↦ w W * F.madeWeight c.toDressedLoopConstants W) W ≤
        ENNReal.ofReal (Z.setting.runBounds c Z.run.x E j).productionBound := by
  obtain ⟨i, hi, F₀, hF₀, hreg⟩ := hF
  refine hreg.tsum_mul_madeWeight_le_productionBound hF₀.isFullyDressed.toIsFullyDressed hi
    (fun W hW ↦ ?_) j hj p
  rw [hF₀.isFullyDressed.hasProductionTheta W (hreg.regularGroups_subset hW).1]
  exact hw W hW

end

variable (D : Z.InductiveStepData Λstar γs c q E n h)

/-- **The two cases of the inductive step at one new term** ([WL] `thm:inductive-step`,
`prop:old-regions`(ii)).  On a flat term a new form is its own witness, so that only its existence
is left; on the other terms the flat term and its form have to be found with the new form. -/
theorem exists_newForm_iff_flat_and_attached :
    (∃ F, D.IsNewForm F ∧ D.HasNewFlatRegularPart F) ↔
      (D.newTerm.label.NoLargeFields → ∃ F, D.IsNewForm F) ∧
      (¬D.newTerm.label.NoLargeFields →
        ∃ p, (D.withNewIndex p).newTerm.label.NoLargeFields ∧
          ∃ F₀, (D.withNewIndex p).IsNewForm F₀ ∧
            ∃ F, D.IsNewForm F ∧ F.RegularPartIn F₀) := by
  refine ⟨fun ⟨F, hF, p, hp, F₀, hF₀, hreg⟩ ↦
    ⟨fun _ ↦ ⟨F, hF⟩, fun _ ↦ ⟨p, hp, F₀, hF₀, F, hF, hreg⟩⟩, fun ⟨hflat, hatt⟩ ↦ ?_⟩
  by_cases hD : D.newTerm.label.NoLargeFields
  · obtain ⟨F, hF⟩ := hflat hD
    exact ⟨F, hF, .of_noLargeFields D hD hF⟩
  · obtain ⟨p, hp, F₀, hF₀, F, hF, hreg⟩ := hatt hD
    exact ⟨F, hF, p, hp, F₀, hF₀, hreg⟩

end ParameterConstants.ChainRunSetting.InductiveStepData

namespace ParameterConstants.TubeSetting

variable {L : ℕ} [NeZero L] {Λ : ℝ}

/-- A property of the inductive step passes to a weaker one at the same family, with the same
stopping bound and the same small `γ` ([WL] `app:constants`). -/
theorem InductiveStepAt.mono {C : PreCouplingConstants L} {P : ZeroCouplingSetting G L} {eMc : ℕ}
    {O : OldTestsConstants} {Hc : HistoryPlaquetteConstants}
    {J : DensityConstructionConstants → Prop} {c : ℝ → DressedRunConstants Λ C.A₁ C.p₀}
    {Φ Ψ : InductiveStepProperty C P eMc O Hc Λ} (hΦ : InductiveStepAt C P eMc O Hc Λ J c Φ)
    (hΦΨ : ∀ {γ : ℝ} {hγ : C.IsSmallCoupling γ}
      {Z : (C.toParameterConstants γ hγ).ChainRunSetting G P eMc O Hc} {q : ℕ}
      {E : Ensemble (Z.setting.cubeSystem.cellNum (Z.setting.K - q)) G} {n : ℕ} {h : n + 1 ≤ Z.k}
      {γs : StoppingCouplingBound} {c : DressedRunConstants Λ C.A₁ C.p₀}
      (D : Z.InductiveStepData Λ γs c q E n h), Φ D → Ψ D) :
    InductiveStepAt C P eMc O Hc Λ J c Ψ :=
  let ⟨γs, hs⟩ := hΦ
  ⟨γs, hs.mono fun _ hs hγ Z hZ q E n h D ↦ hΦΨ D (hs hγ Z hZ q E n h D)⟩

/-- **The two cases of [WL] `thm:inductive-step` with common constants**: one nondecreasing
family `c`, and for it one stopping bound `γ_♯` and one range of small `γ`, serve the flat terms
and the terms with large-field regions, as in `app:constants`. -/
theorem newLoopFor_iff_flat_and_attached {C : PreCouplingConstants L}
    {P : ZeroCouplingSetting G L} {eMc : ℕ} {O : OldTestsConstants}
    {Hc : HistoryPlaquetteConstants} {J : DensityConstructionConstants → Prop} :
    NewLoopFor C P eMc O Hc Λ J ↔
      ∃ c : ℝ → DressedRunConstants Λ C.A₁ C.p₀, MonotoneOn c (Set.Ici 0) ∧
        InductiveStepAt C P eMc O Hc Λ J c fun D ↦
          (D.newTerm.label.NoLargeFields → ∃ F, D.IsNewForm F) ∧
          (¬D.newTerm.label.NoLargeFields →
            ∃ p, (D.withNewIndex p).newTerm.label.NoLargeFields ∧
              ∃ F₀, (D.withNewIndex p).IsNewForm F₀ ∧
                ∃ F, D.IsNewForm F ∧ F.RegularPartIn F₀) := by
  refine exists_congr fun c ↦ and_congr_right fun _ ↦ ⟨fun h ↦ h.mono fun D ↦ ?_,
    fun h ↦ h.mono fun D ↦ ?_⟩
  exacts [D.exists_newForm_iff_flat_and_attached.1, D.exists_newForm_iff_flat_and_attached.2]

end ParameterConstants.TubeSetting

end CoreLean.WilsonLoop
