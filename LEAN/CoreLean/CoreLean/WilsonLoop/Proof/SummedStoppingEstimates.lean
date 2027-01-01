module

public import CoreLean.WilsonLoop.Proof.StoppingTermSteps
public import CoreLean.WilsonLoop.Proof.SummedTermBounds
public import CoreLean.WilsonLoop.Proof.TwoRunTermSteps

/-!
# The estimates at the stopping step and on two runs from the summed loop

[WL] `thm:uniform-bound`, `thm:cauchy` and `prop:nonvanishing` read the labelled terms at the
stopping step only through their masses `Z_ℓ` and their numerators `Z_ℓ ⟨Ŵ_ℓ⟩_ℓ`, and through the
bounds of the loops (`lem:term-bound`).  A summed loop has the numerators of the carried loop, so
the bounds of `lem:term-bound` for a summed loop
(`ZeroCouplingSetting.WLConstruction.HasSummedTermBounds`) serve in the place of those for the
carried loop: the weight of the large-field terms, the matching of two runs and the bounds of the
young pairs are those of the terms with the carried loop.  The bounds of the young pairs are taken
as they are (`ZeroCouplingSetting.WLConstruction.HasPairBounds`); their own proof reads the carried
loop on the terms keyed by their histories, which are finer than the labels.

The replacement of the loop is an operation on any labelled terms (`StoppingTerms.replaceLoop`).  It
changes neither the terms, the labels and the masses, nor the numerators, hence none of the
statements which read only these (`StoppingTerms.HasMatchedPairBounds.replaceLoop`).

## Main definitions

* `StoppingTerms.LoopReplacement T`: a loop with the term expectations of the loop of `T` on the
  terms of positive weight, and its form on `ℓ₀`; `StoppingTerms.replaceLoop`: `T` with this loop.
* `ZeroCouplingSetting.WLConstruction.summedStoppingTermsSucc`: the labelled terms of run B with a
  summed loop, typed at the step `K' + 1`.

## Main statements

* `StoppingTerms.termNumerator_replaceLoop`: the numerators do not change.
* `ZeroCouplingSetting.WLConstruction.hasMatchedPairBounds_summedStoppingTerms`: the matching and
  the pair bounds of two runs pass from the carried loops to the summed loops.
* `ZeroCouplingSetting.WLConstruction.HasStoppingValue.hasStoppingEstimates_of_summed`,
  `ZeroCouplingSetting.WLConstruction.HasStoppingValue.hasTwoRunTermBounds_of_summed`: the estimates
  at the stopping step and the bounds on two runs from the bounds of the summed loops.
* `exists_eventually_hasStoppingEstimates_hasTwoRunTermBounds_of_hasDensities`: both for every
  construction of [WL] with the densities of the Core.

## References

* [WL] `thm:stopping-identity`, `lem:term-bound`, `prop:large-field-weight`, `thm:uniform-bound`,
  `lem:matched-decomposition`, `thm:lf-comparison`, `sec:cauchy-proof`, `thm:cauchy`,
  `prop:nonvanishing`, `app:constants`.
* Supplement `S-prop:ensemble-operation`.
-/

@[expose] public section

noncomputable section

open scoped NNReal Topology

namespace CoreLean

namespace WilsonLoop

/-! ### Labelled terms with another loop -/

namespace StoppingTerms

variable {W W' : ℂ} {L K' : ℕ}

/-- **Another loop on labelled terms with the same weighted expectations** ([WL]
`thm:stopping-identity`, `eq:term-expectation`): measurable functions on the terms of `T` with
`w_ℓ ⟨Ŵ'_ℓ⟩_ℓ = w_ℓ ⟨Ŵ_ℓ⟩_ℓ` on every term, and the form
`e^{E_const} [∏ᵢ f^{(i)} + ∑_{𝔅 ≠ ∅} Q(𝔅) w(𝔅)]` of the new loop on the support of `ℓ₀`. -/
structure LoopReplacement (T : StoppingTerms W L K') where
  /-- The new loop. -/
  loop : ∀ ℓ, (T.expansion.term ℓ).Field → ℂ
  measurable_loop : ∀ ℓ, Measurable (loop ℓ)
  /-- The constant `E_const` of the new loop on `ℓ₀`. -/
  loopConstant : ℂ
  /-- The leading words of the new loop on `ℓ₀`. -/
  leadingWord : (T.expansion.term T.trivialTerm).Field → ℂ
  /-- The sum over the nonempty families of the new loop on `ℓ₀`. -/
  familySum : (T.expansion.term T.trivialTerm).Field → ℂ
  /-- The weighted expectations are those of the loop of `T`. -/
  weight_smul_expect_eq : ∀ ℓ, T.expansion.weight ℓ • (T.expansion.term ℓ).expect (loop ℓ) =
    T.expansion.weight ℓ • T.value ℓ
  /-- The form of the new loop on the support of `ℓ₀`. -/
  loop_trivialTerm : ∀ x, (T.expansion.term T.trivialTerm).integrand x ≠ 0 →
    loop T.trivialTerm x = Complex.exp loopConstant * (leadingWord x + familySum x)

variable (T : StoppingTerms W L K') (R : T.LoopReplacement)

/-- **The labelled terms with another loop** (`LoopReplacement`): the same terms, labels and grids,
and the identity of [WL] `eq:stopping-identity` with the new loop. -/
def replaceLoop : StoppingTerms W L K' :=
  { T with
    dressedLoop := R.loop
    measurable_dressedLoop := R.measurable_loop
    loopConstant := R.loopConstant
    leadingWord := R.leadingWord
    familySum := R.familySum
    eq_tsum := T.eq_tsum.trans (tsum_congr fun ℓ ↦ (R.weight_smul_expect_eq ℓ).symm)
    dressedLoop_trivialTerm := R.loop_trivialTerm }

@[simp]
theorem expansion_replaceLoop : (T.replaceLoop R).expansion = T.expansion :=
  rfl

@[simp]
theorem trivialTerm_replaceLoop : (T.replaceLoop R).trivialTerm = T.trivialTerm :=
  rfl

@[simp]
theorem cubeSystem_replaceLoop : (T.replaceLoop R).cubeSystem = T.cubeSystem :=
  rfl

@[simp]
theorem label_replaceLoop : (T.replaceLoop R).label = T.label :=
  rfl

@[simp]
theorem mass_replaceLoop (ℓ : T.expansion.Index) : (T.replaceLoop R).mass ℓ = T.mass ℓ :=
  rfl

@[simp]
theorem totalMass_replaceLoop : (T.replaceLoop R).totalMass = T.totalMass :=
  rfl

/-- **The numerators `Z_ℓ ⟨Ŵ_ℓ⟩_ℓ` do not change with the loop** ([WL] `eq:term-expectation`). -/
@[simp]
theorem termNumerator_replaceLoop (ℓ : T.expansion.Index) :
    (T.replaceLoop R).termNumerator ℓ = T.termNumerator ℓ :=
  ((T.replaceLoop R).termNumerator_eq_totalMass_mul ℓ).trans <|
    (congrArg ((T.totalMass : ℂ) * ·) (R.weight_smul_expect_eq ℓ)).trans
      (T.termNumerator_eq_totalMass_mul ℓ).symm

/-- The terms with another loop, at a step `K'' = K'` (`castStep`), are those at `K''` with another
loop. -/
theorem exists_castStep_replaceLoop {K'' : ℕ} (h : K' = K'') :
    ∃ R' : (T.castStep h).LoopReplacement,
      (T.replaceLoop R).castStep h = (T.castStep h).replaceLoop R' := by
  subst h
  exact ⟨R, rfl⟩

/-! #### Two runs -/

variable (A : StoppingTerms W L K') (B : StoppingTerms W' L (K' + 1))
  (RA : A.LoopReplacement) (RB : B.LoopReplacement)

variable {A B} in
/-- A matching of two runs is a matching of the runs with other loops: it reads the labels. -/
def Matching.replaceLoop (M : A.Matching B) : (A.replaceLoop RA).Matching (B.replaceLoop RB) where
  toFun := M
  injective' := M.injective
  label_agree' := M.label_agree
  map_trivialTerm' := M.map_trivialTerm
  Z_one_eq_empty' := M.Z_one_eq_empty

/-- The numerators of the runs with other loops, divided by a constant. -/
theorem termNumerator_smulMeasure_replaceLoop (c : ℝ≥0) (hc : c ≠ 0) (ℓ : T.expansion.Index) :
    ((T.replaceLoop R).smulMeasure c hc).termNumerator ℓ =
      (T.smulMeasure c hc).termNumerator ℓ :=
  ((T.replaceLoop R).termNumerator_smulMeasure c hc ℓ).trans <|
    (congrArg (((c : ℝ) : ℂ) * ·) (T.termNumerator_replaceLoop R ℓ)).trans
      (T.termNumerator_smulMeasure c hc ℓ).symm

/-- The bound of the pair of the terms `ℓ₀` does not see the loops, only the numerators. -/
theorem trivialPairBound_replaceLoop_iff {cA cB : ℝ≥0} (hA : cA ≠ 0) (hB : cB ≠ 0) {r : ℝ} :
    ((A.replaceLoop RA).smulMeasure cA hA).TrivialPairBound
        ((B.replaceLoop RB).smulMeasure cB hB) r ↔
      (A.smulMeasure cA hA).TrivialPairBound (B.smulMeasure cB hB) r :=
  Eq.to_iff <| congrArg (· ≤ r * ((A.smulMeasure cA hA).totalMass +
    (B.smulMeasure cB hB).totalMass)) <| congrArg (_ + ‖·‖) <| congrArg₂ (· - ·)
      (B.termNumerator_smulMeasure_replaceLoop RB cB hB B.trivialTerm)
      (A.termNumerator_smulMeasure_replaceLoop RA cA hA A.trivialTerm)

variable {A B} in
/-- The bound of the young pairs does not see the loops, only the numerators. -/
theorem Matching.youngPairBound_replaceLoop_iff (M : A.Matching B) {cA cB : ℝ≥0} (hA : cA ≠ 0)
    (hB : cB ≠ 0) {m : ℕ} {r : ℝ} :
    ((M.replaceLoop RA RB).smulMeasure hA hB).YoungPairBound m r ↔
      (M.smulMeasure hA hB).YoungPairBound m r := by
  refine Eq.to_iff (congrArg (· ≤ r * ((A.smulMeasure cA hA).totalMass +
    (B.smulMeasure cB hB).totalMass)) (congrArg (fun f ↦ ∑' ℓ, (A.youngSet m).indicator f ℓ)
      (funext fun ℓ ↦ congrArg₂ (· + ·) rfl (congrArg norm (congrArg₂ (· - ·) ?_ ?_)))))
  · exact B.termNumerator_smulMeasure_replaceLoop RB cB hB (M ℓ)
  · exact A.termNumerator_smulMeasure_replaceLoop RA cA hA ℓ

variable {A B} in
/-- Matched terms with pair bounds keep them when the loops are replaced. -/
theorem HasMatchedPairBounds.replaceLoop {m : ℕ} {r : ℝ} (h : A.HasMatchedPairBounds B m r) :
    (A.replaceLoop RA).HasMatchedPairBounds (B.replaceLoop RB) m r := by
  obtain ⟨hsh, M, e, he, hM, cA, cB, hA, hB, h₀, hy⟩ := h
  exact ⟨hsh, M.replaceLoop RA RB, e, he, hM, cA, cB, hA, hB,
    (trivialPairBound_replaceLoop_iff A B RA RB hA hB).2 h₀,
    (M.youngPairBound_replaceLoop_iff RA RB hA hB).2 hy⟩

end StoppingTerms

/-! ### The terms of a run with a summed loop -/

section Tube

open MeasureTheory

open scoped ENNReal

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N] {L : ℕ}
  {PC : ParameterConstants L} (S : PC.TubeSetting) (𝔇 : RunData S.cubeSystem G)
  (β : ℕ → (ℕ → ℝ) → ℝ) (x : ℕ → ℝ) (W : GField G (S.cubeSystem.cellNum 0) → ℂ)
  (hW : Measurable W) (n : ℕ) (hn : n ≤ S.k) (κ : ℂ)
  (hfin : (S.historyDensity 𝔇 β x n hn).totalMass ≠ ∞)
  (hB : ∃ B, ∀ i y, ‖S.carriedLoop 𝔇 β x W hW n hn i y‖ ≤ B)
  (D : S.SummedStoppingTermsData 𝔇 β x W hW n hn κ) (D' : S.StoppingTermsData 𝔇 β x W hW n hn κ)

/-- **The terms with the summed loop are the terms with the carried loop, with another loop**
(`StoppingTerms.replaceLoop`; [WL] `eq:term-expectation`, Supplement `S-prop:ensemble-operation`),
for any data `D'` of the carried loop on `ℓ₀`. In particular the terms, the labels, the masses and
the numerators of the two families are the same (`StoppingTerms.expansion_replaceLoop`,
`label_replaceLoop`, `mass_replaceLoop`, `totalMass_replaceLoop`, `termNumerator_replaceLoop`). -/
theorem ParameterConstants.TubeSetting.exists_summedStoppingTerms_eq_replaceLoop :
    ∃ R : (S.stoppingTerms 𝔇 β x W hW n hn κ hfin hB D').LoopReplacement,
      S.summedStoppingTerms 𝔇 β x W hW n hn κ hfin hB D =
        (S.stoppingTerms 𝔇 β x W hW n hn κ hfin hB D').replaceLoop R :=
  ⟨{ loop := (S.summedStoppingTerms 𝔇 β x W hW n hn κ hfin hB D).dressedLoop
     measurable_loop := (S.summedStoppingTerms 𝔇 β x W hW n hn κ hfin hB D).measurable_dressedLoop
     loopConstant := D.loopConstant
     leadingWord := D.leadingWord
     familySum := D.familySum
     weight_smul_expect_eq := S.weight_smul_expect_summedLoop 𝔇 β x W hW n hn κ hfin hB D
     loop_trivialTerm := D.loop_trivialTerm }, rfl⟩

end Tube

namespace ZeroCouplingSetting.WLConstruction

variable {N : ℕ} {G : GaugeGroup N} [NeZero N] [CompactSpace G.carrier] {L : ℕ} [NeZero L]
  {P : ZeroCouplingSetting G L} {T : TermConstants} (w : P.WLConstruction T)
  {gbar : ℝ} (hg : 0 < gbar) (hle : gbar ≤ w.rg.constants.γ₀)

/-- Data of the carried loop on `ℓ₀` exist for every run of a construction
(`TubeSetting.rawStoppingTermsData`). -/
instance {mT q K : ℕ} (hK : w.rg.stoppingIndex gbar q ≤ K) (E : Ensemble (2 * L ^ (mT + q)) G) :
    Nonempty (w.StoppingTermsData hg hle hK E) :=
  ⟨ParameterConstants.TubeSetting.rawStoppingTermsData _ _ _ _ _ _ _ _ _⟩

/-- **The labelled terms of run B with a summed loop** ([WL] `sec:two-runs`): the terms of the run
of the target `(K + 1, ḡ)` at its stopping step (`summedStoppingTerms`), typed at the step `K' + 1`
of run B for the stopping step `K' = K - j_q` of run A, as `stoppingTermsSucc`. -/
def summedStoppingTermsSucc {mT q K : ℕ} (hmq : 1 ≤ mT + q) (hK : w.rg.stoppingIndex gbar q ≤ K)
    (E : Ensemble (2 * L ^ (mT + q)) G)
    (D : w.SummedStoppingTermsData hg hle (hK.trans K.le_succ) E) :
    StoppingTerms (w.stoppingValue hg hle (hK.trans K.le_succ) E) L
      (K - w.rg.stoppingIndex gbar q + 1) :=
  (w.summedStoppingTerms hg hle hmq (hK.trans K.le_succ) E D).castStep
    (Nat.sub_add_comm (m := 1) hK)

variable {mT q K : ℕ} (hmq : 1 ≤ mT + q) (hK : w.rg.stoppingIndex gbar q ≤ K)
  (E : Ensemble (2 * L ^ (mT + q)) G)

/-- The terms of the run of a construction with a summed loop are those of `stoppingTerms` with
another loop (`TubeSetting.exists_summedStoppingTerms_eq_replaceLoop`). -/
theorem exists_summedStoppingTerms_eq_replaceLoop (D : w.SummedStoppingTermsData hg hle hK E)
    (D' : w.StoppingTermsData hg hle hK E) :
    ∃ R : (w.stoppingTerms hg hle hmq hK E D').LoopReplacement,
      w.summedStoppingTerms hg hle hmq hK E D =
        (w.stoppingTerms hg hle hmq hK E D').replaceLoop R :=
  ParameterConstants.TubeSetting.exists_summedStoppingTerms_eq_replaceLoop
    _ _ _ _ _ _ _ _ _ _ _ D D'

/-- The terms of run B with a summed loop are those of `stoppingTermsSucc` with another loop. So
they have the same labels, masses and numerators (`StoppingTerms.termNumerator_replaceLoop`; [WL]
`eq:term-expectation`). -/
theorem exists_summedStoppingTermsSucc_eq_replaceLoop
    (D : w.SummedStoppingTermsData hg hle (hK.trans K.le_succ) E)
    (D' : w.StoppingTermsData hg hle (hK.trans K.le_succ) E) :
    ∃ R : (w.stoppingTermsSucc hg hle hmq hK E D').LoopReplacement,
      w.summedStoppingTermsSucc hg hle hmq hK E D =
        (w.stoppingTermsSucc hg hle hmq hK E D').replaceLoop R := by
  obtain ⟨R, hR⟩ :=
    w.exists_summedStoppingTerms_eq_replaceLoop hg hle hmq (hK.trans K.le_succ) E D D'
  rw [summedStoppingTermsSucc, hR]
  exact StoppingTerms.exists_castStep_replaceLoop _ R _

variable {w hg hle}

/-- **The matching and the pair bounds of two runs pass to the summed loops** ([WL]
`lem:matched-decomposition`, `thm:lf-comparison`, `prop:stopping-shells`): they read the labels, the
masses and the numerators of the terms, which are those of the terms with the carried loops. -/
theorem hasMatchedPairBounds_summedStoppingTerms {DA : w.StoppingTermsData hg hle hK E}
    {DB : w.StoppingTermsData hg hle (hK.trans K.le_succ) E} {m : ℕ} {r : ℝ}
    (h : (w.stoppingTerms hg hle hmq hK E DA).HasMatchedPairBounds
      (w.stoppingTermsSucc hg hle hmq hK E DB) m r)
    (SA : w.SummedStoppingTermsData hg hle hK E)
    (SB : w.SummedStoppingTermsData hg hle (hK.trans K.le_succ) E) :
    (w.summedStoppingTerms hg hle hmq hK E SA).HasMatchedPairBounds
      (w.summedStoppingTermsSucc hg hle hmq hK E SB) m r := by
  obtain ⟨RA, hA⟩ := w.exists_summedStoppingTerms_eq_replaceLoop hg hle hmq hK E SA DA
  obtain ⟨RB, hB⟩ := w.exists_summedStoppingTermsSucc_eq_replaceLoop hg hle hmq hK E SB DB
  rw [hA, hB]
  exact h.replaceLoop RA RB

variable {Λstar : ℝ}

/-- [WL] `prop:large-field-weight` for the terms with any summed loop
(`largeFieldWeight_summedStoppingTerms_iff`). -/
theorem HasLargeFieldWeight.summedStoppingTerms {Bh : ℝ} (hC : w.HasLargeFieldWeight Bh)
    (mT q : ℕ) (hmq : 1 ≤ mT + q) : ∃ δ : ℝ → ℝ, (∀ g, 0 ≤ δ g) ∧
      Filter.Tendsto δ (𝓝[>] 0) (𝓝 0) ∧
      ∀ (g : ℝ) (hg : 0 < g) (hle : g ≤ w.rg.constants.γ₀) (E : Ensemble (2 * L ^ (mT + q)) G),
        w.rg.constants.qsharp E.repConst g ≤ q →
        ∀ (K : ℕ) (hK : w.rg.stoppingIndex g q < K) (D : w.SummedStoppingTermsData hg hle hK.le E),
          (w.summedStoppingTerms hg hle hmq hK.le E D).LargeFieldWeight Bh (δ g) := by
  obtain ⟨δ, hδ₀, hδ, hLF⟩ := hC mT q hmq
  refine ⟨δ, hδ₀, hδ, fun g hg hle E hlevel K hK D ↦ ?_⟩
  obtain ⟨D'⟩ : Nonempty (w.StoppingTermsData hg hle hK.le E) := inferInstance
  exact (w.largeFieldWeight_summedStoppingTerms_iff hg hle hmq hK.le E D D').2
    (hLF g hg hle E hlevel K hK D')

/-- **The estimates at the stopping step from the bounds of the summed loops** ([WL] §8,
`thm:stopping-identity`): the value of the identity (`HasStoppingValue`, `eq:two-integrals`), the
bounds of the terms with a summed loop (`HasSummedTermBounds`, `lem:term-bound`) and the weight of
the large-field terms (`HasLargeFieldWeight`, `prop:large-field-weight`) give
`RGConstruction.HasStoppingEstimates`. It is `HasStoppingTermEstimates.hasStoppingEstimates` with
the terms of the summed loop in the convex combination. -/
theorem HasStoppingValue.hasStoppingEstimates_of_summed (c : LargeFieldConstants)
    (hv : w.HasStoppingValue) (hB : w.HasSummedTermBounds Λstar c.weightConstant)
    (hC : w.HasLargeFieldWeight c.historyCoefficient) : w.rg.HasStoppingEstimates Λstar := by
  intro mT q hmq
  obtain ⟨Q, hQ⟩ := hB mT q hmq
  obtain ⟨δ, hδ₀, hδ, hLF⟩ := hC.summedStoppingTerms mT q hmq
  refine ⟨{ Q with
    largeFieldWeight := δ
    largeFieldWeight_nonneg := hδ₀
    tendsto_largeFieldWeight := hδ
    exists_stoppingCombination := fun g hg hle E hE hlevel K hK ↦ ?_ }⟩
  obtain ⟨D, hT, hy⟩ := hQ g hg hle E hE hlevel K hK
  have hL := hLF g hg hle E hlevel K hK D
  rw [← hv mT q hmq g hg hle K hK.le E]
  exact ⟨StoppingTerms.toStoppingCombination hT hL c.weightConstant_le_historyCoefficient,
    fun hd hf ↦ StoppingTerms.le_norm_value_trivialTerm hT (hy hd hf) hL.mass_trivialTerm_ne_zero⟩

/-- **The bounds on two runs from the bounds of the summed loops** ([WL] §9–§11): as
`HasStoppingValue.hasTwoRunTermBounds`, with the bounds of the terms with a summed loop
(`HasSummedTermBounds`, `lem:term-bound`) in the place of those of the carried loop. The weight of
the large-field terms, the matching of the terms (`HasMatchedTerms`) and the bounds of the young
pairs (`HasPairBounds`) are hypotheses on the terms with the carried loops, and pass to the summed
loops (`hasMatchedPairBounds_summedStoppingTerms`). -/
theorem HasStoppingValue.hasTwoRunTermBounds_of_summed (c : LargeFieldConstants)
    (hv : w.HasStoppingValue) (hB : w.HasSummedTermBounds Λstar c.weightConstant)
    (hC : w.HasLargeFieldWeight c.historyCoefficient) (hM : w.HasMatchedTerms Λstar)
    (hP : w.HasPairBounds Λstar) : w.rg.HasTwoRunTermBounds Λstar := by
  refine hv.hasTwoRunTermBounds_of_terms c
    (fun hmq _ hg hle _ hK E ↦ Set.range (w.summedStoppingTerms hg hle hmq hK E))
    (fun mT q hmq ↦ ?_) (fun mT q hmq ↦ ?_) fun mT q hmq g hg hle E hE hlevel ↦ ?_
  · obtain ⟨Q, hQ⟩ := hB mT q hmq
    refine ⟨Q.remainderSum, Q.insertionTotal, fun g hg hle E hE hlevel K hK ↦ ?_⟩
    obtain ⟨D, hT, -⟩ := hQ g hg hle E hE hlevel K hK
    exact ⟨_, ⟨D, rfl⟩, hT⟩
  · obtain ⟨δ, hδ, -, hLF⟩ := hC.summedStoppingTerms mT q hmq
    exact ⟨δ, hδ, fun g hg hle E hlevel K hK ↦
      Set.forall_mem_range.2 (hLF g hg hle E hlevel K hK)⟩
  · obtain ⟨S, C, c₀, ρ, k₀, hc, hρ₀, hρ₁, h⟩ :=
      hM.exists_hasMatchedPairBounds hP hmq hg hle E hE hlevel
    refine ⟨S, C, c₀, ρ, k₀, hc, hρ₀, hρ₁, fun K hK hk ↦
      Set.forall_mem_range.2 fun SA ↦ Set.forall_mem_range.2 fun SB ↦ ?_⟩
    obtain ⟨DA⟩ : Nonempty (w.StoppingTermsData hg hle hK.le E) := inferInstance
    obtain ⟨DB⟩ : Nonempty (w.StoppingTermsData hg hle (hK.le.trans K.le_succ) E) := inferInstance
    exact hasMatchedPairBounds_summedStoppingTerms hmq hK.le E (h K hK hk DA DB) SA SB

end ZeroCouplingSetting.WLConstruction

/-! ### Every construction with the densities of the Core -/

variable {N : ℕ}

/-- **The bounds of the terms with a summed loop for every construction of [WL] with the densities
of the Core** ([WL] `lem:term-bound`, `eq:nonvanishing-quantities`, from `thm:inductive-step` and
`cor:dressed-every-step` for the summed loops, `TubeSetting.exists_summedLoopFor`, whose proof is
open): beyond a threshold of the constants there is `C_w ≥ 1`, chosen before `γ_♯` and `γ`, such
that the constructions have `ZeroCouplingSetting.WLConstruction.HasSummedTermBounds` with `C_w`.

The run data are assumed to have the numbers `K_m`, beyond a bound, and `a_⋆ > 0`
(`ZeroCouplingSetting.WLConstruction.HasFixedNumbers`; Core `def:step-regions`(vi), `eq:a-star`), in
the order of `ForallFixedNumbersBeyond`; `C_w` may depend on them. -/
theorem exists_eventually_hasSummedTermBounds_of_hasDensities (G : GaugeGroup N)
    [CompactSpace G.carrier] [ConnectedSpace G.carrier] (hsimple : G.IsSimple)
    (Λstar : ℝ) (L : ℕ) [NeZero L] (hΛ : 2 ≤ Λstar) (hL : blockingThreshold Λstar ≤ L) :
    haveI := hsimple.neZero
    ForallFixedNumbersBeyond G L fun P T C eMc O Hc K p ↦ ∃ Cw : ℝ, 1 ≤ Cw ∧
      P.ForallWLConstructionsBelow T C eMc O Hc
        (fun w ↦ w.HasDensities K ∧ w.HasFixedNumbers p) (·.HasSummedTermBounds Λstar Cw) := by
  have := hsimple.neZero
  refine (ParameterConstants.TubeSetting.exists_summedLoopFor Λstar hΛ hL).mono ?_
  rintro P T C eMc O Hc K p _ ⟨hC, hs⟩
  obtain ⟨Cw, hCw, h⟩ := P.exists_forallWLConstructionsBelow_hasSummedTermBounds_of_step T C hC eMc
    O Hc hΛ hL (· = K) (· = p) hs
  exact ⟨Cw, hCw, h.mono_left fun w hw ↦ ⟨fun _ e ↦ e ▸ hw.1, fun _ e ↦ e ▸ hw.2⟩⟩

/-- **A construction of [WL] with the densities of the Core has the estimates at the stopping step
and the bounds on two runs** ([WL] §5–§11), through the summed loops: beyond a threshold of the
constants there is a bound `γ_♯¹` such that for every small `γ > 0` every construction with a bound
`γ_♯ ≤ γ_♯¹` and the densities of the Core has `RGConstruction.HasStoppingEstimates` and
`RGConstruction.HasTwoRunTermBounds`. The order of the constants is that of
`exists_eventually_hasStoppingTermEstimates_of_hasDensities`.

The run data are assumed to have the numbers `K_m`, beyond a bound, and `a_⋆ > 0`
(`ZeroCouplingSetting.WLConstruction.HasFixedNumbers`; Core `def:step-regions`(vi), `eq:a-star`), in
the order of `ForallFixedNumbersBeyond`.

Proved from the value of the identity (`eq:two-integrals`), the bounds of the terms with a summed
loop (`lem:term-bound`), the weight of the large-field terms (`prop:large-field-weight`) with the
coefficient `B_h = 2 C_w + 4`, the matching of the terms of two runs (`lem:matched-decomposition`)
and the bounds of the young pairs (`thm:lf-comparison`, `prop:stopping-shells`). -/
theorem exists_eventually_hasStoppingEstimates_hasTwoRunTermBounds_of_hasDensities
    (G : GaugeGroup N) [CompactSpace G.carrier] [ConnectedSpace G.carrier] (hsimple : G.IsSimple)
    (Λstar : ℝ) (L : ℕ) [NeZero L] (hΛ : 2 ≤ Λstar) (hOdd : Odd L)
    (hL : blockingThreshold Λstar ≤ L) :
    haveI := hsimple.neZero
    ForallFixedNumbersBeyond G L fun P T C eMc O Hc K p ↦
      P.ForallWLConstructionsBelow T C eMc O Hc
        (fun w ↦ w.HasDensities K ∧ w.HasFixedNumbers p) fun w ↦
        w.rg.HasStoppingEstimates Λstar ∧ w.rg.HasTwoRunTermBounds Λstar := by
  have := hsimple.neZero
  have h := ((((exists_eventually_hasStoppingValue_of_hasDensities G hsimple L).and
    (exists_eventually_hasMatchedTerms_of_hasDensities G hsimple Λstar L)
    ).forallFixedNumbersBeyond.and
    (exists_eventually_hasSummedTermBounds_of_hasDensities G hsimple Λstar L hΛ hL)).and
    (exists_eventually_hasLargeFieldWeight_of_hasDensities G hsimple Λstar L hΛ hOdd hL)).and
    (exists_eventually_hasPairBounds_of_hasDensities G hsimple Λstar L hΛ hOdd hL)
  exact h.mono fun P T C eMc O Hc K p _ ⟨⟨⟨⟨hv, hM⟩, Cw, hCw, hB⟩, hC⟩, hP⟩ ↦
    ((((hv.and hM).mono_left fun _ ↦ And.left).and hB).and
      (hC (2 * Cw + 4) (by linarith))).and hP |>.mono
      fun _ _ ⟨⟨⟨⟨hv, hM⟩, hB⟩, hC⟩, hP⟩ ↦
        ⟨hv.hasStoppingEstimates_of_summed (.ofWeightConstant Cw hCw) hB hC,
          hv.hasTwoRunTermBounds_of_summed (.ofWeightConstant Cw hCw) hB hC hM hP⟩

end WilsonLoop

end CoreLean
