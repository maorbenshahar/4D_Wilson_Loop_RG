module

public import CoreLean.WilsonLoop.Core.LastStageComparison
public import CoreLean.WilsonLoop.Core.ThirdConstraintAtPair

/-!
# The constraint field of the third link, with decay

Core, `Continuum Limit Drafts/BALABAN_CORE.tex`, `eq:third-constraint`, in the proof of
`lem:boundary-field-third`.  The constraint field of `𝐇₁` at a real pair measures the distance of
the data of the label from the averages of the glued gauge field.  This file bounds it by

`A (δ + a e^{-δ₂MR_n/8}) + A' (1 + B₆) ∑_m δ_m`,

where `δ` is the distance of the data of the two sides from those of the last stage, `δ_m` that of
the stages of the label, and `a` the constant of the regularity of the data.  The three terms belong
to `ϑ + δ'_n`, to `K_E N max_j δ'_j` and to `ω_X` in the Core, in the bound
`K_E(δ'_n + N max_j δ'_j) + ω_X ≤ q_E`.  That they are at most a multiple of `ρ_{0,n}` is
`eq:boundary-smallness`, a hypothesis of `prop:boundary-fields`.

## Main statements

In `CoreLean.WilsonLoop.Label.AreSmallOld`:

* `exists_bondDeviation_averages_chainGluedField_le_exp`: the averages of the last stage and of the
  glued field.
* `exists_bondDeviation_realLabelData_averages_chainGluedField_le_exp`: the data of the label and
  the averages of the glued field.
* `exists_bodyThirdFieldRows_chainGluedField_le_exp`: the constraint field.

## Implementation notes

* In the collar of `∂𝒲₂` the bound is `δ`: there the averages of the glued field are `1`.  Elsewhere
  it is `exists_bondDeviation_averages_le_exp_of_isLastStageNear`, on either side of the surface.
* The rate `δ₂MR_n/8` is that of the outer bonds of the localisation.  The Core has
  `¼δ₂MR_{h+1}` in `ω_X`.  Both numbers are below every power of `ĝ_n`.

## References

* Core, `eq:third-constraint`, `lem:boundary-field-third`, `lem:stage-frame`(ii),
  `prop:third-configuration`, `eq:boundary-smallness`, `lem:two-averages`.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop.Label.AreSmallOld

open RetainedGauge SequenceIndex SupportField

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N] {r : ℝ} {L : ℕ}

/-- **The last stage of a component and the glued field have nearly the same averages, with decay**
(Core, `eq:third-constraint`, `lem:third-link-identity`): on the layers of the label in `X^{∼-1}`
they are within `A (δ + a e^{-δ₂MR_n/8})` of each other, for a glued field whose two sides are near
the last stage with `a` and `δ` (`IsGluedNear`).  The number `A` and the threshold `c₀` depend on
`K`, `Q` and `cA` only. -/
theorem exists_bondDeviation_averages_chainGluedField_le_exp (hr : G.IsLogRadius r)
    (hG : G.LieInput) (K : MinimiserConstants G r L) :
    ∃ Cs : ℝ, 1 ≤ Cs ∧ ∃ cs : ℝ, 0 < cs ∧ ∀ (Q : LocalisedBackgroundConstants) {cA : ℝ}, 0 < cA →
    ∃ A : ℝ, 1 ≤ A ∧ ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ {eMc : ℕ} {Kd : BackgroundFieldNumbers},
      K.TwoAveragesComparison hr hG eMc Kd Q cA → Cs ≤ Q.Cs → L * K.R₂ * K.M₁ ≤ L ^ eMc →
      ∀ {C : CubeSystem} {𝔫 : StageNumbers C G}, 𝔫.MinimiserSetting K hr hG eMc →
      𝔫.UsesMeanTransports → ∀ {n : ℕ} {ℓ : Label C n} {P : OperationParams}
      {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {h𝒳 : ℓ.AreSmallOld P 𝒳}
      {X : Finset (C.pi n ℓ.ord_le).Idx} {hX : X ∈ 𝒳} {hL : 28 ≤ C.L} {k : ℕ}, k ≤ 3 →
      ∀ {W F V₂ : Data G C.toScales} {F₂ : GField G C.size} {a δ : ℝ}, 0 ≤ a → 0 ≤ δ →
      a ≤ K.a₁v → K.B₃ * a ≤ cs → K.IsOperationClass Kd eMc (K.B₃ * a) → a ≤ c₀ → δ ≤ c₀ →
      h𝒳.IsGluedNear hX hL 𝔫 k W F V₂ F₂ a δ → ∀ {U : GField G C.size},
      restrict (ℓ.componentSupport X) U = (h𝒳 X hX).stageMinimiser hL 𝔫 P.depth W →
      ∀ {i : ℕ} (hi : i ≤ C.k), ∀ b ∈ ℓ.toDomainSeq.layerBonds i hi,
        b ∈ C.bondsWithin i hi (ℓ.componentInterior X) → b ∈ C.bondsWithin i hi ℓ.supportPlus →
        bondDeviation (Data.averages 𝔫.cubeTest.hr U i) (Data.averages 𝔫.cubeTest.hr
          (h𝒳.chainGluedField 𝔫.toBoundaryParams hL F F₂) i) b ≤
            ENNReal.ofReal (A * (δ + a * Real.exp (-(Q.δ₂ * C.M * C.R n / 8)))) := by
  obtain ⟨Cs, hCs, cs, hcs, H⟩ := exists_bondDeviation_averages_le_exp_of_isLastStageNear hr hG K
  refine ⟨Cs, hCs, cs, hcs, fun Q cA hcA ↦ ?_⟩
  obtain ⟨A, hA, c₀, hc₀, H⟩ := H Q hcA
  refine ⟨A, hA, c₀, hc₀, ?_⟩
  intro eMc Kd hcomp hCsQ hMc C 𝔫 hS h𝔱 n ℓ P 𝒳 h𝒳 X hX hL k hk W F V₂ F₂ a δ ha hδ haK hac hcl hac₀
    hδc₀ hN U hU i hi b hb hbI hbP
  have hE : 0 ≤ a * Real.exp (-(Q.δ₂ * C.M * C.R n / 8)) := by positivity
  have hcellsX := bondCells_subset_unionSites_of_mem_layerBonds hb
    (Scales.bondsWithin_mono (componentInterior_subset X) hbI)
  have hcellsS : C.bondCells hi b ⊆ ℓ.componentSupport X := subset_inter hcellsX
    (ℓ.containsLayerBlocks_supportPlus i hi b hb (Scales.mem_bondsWithin.1 hbP).1
      (Scales.mem_bondsWithin.1 hbP).2)
  refine hN.bondDeviation_averages_le_of_sides h𝒳 hS h𝔱 hMc hk ha haK hU hi hb hbI hbP
    (ENNReal.ofReal_le_ofReal ?_) fun Y hD hE hbY hbc hbΩ ↦
      H hcomp hCsQ hS h𝔱 Y ha hδ haK hac hcl hac₀ hδc₀ hD hU hE
        (subset_inter hcellsS hbY) hbI hbc hbΩ
  exact (le_add_of_nonneg_right hE).trans (le_mul_of_one_le_left (by positivity) hA)

/-- **The data of the label are near the averages of the glued field, with decay** (Core,
`eq:third-constraint`).  There are `c > 0` and `A' ≥ 1`, depending on `G`, `r_G` and `L` only, for
the stages of the label (`exists_bondDeviation_realLabelData_averages_lastStage_le`), and numbers
`A`, `c₀` for the last stage and the glued field
(`exists_bondDeviation_averages_chainGluedField_le_exp`), such that on the bonds of the layers of
the label with both ends in `X^{∼-1}` the two are within
`A (δ + a e^{-δ₂MR_n/8}) + A' (1 + B₆) ∑_{m < N} δ_m` of each other. -/
theorem exists_bondDeviation_realLabelData_averages_chainGluedField_le_exp (hr : G.IsLogRadius r)
    (hG : G.LieInput) (L : ℕ) :
    ∃ c A' : ℝ, 0 < c ∧ 1 ≤ A' ∧ ∀ K : MinimiserConstants G r L, K.B₃ * K.a₁v ≤ c →
    ∃ Cs : ℝ, 1 ≤ Cs ∧ ∃ cs : ℝ, 0 < cs ∧ ∀ (Q : LocalisedBackgroundConstants) {cA : ℝ}, 0 < cA →
    ∃ A : ℝ, 1 ≤ A ∧ ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ {eMc : ℕ} {Kd : BackgroundFieldNumbers},
      HasSupportMovedMinimiser K hr hG Kd → K.TwoAveragesComparison hr hG eMc Kd Q cA →
      Cs ≤ Q.Cs → L * K.R₂ * K.M₁ ≤ L ^ eMc →
      ∀ {C : CubeSystem} {𝔫 : StageNumbers C G}, 𝔫.MinimiserSetting K hr hG eMc →
      𝔫.UsesMeanTransports → ∀ {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
      {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳}
      {X : Finset (C.pi n ℓ.ord_le).Idx} {hX : X ∈ 𝒳} {hL : 28 ≤ C.L} {k : ℕ}, k ≤ 3 →
      ∀ {V W F V₂ : Data G C.toScales} {B : ℓ.StageCoordinates P.toOperationParams X 𝔫.cubeTest.hG}
      {F₂ : GField G C.size} {a δ : ℝ} {δB : ℕ → ℝ}, 0 ≤ a → 0 ≤ δ →
      a ≤ K.a₁v → K.B₃ * a ≤ cs → K.IsOperationClass Kd eMc (K.B₃ * a) → a ≤ c₀ → δ ≤ c₀ →
      (∀ m, m < P.depth → Kd.Cd' * (A' * (K.B₃ * a + (1 + Kd.B₆) * δB m)) ≤ K.a₁v) →
      W.EqOnLayers ((h𝒳 X hX).stageLocalSeq hL 𝔫 P.depth) (ℓ.componentSupport X)
        ((h𝒳 X hX).stageLocalData hL 𝔫 P.depth V) →
      (∀ m, m < P.depth → IsRegularData 𝔫.cubeTest.hr ((h𝒳 X hX).stageLocalSeq hL 𝔫 m)
        (ℓ.componentSupport X) ((h𝒳 X hX).realLabelData hL 𝔫 W B m) a) →
      (∀ m hm, ‖B.toForms m hm‖ ≤ δB m) →
      h𝒳.IsGluedNear hX hL 𝔫 k V F V₂ F₂ a δ →
      ∀ {i : ℕ} (hi : i ≤ C.k), ∀ b ∈ ℓ.toDomainSeq.layerBonds i hi,
        b ∈ C.bondsWithin i hi (ℓ.componentInterior X) → b ∈ C.bondsWithin i hi ℓ.supportPlus →
        bondDeviation ((h𝒳 X hX).realLabelData hL 𝔫 W B 0 i) (Data.averages 𝔫.cubeTest.hr
          (h𝒳.chainGluedField 𝔫.toBoundaryParams hL F F₂) i) b ≤
            ENNReal.ofReal (A * (δ + a * Real.exp (-(Q.δ₂ * C.M * C.R n / 8))) +
              A' * ((1 + Kd.B₆) * ∑ m ∈ range P.depth, δB m)) := by
  obtain ⟨c, A', hc, hA', H₁⟩ :=
    exists_bondDeviation_realLabelData_averages_lastStage_le (N := N) hr hG L
  refine ⟨c, A', hc, hA', fun K hBa ↦ ?_⟩
  obtain ⟨Cs, hCs, cs, hcs, H₂⟩ := exists_bondDeviation_averages_chainGluedField_le_exp hr hG K
  refine ⟨Cs, hCs, cs, hcs, fun Q cA hcA ↦ ?_⟩
  obtain ⟨A, hA, c₀, hc₀, H₂⟩ := H₂ Q hcA
  refine ⟨A, hA, c₀, hc₀, ?_⟩
  intro eMc Kd hKd hcomp hCsQ hMc C 𝔫 hS h𝔱 n ℓ P 𝒳 h𝒳 X hX hL k hk V W F V₂ B F₂ a δ δB ha hδ haK
    hac hcl hac₀ hδc₀ hεB hW hreg hB hN i hi b hb hbI hbP
  have hB₆ := Kd.B₆_nonneg
  have hdepth : P.oldOrder n + P.depth = n := Nat.sub_add_cancel (h𝒳 X hX).isActive.depth_lt.le
  have hsum : 0 ≤ ∑ m ∈ range P.depth, δB m := sum_nonneg fun m hm ↦
    (norm_nonneg _).trans (hB m (by have := mem_range.1 hm; omega))
  -- a continuation of the configuration of the last stage
  have hU := restrict_extend (1 : GField G C.size) ((h𝒳 X hX).stageMinimiser hL 𝔫 P.depth V)
  refine (bondDeviation_le_add _ _ _ b).trans ((add_le_add
    (H₁ hS h𝔱 hKd hMc hBa ha haK hεB hW hN.inner.isRegularData_stage hreg hB hU hi b hb hbI hbP)
    (H₂ hcomp hCsQ hMc hS h𝔱 hk ha hδ haK hac hcl hac₀ hδc₀ hN hU hi b hb hbI hbP)).trans ?_)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_comm]

/-- **The constraint field of the third field of the body at a real pair, with decay** (Core,
`eq:third-constraint`, `lem:boundary-field-third`).  Let the label of `X` be real at the pair with
all the stages, with `a` and `ϑ`, and let its coordinates have `‖B_m‖ ≤ δ_m`.  Let the glued field
be near the last stage, within `δ` (`IsGluedNear`), and regular on `𝖻_X^{∼1}` with a small `α₀`.
Then for `α = A (δ + a e^{-δ₂MR_n/8}) + A' (1 + B₆) ∑_{m < N} δ_m ≤ c` the constraint field of `𝐇₁`
at the glued field lies on the bonds which start in `𝖻_X^{∼1}` in `𝔤` and is at most `480 L α` in
the units of its layer.

The Core has `K_𝔳ϑ'`.  The numbers `c` and `A'` depend on `G`, `r_G` and `L` only, `A` and `c₀` on
the numbers `K` of `thm:minimiser` and `Q` of `lem:two-averages` too; none depends on the block size
or on `α₀`. -/
theorem exists_bodyThirdFieldRows_chainGluedField_le_exp (hr : G.IsLogRadius r) (hG : G.LieInput)
    (L : ℕ) :
    ∃ c A' : ℝ, 0 < c ∧ 1 ≤ A' ∧ ∀ K : MinimiserConstants G r L, K.B₃ * K.a₁v ≤ c →
    ∃ Cs : ℝ, 1 ≤ Cs ∧ ∃ cs : ℝ, 0 < cs ∧ ∀ (Q : LocalisedBackgroundConstants) {cA : ℝ}, 0 < cA →
    ∃ A : ℝ, 1 ≤ A ∧ ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ {eMc : ℕ} {Kd : BackgroundFieldNumbers},
      HasSupportMovedMinimiser K hr hG Kd → K.TwoAveragesComparison hr hG eMc Kd Q cA →
      Cs ≤ Q.Cs → L * K.R₂ * K.M₁ ≤ L ^ eMc →
      ∀ {C : CubeSystem} {𝔫 : StageNumbers C G}, 𝔫.MinimiserSetting K hr hG eMc →
      𝔫.UsesMeanTransports → ∀ {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
      {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳}
      {hL : 28 ≤ C.L} {X : Finset (C.pi n ℓ.ord_le).Idx} {hX : X ∈ 𝒳}
      {R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)} {s : ℝ}
      {𝒵 : ℓ.BodyCentre P.toOperationParams G 𝔫.cubeTest.hG} {𝔓 : PairFrame N C.size}
      {f : Finset (C.pi n ℓ.ord_le).Idx → ComponentFields C n P.toOperationParams G}
      {a ϑ α₀ δ : ℝ} {δB : ℕ → ℝ} {V' : GField G (C.cellNum n)} {W : Data G C.toScales},
      0 ≤ a → 0 ≤ δ → a ≤ K.a₁v → K.B₃ * a ≤ cs → K.IsOperationClass Kd eMc (K.B₃ * a) →
      a ≤ c₀ → δ ≤ c₀ → a ≤ c → 0 ≤ α₀ → α₀ ≤ c →
      (∀ m, m < P.depth → Kd.Cd' * (A' * (K.B₃ * a + (1 + Kd.B₆) * δB m)) ≤ K.a₁v) →
      h𝒳.IsRealLabelStagesAt hL 𝔫 R s hX 𝒵 f 𝔓.pairConfig a ϑ V' W →
      (∀ m hm, ‖(𝒵.label X).coord.toForms m hm‖ ≤ δB m) →
      ∀ {V F V₂ : Data G C.toScales} {F₂ : GField G C.size},
      W.EqOnLayers ((h𝒳 X hX).stageLocalSeq hL 𝔫 P.depth) (ℓ.componentSupport X)
        ((h𝒳 X hX).stageLocalData hL 𝔫 P.depth V) →
      h𝒳.IsGluedNear hX hL 𝔫 1 V F V₂ F₂ a δ →
      restrict (ℓ.bodyDomain X 1 ∩ ℓ.supportPlus) (h𝒳.chainGluedField 𝔫.toBoundaryParams hL F F₂) ∈
        regularFields ((h𝒳.chainOldSeq hL).localisedSeq 𝔫.cubeTest.eMc 𝔫.cubeTest.M₁
          (ℓ.bodyDomain X 1) 𝔫.cubeTest.heMc 𝔫.toBoundaryParams.eMc_le_eM le_rfl n ℓ.ord_le)
            (ℓ.bodyDomain X 1 ∩ ℓ.supportPlus) 𝔫.cubeTest.hG α₀ →
      A * (δ + a * Real.exp (-(Q.δ₂ * C.M * C.R n / 8))) +
        A' * ((1 + Kd.B₆) * ∑ m ∈ range P.depth, δB m) ≤ c →
      ∀ {eW : ℕ} {hw : eW ≤ C.eM} (c' : LBond (ℓ.toDomainSeq.reblock eW hw).toSeqDom),
        (C.cells c'.scale c'.2.1).centre ((ℓ.toDomainSeq.reblock eW hw).lbondSite c') ∈
          ℓ.bodyDomain X 1 →
        (c'.1.2.2, (ℓ.toDomainSeq.reblock eW hw).lbondSite c') ∈
          C.bondsWithin c'.scale c'.2.1 ℓ.supportPlus →
        ℓ.thirdFieldRows hw 𝒳 (h𝒳.bodyLabelData hL 𝔫 R s X 𝒵 𝔓 f)
            (h𝒳.chainGluedField 𝔫.toBoundaryParams hL F F₂).toConfig c' ∈ G.lie ∧
          c'.ac * ‖ℓ.thirdFieldRows hw 𝒳 (h𝒳.bodyLabelData hL 𝔫 R s X 𝒵 𝔓 f)
            (h𝒳.chainGluedField 𝔫.toBoundaryParams hL F F₂).toConfig c'‖ ≤
              480 * L * (A * (δ + a * Real.exp (-(Q.δ₂ * C.M * C.R n / 8))) +
                A' * ((1 + Kd.B₆) * ∑ m ∈ range P.depth, δB m)) := by
  obtain ⟨c₁, A', hc₁, hA', Hdist⟩ :=
    exists_bondDeviation_realLabelData_averages_chainGluedField_le_exp (N := N) hr hG L
  obtain ⟨c₂, hc₂, Hrows⟩ :=
    exists_bodyThirdFieldRows_chainGluedField_le_of_bondDeviation_le (N := N) hr hG L
  refine ⟨min c₁ c₂, A', by positivity, hA', fun K hBa ↦ ?_⟩
  obtain ⟨Cs, hCs, cs, hcs, Hdist⟩ := Hdist K (hBa.trans (min_le_left _ _))
  refine ⟨Cs, hCs, cs, hcs, fun Q cA hcA ↦ ?_⟩
  obtain ⟨A, hA, c₀, hc₀, Hdist⟩ := Hdist Q hcA
  refine ⟨A, hA, c₀, hc₀, ?_⟩
  intro eMc Kd hKd hcomp hCsQ hMc C 𝔫 hS h𝔱 n ℓ P 𝒳 h𝒳 hL X hX R s 𝒵 𝔓 f a ϑ α₀ δ δB V' W ha hδ haK
    hacs hcl hac₀ hδc₀ hac hα₀ hα₀c hεB h hB V F V₂ F₂ hW hN hreg hαc eW hw c' hc' hcP
  simp only [le_min_iff] at hac hα₀c hαc
  have hB₆ := Kd.B₆_nonneg
  have hdepth : P.oldOrder n + P.depth = n := Nat.sub_add_cancel (h𝒳 X hX).isActive.depth_lt.le
  have hsum : 0 ≤ ∑ m ∈ range P.depth, δB m := sum_nonneg fun m hm ↦
    (norm_nonneg _).trans (hB m (by have := mem_range.1 hm; omega))
  exact Hrows hS ha hac.2 hα₀ hα₀c.2 (by positivity) hαc.2 h hreg (fun i hi b hb hbI hbP ↦
    Hdist hKd hcomp hCsQ hMc hS h𝔱 (by norm_num) ha hδ haK hacs hcl hac₀ hδc₀ hεB hW
      (fun m hm ↦ h.isRegularData_stage m (by omega)) hB hN hi b hb hbI hbP) c' hc' hcP

end CoreLean.WilsonLoop.Label.AreSmallOld
