module

public import CoreLean.WilsonLoop.Proof.RegularCellBackground
public import CoreLean.WilsonLoop.Proof.RegularCellBox
public import CoreLean.WilsonLoop.Proof.RegularHistoryCoefficient

/-!
# The gauge used by the near part of the first family

## Main definitions

* `WLConstruction.ForallRegularData` quantifies over the histories, spaces and
  coefficients in the first regular sum.

## Main statements

* `exists_eventually_isSmoothPair_cellCube`: on the cube `Q_*(□)` of a cell the current of the
  background is a smooth pair.  The background is a regular field with a constant which is small
  with `γ` (`eventually_background_mem_regularFields`), so it has the gauge of the cell
  (`exists_hasCurrentGauge_of_mem_regularFields`), in which the current is read
  (`Label.HasCurrentGauge.isSmoothPair`).

## References

Core `sec:regular-values`, “The gauge of the cell” and “The near part”,
`thm:minimiser`(iv), `lem:layer-gauges`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

namespace CoreLean.WilsonLoop

open RetainedSmallField Blocks

variable {N L : ℕ} [NeZero N] [NeZero L] {G : GaugeGroup N} [CompactSpace G.carrier]

/-- All choices of the spaces, histories and shared data of Core `eq:theorem-two`
with the given numbers, on every torus admitting the run. -/
def ZeroCouplingSetting.WLConstruction.ForallRegularData {P : ZeroCouplingSetting G L}
    {T : TermConstants} (w : P.WLConstruction T) (K : DensityConstructionConstants)
    (P₀ : DerivedConstants G.lieInput_of_compactSpace L) (βd Br : ℝ) (mc : ℕ)
    (R : ∀ S : w.PC.TubeSetting, DensityCouplings N S.cubeSystem →
      (ℕ → (ℕ → ℝ) → ℝ) → (ℕ → ℝ) → Prop) : Prop :=
  ∀ S : w.PC.TubeSetting, S.Admits →
    ∀ (Pp : PairSpaceParams N S.cubeSystem G)
    (derivedOver : (j : ℕ) → (hj : j ≤ S.cubeSystem.k) →
      PairSetsOver N (S.cubeSystem.pi j hj))
    (relicFamilies : (m : ℕ) → (Y : Finset (Site S.cubeSystem.size)) →
      Set (PolydiscFamily (PairOn N Y × (Site S.cubeSystem.size → (Matrix (Fin N) (Fin N) ℂ)ˣ) ×
        (Fin m → Form1 N S.cubeSystem.size)))),
    Pp.HasNumbers P₀ βd Br mc →
    ∀ β₁ βc x, S.tube.IsHistory S.K S.k x → ∀ D,
      S.IsHistoryDensities (w.runFamily.runData S)
        (DensitySpaces.core Pp S.ref derivedOver relicFamilies) K.refCoeff
        (S.cubeSystem.size / 2) β₁ βc x D → R S D (β₁ + βc) x

variable [ConnectedSpace G.carrier]

/-- **The gauge of the cell** (Core `sec:regular-values`, `lem:layer-gauges`,
`thm:minimiser`(iv)). For any fixed small `t`, uniformly for sufficiently small `γ`,
the restriction of the background to `Q_*` has a smooth representative. The gauge is that of
`lem:box-gauge` on a cube of the torus about `Q_*`. -/
theorem exists_eventually_isSmoothPair_cellCube (G : GaugeGroup N) [CompactSpace G.carrier]
    [ConnectedSpace G.carrier] (L : ℕ) [NeZero L] :
    ForallWLConstantsBeyond G L fun P T C eMc O Hc K ↦
      ∀ P₀ : DerivedConstants G.lieInput_of_compactSpace L, P₀.Good →
        ∀ βd Br : ℝ, βd ≤ P₀.βb → ∀ t ∈ Set.Ioc (0 : ℝ) 1,
          P.ForallWLConstructionsBelow T C eMc O Hc
            (fun w ↦ ∀ S, (w.runFamily.runData S).c.IsConstructionConstants K S.ref)
            (fun w ↦ w.ForallRegularData K P₀ βd Br eMc fun S _ β x ↦
              ∀ n (hn : n ≤ S.k) (p : CoreTerm S.cubeSystem G n),
                p ∈ Set.range (S.historyDensity (w.runFamily.runData S) β x n hn).term →
                ∀ y ∈ p.history, p.testFunction (w.runFamily.runData S).c y ≠ 0 →
                ∀ j (hj : j ≤ S.k), 1 ≤ j → j ≤ n →
                ∀ b ∈ (S.cubeSystem.pi j hj).inner (p.label.innerΛ j hj),
                  j + 2 ≤ p.label.cellLayer hj b → ∀ β' ∈ Set.Ioc 0 βd,
                  IsSmoothPair G j βd ((L : ℝ) ^ (p.label.cellLayer hj b - j))⁻¹ t β'
                    (PairOn.ofCurrent (S.cubeSystem.spacing 0) (w.runFamily.runData S).c.hG
                      (p.label.lowerCellCube hj b) (p.backgroundConfig y))) := by
  -- the block size of the setting is beyond that of the gauge of the box
  by_cases hL : 16 ≤ L
  swap
  · exact ⟨fun _ ↦ default, .of_forall fun P ↦ absurd (P.fortyNine_le_L.trans' (by norm_num)) hL⟩
  obtain ⟨m₀, H⟩ := exists_hasCurrentGauge_of_mem_regularFields (G := G)
    G.lieInput_of_compactSpace hL
  refine ⟨fun _ ↦ default, (ZeroCouplingSetting.eventually_le_blockExp fun _ ↦ m₀).mono ?_⟩
  intro P hm₀ T C _ eMc O Hc K _ _ P₀ _ βd Br hd t ht
  obtain ⟨α, hα, hgauge⟩ := H (hd.trans_lt P₀.βb_lt_one) ht.1 hm₀
  refine (P.eventually_background_mem_regularFields T C eMc O Hc _ hα).mono ?_
  intro w _ hreg S _ Pp d r _ β₁ βc x _ D _ n hn p hmem y hy hχ j hj hj₁ hjn b _ hi β' hβ
  have hU := hreg S (β₁ + βc) x n hn (hj₁.trans hjn) p hmem y hy hχ
  exact (hgauge rfl w.isWLConstruction.e_eq.symm p.label hi
    ((p.label.Ω_one_subset_support (hj₁.trans hjn)).trans p.label.support_subset_supportPlus)
    hU _ β' hβ).isSmoothPair (p.isGField_backgroundConfig y) ht.1.le hβ

end CoreLean.WilsonLoop
