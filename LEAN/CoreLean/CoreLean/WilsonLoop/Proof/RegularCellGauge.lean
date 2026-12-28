module

public import CoreLean.WilsonLoop.Core.LowerCells
public import CoreLean.WilsonLoop.Core.SmoothPair
public import CoreLean.WilsonLoop.Proof.RegularHistoryCoefficient

/-!
# The gauge and covariance used by the near part of the first family

## Main definitions

* `WLConstruction.ForallRegularData` quantifies over the histories, spaces and
  coefficients in the first regular sum.
* `Label.HasCurrentGauge` records the estimates for the potential and the current
  on the cube of the cell.

## Main statements

* `exists_eventually_isSmoothPair_cellCube` asks for the cell gauge of
  `lem:layer-gauges` and reads the current in that gauge.
* `exists_eventually_stepFunctional_invariant` is the symmetry needed to pass
  from the step identity to covariance of the sum of the first family.

## References

Core `sec:regular-values`, “The gauge of the cell” and “The near part”,
`thm:minimiser`(iv), `lem:layer-gauges`, `thm:small-field-step`, “The covariance”.
-/

@[expose] public section

open Filter
open scoped Topology Matrix.Norms.L2Operator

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
    (derived : (j : ℕ) → (hj : j ≤ S.cubeSystem.k) → PairSets N (S.cubeSystem.pi j hj))
    (families : (j : ℕ) → (hj : j ≤ S.cubeSystem.k) → (X : Finset (S.cubeSystem.pi j hj).Idx) →
      Set (PolydiscFamily (PairOn N ((S.cubeSystem.pi j hj).unionSites X))))
    (relicFamilies : (m : ℕ) → (Y : Finset (Site S.cubeSystem.size)) →
      Set (PolydiscFamily (PairOn N Y × (Site S.cubeSystem.size → (Matrix (Fin N) (Fin N) ℂ)ˣ) ×
        (Fin m → Form1 N S.cubeSystem.size)))),
    Pp.HasNumbers P₀ βd Br mc →
    ∀ β₁ βc x, S.tube.IsHistory S.K S.k x → ∀ D,
      S.IsHistoryDensities (w.runFamily.runData S)
        (DensitySpaces.core Pp S.ref derived families relicFamilies) K.refCoeff
        (S.cubeSystem.size / 2) β₁ βc x D → R S D (β₁ + βc) x

/-- The estimates from Core `thm:minimiser`(iv) on the restriction to `Q_*`, in the
unit `a_j`, with `h' = a_j / a_{i'}` for `i' = i` or `i+1`. The last estimate is
for the current in the same gauge (Core `lem:layer-gauges`). -/
def Label.HasCurrentGauge {C : CubeSystem} {n : ℕ} (ℓ : Label C n) {j : ℕ} (hj : j ≤ C.k)
    (b : (C.pi j hj).Idx) (hG : G.LieInput) (U : Config N C.size) (t β' : ℝ) : Prop :=
  ∃ i' ∈ ({ℓ.cellLayer hj b, ℓ.cellLayer hj b + 1} : Set ℕ),
    ∃ (u : Site C.size → G.carrier) (A : Form1 N C.size),
    (∀ e ∈ bondsIn (ℓ.cellCube hj b), A e.1 e.2 ∈ G.lieC) ∧
    (∀ e ∈ bondsIn (ℓ.cellCube hj b), U.gauge (fun x ↦ u x) e.1 e.2 =
      expU ((Complex.I * C.spacing 0) • A e.1 e.2)) ∧
    (∀ e ∈ bondsIn (ℓ.cellCube hj b), C.spacing j * ‖A e.1 e.2‖ ≤
      ((C.L : ℝ) ^ (i' - j))⁻¹ * t) ∧
    (∀ x μ ν, plaqCorners x μ ν ⊆ ℓ.cellCube hj b →
      C.spacing j ^ 2 * ‖Dfw (C.spacing 0 : ℂ) 1 μ (A ν) x‖ ≤
        ((C.L : ℝ) ^ (i' - j))⁻¹ ^ 2 * t) ∧
    (∀ x x' μ ν, plaqCorners x μ ν ⊆ ℓ.cellCube hj b →
      plaqCorners x' μ ν ⊆ ℓ.cellCube hj b →
      C.spacing j ^ 2 *
          ‖Dfw (C.spacing 0 : ℂ) 1 μ (A ν) x' - Dfw (C.spacing 0 : ℂ) 1 μ (A ν) x‖ ≤
        2 * ((C.L : ℝ) ^ (i' - j))⁻¹ ^ (2 + β') * t *
          ((d1 x x' : ℝ) / C.L ^ j) ^ β') ∧
    (∀ e ∈ innerBondsIn (ℓ.cellCube hj b), C.spacing j ^ 3 *
      ‖current (C.spacing 0 : ℂ) hG (U.gauge fun x ↦ u x) e.1 e.2‖ ≤
        ((C.L : ℝ) ^ (i' - j))⁻¹ ^ 3 * t)

variable [ConnectedSpace G.carrier]

/-- **The near part** (Core `sec:regular-values`): take `K = ψ = 0` and
`p = J(U^u)`. Pass from `h' = a_j/a_{i'}` to `h = a_j/a_i` by monotonicity. -/
theorem Label.HasCurrentGauge.isSmoothPair {C : CubeSystem} {n j : ℕ} {ℓ : Label C n}
    {hj : j ≤ C.k} {b : (C.pi j hj).Idx} {hG : G.LieInput} {U : Config N C.size}
    {t βd β' : ℝ} (h : ℓ.HasCurrentGauge hj b hG U t β') (hU : LatticeKappa.IsGField G U)
    (ht : 0 ≤ t) (hβ : β' ∈ Set.Ioc 0 βd) :
    IsSmoothPair G j βd ((C.L : ℝ) ^ (ℓ.cellLayer hj b - j))⁻¹ t β'
      (PairOn.ofCurrent (C.spacing 0) hG (ℓ.cellCube hj b) U) := by
  obtain ⟨i', hi, u, A, ha, he, hA, hg, hd, hJ⟩ := h
  have hi' : ℓ.cellLayer hj b ≤ i' := by
    rcases hi with rfl | h
    · exact le_rfl
    · exact (Nat.le_succ _).trans_eq (Set.mem_singleton_iff.1 h).symm
  have hL : 1 ≤ (C.L : ℝ) := by exact_mod_cast C.L_pos
  refine (isSmoothPair_ofCurrent (βd := βd) hG
    (fun μ x ↦ G.carrier_le_complexified (hU μ x)) u (by positivity) ht ha he hA hg hd hJ).mono
      (by positivity) ?_ ht le_rfl (hβ.1.le.trans hβ.2) hβ.1.le
  exact inv_anti₀ (by positivity) (pow_le_pow_right₀ hL (Nat.sub_le_sub_right hi' j))

/-- **The gauge of the cell** (Core `sec:regular-values`, `lem:layer-gauges`,
`thm:minimiser`(iv)). For any fixed small `t`, uniformly for sufficiently small `γ`,
the restriction of the background to `Q_*` has a smooth representative. The missing
estimate is on the cube `Q` of that paragraph, restricted to `Q_*`. -/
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
                      (p.label.cellCube hj b) (p.backgroundConfig y))) := by
  refine ⟨fun _ ↦ default, ZeroCouplingSetting.eventually_layerCondition.mono ?_⟩
  intro P hL T C hC eMc O Hc K hc _ P₀ hP₀ βd Br hd t ht
  suffices gauges : P.ForallWLConstructionsBelow T C eMc O Hc
      (fun w ↦ ∀ S, (w.runFamily.runData S).c.IsConstructionConstants K S.ref)
      (fun w ↦ w.ForallRegularData K P₀ βd Br eMc fun S _ β x ↦
        ∀ n (hn : n ≤ S.k) (p : CoreTerm S.cubeSystem G n),
          p ∈ Set.range (S.historyDensity (w.runFamily.runData S) β x n hn).term →
          ∀ y ∈ p.history, p.testFunction (w.runFamily.runData S).c y ≠ 0 →
          ∀ j (hj : j ≤ S.k), 1 ≤ j → j ≤ n →
          ∀ b ∈ (S.cubeSystem.pi j hj).inner (p.label.innerΛ j hj),
            j + 2 ≤ p.label.cellLayer hj b → ∀ β' ∈ Set.Ioc 0 βd,
            p.label.HasCurrentGauge hj b (w.runFamily.runData S).c.hG
              (p.backgroundConfig y) t β') by
    refine gauges.mono ?_
    intro w _ hg S hs Pp d f r hp β₁ βc x hx D hD n hn p hmem y hy hχ j hj hj₁ hjn b hb hi β' hβ
    exact (hg S hs Pp d f r hp β₁ βc x hx D hD n hn p hmem y hy hχ j hj hj₁ hjn b hb hi β' hβ)
      |>.isSmoothPair (p.isGField_backgroundConfig y) ht.1.le hβ
  -- Core “The gauge of the cell”, lem:layer-gauges at i or i+1.
  sorry

/-- **The covariance of the step functional** (Core `thm:small-field-step`,
“The covariance”, `eq:step-density-identity`). Only the germ at zero is needed for
the first family of each step of a history. -/
theorem exists_eventually_stepFunctional_invariant (G : GaugeGroup N) [CompactSpace G.carrier]
    [ConnectedSpace G.carrier] (hsimple : G.IsSimple) (L : ℕ) [NeZero L] :
    ForallWLConstantsBeyond G L fun P T C eMc O Hc K ↦
      ∀ P₀ : DerivedConstants G.lieInput_of_compactSpace L, P₀.Good →
        ∀ βd Br : ℝ, βd ≤ P₀.βb →
          P.ForallWLConstructionsBelow T C eMc O Hc
            (fun w ↦ ∀ S, (w.runFamily.runData S).c.IsConstructionConstants K S.ref)
            (fun w ↦ w.ForallRegularData K P₀ βd Br eMc fun S D _ _ ↦
              ∀ j (hj : j < S.k), ∀ g : LatticeSymm (S.cubeSystem.cellNum (j + 1)),
                (w.runFamily.runData S).c.stepFunctional D.coupling D.β j hj ∘
                    g.fieldEquiv (GaugeGroup.LieSpace (w.runFamily.runData S).c.hG) =ᶠ[𝓝 0]
                  (w.runFamily.runData S).c.stepFunctional D.coupling D.β j hj) := by
  sorry

end CoreLean.WilsonLoop
