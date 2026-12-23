import CoreLean.WilsonLoop.Core.CubeTestPlaquettes
import CoreLean.WilsonLoop.Core.SupportFieldCast
import CoreLean.WilsonLoop.Core.TermStepIdentity

/-!
# The data of the first step are regular where its tests pass — `lem:old-tests`(i) at `n = 0`

The proof of `lem:step-term` (Core, `Continuum Limit Drafts/BALABAN_CORE.tex`, "The identity of the
step") takes the regularity of the data from `prop:history-regular`(i), which is stated for the
orders `n ≥ 1`.  At the order `0` the data are the field `V₀` of `ϱ₀`, which is any field, and
`χ₀ = 1`.  They are regular on `Ω₁^∼` where the weight of the region `Ω₁` does not vanish: the
tests of the step pass there, and by `lem:old-tests`(i) the tests `f_□(V₀) ≤ ε₀` hold on the cubes
`□` of `𝗌₀` in `Ω₁^∼`.  At the order `0` the test `f_□` is the supremum of `|V₀(∂p) - 1|` over the
plaquettes `p` in `□^∼`, so that all the plaquettes of `Ω₁^∼` are at most `ε₀`.

## Main statements

* `Scales.plaqCornerSites_zero_cast`, `CubeTestParams.plaqDev_le_plaquetteTest_zero`: the corners
  of a plaquette of `T^{(0)}`, and the bound of a plaquette by the test of the cube of a corner.
* `OldTestsConstants.PlaquetteTestsHold.isRegularData_zero`: data whose layer `0` passes the tests
  of the first step are regular on `Ω₁^∼` with the constant `ε' = 2 L² (1 + κ_s) ε̂`, `ε̂ ≥ ε₀`.
* `CoreTerm.stepDataRegular_of_ord_zero`: the data of a term of the order `0` are regular on the
  supports of the regions (`CoreTerm.StepDataRegular`), for a setting with supports in `Ω₁^∼`.

## References

* Core, `lem:old-tests`(i), `lem:step-term` (the proof, "The identity of the step"),
  `prop:history-regular`, `eq:initial-test`, `def:regular-data`.
-/

open Finset

namespace CoreLean

namespace WilsonLoop

open Blocks Cubes CubeGrid

variable {N : ℕ} {C : CubeSystem} {G : GaugeGroup N} [CompactSpace G.carrier]

/-- **The corners of a plaquette of `T^{(0)}`**, as sites of the fine torus: the corners of
`p_{μν}(x)` for the point of `T^{(0)}` with the coordinates of the fine site `x`. -/
theorem Scales.plaqCornerSites_zero_cast (S : Scales) (hj : 0 ≤ S.k) (x : Site S.size)
    (μ ν : Fin 4) : DomainSeq.plaqCornerSites (S := S) 0 hj (x.cast S.cellNum_zero.symm, μ, ν) =
      plaqCorners x μ ν :=
  have h₁ := S.centre_cells_zero_cast_add_unit x
  congrArg₂ insert (S.centre_cells_zero_cast x) <| congrArg₂ insert (h₁ μ) <|
    congrArg₂ insert (h₁ ν) <| congrArg singleton <| by
      rw [← Site.cast_add_unit]
      exact S.centre_cells_zero_cast_add_unit (x + unit _ μ) ν

/-- **A plaquette at a site of a cube `□` of `𝗌₀` is at most the test `f_□(V₀)`** of the scale `0`,
the supremum of `|V₀(∂p) - 1|` over the plaquettes in `□^∼`
(`CubeTestParams.plaquetteTest_zero`): a plaquette with a corner in `□` lies in `□^∼`. -/
theorem CubeTestParams.plaqDev_le_plaquetteTest_zero (P : CubeTestParams C G) (hj : 0 ≤ C.k)
    (V : GField G (C.cellNum 0)) {p : Site (C.cellNum 0) × Fin 4 × Fin 4} (hp : p.2.1 < p.2.2)
    {z : Site C.size} (hz : z ∈ DomainSeq.plaqCornerSites 0 hj p) :
    (plaqDev V p : ENNReal) ≤ P.plaquetteTest 0 hj ((C.s 0 hj).cubeOf z) V := by
  have hsub := C.plaqCornerSites_subset_cubeSupport_cubeOf hp.ne hz
  obtain ⟨q, μ, ν⟩ := p
  obtain ⟨x, rfl⟩ : ∃ x : Site C.size, x.cast C.cellNum_zero.symm = q :=
    ⟨q.cast C.cellNum_zero, Site.cast_cast_symm C.cellNum_zero.symm q⟩
  rw [plaquetteTest_zero]
  have hdev := plaqDev_cast_apply_cast C.cellNum_zero V (x.cast C.cellNum_zero.symm) μ ν
  rw [Site.cast_cast_symm C.cellNum_zero x] at hdev
  rw [← hdev]
  refine plaqDev_le_plaqTest (D := fun c ↦ cubeSupport C 0 hj c 1)
    (mem_plaquettesIn.2 ⟨hp, fun y hy ↦ hsub ?_⟩)
  exact (C.plaqCornerSites_zero_cast hj x μ ν).superset hy

variable {H : HistoryTests C G} {O : OldTestsConstants}

/-- **The data of the first step are regular on `Ω₁^∼` where its tests pass** (Core,
`lem:old-tests`(i) at `n = 0`): for a label of the order `0`, a choice `σ` of the step, and data
`V` at whose layer `0` the tests of the step pass (`HistoryTests.StepTestsPass`), the data are
regular on `Ω₁^∼` with the constant `ε' = 2 L² (1 + κ_s) ε̂` of `lem:old-tests`(ii), for `ε̂ ≥ ε₀`.

The label has the layer `0` only, and a plaquette with its corners in `Ω₁^∼` is at most the test of
the cube of `𝗌₀` of its first corner, which lies in `Ω₁^∼` (`PlaquetteTestsHold`). -/
theorem OldTestsConstants.PlaquetteTestsHold.isRegularData_zero (h : O.PlaquetteTestsHold H)
    (hnum : H.OldTestsNumbers O 0) {hk : 0 < C.k} {ℓ : Label C 0} {σ : ℓ.StepChoice hk}
    {V : Data G C.toScales} (hσ : H.StepTestsPass ℓ σ (V 0)) {ε : ℝ}
    (hε : H.ε 0 ≤ ENNReal.ofReal ε) :
    IsRegularData H.cubeTest.hr ℓ.toDomainSeq
      ((C.r (0 + 1) hk).unionSites (enlarge (σ.region : Finset (C.r (0 + 1) hk).Idx))) V
      (H.newDataConstant ε) := by
  intro j hj p hp hpW
  obtain ⟨hlt, ⟨x, -, hx⟩, -⟩ := ℓ.toDomainSeq.mem_layerPlaquettes.1 hp
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  swap
  · exact absurd hx (by simp [Label.toDomainSeq, ℓ.Ω_of_lt j hj0])
  have hy : (C.cells 0 hj).centre p.1 ∈ DomainSeq.plaqCornerSites 0 hj p := by
    simp [DomainSeq.plaqCornerSites]
  have hsr : (C.s 0 hk.le).side ∣ (C.r (0 + 1) hk).side :=
    (C.s_side_dvd_r hk.le).trans (CubeSystem.r_side_dvd_r_of_le (Nat.zero_le _) hk)
  have hdev := ((H.cubeTest.plaqDev_le_plaquetteTest_zero hj (V 0) hlt hy).trans
    (h.plaquetteTest_le 0 hk ℓ σ (V 0) hnum hσ _
      (cubeOf_mem_inner_unionSites hsr (hpW hy)))).trans hε
  have hε0 : 0 < ε := ENNReal.ofReal_pos.1 (hnum.ε_pos.trans_le hε)
  refine le_trans ?_ (H.self_le_newDataConstant hnum.κs_pos.le hε0.le)
  simpa [dataPlaqField] using ENNReal.toReal_le_of_le_ofReal hε0.le hdev

namespace CoreTerm

variable [NeZero N] {t : CoreTerm C G 0} {c : DensityConstants C G} {r : ℝ} {L : ℕ}
  {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput} {eMc : ℕ} {hk : 0 < C.k}

/-- **The data of a term of the order `0` are regular on the supports of the regions**
(`StepDataRegular`), for a setting whose supports lie in `Ω₁^∼`, with no hypothesis on the field
`V₀`: where the weight of a region `Ω₁` does not vanish the tests of the step pass
(`HistoryTests.stepTestsPass_of_stepRegionWeight_ne_zero`), and `lem:old-tests`(i) applies
(`OldTestsConstants.PlaquetteTestsHold.isRegularData_zero`).  For `Ω₁ = ∅` the support is empty,
and nothing is asked. -/
theorem stepDataRegular_of_ord_zero {f : t.ComponentForm} (hf : f.StateLocal)
    {T : c.historyTests.StepIdentitySetting O K hr hG eMc t.label hk}
    (hW : ∀ Ω : t.label.newRegions hk, (T.W Ω).sites ⊆
      (C.r (0 + 1) hk).unionSites (enlarge (Ω : Finset (C.r (0 + 1) hk).Idx))) :
    t.StepDataRegular c T := by
  intro x _ _ Ω hΩ
  let σ : t.label.StepChoice hk := ⟨Ω, ∅, empty_subset _, ∅⟩
  rw [← hf.data_self x] at hΩ
  exact (T.holds.toPlaquetteTestsHold.isRegularData_zero T.hyp.numbers
    (HistoryTests.stepTestsPass_of_stepRegionWeight_ne_zero (σ := σ) hΩ)
    (T.oldTestsParams σ).ε_le).mono_set (hW Ω)

end CoreTerm

end WilsonLoop

end CoreLean
