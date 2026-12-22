import CoreLean.OldTestsArith
import CoreLean.WilsonLoop.Core.CellCentreDistance
import CoreLean.WilsonLoop.Core.CubeTestPlaquettes
import CoreLean.WilsonLoop.Core.NewDataConstant
import CoreLean.WilsonLoop.Core.OldTestsParts

/-!
# `lem:old-tests`(ii), first assertion: the data of the new sequence are regular

Core `lem:old-tests`(ii) (`Continuum Limit Drafts/BALABAN_CORE.tex`), first assertion: at a step
`n → n + 1` whose plaquette tests of `def:step-regions`(i) pass on the cubes of `Ω^{∼2}_{n+1}`,
if the data of the label with `V_n` are regular with the constant `ε' = 2 L² (1 + κ_s) ε̂` on a
support `W`, then so are the data of the new sequence: the data of the label on the layers below
`n`, `V_n` on the layer `n` and `V_{n+1} = M(V_n)` on the layer `n + 1` (`Data.afterStep`).

The Core's proof ("The data").  The layers below `n + 1` of the new sequence read the same data on
the same plaquettes as those of the old one (`Label.isRegularData_stepSeq_afterStep`).  A
plaquette of the data of the layer `n + 1` has a corner `z ∈ Ω_{n+1}`; the cube `□''` of `𝗌_{n+1}`
of `z` lies in `Ω_{n+1}` and is a tested cube, and the corners of the plaquette lie in `□''^∼`
(`CubeSystem.plaqCornerSites_subset_cubeSupport_cubeOf`).  The tests give
`f_{□''}(V_{n+1}) < (1 + κ_s) ε_{n+1}`, so that by `prop:regular-averages`(ii) at the minimiser
of `□''` the plaquette of `V_{n+1}` is at most `2 (1 + κ_s) ε_{n+1} ≤ 2 L² (1 + κ_s) ε_n ≤ ε'`
(`HistoryTests.plaqDev_stepAverage_le_of_plaquetteTestProduct_ne_zero`, upstream's
`OldTestsArith.new_data`).

## Main statements

* `CoreLean.WilsonLoop.DomainSeq.dinf_le_of_mem_plaqCornerSites`: the corners of a plaquette of
  `T^{(j)}` are at the `ℓ^∞`-distance `a_j`.
* `CoreLean.WilsonLoop.CubeSystem.plaqCornerSites_subset_cubeSupport_cubeOf`: the corners of a
  plaquette of `T^{(j)}` lie in `□^∼` for the cube `□` of `𝗌_j` of any one of them;
  `CubeSystem.cubeOf_mem_inner_unionSites`: that cube lies in every union of cubes of `𝗋_j` which
  contains the corner.
* `CoreLean.WilsonLoop.Label.isRegularData_stepSeq_afterStep`: the data after a step are regular
  on the sequence of the step if the data of the label with `V_n` are regular on its sequence and
  the plaquettes of `M(V_n)` with a corner in `Ω_{n+1}` are small.
* `CoreLean.WilsonLoop.HistoryTests.plaqDev_stepAverage_le_of_plaquetteTestProduct_ne_zero`: at a
  cube whose plaquette test of the step does not vanish, the plaquettes of `V_{n+1}` with corners
  in `□^∼` are at most `2 (1 + κ_s) ε_{n+1}`.
* `CoreLean.WilsonLoop.OldTestsConstants.newDataRegular_of_c₈_le`: the first assertion of (ii)
  (`OldTestsConstants.NewDataRegular`) at numbers with `(5/4) c₈ ≤ c₂`.
* `CoreLean.WilsonLoop.MinimiserConstants.exists_newDataRegular`: it holds at all numbers below
  some numbers, for every block size `M_c` beyond a bound.

## Implementation notes

* **No minimiser theorem.**  The assertion uses neither `thm:minimiser` nor the identification of
  the tests with those of the Core: the plaquette test of a cube is the largest plaquette value
  over all the minimisers of its problem, and any minimiser gives the bound
  (`plaqDev_le_two_mul_of_cubeTest_le`).  So `exists_newDataRegular` takes numbers `K` of
  `thm:minimiser` for the numbers `M₁`, `a^v_0`, `a^v_1` of the tests, not the theorem.
* **The numbers.**  `prop:regular-averages`(ii) asks `(1 + κ_s) ε_{n+1} ≤ c₂`; by
  `ε_{n+1} ≤ 2 ε_n ≤ c₈` and `κ_s ≤ ¼` this is `(5/4) c₈ ≤ c₂`, one of the inequalities "which are
  used" for which the Core takes `c₈` small.  The block size `M_c ≥ M₁` places `□''^∼` in the top
  domain of the minimal sequence of `□''^{∼4}` (`cubeSupport_subset_cubeSeq_Ω`), with `M_c ≤ M₂`
  and `R_{n+1} ≥ 50` of the hypotheses of the lemma.

## References

* Core, `lem:old-tests` and its proof of (ii), "The data", and the first paragraph of its proof of
  (i); `prop:regular-averages`(ii), `def:regular-data`, `def:step-regions`(i).
-/

open Finset

open scoped ENNReal

noncomputable section

namespace CoreLean

namespace WilsonLoop

open Blocks Cubes CubeGrid

variable {N : ℕ}

/-! ### The corners of a plaquette and the cubes of the tests -/

namespace DomainSeq

/-- **The corners of a plaquette of `T^{(j)}` are at the `ℓ^∞`-distance `a_j`** on the fine
lattice: they are the centres of points of `T^{(j)}` which touch (`touch_of_mem_plaqCornerSites`,
`Scales.dinf_centre_cells`). -/
theorem dinf_le_of_mem_plaqCornerSites {S : Scales} {j : ℕ} {hj : j ≤ S.k}
    {y : Site (S.cellNum j)} {μ ν : Fin 4} (hμν : μ ≠ ν) {x z : Site S.size}
    (hx : x ∈ plaqCornerSites j hj (y, μ, ν)) (hz : z ∈ plaqCornerSites j hj (y, μ, ν)) :
    dinf x z ≤ S.L ^ j := by
  have key : ∀ w ∈ plaqCornerSites j hj (y, μ, ν), ∃ u, (S.cells j hj).centre u = w := by
    intro w hw
    simp only [plaqCornerSites, mem_insert, mem_singleton] at hw
    rcases hw with rfl | rfl | rfl | rfl <;> exact ⟨_, rfl⟩
  obtain ⟨u, rfl⟩ := key x hx
  obtain ⟨v, rfl⟩ := key z hz
  refine (Scales.dinf_centre_cells hj u v).trans_le ?_
  have h := dinf_le_iff.2 (near_iff.1 (touch_of_mem_plaqCornerSites hμν hx hz))
  simpa using Nat.mul_le_mul_left (S.L ^ j) h

end DomainSeq

namespace CubeSystem

variable (C : CubeSystem) {j : ℕ} {hj : j ≤ C.k}

/-- **The corners of a plaquette of `T^{(j)}` lie in `□^∼` for the cube `□` of `𝗌_j` of any of
its corners** (Core, the proof of `lem:old-tests`(ii): a plaquette of the layer `n + 1` "lies within
`a_{n+1}` of a tested cube `□''`, the blocks of its corners lie in `□''^∼`"): the corners are within
`a_j` of each other (`DomainSeq.dinf_le_of_mem_plaqCornerSites`), the corner `z` within
`(s - 1)/2` of the centre of its cube, and `a_j` is at most the side `M₂ R_j a_j` of `𝗆_j`. -/
theorem plaqCornerSites_subset_cubeSupport_cubeOf {p : Site (C.cellNum j) × Fin 4 × Fin 4}
    (hp : p.2.1 ≠ p.2.2) {z : Site C.size} (hz : z ∈ DomainSeq.plaqCornerSites j hj p) :
    DomainSeq.plaqCornerSites j hj p ⊆ cubeSupport C j hj ((C.s j hj).cubeOf z) 1 := by
  obtain ⟨y, μ, ν⟩ := p
  intro x hx
  rw [mem_cubeSupport_iff, one_mul]
  have hxz := DomainSeq.dinf_le_of_mem_plaqCornerSites hp hx hz
  have hzc : dinf z ((C.s j hj).centre ((C.s j hj).cubeOf z)) ≤ ((C.s j hj).side - 1) / 2 := by
    simpa using (C.s j hj).dinf_centre_le (x := z) (r := 0)
      (near_iff.1 (near_refl 0 ((C.s j hj).cubeOf z)))
  have hm : C.L ^ j ≤ (C.m j hj).side := by
    rw [C.m_side hj]
    exact Nat.le_mul_of_pos_left _ (Nat.mul_pos (pow_pos C.L_pos _) (pow_pos C.L_pos _ : 0 < C.R j))
  have := dinf_triangle x z ((C.s j hj).centre ((C.s j hj).cubeOf z))
  omega

/-- **The cube of `𝗌_j` of a point of a union of cubes of `𝗋_j` lies in that union**: the grid
`𝗌_j` refines `𝗋_j`, and the cube of `𝗋_j` which contains the cube of `𝗌_j` of a point is the
cube of `𝗋_j` of the point (`CubeGrid.parent_cubeOf`). -/
theorem cubeOf_mem_inner_unionSites {X : Finset (C.r j hj).Idx} {z : Site C.size}
    (hz : z ∈ (C.r j hj).unionSites X) :
    (C.s j hj).cubeOf z ∈ (C.s j hj).inner ((C.r j hj).unionSites X) := by
  rw [inner_unionSites_of_dvd (C.s_side_dvd_r hj), mem_refine, parent_cubeOf (C.s_side_dvd_r hj)]
  exact mem_unionSites.1 hz

end CubeSystem

/-! ### The data of the new sequence -/

namespace Label

variable {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} {hr : G.IsLogRadius r}
  {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {hk : n < C.k} {hLR : 27 < 8 * C.L * C.R (n + 1)}

/-- **The data after a step are regular on the sequence of the step** (Core, the proof of
`lem:old-tests`(ii), "The data"): on a set `W`, if the data of the label with `V_n` are regular
with the constant `ε₁` on the sequence of the label, and the plaquettes of the data of the layer
`n + 1` of the sequence of the step are at most `ε₁` for the field `V_{n+1} = M(V_n)`, then the
data after the step (`Data.afterStep`) are regular with the constant `ε₁` on the sequence of the
step.  The layers below `n` are those of the label with the same data; the plaquettes of the data
of the layer `n` of the step, with no corner in `Ω_{n+1}`, are plaquettes of the data of the layer
`n` of the label, the top layer, with the same datum `V_n`; on the layer `n + 1` the data read
`V_{n+1}` on the bonds with an end in `Ω_{n+1}` and the average `M(V_n) = V_{n+1}` on the others;
and there are no layers above. -/
theorem isRegularData_stepSeq_afterStep (Ω : ℓ.newRegions hk) {W : Finset (Site C.size)}
    {V : Data G C.toScales} {Vn : GField G (C.cellNum n)} {ε₁ : ℝ}
    (hold : IsRegularData hr ℓ.toDomainSeq W (Function.update V n Vn) ε₁)
    (hnew : ∀ p ∈ (ℓ.stepSeq hLR Ω).layerPlaquettes (n + 1) hk,
      DomainSeq.plaqCornerSites (n + 1) hk p ⊆ W →
        (plaqDev (stepAverage C.toScales hr n hk Vn) p : ℝ) ≤ ε₁) :
    IsRegularData hr (ℓ.stepSeq hLR Ω) W (Data.afterStep hr n hk V Vn) ε₁ := by
  intro j hj p hp hpW
  rcases lt_trichotomy j (n + 1) with hjn | rfl | hjn
  · -- the layers up to `n`: the data and the domains of the label
    have hΩ : ∀ i ≤ n, (ℓ.stepSeq hLR Ω).Ω i = ℓ.toDomainSeq.Ω i := fun i hi ↦
      stepSeq_Ω_of_ne Ω (by omega)
    have hdata : ∀ i ≤ n, Data.afterStep hr n hk V Vn i = Function.update V n Vn i :=
      fun i hi ↦ Data.afterStep_of_ne_succ (by omega)
    have heq : dataPlaqField hr (ℓ.stepSeq hLR Ω) (Data.afterStep hr n hk V Vn) j hj =
        dataPlaqField hr ℓ.toDomainSeq (Function.update V n Vn) j hj := by
      cases j with
      | zero => exact hdata 0 (Nat.zero_le _)
      | succ i =>
        simp only [dataPlaqField, hΩ (i + 1) (by omega), hdata (i + 1) (by omega),
          hdata i (by omega)]
    obtain ⟨hlt, hcorner, hnot⟩ := (ℓ.stepSeq hLR Ω).mem_layerPlaquettes.1 hp
    refine heq ▸ hold j hj p (ℓ.toDomainSeq.mem_layerPlaquettes.2 ⟨hlt, ?_, fun x hx ↦ ?_⟩) hpW
    · rwa [← hΩ j (by omega)]
    · rcases (Nat.lt_succ_iff.1 hjn).lt_or_eq with hjn' | rfl
      · rw [← hΩ (j + 1) (by omega)]
        exact hnot x hx
      · change x ∉ ℓ.Ω (j + 1)
        rw [ℓ.Ω_of_lt _ (by omega)]
        exact notMem_empty x
  · -- the layer `n + 1`: the data are `M(V_n)`
    have heq : dataPlaqField hr (ℓ.stepSeq hLR Ω) (Data.afterStep hr n hk V Vn) (n + 1) hj =
        stepAverage C.toScales hr n hk Vn := by
      funext μ y
      simp only [dataPlaqField, Data.afterStep_succ, Data.afterStep_self]
      split_ifs <;> rfl
    rw [heq]
    exact hnew p hp hpW
  · -- no layers above `n + 1`
    obtain ⟨-, ⟨x, -, hx⟩, -⟩ := (ℓ.stepSeq hLR Ω).mem_layerPlaquettes.1 hp
    rw [stepSeq_Ω_of_ne Ω hjn.ne', ℓ.Ω_of_lt j (by omega)] at hx
    exact absurd hx (notMem_empty x)

end Label

namespace HistoryTests

variable {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N] {C : CubeSystem}
  (H : HistoryTests C G) {n : ℕ} {hk : n < C.k}

/-- **The plaquettes of `V_{n+1}` at a tested cube** (Core, the first paragraph of the proof of
`lem:old-tests`(i), `prop:regular-averages`(ii) with `i = 0` and `j = n + 1` for
`U'' = U_{n+1,□''}(V_{n+1})`): if the plaquette tests of a step on a set `X` do not vanish at
`V_n`, then for a cube `□''` of `𝗌_{n+1}` in `X` and a plaquette `p'` of `T^{(n+1)}` with its
corners in `□''^∼`, `|V_{n+1}(∂p') - 1| ≤ 2 (1 + κ_s) ε_{n+1}`, where `V_{n+1} = M(V_n)`.  The
factor `χ̄(f_{□''}(V_{n+1})/ε_{n+1})` does not vanish, so that `f_{□''}(V_{n+1}) < (1 + κ_s)
ε_{n+1}` (`softChi_div_pos_iff`), and `plaqDev_le_two_mul_of_cubeTest_le` applies for
`M₁ ≤ M_c ≤ M₂`, `R_{n+1} ≥ 20` and `(1 + κ_s) ε_{n+1} ≤ c₂`. -/
theorem plaqDev_stepAverage_le_of_plaquetteTestProduct_ne_zero
    (hM₁ : H.cubeTest.M₁ ≤ C.L ^ H.cubeTest.eMc) (hM₂ : H.cubeTest.eMc ≤ C.eM₂)
    (hR : 20 ≤ C.R (n + 1)) (hκ : 0 < H.κs) (hε₀ : H.ε (n + 1) ≠ 0) (hε : H.ε (n + 1) ≠ ⊤)
    (hc : (1 + H.κs) * (H.ε (n + 1)).toReal ≤ regAvgSmallConst G H.cubeTest.r C.L)
    {X : Finset (Site C.size)} {Vn : GField G (C.cellNum n)}
    (htest : H.plaquetteTestProduct n hk X Vn ≠ 0) {c : (C.s (n + 1) hk).Idx}
    (hcX : c ∈ (C.s (n + 1) hk).inner X) {p : Site (C.cellNum (n + 1)) × Fin 4 × Fin 4}
    (hp : DomainSeq.plaqCornerSites (n + 1) hk p ⊆ cubeSupport C (n + 1) hk c 1) :
    (plaqDev (stepAverage C.toScales H.cubeTest.hr n hk Vn) p : ℝ) ≤
      2 * ((1 + H.κs) * (H.ε (n + 1)).toReal) := by
  have hfac := H.plaquetteTestProduct_ne_zero_iff.1 htest c hcX
  have hlt := (softChi_div_pos_iff hκ hε₀ hε).1 ((softChi_nonneg _ _).lt_of_ne' hfac)
  have heq : (1 + ENNReal.ofReal H.κs) * H.ε (n + 1) =
      ENNReal.ofReal ((1 + H.κs) * (H.ε (n + 1)).toReal) := by
    rw [ENNReal.ofReal_mul (by linarith), ENNReal.ofReal_toReal hε, ENNReal.ofReal_add zero_le_one
      hκ.le, ENNReal.ofReal_one]
  exact plaqDev_le_two_mul_of_cubeTest_le hM₁ hM₂ hR (by positivity) hc
    ((heq ▸ hlt).le) hp

end HistoryTests

/-! ### The first assertion of `lem:old-tests`(ii) -/

namespace HistoryTests

variable {G : GaugeGroup N} {C : CubeSystem} {H : HistoryTests C G}

/-- **`2 (1 + κ_s) ε_{n+1} ≤ ε'`** (Core, the proof of `lem:old-tests`(ii), "The data";
upstream's `OldTestsArith.new_data`): `ε_{n+1} ≤ 2 ε_n ≤ L² ε_n` and `ε_n ≤ ε̂`. -/
theorem OldTestsParams.two_mul_ε_succ_le_newDataConstant
    {n : ℕ} {ℓ : Label C n} {hk : n < C.k} {σ : ℓ.StepChoice hk}
    {hLR : 27 < 8 * C.L * C.R (n + 1)} {eM₁ : ℕ} {heM₁ : eM₁ ≤ C.mT + C.k} {R₂ : ℕ}
    {W : (ℓ.step σ hLR).toDomainSeq.Support eM₁ heM₁ R₂} {ε : ℝ} {O O' : OldTestsConstants}
    (hnum : H.OldTestsNumbers O' n) (h : H.OldTestsParams O ℓ σ hLR W ε) :
    2 * ((1 + H.κs) * (H.ε (n + 1)).toReal) ≤ H.newDataConstant ε := by
  have hε₀ := h.pos hnum
  have hεn : (H.ε n).toReal ≤ ε := ENNReal.toReal_le_of_le_ofReal hε₀.le h.ε_le
  have hsucc : (H.ε (n + 1)).toReal ≤ 2 * (H.ε n).toReal := by
    rw [← ENNReal.toReal_ofNat, ← ENNReal.toReal_mul]
    exact ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofNat_ne_top hnum.ε_ne_top)
      hnum.ε_succ_le
  have hL : (3 : ℝ) ≤ C.L := by exact_mod_cast C.three_le_L
  have hκ := hnum.κs_pos.le
  have h1 := OldTestsArith.new_data hκ hL hsucc ENNReal.toReal_nonneg
  have h2 : 2 * (C.L : ℝ) ^ 2 * (1 + H.κs) * (H.ε n).toReal ≤
      2 * (C.L : ℝ) ^ 2 * (1 + H.κs) * ε :=
    mul_le_mul_of_nonneg_left hεn (by positivity)
  rw [HistoryTests.newDataConstant]
  linarith

end HistoryTests

namespace OldTestsConstants

variable {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N] {C : CubeSystem}
  {H : HistoryTests C G} {O : OldTestsConstants}

/-- **`lem:old-tests`(ii), first assertion, at numbers with `(5/4) c₈ ≤ c₂`** (Core, the proof of
(ii), "The data"): for tests whose numbers have `M₁ ≤ M_c`, and numbers `O` of the lemma with
`(5/4) c₈ ≤ c₂` (`regAvgSmallConst`), the data of the new sequence of every step are regular with
the constant `ε'` on `W` (`OldTestsConstants.NewDataRegular`), wherever the data of the label with
`V_n` are and the plaquette tests of `def:step-regions`(i) on `Ω^{∼2}_{n+1}` do not vanish.

The layers up to `n` are those of the label (`Label.isRegularData_stepSeq_afterStep`).  A
plaquette of the data of the layer `n + 1` has a corner `z` in `Ω_{n+1}`, whose cube `□''` of
`𝗌_{n+1}` lies in `Ω_{n+1} ⊆ Ω^{∼2}_{n+1}` (`CubeSystem.cubeOf_mem_inner_unionSites`) and contains
the corners of the plaquette in `□''^∼` (`CubeSystem.plaqCornerSites_subset_cubeSupport_cubeOf`),
so that the plaquette is at most `2 (1 + κ_s) ε_{n+1}`
(`HistoryTests.plaqDev_stepAverage_le_of_plaquetteTestProduct_ne_zero`, with
`(1 + κ_s) ε_{n+1} ≤ (5/4) c₈ ≤ c₂`), which is at most `ε'`
(`OldTestsParams.two_mul_ε_succ_le_newDataConstant`). -/
theorem newDataRegular_of_c₈_le (hM₁ : H.cubeTest.M₁ ≤ C.L ^ H.cubeTest.eMc)
    (hc : 5 / 4 * O.c₈ ≤ regAvgSmallConst G H.cubeTest.r C.L) (eM₁ R₂ : ℕ) :
    O.NewDataRegular H eM₁ R₂ := by
  refine ⟨fun n hk ℓ σ hLR Vn V heM₁ W ε hnum htest hreg ↦ ?_⟩
  have hold := hreg.isRegularData
  generalize W.sites = Ws at hold ⊢
  rw [Label.toDomainSeq_step]
  refine Label.isRegularData_stepSeq_afterStep σ.region hold fun p hp _ ↦ ?_
  obtain ⟨hlt, ⟨z, hz, hzΩ⟩, -⟩ := (ℓ.stepSeq hLR σ.region).mem_layerPlaquettes.1 hp
  rw [Label.stepSeq_Ω_succ] at hzΩ
  -- the numbers
  have hε := hnum.ε_succ_ne_top
  have hε₀ : H.ε (n + 1) ≠ 0 := by
    intro h0
    have := hnum.ε_le_two_mul_succ
    rw [h0, mul_zero, nonpos_iff_eq_zero] at this
    exact hnum.ε_pos.ne' this
  have hεc : (H.ε (n + 1)).toReal ≤ O.c₈ :=
    ENNReal.toReal_le_of_le_ofReal O.c₈_pos.le (hnum.ε_succ_le.trans hnum.two_mul_ε_le)
  have hκ := hnum.κs_le
  have hα : (1 + H.κs) * (H.ε (n + 1)).toReal ≤ regAvgSmallConst G H.cubeTest.r C.L := by
    refine le_trans ?_ hc
    nlinarith [hnum.κs_pos, ENNReal.toReal_nonneg (a := H.ε (n + 1))]
  -- the tested cube of the corner
  have hcX : (C.s (n + 1) hk).cubeOf z ∈ (C.s (n + 1) hk).inner (ℓ.stepTestRegion σ.region) :=
    C.cubeOf_mem_inner_unionSites (Label.unionSites_region_subset_stepTestRegion ℓ σ.region hzΩ)
  exact (H.plaqDev_stepAverage_le_of_plaquetteTestProduct_ne_zero hM₁ hnum.eMc_le_eM₂
    (by have := hnum.fifty_le_R; omega) hnum.κs_pos hε₀ hε hα htest hcX
    (C.plaqCornerSites_subset_cubeSupport_cubeOf hlt.ne hz)).trans
    (hreg.toOldTestsParams.two_mul_ε_succ_le_newDataConstant hnum)

end OldTestsConstants

/-! ### The numbers -/

namespace MinimiserConstants

variable {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N] {r : ℝ} {L : ℕ}

/-- **`lem:old-tests`(ii), first assertion** (Core): for numbers `K` of `thm:minimiser`, there
are, for every block size `M_c = L^{eMc}` beyond a bound, numbers `O₀` such that at all numbers
`O ≤ O₀`, for the tests of every cube system with the numbers `K` and `M_c`, the data of the new
sequence of a step are regular with the constant `ε' = 2 L² (1 + κ_s) ε̂` on `W`, where the
plaquette tests of the step do not vanish and the data of the label are regular
(`OldTestsConstants.NewDataRegular`).

The bound is `M_c ≥ M₁`, and the numbers `O₀` are `c₈ = (4/5) c₂`, `C₁₂ = 0` and `δ₂ = 1`
(`OldTestsConstants.newDataRegular_of_c₈_le`): the assertion reads neither `C₁₂` nor `δ₂`.  It
does not use `thm:minimiser` (`K.IsMinimalOrbit`): the numbers `K` enter through the tests only. -/
theorem exists_newDataRegular (K : MinimiserConstants G r L) (hr : G.IsLogRadius r)
    (hG : G.LieInput) :
    ∃ eMc₀ : ℕ, ∀ eMc : ℕ, eMc₀ ≤ eMc → ∃ O₀ : OldTestsConstants, ∀ O ≤ O₀,
      ∀ (C : CubeSystem) (H : HistoryTests C G), C.L = L → ∀ heMc : eMc ≤ C.mT,
        H.cubeTest = K.cubeTestParams hr hG C eMc heMc → O.NewDataRegular H K.eM₁ K.R₂ := by
  have hc₂ := regAvgSmallConst_pos G hr.pos (L := L) (by have := K.one_lt_L; omega)
  let O₀ : OldTestsConstants :=
    { c₈ := 4 / 5 * regAvgSmallConst G r L
      C₁₂ := 0
      δ₂ := 1
      c₈_pos := by positivity
      C₁₂_nonneg := le_rfl
      δ₂_pos := one_pos }
  refine ⟨K.eM₁, fun eMc he ↦ ⟨O₀, fun O hO C H hL heMc hH ↦ ?_⟩⟩
  subst hL
  refine OldTestsConstants.newDataRegular_of_c₈_le ?_ ?_ K.eM₁ K.R₂
  · rw [hH]
    exact Nat.pow_le_pow_right C.L_pos he
  · rw [hH]
    have h := hO.1
    change O.c₈ ≤ 4 / 5 * regAvgSmallConst G r C.L at h
    change 5 / 4 * O.c₈ ≤ regAvgSmallConst G r C.L
    linarith

end MinimiserConstants

end WilsonLoop

end CoreLean
