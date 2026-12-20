import CoreLean.SFAnalyticTorus
import CoreLean.WilsonLoop.Core.CriticalPathLinear
import CoreLean.WilsonLoop.Core.LandauConstraintMap
import CoreLean.WilsonLoop.Core.SequenceAveragesNearOne
import CoreLean.WilsonLoop.ForMathlib.Analysis.Analytic.LinearMap
import CoreLean.WilsonLoop.Lattice.ConfigCastSupport
import CoreLean.WilsonLoop.Lattice.CurrentAnalytic
import CoreLean.WilsonLoop.Lattice.SpacingHomogeneity

/-!
# The criticality of the Landau system as a map of the fine fields

Core `def:minimal`(i), `thm:minimiser`(ii), `thm:background-field`(ii), `lem:current-expansion`;
Supplement `S-lem:level-lift`(ii), `S-lem:alias-summability`(i), `S-lem:top-taylor` (i).  The
configuration `U(B) = e^{ia₀𝓗(ℓB)}` in the Landau gauge of the top level of the chain is critical
(`RetainedVariational.CriticalField`): its current `J(U)` is orthogonal to the forms `A` with values
in `𝔤` with `Q(U)A = 0`.  At `U = 1` this is the linear equation `E₂X = Π𝐇(1)X = 0` of the
derivative `X = DΦ(0)B` (`chainCriticalityOne`), `Π` the orthogonal projection onto the kernel of
the average `Q_{n+1}(1)` of the tower.

This file reads the criticality as a map of the fields of the fine lattice of the tower.  The
**criticality map** `F₂(X) = Π(X) J(X)` (`chainCriticalityMap`) is the orthogonal projection of the
current `J(X)` of `e^{iX}` at the spacing `1` (`chainCurrentAt`) onto the kernel of the linearised
average `Q(e^{iX})` of the torus sequence, read on the tower (`chainAverageAt`).  It is real
analytic at `0` (`analyticAt_chainCriticalityMap`): `Q(e^{iX})` and `J(X)` are, and `Q(1)` is
onto, so the projections onto the kernels are (`AnalyticAt.starProjection_ker`).  Its derivative
at `0` is `E₂ = Π𝐇(1)` (`hasFDerivAt_chainCriticalityMap`): `J(0) = 0`, `DJ(0) = 𝐇(1)`
(`hasFDerivAt_chainCurrentAt`), and `Q(1)` is a multiple of the average of the tower
(`chainAverageAt_zero`).  At the lift `Φ(B)` of a field `B` of the top lattice it vanishes
(`eventually_chainCriticalityMap_formCast_landauLift`): `e^{iΦ(B)} = U(B)` is critical, the
criticality does not depend on the spacing of the current
(`RetainedVariational.CriticalField.pairForm1_one_current_eq_zero`), and near `0` the average
`Q(e^{iX})` preserves the forms with values in `𝔤` (`eventually_Qseq_cfgX_mem_lie`), so that its
kernel among them is that of its compression.

## Main definitions

* `ZeroCouplingSetting.chainConfigAt P n m X`: `e^{iX}` on the fine lattice of the torus sequence.
* `ZeroCouplingSetting.chainAverageAt P n m X`: the linearised average `Q(e^{iX})`, compressed to
  `𝔤` and read on the tower.
* `ZeroCouplingSetting.chainCurrentAt P n m X`: the current of `e^{iX}` at the spacing `1`.
* `ZeroCouplingSetting.chainCriticalityMap P n m`: the criticality map `F₂`.

## Main statements

* `RetainedVariational.CriticalField.pairForm1_one_current_eq_zero`: criticality for the current at
  the spacing `1`.
* `ZeroCouplingSetting.chainAverageAt_zero`: `Q(1) = L^{-2(n+1)} Q_{n+1}(1)`.
* `ZeroCouplingSetting.hasFDerivAt_chainCurrentAt`: `DJ(0) = 𝐇(1)`.
* `ZeroCouplingSetting.analyticAt_chainCriticalityMap`,
  `ZeroCouplingSetting.hasFDerivAt_chainCriticalityMap`: `F₂` is analytic at `0` with
  `DF₂(0) = E₂`.
* `ZeroCouplingSetting.eventually_chainCriticalityMap_formCast_landauLift`: `F₂(Φ(B)) = 0` near
  `0`.

## References

* Core `def:minimal`(i), `thm:minimiser`(ii), `thm:background-field`(ii),
  `lem:current-expansion`, `prop:relative-average`(i).
* Supplement (`BALABAN_SUPPLEMENT.tex`) `S-lem:level-lift`(ii), `S-lem:alias-summability`(i),
  `S-lem:top-taylor` (i).
-/

open Filter
open scoped Topology Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open _root_.CoreLean.GaugeGroup

local notation "Mat" => Matrix (Fin _) (Fin _) ℂ

/-! ### Criticality at the spacing `1` -/

/-- **A critical field is critical for the current at the spacing `1`** (Core `def:minimal`(i),
`thm:minimiser`(ii)): the current and the pairing of `1`-forms are homogeneous in the spacing, of
the degrees `-3` and `4` (`current_mul_spacing`, `ConcretePairing.pairForm1_mul_spacing`), so that
the orthogonality of the current at the spacing `a₀` to the forms `A` with values in `𝔤` and
`Q(U)A = 0` is that of the current at the spacing `1`. -/
theorem RetainedVariational.CriticalField.pairForm1_one_current_eq_zero {N : ℕ} [NeZero N]
    {G : GaugeGroup N} {hG : G.LieInput} {S : Lattices.SeqDom}
    {U : Config N (SequenceAverages.N0 S)} (h : RetainedVariational.CriticalField S hG U)
    {A : Form1 N (SequenceAverages.N0 S)} (hA : ∀ μ x, A μ x ∈ G.lie)
    (hQ : SequenceAverages.Qseq S (fun _ ↦ True) (fun W ↦ LogM (W : Matrix (Fin N) (Fin N) ℂ)) U
      A = 0) :
    ConcretePairing.pairForm1 1 A (current 1 hG U) = 0 := by
  have ha : PairConcrete.aC S ≠ 0 :=
    Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne'
  have h := h A hA hQ
  rw [← mul_one (PairConcrete.aC S), ConcretePairing.pairForm1_mul_spacing,
    current_mul_spacing] at h
  simp only [LinearMap.smul_apply, map_smul, smul_eq_mul] at h
  simpa [ha] using h

namespace ZeroCouplingSetting

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}
  (P : ZeroCouplingSetting G L)

/-! ### The configuration, the average and the current at a field -/

/-- **The configuration `e^{iX}` of a field `X` of the fine lattice of the tower**, read on the fine
lattice of the torus sequence of the chain (`chainFineForm`). -/
def chainConfigAt (n m : ℕ)
    (X : Fin 4 × Site (P.levelSize n m 0) → LieSpace G.lieInput_of_compactSpace) :
    Config N (SequenceAverages.N0 (P.chainTorus n m).toSeqDom) :=
  SFBox.cfgX (P.chainFineForm n m X)

/-- `e^{i0} = 1`. -/
@[simp]
theorem chainConfigAt_zero (n m : ℕ) : P.chainConfigAt n m 0 = RelativeAverage.oneC := by
  rw [chainConfigAt, map_zero, SFBox.cfgX_zero]

/-- **The linearised average at a field** (Core `def:operators`(i), `prop:relative-average`(i)):
the linear part `Q(e^{iX})` of the relative average of the torus sequence of the chain at `e^{iX}`
(`chainConfigAt`), on the forms with values in `𝔤` read on the fine lattice of the tower
(`chainFineForm`), read on the bonds of the single layer `T^{(n+1)}` and projected onto `𝔤`
(`chainTopRows`).  At `X = 0` it is `L^{-2(n+1)}` times the average `Q_{n+1}(1)` of the tower
(`chainAverageAt_zero`). -/
def chainAverageAt (n m : ℕ)
    (X : Fin 4 × Site (P.levelSize n m 0) → LieSpace G.lieInput_of_compactSpace) :
    LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelSize n m 0)) →ₗ[ℝ]
      LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelSize n m (n + 1))) :=
  (P.chainTopRows n m).toLinearMap ∘ₗ
    ((SequenceAverages.Qseq (P.chainTorus n m).toSeqDom (fun _ ↦ True)
      (fun W ↦ LogM (W : Mat)) (P.chainConfigAt n m X)).restrictScalars ℝ) ∘ₗ
    (P.chainFineForm n m).toLinearMap ∘ₗ (WithLp.linearEquiv 2 ℝ _).toLinearMap

theorem chainAverageAt_apply (n m : ℕ)
    (X : Fin 4 × Site (P.levelSize n m 0) → LieSpace G.lieInput_of_compactSpace)
    (A : LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelSize n m 0))) :
    P.chainAverageAt n m X A = P.chainTopRows n m
      (SequenceAverages.Qseq (P.chainTorus n m).toSeqDom (fun _ ↦ True)
        (fun W ↦ LogM (W : Mat)) (P.chainConfigAt n m X) (P.chainFineForm n m A.ofLp)) :=
  rfl

/-- **`Q(1) = L^{-2(n+1)} Q_{n+1}(1)`** (`chainAverageOne_toLp`): at `X = 0` the linearised
average is the average of the tower, up to the normalisation of its steps. -/
theorem chainAverageAt_zero (n m : ℕ) :
    P.chainAverageAt n m 0 =
      ((((P.chainScales n m).L ^ (2 * (n + 1)) : ℕ) : ℝ))⁻¹ • P.chainAverageOne n m := by
  have hL : ((((P.chainScales n m).L ^ (2 * (n + 1)) : ℕ) : ℝ)) ≠ 0 :=
    Nat.cast_ne_zero.2 (pow_ne_zero _ (P.chainScales n m).L_pos.ne')
  refine LinearMap.ext fun A ↦ ?_
  rw [LinearMap.smul_apply, show A = WithLp.toLp 2 A.ofLp from rfl, chainAverageOne_toLp,
    inv_smul_smul₀ hL, chainAverageAt_apply, chainConfigAt_zero]

/-- **The kernel of `Q(1)` is that of the average `Q_{n+1}(1)` of the tower**
(`chainAverageAt_zero`). -/
theorem ker_chainAverageAt_zero (n m : ℕ) :
    LinearMap.ker (P.chainAverageAt n m 0) = LinearMap.ker (P.chainAverageOne n m) := by
  rw [chainAverageAt_zero, LinearMap.ker_smul _ _ (inv_ne_zero (Nat.cast_ne_zero.2
    (pow_ne_zero _ (P.chainScales n m).L_pos.ne')))]

/-- **`Q(1)` is onto** (`surjective_seqComp_chainLevelStep_one`, `chainAverageAt_zero`). -/
theorem surjective_chainAverageAt_zero (n m : ℕ) :
    Function.Surjective (P.chainAverageAt n m 0) := by
  have hL : ((((P.chainScales n m).L ^ (2 * (n + 1)) : ℕ) : ℝ)) ≠ 0 :=
    Nat.cast_ne_zero.2 (pow_ne_zero _ (P.chainScales n m).L_pos.ne')
  intro y
  obtain ⟨x, hx⟩ := P.surjective_seqComp_chainLevelStep_one m le_rfl
    ((((P.chainScales n m).L ^ (2 * (n + 1)) : ℕ) : ℝ) • y)
  refine ⟨x, ?_⟩
  rw [chainAverageAt_zero, LinearMap.smul_apply, hx, inv_smul_smul₀ hL]

/-- **The linearised average is real analytic in the field** (Core `prop:relative-average`(i),
`lem:average-domain`(ii)): `Q(𝐔)A` is holomorphic along the holomorphic family `Y ↦ e^{iY}` through
`1` (`SequenceAverages.analyticAt_Qseq_LogM_of_eq_one`), and `X ↦ e^{iX}` is its restriction to the
real linear forms with values in `𝔤` (`chainFineForm`). -/
theorem analyticAt_chainAverageAt_apply (n m : ℕ)
    (A : LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelSize n m 0))) :
    AnalyticAt ℝ (fun X ↦ P.chainAverageAt n m X A) 0 := by
  set T := (P.chainTorus n m).toSeqDom
  have hQ : AnalyticAt ℂ (fun Y ↦ SequenceAverages.Qseq T (fun _ ↦ True)
      (fun W ↦ LogM (W : Mat)) (SFBox.cfgX Y) (P.chainFineForm n m A.ofLp)) 0 :=
    SequenceAverages.analyticAt_Qseq_LogM_of_eq_one T
      (fun σ w ↦ SFBounds.cfgX_analyticAt 0 σ w)
      (by rw [SFBox.cfgX_zero, RelativeAverage.oneC_eq_one]) _
  exact ((P.chainTopRows n m).analyticAt _).comp
    (AnalyticAt.comp_of_eq hQ.restrictScalars ((P.chainFineForm n m).analyticAt 0) (map_zero _))

/-- **The current of `e^{iX}` at the spacing `1`** (Core `def:current`(ii), `eq:current`), on the
fine lattice of the tower, projected onto `𝔤`.  It vanishes at `X = 0` and its derivative there is
the Hessian `𝐇(1)` (`hasFDerivAt_chainCurrentAt`). -/
def chainCurrentAt (n m : ℕ)
    (X : Fin 4 × Site (P.levelSize n m 0) → LieSpace G.lieInput_of_compactSpace) :
    LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelSize n m 0)) :=
  LieSpace.projForm1L2 G.lieInput_of_compactSpace _
    (current 1 G.lieInput_of_compactSpace (SFBox.cfgX (valForm G.lieInput_of_compactSpace X)))

/-- `J(0) = 0`: the current of the trivial configuration vanishes. -/
@[simp]
theorem chainCurrentAt_zero (n m : ℕ) : P.chainCurrentAt n m 0 = 0 := by
  rw [chainCurrentAt, map_zero, SFBox.cfgX_zero, current_oneC, map_zero]

/-- **The current at the spacing `1` is real analytic in the field** (`analyticAt_current`,
`SFBounds.cfgX_analyticAt`). -/
theorem analyticAt_chainCurrentAt (n m : ℕ) : AnalyticAt ℝ (P.chainCurrentAt n m) 0 := by
  have hJ : AnalyticAt ℂ (fun Y ↦ current 1 G.lieInput_of_compactSpace
      (SFBox.cfgX (Y : Form1 N (P.levelSize n m 0)))) 0 :=
    analyticAt_current 1 _ fun μ x ↦ SFBounds.cfgX_analyticAt 0 μ x
  exact ((LinearMap.toContinuousLinearMap (LieSpace.projForm1L2 G.lieInput_of_compactSpace
    (P.levelSize n m 0))).analyticAt _).comp (AnalyticAt.comp_of_eq hJ.restrictScalars
      ((LinearMap.toContinuousLinearMap
        (valForm G.lieInput_of_compactSpace (n := P.levelSize n m 0))).analyticAt 0)
      (map_zero _))

/-- **`DJ(0) = 𝐇(1)`** (Core `lem:current-expansion`(i) at `U = 1`, `def:hessian`): the derivative
at `0` of the current of `e^{iX}` at the spacing `1` is `D^*D` (`hasFDerivAt_current_expMul_oneC`),
which projected onto `𝔤` is the Hessian `𝐇(1)` of the fine lattice (`levelHessian`,
`RetainedUnit.hessLin_oneC`). -/
theorem hasFDerivAt_chainCurrentAt (n m : ℕ) :
    HasFDerivAt (P.chainCurrentAt n m)
      (LinearMap.toContinuousLinearMap
        (levelHessian G.lieInput_of_compactSpace (1 : Config N (P.levelSize n m 0)) ∘ₗ
          (WithLp.linearEquiv 2 ℝ (Fin 4 × Site (P.levelSize n m 0) →
            LieSpace G.lieInput_of_compactSpace)).symm.toLinearMap)) 0 := by
  set ι := LinearMap.toContinuousLinearMap
    (valForm G.lieInput_of_compactSpace (n := P.levelSize n m 0))
  have hι : ∀ v μ x, ι v μ x ∈ G.lieC := fun v μ x ↦
    GaugeGroup.lie_subset_lieC (LieSpace.val_mem _)
  have h := (LinearMap.toContinuousLinearMap (LieSpace.projForm1L2 G.lieInput_of_compactSpace
    (P.levelSize n m 0))).hasFDerivAt.comp 0
      (hasFDerivAt_current_expMul_oneC 1 G.lieInput_of_compactSpace one_ne_zero ι hι)
  have he : P.chainCurrentAt n m = fun X ↦ LieSpace.projForm1L2 G.lieInput_of_compactSpace _
      (current 1 G.lieInput_of_compactSpace (expMul 1 (ι X) RelativeAverage.oneC)) := by
    funext X
    rw [chainCurrentAt, SFBox.cfgX_eq_expMul one_ne_zero, inv_one, one_smul]
    rfl
  rw [he]
  refine h.congr_fderiv (ContinuousLinearMap.ext fun X ↦ ?_)
  simp only [ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap',
    LinearMap.comp_apply, levelHessian, LieSpace.compressForm1L2, LinearMap.restrictScalars_apply,
    ContinuousLinearMap.coe_restrictScalars', ← RelativeAverage.oneC_eq_one,
    RetainedUnit.hessLin_oneC, dStarD_apply]
  rfl

/-! ### The criticality map -/

/-- **The criticality map** `F₂(X) = Π(X) J(X)` (Core `def:minimal`(i), `thm:minimiser`(ii): a
field is critical when its current is orthogonal to the kernel of the linearised average): the
orthogonal projection of the current `J(X)` of `e^{iX}` at the spacing `1` (`chainCurrentAt`) onto
the kernel of the linearised average `Q(e^{iX})` (`chainAverageAt`).  Its derivative at `0` is the
criticality operator `E₂ = Π𝐇(1)` (`hasFDerivAt_chainCriticalityMap`), and it vanishes at the lift
`Φ(B)` of a field `B` of the top lattice (`eventually_chainCriticalityMap_formCast_landauLift`). -/
def chainCriticalityMap (n m : ℕ)
    (X : Fin 4 × Site (P.levelSize n m 0) → LieSpace G.lieInput_of_compactSpace) :
    LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelSize n m 0)) :=
  (LinearMap.ker (P.chainAverageAt n m X)).starProjection (P.chainCurrentAt n m X)

/-- **The projections onto the kernels of the linearised averages are analytic**
(`AnalyticAt.starProjection_ker`; `Q(1)` is onto, `surjective_chainAverageAt_zero`). -/
theorem analyticAt_starProjection_ker_chainAverageAt (n m : ℕ) :
    AnalyticAt ℝ (fun X ↦ LinearMap.toContinuousLinearMap
      ((LinearMap.ker (P.chainAverageAt n m X)).starProjection :
        Module.End ℝ (LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelSize n m 0)))))
      0 :=
  analyticAt_toContinuousLinearMap_iff.2 fun v ↦ AnalyticAt.starProjection_ker
    (P.analyticAt_chainAverageAt_apply n m) (P.surjective_chainAverageAt_zero n m) v

/-- **`F₂` is real analytic at `0`** (`analyticAt_starProjection_ker_chainAverageAt`,
`analyticAt_chainCurrentAt`). -/
theorem analyticAt_chainCriticalityMap (n m : ℕ) :
    AnalyticAt ℝ (P.chainCriticalityMap n m) 0 :=
  (P.analyticAt_starProjection_ker_chainAverageAt n m).clm_apply (P.analyticAt_chainCurrentAt n m)

/-- **`DF₂(0) = E₂ = Π𝐇(1)`** (Core `prop:fixed-points`; Supplement `S-lem:alias-summability`(i)):
`J(0) = 0`, so the derivative of `Π(X)J(X)` at `0` is `Π(0) DJ(0)`, with `DJ(0) = 𝐇(1)`
(`hasFDerivAt_chainCurrentAt`) and `Π(0)` the projection onto the kernel of the average of the
tower (`ker_chainAverageAt_zero`, `chainAverageKerProjOne_eq_starProjection`). -/
theorem hasFDerivAt_chainCriticalityMap (n m : ℕ) :
    HasFDerivAt (P.chainCriticalityMap n m)
      (LinearMap.toContinuousLinearMap (P.chainCriticalityOne n m ∘ₗ
        (WithLp.linearEquiv 2 ℝ (Fin 4 × Site (P.levelSize n m 0) →
          LieSpace G.lieInput_of_compactSpace)).symm.toLinearMap)) 0 := by
  have h := (P.analyticAt_starProjection_ker_chainAverageAt n m).differentiableAt.hasFDerivAt
    |>.clm_apply (P.hasFDerivAt_chainCurrentAt n m)
  refine h.congr_fderiv (ContinuousLinearMap.ext fun X ↦ ?_)
  rw [chainCurrentAt_zero, map_zero, add_zero, ker_chainAverageAt_zero, chainCriticalityOne,
    chainAverageKerProjOne_eq_starProjection]
  rfl

omit [NeZero N] in
/-- The pairing of a field and of the current of `e^{iY}` at the spacing `1`, read on a lattice
of the same size. -/
private theorem pairForm1_one_current_cast {n n' : ℕ} [NeZero n] [NeZero n'] (h : n' = n)
    (δ : LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site n))
    (Y : Fin 4 × Site n → LieSpace G.lieInput_of_compactSpace) :
    ConcretePairing.pairForm1 1 (fun μ x ↦ LieSpace.val (δ.ofLp (μ, x.cast h)))
        (current 1 G.lieInput_of_compactSpace
          (SFBox.cfgX fun μ x ↦ LieSpace.val (Y (μ, x.cast h)))) =
      ConcretePairing.pairForm1 1 (LieSpace.valForm1L2 G.lieInput_of_compactSpace n δ)
        (current 1 G.lieInput_of_compactSpace
          (SFBox.cfgX (valForm G.lieInput_of_compactSpace Y))) := by
  subst h
  rfl

/-- **`F₂(Φ(B)) = 0` near `0`** (Core `thm:background-field`(ii), `def:minimal`(i)): in the regime,
on every torus of the chain, for `B` near `0` the criticality map vanishes at the lift `Φ(B)` of `B`
in the Landau gauge, transported to the lattice `T^{(0)}` of the tower (`landauLift`; this is
`chainLogField`).

Near `0`, `Φ(B) = a₀A` for a Landau critical field `A` of the data `e^{iℓB}`
(`eventually_exists_landauCriticalField_chainFineForm`), so `e^{iΦ(B)} = e^{ia₀A}` is critical: its
current at the spacing `1` is orthogonal to the forms `δ` with values in `𝔤` and `Q(e^{iΦ(B)})δ = 0`
(`RetainedVariational.CriticalField.pairForm1_one_current_eq_zero`).  Near `0`, `Q(e^{iX})`
preserves the forms with values in `𝔤` (`eventually_Qseq_cfgX_mem_lie`), so these are the kernel of
its compression `chainAverageAt`, and the projection of the current onto it vanishes. -/
theorem eventually_chainCriticalityMap_formCast_landauLift [ConnectedSpace G.carrier] :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ n m : ℕ, ∀ᶠ B in 𝓝 0,
      P.chainCriticalityMap n m
        (formCast _ (P.chainScales n m).size_eq_nn (P.landauLift n m B)) = 0 := by
  filter_upwards [eventually_exists_landauCriticalField_chainFineForm,
    eventually_analyticAt_landauLift, eventually_landauLift_zero] with P hA hφ h0 n m
  have h := P.N0_chainTorus_eq_levelSize n m
  set hG := G.lieInput_of_compactSpace
  set Φ := fun B ↦ formCast (LieSpace hG) (P.chainScales n m).size_eq_nn (P.landauLift n m B)
  have hY : Tendsto (fun B ↦ formCast (LieSpace hG) h.symm (Φ B)) (𝓝 0) (𝓝 0) := by
    have hc := (hφ n m).continuousAt.tendsto
    rw [h0 n m] at hc
    exact ((LinearMap.continuous_of_finiteDimensional
      ((formCast (LieSpace hG) h.symm).toLinearMap ∘ₗ
        (formCast (LieSpace hG) (P.chainScales n m).size_eq_nn).toLinearMap)).tendsto' 0 0
          (map_zero _)).comp hc
  filter_upwards [hA n m, hY.eventually (eventually_Qseq_cfgX_mem_lie hG G.isClosed_mats
    (P.four_mul_L_le_chainTorus n m) (P.four_mul_hS_add_four_le_nn_chainTorus n m))]
    with B ⟨A, hc, hF⟩ hl
  have hU : P.chainConfigAt n m (Φ B) =
      AverageHolo.moveC RelativeAverage.oneC (PairConcrete.aC (P.chainTorus n m).toSeqDom • A) := by
    rw [chainConfigAt, hF]
    funext μ x
    simp [AverageHolo.moveC, SFBox.cfgX, RelativeAverage.oneC]
  rw [chainCriticalityMap, Submodule.starProjection_apply_eq_zero_iff, Submodule.mem_orthogonal]
  intro δ hδ
  rw [LinearMap.mem_ker, chainAverageAt_apply] at hδ
  have hQ := P.eq_zero_of_chainTopRows_eq_zero (hl _ fun _ _ ↦ LieSpace.val_mem _) hδ
  have hJ := RetainedVariational.CriticalField.pairForm1_one_current_eq_zero
    (U := P.chainConfigAt n m (Φ B)) (by rw [hU]; exact hc.criticalField)
    (fun _ _ ↦ LieSpace.val_mem _) hQ
  rw [chainCurrentAt, LieSpace.inner_projForm1L2, ← ConcretePairing.pairForm1_apply,
    ← pairForm1_one_current_cast h δ]
  exact (congrArg Complex.re hJ).trans Complex.zero_re

end ZeroCouplingSetting

end CoreLean.WilsonLoop
