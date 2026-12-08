import CoreLean.WilsonLoop.Core.GaussianNormalisation
import CoreLean.WilsonLoop.Core.MeanTransport
import CoreLean.WilsonLoop.Core.Minimiser
import CoreLean.WilsonLoop.Core.Polarisation
import CoreLean.WilsonLoop.Core.TorusChain

/-!
# The coefficients `b_{k+1}` at zero coupling

[WL] splits the coefficient `β_{k+1}` of the step `k + 1` into the part `b_{k+1}` of order zero in
the couplings and the part of the fluctuation integral proper (`eq:beta-split`):
`b_{k+1} = lim_m β(𝐄^{(k+1)}_{0,m})`, the limit along the chain `𝔗_∞` of the tori of the periods
`2L^m u` of the polarisation coefficients (`eq:polarisation-coefficient`) of the family of order
zero.  By [WL] `lem:zero-coupling-family` the moment of that family on a torus is the coefficient
of the function

`F_m(B) = log Z^{(k)}_{𝕋_m}(U_{k+1}(e^{iB}))`

of the unit fields `B` of `T^{(k+1)}` near `0`, with the Gaussian normalisation `Z^{(k)}` of
`eq:gaussian-normalisation` and the minimal configuration `U_{k+1}(e^{iB})` of the data `e^{iB}` in
the axial gauge (Core `eq:moved-minimiser` at the trivial base, `def:polarisation`).  This file
*defines* `b_{k+1}` that way, from `gaussianNormalisation`, `DomainSeq.stepBackground` and
`polarisationBeta`, and states the results of [WL] about it.

## Main definitions

* `CoreLean.WilsonLoop.Data.expMul hG B V₀`: the data `V_B = e^{iB} V₀` of Core
  `thm:background-field`; `Data.expLayer hG j B`: the data `e^{iB}` on the layer `j` alone.
* `CoreLean.WilsonLoop.DomainSeq.movedMinimiser`: the minimal configuration `U(B)` for the data
  `V_B` in the axial gauge (Core `eq:moved-minimiser`), for any sequence of domains and base data.
* `CoreLean.WilsonLoop.torusMovedMinimiser`: its case `U_{n+1}(e^{iB})` at the trivial base on the
  torus sequence `𝕋 = Ω_1 = ⋯ = Ω_{n+1}`, for the mean transports (Core `def:polarisation`).
* `CoreLean.WilsonLoop.zeroCouplingFunction`: `B ↦ log Z^{(n)}(U_{n+1}(e^{iB}))`.
* `CoreLean.WilsonLoop.ZeroCouplingSetting G L`: the numbers of the construction which the
  objects above take (`r_G`, the numbers of `thm:minimiser`, `M = L^e`, `R`), with the conditions
  of the setting of a step; `ZeroCouplingSetting.regime G L`: the filter of the settings with
  `a^v_1` small and `M` large.
* `CoreLean.WilsonLoop.zeroCouplingMoment P n m`: `β(F_m)`, the polarisation coefficient of the
  function on `𝕋_m`.
* `CoreLean.WilsonLoop.zeroCouplingCoeff P n`: **`b_{n+1}`**, the limit of the moments.

## Main statements

* `CoreLean.WilsonLoop.ZeroCouplingSetting.eventually_regime_iff`,
  `CoreLean.WilsonLoop.ZeroCouplingSetting.regime_neBot`: what `∀ᶠ P in regime G L` says, and the
  existence of settings (`exists_isMinimalOrbit`).
* `CoreLean.WilsonLoop.ZeroCouplingSetting.fitsBlock_of_admitsStep`: on a torus of the chain which
  admits the step, the sequences of domains fit the numbers of `thm:minimiser` of the setting.
* `CoreLean.WilsonLoop.DomainSeq.movedMinimiser_one_zero`,
  `CoreLean.WilsonLoop.torusMovedMinimiser_zero`,
  `CoreLean.WilsonLoop.ZeroCouplingSetting.chainMinimiser_zero`: `U(0) = U_0 = 1` at the trivial
  base (Core `eq:moved-minimiser`, `def:polarisation`).
* Sorried, about the defined objects:
  - `analyticAt_zeroCouplingFunction`, `eventually_pos_gaussianNormalisation_torusMovedMinimiser`,
    `zeroCouplingFunction_comp_adField`, `zeroCouplingFunction_comp_translateBond`: the function is
    analytic at `0`, the normalisation is positive there, and the function is invariant under the
    constant gauge transformations and the translations of `T^{(n+1)}` (Core `def:polarisation`,
    `thm:background-field`, `lem:problem-covariance`);
  - `exists_tendsto_zeroCouplingMoment`: the limit exists ([WL] `lem:infinite-volume`(iii));
  - `eventuallyConst_zeroCouplingCoeff`: `b` does not depend on the setting ([WL]
    `eq:beta-split`);
  - `exists_abs_sum_zeroCouplingCoeff_sub_le`: **the one-loop window** ([WL]
    `thm:one-loop-window`).
* `CoreLean.WilsonLoop.tendsto_zeroCouplingMoment`: the moments converge to `b_{n+1}`.

## Implementation notes

* **The chain.**  The tori of the chain are `Scales.torusChain` (`Core/TorusChain.lean`): the
  scales of `𝕋_m` with `k = n + 1` steps, shifted in `m`, which does not change the limit.
* **The axial gauge.**  The Core takes `U(B)` in the axial gauge of the base configuration `U_0`;
  here it is the minimiser in the axial gauge of a transport rule (`DomainSeq.stepBackground`).  The
  two agree at the trivial base `U_0 = 1` with the mean rule, the case of `def:polarisation` used
  here.
* **The setting.**  The Lean objects take the numbers of the construction, which [WL] fixes once:
  the radius `r_G`, the numbers of `thm:minimiser` (`MinimiserConstants`), the block size `L^e`
  and the separation `R`; the transport rule is the mean rule of the step
  (`TransportRule.mean`).  [WL] says that `b_{k+1}` is determined by `L`, `G`, the averages and
  `k`; that it does not depend on the setting is `eventuallyConst_zeroCouplingCoeff` (owed).  The
  statements hold for the settings with `a^v_1` small and `M` large (`regime`), in the form of the
  statements about the steps (`StepPoint.blockSmallSteps`).
* **Total definitions.**  `F` is total: the minimiser is `1` off regular data, `Z = 0` off the
  regime where it is a Gaussian integral, and `log 0 = 0`.  The polarisation reads the germ of `F`
  at `0` only (`polarisation_congr`), so the statements about `F` are germs at `0`
  (`=ᶠ[𝓝 0]`, `AnalyticAt`).
* **The rate.**  [WL] `lem:infinite-volume`(iii) also bounds the distance of the moment on an
  admitting torus to the limit (Core `eq:infinite-volume-coefficient`); only the existence of the
  limit is stated here.

## References

* [WL] `def:construction`, `eq:beta-definition`, `eq:gaussian-normalisation`, `eq:beta-split`,
  `lem:zero-coupling-family`, `lem:infinite-volume`(iii), `thm:one-loop-window`, Section 4.1 (the
  chain `𝔗_∞`).
* Core, `eq:moved-minimiser`, `thm:background-field`, `def:polarisation`,
  `cor:infinite-volume-coefficient`.
-/

open Filter
open scoped Topology

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ}

open _root_.CoreLean.GaugeGroup

/-! ### The data `e^{iB} V₀` and the moved minimiser -/

namespace Data

variable {G : GaugeGroup N} {S : Scales} (hG : G.LieInput)

/-- **The data `V_B = e^{iB} V₀`** (Core, `thm:background-field`: `V_B(c) = e^{iB(c)} V₀(c)`), for
a function `B` on the positive bonds of the lattices `T^{(j)}` with values in `𝔤`. -/
def expMul (B : (j : ℕ) → Fin 4 × Site (S.cellNum j) → LieSpace hG) (V₀ : Data G S) : Data G S :=
  fun j μ x ↦ LieSpace.expChart (B j (μ, x)) * V₀ j μ x

@[simp]
theorem expMul_apply (B : (j : ℕ) → Fin 4 × Site (S.cellNum j) → LieSpace hG) (V₀ : Data G S)
    (j : ℕ) (μ : Fin 4) (x : Site (S.cellNum j)) :
    expMul hG B V₀ j μ x = LieSpace.expChart (B j (μ, x)) * V₀ j μ x :=
  rfl

/-- The data of `B = 0` are the base data. -/
@[simp]
theorem expMul_zero (V₀ : Data G S) : expMul hG 0 V₀ = V₀ := by
  funext j μ x
  simp [expMul]

/-- **The data `e^{iB}` on the layer `j`** at the trivial base: `V_B` for `V₀ = 1` and `B`
carried by the bonds of `T^{(j)}` (Core, `def:polarisation`). -/
def expLayer (j : ℕ) (B : Fin 4 × Site (S.cellNum j) → LieSpace hG) : Data G S :=
  expMul hG (Pi.single j B) 1

/-- The data `e^{iB}` on the layer `j` carry `e^{iB}` on that layer and are trivial on the
others. -/
theorem expLayer_eq_ofLayer (j : ℕ) (B : Fin 4 × Site (S.cellNum j) → LieSpace hG) :
    expLayer (S := S) hG j B = ofLayer j fun μ x ↦ LieSpace.expChart (B (μ, x)) := by
  funext i μ x
  rcases eq_or_ne i j with rfl | hi
  · simp [expLayer]
  · simp [expLayer, hi]

/-- The data of `B = 0` are trivial. -/
@[simp]
theorem expLayer_zero (j : ℕ) : expLayer (S := S) hG j 0 = 1 := by
  simp [expLayer]

end Data

namespace DomainSeq

variable [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} (hr : G.IsLogRadius r)
  {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} (D : DomainSeq S e he R) [NeZero R]
  (hG : G.LieInput) (𝔱 : TransportRule G S) (a₀v a₁v : ℝ)

/-- **The moved minimiser `U(B)`** (Core, `eq:moved-minimiser`, `thm:background-field`(iii)): the
minimal configuration of the torus for the data `V_B = e^{iB} V₀` in the axial gauge of the rule
`𝔱` (`stepBackground`, `Data.expMul`), with the numbers `a^v_0`, `a^v_1` of `thm:minimiser`.  By
`thm:background-field`(iii) it is the configuration of `thm:minimiser` for `V_B` in the axial
gauge; the Core takes the axial gauge of the base configuration `U_0`, which is the axial gauge
of the mean rule at the trivial base (`torusMovedMinimiser`). -/
def movedMinimiser (V₀ : Data G S) (B : (j : ℕ) → Fin 4 × Site (S.cellNum j) → LieSpace hG) :
    Config N S.size :=
  D.stepBackground hr hG 𝔱 a₀v a₁v (V₀.expMul hG B)

omit [NeZero N] [NeZero R] in
/-- At `B = 0` the moved minimiser is the minimiser of the base data. -/
@[simp]
theorem movedMinimiser_zero (V₀ : Data G S) :
    D.movedMinimiser hr hG 𝔱 a₀v a₁v V₀ 0 = D.stepBackground hr hG 𝔱 a₀v a₁v V₀ := by
  rw [movedMinimiser, Data.expMul_zero]

/-- **At `B = 0` and the trivial base the moved minimiser is trivial**, `U(0) = U_0 = 1` (Core,
`eq:moved-minimiser` at the trivial base `V₀ = U_0 = 1`, `def:polarisation`), for a connected
`G`, `2L ≤ RM`, the minimal orbit of the torus, `a^v_0, a^v_1 ≥ 0`, and a rule which transports the
trivial field trivially, such as the mean rule (`TransportRule.mean_transportsOne`):
`DomainSeq.stepBackground_one`. -/
theorem movedMinimiser_one_zero
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ))
    (hRM : 2 * S.L ≤ R * S.L ^ e) {B₃ : ℝ} (H : MinimalOrbit hr D Finset.univ hG a₀v a₁v B₃)
    (ha₀ : 0 ≤ a₀v) (ha₁ : 0 ≤ a₁v) (h𝔱 : 𝔱.TransportsOne) :
    D.movedMinimiser hr hG 𝔱 a₀v a₁v 1 0 = 1 := by
  rw [movedMinimiser_zero]
  exact D.stepBackground_one hr hG 𝔱 a₀v a₁v hconn hRM H ha₀ ha₁ h𝔱

end DomainSeq

section Moved

variable [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} (hr : G.IsLogRadius r)
  (hG : G.LieInput) (S : Scales) (e : ℕ) (he : e ≤ S.mT) (R : ℕ) [NeZero R] (a₀v a₁v : ℝ)
  (n : ℕ) (hn : n + 1 ≤ S.k)

/-- **The moved minimiser `U_{n+1}(e^{iB})` at the trivial base on the torus** (Core,
`def:polarisation`; `eq:moved-minimiser` with `V₀ = 1`, `U_0 = 1`): `DomainSeq.movedMinimiser`
on the torus sequence `𝕋 = Ω_1 = ⋯ = Ω_{n+1}` (`DomainSeq.torus`) with the mean transports
(`TransportRule.mean`), for `B` on the bonds of the layer `Γ_{n+1} = T^{(n+1)}`. -/
def torusMovedMinimiser (B : Fin 4 × Site (S.cellNum (n + 1)) → LieSpace hG) : Config N S.size :=
  (DomainSeq.torus S e he R (n + 1) hn).movedMinimiser hr hG (TransportRule.mean S hr hG) a₀v a₁v 1
    (Pi.single (n + 1) B)

omit [NeZero N] [NeZero R] in
/-- The moved minimiser at the trivial base is the minimiser of the torus for the data `e^{iB}`
of the layer `n + 1` (`Data.expLayer`). -/
theorem torusMovedMinimiser_eq (B : Fin 4 × Site (S.cellNum (n + 1)) → LieSpace hG) :
    torusMovedMinimiser hr hG S e he R a₀v a₁v n hn B =
      (DomainSeq.torus S e he R (n + 1) hn).stepBackground hr hG (TransportRule.mean S hr hG)
        a₀v a₁v (Data.expLayer hG (n + 1) B) :=
  rfl

/-- **`U_{n+1}(e^{i0}) = 1`** (Core, `def:polarisation`, `eq:moved-minimiser` at `B = 0`, with
`U_0 = id`): the moved minimiser of the torus at the trivial base is trivial at `B = 0`, for a
connected `G`, `2L ≤ RM`, the minimal orbit of the torus and `a^v_0, a^v_1 ≥ 0`
(`DomainSeq.movedMinimiser_one_zero` for the mean rule). -/
theorem torusMovedMinimiser_zero
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ))
    (hRM : 2 * S.L ≤ R * S.L ^ e) {B₃ : ℝ}
    (H : MinimalOrbit hr (DomainSeq.torus S e he R (n + 1) hn) Finset.univ hG a₀v a₁v B₃)
    (ha₀ : 0 ≤ a₀v) (ha₁ : 0 ≤ a₁v) : torusMovedMinimiser hr hG S e he R a₀v a₁v n hn 0 = 1 := by
  rw [torusMovedMinimiser, Pi.single_zero]
  exact DomainSeq.movedMinimiser_one_zero hr _ hG _ a₀v a₁v hconn hRM H ha₀ ha₁
    (TransportRule.mean_transportsOne hr hG)

/-- **The function `B ↦ log Z^{(n)}(U_{n+1}(e^{iB}))`** of the unit fields `B` of `T^{(n+1)}`
([WL] `lem:zero-coupling-family`, `eq:gaussian-normalisation`): its polarisation coefficient on a
torus is the moment `β(𝐄^{(n+1)}_0)` of the family of order zero.  It is the real logarithm of the
Gaussian normalisation (`gaussianNormalisation`), which is positive near `B = 0`
(`eventually_pos_gaussianNormalisation_torusMovedMinimiser`). -/
def zeroCouplingFunction (B : Fin 4 × Site (S.cellNum (n + 1)) → LieSpace hG) : ℝ :=
  Real.log (gaussianNormalisation hG S e he R r n hn
    (torusMovedMinimiser hr hG S e he R a₀v a₁v n hn B))

end Moved

/-! ### The setting -/

variable [NeZero N]

/-- **The numbers of the construction which enter `b_{k+1}`** in Lean: an odd blocking factor
`L ≥ 3`, a logarithm radius `r_G`, numbers `K` of `thm:minimiser` (`MinimiserConstants`) at which
its conclusion holds (`IsMinimalOrbit`), and a block size `M = L^e` and a separation `R` of the
sequences of domains which fit `K` (`MinimiserConstants.Fits`, except the size of the torus, which
the chain makes large) with `R ≥ 27` (Core, `def:step-setting`).  The transport rule is the mean
rule.  [WL] fixes these numbers once for the construction; `b` should not depend on them
(`eventuallyConst_zeroCouplingCoeff`). -/
structure ZeroCouplingSetting (G : GaugeGroup N) [CompactSpace G.carrier] (L : ℕ) where
  /-- The blocking factor is odd (Core, `def:lattices`). -/
  odd_L : Odd L
  /-- The blocking factor is at least `3` (Core, `def:lattices`). -/
  three_le_L : 3 ≤ L
  /-- The logarithm radius `r_G` of `lem:logarithm`, the radius of the averages. -/
  r : ℝ
  /-- `r` is a logarithm radius of `G` (`lem:logarithm`(ii)). -/
  isLogRadius : G.IsLogRadius r
  /-- The numbers `M₁`, `R₂`, `a^v_0`, `a^v_1`, `B₃` of `thm:minimiser`. -/
  K : MinimiserConstants G r L
  /-- The conclusion of `thm:minimiser` holds at the numbers `K` (`exists_isMinimalOrbit`). -/
  isMinimalOrbit : K.IsMinimalOrbit isLogRadius G.lieInput_of_compactSpace
  /-- The exponent of the block size `M = L^e` of the sequences of domains. -/
  e : ℕ
  /-- The separation `R` of the sequences of domains. -/
  R : ℕ
  /-- `R ≥ 27` (Core, `def:step-setting`). -/
  twentySeven_le_R : 27 ≤ R
  /-- The block size is at least `M₁` (`DomainSeq.FitsBlock`). -/
  eM₁_le : K.eM₁ ≤ e
  /-- `R M ≥ R₂ M₁` (`DomainSeq.FitsBlock`). -/
  R₂_mul_le : K.R₂ * L ^ K.eM₁ ≤ R * L ^ e

namespace ZeroCouplingSetting

variable {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ} (P : ZeroCouplingSetting G L)

instance : NeZero P.R := ⟨by have := P.twentySeven_le_R; omega⟩

/-- The scales of the torus `𝕋_m` of the chain for the step `n + 1` (`Scales.torusChain`). -/
abbrev chainScales (n m : ℕ) : Scales :=
  Scales.torusChain L P.odd_L P.three_le_L n P.e m

/-- `U_{n+1}(e^{iB})` on the torus `𝕋_m` of the chain (`torusMovedMinimiser`), at the numbers of
the setting. -/
abbrev chainMinimiser (n m : ℕ)
    (B : Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) → LieSpace G.lieInput_of_compactSpace) :
    Config N (P.chainScales n m).size :=
  torusMovedMinimiser P.isLogRadius G.lieInput_of_compactSpace (P.chainScales n m) P.e
    Scales.le_mT_torusChain P.R P.K.a₀v P.K.a₁v n le_rfl B

/-- `Z^{(n)}` on the torus `𝕋_m` of the chain (`gaussianNormalisation`), at the numbers of the
setting. -/
abbrev chainNormalisation (n m : ℕ) (U : Config N (P.chainScales n m).size) : ℝ :=
  gaussianNormalisation G.lieInput_of_compactSpace (P.chainScales n m) P.e Scales.le_mT_torusChain
    P.R P.r n le_rfl U

/-- **`F_m`**: the function `B ↦ log Z^{(n)}(U_{n+1}(e^{iB}))` on the torus `𝕋_m` of the chain
(`zeroCouplingFunction`), at the numbers of the setting. -/
abbrev chainFunction (n m : ℕ) :
    (Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) → LieSpace G.lieInput_of_compactSpace) →
      ℝ :=
  zeroCouplingFunction P.isLogRadius G.lieInput_of_compactSpace (P.chainScales n m) P.e
    Scales.le_mT_torusChain P.R P.K.a₀v P.K.a₁v n le_rfl

/-- `2 B₃ a^v_1 > 0`. -/
theorem two_mul_B₃_mul_a₁v_pos : 0 < 2 * P.K.B₃ * P.K.a₁v :=
  mul_pos (mul_pos two_pos (zero_lt_one.trans_le P.K.one_le_B₃)) P.K.a₁v_pos

/-- **The sequences of domains of a torus of the chain fit the numbers of `thm:minimiser`** of
the setting (`DomainSeq.FitsBlock`, `MinimiserConstants.Fits`) when the torus admits the step:
`64 L^e ≤ 2L^{m_𝕋}` gives the condition `10 M₁ < L^{m_𝕋}` on the size of the torus, and the other
conditions are those of the setting. -/
theorem fitsBlock_of_admitsStep {n m : ℕ} (h : (P.chainScales n m).AdmitsStep (L ^ P.e) (n + 1))
    (D : DomainSeq (P.chainScales n m) P.e Scales.le_mT_torusChain P.R) :
    D.FitsBlock L P.K.eM₁ P.K.R₂ := by
  have h32 := Scales.AdmitsStep.thirtyTwo_mul_le h
  simp only [chainScales, Scales.torusChain_L, Scales.torusChain_k, Scales.torusChain_mT,
    Nat.add_sub_cancel] at h32
  have hL : 0 < L := by have := P.three_le_L; omega
  have hle : L ^ P.K.eM₁ ≤ L ^ P.e := Nat.pow_le_pow_right hL P.eM₁_le
  have hpos : 0 < L ^ P.K.eM₁ := pow_pos hL _
  exact
    { L_eq := rfl
      eM₁_le := P.eM₁_le
      R₂_mul_le := P.R₂_mul_le
      ten_mul_lt := by
        change 10 * L ^ P.K.eM₁ < L ^ (P.e + m + 1)
        omega }

variable (G L)

/-- **The settings with `a^v_1` small and `M` large**: `2 B₃ a^v_1 → 0` and `M = L^e → ∞`, the
infimum of the two comaps.  Its sets are generated by the sets of the settings with
`2 B₃ a^v_1 ≤ α` and `M_c ≤ L^e`, for the numbers `α > 0` and `M_c` (`hasBasis_regime`,
`eventually_regime_iff`).  It is the regime of the statements about the steps
(`StepPoint.smallSteps`, `StepPoint.blockSmallSteps`). -/
def regime : Filter (ZeroCouplingSetting G L) :=
  comap (fun P ↦ 2 * P.K.B₃ * P.K.a₁v) (𝓝 0) ⊓ comap (fun P ↦ L ^ P.e) atTop

/-- The basis of `regime`: the sets of the settings with `2 B₃ a^v_1 ≤ α` and `M_c ≤ L^e`, for
`α > 0`. -/
theorem hasBasis_regime :
    (regime G L).HasBasis (fun i : ℝ × ℕ ↦ 0 < i.1)
      fun i ↦ {P | 2 * P.K.B₃ * P.K.a₁v ≤ i.1 ∧ i.2 ≤ L ^ P.e} := by
  refine ((Metric.nhds_basis_closedBall.comap _).inf (atTop_basis.comap _)).congr
    (fun _ ↦ and_iff_left trivial) fun i _ ↦ Set.ext fun P ↦ ?_
  simp only [Set.mem_inter_iff, Set.mem_preimage, Metric.mem_closedBall, Real.dist_eq, sub_zero,
    abs_of_pos P.two_mul_B₃_mul_a₁v_pos, Set.mem_Ici, Set.mem_ofPred_eq]

variable {G L}

/-- A property holds in the regime iff for some `α > 0` and `M_c` it holds at every setting with
`2 B₃ a^v_1 ≤ α` and `M_c ≤ L^e`. -/
theorem eventually_regime_iff {Q : ZeroCouplingSetting G L → Prop} :
    (∀ᶠ P in regime G L, Q P) ↔ ∃ α > (0 : ℝ), ∃ Mc : ℕ,
      ∀ P : ZeroCouplingSetting G L, 2 * P.K.B₃ * P.K.a₁v ≤ α → Mc ≤ L ^ P.e → Q P :=
  (hasBasis_regime G L).eventually_iff.trans
    ⟨fun ⟨i, hi, h⟩ ↦ ⟨i.1, hi, i.2, fun _ h₁ h₂ ↦ h ⟨h₁, h₂⟩⟩,
      fun ⟨α, hα, Mc, h⟩ ↦ ⟨(α, Mc), hα, fun P ⟨h₁, h₂⟩ ↦ h P h₁ h₂⟩⟩

/-- **There are settings in the regime** for a compact connected group and an odd `L ≥ 3`: the
numbers of `thm:minimiser` (`exists_isMinimalOrbit`), with `a^v_1` made small
(`IsMinimalOrbit.mono`), a large block size and a large separation. -/
theorem regime_neBot (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ))
    (hL : Odd L) (h3 : 3 ≤ L) : (regime G L).NeBot := by
  refine (hasBasis_regime G L).neBot_iff.2 fun {i} hi ↦ ?_
  obtain ⟨r, hr⟩ := G.exists_isLogRadius
  obtain ⟨K, -, -, -, hK⟩ := exists_isMinimalOrbit hr G.lieInput_of_compactSpace hconn h3 0 0
    (fun _ _ ↦ 1) fun _ _ ↦ one_pos
  have hB : 0 < K.B₃ := zero_lt_one.trans_le K.one_le_B₃
  set a := min K.a₁v (i.1 / (2 * K.B₃))
  have ha : a ≤ K.a₁v := min_le_left _ _
  have hBa : K.B₃ * a ≤ K.B₃ * K.a₁v := mul_le_mul_of_nonneg_left ha hB.le
  let K' : MinimiserConstants G r L :=
    { K with
      a₁v := a
      a₁v_pos := lt_min K.a₁v_pos (div_pos hi (by positivity))
      two_mul_B₃_mul_a₁v_le := by linarith [K.two_mul_B₃_mul_a₁v_le]
      B₃_mul_a₁v_le_criticalMarginConst := hBa.trans K.B₃_mul_a₁v_le_criticalMarginConst }
  have hpow : i.2 ≤ L ^ (K.eM₁ + i.2) :=
    (Nat.lt_pow_self (by omega)).le.trans (Nat.pow_le_pow_right (by omega) (by omega))
  refine ⟨⟨hL, h3, r, hr, K', hK.mono le_rfl le_rfl rfl ha le_rfl, K.eM₁ + i.2, 27 + K.R₂,
    by omega, Nat.le_add_right _ _, ?_⟩, ?_, hpow⟩
  · exact Nat.mul_le_mul (Nat.le_add_left _ _) (Nat.pow_le_pow_right (by omega)
      (Nat.le_add_right _ _))
  · calc 2 * K.B₃ * a ≤ 2 * K.B₃ * (i.1 / (2 * K.B₃)) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
      _ = i.1 := mul_div_cancel₀ _ (by positivity)

/-- **`U_{n+1}(e^{i0}) = 1` on the tori of the chain** which admit the step, for a connected `G`
(Core, `def:polarisation`, `eq:moved-minimiser` at `B = 0` with `U_0 = id`;
`torusMovedMinimiser_zero`): the sequences of the torus fit the numbers of the setting
(`fitsBlock_of_admitsStep`), which gives the minimal orbit of the torus and `4L ≤ RM`. -/
theorem chainMinimiser_zero (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ))
    {n m : ℕ} (h : (P.chainScales n m).AdmitsStep (L ^ P.e) (n + 1)) :
    P.chainMinimiser n m 0 = 1 := by
  have hK : P.K.Fits (DomainSeq.torus (P.chainScales n m) P.e Scales.le_mT_torusChain P.R (n + 1)
      le_rfl) := P.fitsBlock_of_admitsStep h _
  exact torusMovedMinimiser_zero _ _ _ _ _ _ _ _ _ _ hconn
    (le_trans (by omega) (MinimiserConstants.Fits.four_mul_L_le hK))
    (P.isMinimalOrbit.minimalOrbit_univ hK) P.K.a₀v_pos.le P.K.a₁v_pos.le

end ZeroCouplingSetting

/-! ### The coefficients at zero coupling -/

variable {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}

/-- **The polarisation coefficient of `F_m`**, `β(F_m) = Σ_x Π_{12}(x) x₁ x₂`
([WL] `eq:polarisation-coefficient`, `polarisationBeta`) of the function
`B ↦ log Z^{(n)}(U_{n+1}(e^{iB}))` on the torus `𝕋_m` of the chain, in the units of `a_{n+1}`:
by [WL] `lem:zero-coupling-family`, the moment `β(𝐄^{(n+1)}_{0,m})` of the family of order zero
of the step `n + 1`. -/
def zeroCouplingMoment (P : ZeroCouplingSetting G L) (n m : ℕ) : ℝ :=
  polarisationBeta (d := 2) (P.chainFunction n m)

/-- **The coefficient `b_{n+1}` at zero coupling** ([WL] `eq:beta-split`, read through
`lem:zero-coupling-family`): the limit along the chain `𝔗_∞` of the polarisation coefficients of
`B ↦ log Z^{(n)}(U_{n+1}(e^{iB}))` (`zeroCouplingMoment`).  The index is shifted: `n` stands for
the step `n + 1`.  The limit exists (`exists_tendsto_zeroCouplingMoment`); `limUnder` makes the
definition total. -/
def zeroCouplingCoeff (P : ZeroCouplingSetting G L) (n : ℕ) : ℝ :=
  limUnder atTop (zeroCouplingMoment P n)

/-- `b_{n+1}` is the limit of the moments when they converge. -/
theorem zeroCouplingCoeff_eq_of_tendsto {P : ZeroCouplingSetting G L} {n : ℕ} {b : ℝ}
    (h : Tendsto (zeroCouplingMoment P n) atTop (𝓝 b)) : zeroCouplingCoeff P n = b :=
  h.limUnder_eq

/-! ### The results of [WL] about the coefficients -/

variable (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ))
include hconn

/-- **`F_m` is analytic at `0`** (Core, `thm:background-field`(i)–(iii): the moved minimiser
`U_{n+1}(e^{iB})` is analytic in `B` near `0`; and `U ↦ log Z^{(n)}(U)` is analytic near the
background of the step, where `Z^{(n)} > 0`; [WL] `lem:zero-coupling-family`), in the regime, on
every torus of the chain which admits the step `n + 1`.  The source calls the functions of `B`
holomorphic; `ContDiffAt ℝ 2`, which the polarisation uses, follows
(`contDiffAt_zeroCouplingFunction`). -/
theorem analyticAt_zeroCouplingFunction :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ n m : ℕ,
      (P.chainScales n m).AdmitsStep (L ^ P.e) (n + 1) → AnalyticAt ℝ (P.chainFunction n m) 0 := by
  sorry

/-- `F_m` is of class `C²` at `0`, in the regime, on every torus of the chain which admits the
step (`analyticAt_zeroCouplingFunction`): the hypothesis of the API of the polarisation
(`polarisation_eq_deriv_deriv`, `polarisationBeta_add`). -/
theorem contDiffAt_zeroCouplingFunction :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ n m : ℕ,
      (P.chainScales n m).AdmitsStep (L ^ P.e) (n + 1) → ContDiffAt ℝ 2 (P.chainFunction n m) 0 :=
  (analyticAt_zeroCouplingFunction hconn).mono fun _ h n m hm ↦ (h n m hm).contDiffAt

/-- **`Z^{(n)}(U_{n+1}(e^{iB})) > 0` for `B` near `0`** (Core, `thm:small-field-step`(iii) at the
background `U_{n+1}(e^{iB})` of the data `e^{iB}`, which are regular with a constant `O(‖B‖)`;
`gaussianNormalisation_stepBackground_pos`), in the regime, on every torus of the chain which
admits the step `n + 1`: the logarithm in `F_m` is the real logarithm of a positive number. -/
theorem eventually_pos_gaussianNormalisation_torusMovedMinimiser :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ n m : ℕ,
      (P.chainScales n m).AdmitsStep (L ^ P.e) (n + 1) →
        ∀ᶠ B in 𝓝 0, 0 < P.chainNormalisation n m (P.chainMinimiser n m B) := by
  sorry

/-- **`F_m` is invariant under the constant gauge transformations** near `0`, in the regime, on
every torus of the chain which admits the step `n + 1`: the hypothesis of
`polarisation_single_single`.  This is the invariance of the function itself, stronger than the
source's statement, which is about its polarisation (Core `def:polarisation`(ii): `Π` is a
multiple of the trace form).  The argument: the data `e^{i Ad_w B}` are the transform of `e^{iB}`
by the constant `w`, so `U_{n+1}(e^{i Ad_w B})` is the transform of `U_{n+1}(e^{iB})` by `w`
(`lem:problem-covariance` with `lem:axial-representative`: a constant transformation preserves the
axial gauge of the mean rule), and `Z^{(n)}` is invariant under it: the form `Δ^{(n)}` and the
map `Q̃` are covariant (`unitForm_gauge`, `unitQ_gauge`; the relative variables of
`def:unit-form`), and `B ↦ Ad_w ∘ B` preserves the measure and the constraint. -/
theorem zeroCouplingFunction_comp_adField :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ n m : ℕ,
      (P.chainScales n m).AdmitsStep (L ^ P.e) (n + 1) → ∀ w : G.carrier,
        P.chainFunction n m ∘ adField G.lieInput_of_compactSpace _ w =ᶠ[𝓝 0]
          P.chainFunction n m := by
  sorry

/-- **`F_m` is invariant under the translations of `T^{(n+1)}`** near `0`, in the regime, on every
torus of the chain which admits the step `n + 1`: the hypothesis of `polarisationCoeff_translate`.
This is the invariance of the function itself, stronger than the source's statement, which is
about its polarisation (Core `prop:polarisation`(ii) for the translations).  The argument: a
translation by a vector of `T^{(n+1)}` maps the torus sequence, its blocks and its cells to
themselves, so the axial gauge of the mean rule is covariant under it and `U_{n+1}` of the
translated data is the translate of `U_{n+1}(e^{iB})` up to a transformation of `𝒢_𝐁`
(`lem:axial-representative`); `Z^{(n)}` is invariant under the translations and under `𝒢_𝐁`
(`lem:problem-covariance`, and the relative variables of `def:unit-form`). -/
theorem zeroCouplingFunction_comp_translateBond :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ n m : ℕ,
      (P.chainScales n m).AdmitsStep (L ^ P.e) (n + 1) →
        ∀ a : Site ((P.chainScales n m).cellNum (n + 1)),
          P.chainFunction n m ∘ permField _ (translateBond a) 1 =ᶠ[𝓝 0] P.chainFunction n m := by
  sorry

/-- **The limit `b_{n+1}` exists** ([WL] `lem:infinite-volume`(iii) for the family of order zero,
with Supplement `S-lem:zero-order-family`, Core `cor:infinite-volume-coefficient` and
`lem:pair-terms`(iii)), in the regime: the moments `β(F_m)` converge along the chain.  The rate of
[WL] (the moment on an admitting torus is within `2 C_* M^6 C_9 E_0 e^{-δ_4 ℓ_m/(4a_{n+1})}` of the
limit, Core `eq:infinite-volume-coefficient`) is not stated. -/
theorem exists_tendsto_zeroCouplingMoment :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ n : ℕ,
      ∃ b : ℝ, Tendsto (zeroCouplingMoment P n) atTop (𝓝 b) := by
  sorry

/-- **The moments `β(F_m)` converge to `b_{n+1}`** along the chain, in the regime
(`exists_tendsto_zeroCouplingMoment`). -/
theorem tendsto_zeroCouplingMoment :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ n : ℕ,
      Tendsto (zeroCouplingMoment P n) atTop (𝓝 (zeroCouplingCoeff P n)) :=
  (exists_tendsto_zeroCouplingMoment hconn).mono fun _ h n ↦ tendsto_nhds_limUnder (h n)

/-- **`b` does not depend on the setting** ([WL] `eq:beta-split`: the coefficients at zero coupling
are "determined by `L`, `G`, the averaging operations, and `k`, and they involve no coupling,
threshold, tube, or torus"): in the regime, `b = (b_1, b_2, …)` is the same at all settings, that
is it does not depend on the numbers `r_G`, `a^v_0`, `a^v_1`, `B₃`, `M₁`, `R₂`, `M = L^e`, `R`.
For `M` and `R` this rests on the independence of `Z^{(n)}` (`gaussianNormalisation`) of the
block size and the separation of the torus sequence, which is owed there: the data of the step
read upstream's old sequence (`RetainedUnit.oldSeq`), which records them
(`Core/GaussianNormalisation.lean`, implementation notes). -/
theorem eventuallyConst_zeroCouplingCoeff :
    (ZeroCouplingSetting.regime G L).EventuallyConst zeroCouplingCoeff := by
  sorry

/-- **The one-loop window** ([WL] `thm:one-loop-window`, Supplement `S-prop:one-loop-window`): for a
simple group there is a number `C_W ≥ 0` such that
`|Σ_{j=m+1}^{n} b_j - 2c (n - m) ln L| ≤ C_W` for all `0 ≤ m < n`, with the one-loop coefficient
`c = 11 κ / (48 π²)` of `G` ([WL] `eq:one-loop-coefficient`, `GaugeGroup.oneLoopCoefficient`), in
the regime.  [WL]'s `C_W` depends on the constants of the stages 0–5; here it is chosen after the
setting.  With the shift of the index (`zeroCouplingCoeff P j = b_{j+1}`) the sum is over
`j ∈ [m, n)`. -/
theorem exists_abs_sum_zeroCouplingCoeff_sub_le (hsimple : G.IsSimple) :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∃ CW : ℝ, 0 ≤ CW ∧ ∀ m n : ℕ, m < n →
      |∑ j ∈ Finset.Ico m n, zeroCouplingCoeff P j -
        2 * G.oneLoopCoefficient * Real.log L * ((n : ℝ) - m)| ≤ CW := by
  sorry

end CoreLean.WilsonLoop
