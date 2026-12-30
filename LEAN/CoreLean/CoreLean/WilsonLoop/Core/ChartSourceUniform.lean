module

public import CoreLean.RetainedBackgroundUniformTriple
public import CoreLean.RetainedConstraintRemainder
public import CoreLean.RetainedUnitLatticeLandau
public import CoreLean.WilsonLoop.Core.ChartSource

/-!
# A source through the derivative of the chart, uniformly — `lem:chart-source`

The Supplement (`Continuum Limit Manuscripts/BALABAN_SUPPLEMENT.tex`), `lem:chart-source`, carries a
source in divergence form at `W = e^{ia₀T(A')}U₀` back to the variable `A'` of the linearising
transformation `T`, with a constant `C_τ` which depends on `L` and `G` only.
`WilsonLoop/Core/ChartSource.lean` proves this at one field from the bounds
`LinearisingTransposeBounds`; this file proves these bounds with constants fixed before the sequence
of domains.

## Main statements

* `CoreLean.RetainedVariational.exists_linearisingTransposeBounds_of_hBound`: the bounds at a field
  regular near a wide Dirichlet domain, given the bound of the operator `H`.
* `CoreLean.RetainedVariational.exists_linearisingTransposeBounds`: the bounds at a regular field,
  for the full torus as Dirichlet domain.
* `CoreLean.RetainedVariational.chart_source`: `lem:chart-source`, for the full torus as Dirichlet
  domain.

## Implementation notes

**The Dirichlet domain.**  The source allows every wide Dirichlet domain (Core, `def:pair-setting`).
`exists_linearisingTransposeBounds` and `chart_source` are for the full torus only, since the
uniform bound of `H` which they use (`retained_background_uniform_triple`) is.  For another wide
domain, the bound of `H` is a hypothesis of `exists_linearisingTransposeBounds_of_hBound`, and
`LinearisingTransposeBounds.chart_source` holds for every domain.

## References

* Supplement, `lem:chart-source`; Core, `prop:linearising`, `def:pair-setting`,
  `def:operator-triple`, `prop:triple-fixed-points`, `eq:minimiser-transpose-weighted`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceIndex SequenceAverages PairConcrete WalkLocal BlockFormDirichlet
  RetainedGauge LatticeKappa SFBounds

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {S : SeqDom}

omit [NeZero N] in
/-- The size of the separation, from `M ≥ L²` and `R ≥ 21L`. -/
theorem eight_mul_sq_le_separation (hm : 2 ≤ S.mM) (hR : 21 * S.L ≤ S.R) :
    8 * S.L ^ 2 ≤ S.R * S.L ^ S.mM :=
  Nat.mul_le_mul (by have := S.three_le_L; omega) (Nat.pow_le_pow_right S.Lpos hm)

/-- A radius `a` which satisfies the conditions of `LinearisingTransposeBounds.of_pairAt` and of
`LinearisingTransposeBounds.chart_source`. -/
theorem exists_linearisingTranspose_radius {R ε L X : ℝ} (hR : 0 < R) (hε : 0 < ε) (hL : 0 < L)
    (hX : 0 ≤ X) :
    ∃ a, 0 < a ∧ a < R ∧ L * (3 * a) ≤ ε / 2 ∧ L * (3 * a) ≤ 1 / 32 ∧ X * a ≤ 1 / 2 := by
  refine ⟨min (R / 2) (min (ε / (6 * L)) (min (1 / (96 * L)) (1 / (2 * X + 1)))), by positivity,
    (min_le_left _ _).trans_lt (half_lt_self hR), ?_⟩
  set a := min (R / 2) (min (ε / (6 * L)) (min (1 / (96 * L)) (1 / (2 * X + 1))))
  have ha : 0 < a := by positivity
  have h₁ : a ≤ ε / (6 * L) := (min_le_right _ _).trans (min_le_left _ _)
  have h₂ : a ≤ 1 / (96 * L) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have h₃ : a ≤ 1 / (2 * X + 1) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  rw [le_div_iff₀ (by positivity)] at h₁ h₂ h₃
  exact ⟨by linarith, by linarith, by linarith⟩

/-- **The remainder of the constraint at a regular field** (Core, `prop:linearising`): upstream's
bounds for the zero perturbation. -/
theorem exists_constraintRemainder_of_regWide (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ c ε ε' C₂ C₃ C_Q C_K : ℝ, 0 < c ∧ 0 < ε ∧ 0 ≤ C₂ ∧ 0 ≤ C₃ ∧ 0 ≤ C_K ∧
    ∀ S : SeqDom, S.L = L → 2 ≤ S.mM → 21 * S.L ≤ S.R →
    ∀ ΩD : Set (Tor (ellT S.L S.mT)), S.IsWide ΩD →
    ∀ (U : Config N (SequenceAverages.N0 S)) (α : ℝ), 0 ≤ α → IsGField G U →
      S.toDomSeq.RegWide G S.mM U α (dirichletRegularSites S ΩD) → (S.L : ℝ) ^ S.mM * α ≤ c →
    ∀ δ : ℝ, 0 < δ → RetainedConstraintRemainderAt ΩD U δ ε ε' C₂ C₃ C_Q C_K ∧
      ConstraintRemainderRowBounds U ε C₂ C₃ C_Q C_K := by
  obtain ⟨c, ε, ε', C₂, C₃, C_Q, C_K, hc, hε, -, -, hC₂, hC₃, -, hCK, hRow⟩ :=
    retained_constraint_remainder_of_wide_row_chart G hGc hconn L hL
  refine ⟨c, ε, ε', C₂, C₃, C_Q, C_K, hc, hε, hC₂, hC₃, hCK,
    fun S hSL hm hR ΩD hΩ U α hα hU hReg hαc δ hδ ↦ ?_⟩
  have h := hRow S hSL hm hR
    ((Nat.mul_le_mul_right _ (by norm_num)).trans (eight_mul_sq_le_separation hm hR)) ΩD hΩ U α hα
    hU hReg 0 0 δ le_rfl hδ (fun _ _ _ ↦ (G.lieCSubmodule hG).zero_mem) (regCovFieldOn_zero _ U)
    (by rwa [add_zero])
  rwa [RetainedUnit.moveC_truncD_zero] at h

/-- **The transpose of the lift `H` at a field with values in `G`** (Core,
`eq:minimiser-transpose-weighted`), for the weights of half the rate of `H`. -/
theorem retainedTripleLayerOrderThreeNorm_liftTranspose_le_of_isGField (hG : G.LieInput)
    (hGc : IsClosed G.mats) (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ))
    (ΩD : Set (Tor (ellT S.L S.mT))) {U : Config N (SequenceAverages.N0 S)} (hU : IsGField G U)
    (J : Form1 N (SequenceAverages.N0 S)) {B θ : ℝ} (hB : 0 ≤ B) (hθ : 0 < θ)
    (hRM : 8 * (S.L : ℝ) ^ 2 ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hr : S.toContSeq.r1 (1 / 2) θ ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hH : RetainedLinearisingHBound ΩD U (retainedLinearisingHpi hG ΩD U J) B θ) {w : Bp S → ℝ}
    (hw : landauWeightOfRate (θ / 2) w) {K : Form2 N (SequenceAverages.N0 S)}
    (hK : ∀ i j x, K i j x = -K j i x) (p : Form1 N (SequenceAverages.N0 S)) :
    retainedTripleLayerOrderThreeNorm ΩD w
        (retainedDivergenceLiftTranspose ΩD (retainedLinearisingHpi hG ΩD U J)
          (Ds2 (aC S) U K + p)) ≤
      32 * N * (B * (2 ^ 21 * (S.L : ℝ) ^ 8 * Real.exp θ * (θ / 2)⁻¹ ^ 4)) *
        (landauValueNorm w (-2) (fun i : Fin 4 × Fin 4 ↦ K i.1 i.2) + landauValueNorm w (-3) p) :=
  retainedTripleLayerOrderThreeNorm_liftTranspose_le hG ΩD J
    (fun i x ↦ AverageHolo.carrier_le_complexified G hGc hconn (hU i x))
    (fun _ _ γ _ _ _ Z ↦ (GaugeGroup.opNorm_Ad (hU.hol_mem γ) Z).trans_le
      (le_mul_of_one_le_left (norm_nonneg Z) (by norm_num)))
    hRM hB hθ.le (by positivity)
    (fun b ↦ by rw [sub_half]; exact retainedTriple_regional_block_sum hθ hr b) hH hw hK p

/-- **The bounds of the linearising transformation and of the transposes, given the bound of `H`**
(Core, `prop:linearising` and the proof of `prop:triple-fixed-points`).  For given constants `B`,
`θ` there are constants, fixed before the sequence of domains, with the following property.  Let
`ΩD` be a wide Dirichlet domain, `U` a field regular near `ΩD`, and `J` a form.  If the operator `H`
of the pair `(U, J)` has the bound `B` with the rate `θ`, then the bounds
`LinearisingTransposeBounds` hold with the rate `θ/2`. -/
theorem exists_linearisingTransposeBounds_of_hBound (T : SeqDom) (hG : G.LieInput)
    (hGc : IsClosed G.mats) (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ))
    {B θ : ℝ} (hB : 1 ≤ B) (hθ : 0 < θ) :
    ∃ ϱ c a BT CD : ℝ, 0 < c ∧ 0 < a ∧ T.L * (3 * a) ≤ 1 / 32 ∧ 0 ≤ BT ∧ 0 ≤ CD ∧
    ∀ S : SeqDom, S.L = T.L → 2 ≤ S.mM → 21 * S.L ≤ S.R →
      ϱ ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) →
    ∀ ΩD : Set (Tor (ellT S.L S.mT)), S.IsWide ΩD →
    ∀ (U : Config N (SequenceAverages.N0 S)) (α : ℝ), 0 ≤ α → IsGField G U →
      S.toDomSeq.RegWide G S.mM U α (dirichletRegularSites S ΩD) → (S.L : ℝ) ^ S.mM * α ≤ c →
    ∀ J : Form1 N (SequenceAverages.N0 S),
      RetainedLinearisingHBound ΩD U (retainedLinearisingHpi hG ΩD U J) B θ →
      LinearisingTransposeBounds hG ΩD U J (θ / 2) a BT CD := by
  obtain ⟨c, ε, ε', C₂, C₃, C_Q, C_K, hc, hε, hC₂, hC₃, hCK, hRow⟩ :=
    exists_constraintRemainder_of_regWide hG hGc hconn T.L T.three_le_L
  have hL : (0 : ℝ) < T.L := by exact_mod_cast T.Lpos
  have hE : 0 < retainedAverageWeightLoss T (8 * θ) := by
    unfold retainedAverageWeightLoss; positivity
  -- the constants of `Hᵀ` and of the remainder, and the radius
  set BT : ℝ := 32 * N * (B * (2 ^ 21 * (T.L : ℝ) ^ 8 * Real.exp θ * (θ / 2)⁻¹ ^ 4)) with hBT
  set M : ℝ := 16 * N * (retainedAverageWeightLoss T (8 * θ) * (C_K * (T.L * 3))) with hM
  have hBT₀ : 0 ≤ BT := by positivity
  have hM₀ : 0 ≤ M := by positivity
  obtain ⟨a, ha₀, haR, haε, haL, haM⟩ := exists_linearisingTranspose_radius
    (R := retainedLinearisingRadius T.L ε ((C₂ + 1) * (T.L : ℝ) ^ 2)
      ((C₃ + 1) * T.L * retainedAverageWeightLoss T (8 * θ)) B)
    (by rw [retainedLinearisingRadius]; positivity) hε hL (mul_nonneg hBT₀ hM₀)
  refine ⟨T.toContSeq.r1 (1 / 2) θ, c, a, BT, 2 * M, hc, ha₀, haL, hBT₀, by positivity, ?_⟩
  intro S hSL hm hR hϱ ΩD hΩ U α hα hU hReg hαc J hH
  have hSL' : (S.L : ℝ) = T.L := by exact_mod_cast hSL
  have hES : retainedAverageWeightLoss S (8 * θ) = retainedAverageWeightLoss T (8 * θ) := by
    rw [retainedAverageWeightLoss, retainedAverageWeightLoss, hSL']
  have hRM : 8 * (S.L : ℝ) ^ 2 ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by
    exact_mod_cast eight_mul_sq_le_separation hm hR
  have hr : S.toContSeq.r1 (1 / 2) θ ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by
    refine le_trans (le_of_eq ?_) hϱ
    simp only [Summation.ContSeq.r1, show S.toContSeq.L = S.L from rfl,
      show T.toContSeq.L = T.L from rfl, hSL]
  obtain ⟨hrem, hrow⟩ := hRow S hSL hm hR ΩD hΩ U α hα hU hReg hαc (8 * θ) (by positivity)
  have h := LinearisingTransposeBounds.of_pairAt (θ := θ / 2) (δ := 8 * θ) (a := a) (BT := BT)
    (retainedLinearisingPairAt_fixedPoint ΩD _ hB hθ (by linarith) hε hC₂ hC₃ hH hrem) hrow hε hCK
    (by linarith [le_self_pow₀ (by exact_mod_cast S.Lpos : (1 : ℝ) ≤ S.L) two_ne_zero,
      (Nat.cast_nonneg S.L : (0 : ℝ) ≤ S.L)]) (by positivity) (by linarith) hBT₀
    (fun w hw K hK p ↦ by
      rw [hBT, ← hSL']
      exact retainedTripleLayerOrderThreeNorm_liftTranspose_le_of_isGField hG hGc hconn ΩD hU J
        (zero_le_one.trans hB) hθ hRM hr hH hw hK p)
    (by rw [hES, hSL]; exact haR) (by rw [hSL']; exact haε) (by rw [hES, hSL']; exact haM)
  rwa [hES, hSL'] at h

/-- **The bounds of the linearising transformation and of the transposes at a regular field**, for
the full torus as Dirichlet domain (Core, `prop:linearising` and the proof of
`prop:triple-fixed-points`).  There are constants, fixed before the sequence of domains, such that
the bounds `LinearisingTransposeBounds` hold at every regular field `U`, for the operator `H` of the
pair `(U, J(U))`.  The rate `θ` is half the rate of the uniform triple at `(U, J(U))`. -/
theorem exists_linearisingTransposeBounds (T : SeqDom) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) :
    ∃ (mMin RMin : ℕ) (ϱ c θ a BT CD : ℝ), 2 ≤ mMin ∧ 21 * T.L ≤ RMin ∧ 0 < c ∧ 0 < θ ∧ 0 < a ∧
      T.L * (3 * a) ≤ 1 / 32 ∧ 0 ≤ BT ∧ 0 ≤ CD ∧
    ∀ S : SeqDom, S.L = T.L → mMin ≤ S.mM → RMin ≤ S.R →
      ϱ ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) → 10 * S.L ^ S.mM < S.L ^ S.mT →
    ∀ (U : Config N (SequenceAverages.N0 S)) (α : ℝ), 0 ≤ α → RegularField S hG U α →
      S.toDomSeq.RegWide G S.mM U α Set.univ true → (S.L : ℝ) ^ S.mM * α ≤ c →
      LinearisingTransposeBounds hG Set.univ U (current (aC S) hG U) θ a BT CD := by
  obtain ⟨m₀, R₀, ϱ₀, c₀, B, θ, _, _, _, _, _, hm₀, _, hc₀, hB, hθ, _, _, _, _, _, _, hTriple⟩ :=
    retained_background_uniform_triple T hG hGc hconn (β := 1 / 2) (by norm_num) (by norm_num)
  have hN : 1 ≤ Real.sqrt N := Real.one_le_sqrt.2 (by exact_mod_cast NeZero.pos N)
  obtain ⟨ϱ, c, a, BT, CD, hc, ha, haL, hBT, hCD, h⟩ :=
    exists_linearisingTransposeBounds_of_hBound T hG hGc hconn
      (one_le_mul_of_one_le_of_one_le hB hN) hθ
  refine ⟨m₀, max R₀ (21 * T.L), max ϱ₀ ϱ, min c₀ c, θ / 2, a, BT, CD, hm₀, le_max_right _ _,
    lt_min hc₀ hc, half_pos hθ, ha, haL, hBT, hCD, ?_⟩
  intro S hSL hm hR hϱ hT U α hα hReg hWide hαc
  have hops := (hTriple S hSL hm ((le_max_left _ _).trans hR) ((le_max_left _ _).trans hϱ) hT U α hα
    hReg hWide (hαc.trans (min_le_left _ _))).1
  have hH := retainedTripleLift_bound hG Set.univ U _ (zero_le_one.trans hB) hops
  rw [retained_background_triple_lift] at hH
  exact h S hSL (hm₀.trans hm) (hSL ▸ (le_max_right _ _).trans hR) ((le_max_right _ _).trans hϱ)
    Set.univ (Or.inl rfl) U α hα hReg.1 (retained_critical_first_order_regular U α _ hWide)
    (hαc.trans (min_le_right _ _)) _ hH

/-- **A source in divergence form through the derivative of the chart** (Supplement,
`lem:chart-source`), for the full torus as Dirichlet domain.  There are constants, fixed before the
sequence of domains, such that at every regular field `U` the following holds.  A linearising map
`𝖣` exists on a ball of a radius `r > a`.  Let `𝖣` be a linearising map on a ball of any radius `r`,
`‖A'‖_{∞,(-1)} < r`, `‖A'‖_{∞,(-1)} ≤ a`, `W = e^{ia₀T(A')}U` with `T(A') = A' - H𝖣(A')`
(`linearisedField`), and let `τ` be the derivative of the chart `A' ↦ W` (`IsChartDerivative`).  For
every `2`-form `K`, every `1`-form `q` and every weight `ϖ` of rate at most `θ` there is a `1`-form
`q'` with

`⟨τδ, D^*_W K + q⟩ = ⟨δ, D^*_U K + q'⟩`,
`‖ϖq'‖_{∞,(-3)} ≤ C(‖A'‖_{∞,(-1)}‖ϖK‖_{∞,(-2)} + ‖ϖq‖_{∞,(-3)})`:

first for all matrix valued `δ`, and secondly with `q'` in `𝔤^c`, for `δ` in `𝔤^c`, which is the
statement of the source.  The rate `θ` is half the rate of the uniform triple at `(U, J(U))`. -/
theorem chart_source (T : SeqDom) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) :
    ∃ (mMin RMin : ℕ) (ϱ c θ a C : ℝ), 0 < c ∧ 0 < θ ∧ 0 < a ∧ 0 ≤ C ∧
    ∀ S : SeqDom, S.L = T.L → mMin ≤ S.mM → RMin ≤ S.R →
      ϱ ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) → 10 * S.L ^ S.mM < S.L ^ S.mT →
    ∀ (U : Config N (SequenceAverages.N0 S)) (α : ℝ), 0 ≤ α → RegularField S hG U α →
      S.toDomSeq.RegWide G S.mM U α Set.univ true → (S.L : ℝ) ^ S.mM * α ≤ c →
      (∃ r D, a < r ∧ IsLinearisingOn hG Set.univ U (current (aC S) hG U) r D) ∧
      ∀ r D, IsLinearisingOn hG Set.univ U (current (aC S) hG U) r D →
      ∀ A' : Form1 N (SequenceAverages.N0 S), landauValueNorm (fun _ ↦ 1) (-1) A' < r →
        landauValueNorm (fun _ ↦ 1) (-1) A' ≤ a →
      ∀ τ : Form1 N (SequenceAverages.N0 S) →ₗ[ℂ] Form1 N (SequenceAverages.N0 S),
        IsChartDerivative hG Set.univ U (current (aC S) hG U) D A' τ →
      ∀ (K : Form2 N (SequenceAverages.N0 S)) (q : Form1 N (SequenceAverages.N0 S)),
        (∀ i j x, K i j x = -K j i x) →
      ∀ w : Bp S → ℝ, landauWeightOfRate θ w →
      (∃ q' : Form1 N (SequenceAverages.N0 S),
        (∀ δ, pair1 (aC S) (τ δ)
            (Ds2 (aC S) (linearisedField hG Set.univ U (current (aC S) hG U) D A') K + q) =
          pair1 (aC S) δ (Ds2 (aC S) U K + q')) ∧
        landauValueNorm w (-3) q' ≤ C * (landauValueNorm (fun _ ↦ 1) (-1) A' *
          landauValueNorm w (-2) (fun i : Fin 4 × Fin 4 ↦ K i.1 i.2) +
            landauValueNorm w (-3) q)) ∧
      ∃ q' : Form1 N (SequenceAverages.N0 S), (∀ i x, q' i x ∈ G.lieC) ∧
        (∀ δ, (∀ i x, δ i x ∈ G.lieC) →
          pair1 (aC S) (τ δ)
              (Ds2 (aC S) (linearisedField hG Set.univ U (current (aC S) hG U) D A') K + q) =
            pair1 (aC S) δ (Ds2 (aC S) U K + q')) ∧
        landauValueNorm w (-3) q' ≤ C * (landauValueNorm (fun _ ↦ 1) (-1) A' *
          landauValueNorm w (-2) (fun i : Fin 4 × Fin 4 ↦ K i.1 i.2) +
            landauValueNorm w (-3) q) := by
  obtain ⟨mMin, RMin, ϱ, c, θ, a, BT, CD, hm₂, hR₂, hc, hθ, ha, haL, hBT, hCD, h⟩ :=
    exists_linearisingTransposeBounds T hG hGc hconn
  refine ⟨mMin, RMin, ϱ, c, θ, a, chartSourceConstant N T.L θ a BT CD, hc, hθ, ha,
    chartSourceConstant_nonneg _ _ ha.le hBT hCD, ?_⟩
  intro S hSL hm hR hϱ hT U α hα hReg hWide hαc
  have hU := h S hSL hm hR hϱ hT U α hα hReg hWide hαc
  refine ⟨hU.exists_isLinearisingOn, fun r D hD A' hAr hAa τ hτ K q hK w hw ↦ ?_⟩
  rw [← hSL]
  exact hU.chart_source hReg.1 hθ.le
    (by exact_mod_cast eight_mul_sq_le_separation (hm₂.trans hm) (hSL ▸ hR₂.trans hR))
    (by rw [hSL]; exact haL) hBT hCD hD hAr hAa hτ hK q hw

end CoreLean.RetainedVariational
