module

public import CoreLean.RAF14
public import CoreLean.RetainedBackgroundUniformTriple
public import CoreLean.RetainedConstraintRemainder
public import CoreLean.RetainedTripleLinearisingTranspose
public import CoreLean.WilsonLoop.Core.BackgroundFieldNorm
public import CoreLean.WilsonLoop.Core.ChartDerivative
public import CoreLean.WilsonLoop.Core.FixedPointPair

/-!
# A source through the derivative of the chart — `lem:chart-source`

The Core writes a field in the Landau gauge of a critical field `U₀` as `W = e^{ia₀T(A')}U₀`, with
the linearising transformation `T(A') = A' - H𝖣(A')` of `prop:linearising`.  Let `τ` be the
derivative of this chart at `A'`, in the trivialisation by the right multiplication with `W`.  The
Supplement (`Continuum Limit Manuscripts/BALABAN_SUPPLEMENT.tex`), `lem:chart-source`, carries a
source in divergence form at `W` back to the variable `A'`:

`τᵀ(D^*_W K + q) = D^*_{U₀} K + q'`,
`‖ϖq'‖_{∞,(-3)} ≤ C_τ (‖A'‖ ‖ϖK‖_{∞,(-2)} + ‖ϖq‖_{∞,(-3)})`.

## Main statements

* `CoreLean.RetainedVariational.IsLinearisingOn.landauValueNorm_fderiv_transpose_le`: the bound
  `‖ϖ𝔇(A')ᵀμ‖_{∞,(-3)} ≤ C‖ϖμ‖_{∞,(-3)}` of the transpose of the derivative of `𝖣`.
* `CoreLean.RetainedVariational.landauValueNorm_expDeriv_sub_le`: the bound of the source
  `q₁ = 𝒟ᵀ(D^*_W K + q) - D^*_{U₀} K`, for the derivative `𝒟` of the exponential chart.
* `CoreLean.RetainedVariational.exists_linearising_transpose_bounds`: the bounds of `T`, `𝔇(A')ᵀ`
  and `Hᵀ` at a regular field, with constants fixed before the sequence of domains.
* `CoreLean.RetainedVariational.chart_source`: `lem:chart-source`, for the pairing with all matrix
  valued forms and for the pairing with the forms with values in `𝔤^c`.

## Implementation notes

* **The linearising map.**  The statements hold for every map `𝖣` with `IsLinearisingOn` on a ball
  larger than that of `A'`; such maps agree near `A'` (`IsLinearisingOn.eqOn`), so a consumer may
  use the one it has.
* **The map `τ`.**  It is given by its property, that `ia₀τδ` is the derivative of
  `s ↦ e^{ia₀T(A' + sδ)}U₀ W⁻¹` at `0`.  `hasDerivAt_chart` shows that
  `τ = 𝒟 ∘ (I - H𝔇(A'))` has it.
* **The norm of `A'`.**  The norm `‖A'‖_{∞,(-1)}` is enough, where the source has the larger norm
  `‖A'‖_{∞,*}`.

## References

* Supplement, `lem:chart-source`; Core, `prop:linearising`, `def:operator-triple`,
  `prop:triple-fixed-points`, `eq:minimiser-transpose-weighted`, `eq:remainder-transposes`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceIndex SequenceAverages PairConcrete ConcretePairing WalkLocal
  BlockFormDirichlet RetainedGauge LatticeKappa SFBounds Filter Topology

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {S : SeqDom}
  {ΩD : Set (Tor (ellT S.L S.mT))} {U : Config N (SequenceAverages.N0 S)}
  {J A : Form1 N (SequenceAverages.N0 S)} {w : Bp S → ℝ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Rows" => (retainedLayerBonds S ΩD → Mat)
local notation "RM" => ((S.R * S.L ^ S.mM : ℕ) : ℝ)
local notation "H" => retainedLinearisingHpi hG ΩD U J
local notation "Hᵀ" => retainedDivergenceLiftTranspose ΩD (retainedLinearisingHpi hG ΩD U J)
local notation "T[" C "]" => retainedNestedDirichletTransform hG ΩD U J C
local notation "𝑢[" w ", " A "]" => landauValueNorm w (-1) A
local notation "𝑝[" w ", " A "]" => landauValueNorm w (-3) A
set_option quotPrecheck false in
local notation "𝑘[" w ", " K "]" => landauValueNorm w (-2) (fun i : Fin 4 × Fin 4 ↦ K i.1 i.2)
local notation "𝑙[" w ", " μ "]" => retainedTripleLayerOrderThreeNorm ΩD w μ
local notation "𝑣[" A "]" => landauValueNorm (fun _ ↦ 1) (-1) A

/-! ### The transpose of the derivative of the linearising map -/

/-- **The bound of the linearising transformation** (Core, `prop:linearising`(ii)):
`‖T(A)‖_{∞,(-1)} ≤ 3‖A‖_{∞,(-1)}`, for every linearising map. -/
theorem IsLinearisingOn.landauValueNorm_transform_le {C C₀ : Forms → Rows} {B θ c₄ κ κ' r : ℝ}
    (h : IsLinearisingOn hG ΩD U J r C) (h₀ : RetainedLinearisingPairAt ΩD U H B θ c₄ κ κ' C₀)
    (hr : 𝑣[A] ≤ r) (hA : 𝑣[A] ≤ retainedLinearisingRadius S.L c₄ κ κ' B) :
    𝑣[T[C] A] ≤ 3 * 𝑣[A] := by
  unfold retainedNestedDirichletTransform
  rw [h.eqOn h₀.isLinearisingOn (Set.mem_ofPred.2 (le_min hr hA))]
  exact (h₀.transform_bound A hA).2

/-- **The transpose of the derivative of the linearising map** (Core, the proof of
`prop:triple-fixed-points`): `‖ϖ𝔇(A)ᵀμ‖_{∞,(-3)} ≤ 2C‖ϖμ‖_{∞,(-3)}`, where `C` is the constant of
the transpose of the derivative of the remainder at `T(A)`, `‖T(A)‖_{∞,(-1)} ≤ m`, and `C` times the
constant of `Hᵀ` is at most `1/2`. -/
theorem IsLinearisingOn.landauValueNorm_fderiv_transpose_le {C : Forms → Rows}
    {δ ε C₂ C₃ C_Q C_K r BT m : ℝ} (h : IsLinearisingOn hG ΩD U J r C) (hA : 𝑣[A] < r)
    (hδ : 0 ≤ δ) (hε : 0 < ε) (hCK : 0 ≤ C_K) (hRM : 4 * (S.L : ℝ) ≤ RM)
    (hrow : ConstraintRemainderRowBounds U ε C₂ C₃ C_Q C_K) (hw : RetainedAverageWeight S δ w)
    (hBT : 0 ≤ BT) (hHt : ∀ X : Forms, 𝑙[w, Hᵀ X] ≤ BT * 𝑝[w, X]) (hT : 𝑣[T[C] A] ≤ m)
    (hm : S.L * m ≤ ε / 2)
    (hsmall : BT * (16 * N * (retainedAverageWeightLoss S δ * (C_K * (S.L * m)))) ≤ 1 / 2)
    (μ : Rows) :
    𝑝[w, retainedConstraintTranspose ΩD (fderiv ℂ C A).toLinearMap μ] ≤
      2 * (16 * N * (retainedAverageWeightLoss S δ * (C_K * (S.L * m)))) * 𝑙[w, μ] := by
  have hL : (0 : ℝ) ≤ S.L := Nat.cast_nonneg _
  have hm₀ : 0 ≤ m := (landauValueNorm_nonneg _ (fun _ ↦ zero_le_one) _ _).trans hT
  have hE : 0 ≤ retainedAverageWeightLoss S δ := by unfold retainedAverageWeightLoss; positivity
  have ht₀ := constraintSize_nonneg (T[C] A)
  have ht : S.L * 𝑣[T[C] A] ≤ S.L * m := mul_le_mul_of_nonneg_left hT hL
  -- the remainder is analytic at `T(A)`, and the equation holds near `A`
  have hR : AnalyticAt ℂ (retainedConstraintRemainder ΩD U) (T[C] A) :=
    analyticAt_pi_iff.2 fun b ↦ hrow.analytic b.val _ _ ht₀
      (ht.trans (hm.trans (half_le_self hε.le)))
      (constraintSize_le_on_support (by linarith) _ b.val)
  have hEq : C =ᶠ[𝓝 A] fun X ↦ retainedConstraintRemainder ΩD U (X - H (C X)) := by
    filter_upwards [(isOpen_lt (continuous_landauValueNorm (N := N) (ι := Fin 4)
      (fun _ : Bp S ↦ 1) (-1)) continuous_const).mem_nhds hA] with X hX
    exact (h.solves X (le_of_lt hX)).2
  refine retained_triple_linearising_transpose_le ΩD H Hᵀ
    (retainedDivergence_liftTranspose_pair ΩD H) (fderiv ℂ C A).toLinearMap
    (fderiv ℂ (retainedConstraintRemainder ΩD U) (T[C] A)).toLinearMap
    (retainedDivergence_linearising_derivative_equation ΩD U H C A (h.analytic A hA.le) hR hEq)
    w hw.1 (by positivity) hBT hsmall (fun ν ↦ ?_) hHt μ
  have hν := retainedTripleLayerOrderThreeNorm_nonneg ΩD w ν
  refine (retained_triple_remainder_transposes ΩD hδ hε le_rfl hCK hRM hrow w hw (T[C] A)
    (ht.trans hm) ν hν
    ((retainedTripleLayerOrderThreeNorm_le ΩD w (fun y ↦ (hw.1 y).le) ν hν).1 le_rfl)).1.trans ?_
  gcongr

/-- **The transpose of the lift `H`** (Core, `eq:minimiser-transpose-weighted`):
`‖ϖHᵀ(D^*_U K + p)‖_{∞,(-3)} ≤ B'_T(‖ϖK‖_{∞,(-2)} + ‖ϖp‖_{∞,(-3)})`, with `B'_T = 32NBC` for the
bound `B` of `H` and the sum `C` over the blocks. -/
theorem retainedTripleLayerOrderThreeNorm_liftTranspose_le {B θ σ Csum : ℝ}
    (hV : ∀ i x, U i x ∈ G.complexified) (hTrans : ∀ y : Bp S, VectorBlockTransports S U y 2)
    (hRM : 8 * (S.L : ℝ) ^ 2 ≤ RM) (hB : 0 ≤ B) (hθ : 0 ≤ θ) (hCsum : 0 ≤ Csum)
    (hSum : ∀ c : Bp S, ∑ y : Bp S, Real.exp (-((θ - σ) * dB S y c)) ≤ Csum)
    (hH : RetainedLinearisingHBound ΩD U H B θ) (hw : landauWeightOfRate σ w)
    {K : Form2 N (SequenceAverages.N0 S)} (hK : ∀ i j x, K i j x = -K j i x) (p : Forms) :
    𝑙[w, Hᵀ (Ds2 (aC S) U K + p)] ≤ 32 * N * (B * Csum) * (𝑘[w, K] + 𝑝[w, p]) := by
  have hw₀ (y : Bp S) := (hw.1 y).le
  have hk := landauValueNorm_nonneg w hw₀ (-2) (fun i : Fin 4 × Fin 4 ↦ K i.1 i.2)
  have hp := landauValueNorm_nonneg w hw₀ (-3) p
  have h := retained_divergence_lift_transpose_weighted hG ΩD U H Hᵀ
    (retainedDivergence_liftTranspose_pair ΩD H) (retainedLinearisingHpi_mem hG ΩD U J) hV hTrans
    hRM hB hθ hCsum hSum hH w hw K 0 p hK hk le_rfl hp
    (fun i j x ↦ landauSiteWeight_mul_vectorBlockSpacing_pow_mul_norm_le w 2
      (fun i : Fin 4 × Fin 4 ↦ K i.1 i.2) (i, j) x)
    (fun x ↦ by simp) (fun i x ↦ landauSiteWeight_mul_vectorBlockSpacing_pow_mul_norm_le w 3 p i x)
  have hf : landauDivergenceCurrent U K 0 p = Ds2 (aC S) U K + p := by
    ext1 i; ext1 x
    simp [landauDivergenceCurrent, D0, Dfw, Ad]
  rw [hf] at h
  refine ((retainedTripleLayerOrderThreeNorm_le ΩD w hw₀ _ (by positivity)).2 h).trans ?_
  have hc : 0 ≤ N * (B * Csum) * 𝑝[w, p] := by positivity
  linarith

/-! ### The derivative of the exponential chart, with weights -/

/-- **The source `q₁` of the exponential chart** (Supplement, the proof of `lem:chart-source`):
`q₁ = 𝒟ᵀ(D^*_{e^{ia₀A}U}K + q) - D^*_U K` satisfies
`‖ϖq₁‖_{∞,(-3)} ≤ 64L³e^{6ρ}‖A‖_{∞,(-1)}‖ϖK‖_{∞,(-2)} + 2‖ϖq‖_{∞,(-3)}` for a weight of rate `ρ`. -/
theorem landauValueNorm_expDeriv_sub_le {ρ : ℝ} (hU : IsGField G U) (hρ : 0 ≤ ρ)
    (hRM : 8 * (S.L : ℝ) ^ 2 ≤ RM) (hw : landauWeightOfRate ρ w) (hA : S.L * 𝑣[A] ≤ 1 / 32)
    (K : Form2 N (SequenceAverages.N0 S)) (q : Forms) :
    𝑝[w, expDeriv (aC S) (-A) (Ds2 (aC S) (expMul (aC S) A U) K + q) - Ds2 (aC S) U K] ≤
      64 * S.L ^ 3 * Real.exp (6 * ρ) * 𝑣[A] * 𝑘[w, K] + 2 * 𝑝[w, q] := by
  have hw₀ (y : Bp S) := (hw.1 y).le
  have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hu : 0 ≤ 𝑣[A] := landauValueNorm_nonneg _ (fun _ ↦ zero_le_one) _ _
  have hk := landauValueNorm_nonneg w hw₀ (-2) (fun i : Fin 4 × Fin 4 ↦ K i.1 i.2)
  have he : 1 ≤ Real.exp (6 * ρ) := Real.one_le_exp (by positivity)
  refine landauValueNorm_le w (-3) _ fun μ x ↦ ?_
  rw [neg_neg, show (3 : ℝ) = (3 : ℕ) by norm_num, Real.rpow_natCast]
  set s := vectorBlockSpacing S x
  set ω := landauSiteWeight w x with hω
  have hs₀ : 0 < s := vectorBlockSpacing_pos S x
  have hω₀ : 0 < ω := hw.1 _
  have has : a0 S ≤ s := a0_le_correctionSpacing S x
  have hvA (ν : Fin 4) (z : Site (SequenceAverages.N0 S)) :
      vectorBlockSpacing S z * ‖A ν z‖ ≤ 𝑣[A] := by
    have h := vectorBlockSpacing_pow_mul_norm_le_landauValueNorm 1 A ν z
    rwa [pow_one, Nat.cast_one] at h
  have hvK (i j : Fin 4) (z : Site (SequenceAverages.N0 S)) :
      landauSiteWeight w z * vectorBlockSpacing S z ^ 2 * ‖K i j z‖ ≤ 𝑘[w, K] :=
    landauSiteWeight_mul_vectorBlockSpacing_pow_mul_norm_le w 2
      (fun i : Fin 4 × Fin 4 ↦ K i.1 i.2) (i, j) z
  have hnear (ν : Fin 4) := landau_near_weight_spacing hρ hRM w hw x (x - unit _ ν)
    ((d1_sub_unit_le x ν).trans (by norm_num))
  -- the values of `A` and `K` at the bond, in the units of `x`
  have hA₁ (ν : Fin 4) : ‖A ν (x - unit _ ν)‖ ≤ S.L * 𝑣[A] / s := by
    rw [le_div_iff₀' hs₀]
    calc _ ≤ S.L * vectorBlockSpacing S (x - unit _ ν) * ‖A ν (x - unit _ ν)‖ :=
          mul_le_mul_of_nonneg_right (hnear ν).2 (norm_nonneg _)
      _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hvA ν _) (by positivity)
  have hA₀ : ‖A μ x‖ ≤ S.L * 𝑣[A] / s := by
    rw [le_div_iff₀' hs₀]
    exact (hvA μ x).trans (le_mul_of_one_le_left hu hL)
  have hK₁ (ν : Fin 4) :
      ‖K ν μ (x - unit _ ν)‖ ≤ Real.exp (6 * ρ) * S.L ^ 2 * 𝑘[w, K] / (ω * s ^ 2) := by
    rw [le_div_iff₀' (by positivity)]
    have hz := vectorBlockSpacing_pos S (x - unit _ ν)
    calc _ ≤ Real.exp (6 * ρ) * landauSiteWeight w (x - unit _ ν) *
            (S.L * vectorBlockSpacing S (x - unit _ ν)) ^ 2 * ‖K ν μ (x - unit _ ν)‖ := by
          gcongr
          exacts [mul_nonneg (Real.exp_nonneg _) (hw₀ _), (hnear ν).1, (hnear ν).2]
      _ = Real.exp (6 * ρ) * S.L ^ 2 * (landauSiteWeight w (x - unit _ ν) *
            vectorBlockSpacing S (x - unit _ ν) ^ 2 * ‖K ν μ (x - unit _ ν)‖) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hvK ν μ _) (by positivity)
  have hK₀ (ν : Fin 4) : ‖K ν μ x‖ ≤ Real.exp (6 * ρ) * S.L ^ 2 * 𝑘[w, K] / (ω * s ^ 2) := by
    rw [le_div_iff₀' (by positivity)]
    exact (hvK ν μ x).trans (le_mul_of_one_le_left hk
      (one_le_mul_of_one_le_of_one_le he (one_le_pow₀ hL)))
  have hγ : a0 S * (S.L * 𝑣[A] / s) ≤ 1 / 32 := by
    rw [mul_div_assoc', div_le_iff₀ hs₀]
    calc _ ≤ s * (1 / 32) := mul_le_mul has hA (by positivity) hs₀.le
      _ = _ := mul_comm _ _
  have hdiv := norm_expDeriv_Ds2_expMul_sub_le (a0_pos S) hU hγ hA₀ (fun ν _ ↦ hA₁ ν)
    (fun ν _ ↦ hK₀ ν) fun ν _ ↦ hK₁ ν
  -- the source `q`
  have hAx : ‖aC S‖ * ‖(-A) μ x‖ ≤ 1 / 4 := by
    rw [show ‖aC S‖ = a0 S from Complex.norm_of_nonneg (a0_pos S).le, Pi.neg_apply, Pi.neg_apply,
      norm_neg]
    linarith [mul_le_mul_of_nonneg_left hA₀ (a0_pos S).le]
  have hq := norm_expDeriv_le hAx q
  have hqx := landauSiteWeight_mul_vectorBlockSpacing_pow_mul_norm_le w 3 q μ x
  rw [map_add, add_sub_right_comm]
  calc _ ≤ ω * s ^ 3 * (64 * (S.L * 𝑣[A] / s) *
          (Real.exp (6 * ρ) * S.L ^ 2 * 𝑘[w, K] / (ω * s ^ 2)) + 2 * ‖q μ x‖) :=
        mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add hdiv hq)) (by positivity)
    _ = 64 * S.L ^ 3 * Real.exp (6 * ρ) * 𝑣[A] * 𝑘[w, K] + 2 * (ω * s ^ 3 * ‖q μ x‖) := by
        field_simp
    _ ≤ _ := by gcongr

/-! ### The derivative of the chart -/

/-- **The derivative of the chart `A' ↦ e^{ia₀T(A')}U`** (Supplement, the proof of
`lem:chart-source`): in the trivialisation by the right multiplication it is `ia₀τ` with
`τ = 𝒟 ∘ (I - H𝔇(A'))`. -/
theorem hasDerivAt_chart {C : Forms → Rows} (hC : DifferentiableAt ℂ C A) (δ : Forms) (i : Fin 4)
    (x : Site (SequenceAverages.N0 S)) :
    HasDerivAt (fun s : ℂ ↦ ((AverageHolo.moveC U (aC S • T[C] (A + s • δ)) i x *
        (AverageHolo.moveC U (aC S • T[C] A) i x)⁻¹ : Matˣ) : Mat))
      ((Complex.I * aC S) • expDeriv (aC S) (T[C] A) (δ - H (fderiv ℂ C A δ)) i x) 0 := by
  have hl : HasDerivAt (fun s : ℂ ↦ A + s • δ) δ 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).smul_const δ).const_add A
  have hD : HasDerivAt (fun s : ℂ ↦ C (A + s • δ)) (fderiv ℂ C A δ) 0 :=
    hC.hasFDerivAt.comp_hasDerivAt_of_eq 0 hl (by simp)
  have hT : HasDerivAt (fun s : ℂ ↦ T[C] (A + s • δ)) (δ - H (fderiv ℂ C A δ)) 0 :=
    hl.sub ((LinearMap.toContinuousLinearMap H).hasFDerivAt.comp_hasDerivAt 0 hD)
  have h := hasDerivAt_expMul_mul_inv (aC S) U hT i x
  simpa only [expMul_eq_moveC, zero_smul, add_zero] using h

/-- **The transpose of the derivative of the chart** (Supplement, the proof of `lem:chart-source`):
`⟨𝒟(δ - H𝔇(A')δ), f⟩ = ⟨δ, 𝒟ᵀf - 𝔇(A')ᵀHᵀ𝒟ᵀf⟩`. -/
theorem pair1_chart_derivative (C' : Forms →ₗ[ℂ] Rows) (A₁ δ f : Forms) :
    pair1 (aC S) (expDeriv (aC S) A₁ (δ - H (C' δ))) f =
      pair1 (aC S) δ (expDeriv (aC S) (-A₁) f -
        retainedConstraintTranspose ΩD C' (Hᵀ (expDeriv (aC S) (-A₁) f))) := by
  set g := expDeriv (aC S) (-A₁) f
  have h : pair1 (aC S) (H (C' δ)) g =
      pair1 (aC S) δ (retainedConstraintTranspose ΩD C' (Hᵀ g)) := by
    rw [← retainedDivergence_liftTranspose_pair ΩD H g (C' δ), wpair_symm, ← pairForm1_apply,
      pairForm1_symm]
    exact (transpose_spec _ _ _ _ _ _).symm
  rw [pair1_expDeriv, pair1_sub_right, ← h, ← pairForm1_apply, map_sub, LinearMap.sub_apply,
    pairForm1_apply, pairForm1_apply]

/-! ### The constants at a regular field -/

omit [NeZero N] in
/-- The size of the separation, from `M ≥ L²` and `R ≥ 21L`. -/
theorem eight_mul_sq_le_separation (hm : 2 ≤ S.mM) (hR : 21 * S.L ≤ S.R) :
    8 * S.L ^ 2 ≤ S.R * S.L ^ S.mM :=
  Nat.mul_le_mul (by have := S.three_le_L; omega) (Nat.pow_le_pow_right S.Lpos hm)

/-- **The bounds of the linearising transformation and of the transposes at a regular field**
(Core, `prop:linearising` and the proof of `prop:triple-fixed-points`).  There are constants, fixed
before the sequence of domains, such that at every regular field `U`, for the operator `H` of the
pair `(U, J(U))` and every weight `ϖ` of rate at most `θ`:

* there is a linearising map `𝖣` on a ball of a radius `r > a`;
* for every such map and `‖A'‖_{∞,(-1)} ≤ a`, `‖T(A')‖_{∞,(-1)} ≤ 3‖A'‖_{∞,(-1)}` and
  `‖ϖ𝔇(A')ᵀμ‖_{∞,(-3)} ≤ C‖A'‖_{∞,(-1)}‖ϖμ‖_{∞,(-3)}`;
* `‖ϖHᵀ(D^*_U K + p)‖_{∞,(-3)} ≤ B_T(‖ϖK‖_{∞,(-2)} + ‖ϖp‖_{∞,(-3)})`. -/
theorem exists_linearising_transpose_bounds (T : SeqDom) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) :
    ∃ (mMin RMin : ℕ) (ϱ c θ a BT C : ℝ), 2 ≤ mMin ∧ 21 * T.L ≤ RMin ∧ 0 < c ∧ 0 < θ ∧ 0 < a ∧
      T.L * (3 * a) ≤ 1 / 32 ∧ 0 ≤ BT ∧ 0 ≤ C ∧
    ∀ S : SeqDom, S.L = T.L → mMin ≤ S.mM → RMin ≤ S.R →
      ϱ ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) → 10 * S.L ^ S.mM < S.L ^ S.mT →
    ∀ (U : Config N (SequenceAverages.N0 S)) (α : ℝ), 0 ≤ α → RegularField S hG U α →
      S.toDomSeq.RegWide G S.mM U α Set.univ true → (S.L : ℝ) ^ S.mM * α ≤ c →
      (∃ r D, a < r ∧ IsLinearisingOn hG Set.univ U (current (aC S) hG U) r D) ∧
      (∀ r D, a < r → IsLinearisingOn hG Set.univ U (current (aC S) hG U) r D →
        ∀ A' : Form1 N (SequenceAverages.N0 S), landauValueNorm (fun _ ↦ 1) (-1) A' ≤ a →
        landauValueNorm (fun _ ↦ 1) (-1)
          (retainedNestedDirichletTransform hG Set.univ U (current (aC S) hG U) D A') ≤
            3 * landauValueNorm (fun _ ↦ 1) (-1) A' ∧
        ∀ w : Bp S → ℝ, landauWeightOfRate θ w →
        ∀ μ : retainedLayerBonds S Set.univ → Matrix (Fin N) (Fin N) ℂ,
          landauValueNorm w (-3)
            (retainedConstraintTranspose Set.univ (fderiv ℂ D A').toLinearMap μ) ≤
          C * landauValueNorm (fun _ ↦ 1) (-1) A' *
            retainedTripleLayerOrderThreeNorm Set.univ w μ) ∧
      ∀ w : Bp S → ℝ, landauWeightOfRate θ w →
        ∀ K : Form2 N (SequenceAverages.N0 S), (∀ i j x, K i j x = -K j i x) →
        ∀ p : Form1 N (SequenceAverages.N0 S),
          retainedTripleLayerOrderThreeNorm Set.univ w
            (retainedDivergenceLiftTranspose Set.univ
              (retainedLinearisingHpi hG Set.univ U (current (aC S) hG U))
              (Ds2 (aC S) U K + p)) ≤
          BT * (landauValueNorm w (-2) (fun i : Fin 4 × Fin 4 ↦ K i.1 i.2) +
            landauValueNorm w (-3) p) := by
  obtain ⟨m₀, R₀, ϱ₀, c₀, B, θ, _, _, _, _, _, hm₀, _, hc₀, hB, hθ, _, _, _, _, _, _, hTriple⟩ :=
    retained_background_uniform_triple T hG hGc hconn (β := 1 / 2) (by norm_num) (by norm_num)
  obtain ⟨aR, ε, η, C₂, C₃, C_Q, C_K, haR, hε, -, -, hC₂, hC₃, -, hCK, hRow⟩ :=
    retained_constraint_remainder_of_wide_row_chart G hGc hconn T.L T.three_le_L
  have hL : (1 : ℝ) ≤ T.L := by exact_mod_cast T.Lpos
  have hN : 1 ≤ Real.sqrt N := Real.one_le_sqrt.2 (by exact_mod_cast NeZero.pos N)
  -- the constants of the Core for the bound `B√N` of `H` and the rate `δ/8 = θ`
  set E : ℝ := (T.L : ℝ) ^ 3 * Real.exp (8 * θ * T.L) with hE
  set Csum : ℝ := 2 ^ 21 * (T.L : ℝ) ^ 8 * Real.exp θ * (θ / 2)⁻¹ ^ 4
  set BT : ℝ := 32 * N * (B * Real.sqrt N * Csum)
  set M : ℝ := 16 * N * (E * (C_K * (T.L * 3))) with hM
  set R₁ : ℝ := retainedLinearisingRadius T.L ε ((C₂ + 1) * (T.L : ℝ) ^ 2)
    ((C₃ + 1) * T.L * E) (B * Real.sqrt N) with hR₁
  have hB' : 1 ≤ B * Real.sqrt N := one_le_mul_of_one_le_of_one_le hB hN
  have hE₀ : 0 < E := by positivity
  have hCsum₀ : 0 < Csum := by positivity
  have hBT₀ : 0 ≤ BT := by positivity
  have hM₀ : 0 ≤ M := by positivity
  have hR₁₀ : 0 < R₁ := by rw [hR₁, retainedLinearisingRadius]; positivity
  set a : ℝ := min (R₁ / 2) (min (ε / (6 * T.L)) (min (1 / (96 * T.L)) (1 / (2 * (BT * M) + 1))))
  have ha₀ : 0 < a := by positivity
  have haR₁ : a < R₁ := (min_le_left _ _).trans_lt (half_lt_self hR₁₀)
  have haε : a ≤ ε / (6 * T.L) := (min_le_right _ _).trans (min_le_left _ _)
  have haL : a ≤ 1 / (96 * T.L) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have haM : a ≤ 1 / (2 * (BT * M) + 1) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  rw [le_div_iff₀ (by positivity)] at haε haL haM
  refine ⟨m₀, max R₀ (21 * T.L), max ϱ₀ (T.toContSeq.r1 (1 / 2) θ), min c₀ aR, θ / 2, a, BT,
    2 * M, hm₀, le_max_right _ _, lt_min hc₀ haR, half_pos hθ, ha₀, by linarith, hBT₀,
    by positivity, ?_⟩
  intro S hSL hm hR hϱ hT U α hα hReg hWide hc
  have hUG : IsGField G U := hReg.1
  have hR21 : 21 * S.L ≤ S.R := hSL ▸ (le_max_right _ _).trans hR
  have hm₂ : 2 ≤ S.mM := hm₀.trans hm
  have hsep : 8 * S.L ^ 2 ≤ S.R * S.L ^ S.mM := eight_mul_sq_le_separation hm₂ hR21
  have hsep' : 8 * (S.L : ℝ) ^ 2 ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by exact_mod_cast hsep
  have hSL' : (S.L : ℝ) = T.L := by exact_mod_cast hSL
  have hEloss : retainedAverageWeightLoss S (8 * θ) = E := by
    rw [retainedAverageWeightLoss, hSL', hE]
  -- the triple of operators at `U` bounds `H`
  have hops := (hTriple S hSL hm ((le_max_left _ _).trans hR) ((le_max_left _ _).trans hϱ) hT U α hα
    hReg hWide (hc.trans (min_le_left _ _))).1
  have hH := retainedTripleLift_bound hG Set.univ U _ (zero_le_one.trans hB) hops
  rw [retained_background_triple_lift] at hH
  -- the remainder of the constraint at `U`
  have hrem := hRow S hSL hm₂ hR21 ((Nat.mul_le_mul_right _ (by norm_num)).trans hsep) Set.univ
    (Or.inl rfl) U α hα hUG (retained_critical_first_order_regular U α _ hWide) 0 0 (8 * θ) le_rfl
    (by positivity) (fun _ _ _ ↦ (G.lieCSubmodule hG).zero_mem) (regCovFieldOn_zero _ U)
    (by rw [add_zero]; exact hc.trans (min_le_right _ _))
  rw [retained_critical_moved_zero] at hrem
  have h₀ := retainedLinearisingPairAt_fixedPoint Set.univ _ hB' hθ (by linarith) hε hC₂ hC₃ hH
    hrem.1
  rw [hEloss, hSL'] at h₀
  have hlin := h₀.isLinearisingOn
  have hrad : retainedLinearisingRadius S.L ε ((C₂ + 1) * (T.L : ℝ) ^ 2) ((C₃ + 1) * T.L * E)
      (B * Real.sqrt N) = R₁ := by rw [hSL]
  rw [hrad] at hlin
  -- the transpose of `H`
  have hr1 : S.toContSeq.r1 (1 / 2) θ ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by
    refine le_trans (le_of_eq ?_) ((le_max_right _ _).trans hϱ)
    simp only [Summation.ContSeq.r1, show S.toContSeq.L = S.L from rfl,
      show T.toContSeq.L = T.L from rfl, hSL]
  have hSum (b : Bp S) : ∑ y : Bp S, Real.exp (-((θ - θ / 2) * dB S y b)) ≤ Csum := by
    have h := retainedTriple_regional_block_sum hθ hr1 b
    rw [hSL'] at h
    rwa [sub_half]
  have hHt (w : Bp S → ℝ) (hw : landauWeightOfRate (θ / 2) w)
      (K : Form2 N (SequenceAverages.N0 S)) (hK : ∀ i j x, K i j x = -K j i x)
      (p : Form1 N (SequenceAverages.N0 S)) :=
    retainedTripleLayerOrderThreeNorm_liftTranspose_le (hG := hG) (ΩD := Set.univ)
      (J := current (aC S) hG U)
      (fun i x ↦ AverageHolo.carrier_le_complexified G hGc hconn (hUG i x))
      (fun y x γ _ _ _ Z ↦ (GaugeGroup.opNorm_Ad (hUG.hol_mem γ) Z).trans_le
        (le_mul_of_one_le_left (norm_nonneg Z) (by norm_num)))
      hsep' (zero_le_one.trans hB') hθ.le hCsum₀.le hSum hH hw hK p
  refine ⟨⟨R₁, _, haR₁, hlin⟩, fun r D har hD A' hA' ↦ ?_, hHt⟩
  have hu : 0 ≤ landauValueNorm (fun _ ↦ 1) (-1) A' :=
    landauValueNorm_nonneg _ (fun _ ↦ zero_le_one) _ _
  have hTA := hD.landauValueNorm_transform_le h₀ (hA'.trans har.le)
    (by rw [hrad]; exact hA'.trans haR₁.le)
  refine ⟨hTA, fun w hw μ ↦ ?_⟩
  have hw' : RetainedAverageWeight S (8 * θ) w := by
    refine ⟨hw.1, fun y z ↦ (hw.2 y z).trans (mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right ?_ (S.dF_nonneg _ _))) (hw.1 z).le)⟩
    linarith
  have hC : 16 * N * (retainedAverageWeightLoss S (8 * θ) *
      (C_K * (S.L * (3 * landauValueNorm (fun _ ↦ 1) (-1) A')))) =
      M * landauValueNorm (fun _ ↦ 1) (-1) A' := by
    rw [hEloss, hSL', hM]; ring
  have h := hD.landauValueNorm_fderiv_transpose_le (hA'.trans_lt har) (by positivity) hε hCK
    (by nlinarith [S.Lpos, (by exact_mod_cast S.Lpos : (1 : ℝ) ≤ S.L)]) hrem.2 hw' hBT₀
    (fun X ↦ ?_) hTA ?_ ?_ μ
  · rwa [hC, ← mul_assoc] at h
  · -- the bound of `Hᵀ` at `K = 0`
    have h := hHt w hw 0 (fun _ _ _ ↦ by simp) X
    have h0 : Ds2 (aC S) U (0 : Form2 N (SequenceAverages.N0 S)) = 0 := by
      ext1 i; ext1 x
      simp [Ds2, Dbw, Ad]
    have hn : landauValueNorm w (-2) (fun i : Fin 4 × Fin 4 ↦
        (0 : Form2 N (SequenceAverages.N0 S)) i.1 i.2) ≤ 0 :=
      landauValueNorm_le w (-2) _ fun i x ↦ by simp
    rw [h0, zero_add] at h
    exact h.trans (mul_le_mul_of_nonneg_left (by linarith) hBT₀)
  · rw [hSL']
    linarith [mul_le_mul_of_nonneg_left hA' (zero_le_one.trans hL)]
  · rw [hC, ← mul_assoc]
    linarith [mul_le_mul_of_nonneg_left hA' (mul_nonneg hBT₀ hM₀)]

/-! ### The source -/

/-- A source tested with forms with values in `𝔤^c` may be taken with values in `𝔤^c`. -/
theorem pair1_add_piProj (hG : G.LieInput) {δ : Forms} (hδ : ∀ i x, δ i x ∈ G.lieC)
    (f q : Forms) :
    pair1 (aC S) δ (f + fun i x ↦ piProj hG (q i x)) = pair1 (aC S) δ (f + q) := by
  rw [pair1_add_right, pair1_add_right]
  simp only [pair1, pair0, ntr_mul_proj hG (hδ _ _)]

/-- The projection of a form to `𝔤^c` costs the factor `√N`. -/
theorem landauValueNorm_piProj_le (hG : G.LieInput) (hw : ∀ y, 0 ≤ w y) (σ : ℝ) (q : Forms) :
    landauValueNorm w σ (fun i x ↦ piProj hG (q i x)) ≤
      Real.sqrt N * landauValueNorm w σ q := by
  refine landauValueNorm_le w σ _ fun i x ↦ ?_
  have hk : 0 ≤ landauSiteWeight w x * vectorBlockSpacing S x ^ (-σ) :=
    mul_nonneg (hw _) (Real.rpow_nonneg (vectorBlockSpacing_pos S x).le _)
  calc _ ≤ landauSiteWeight w x * vectorBlockSpacing S x ^ (-σ) * (Real.sqrt N * ‖q i x‖) :=
        mul_le_mul_of_nonneg_left (opNorm_proj_le hG _) hk
    _ = Real.sqrt N * (landauSiteWeight w x * vectorBlockSpacing S x ^ (-σ) * ‖q i x‖) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (landauValue_sample_le w σ q i x) (Real.sqrt_nonneg _)

/-- **A source in divergence form through the derivative of the chart** (Supplement,
`lem:chart-source`).  There are constants, fixed before the sequence of domains, such that at every
regular field `U` the following holds.  A linearising map `𝖣` exists on a ball of a radius `r > a`.
Let `𝖣` be such a map, `‖A'‖_{∞,(-1)} ≤ a`, `T(A') = A' - H𝖣(A')` and `W = e^{ia₀T(A')}U`, and let
`ia₀τδ` be the derivative of `s ↦ e^{ia₀T(A' + sδ)}U W⁻¹` at `0`.  For every `2`-form `K`, every
`1`-form `q` and every weight `ϖ` of rate at most `θ` there is a `1`-form `q'` with

`⟨τδ, D^*_W K + q⟩ = ⟨δ, D^*_U K + q'⟩`,
`‖ϖq'‖_{∞,(-3)} ≤ C(‖A'‖_{∞,(-1)}‖ϖK‖_{∞,(-2)} + ‖ϖq‖_{∞,(-3)})`:

first for all matrix valued `δ`, and secondly with `q'` in `𝔤^c`, for `δ` in `𝔤^c`, which is the
statement of the source. -/
theorem chart_source (T : SeqDom) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) :
    ∃ (mMin RMin : ℕ) (ϱ c θ a C : ℝ), 0 < c ∧ 0 < θ ∧ 0 < a ∧ 0 ≤ C ∧
    ∀ S : SeqDom, S.L = T.L → mMin ≤ S.mM → RMin ≤ S.R →
      ϱ ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) → 10 * S.L ^ S.mM < S.L ^ S.mT →
    ∀ (U : Config N (SequenceAverages.N0 S)) (α : ℝ), 0 ≤ α → RegularField S hG U α →
      S.toDomSeq.RegWide G S.mM U α Set.univ true → (S.L : ℝ) ^ S.mM * α ≤ c →
      (∃ r D, a < r ∧ IsLinearisingOn hG Set.univ U (current (aC S) hG U) r D) ∧
      ∀ r D, a < r → IsLinearisingOn hG Set.univ U (current (aC S) hG U) r D →
      ∀ A' : Form1 N (SequenceAverages.N0 S), landauValueNorm (fun _ ↦ 1) (-1) A' ≤ a →
      ∀ τ : Form1 N (SequenceAverages.N0 S) →ₗ[ℂ] Form1 N (SequenceAverages.N0 S),
        (∀ δ i x, HasDerivAt (fun s : ℂ ↦
          ((AverageHolo.moveC U (aC S • retainedNestedDirichletTransform hG Set.univ U
              (current (aC S) hG U) D (A' + s • δ)) i x *
            (AverageHolo.moveC U (aC S • retainedNestedDirichletTransform hG Set.univ U
              (current (aC S) hG U) D A') i x)⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) :
            Matrix (Fin N) (Fin N) ℂ)) ((Complex.I * aC S) • τ δ i x) 0) →
      ∀ (K : Form2 N (SequenceAverages.N0 S)) (q : Form1 N (SequenceAverages.N0 S)),
        (∀ i j x, K i j x = -K j i x) →
      ∀ w : Bp S → ℝ, landauWeightOfRate θ w →
      (∃ q' : Form1 N (SequenceAverages.N0 S),
        (∀ δ, pair1 (aC S) (τ δ) (Ds2 (aC S) (AverageHolo.moveC U
            (aC S • retainedNestedDirichletTransform hG Set.univ U (current (aC S) hG U) D A')) K +
              q) = pair1 (aC S) δ (Ds2 (aC S) U K + q')) ∧
        landauValueNorm w (-3) q' ≤ C * (landauValueNorm (fun _ ↦ 1) (-1) A' *
          landauValueNorm w (-2) (fun i : Fin 4 × Fin 4 ↦ K i.1 i.2) +
            landauValueNorm w (-3) q)) ∧
      ∃ q' : Form1 N (SequenceAverages.N0 S), (∀ i x, q' i x ∈ G.lieC) ∧
        (∀ δ, (∀ i x, δ i x ∈ G.lieC) →
          pair1 (aC S) (τ δ) (Ds2 (aC S) (AverageHolo.moveC U
            (aC S • retainedNestedDirichletTransform hG Set.univ U (current (aC S) hG U) D A')) K +
              q) = pair1 (aC S) δ (Ds2 (aC S) U K + q')) ∧
        landauValueNorm w (-3) q' ≤ C * (landauValueNorm (fun _ ↦ 1) (-1) A' *
          landauValueNorm w (-2) (fun i : Fin 4 × Fin 4 ↦ K i.1 i.2) +
            landauValueNorm w (-3) q) := by
  obtain ⟨mMin, RMin, ϱ, c, θ, a, BT, C, hm₂, hR₂, hc, hθ, ha, haL, hBT, hC, hbounds⟩ :=
    exists_linearising_transpose_bounds T hG hGc hconn
  have hN : 1 ≤ Real.sqrt N := Real.one_le_sqrt.2 (by exact_mod_cast NeZero.pos N)
  -- the constants of `q₁` and of `q'`
  set C₁ : ℝ := 192 * (T.L : ℝ) ^ 3 * Real.exp (6 * θ) + 2 with hC₁
  set C₂ : ℝ := C₁ + C * BT * (1 + a * C₁) with hC₂
  have hC₁₀ : 0 ≤ C₁ := by positivity
  have hC₂₀ : 0 ≤ C₂ := by positivity
  refine ⟨mMin, RMin, ϱ, c, θ, a, Real.sqrt N * C₂, hc, hθ, ha, by positivity, ?_⟩
  intro S hSL hm hR hϱ hT U α hα hReg hWide hαc
  obtain ⟨hD, hD', hHt⟩ := hbounds S hSL hm hR hϱ hT U α hα hReg hWide hαc
  refine ⟨hD, fun r D har hDr A' hA' τ hτ K q hK w hw ↦ ?_⟩
  obtain ⟨hTA, hDt⟩ := hD' r D har hDr A' hA'
  have hSL' : (S.L : ℝ) = T.L := by exact_mod_cast hSL
  have hR21 : 21 * S.L ≤ S.R := hSL ▸ hR₂.trans hR
  have hRM : 8 * (S.L : ℝ) ^ 2 ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by
    exact_mod_cast eight_mul_sq_le_separation (hm₂.trans hm) hR21
  have hw₀ (y : Bp S) := (hw.1 y).le
  set A := retainedNestedDirichletTransform hG Set.univ U (current (aC S) hG U) D A'
  set u := 𝑣[A']
  set k := 𝑘[w, K]
  set p := 𝑝[w, q]
  have hu₀ : 0 ≤ u := landauValueNorm_nonneg _ (fun _ ↦ zero_le_one) _ _
  have hk₀ : 0 ≤ k := landauValueNorm_nonneg w hw₀ _ _
  have hp₀ : 0 ≤ p := landauValueNorm_nonneg w hw₀ _ _
  -- `τ = 𝒟 ∘ (I - H𝔇(A'))`, since a derivative is unique
  have hτ' (δ : Form1 N (SequenceAverages.N0 S)) : τ δ = expDeriv (aC S) A
      (δ - retainedLinearisingHpi hG Set.univ U (current (aC S) hG U) (fderiv ℂ D A' δ)) := by
    ext1 i; ext1 x
    exact smul_right_injective _ (mul_ne_zero Complex.I_ne_zero (aC_ne S))
      ((hτ δ i x).unique (hasDerivAt_chart (hDr.analytic A' (hA'.trans har.le)).differentiableAt
        δ i x))
  -- the source `q₁` of the exponential chart
  set f := expDeriv (aC S) (-A) (Ds2 (aC S) (AverageHolo.moveC U (aC S • A)) K + q)
  set q₁ := f - Ds2 (aC S) U K with hq₁
  have hq₁le : 𝑝[w, q₁] ≤ C₁ * (u * k + p) := by
    have h := landauValueNorm_expDeriv_sub_le (A := A) hReg.1 hθ.le hRM hw
      (by rw [hSL']; exact (mul_le_mul_of_nonneg_left (hTA.trans (by gcongr))
        (Nat.cast_nonneg _)).trans haL) K q
    rw [expMul_eq_moveC, hSL'] at h
    refine h.trans ?_
    calc _ ≤ 64 * (T.L : ℝ) ^ 3 * Real.exp (6 * θ) * (3 * u) * k + 2 * p := by gcongr
      _ ≤ _ := by
        rw [hC₁]
        have h₁ : 0 ≤ 192 * (T.L : ℝ) ^ 3 * Real.exp (6 * θ) * p := by positivity
        have h₂ : 0 ≤ u * k := by positivity
        linarith
  -- the source `q'`
  set q₂ := retainedConstraintTranspose Set.univ (fderiv ℂ D A').toLinearMap
    (retainedDivergenceLiftTranspose Set.univ
      (retainedLinearisingHpi hG Set.univ U (current (aC S) hG U)) f)
  have hq₂le : 𝑝[w, q₂] ≤ C * BT * (1 + a * C₁) * (u * k + p) := by
    have h := hHt w hw K hK q₁
    rw [hq₁, add_sub_cancel] at h
    calc _ ≤ C * u * (BT * (k + 𝑝[w, q₁])) := (hDt w hw _).trans (by gcongr)
      _ ≤ C * u * (BT * (k + C₁ * (u * k + p))) := by gcongr
      _ = C * BT * (u * k + u * (C₁ * (u * k + p))) := by ring
      _ ≤ C * BT * (u * k + p + a * (C₁ * (u * k + p))) := by
        gcongr
        exact le_add_of_nonneg_right hp₀
      _ = _ := by ring
  have hbound : 𝑝[w, q₁ - q₂] ≤ C₂ * (u * k + p) := by
    refine (retainedTripleValueNorm_sub_le w hw₀ _ _ _).trans ?_
    rw [hC₂, add_mul]
    exact add_le_add hq₁le hq₂le
  have hpair (δ : Form1 N (SequenceAverages.N0 S)) :
      pair1 (aC S) (τ δ) (Ds2 (aC S) (AverageHolo.moveC U (aC S • A)) K + q) =
        pair1 (aC S) δ (Ds2 (aC S) U K + (q₁ - q₂)) := by
    rw [hτ', show Ds2 (aC S) U K + (q₁ - q₂) = f - q₂ by rw [hq₁]; abel]
    exact pair1_chart_derivative (fderiv ℂ D A').toLinearMap A δ _
  have hbound₀ : 0 ≤ C₂ * (u * k + p) := by positivity
  refine ⟨⟨q₁ - q₂, hpair, hbound.trans ?_⟩, fun i x ↦ piProj hG ((q₁ - q₂) i x),
    fun i x ↦ proj_mem hG _, fun δ hδ ↦ (hpair δ).trans (pair1_add_piProj hG hδ _ _).symm,
    (landauValueNorm_piProj_le hG hw₀ _ _).trans ?_⟩
  · rw [mul_assoc]
    exact le_mul_of_one_le_left hbound₀ hN
  · rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hbound (Real.sqrt_nonneg _)

end CoreLean.RetainedVariational
