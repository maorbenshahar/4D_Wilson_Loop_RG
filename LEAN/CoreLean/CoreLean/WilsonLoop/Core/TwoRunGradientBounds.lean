module

public import CoreLean.WilsonLoop.Core.TwoRunLinearisingNumbers
public import CoreLean.WilsonLoop.Core.TwoRunFields
import CoreLean.GridCellBase
import CoreLean.WilsonLoop.Core.MovedPlaquetteCurl
import CoreLean.WilsonLoop.Core.ParameterGradientValue
import CoreLean.WilsonLoop.Core.TrivialCoordinates
import CoreLean.WilsonLoop.Core.TwoRunAveragePlaquettes
import CoreLean.WilsonLoop.Core.TwoRunCubeLipschitz
import CoreLean.WilsonLoop.Core.TwoRunCurlEstimate
import CoreLean.WilsonLoop.Core.TwoRunFieldA
import CoreLean.WilsonLoop.Core.TwoRunGradientDataB
import CoreLean.WilsonLoop.Core.TwoRunLineariseAnalytic
import CoreLean.WilsonLoop.Core.TwoRunMovedField
import CoreLean.WilsonLoop.Core.TwoRunOperatorDefects
import CoreLean.WilsonLoop.Core.TwoRunResponseSamples
import CoreLean.WilsonLoop.Core.TwoRunShiftedConditions

/-!
# The bounds of the gradients of two runs

The sources `(K^X, 0, p^X)` of the gradients of the two runs (Supplement
`eq:gradient-representation`) are at most `C (α + γ + ‖A'‖^B)` in `Y(σ)`, for a small form `A'` of
run B with values in `𝔤` and real parameters (Supplement `eq:two-run-gradients`).  There is one
theorem for each of the four bounds of `TwoRunStep.HasGradientBounds`.

## Main statements

* `TwoRunStep.exists_curlB_le`, `TwoRunStep.exists_valueB_le`: the bounds of `K^B` and `p^B`.
* `TwoRunStep.exists_curlA_le`, `TwoRunStep.exists_valueA_le`: the bounds of `K^A` and `p^A`, at the
  shifted argument `A''`.

## Implementation notes

The value entries of both runs are bounded by `ParameterFamilies.exists_gradientValue_le`, from
data in `Y(σ)` which are small in units of `a_n`.  The transposes of Core `eq:minimiser-transpose`
enter in divergence form, so that the constants do not depend on the spacings.

## References

* Supplement `prop:two-run-gradients`, `eq:gradient-representation`, `eq:two-run-gradients`,
  `eq:shifted-argument`.
* Core `eq:minimiser-transpose`, `lem:potential-gradients`.
-/

public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop.TwoRunStep

open Lattices SeqDom SequenceAverages MultiscaleAverages WalkLocal WalkFamilies PairConcrete
  LatticePaths RetainedSmallField MovedCurvature RelativeAverage
open SequenceOperators (bondsOf)

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {ν : TwoRunNumbers}

/-! ### Run B -/

variable (hG ν) in
/-- **The bound of `K^B`** (Supplement `prop:two-run-gradients`, `eq:two-run-gradients`): for
`α + γ ≤ r` and `‖A'‖^B ≤ r`, the norm of each component of `K^B` at the plaquettes of `Y(σ)` is at
most `C (α + γ + ‖A'‖^B)`. -/
theorem exists_curlB_le (hν : ν.IsLinearising hG) :
    ∃ r > 0, ∃ C, 0 ≤ C ∧ ∀ (T : TwoRunStep hG ν), T.α + T.γ ≤ r →
      ∀ (Yc : Set (Tor (ellT T.A.L T.A.mT))) (σ : Finset (Tor (ellT T.A.L T.A.mT)))
        (s : Tor (ellT T.A.L T.A.mT) → ℂ), T.IsParameter Yc σ s → (∀ c ∈ σ, (s c).im = 0) →
      ∀ A' : Form1 N (SequenceAverages.N0 T.shift.fine),
        (∀ μ x, A' μ x ∈ G.lie) → T.normB A' ≤ r → ∀ μ μ',
          retainedTripleSetHolder (S := T.shift.fine) (T.plaquettesB Yc σ μ μ') T.quadB.U
            (fun _ ↦ 1) ν.β₀ (-2) (fun _ : Unit ↦ (T.gradientSourceB Yc σ s A').1 μ μ') ≤
              C * (T.α + T.γ + T.normB A') := by
  obtain ⟨c, hc, H₁⟩ := exists_unshiftB_mem_lie_and_normB_le hG ν hν
  obtain ⟨C, hC, H₂⟩ := exists_holder_gradientSourceB_le_of_unshift hG ν
  refine ⟨min c (1 / (12 * (ν.L : ℝ) ^ 2 + 1)), by positivity, 3 * C, by positivity,
    fun T hT Yc σ s hs him A' hA' hle μ μ' ↦ ?_⟩
  obtain ⟨hle₁, hle₂⟩ := le_min_iff.1 hle
  rw [le_div_iff₀ (by positivity)] at hle₂
  have hα := T.α_nonneg
  have hγ := T.γ_nonneg
  have hr := T.normB_nonneg A'
  obtain ⟨hmem, hn⟩ := H₁ T (by linarith [hT.trans (min_le_left _ _)]) Yc σ s hs him A' hA' hle₁
  refine (H₂ T Yc σ s A' _ hs rfl hmem ?_ μ μ').trans ?_
  · nlinarith [mul_le_mul_of_nonneg_left hn (by positivity : 0 ≤ 6 * (ν.L : ℝ) ^ 2)]
  · rw [mul_comm 3 C, mul_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith) hC

variable (hG ν) in
/-- **The bound of `p^B`** (Supplement `prop:two-run-gradients`, `eq:two-run-gradients`): for
`α + γ ≤ r` and `‖A'‖^B ≤ r`, the norm of each component of `p^B` at the interior bonds of `Y(σ)`
is at most `C (α + γ + ‖A'‖^B)`. -/
theorem exists_valueB_le (hν : ν.IsLinearising hG) :
    ∃ r > 0, ∃ C, 0 ≤ C ∧ ∀ (T : TwoRunStep hG ν), T.α + T.γ ≤ r →
      ∀ (Yc : Set (Tor (ellT T.A.L T.A.mT))) (σ : Finset (Tor (ellT T.A.L T.A.mT)))
        (s : Tor (ellT T.A.L T.A.mT) → ℂ), T.IsParameter Yc σ s → (∀ c ∈ σ, (s c).im = 0) →
      ∀ A' : Form1 N (SequenceAverages.N0 T.shift.fine),
        (∀ μ x, A' μ x ∈ G.lie) → T.normB A' ≤ r → ∀ μ,
          retainedTripleSetValue (S := T.shift.fine) (T.interiorBondsB Yc σ μ) (fun _ ↦ 1) (-3)
            (fun _ : Unit ↦ (T.gradientSourceB Yc σ s A').2.2 μ) ≤
              C * (T.α + T.γ + T.normB A') := by
  obtain ⟨c₁, hc₁, C₁, hC₁, H₁⟩ := exists_isSmallArgumentAt_B hG ν hν
  obtain ⟨c₂, hc₂, C₂, hC₂, H₂⟩ := ParameterFamilies.exists_gradientValue_le hν
  refine ⟨min c₁ (c₂ / (2 * C₁ + 1)), by positivity, C₂ * C₁, by positivity,
    fun T hT Yc σ s hs him A' hA' hle μ ↦ ?_⟩
  obtain ⟨hle₁, hle₂⟩ := le_min_iff.1 hle
  obtain ⟨hT₁, hT₂⟩ := le_min_iff.1 hT
  rw [le_div_iff₀ (by positivity)] at hle₂ hT₂
  have hα := T.α_nonneg
  have hγ := T.γ_nonneg
  have hr := T.normB_nonneg A'
  have hdata := H₁ T (by linarith) Yc σ s hs him A' hA' hle₁
  refine Real.sSup_le ?_ (by positivity)
  rintro _ ⟨-, x, ⟨z, hz, hzx⟩, rfl⟩
  obtain rfl := GridMaps.ef_inj hzx
  have key := H₂ T.numB T.termsB T.twelve_le_L hs.isDefinedAtB
    (T.tripleB Yc σ s hs ν.β₀ (Or.inr rfl)) T.vectorBlockSpacing_B hdata (by positivity)
    (by linarith) μ z (T.ySigma_fine Yc σ ▸ hz)
  rw [landauSiteWeight, one_mul, T.vectorBlockSpacing_B, neg_neg,
    Real.rpow_ofNat, mul_assoc C₂]
  exact key


/-! ### Run A -/

variable (hG ν) in
/-- **The data of the gradient of run A are small** (Supplement `prop:two-run-gradients`): for
`α + γ ≤ c` and `‖A'‖^B ≤ c`, the data of run A at the shifted argument `A''` are at most
`C (α + γ + ‖A'‖^B)` in `Y(σ)`, in units of `a_n`. -/
private theorem exists_isSmallArgumentAt_A (hGc : IsClosed G.mats) (hν : ν.IsLinearising hG) :
    ∃ c > 0, ∃ C, 0 ≤ C ∧ ∀ (T : TwoRunStep hG ν), T.α + T.γ ≤ c →
      ∀ (Yc : Set (Tor (ellT T.A.L T.A.mT))) (σ : Finset (Tor (ellT T.A.L T.A.mT)))
        (s : Tor (ellT T.A.L T.A.mT) → ℂ), T.IsParameter Yc σ s → (∀ c ∈ σ, (s c).im = 0) →
      ∀ A' : Form1 N (SequenceAverages.N0 T.shift.fine), (∀ μ x, A' μ x ∈ G.lie) →
        T.normB A' ≤ c → T.famA.IsSmallArgumentAt Yc σ s T.quadA (T.shiftedArgument Yc σ s A')
          T.spacing (C * (T.α + T.γ + T.normB A')) := by
  obtain ⟨c₁, hc₁, H₁⟩ := exists_unshiftB_mem_lie_and_normB_le hG ν hν
  obtain ⟨c₂, hc₂, C₂, hC₂, H₂⟩ := exists_isSmallMovedField hG ν hGc
  obtain ⟨c₃, hc₃, C₃, hC₃, H₃⟩ := exists_hasShiftedBounds hG hGc hν
  obtain ⟨c₄, hc₄, H₄⟩ := exists_unshiftA_shiftedArgument_eq hG hGc hν
  obtain ⟨c₅, hc₅, C₅, hC₅, H₅⟩ := exists_sourceNorm_sourceMap_le hG ν
  have hN := Real.sqrt_nonneg N
  have hB := abs_nonneg ν.Bs
  refine ⟨min (min c₁ (c₂ / 3)) (min (min c₃ c₄) (min c₅ 1)), by positivity,
    2 * C₂ + 2 * Real.sqrt N * C₂ + C₃ + 2 * (|ν.Bs| * C₃) + C₅, by positivity,
    fun T hT Yc σ s hs him A' hA' hle ↦ ?_⟩
  obtain ⟨⟨hT₁, hT₂⟩, ⟨hT₃, hT₄⟩, hT₅, -⟩ : (_ ∧ _) ∧ (_ ∧ _) ∧ _ ∧ _ := by
    simpa only [le_min_iff] using hT
  obtain ⟨⟨hle₁, hle₂⟩, ⟨hle₃, hle₄⟩, -, hle₆⟩ : (_ ∧ _) ∧ (_ ∧ _) ∧ _ ∧ _ := by
    simpa only [le_min_iff] using hle
  have hα := T.α_nonneg
  have hγ := T.γ_nonneg
  have hr := T.normB_nonneg A'
  have hu := T.landauValueNorm_le_normB A'
  have hu₀ : 0 ≤ landauValueNorm (S := T.shift.fine) (fun _ ↦ 1) (-1) A' :=
    landauValueNorm_nonneg _ (fun _ ↦ zero_le_one) _ _
  have hA'c (μ x) : A' μ x ∈ G.lieC := G.lie_subset_lieC (hA' μ x)
  obtain ⟨hmem, hn⟩ := H₁ T (by linarith) Yc σ s hs him A' hA' hle₁
  have hY := H₂ T Yc σ s hs _ hmem (by linarith)
  have h := H₃ T (by linarith) Yc σ s hs A' hA'c (hu.trans hle₃)
  have heq := H₄ T (by linarith) Yc σ s hs A' hA'c (hu.trans hle₄)
  have hsrc := (H₅ T hT₅ (T.quadB.K, T.quadB.ψ, T.quadB.p) Yc σ s hs).trans
    (mul_le_mul_of_nonneg_left ((retainedTripleSetSourceNorm_mono (S := T.shift.fine)
      (fun _ hz ↦ hs.region_subset hz) _ (fun _ ↦ zero_le_one) _ _).trans T.source_le) hC₅)
  have hsite {x : Site (SequenceAverages.N0 T.A)}
      (hx : T.A.ef x ∈ retainedTripleSetEnlargement (S := T.A) (T.zA Yc σ)) :=
    norm_le_sourceNorm (β := ν.β) T.vectorBlockSpacing_A _ T.quadA.U T.quadA.K T.quadA.ψ
      T.quadA.p hx
  set H := T.famB.unshift Yc σ s T.quadB A'
  set r := T.normB A'
  set δ := T.α + T.γ + r
  have hδ : 0 ≤ δ := by positivity
  have hHν (i j x) : T.spacing ^ 2 * ‖Dfw (aC T.A) T.quadA.U j (((T.opsA Yc σ s).H
      (T.shiftedLinearise Yc σ s A')).val i) x‖ ≤ |ν.Bs| * C₃ * δ := by
    have hT1 := ((T.tripleA Yc σ s hs ν.β (Or.inl rfl)).bounds.lift _
      (retainedLinearisingWeight_one _ ν.θ_pos.le) _ h.linearise_mem).1
    have hν₀ := retainedTripleSetLayerNorm_nonneg (S := T.A) (T.zA Yc σ) (fun _ ↦ 1)
      (fun _ ↦ zero_le_one) (T.shiftedLinearise Yc σ s A')
    have hsq : landauValueNorm (S := T.shift.fine) (fun _ ↦ 1) (-1) A' ^ 2 ≤ δ :=
      calc _ ≤ r ^ 2 := by gcongr
        _ ≤ r := by nlinarith
        _ ≤ δ := by simp only [δ]; linarith
    refine (le_add_of_nonneg_left (mul_nonneg T.spacing_pos.le (norm_nonneg _))).trans
      ((T.sample_le_normA _ i j x x).trans (hT1.trans ((mul_le_mul (le_abs_self _)
        (h.norm_linearise_le.trans (mul_le_mul_of_nonneg_left hsq hC₃)) hν₀ hB).trans_eq ?_)))
    ring
  set e := (2 * C₂ + 2 * Real.sqrt N * C₂ + C₃ + 2 * (|ν.Bs| * C₃) + C₅) * δ with he
  have p₁ : 0 ≤ C₂ * δ := by positivity
  have p₂ : 0 ≤ Real.sqrt N * (C₂ * δ) := by positivity
  have p₃ : 0 ≤ C₃ * δ := by positivity
  have p₄ : 0 ≤ |ν.Bs| * C₃ * δ := by positivity
  have p₅ : 0 ≤ C₅ * δ := by positivity
  have he' : e = 2 * (C₂ * δ) + 2 * (Real.sqrt N * (C₂ * δ)) + C₃ * δ + 2 * (|ν.Bs| * C₃ * δ) +
      C₅ * δ := by rw [he]; ring
  have q₀ : C₂ * (T.α + T.normB H) ≤ 2 * (C₂ * δ) := by
    have : T.α + T.normB H ≤ 2 * δ := by simp only [δ]; linarith
    nlinarith
  have q₁ : C₂ * (T.α + T.normB H) ≤ e := by linarith
  have q₂ : Real.sqrt N * (C₂ * (T.α + T.normB H)) ≤ e := by
    linarith [mul_le_mul_of_nonneg_left q₀ hN]
  have q₃ : C₅ * T.γ ≤ e := by
    have : C₅ * T.γ ≤ C₅ * δ := mul_le_mul_of_nonneg_left (by simp only [δ]; linarith) hC₅
    linarith
  have q₄ : C₃ * landauValueNorm (S := T.shift.fine) (fun _ ↦ 1) (-1) A' ≤ e := by
    have := mul_le_mul_of_nonneg_left (hu.trans (by simp only [δ]; linarith : r ≤ δ)) hC₃
    linarith
  obtain ⟨X₀, hX₀, hX₀A, hX₀n⟩ := T.exists_mem_lieC_eqOn_bondsOf Yc σ h.argument_mem
    (mul_nonneg hC₃ hu₀) h.norm_argument_le
  have hW (μ x) (hx : x ∈ bondsOf (T.sitesA Yc σ) μ) :=
    expMul_apply_mem_carrier (a0 T.A) (hY.field_mem μ x hx) (hY.config_mem μ x hx)
  have hmoved : T.famA.movedConfig Yc σ s T.quadA (T.shiftedArgument Yc σ s A') =
      expMul (aC T.A) (firstMovedField (h := hS T.A) (m := T.A.mT) (k := T.A.k) T.quadB.U
        (a0 T.shift.fine) H) T.quadA.U := by rw [ParameterFamilies.movedConfig, heq]
  refine
    { config_mem := hY.config_mem
      exists_argument := ⟨X₀, hX₀, hX₀n.trans q₄, hX₀A⟩
      unshift_mem := fun μ x hx ↦ heq ▸ hY.field_mem μ x hx
      unshift_le := fun μ x hx ↦ heq ▸ (hY.field_le μ x hx).trans q₁
      plaq_le := hY.plaq_le.mono subset_rfl (mul_le_mul_of_nonneg_right q₁ (sq_nonneg _))
      curv_le := fun μ μ' x hx ↦ ?_
      curv_moved_le := fun μ μ' x hx ↦ ?_
      curl_le := fun μ μ' x hx ↦ ?_
      source_skew := hs.isDefinedAtA.skew
      tensor_le := fun μ μ' x hx ↦ ((hsite hx).1 μ μ').trans (hsrc.trans q₃)
      scalar_le := fun x hx ↦ (hsite hx).2.1.trans (hsrc.trans q₃)
      form_le := fun μ x hx ↦ ((hsite hx).2.2 μ).trans (hsrc.trans q₃) }
  · have hb (κ z) (hz) := hY.config_mem κ z (hx.mem_bondsOf_of_plaqBond hz)
    exact (sq_mul_norm_curv_le hG (a0_pos T.A) T.spacing_pos (plaq_mem_carrier_of_bonds
      (hb _ _ (RetainedUnit.plaqBond_1 μ μ' x)) (hb _ _ (RetainedUnit.plaqBond_2 μ μ' x))
      (hb _ _ (RetainedUnit.plaqBond_3 μ μ' x)) (hb _ _ (RetainedUnit.plaqBond_4 μ μ' x)))
      (hY.plaq_le μ μ' x hx)).trans q₂
  · have hb (κ z) (hz) := hW κ z (hx.mem_bondsOf_of_plaqBond hz)
    rw [hmoved]
    exact (sq_mul_norm_curv_le hG (a0_pos T.A) T.spacing_pos (plaq_mem_carrier_of_bonds
      (hb _ _ (RetainedUnit.plaqBond_1 μ μ' x)) (hb _ _ (RetainedUnit.plaqBond_2 μ μ' x))
      (hb _ _ (RetainedUnit.plaqBond_3 μ μ' x)) (hb _ _ (RetainedUnit.plaqBond_4 μ μ' x)))
      (hY.plaq_moved_le μ μ' x hx)).trans q₂
  · have h₁ := hY.curl_le μ μ' x hx
    have h₂ := hHν μ' μ x
    have h₃ := hHν μ μ' x
    rw [shiftedArgument_eq_add_H, D1_add]
    refine (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add le_rfl
      (norm_sub_le _ _))) (sq_nonneg _)).trans ?_
    linarith

variable (hG ν) in
/-- **The bound of `K^A`** (Supplement `prop:two-run-gradients`, `eq:two-run-gradients`): for
`α + γ ≤ r` and `‖A'‖^B ≤ r`, `a_n² ‖K^A‖ ≤ C (α + γ + ‖A'‖^B)` at the plaquettes of `Y(σ)`. -/
theorem exists_curlA_le (hGc : IsClosed G.mats) (hν : ν.IsLinearising hG) :
    ∃ r > 0, ∃ C, 0 ≤ C ∧ ∀ (T : TwoRunStep hG ν), T.α + T.γ ≤ r →
      ∀ (Yc : Set (Tor (ellT T.A.L T.A.mT))) (σ : Finset (Tor (ellT T.A.L T.A.mT)))
        (s : Tor (ellT T.A.L T.A.mT) → ℂ), T.IsParameter Yc σ s → (∀ c ∈ σ, (s c).im = 0) →
      ∀ A' : Form1 N (SequenceAverages.N0 T.shift.fine),
        (∀ μ x, A' μ x ∈ G.lie) → T.normB A' ≤ r →
          ∀ μ μ' x, PlaqIn (T.sitesA Yc σ) μ μ' x →
            T.spacing ^ 2 * ‖(T.gradientSourceA Yc σ s A').1 μ μ' x‖ ≤
              C * (T.α + T.γ + T.normB A') := by
  obtain ⟨c, hc, C, hC, H⟩ := exists_isSmallArgumentAt_A hG ν hGc hν
  refine ⟨c, hc, 3 * C, by positivity, fun T hT Yc σ s hs him A' hA' hle μ μ' x hx ↦ ?_⟩
  have h := H T hT Yc σ s hs him A' hA' hle
  have h₁ := h.curv_moved_le μ μ' x hx
  have h₂ := h.curv_le μ μ' x hx
  have h₃ := h.curl_le μ μ' x hx
  refine (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl))
    (sq_nonneg _)).trans ?_
  linarith

variable (hG ν) in
/-- **The bound of `p^A`** (Supplement `prop:two-run-gradients`, `eq:two-run-gradients`): for
`α + γ ≤ r` and `‖A'‖^B ≤ r`, `a_n³ ‖p^A‖ ≤ C (α + γ + ‖A'‖^B)` at the interior bonds of `Y(σ)`. -/
theorem exists_valueA_le (hGc : IsClosed G.mats) (hν : ν.IsLinearising hG) :
    ∃ r > 0, ∃ C, 0 ≤ C ∧ ∀ (T : TwoRunStep hG ν), T.α + T.γ ≤ r →
      ∀ (Yc : Set (Tor (ellT T.A.L T.A.mT))) (σ : Finset (Tor (ellT T.A.L T.A.mT)))
        (s : Tor (ellT T.A.L T.A.mT) → ℂ), T.IsParameter Yc σ s → (∀ c ∈ σ, (s c).im = 0) →
      ∀ A' : Form1 N (SequenceAverages.N0 T.shift.fine),
        (∀ μ x, A' μ x ∈ G.lie) → T.normB A' ≤ r →
          ∀ μ x, IsInteriorBond T.A (T.sitesA Yc σ) μ x →
            T.spacing ^ 3 * ‖(T.gradientSourceA Yc σ s A').2.2 μ x‖ ≤
              C * (T.α + T.γ + T.normB A') := by
  obtain ⟨c₁, hc₁, C₁, hC₁, H₁⟩ := exists_isSmallArgumentAt_A hG ν hGc hν
  obtain ⟨c₂, hc₂, C₂, hC₂, H₂⟩ := ParameterFamilies.exists_gradientValue_le hν
  refine ⟨min c₁ (c₂ / (2 * C₁ + 1)), by positivity, C₂ * C₁, by positivity,
    fun T hT Yc σ s hs him A' hA' hle μ x hx ↦ ?_⟩
  obtain ⟨hle₁, hle₂⟩ := le_min_iff.1 hle
  obtain ⟨hT₁, hT₂⟩ := le_min_iff.1 hT
  rw [le_div_iff₀ (by positivity)] at hle₂ hT₂
  have hα := T.α_nonneg
  have hγ := T.γ_nonneg
  have hr := T.normB_nonneg A'
  rw [mul_assoc C₂]
  exact H₂ T.numA T.termsA T.twelve_le_L hs.isDefinedAtA (T.tripleA Yc σ s hs ν.β (Or.inl rfl))
    T.vectorBlockSpacing_A (H₁ T hT₁ Yc σ s hs him A' hA' hle₁) (by positivity) (by linarith) μ x hx

end CoreLean.WilsonLoop.TwoRunStep
