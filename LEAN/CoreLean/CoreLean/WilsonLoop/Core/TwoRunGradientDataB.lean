module

public import CoreLean.WilsonLoop.Core.TwoRunLinearisingNumbers
public import CoreLean.WilsonLoop.Core.TwoRunFields
public import CoreLean.WilsonLoop.Core.ParameterGradientValue
public import CoreLean.WilsonLoop.Core.MovedCurvature
import CoreLean.GridCellBase
import CoreLean.RetainedTripleSetMoments
import CoreLean.WilsonLoop.Core.MovedPlaquetteCurl
import CoreLean.WilsonLoop.Core.ParameterFieldLipschitz
import CoreLean.WilsonLoop.Core.ParameterLineariseReal
import CoreLean.WilsonLoop.Core.TrivialCoordinates
import CoreLean.WilsonLoop.Core.TwoRunCurlEstimate
import CoreLean.WilsonLoop.Core.TwoRunFirstRemainderLocal
import CoreLean.WilsonLoop.Core.TwoRunLineariseAnalytic
import CoreLean.WilsonLoop.Core.TwoRunOperatorDefects

/-!
# The data of the gradient of run B

For a small form `A'` of run B with values in `𝔤`, at real parameters, the field `T^B(A')` has
values in `𝔤` and norm at most `2‖A'‖^B`.  So the data which enter the gradient of run B in `Y(σ)`
are small: the curvatures of `U^B` and of `e^{ia₋₁T^B(A')}U^B`, the curl of `A'` and the second
entry `(K, ψ, p)`.

## Main statements

* `TwoRunStep.norm_le_sourceNorm`: the norm of the sources bounds the entries at each site.
* `TwoRunStep.exists_unshiftB_mem_lie_and_normB_le`: the values and the size of `T^B(A')`.
* `TwoRunStep.IsParameter.plaqBoundHS_expMul`: the plaquettes of the moved configuration in `Y(σ)`.
* `TwoRunStep.exists_isSmallArgumentAt_B`: the data of the gradient of run B are small.

## References

* Supplement `prop:two-run-gradients`, `lem:two-run-linearising`, `lem:moved-curvature`.
* Core `eq:divergence-source-norm`.
-/

public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop.TwoRunStep

open Lattices SeqDom SequenceAverages WalkLocal PairConcrete LatticePaths RetainedSmallField
  MovedCurvature WalkFamilies

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {ν : TwoRunNumbers}

/-! ### The sources at a site -/

/-- **The source norm bounds the entries at each site** (Core `eq:divergence-source-norm`), on a
sequence where all sites have the scale `J`. -/
theorem norm_le_sourceNorm {S : SeqDom} {J β : ℝ} (hJ : ∀ x, vectorBlockSpacing S x = J)
    (Z : Set (Tor (ellT S.L S.mT))) (U : Config N (SequenceAverages.N0 S))
    (K : Form2 N (SequenceAverages.N0 S)) (ψ : Form0 N (SequenceAverages.N0 S))
    (p : Form1 N (SequenceAverages.N0 S)) {x : Site (SequenceAverages.N0 S)} (hx : S.ef x ∈ Z) :
    (∀ μ μ', J ^ 2 * ‖K μ μ' x‖ ≤
        retainedTripleSetSourceNorm Z U (fun _ ↦ 1) β (K, ψ, p)) ∧
      J ^ 2 * ‖ψ x‖ ≤ retainedTripleSetSourceNorm Z U (fun _ ↦ 1) β (K, ψ, p) ∧
      ∀ μ, J ^ 3 * ‖p μ x‖ ≤ retainedTripleSetSourceNorm Z U (fun _ ↦ 1) β (K, ψ, p) := by
  have h₁ (i : Fin 4 × Fin 4) := retainedTripleSet_holder_site_value Z U (fun _ ↦ 1)
    (fun _ ↦ zero_le_one) β (fun i : Fin 4 × Fin 4 ↦ K i.1 i.2) i x hx
  have h₂ := retainedTripleSet_holder_site_value Z U (fun _ ↦ 1) (fun _ ↦ zero_le_one) β
    (fun _ : Unit ↦ ψ) () x hx
  have h₃ (μ : Fin 4) := retainedTripleSet_value_site Z (fun _ ↦ 1) (-3) p μ x hx
  simp only [landauSiteWeight, one_mul, hJ, neg_neg, Real.rpow_ofNat] at h₁ h₂ h₃
  have hJ₀ : 0 ≤ J := hJ x ▸ (vectorBlockSpacing_pos S x).le
  have p₁ := (by positivity : 0 ≤ J ^ 2 * ‖K 0 0 x‖).trans (h₁ (0, 0))
  have p₂ := (by positivity : 0 ≤ J ^ 2 * ‖ψ x‖).trans h₂
  have p₃ := (by positivity : 0 ≤ J ^ 3 * ‖p 0 x‖).trans (h₃ 0)
  simp only [retainedTripleSetSourceNorm]
  exact ⟨fun μ μ' ↦ (h₁ (μ, μ')).trans (by linarith), h₂.trans (by linarith),
    fun μ ↦ (h₃ μ).trans (by linarith)⟩

/-! ### The moved configuration of run B -/

/-- The set `Y(σ)` of the families of run B is that of the step. -/
theorem ySigma_fine (T : TwoRunStep hG ν) (Yc : Set (Tor (ellT T.A.L T.A.mT)))
    (σ : Finset (Tor (ellT T.A.L T.A.mT))) :
    YSigma (S := T.shift.fine) T.m (T.n + 1) Yc σ = T.sitesB Yc σ :=
  congrArg (T.shift.fine.ef ⁻¹' ·) (region_fine_succ T.shift T.m T.n Yc σ)

variable (hG) in
/-- **The size of `T^B(A')`** (Supplement `prop:two-run-gradients`, (T1) at the exponent `β₀`):
`‖T^B(A')‖^B_{1,β₀} ≤ 2‖A'‖^B_{1,β₀}` if `‖A'‖^B_{1,β₀} ≤ c`. -/
theorem exists_normB_unshift_le (hν : ν.IsLinearising hG) :
    ∃ c > 0, ∀ (T : TwoRunStep hG ν) (Yc : Set (Tor (ellT T.A.L T.A.mT)))
      (σ : Finset (Tor (ellT T.A.L T.A.mT))) (s : Tor (ellT T.A.L T.A.mT) → ℂ),
      T.IsParameter Yc σ s → ∀ A' : Form1 N (SequenceAverages.N0 T.shift.fine),
      (∀ μ x, A' μ x ∈ G.lieC) → T.normB A' ≤ c →
        T.normB (T.famB.unshift Yc σ s T.quadB A') ≤ 2 * T.normB A' := by
  rcases isEmpty_or_nonempty (TwoRunStep hG ν) with h | ⟨⟨T₀⟩⟩
  · exact ⟨1, one_pos, fun T ↦ (h.false T).elim⟩
  have ha₃ := T₀.a₃_pos
  obtain ⟨K, hK, HK⟩ := IsLinearising.exists_analyticAt_lineariseB hν
  have hB := abs_nonneg ν.Bs
  refine ⟨min (ν.a₃ / 2) (1 / (|ν.Bs| * K + 1)), by positivity, fun T Yc σ s hs A' hA' hle ↦ ?_⟩
  obtain ⟨hle₁, hle₂⟩ := le_min_iff.1 hle
  rw [le_div_iff₀ (by positivity)] at hle₂
  have hr := T.normB_nonneg A'
  have hu := T.landauValueNorm_le_normB A'
  have hu₀ : 0 ≤ landauValueNorm (S := T.shift.fine) (fun _ ↦ 1) (-1) A' :=
    landauValueNorm_nonneg _ (fun _ ↦ zero_le_one) _ _
  have h := (HK T Yc σ s hs A' (by
    rw [retainedLieProjection_self (S := T.shift.fine) hG ⟨A', hA'⟩]
    exact hu.trans_lt (by linarith))).2
  rw [retainedLieProjection_self (S := T.shift.fine) hG ⟨A', hA'⟩] at h
  exact hs.normB_unshift_le (h.trans (by gcongr)) (by linarith)

section MovedB

variable {T : TwoRunStep hG ν} {Yc : Set (Tor (ellT T.A.L T.A.mT))}
  {σ : Finset (Tor (ellT T.A.L T.A.mT))} {s : Tor (ellT T.A.L T.A.mT) → ℂ}
  {H : Form1 N (SequenceAverages.N0 T.shift.fine)}

/-- **The plaquettes of the moved configuration of run B in `Y(σ)`** (Supplement
`lem:moved-curvature`, the second bound): `|(e^{iaH}U^B)(∂p) - 1| ≤ C (α + ‖H‖^B) (a/a_n)²` for a
form `H` with values in `𝔤` and `‖H‖^B ≤ 1`. -/
theorem IsParameter.plaqBoundHS_expMul (hs : T.IsParameter Yc σ s) (hH : ∀ μ x, H μ x ∈ G.lie)
    (hle : T.normB H ≤ 1) :
    BlockHolonomies.PlaqBoundHS (expMul (aC T.shift.fine) H T.quadB.U) (T.sitesB Yc σ)
      (incrementConstant N * (T.α + T.normB H) * (a0 T.shift.fine / T.spacing) ^ 2) := by
  intro μ μ' x hx
  rcases eq_or_ne μ μ' with rfl | hμ
  · rw [plaq_self, Units.val_one, sub_self, SupportCont.hs_zero]
    have := T.α_nonneg
    have := T.normB_nonneg H
    have := (incrementConstant_pos N).le
    positivity
  · exact (T.movedCurvatureBounds hs hH).hs_plaq_expMul_le (a0_pos _) T.a0_fine_le_spacing
      ⟨T.α_nonneg, T.α_le_one⟩ ⟨T.normB_nonneg H, hle⟩ hμ hx

end MovedB

/-! ### The data of run B -/

variable (hG ν) in
/-- **The field `T^B(A')` of a small real form** (Supplement `prop:two-run-gradients`): at real
parameters, for `α ≤ c` and a form `A'` with values in `𝔤` and `‖A'‖^B_{1,β₀} ≤ c`, the field
`T^B(A')` has values in `𝔤` and norm at most `2‖A'‖^B_{1,β₀}`. -/
theorem exists_unshiftB_mem_lie_and_normB_le (hν : ν.IsLinearising hG) :
    ∃ c > 0, ∀ (T : TwoRunStep hG ν), T.α ≤ c → ∀ (Yc : Set (Tor (ellT T.A.L T.A.mT)))
      (σ : Finset (Tor (ellT T.A.L T.A.mT))) (s : Tor (ellT T.A.L T.A.mT) → ℂ),
      T.IsParameter Yc σ s → (∀ c ∈ σ, (s c).im = 0) →
      ∀ A' : Form1 N (SequenceAverages.N0 T.shift.fine), (∀ μ x, A' μ x ∈ G.lie) →
        T.normB A' ≤ c → (∀ μ x, T.famB.unshift Yc σ s T.quadB A' μ x ∈ G.lie) ∧
          T.normB (T.famB.unshift Yc σ s T.quadB A') ≤ 2 * T.normB A' := by
  rcases isEmpty_or_nonempty (TwoRunStep hG ν) with h | ⟨⟨T₀⟩⟩
  · exact ⟨1, one_pos, fun T ↦ (h.false T).elim⟩
  have ha₃ := T₀.a₃_pos
  obtain ⟨c₁, hc₁, H₁⟩ := exists_unshiftB_mem_lie hG ν hν
  obtain ⟨c₂, hc₂, H₂⟩ := exists_normB_unshift_le hG hν
  refine ⟨min c₁ (min c₂ (ν.a₃ / 2)), by positivity, fun T hT Yc σ s hs him A' hA' hle ↦ ?_⟩
  obtain ⟨-, hle₂, hle₃⟩ : _ ∧ _ ∧ _ := by simpa only [le_min_iff] using hle
  exact ⟨H₁ T (hT.trans (min_le_left _ _)) Yc σ s hs him A' hA'
    (((T.landauValueNorm_le_normB A').trans hle₃).trans_lt (half_lt_self ha₃)),
    H₂ T Yc σ s hs A' (fun μ x ↦ G.lie_subset_lieC (hA' μ x)) hle₂⟩

variable (hG ν) in
/-- **The data of the gradient of run B are small** (Supplement `prop:two-run-gradients`): for
`α ≤ c` and `‖A'‖^B ≤ c`, the data of run B at `A'` are at most `C (α + γ + ‖A'‖^B)` in `Y(σ)`, in
units of `a_n`. -/
theorem exists_isSmallArgumentAt_B (hν : ν.IsLinearising hG) :
    ∃ c > 0, ∃ C, 0 ≤ C ∧ ∀ (T : TwoRunStep hG ν), T.α ≤ c →
      ∀ (Yc : Set (Tor (ellT T.A.L T.A.mT))) (σ : Finset (Tor (ellT T.A.L T.A.mT)))
        (s : Tor (ellT T.A.L T.A.mT) → ℂ), T.IsParameter Yc σ s → (∀ c ∈ σ, (s c).im = 0) →
      ∀ A' : Form1 N (SequenceAverages.N0 T.shift.fine), (∀ μ x, A' μ x ∈ G.lie) →
        T.normB A' ≤ c → T.famB.IsSmallArgumentAt Yc σ s T.quadB A' T.spacing
          (C * (T.α + T.γ + T.normB A')) := by
  obtain ⟨c, hc, H₁⟩ := exists_unshiftB_mem_lie_and_normB_le hG ν hν
  have hI := (incrementConstant_pos N).le
  have hN := Real.sqrt_nonneg N
  refine ⟨min c (1 / 2), by positivity,
    2 + Real.sqrt N + 3 * incrementConstant N * Real.sqrt N, by positivity,
    fun T hT Yc σ s hs him A' hA' hrc ↦ ?_⟩
  obtain ⟨hrc₁, hrc₂⟩ := le_min_iff.1 hrc
  obtain ⟨hmem, hn⟩ := H₁ T (hT.trans (min_le_left _ _)) Yc σ s hs him A' hA' hrc₁
  have hle : T.normB (T.famB.unshift Yc σ s T.quadB A') ≤ 1 := by linarith
  have hα := T.α_nonneg
  have hγ := T.γ_nonneg
  have hr := T.normB_nonneg A'
  have ha := a0_pos T.shift.fine
  have ht := T.spacing_pos
  set H := T.famB.unshift Yc σ s T.quadB A'
  set δ := T.α + T.γ + T.normB A'
  have hδ : 0 ≤ δ := by positivity
  set C := 2 + Real.sqrt N + 3 * incrementConstant N * Real.sqrt N with hC
  have e₁ : 2 * δ ≤ C * δ :=
    mul_le_mul_of_nonneg_right (by rw [hC]; linarith [mul_nonneg hI hN]) hδ
  have e₂ : Real.sqrt N * δ ≤ C * δ :=
    mul_le_mul_of_nonneg_right (by rw [hC]; linarith [mul_nonneg hI hN]) hδ
  have e₃ : 3 * incrementConstant N * Real.sqrt N * δ ≤ C * δ :=
    mul_le_mul_of_nonneg_right (by rw [hC]; linarith) hδ
  have hP := hs.plaqBoundHS_expMul hmem hle
  have hsrc {x : Site (SequenceAverages.N0 T.shift.fine)} (hx : T.shift.fine.ef x ∈
      retainedTripleSetEnlargement (S := T.shift.fine) (T.zB Yc σ)) :=
    norm_le_sourceNorm (β := ν.β₀) T.vectorBlockSpacing_B T.Y T.quadB.U T.quadB.K T.quadB.ψ
      T.quadB.p (hs.mem_of_mem_enlargement hx)
  have hsle {t : ℝ} (h : t ≤ retainedTripleSetSourceNorm (S := T.shift.fine) T.Y T.quadB.U
      (fun _ ↦ 1) ν.β₀ (T.quadB.K, T.quadB.ψ, T.quadB.p)) : t ≤ C * δ :=
    (h.trans T.source_le).trans ((by simp only [δ]; linarith : T.γ ≤ 2 * δ).trans e₁)
  refine
    { config_mem := fun μ x _ ↦ T.gauge μ x
      exists_argument := ⟨A', fun μ x ↦ G.lie_subset_lieC (hA' μ x),
        (T.landauValueNorm_le_normB A').trans ((by simp only [δ]; linarith :
          T.normB A' ≤ 2 * δ).trans e₁), fun _ _ _ ↦ rfl⟩
      unshift_mem := fun μ x _ ↦ hmem μ x
      unshift_le := fun μ x _ ↦ (T.spacing_mul_norm_le_normB H μ x).trans
        ((hn.trans (by simp only [δ]; linarith)).trans e₁)
      plaq_le := ?_
      curv_le := ?_
      curv_moved_le := ?_
      curl_le := ?_
      source_skew := hs.isDefinedAtB.skew
      tensor_le := fun μ μ' x hx ↦ hsle ((hsrc hx).1 μ μ')
      scalar_le := fun x hx ↦ hsle (hsrc hx).2.1
      form_le := fun μ x hx ↦ hsle ((hsrc hx).2.2 μ) }
  all_goals rw [T.ySigma_fine]
  · refine T.curvature.mono (fun _ hx ↦ hs.region_subset hx) ?_
    have h : T.α ≤ 2 * δ := by simp only [δ]; linarith
    exact mul_le_mul_of_nonneg_right (h.trans e₁) (sq_nonneg _)
  · intro μ μ' x hx
    have hY := hs.region_subset
    refine (sq_mul_norm_curv_le hG ha ht (plaq_mem_carrier_of_bonds (T.gauge _ _) (T.gauge _ _)
      (T.gauge _ _) (T.gauge _ _))
      (T.curvature μ μ' x ⟨hY hx.1, hY hx.2.1, hY hx.2.2.1, hY hx.2.2.2⟩)).trans (le_trans ?_ e₂)
    gcongr
    simp only [δ]
    linarith
  · intro μ μ' x hx
    have hG' (κ z) : expMul (aC T.shift.fine) H T.quadB.U κ z ∈ G.carrier :=
      expMul_apply_mem_carrier (a0 T.shift.fine) (hmem κ z) (T.gauge κ z)
    refine (sq_mul_norm_curv_le hG ha ht (plaq_mem_carrier_of_bonds (hG' _ _) (hG' _ _) (hG' _ _)
      (hG' _ _)) (hP μ μ' x hx)).trans (le_trans ?_ e₃)
    have h : T.α + T.normB H ≤ 3 * δ := by simp only [δ]; linarith
    calc _ ≤ Real.sqrt N * (incrementConstant N * (3 * δ)) := by gcongr
      _ = _ := by ring
  · intro μ μ' x hx
    have h₁ := T.spacing_sq_mul_norm_gradU_le_normB A' (μ, μ') x
    have h₂ := T.spacing_sq_mul_norm_gradU_le_normB A' (μ', μ) x
    rw [D1_eq_gradU_sub]
    refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (sq_nonneg _)).trans (le_trans ?_ e₁)
    simp only [δ]
    linarith

end CoreLean.WilsonLoop.TwoRunStep
