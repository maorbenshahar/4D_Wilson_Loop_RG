module

public import CoreLean.WilsonLoop.Core.TwoRunFields
public import CoreLean.WilsonLoop.Core.TwoRunLinearisingNumbers
import CoreLean.WilsonLoop.Core.DivergenceTranspose
import CoreLean.WilsonLoop.Core.SourceNormSite
import CoreLean.WilsonLoop.Core.TwoRunCubeLipschitz
import CoreLean.WilsonLoop.Core.TwoRunOperatorDefects

/-!
# The transposes of the currents of two runs

## Main statement

* `TwoRunStep.exists_layerOrderThreeNorm_liftTranspose_current_le` bounds each
  `μ₂ = Hᵀ𝐉` by `C γ` in the layer norm of order `-3`. These bounds enter the quadratic
  terms of Supplement `eq:parameter-residual`.

## Implementation notes

We apply Core `eq:minimiser-transpose` to the divergence data on the enlargement of each
run's own `Z(σ)`. This keeps the difference on the lift and the estimate proportional to the
source size even at `γ = 0`. The difference between the two transposes is a separate estimate.

## References

* Supplement `def:two-run-step`, `prop:two-run-gradients`, `prop:two-run-parameter-fields`.
* Core `def:operator-triple`, `eq:minimiser-transpose`.
-/

public section

open scoped Matrix.Norms.L2Operator

namespace CoreLean.WilsonLoop.TwoRunStep

open Lattices SeqDom SequenceIndex SequenceAverages WalkLocal WalkFamilies PairConcrete

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) {ν : TwoRunNumbers}

/-- For either run, bound the transpose from the divergence data on the enlargement
(Core `eq:minimiser-transpose`, Supplement `prop:two-run-gradients`). -/
private theorem layerOrderThreeNorm_liftTranspose_current_le
    {S : SeqDom} {m n : ℕ} {E : ParameterFamilies S hG m n ν.κfam} {b J M : ℝ}
    (num : ν.IsNumbersOf E b) (hE : E.HasWalkTerms) (hB : 0 ≤ ν.Bs)
    {Yc : Set (Tor (ellT S.L S.mT))} {σ : Finset (Tor (ellT S.L S.mT))}
    {s : Tor (ellT S.L S.mT) → ℂ} {Φ : Quad S N}
    (hop : E.IsTripleAt Yc σ s Φ b ν.Bs ν.θ) (hJ : ∀ x, vectorBlockSpacing S x = J)
    (hU : ∀ μ x, S.ef x ∈ retainedTripleSetEnlargement (ZSigma E.hD m n Yc σ) →
      Φ.U μ x ∈ G.carrier)
    (hskew : ∀ μ μ' x, Φ.K μ μ' x = -Φ.K μ' μ x) (hM : 0 ≤ M)
    (hsrc : retainedTripleSetSourceNorm (S := S)
      (retainedTripleSetEnlargement (ZSigma E.hD m n Yc σ)) Φ.U (fun _ ↦ 1) b
      (Φ.K, Φ.ψ, Φ.p) ≤ M) :
    retainedTripleSetLayerOrderThreeNorm (ZSigma E.hD m n Yc σ) (fun _ ↦ 1)
      (retainedTripleSetLiftTranspose hG _ (E.operators Yc σ s Φ) Φ.J) ≤
        divergenceTransposeConst N ν.L ν.Bs ν.θ (ν.θ / 2) * M := by
  have hRM : 8 * (S.L : ℝ) ^ 2 ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by
    have hL : S.L ≤ S.L ^ S.mM := Nat.le_self_pow (by have := hE.three_le; omega) _
    have h : 8 * S.L ^ 2 ≤ S.R * S.L ^ S.mM :=
      calc
        8 * S.L ^ 2 ≤ 12 * S.L * S.L := by
          rw [mul_assoc, ← sq]
          exact Nat.mul_le_mul_right _ (by norm_num)
        _ ≤ S.R * S.L ^ S.mM := Nat.mul_le_mul E.hR hL
    exact_mod_cast h
  have hr := E.hr
  rw [num.θ_eq] at hr
  have hθ := ν.θ_pos
  have hdata {x : Site (SequenceAverages.N0 S)}
      (hx : S.ef x ∈ retainedTripleSetEnlargement (ZSigma E.hD m n Yc σ)) :=
    norm_le_sourceNorm (β := b) hJ _ Φ.U Φ.K Φ.ψ Φ.p hx
  rw [← num.L_eq]
  refine retainedTripleSetLiftTranspose_divergence_le (K := Φ.K) (ψ := Φ.ψ) (p := Φ.p)
    hB (half_pos hθ) (by linarith) hr hRM hop.bounds ?_ hM (fun μ μ' x _ ↦ hskew μ μ' x)
    (fun μ μ' x hx ↦ ?_) (fun x hx ↦ ?_) fun μ x hx ↦ ?_
  · intro μ x hx X
    have hx' : S.ef x ∈ retainedTripleSetEnlargement (ZSigma E.hD m n Yc σ) := by
      rcases hx with hx | hx
      · exact retainedTripleSet_mem_enlargement hx (by rw [dist_self]; exact (a0_pos S).le)
      · exact retainedTripleSet_mem_enlargement hx
          (by rw [dist_comm]; exact RetainedSmallField.dist_ef_add_unit S x μ)
    rw [GaugeGroup.opNorm_Ad (G.carrier.inv_mem (hU μ x hx'))]
    exact le_mul_of_one_le_left (norm_nonneg _) one_le_two
  · rw [hJ]
    exact ((hdata hx).1 μ μ').trans hsrc
  · rw [hJ]
    exact (hdata hx).2.1.trans hsrc
  · rw [hJ]
    exact ((hdata hx).2.2 μ).trans hsrc

/-- The source and transports of run A on its enlargement (Supplement `def:two-run-step`,
`eq:divergence-source-map`). Only the curvature bound needs to be small. -/
private theorem exists_sourceNorm_quadA_le (hGc : IsClosed G.mats) (ν : TwoRunNumbers) :
    ∃ c > 0, ∃ C, 0 ≤ C ∧ ∀ (T : TwoRunStep hG ν), T.α ≤ c →
      ∀ (Yc : Set (Tor (ellT T.A.L T.A.mT))) (σ : Finset (Tor (ellT T.A.L T.A.mT)))
        (s : Tor (ellT T.A.L T.A.mT) → ℂ), T.IsParameter Yc σ s →
      (∀ μ x, T.A.ef x ∈ retainedTripleSetEnlargement (S := T.A) (T.zA Yc σ) →
        T.quadA.U μ x ∈ G.carrier) ∧
      retainedTripleSetSourceNorm (S := T.A)
        (retainedTripleSetEnlargement (S := T.A) (T.zA Yc σ)) T.quadA.U (fun _ ↦ 1) ν.β
        (T.quadA.K, T.quadA.ψ, T.quadA.p) ≤ C * T.γ := by
  obtain ⟨c₁, hc₁, _, _, hU⟩ := exists_quadA_mem_carrier_and_plaq_sub_one_le hG ν hGc
  obtain ⟨c₂, hc₂, C, hC, H⟩ := IsLocalShift.exists_sourceNorm_sourceMap_le N ν.L
  refine ⟨min c₁ c₂, lt_min hc₁ hc₂, C, hC, fun T hT Yc σ s hs ↦ ?_⟩
  obtain ⟨h₁, h₂⟩ := le_min_iff.mp hT
  -- The same margin supplies the local gauge condition and the source-map bound.
  let YA := T.A.ef '' (T.A.ef ⁻¹' retainedTripleSetEnlargement (S := T.A) (T.zA Yc σ))
  let YB := {z | ∃ x ∈ YA, dist z x ≤ 5 * T.spacing}
  have hY (z : Site (SequenceAverages.N0 T.shift.fine)) (hz : T.shift.fine.ef z ∈ YB) :
      T.shift.fine.ef z ∈ T.Y := by
    obtain ⟨_, ⟨x, hx, rfl⟩, hd⟩ := hz
    exact hs.region_subset (hs.fine_mem_region_of_dist hx hd)
  constructor
  · intro μ x hx
    refine (hU T h₁ x fun z hz ↦ hY z ⟨_, ⟨x, hx, rfl⟩, hz.trans ?_⟩).1 μ
    linarith [T.a0_le_spacing, T.spacing_pos]
  · have hβ₀ : ν.β₀ ≤ 1 := by
      unfold TwoRunNumbers.β₀
      linarith [ν.β_lt_one]
    have hmap := H T.shift T.L_eq T.E_eq T.n T.n_le (T.Ω_eq _ le_rfl) T.Ω_succ_eq T.quadB.U
      T.gauge.gauge YA YB (fun x hx _ hz ↦ ⟨x, hx, hz⟩) T.α T.α_nonneg h₂
      (T.curvature.mono hY le_rfl) ν.β ν.β₀ ν.β_lt_β₀.le hβ₀ (T.quadB.K, T.quadB.ψ, T.quadB.p)
    have hsrc := (retainedTripleSetSourceNorm_mono (S := T.shift.fine) hY _
      (fun _ ↦ zero_le_one) _ _).trans T.source_le
    exact (retainedTripleSetSourceNorm_mono (S := T.A) (Y₂ := YA) (fun x hx ↦ ⟨x, hx, rfl⟩) _
      (fun _ ↦ zero_le_one) _ _).trans (hmap.trans (mul_le_mul_of_nonneg_left hsrc hC))

/-- **The two current transposes** (Supplement `prop:two-run-gradients`,
`prop:two-run-parameter-fields`). For sufficiently small `α`, each `H(s)ᵀ𝐉` has layer norm
of order `-3` at most `C γ`, uniformly in the step and the complex parameters. The linearising
numbers are assumed here (expected from Supplement `lem:two-run-linearising`). -/
theorem exists_layerOrderThreeNorm_liftTranspose_current_le (hGc : IsClosed G.mats)
    (hν : ν.IsLinearising hG) :
    ∃ c > 0, ∃ C, 0 ≤ C ∧ ∀ (T : TwoRunStep hG ν), T.α ≤ c →
      ∀ (Yc : Set (Tor (ellT T.A.L T.A.mT))) (σ : Finset (Tor (ellT T.A.L T.A.mT)))
        (s : Tor (ellT T.A.L T.A.mT) → ℂ), T.IsParameter Yc σ s →
      retainedTripleSetLayerOrderThreeNorm (S := T.A) (T.zA Yc σ) (fun _ ↦ 1)
        (retainedTripleSetLiftTranspose hG _ (T.opsA Yc σ s) T.quadA.J) ≤ C * T.γ ∧
      retainedTripleSetLayerOrderThreeNorm (S := T.shift.fine) (T.zB Yc σ) (fun _ ↦ 1)
        (retainedTripleSetLiftTranspose hG _ (T.opsB Yc σ s) T.quadB.J) ≤ C * T.γ := by
  obtain ⟨_, _, _, _, _, _, -, -, -, -, -, -, hfor⟩ := hν.out
  have hB : 0 ≤ ν.Bs := zero_le_one.trans hfor.one_le_Bs
  let K := divergenceTransposeConst N ν.L ν.Bs ν.θ (ν.θ / 2)
  have hK : 0 ≤ K := divergenceTransposeConst_nonneg N ν.L _ _ hB
  obtain ⟨c, hc, C, hC, H⟩ := exists_sourceNorm_quadA_le hG hGc ν
  refine ⟨c, hc, max (K * C) K, le_max_of_le_right hK, fun T hT Yc σ s hs ↦ ?_⟩
  obtain ⟨hU, hsrc⟩ := H T hT Yc σ s hs
  constructor
  · refine (layerOrderThreeNorm_liftTranspose_current_le hG T.numA T.termsA hB
      (T.tripleA Yc σ s hs ν.β (Or.inl rfl)) T.vectorBlockSpacing_A hU T.realA.K_skew
      (mul_nonneg hC T.γ_nonneg) hsrc).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) T.γ_nonneg
  · refine (layerOrderThreeNorm_liftTranspose_current_le hG T.numB T.termsB hB
      (T.tripleB Yc σ s hs ν.β₀ (Or.inr rfl)) T.vectorBlockSpacing_B (fun μ x _ ↦ T.gauge μ x)
      T.realB.K_skew T.γ_nonneg hs.sourceNorm_enlargement_le).trans ?_
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) T.γ_nonneg

end CoreLean.WilsonLoop.TwoRunStep
