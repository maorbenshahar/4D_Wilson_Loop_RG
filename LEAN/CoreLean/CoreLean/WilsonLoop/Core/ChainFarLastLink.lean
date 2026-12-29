module

public import CoreLean.WilsonLoop.Core.ChainFarDerivative

/-!
# Hölder decay at the last link — Core `lem:chain-far`

## Main statement

`last_link` obtains both decay estimates used in `frame_bound` at the same rate
from the preceding link and the inner chart.

## References

Core `eq:background-derivative`, `eq:link-difference`, `eq:chain-far-bound`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop.ChainFar

open DomainSeq RetainedVariational SequenceIndex

/-- The coefficient of the cutoff estimate for the last row majorant. -/
def cutoffConst (L : ℕ) (B₆' : ℝ) (Q : Numbers) : ℝ :=
  B₆' * 3 * (linkMomentConst L (Q.rate / 8) * Q.rows (Q.rate / 8) (Q.K₂ L))

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput}
  {S : Scales} {e e' R R' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT} [NeZero R]
  {𝔖 : LocalisedSetting he R he' R'} {s : Source S} {Q : Numbers}
  {W : Finset (Site S.size)} {V : Data G S} {U : GField G S.size}
  {r βb : ℝ} {Kd : BackgroundFieldNumbers}
  {B P : LBond 𝔖.D.toSeqDom → Matrix (Fin N) (Fin N) ℂ}

local notation "𝓗" => 𝔖.D.backgroundForm hG W V U r Kd.B₆

/-- **The final step with the Hölder modulus**. Use `three_links` for the estimate
of the second link. The single-bond derivative input comes from the inner chart
at the common base. Both conclusions have the rate `δ'' / 16`. -/
theorem last_link {F F₀} {r₀ a₅ : ℝ}
    (hc : IsInnerLandauChart hG a₅ 𝔖.D.toSeqDom (S.toTorus W)
      (U.toConfig.cast 𝔖.D.size_eq_N0) (V.toLayer 𝔖.D) F F₀ r₀)
    (hi : RetainedSupportedInnerBackgroundAt (S := 𝔖.D.toSeqDom) hG (S.toTorus W)
      (U.toConfig.cast 𝔖.D.size_eq_N0) (V.toLayer 𝔖.D) F F₀ r₀ Kd.δ₂ βb Kd.B₆ Kd.B₆')
    (hr : r < r₀) (hs : Kd.B₆ * r ≤ a₅)
    (hB : B ∈ rowPolydiscC G _ r) (hP : P ∈ rowPolydiscC G _ r)
    {β : ℝ} (hβ : 0 ≤ β) (hβb : β ≤ βb) (hβ' : β ≤ 1)
    (hRM : 2 * S.L ≤ R * S.L ^ e) (hδ : Q.δ₂ = Kd.δ₂)
    {f₂ H₁ : Site S.size → ℝ}
    (h₂ : Decays s (Q.rate / 8) (Q.K₂ S.L) f₂)
    (h₁ : IsStep Q s 𝔖.D (B - P) f₂ (𝔖.D.linkError U.toConfig (𝓗 B) (𝓗 P)) H₁) :
    Decays s (Q.rate / 16) (Q.K₁ S.L) (𝔖.D.linkError U.toConfig (𝓗 B) (𝓗 P)) ∧
    Decays s (Q.rate / 16)
      (holderConst S.L (Q.rate / 16) (Q.K₁ S.L) (cutoffConst S.L Kd.B₆' Q))
      (𝔖.unitHolder β U.toConfig (𝓗 B - 𝓗 P)) := by
  have hq := Q.rate_pos
  have hk : 0 ≤ Q.K₂ S.L := Q.next_nonneg _ _ _
  have hu : Q.rate / 8 ≤ Q.rate / 2 := by linarith only [hq]
  have h := h₁.decay h₂ hk le_rfl hu
  rw [show Q.rate / 8 / 2 = Q.rate / 16 by ring] at h
  refine ⟨h, ?_⟩
  have hγ : 0 < Q.rate / 8 := by positivity
  have hg : Q.rate / 8 ≤ Kd.δ₂ := (hu.trans (half_le_self hq.le)).trans
    ((min_le_left _ _).trans_eq hδ)
  have ha := Q.rows_nonneg (Q.rate / 8) (Q.K₂ S.L)
  have hn : 0 ≤ Kd.B₆' * 3 := mul_nonneg Kd.B₆'_nonneg (by norm_num)
  have hC : 0 ≤ cutoffConst S.L Kd.B₆' Q :=
    mul_nonneg hn (mul_nonneg (linkMomentConst_nonneg _ _) ha)
  intro x t ht hz
  refine unitHolder_le_of_decay (G := G) (fun μ p ↦ (U μ p).property) hβ'
    (Q.next_nonneg _ _ _) hC (by positivity) hRM h₁.distance hz h ?_
  have hm := linkMoment_le_of_decay hγ hg ha h₁.size h₁.separation h₁.distance
    (h₁.rows_le h₂ hk hγ hu) hz
  rw [show Q.rate / 8 / 2 = Q.rate / 16 by ring] at hm
  have hcut := (link_bounds_of_inner (D := 𝔖.D) (Kd := Kd) hc hi hr hs hB hP hβ hβb hβ' x).2
  exact hcut.trans ((mul_le_mul_of_nonneg_left hm hn).trans_eq (mul_assoc _ _ _).symm)

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **The estimate field of `IsStep` for the two moved minimisers**. Use
`(1 + 16 C) B₆` as `response`. Only the tests of `lem:gauged-bound` are needed
in addition to the hypotheses of the inner chart. -/
theorem exists_linkError_of_inner [CompactSpace G.carrier] (hG : G.LieInput) (L : ℕ) :
    ∃ ρ C : ℝ, 0 < ρ ∧ 0 < C ∧ ∀ {S : Scales}, S.L = L →
      ∀ {e R : ℕ} {he : e ≤ S.mT} [NeZero R] (D : DomainSeq S e he R)
        (W : Finset (Site S.size)) (V : Data G S) (U : GField G S.size)
        (Kd : BackgroundFieldNumbers) {F F₀} {r₀ r a₅ βb : ℝ},
      IsInnerLandauChart hG a₅ D.toSeqDom (S.toTorus W)
        (U.toConfig.cast D.size_eq_N0) (V.toLayer D) F F₀ r₀ →
      RetainedSupportedInnerBackgroundAt (S := D.toSeqDom) hG (S.toTorus W)
        (U.toConfig.cast D.size_eq_N0) (V.toLayer D) F F₀ r₀ Kd.δ₂ βb Kd.B₆ Kd.B₆' →
      r < r₀ → Kd.B₆ * r ≤ a₅ → ∀ {B P : LBond D.toSeqDom → Mat},
      B ∈ rowPolydiscC G _ r → P ∈ rowPolydiscC G _ r → ∀ x,
      (∀ q ∈ plaquettesIn (D.blockSites (D.blockPoint x)),
        (plaqDev U q : ℝ) ≤ ρ * (S.spacing 0 / D.spacingAt x) ^ 2) →
      D.InBlockDisc G (D.blockSites (D.blockPoint x)) (ρ / 4)
        (D.backgroundForm hG W V U r Kd.B₆ B) →
      D.InBlockDisc G (D.blockSites (D.blockPoint x)) (ρ / 4)
        (D.backgroundForm hG W V U r Kd.B₆ P) →
      D.linkError U.toConfig (D.backgroundForm hG W V U r Kd.B₆ B)
        (D.backgroundForm hG W V U r Kd.B₆ P) x ≤
          (1 + 16 * C) * Kd.B₆ * D.linkMoment Kd.δ₂ (B - P) x := by
  obtain ⟨ρ, C, hρ, hC, h⟩ := exists_linkError_le hG L
  refine ⟨ρ, C, hρ, hC, ?_⟩
  intro S hS e R he _ D W V U Kd F F₀ r₀ r a₅ βb hc hi hr hs B P hB hP x hp hK hQ
  obtain ⟨hu, hf, hd⟩ := hc.link_bounds hi hr Kd.B₆_nonneg hs
  have hx := D.mem_blockSites_blockPoint x
  have hm := unitNorm_backgroundForm_sub_le (D := D) (Kd := Kd) hu hf hd hB hP
  exact (h hS D U _ _ x hx (by rw [← sc_eq_of_mem_blockSites hx]; exact hp)
    hK hQ Kd.B₆_nonneg (fun z _ ↦ hm z)).2.2

omit [NeZero N] in
/-- At equal data the joint field and gauge error vanishes identically. This
realises a step of the recursion by actual moves, including at zero rows. -/
theorem isStep_equal {D : DomainSeq S e he R} (U : Config N S.size) (K : Form1 N S.size)
    (hd : ∀ x z, s.d x z ≤ D.siteDist x z) (hL : S.L ≤ R * S.L ^ e)
    (hr : summationR1 S.L (1 / 2) (Q.rate / 8) ≤ ((R * S.L ^ e : ℕ) : ℝ)) :
    IsStep (N := N) Q s D 0 0 (D.linkError U K K) 0 := by
  have he : D.linkError U K K = 0 := by
    funext x
    simp [linkError, linkGauge]
  rw [he]
  exact isStep_zero hd hL hr

omit [NeZero N] in
/-- Flat data meet the outer patch tests whenever both cells lie in the layer
domain. In particular at scale zero this holds even at an outer bond meeting
`Ω₁`, since `Ω₀` is the torus. -/
theorem outerPatch_one {D : DomainSeq S e he R} {j : ℕ} {hj : j ≤ S.k}
    {b : Fin 4 × Site (S.cellNum j)} (h : S.bondCells hj b ⊆ D.Ω j) (hr : 0 ≤ r) :
    D.OuterPatch hj b Finset.univ (1 : GField G S.size) r where
  blocks _ _ := Finset.subset_univ _
  layer := h
  cells _ _ _ _ := by rw [plaqDev_one, NNReal.coe_zero, zero_mul]; exact hr
  plaq _ _ _ _ := by rw [plaqDev_one, NNReal.coe_zero]; positivity

end CoreLean.WilsonLoop.ChainFar
