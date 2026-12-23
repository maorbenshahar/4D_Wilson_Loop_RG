import CoreLean.WilsonLoop.Core.StepLocalisationGrid
import CoreLean.WilsonLoop.Core.StepWalksUpstream
import CoreLean.RetainedBlockSize

/-!
# Block sizes for the localisation field

Core `def:block-size`, `def:parameter-operators`, `prop:parameter-field`.
The walk exponent is fixed before the minimiser constants or the order of the step.
The lower bound `R₁` in the block-size data also makes `M/L` large enough to use
`lem:background-admissible` on the intermediate sequence, even if `M = L^{m_𝕋}`.

* `LocalisationWalks.isWalkStep` gives the walk setting at that intermediate scale.
* `LocalisationWalks.estimates` collects the bounds on the walk sequence, in particular
  the exponential and summation conditions used by `prop:parameter-field`.
-/

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices WalkLocal WalkFamilies RetainedSmallField RetainedUnit

/-- Numbers chosen before the step for Core `prop:parameter-field`, with `β = 1/2`,
`R_W = 200L` and `R_X = 50L`. The propagator parameters supply the size conditions
of Core `prop:triple-set`. -/
structure LocalisationWalks (L : ℕ) where
  hL : 28 ≤ L
  P : RetainedPropagatorCorollaryParameters L
  /-- Exponent of the walk block size `M_w`. -/
  w : ℕ
  m₁_le : P.size.m₁ ≤ w
  twelve_le : 12 ≤ L ^ w
  /-- Decay rate of the families. -/
  δ : ℝ
  δ_pos : 0 < δ
  /-- Smallness threshold for the configuration of the walks. -/
  aw : ℝ
  aw_pos : 0 < aw
  /-- Cube and local domain constants. -/
  ccube : ℝ
  cE : ℝ
  cE_pos : 0 < cE
  cE_le : cE ≤ ccube
  /-- Upper bound for the second entry parameter. -/
  γ₀ : ℝ
  γ₀_pos : 0 < γ₀
  /-- Constraint radius and field bound in the Lie algebra norm. -/
  c₁₂ : ℝ
  C₁₉ : ℝ
  c₁₂_pos : 0 < c₁₂
  C₁₉_nonneg : 0 ≤ C₁₉

namespace LocalisationWalks

variable {L : ℕ} (W : LocalisationWalks L)

/-- Rates for the localisation field alone. Only the decay rate of the families
is used here. Choose `δ_D` to give `δ₅ = 2⁻²¹δ_D = (δ/4)/2` in Core `prop:parameter-field`. -/
def rates : BlockSizeRates :=
  have h := W.δ_pos
  { δ₀ := W.δ, δ₂ := W.δ, δ₆ := W.δ, δac := W.δ, δD := 2 ^ 18 * W.δ
    θΓ := W.δ, δU := W.δ, θU := W.δ, δI := W.δ, δ₅ := W.δ / 4 / 2
    δ₀_pos := h, δ₂_pos := h, δ₆_pos := h, δac_pos := h, δD_pos := by positivity
    θΓ_pos := h, δU_pos := h, θU_pos := h, δI_pos := h, δ₅_pos := by positivity }

theorem δ₅_eq : W.rates.δ₅ = 2⁻¹ ^ 21 * W.rates.δD := by
  change W.δ / 4 / 2 = 2⁻¹ ^ 21 * (2 ^ 18 * W.δ)
  ring

/-- Use the separation cutoff `R₁` of Core `eq:block-size` to accommodate the
intermediate exponent and the separation `R_sf` of the propagator. -/
def data (eMc : ℕ) : BlockSizeData where
  L := L
  three_le_L := le_trans (by decide) W.hL
  rates := W.rates
  RW := 200 * L
  R₁ := (max ((20 + 2 * (200 * L)) * L) W.P.size.R_sf * L : ℕ)
  Mw := (L ^ W.w : ℕ)
  Mc := (L : ℝ) ^ eMc

variable {eMc m n : ℕ} {κ : ℝ}

/-- At the intermediate block size `L^m = M/L` both cutoffs for the walks still hold. -/
theorem intermediate_size (hb : (W.data eMc).IsBlockSize κ (L ^ (m + 1))) :
    max ((20 + 2 * (200 * L)) * L) W.P.size.R_sf * L ^ W.w ≤ L ^ m := by
  have hp : 0 < L := lt_of_lt_of_le (by decide) W.hL
  apply Nat.le_of_mul_le_mul_right _ hp
  rw [mul_right_comm, ← pow_succ]
  have h := ((W.data eMc).blockSize_condition hb).1
  have ha := (mul_le_mul_of_nonneg_right (le_max_right _ _)
    (show 0 ≤ (W.data eMc).Mw from Nat.cast_nonneg _)).trans h
  dsimp only [data] at ha
  exact_mod_cast ha

/-- The sequence with block size `M/L` is a walk step. We only need that its
separation is at least `27`. -/
theorem isWalkStep {S : SeqDom} (hL : S.L = L) (hn : n < S.k)
    (hΩ : S.Ω (n + 2) = ∅) (hR : 27 ≤ S.R)
    (hb : (W.data eMc).IsBlockSize κ (L ^ (S.mM + 1))) :
    IsWalkStep L W.w 1 W.P.size.R_sf S n := by
  have hp : 0 < L := lt_of_lt_of_le (by decide) W.hL
  have h := W.intermediate_size hb
  rw [max_mul_of_nonneg _ _ (Nat.zero_le _), max_le_iff] at h
  refine ⟨hL, hn, hΩ, hR, h.1, ?_, h.2.trans (Nat.le_mul_of_pos_left _ (by decide))⟩
  exact_mod_cast Nat.one_le_of_lt (pow_pos hp S.mM)

/-- Bounds at the original block exponent `m` on a sequence reblocked for the walks.
The product `RM_w` is still `27M` (Core `def:parameter-operators`). -/
structure Estimates (T : SeqDom) (m : ℕ) (κ : ℝ) : Prop where
  walkBlock : (20 + 2 * (200 * L)) * T.L * T.L ^ T.mM ≤ T.L ^ m
  large : 2 ^ 14 * κ ≤ W.δ * (T.L : ℝ) ^ m
  log : 4 * 3 * Real.log T.L ≤ W.δ / 2 * ((T.R * T.L ^ T.mM : ℕ) : ℝ)
  summable : T.toContSeq.r1 (1 / 4) (W.δ / 2) ≤ ((T.R * T.L ^ T.mM : ℕ) : ℝ)
  field : T.toContSeq.r1 (1 / 2) (W.δ / 4 / 2) ≤ ((T.R * T.L ^ T.mM : ℕ) : ℝ)
  geometry : ∃ Q : RetainedPropagatorCorollaryParameters T.L,
    RetainedTripleSetGeometry (S := T) Set.univ Q (W.δ / 4) 1 (W.δ / 4) ∧ Q.size.m₁ ≤ T.mM

/-- The conditions for the field with parameters at arbitrary `κ ≥ 1` follow from
Core `eq:block-size`. No upper bound on `κ` independent of the block size is needed. -/
theorem estimates {T : SeqDom} (hL : T.L = L) (hw : T.mM = W.w)
    (hR : W.P.size.R_sf ≤ T.R) (hprod : T.R * T.L ^ T.mM = 27 * L ^ m)
    (hκ : 1 ≤ κ) (hb : (W.data eMc).IsBlockSize κ (L ^ m)) :
    W.Estimates T m κ := by
  subst L
  have h28 := W.hL
  have hL1 : (1 : ℝ) ≤ T.L := by exact_mod_cast T.Lpos
  have hMc : 1 ≤ (W.data eMc).Mc := one_le_pow₀ hL1
  have hδ : (W.data eMc).rates.δM ≤ W.δ / 4 / 2 := by
    refine (min_le_left _ _).trans ?_
    change 2⁻¹ ^ 35 * W.δ ≤ _
    linarith only [W.δ_pos]
  have hpos := W.δ_pos
  have hsum (α δ : ℝ) (ha : 1 / 4 ≤ α) (hd : W.δ / 4 / 2 ≤ δ) :
      T.toContSeq.r1 α δ ≤ ((T.R * T.L ^ T.mM : ℕ) : ℝ) := by
    rw [hprod, Nat.cast_mul, Nat.cast_ofNat]
    exact ((W.data eMc).blockSize_consequences hκ hMc hb (hδ.trans hd) ha).1
  have hcond := (W.data eMc).blockSize_condition hb
  have hsq : 4 * (T.L : ℝ) ^ 2 ≤ ((T.R * T.L ^ T.mM : ℕ) : ℝ) := by
    rw [hprod, Nat.cast_mul, Nat.cast_ofNat]
    have hb₂ : (T.L : ℝ) ^ 2 * (W.data eMc).Mc ≤ ((T.L ^ m : ℕ) : ℝ) := hcond.2.1
    nlinarith [mul_le_mul_of_nonneg_left hMc (sq_nonneg (T.L : ℝ))]
  have hf := hsum (1/2) _ (by norm_num) le_rfl
  refine ⟨?_, ?_, ?_, hsum _ _ le_rfl (by linarith), hf, W.P, ?_, hw.symm ▸ W.m₁_le⟩
  · rw [hw]
    have ha := (mul_le_mul_of_nonneg_right (le_max_left _ _) (show 0 ≤ (W.data eMc).Mw by
      change 0 ≤ ((T.L ^ W.w : ℕ) : ℝ)
      positivity)).trans hcond.1
    dsimp only [data] at ha
    exact_mod_cast ha
  · rw [← Nat.cast_pow]
    exact ((W.data eMc).blockSize_consequences hκ hMc hb
      (hδ.trans (by linarith : W.δ / 4 / 2 ≤ W.δ)) (le_refl (1 / 4))).2.2.1
  · rw [hprod, Nat.cast_mul, Nat.cast_ofNat]
    have h : 16 * Real.log T.L ≤ W.δ / 4 / 2 * ((T.L ^ m : ℕ) : ℝ) :=
      ((le_max_right _ _).trans hcond.2.2.2).trans
        (mul_le_mul_of_nonneg_right hδ (Nat.cast_nonneg _))
    linarith [Real.log_nonneg hL1]
  · have ht : 16 ≤ ellT T.L T.mT := by
      have hl := Nat.pow_le_pow_right T.Lpos T.one_le_mT
      rw [pow_one] at hl
      unfold ellT
      exact_mod_cast (by omega : 16 ≤ 2 * T.L ^ T.mT)
    exact ⟨Or.inl rfl, hR, max_le (by nlinarith) (max_le hsq hf),
      hsum _ _ (by norm_num) (by linarith), ht, Or.inl (hw.symm ▸ W.m₁_le)⟩

end LocalisationWalks
end CoreLean.WilsonLoop
