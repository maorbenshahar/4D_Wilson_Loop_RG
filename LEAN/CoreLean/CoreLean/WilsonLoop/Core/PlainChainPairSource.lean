module

public import CoreLean.WilsonLoop.Core.PlainChainFrame
public import CoreLean.WilsonLoop.Core.MembershipChain

/-!
# Excess of the plain chain

## Main statement

`Label.AreSmallOld.plain_excess_le` gives the factor 1/8 in the last paragraph of
Core `lem:chain-far`, from the profile of the move and `eq:move-condition`.

## Implementation notes

We keep the two suprema separate. The inner one uses the distance of the
localised sequence. Its kernel is bounded by that of the new sequence.
The outer one can raise the layer by at most one.

## References

Core `eq:chain-sources`, `prop:membership-moves`, `def:plain-chain`, `lem:chain-far`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop.Label.AreSmallOld

open Blocks Finset

variable {N : ℕ} {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
  {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {G : GaugeGroup N}
  {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G}
  {ν : FlowNumbers} {Y₁ Y₂ Y₃ : Finset (C.pi n ℓ.ord_le).Idx} {Z : ℓ.ChainCentre G}
  {χ₁ χ₂ χ₃ : Site C.size → ℝ} {J₁ J₂ J₃ : LinkArgument N C.toScales}
  {σ ν₁ : ℝ} {ρ : ℕ → ℝ}

local notation "𝒟" => chainNewSeq h𝒳 hL
local notation "𝔖₃" =>
  firstSetting h𝒳 (StageNumbers.toBoundaryParams 𝔫) hL (CubeGrid.unionSites (C.pi n ℓ.ord_le) Y₃)
local notation "U₃" => SupportField.restrict (LocalisedSetting.X 𝔖₃) (ChainCentre.base Z)

private theorem profile_near (hρ : ∀ i, 0 ≤ ρ i)
    (hmono : ∀ i j, i ≤ j → j ≤ n → ρ i ≤ ρ j) (hg : RadiusGrowth ρ)
    {m j : ℕ} (hn : m ≤ n) (hj : j ≤ n) (hm : j ≤ m + 1) :
    (2⁻¹ : ℝ) ^ (n - j) * ρ j ≤ 3 * (2⁻¹ ^ (n - m) * ρ m) := by
  rcases le_or_gt j m with h | h
  · refine (mul_le_mul (pow_le_pow_of_le_one (by norm_num) (by norm_num)
        (show n - m ≤ n - j by omega)) (hmono _ _ h hn) (hρ j) (by positivity)).trans ?_
    exact le_mul_of_one_le_left (mul_nonneg (by positivity) (hρ m)) (by norm_num)
  have h₁ : j - m = 1 := by omega
  rw [show n - m = n - j + 1 by omega, pow_succ]
  have ht := hg m j h
  rw [h₁, pow_one] at ht
  linarith only [mul_le_mul_of_nonneg_left ht
    (show 0 ≤ (2⁻¹ : ℝ) ^ (n - j) by positivity)]

/-- **The plain excess** in Core `lem:chain-far`, with σ = ĉc and ν₁ given by
`eq:excess-room`. The only input on the move is its layer profile on Y₃⁺.
The observation site can be any site outside the treated region. -/
theorem plain_excess_le (h₁ : J₁.IsPlain) (h₂ : J₂.IsPlain) (h₃ : J₃.IsPlain)
    (hδ : 0 ≤ ν.rate) (hlog : Real.log 4 ≤ ν.rate / 2 * (27 * C.L ^ C.eM : ℕ))
    (hρ : ∀ i, 0 ≤ ρ i) (hmono : ∀ i j, i ≤ j → j ≤ n → ρ i ≤ ρ j)
    (hg : RadiusGrowth ρ) (hσ : 0 ≤ σ) (hroom : 96 * (C.L : ℝ) ^ 4 * σ ≤ ν₁)
    (hmove : ∀ z ∈ (𝔖₃).plusSites,
      unitNorm ((U₃).extend 1).toConfig J₃.fluctuation ((𝒟).spacingAt z) z ≤
        σ * 2⁻¹ ^ (n - (𝒟).toDomSeq.sc z) * ρ ((𝒟).toDomSeq.sc z))
    {x : Site C.size} (hx : x ∉ ℓ.treatedRegion 𝒳) :
    3 * h𝒳.nearChainSource hL 𝔫 ν Y₁ Y₂ Y₃ Z χ₁ χ₂ χ₃ J₁ J₂ J₃ x ≤
      ν₁ * 2⁻¹ ^ (n - (𝒟).toDomSeq.sc x) * ρ ((𝒟).toDomSeq.sc x) / 8 := by
  have hn (z) := h𝒳.sc_le_of_Ω_subset hL (D := 𝒟) (fun _ ↦ subset_rfl) z
  have hν := le_trans (by positivity) hroom
  have hs : 216 * σ ≤ ν₁ := by
    have hl : (2 : ℝ) ≤ C.L := by exact_mod_cast (by omega : 2 ≤ C.L)
    exact (mul_le_mul_of_nonneg_right
      (show 216 ≤ 96 * (C.L : ℝ) ^ 4 by
        linarith only [pow_le_pow_left₀ (by norm_num) hl 4]) hσ).trans hroom
  have hp := hρ ((𝒟).toDomSeq.sc x)
  rw [← le_div_iff₀' (by norm_num : (0 : ℝ) < 3)]
  refine (RetainedSmallField.supOn_le_iff (by positivity)).2 fun y hy ↦ ?_
  rw [chainSource_eq_moveSource h₁ h₂ h₃]
  have hxy : dinf x y ≤ 2 * C.L ^ (𝒟).toDomSeq.sc x := by
    rw [dinf_comm, DomainSeq.sc_eq_of_mem_Ω_iff
      (h𝒳.mem_chainNewSeq_Ω_iff_of_notMem_treatedRegion hx)]
    exact (dinf_le_d1 y x).trans hy.2
  have hsc : (𝒟).toDomSeq.sc y ≤ (𝒟).toDomSeq.sc x + 1 := by
    refine (𝒟).toDomSeq.sc_le_succ_of_dinf_le (by rw [DomainSeq.toDomSeq_RM]; positivity) ?_
    rw [DomainSeq.toDomSeq_RM]
    refine (Nat.cast_le.mpr hxy).trans ?_
    exact_mod_cast Nat.mul_le_mul_right _ (show 2 ≤ 27 * C.L ^ C.eM from
      le_trans (by norm_num) (Nat.le_mul_of_pos_right _ (pow_pos C.L_pos _)))
  refine (DomainSeq.decaySup_le_iff (by positivity)).2 fun z hz ↦ ?_
  have hd := DomainSeq.siteDist_le_of_Ω_subset (𝔖₃).Ω_subset y z
  have hu := (𝒟).exp_mul_le_of_profile (by positivity) hlog hρ hmono
    (fun i j h _ ↦ hg i j h) hσ (hn y) (hn z) (hmove z hz)
  refine (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_)
    (unitNorm_nonneg ((𝒟).spacingAt_pos z).le)).trans (hu.trans ?_)
  · rw [neg_mul]
    exact neg_le_neg (mul_le_mul_of_nonneg_left hd (by positivity))
  · have h := profile_near hρ hmono hg (hn x) (hn y) hsc
    linarith only [mul_le_mul_of_nonneg_left h hσ, mul_le_mul_of_nonneg_right hs
      (show 0 ≤ (2⁻¹ : ℝ) ^ (n - (𝒟).toDomSeq.sc x) * ρ ((𝒟).toDomSeq.sc x) by positivity)]

end CoreLean.WilsonLoop.Label.AreSmallOld
