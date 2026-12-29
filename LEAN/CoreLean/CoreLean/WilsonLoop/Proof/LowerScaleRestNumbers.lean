module

public import CoreLean.WilsonLoop.Core.ChainConditions
public import CoreLean.WilsonLoop.Proof.LowerScaleActualNumbers

/-!
# The common threshold for the lower pairs

## Main statements

* `ChainLevel.lowerPairMax_le` compares the frame and both third-pair estimates
  of Core `prop:third-pair` with one multiple of the envelope for root data.
* `PreCouplingConstants.eventually_lowerPairBounds` chooses this envelope and
  the resulting threshold in Core `prop:lower-scale-chain` before the coupling.

The coefficient on the root includes the half-step estimates and the factors
from changing units. The source coefficient simultaneously bounds the collar
source, 𝔔 and ς in units of the source of `eq:chain-conditions-sources`.
-/

@[expose] public section

noncomputable section

open Filter

namespace CoreLean.WilsonLoop

namespace ChainLevel

/-- The largest input of `lem:base-smooth`. Here r bounds the root and the
base of the chain, d is the allowance ρ₀ / C_J at the reading layer, and
λ is the decay factor of an old layer. -/
def lowerPairMax (D : ChainLevel) (r d Cfl C₃₂ s Q lam : ℝ) : ℝ :=
  max r (max ((1 + Cfl * s) * r + Cfl * s + d)
    (C₃₂ * max (D.gain * (Q + D.ρ₀) + D.ω + 2 * D.δ + D.q)
      (lam * (D.ς * D.gain + D.ω + 2 * D.δ))))

/-- Coefficient for the three sources in the frame and the third pair. -/
def lowerSourceCoeff (M K : ℝ) : ℝ := K * (M ^ 2 + 2 * M ^ 8 + 1)

/-- Coefficient for the largest input, with the collar product estimated
on the interval [0,1] for the root envelope. -/
def lowerPairCoeff (M K Cfl C₃₂ : ℝ) : ℝ :=
  2 + 2 * Cfl * lowerSourceCoeff M K + C₃₂ * (lowerSourceCoeff M K + 3)

variable {D : ChainLevel} {L M δs b : ℝ}

private theorem source_bounds (h : D.IsRegular L) (hs : D.IsSmall M δs 1)
    (ht : D.t + D.τ ≤ b) (h₀ : D.ρ₀ ≤ b) (h₁ : D.ρ₁ ≤ b) :
    D.source M ≤ (M ^ 2 + 2 * M ^ 8 + 1) * b ∧ D.ω + 2 * D.δ + D.q ≤ 2 * b := by
  have he := (le_mul_of_one_le_left
    (show 0 ≤ D.ω + D.δ + D.q by
      linarith [h.ω_nonneg, h.δ_nonneg, h.q_nonneg]) h.one_le_sqrt).trans hs.errors
  unfold source
  constructor
  · linarith [mul_le_mul_of_nonneg_left ht (sq_nonneg M),
      mul_le_mul_of_nonneg_left (add_le_add h₀ h₁) (show 0 ≤ M ^ 8 by positivity)]
  · linarith [h.ω_nonneg, h.q_nonneg]

/-- The uniform estimate in the step “The smoothness of the pairs” of
`prop:lower-scale-chain`, including both zones of `prop:third-pair`(iii),(v).
The indices of r, d and the chain level may all be different. -/
theorem lowerPairMax_le (h : D.IsRegular L) (hs : D.IsSmall M δs 1)
    (hb : b ≤ 1) (ht : D.t + D.τ ≤ b) (h₀ : D.ρ₀ ≤ b) (h₁ : D.ρ₁ ≤ b)
    {r d K Cfl C₃₂ s Q lam : ℝ} (hr : r ≤ b) (hd : d ≤ b)
    (hK : 0 ≤ K) (hf : 0 ≤ Cfl) (hc : 0 ≤ C₃₂)
    (hsrc : 0 ≤ s) (hs' : s ≤ K * D.source M)
    (hQ : Q ≤ K * D.source M) (hς : D.ς ≤ K * D.source M)
    (hl : lam ∈ Set.Icc (0 : ℝ) 1) :
    D.lowerPairMax r d Cfl C₃₂ s Q lam ≤ lowerPairCoeff M K Cfl C₃₂ * b := by
  have bpos := h.ρ₀_pos.trans_le h₀
  obtain ⟨hE, he⟩ := source_bounds h hs ht h₀ h₁
  let A := lowerSourceCoeff M K
  have hA : 0 ≤ A := by unfold A lowerSourceCoeff; positivity
  have hB : K * D.source M ≤ A * b := by
    unfold A lowerSourceCoeff
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hE hK
  have hg := h.gain_le.trans (inv_le_one_of_one_le₀ h.one_le_R)
  have hnear := mul_le_mul (add_le_add (hQ.trans hB) h₀) hg h.gain_nonneg
    (show 0 ≤ A * b + b by positivity)
  rw [mul_comm (Q + D.ρ₀)] at hnear
  have hinside := mul_le_mul (hς.trans hB) hg h.gain_nonneg
    (show 0 ≤ A * b by positivity)
  have hthird : max (D.gain * (Q + D.ρ₀) + D.ω + 2 * D.δ + D.q)
      (lam * (D.ς * D.gain + D.ω + 2 * D.δ)) ≤ (A + 3) * b := by
    refine max_le (by linarith) ?_
    rw [mul_comm lam]
    exact (mul_le_mul (by linarith [h.q_nonneg] :
      D.ς * D.gain + D.ω + 2 * D.δ ≤ (A + 3) * b) hl.2 hl.1
        (by positivity)).trans (by rw [mul_one])
  have hflow := mul_le_mul_of_nonneg_left (hs'.trans hB) hf
  have hfr := mul_le_mul_of_nonneg_left hr (show 0 ≤ 1 + Cfl * s by positivity)
  have hprod := mul_le_of_le_one_right (mul_nonneg hf hsrc) hb
  have hc' : 0 ≤ C₃₂ * ((A + 3) * b) := by positivity
  have hf' : 0 ≤ Cfl * (A * b) := by positivity
  unfold lowerPairMax lowerPairCoeff
  change _ ≤ (2 + 2 * Cfl * A + C₃₂ * (A + 3)) * b
  refine max_le (by linarith) (max_le (by linarith) ?_)
  linarith [mul_le_mul_of_nonneg_left hthird hc]

end ChainLevel

open ChainLevel

private theorem threshold_mono {c p A q g : ℝ} (hg : 0 < g)
    (hl : 1 ≤ Real.log (g ^ (-2 : ℤ))) (hc : 0 ≤ c) (ha : c ≤ A) (hp : p ≤ q) :
    couplingThreshold c p g ≤ couplingThreshold A q g := by
  unfold couplingThreshold
  exact mul_le_mul (mul_le_mul_of_nonneg_right ha hg.le)
    (Real.rpow_le_rpow_of_exponent_le hl hp)
    (Real.rpow_nonneg (zero_le_one.trans hl) _) (mul_nonneg (hc.trans ha) hg.le)

/-- **The threshold of Core `prop:lower-scale-chain`.** The coefficient B
includes 20 L² M max(B₃,B₄) Cᵣ of the root estimate, enlarged to cover the
half step and the base of the argument. Choose it and the logarithmic loss
a, then bound all three sources by K times the chain source. The witness b
bounds the data at *every* index, s bounds the inputs to `lem:base-smooth`.
The conclusion supplies its numerical tests and those for cell readings. -/
theorem PreCouplingConstants.eventually_lowerPairBounds {L : ℕ}
    (C : PreCouplingConstants L) (hL : 0 < L) (hq : 0 ≤ C.q₀) (N : ℕ)
    {f CJ cE cD B K Cfl C₃₂ Cbs : ℝ} (hf : 1 ≤ f) (hJ : 1 ≤ CJ)
    (hc : 0 < cE) (hD : 0 < cD) (hB : 0 < B) (a : ℝ)
    (hK : 0 ≤ K) (hfl : 0 ≤ Cfl) (h₃₂ : 0 ≤ C₃₂) (hbs : 0 < Cbs) :
    ∃ A p : ℝ, 0 < A ∧ C.EventuallyForallTubeSettings fun PC S ↦
      ∃ b s : ℝ, b ∈ Set.Ioc (0 : ℝ) 1 ∧
        (∀ i, B * Real.log (S.ref i ^ (-2 : ℤ)) ^ a *
            couplingThreshold PC.A₀ PC.p₀ (S.ref i) ≤ b ∧
          (S.backgroundRadii hf hJ hc).ρ₀ i ≤ b ∧
          (S.backgroundRadii hf hJ hc).ρ₁ i ≤ b) ∧
        s = lowerPairCoeff S.cubeSystem.M K Cfl C₃₂ * b ∧
        s ∈ Set.Ioc (0 : ℝ) (1 / 32) ∧ Cbs * (s + s + s) ≤ couplingThreshold A p PC.γ ∧
        (S.backgroundRadii hf hJ hc).LowerScaleNumbers N L S.cubeSystem.M S.ref
          (cE * (C.Cα₀ / f)) cD (couplingThreshold A p PC.γ) := by
  let F := lowerPairCoeff (L ^ C.m : ℕ) K Cfl C₃₂
  let H := B * C.A₀ + C.Cα₀ + C.Cα₁
  let p := max (a + C.p₀) (max C.q₀ C.q₁)
  have h₀ := C.Cα₀_pos
  have h₁ := C.Cα₁_pos
  have hε := C.A₀_pos
  have hH : 0 < H := by unfold H; positivity
  have hF : 0 < F := by unfold F lowerPairCoeff lowerSourceCoeff; positivity
  let A := Cbs * (F + F + F) * H
  have hA : 0 < A := by unfold A; positivity
  refine ⟨A, p, hA, ?_⟩
  filter_upwards [C.eventually_lowerScaleNumbers hL hq N hf hJ hc hD hH p,
    C.eventually_lowerScaleNumbers hL hq N hf hJ hc hD (mul_pos hF hH) p,
    C.eventually_lowerScaleNumbers hL hq N hf hJ hc hD hA p] with γ hb hs ht hγ S
  let b := couplingThreshold H p γ
  have hb' : b ∈ Set.Ioc (0 : ℝ) (1 / 512) := (hb hγ S).1.small
  have hs' : F * b ∈ Set.Ioc (0 : ℝ) (1 / 512) := by
    convert (hs hγ S).1.small using 1
    change F * b = couplingThreshold (F * H) p γ
    unfold b couplingThreshold
    ring
  refine ⟨b, F * b, ⟨hb'.1, by linarith [hb'.2]⟩, ?_, rfl,
    ⟨hs'.1, by linarith [hs'.2]⟩, ?_, (ht hγ S).1⟩
  · intro i
    have hi := (hb hγ S).2 i
    have hl := one_le_two.trans (S.two_le_log_ref i)
    have hpos := S.ref_pos i
    change B * _ ^ a * couplingThreshold C.A₀ C.p₀ _ ≤ _ ∧
      couplingThreshold C.Cα₀ C.q₀ _ / f ≤ _ ∧ couplingThreshold C.Cα₁ C.q₁ _ / f ≤ _
    have hprod := mul_pos hB hε
    refine ⟨?_, (div_le_self (S.couplingThreshold_ref_pos h₀ _ i).le hf).trans ?_,
      (div_le_self (S.couplingThreshold_ref_pos h₁ _ i).le hf).trans ?_⟩
    · refine le_trans ?_ ((threshold_mono hpos hl hprod.le
        (show B * C.A₀ ≤ H by unfold H; linarith) (le_max_left _ _)).trans hi)
      unfold couplingThreshold
      rw [Real.rpow_add (zero_lt_one.trans_le hl)]
      exact le_of_eq (by ring)
    · exact (threshold_mono hpos hl h₀.le (by unfold H; linarith)
        ((le_max_left _ _).trans (le_max_right _ _))).trans hi
    · exact (threshold_mono hpos hl h₁.le (by unfold H; linarith)
        ((le_max_right _ _).trans (le_max_right _ _))).trans hi
  · change _ ≤ couplingThreshold A p γ
    unfold b A couplingThreshold
    exact le_of_eq (by ring)

end CoreLean.WilsonLoop

end
