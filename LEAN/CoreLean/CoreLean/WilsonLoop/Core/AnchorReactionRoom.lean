module

public import CoreLean.WilsonLoop.Core.AnchorReaction
public import CoreLean.WilsonLoop.Core.LastTestsConditions

/-!
# The frame of a chain at the anchors of a kept region, with room

Core (`Continuum Limit Drafts/BALABAN_CORE.tex`), `lem:anchor-reaction`, the last statement: if the
anchor `y` is at a weighted distance of at least `½(R_nM - 1) + (27/2)M max{0, n - m - 1}` from the
union `𝒵` of the treated components, with `27δ'M ≥ 4` and under the condition
`eq:anchor-reaction-room`, then the second term of `eq:anchor-reaction` is at most the first one,
and

  `‖k₁(y)^{±1} - 1‖ ≤ (1/16) θ^a_m 2^{-(n-m)}`.

## Main statements

* `exp_neg_mul_sqrt_le`: `e^{-s}√(2(s + 1)) ≤ 2·2^{-s}`, the comparison of the decay in the distance
  with the growth of the radii.
* `Label.AreSmallOld.anchorBound_of_anchorMove_of_room`: the last statement of the lemma.
* `AdmissibleConstants.eventually_anchorReactionRoom`: `eq:anchor-reaction-room` holds for `γ`
  small.

## References

* Core `lem:anchor-reaction`, `eq:anchor-reaction-room`, `lem:factor-field`(i), `def:admissible`.
-/

@[expose] public section

open Filter Finset

open scoped Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks CubeGrid

/-- `e^{-s}√(2(s + 1)) ≤ 2·2^{-s}` (Core, the proof of `lem:anchor-reaction`), by
`e² ≥ 6` and Bernoulli's inequality. -/
theorem exp_neg_mul_sqrt_le (s : ℕ) :
    Real.exp (-s) * √(2 * (s + 1)) ≤ 2 * 2⁻¹ ^ s := by
  have he : (6 : ℝ) ≤ Real.exp 1 ^ 2 := by nlinarith [Real.exp_one_gt_d9]
  have h₁ : (s : ℝ) + 1 ≤ 2 * (3 / 2 : ℝ) ^ s := by
    have := one_add_mul_le_pow (by norm_num : (-2 : ℝ) ≤ 1 / 2) s
    norm_num at this
    linarith
  have h₂ : (4 : ℝ) ^ s * (3 / 2 : ℝ) ^ s ≤ Real.exp s ^ 2 := by
    rw [← mul_pow, ← Real.exp_one_pow, ← pow_mul, mul_comm s, pow_mul]
    exact pow_le_pow_left₀ (by norm_num) (by linarith) s
  have h₃ : √(2 * (s + 1)) ≤ 2 * 2⁻¹ ^ s * Real.exp s := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    have h₄ : (3 / 2 : ℝ) ^ s = 2⁻¹ ^ s * 2⁻¹ ^ s * (4 ^ s * (3 / 2 : ℝ) ^ s) := by
      rw [← mul_pow, ← mul_pow, ← mul_pow]; norm_num
    calc 2 * ((s : ℝ) + 1) ≤ 4 * (3 / 2 : ℝ) ^ s := by linarith
      _ = 4 * (2⁻¹ ^ s * 2⁻¹ ^ s * (4 ^ s * (3 / 2 : ℝ) ^ s)) := by rw [← h₄]
      _ ≤ 4 * (2⁻¹ ^ s * 2⁻¹ ^ s * Real.exp s ^ 2) := by gcongr
      _ = (2 * 2⁻¹ ^ s * Real.exp s) ^ 2 := by ring
  rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)]
  linarith

variable {N : ℕ}

namespace Label.AreSmallOld

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
  {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {G : GaugeGroup N}
  {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G}
  {ν : FlowNumbers} {Y₁ Y₂ Y₃ : Finset (C.pi n ℓ.ord_le).Idx} {Z : ℓ.ChainCentre G}
  {χ₁ χ₂ χ₃ : Site C.size → ℝ} {J₁ J₂ J₃ : LinkArgument N C.toScales}

/-- **`lem:anchor-reaction`, the last statement** (Core): at an anchor `y` of the scale `m < n`, at
a weighted distance of at least `½(R_nM - 1) + (27/2)M max{0, n - m - 1}` from the union `𝒵` of the
treated components, `‖k₁(y)^{±1} - 1‖ ≤ (1/16) θ^a_m 2^{-(n-m)}`, if `27δ'M ≥ 4` and
`eq:anchor-reaction-room` holds,

  `128 K_a K_𝒵 e^{½δ'd_L} e^{-¼δ'(R_nM - 1)} ≤ c_a c ρ_{0,n}`.

The other hypotheses are those of the first statement (`anchorBound_of_anchorMove`), with the growth
of the radii as in `lem:factor-field`(i), `ρ_{0,j} ≤ (1 + β₀)(j - i)^{1/2}ρ_{0,i}` for `i < j`.  Of
the number `β₀` we use `(1 + β₀)² ≤ 2`. -/
theorem anchorBound_of_anchorMove_of_room {δ' K𝒵 Ka ca c chat β₀ : ℝ} {ρ : ℕ → ℝ}
    {𝔄 : Form1 N C.size} {m : ℕ} {y : Site C.size} {k : (Matrix (Fin N) (Fin N) ℂ)ˣ}
    (hδ : 0 < ν.rate) (hK : 0 ≤ K𝒵) (hKa : 0 < Ka) (hca : 0 < ca) (hc : 0 ≤ c) (hchat : 0 < chat)
    (hcaK : ca ≤ 2 ^ 10 * C.L ^ 2 * chat * Ka)
    (hlog : 8 * Real.log C.L ≤ 27 * ν.rate * C.L ^ C.eM) (hρ : ∀ i, 0 ≤ ρ i)
    (hmono : ∀ i j, i ≤ j → j ≤ n → ρ i ≤ ρ j) (hβ₀ : (1 + β₀) ^ 2 ≤ 2)
    (hgrow : ∀ i j, i < j → j ≤ n → ρ j ≤ (1 + β₀) * √((j - i : ℕ) : ℝ) * ρ i) (hmn : m < n)
    (hlayer : ∀ z, (dinf y z : ℝ) ≤ anchorDistance C.L ν.rate chat Ka ca * C.L ^ m →
      (h𝒳.chainNewSeq hL).toDomSeq.sc z = m)
    (hyZ : y ∉ ℓ.treatedRegion 𝒳)
    (h𝔄 : h𝒳.IsAnchorMove hL 𝔫 Y₃ Z 𝔄 m y (anchorDistance C.L ν.rate chat Ka ca)
      (anchorMoveConst Ka * (ca * (c * ρ m)) * 4⁻¹ ^ (n - m)) (chat * c) ρ)
    (hfar : ∀ x t, (∀ v ∈ ℓ.treatedRegion 𝒳, t ≤ (h𝒳.chainNewSeq hL).siteDist x v) →
      chainSource h𝒳 hL 𝔫 ν Y₁ Y₂ Y₃ Z χ₁ χ₂ χ₃ J₁ J₂ J₃ x ≤
        h𝒳.moveSource hL 𝔫 ν Y₃ Z 𝔄 x + K𝒵 * Real.exp (-(δ' / 2 * t)))
    (hk : AnchorBound k (Ka * h𝒳.nearChainSource hL 𝔫 ν Y₁ Y₂ Y₃ Z χ₁ χ₂ χ₃ J₁ J₂ J₃ y))
    (hdist : ∀ v ∈ ℓ.treatedRegion 𝒳, 1 / 2 * ((C.R n : ℝ) * C.M - 1) +
      27 / 2 * C.M * (n - m - 1 : ℕ) ≤ (h𝒳.chainNewSeq hL).siteDist y v)
    (hM : 4 ≤ 27 * δ' * C.M)
    (hroom : 128 * Ka * K𝒵 * Real.exp (δ' / 2 * blockDistConst C.L) *
      Real.exp (-(δ' / 4 * ((C.R n : ℝ) * C.M - 1))) ≤ ca * (c * ρ n)) :
    AnchorBound k (1 / 16 * (ca * (c * ρ m)) * 2⁻¹ ^ (n - m)) := by
  obtain ⟨s, hs⟩ : ∃ s, n - m = s + 1 := ⟨n - m - 1, by omega⟩
  have hs' : n - m - 1 = s := by omega
  have h := anchorBound_of_anchorMove hδ hK hKa hca hc hchat hcaK hlog hρ hmono
    (fun i j hij hj ↦ radius_le_of_sqrt (hρ i) hβ₀ hij (hgrow i j hij hj)) hlayer hyZ h𝔄 hfar hk
        hdist
  rw [hs', hs] at h
  rw [hs]
  have hρm := hρ m
  have hβ : 1 + β₀ ≤ √2 := Real.le_sqrt_of_sq_le hβ₀
  -- the growth of the radius against the decay in the distance
  have h₁ : Real.exp (-s) * ρ n ≤ 2 * 2⁻¹ ^ s * ρ m := by
    have h₂ : ρ n ≤ √(2 * (s + 1)) * ρ m := by
      refine (hgrow m n hmn le_rfl).trans (mul_le_mul_of_nonneg_right ?_ hρm)
      rw [hs, Real.sqrt_mul (by norm_num), Nat.cast_add, Nat.cast_one]
      exact mul_le_mul_of_nonneg_right hβ (Real.sqrt_nonneg _)
    calc _ ≤ Real.exp (-s) * (√(2 * (s + 1)) * ρ m) := by gcongr
      _ = Real.exp (-s) * √(2 * (s + 1)) * ρ m := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (exp_neg_mul_sqrt_le s) hρm
  have h₂ : Real.exp (-(δ' / 2 * (1 / 2 * ((C.R n : ℝ) * C.M - 1) + 27 / 2 * C.M * s))) ≤
      Real.exp (-(δ' / 4 * ((C.R n : ℝ) * C.M - 1))) * Real.exp (-s) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have := mul_le_mul_of_nonneg_right hM (Nat.cast_nonneg (α := ℝ) s)
    linarith
  have h₃ : Ka * K𝒵 * Real.exp (δ' / 2 * blockDistConst C.L) *
      Real.exp (-(δ' / 2 * (1 / 2 * ((C.R n : ℝ) * C.M - 1) + 27 / 2 * C.M * s))) ≤
        1 / 32 * (ca * (c * ρ m)) * 2⁻¹ ^ (s + 1) := by
    calc _ ≤ Ka * K𝒵 * Real.exp (δ' / 2 * blockDistConst C.L) *
          (Real.exp (-(δ' / 4 * ((C.R n : ℝ) * C.M - 1))) * Real.exp (-s)) := by gcongr
      _ = 1 / 128 * (128 * Ka * K𝒵 * Real.exp (δ' / 2 * blockDistConst C.L) *
          Real.exp (-(δ' / 4 * ((C.R n : ℝ) * C.M - 1)))) * Real.exp (-s) := by ring
      _ ≤ 1 / 128 * (ca * (c * ρ n)) * Real.exp (-s) := by gcongr
      _ = 1 / 128 * (ca * c) * (Real.exp (-s) * ρ n) := by ring
      _ ≤ 1 / 128 * (ca * c) * (2 * 2⁻¹ ^ s * ρ m) := by gcongr
      _ = _ := by rw [pow_succ]; ring
  exact ⟨h.1.trans (by linarith), h.2.trans (by linarith)⟩

end Label.AreSmallOld

/-- **`eq:anchor-reaction-room` holds for `γ` small** (Core, the proof of `lem:anchor-reaction`), at
every order of every admissible system with the scale factor `L` and for every block size `M`, for a
radius `ρ_{0,n} = A ĝ_n (log ĝ_n⁻²)^p`: `R_n ≥ (log ĝ_n⁻²)^r` with `r ≥ 2`. -/
theorem AdmissibleConstants.eventually_anchorReactionRoom (a : AdmissibleConstants) (L : ℕ)
    {δ' Ka K𝒵 ca c A : ℝ} (p : ℝ) (hδ' : 0 < δ') (hca : 0 < ca) (hc : 0 < c) (hA : 0 < A) :
    ∀ᶠ γ in 𝓝[>] (0 : ℝ), ∀ ⦃S : ParameterSystem⦄ ⦃ĝ : ℕ → ℝ⦄, S.IsAdmissible a ĝ → S.L = L →
      ĝ S.k ≤ γ → ∀ n ≤ S.k,
        128 * Ka * K𝒵 * Real.exp (δ' / 2 * blockDistConst S.L) *
          Real.exp (-(δ' / 4 * ((S.R n : ℝ) * S.M - 1))) ≤
            ca * (c * couplingThreshold A p (ĝ n)) := by
  filter_upwards [a.eventually_forall_ref (eventually_mul_exp_le_couplingThreshold
    (128 * Ka * K𝒵 * Real.exp (δ' / 2 * blockDistConst L) * Real.exp (δ' / 4)) p
      (by positivity : 0 < ca * c * A) (by positivity : 0 < δ' / 4)
        (one_lt_two.trans_le a.two_le_r))] with γ h S ĝ hS hL hg n hn
  have hM : (1 : ℝ) ≤ S.M := by exact_mod_cast (pow_pos S.L_pos _ : 0 < S.M)
  have h₁ := h hS hg n hn ((S.R n : ℝ) * S.M)
    ((hS.log_rpow_le_R hn).trans (le_mul_of_one_le_right (Nat.cast_nonneg _) hM))
  rw [← mul_assoc ca, mul_couplingThreshold, hL]
  refine le_of_eq_of_le ?_ h₁
  rw [mul_assoc _ (Real.exp (δ' / 4)), ← Real.exp_add]
  congr 2
  ring

end CoreLean.WilsonLoop

end
