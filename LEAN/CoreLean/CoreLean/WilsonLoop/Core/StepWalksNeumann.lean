import CoreLean.WilsonLoop.Core.StepWalksLargeResolvent

/-!
# The Neumann series of the resolvents of a step for large `x` — `lem:logarithm-walks`, "Large `x`"

The Core (`Continuum Limit Drafts/BALABAN_CORE.tex`), the proofs of `lem:square-root-walks` and
`lem:logarithm-walks`, "Large `x`": with the family `(Γ_ι)` of `Γ^0 = Γ_S(𝐔, 0)` with the
constants `(C_U, 0, δ_U)` and the family `(Γ'_κ)` of `Γ^J = Γ_S(𝐔, 𝐉) - Γ^0` with the constants
`(B_J, 0, δ_I)`, for `x ≥ γ_r ≥ 1`,

* the products of the terms `-x^{-1}Γ_ι` along the chains of linked indices, multiplied by `x^{-1}`,
  form a family `𝒜(x)` with the constants `(2x^{-2}C_U, 0, δ_U/2)`, an expansion of
  `x^{-1}((I + x^{-1}Γ^0)^{-1} - I) = (x + Γ^0)^{-1} - x^{-1}1_S`;
* with the family of the identity multiplied by `x^{-1}` it is a family `ℱ^0(x)` of
  `(x + Γ^0)^{-1}` with the constants `(x^{-1}(1 + 2C_U), 0, δ_U/2)`;
* the products of the terms `-Γ'_κ` with those of `ℱ^0(x)` form a family with the constants
  `(x^{-1}θ_J, 0, δ_I/2)`, `θ_J = c₁(¼, δ_I)N''B_J(1 + 2C_U)`, an expansion of
  `-Γ^J(x + Γ^0)^{-1}`, and their products along the chains a family `𝒲(x)` of
  `(I + Γ^J(x + Γ^0)^{-1})^{-1} - I` with the constants `(2x^{-1}θ_J, 0, δ_I/4)`;
* the products of the terms of `ℱ^0(x)` and `𝒲(x)` form a family `ℬ(x)`, and `𝒜(x) ∪ ℬ(x)` is a
  family of `(x + Γ_S(𝐔, 𝐉))^{-1} - x^{-1}1_S` with the constants `(x^{-2}C'_{log}, 0, δ_I/8)`,
  `C'_{log} = 2C_U + 2(1 + 2C_U)c₁(¼, ¼δ_I)N''θ_J`.

## Main definitions

* `shiftedZeroFamily`, `resolventZeroFamily`, `shiftedNeumannFamily`: the families `𝒜(x)`,
  `ℱ^0(x)` and `𝒜(x) ∪ ℬ(x)`, depending on the parameter `x`, with index sets and walks which do
  not depend on `x`.

## Main statements

* `IsDataFamilyOn.smul`, `IsDataFamilyOn.comp`, `IsDataFamilyOn.chains`: the multiples, the
  products (`lem:walk-expansion-product`(i)) and the products along chains
  (`lem:walk-expansion-product`(ii)) of families on the data on `S`.
* `isShiftedResolventWalksOn_shiftedNeumannFamily`: `𝒜(x) ∪ ℬ(x)` is a family of the resolvents
  less `x^{-1}1_S` on `[γ_r, ∞)` (`IsShiftedResolventWalksOn`).

## References

* Core, `lem:walk-expansion-product`, `lem:unit-form-walks`(i), `lem:unit-second-entry`(ii),
  `lem:square-root-walks`, `lem:logarithm-walks`.
-/

open scoped Matrix.Norms.L2Operator
open Set

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal WalkFamilies RetainedUnit
  MultiscaleAverages ContinuousLinearMap

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) {S : SeqDom} {n mw : ℕ}
  {hmw : mw ≤ S.mM} {hC : RetainedBaseCells (oldSeq S n) mw}
  {hM : 12 ≤ (retainedBaseReblock (oldSeq S n) mw hmw hC).L ^
    (retainedBaseReblock (oldSeq S n) mw hmw hC).mM}
  {hR : 12 * (retainedBaseReblock (oldSeq S n) mw hmw hC).L ≤
    (retainedBaseReblock (oldSeq S n) mw hmw hC).R}
  {hD : GridDirichlet (retainedBaseReblock (oldSeq S n) mw hmw hC) hM hR Set.univ} {RW : ℕ}
  {Sb : Set (Fin 4 × Site (nn (hS S) S.mT S.k n))}
  {𝔔 : DomFamily (S := retainedBaseReblock (oldSeq S n) mw hmw hC) (hM := hM) (hR := hR)
    (N := N)} {aw rM : ℝ}

local notation "𝕋" => retainedBaseReblock (oldSeq S n) mw hmw hC

/-- The data on the bonds of the step. -/
local notation "𝔻" => LBond (oldSeq S n) → Matrix (Fin N) (Fin N) ℂ

/-- **`r₁(α, δ)` decreases in `αδ`.** -/
theorem _root_.CoreLean.Summation.ContSeq.r1_le_r1 {p : ℝ} (C : Summation.ContSeq p)
    {α δ α' δ' : ℝ} (h₀ : 0 < α * δ) (h : α * δ ≤ α' * δ') : C.r1 α' δ' ≤ C.r1 α δ := by
  unfold Summation.ContSeq.r1
  have hL : (1 : ℝ) ≤ C.L := by have := C.three_le_L; exact_mod_cast (by omega : 1 ≤ C.L)
  have := Real.log_nonneg hL
  exact max_le_max le_rfl (div_le_div_of_nonneg_left (by positivity) h₀ h)

/-! ### Multiples, products and products along chains of families on the data on `S` -/

section Operations

variable {F F' : DataFamily hD RW N}

/-- **A multiple of a family on the data on `S` is one**, with the constants `(|w|B, 0, δ)`. -/
theorem IsDataFamilyOn.smul {B δ : ℝ} (h : IsDataFamilyOn hG Sb 𝔔 B δ F) (w : ℂ) :
    IsDataFamilyOn hG Sb 𝔔 (‖w‖ * B) δ (F.smul w) where
  isFamily := h.isFamily.smul (dataKind_isBlockSeminorm _).toIsBlockNorm dataKind_isLinearAction w
  mapsToOn := h.mapsToOn.smul w
  isCompressedBy := h.isCompressedBy.smul w

/-- **`lem:walk-expansion-product`(i) for families on the data on `S`**: the products of the terms
of two families with the constants `(B, 0, δ)`, `(B', 0, δ)` for the linked pairs of indices form
one with the constants `(c₁(¼, δ)N''BB', 0, δ/2)`, if `M ≥ r₁(¼, δ)` and the walks are
separated. -/
theorem IsDataFamilyOn.comp (hsep : 27 * ((20 + 2 * RW) * (𝕋).L) ≤ (𝕋).R) {B B' δ : ℝ}
    (h : IsDataFamilyOn hG Sb 𝔔 B δ F) (h' : IsDataFamilyOn hG Sb 𝔔 B' δ F') (hδ : 0 < δ)
    (hr1 : ((𝕋).toContSeq).r1 (1 / 4) δ ≤ (((𝕋).R * (𝕋).L ^ (𝕋).mM : ℕ) : ℝ)) :
    IsDataFamilyOn hG Sb 𝔔 (((𝕋).toContSeq).c1 (1 / 4) δ * countN2 (𝕋).L RW * B * B') (δ / 2)
      (F.comp (((𝕋).toContSeq).c1 (1 / 4) δ) F') where
  isFamily := by
    have := h.isFamily.comp hsep h'.isFamily (dataKind_isBlockSeminorm _).toIsBlockNorm
      (dataKind_isBlockSeminorm _).toIsBlockNorm hδ hr1 (by
        simp only [Int.cast_zero, abs_zero, mul_zero, zero_mul, Nat.cast_mul, Nat.cast_pow]
        positivity)
    simpa only [Int.natAbs_zero, pow_zero, mul_one, add_zero] using this
  mapsToOn := h.mapsToOn.comp h'.mapsToOn
  isCompressedBy := h.isCompressedBy.comp h'.isCompressedBy

/-- **`lem:walk-expansion-product`(ii) for families on the data on `S`**: the products of the
terms of a family with the constants `(θ, 0, δ)` along the chains of linked indices form one with
the constants `(2θ, 0, δ/2)`, if `c₁(½, δ/2)N''θ ≤ ½`, `M ≥ r₁(½, δ/2)` and the walks are
separated. -/
theorem IsDataFamilyOn.chains (hsep : 27 * ((20 + 2 * RW) * (𝕋).L) ≤ (𝕋).R) {θ δ : ℝ}
    (h : IsDataFamilyOn hG Sb 𝔔 θ δ F) (hδ : 0 < δ)
    (hr1 : ((𝕋).toContSeq).r1 (1 / 2) (δ / 2) ≤ (((𝕋).R * (𝕋).L ^ (𝕋).mM : ℕ) : ℝ))
    (hsmall : ((𝕋).toContSeq).c1 (1 / 2) (δ / 2) * countN2 (𝕋).L RW * θ ≤ 1 / 2) :
    IsDataFamilyOn hG Sb 𝔔 (2 * θ) (δ / 2) (F.chains (((𝕋).toContSeq).c1 (1 / 2) (δ / 2))) where
  isFamily := h.isFamily.chains (dataKind_isBlockSeminorm _).toIsBlockNorm hδ hr1 hsep hsmall
  mapsToOn := h.mapsToOn.chains
  isCompressedBy := h.isCompressedBy.chains

end Operations

/-! ### The families of the Neumann series -/

section Families

variable (F₀ F₁ : DataFamily hD RW N)

/-- **The family `𝒜(x)`** (Core, the proof of `lem:logarithm-walks`, "Large `x`"): the products
of the terms `-x^{-1}Γ_ι` of a family `F₀` along the chains of linked indices, with the numbers
`c^{n-1}`, multiplied by `x^{-1}`; for the family of `Γ^0` and `c = c₁(½, ½δ_U)`, an expansion of
`x^{-1}((I + x^{-1}Γ^0)^{-1} - I)` (`shiftedZeroFamily_spec`). -/
def shiftedZeroFamily (c : ℝ) : DataParamFamily hD RW N :=
  (((ParamWalkTermFamily.const F₀).smul fun x : ℝ ↦ -(x : ℂ)⁻¹).chains c).smul fun x : ℝ ↦ (x : ℂ)⁻¹

/-- **The family `ℱ^0(x)` of `(x + Γ^0)^{-1}`** (Core, the proof of `lem:square-root-walks`,
"Large `x`"): the union of the family of the identity multiplied by `x^{-1}` and `𝒜(x)`. -/
def resolventZeroFamily (Sb : Set (Fin 4 × Site (nn (hS S) S.mT S.k n))) (c : ℝ) :
    DataParamFamily hD RW N :=
  ((ParamWalkTermFamily.const (unitStepFamily hD RW Sb)).smul fun x : ℝ ↦ (x : ℂ)⁻¹).union
    (shiftedZeroFamily F₀ c)

/-- **The family `𝒜(x) ∪ ℬ(x)` of `(x + Γ_S(𝐔, 𝐉))^{-1} - x^{-1}1_S`** (Core, the proof of
`lem:logarithm-walks`, "Large `x`"): `ℬ(x)` is the family of the products of the terms of `ℱ^0(x)`
and of the products along the chains of the products of the terms `-Γ'_κ` of `F₁` and of
`ℱ^0(x)`, with the numbers `c₀, …, c₃` of the four applications of
`lem:walk-expansion-product`. -/
def shiftedNeumannFamily (Sb : Set (Fin 4 × Site (nn (hS S) S.mT S.k n))) (c₀ c₁ c₂ c₃ : ℝ) :
    DataParamFamily hD RW N :=
  (shiftedZeroFamily F₀ c₀).union ((resolventZeroFamily F₀ Sb c₀).comp c₃
    ((((ParamWalkTermFamily.const F₁).smul fun _ : ℝ ↦ (-1 : ℂ)).comp c₁
      (resolventZeroFamily F₀ Sb c₀)).chains c₂))

end Families

/-! ### The family `𝒜(x)` -/

/-- **The family `𝒜(x)`** (Core, the proof of `lem:logarithm-walks`, "Large `x`"): for `x > 0`
with `c₁(½, ½δ_U)N''x^{-1}C_U ≤ ½`, a family on the data on `S` with the constants
`(2x^{-2}C_U, 0, δ_U/2)`, which at every quadruple admissible on the torus at which `F₀` is an
expansion of `K₀` is an expansion of `x^{-1}((I + x^{-1}K₀)^{-1} - I)`, the inverse existing. -/
theorem shiftedZeroFamily_spec (hsep : 27 * ((20 + 2 * RW) * (𝕋).L) ≤ (𝕋).R) {CU δU x : ℝ}
    (hx : 0 < x) {F₀ : DataFamily hD RW N} (hF₀ : IsDataFamilyOn hG Sb 𝔔 CU δU F₀)
    (hδU : 0 < δU) (hr1 : ((𝕋).toContSeq).r1 (1 / 2) (δU / 2) ≤ (((𝕋).R * (𝕋).L ^ (𝕋).mM : ℕ) : ℝ))
    (hsmall : ((𝕋).toContSeq).c1 (1 / 2) (δU / 2) * countN2 (𝕋).L RW * (x⁻¹ * CU) ≤ 1 / 2) :
    IsDataFamilyOn hG Sb 𝔔 (x⁻¹ * (2 * (x⁻¹ * CU))) (δU / 2)
      ((shiftedZeroFamily F₀ (((𝕋).toContSeq).c1 (1 / 2) (δU / 2))).eval x) ∧
    ∀ Φ, WalkFamilies.Admissible hD RW 𝔔 Set.univ Φ → ∀ K₀, F₀.IsExpansion Φ K₀ →
      ∃ J, (1 + (x : ℂ)⁻¹ • K₀) * J = 1 ∧ J * (1 + (x : ℂ)⁻¹ • K₀) = 1 ∧
        ((shiftedZeroFamily F₀ (((𝕋).toContSeq).c1 (1 / 2) (δU / 2))).eval x).IsExpansion Φ
          ((x : ℂ)⁻¹ • (J - 1)) := by
  have hn : ‖(x : ℂ)⁻¹‖ = x⁻¹ := by rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg hx.le]
  have h₁ := hF₀.smul hG (-(x : ℂ)⁻¹)
  rw [norm_neg, hn] at h₁
  have h₂ := (h₁.chains hG hsep hδU hr1 hsmall).smul hG (x : ℂ)⁻¹
  rw [hn] at h₂
  refine ⟨h₂, fun Φ hΦ K₀ hK₀ ↦ ?_⟩
  obtain ⟨J, hJ, hJ', hexp⟩ := WalkTermFamily.IsExpansion.chains h₁.isFamily
    (dataKind_isBlockSeminorm _).toIsBlockNorm hδU hr1 hsep hsmall hΦ (hK₀.smul (-(x : ℂ)⁻¹))
    (((𝕋).toContSeq).c1 (1 / 2) (δU / 2))
  have hK : 1 + (x : ℂ)⁻¹ • K₀ = ContinuousLinearMap.id ℂ _ - (-(x : ℂ)⁻¹) • K₀ := by
    rw [neg_smul, sub_neg_eq_add]
    rfl
  exact ⟨J, hK ▸ hJ, hK ▸ hJ', hexp.smul (x : ℂ)⁻¹⟩

/-! ### The family of the resolvents less `x^{-1}` -/

/-- **The family of the resolvents less `x^{-1}1_S` for large `x`** (Core, the proof of
`lem:logarithm-walks`, "Large `x`"; with the family of the identity multiplied by `x^{-1}`, that
of `lem:square-root-walks`, `IsShiftedResolventWalksOn.unshift`): let `F₀` be a family on the
data on `S` with the constants `(C_U, 0, δ_U)` and `F₁` one with the constants `(B_J, 0, δ_I)`,
`δ_I ≤ δ_U/4`, whose terms depend on the second entry only and which at the quadruples as in
`thm:walks` are expansions of `Γ^0 = Γ_S(𝐔, 0)` and `Γ^J = Γ_S(𝐔, 𝐉) - Γ^0`.  If
`2c₁(½, ½δ_U)N''C_U ≤ γ_r`, `γ_r ≥ 1`, `θ ≥ c₁(¼, δ_I)N''B_J(1 + 2C_U)` with
`c₁(½, ¼δ_I)N''θ ≤ ½`, and `M ≥ r₁(¼, ¼δ_I)`, then `𝒜(x) ∪ ℬ(x)` is a family of the resolvents
less `x^{-1}1_S` on `[γ_r, ∞)` with the constants `(x^{-2}C'_{log}, 0, δ_I/8)`,
`C'_{log} = 2C_U + 2(1 + 2C_U)c₁(¼, ¼δ_I)N''θ`. -/
theorem isShiftedResolventWalksOn_shiftedNeumannFamily
    (hsep : 27 * ((20 + 2 * RW) * (𝕋).L) ≤ (𝕋).R) {CU δU B₁ δI γr θ : ℝ}
    {F₀ F₁ : DataFamily hD RW N} (hF₀ : IsDataFamilyOn hG Sb 𝔔 CU δU F₀)
    (hF₀p : F₀.IsPairFunction 𝔔)
    (hexp₀ : ∀ Φ, IsWalkQuad G hD RW 𝔔 aw Φ → ∀ σ, IsStepCoord S n rM Φ.U σ →
      F₀.IsExpansion Φ (GammaS hG S n Set.univ Φ.U 0 σ Sb))
    (hF₁ : IsDataFamilyOn hG Sb 𝔔 B₁ δI F₁) (hF₁p : F₁.IsPairFunction 𝔔)
    (hexp₁ : ∀ Φ, IsWalkQuad G hD RW 𝔔 aw Φ → ∀ σ, IsStepCoord S n rM Φ.U σ →
      F₁.IsExpansion Φ
        (GammaS hG S n Set.univ Φ.U Φ.J σ Sb - GammaS hG S n Set.univ Φ.U 0 σ Sb))
    (hδI : 0 < δI) (hδIU : δI ≤ δU / 4) (hγr : 1 ≤ γr)
    (hr1 : ((𝕋).toContSeq).r1 (1 / 4) (δI / 4) ≤ (((𝕋).R * (𝕋).L ^ (𝕋).mM : ℕ) : ℝ))
    (hsmall₀ : 2 * ((𝕋).toContSeq).c1 (1 / 2) (δU / 2) * countN2 (𝕋).L RW * CU ≤ γr)
    (hθ : ((𝕋).toContSeq).c1 (1 / 4) δI * countN2 (𝕋).L RW * B₁ * (1 + 2 * CU) ≤ θ)
    (hsmall₁ : ((𝕋).toContSeq).c1 (1 / 2) (δI / 4) * countN2 (𝕋).L RW * θ ≤ 1 / 2) :
    IsShiftedResolventWalksOn hG Sb 𝔔 aw rM (Ici γr) (fun x ↦ (x : ℂ)⁻¹)
      (fun x ↦ (2 * CU + 2 * (1 + 2 * CU) * ((𝕋).toContSeq).c1 (1 / 4) (δI / 4) *
        countN2 (𝕋).L RW * θ) * (x ^ 2)⁻¹) (δI / 8)
      (shiftedNeumannFamily F₀ F₁ Sb (((𝕋).toContSeq).c1 (1 / 2) (δU / 2))
        (((𝕋).toContSeq).c1 (1 / 4) δI) (((𝕋).toContSeq).c1 (1 / 2) (δI / 4))
        (((𝕋).toContSeq).c1 (1 / 4) (δI / 4))) := by
  set C := (𝕋).toContSeq
  set N'' := countN2 (𝕋).L RW
  set R := restrS (N := N) S n Sb
  have hδU : 0 < δU := by linarith
  have hCU : 0 ≤ CU := hF₀.isFamily.majorant_nonneg
  have hB₁ : 0 ≤ B₁ := hF₁.isFamily.majorant_nonneg
  have hN : 0 ≤ N'' := by unfold N'' countN2; positivity
  have hc1 : ∀ α δ, 0 < α → 0 < δ → 0 ≤ C.c1 α δ := fun α δ hα hδ ↦ by
    unfold Summation.ContSeq.c1; positivity
  have hθ0 : 0 ≤ θ := le_trans (by have := hc1 (1 / 4) δI (by norm_num) hδI; positivity) hθ
  have hr : ∀ α δ, (1 / 4) * (δI / 4) ≤ α * δ → C.r1 α δ ≤ (((𝕋).R * (𝕋).L ^ (𝕋).mM : ℕ) : ℝ) :=
    fun α δ h ↦ (C.r1_le_r1 (by positivity) h).trans hr1
  have hr1U : C.r1 (1 / 2) (δU / 2) ≤ _ := hr _ _ (by linarith)
  have hr1I : C.r1 (1 / 4) δI ≤ _ := hr _ _ (by linarith)
  have hr1W : C.r1 (1 / 2) (δI / 2 / 2) ≤ _ := hr _ _ (by linarith)
  have e4 : δI / 2 / 2 = δI / 4 := by ring
  have e8 : δI / 4 / 2 = δI / 8 := by ring
  have hκ := (dataKind_isBlockSeminorm (N := N) (𝕋)).toIsBlockNorm
  -- the families at `x`
  have H : ∀ x ∈ Ici γr, IsDataFamilyOn hG Sb 𝔔 (x⁻¹ * (1 + 2 * CU)) δI
      ((resolventZeroFamily F₀ Sb (C.c1 (1 / 2) (δU / 2))).eval x) ∧
      IsDataFamilyOn hG Sb 𝔔 (x⁻¹ * θ) (δI / 2)
        ((F₁.smul (-1)).comp (C.c1 (1 / 4) δI)
          ((resolventZeroFamily F₀ Sb (C.c1 (1 / 2) (δU / 2))).eval x)) ∧
      IsDataFamilyOn hG Sb 𝔔
        ((2 * CU + 2 * (1 + 2 * CU) * C.c1 (1 / 4) (δI / 4) * N'' * θ) * (x ^ 2)⁻¹) (δI / 8)
        ((shiftedNeumannFamily F₀ F₁ Sb (C.c1 (1 / 2) (δU / 2)) (C.c1 (1 / 4) δI)
          (C.c1 (1 / 2) (δI / 4)) (C.c1 (1 / 4) (δI / 4))).eval x) ∧
      (∀ Φ, WalkFamilies.Admissible hD RW 𝔔 Set.univ Φ → ∀ K₀, F₀.IsExpansion Φ K₀ →
        ∃ J, (1 + (x : ℂ)⁻¹ • K₀) * J = 1 ∧ J * (1 + (x : ℂ)⁻¹ • K₀) = 1 ∧
          ((shiftedZeroFamily F₀ (C.c1 (1 / 2) (δU / 2))).eval x).IsExpansion Φ
            ((x : ℂ)⁻¹ • (J - 1))) ∧
      C.c1 (1 / 2) (δI / 2 / 2) * N'' * (x⁻¹ * θ) ≤ 1 / 2 := by
    intro x hx
    have hx1 : 1 ≤ x := hγr.trans hx
    have hx0 : 0 < x := by linarith
    have hxi : x⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hx1
    have hxi0 : 0 ≤ x⁻¹ := inv_nonneg.2 hx0.le
    have hn : ‖(x : ℂ)⁻¹‖ = x⁻¹ := by
      rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg hx0.le]
    have hsmallx : C.c1 (1 / 2) (δU / 2) * N'' * (x⁻¹ * CU) ≤ 1 / 2 := by
      have h := hc1 (1 / 2) (δU / 2) (by norm_num) (by positivity)
      have : C.c1 (1 / 2) (δU / 2) * N'' * CU * x⁻¹ ≤ C.c1 (1 / 2) (δU / 2) * N'' * CU * γr⁻¹ :=
        mul_le_mul_of_nonneg_left (inv_anti₀ (by linarith) hx) (by positivity)
      have hγ : C.c1 (1 / 2) (δU / 2) * N'' * CU * γr⁻¹ ≤ 1 / 2 := by
        rw [← div_eq_mul_inv, div_le_iff₀ (by linarith)]
        linarith
      linarith
    obtain ⟨hA, hAexp⟩ := shiftedZeroFamily_spec hG hsep hx0 hF₀ hδU hr1U hsmallx
    have hF0 : IsDataFamilyOn hG Sb 𝔔 (x⁻¹ * (1 + 2 * CU)) δI
        ((resolventZeroFamily F₀ Sb (C.c1 (1 / 2) (δU / 2))).eval x) := by
      have h := (isDataFamilyOn_unitStepFamily_smul hG (𝔔 := 𝔔) (hD := hD) (RW := RW) (Sb := Sb)
        (x : ℂ)⁻¹ (by positivity : (0 : ℝ) ≤ δU / 2)).union hG hA
      rw [hn] at h
      refine (h.mono_rate hG (by linarith)).mono_const hG ?_
      have : x⁻¹ * CU ≤ CU := mul_le_of_le_one_left hCU hxi
      nlinarith
    have hP : IsDataFamilyOn hG Sb 𝔔 (x⁻¹ * θ) (δI / 2)
        ((F₁.smul (-1)).comp (C.c1 (1 / 4) δI)
          ((resolventZeroFamily F₀ Sb (C.c1 (1 / 2) (δU / 2))).eval x)) := by
      refine ((hF₁.smul hG (-1)).comp hG hsep hF0 hδI hr1I).mono_const hG ?_
      rw [norm_neg, norm_one, one_mul]
      calc C.c1 (1 / 4) δI * N'' * B₁ * (x⁻¹ * (1 + 2 * CU))
          = x⁻¹ * (C.c1 (1 / 4) δI * N'' * B₁ * (1 + 2 * CU)) := by ring
        _ ≤ x⁻¹ * θ := mul_le_mul_of_nonneg_left hθ hxi0
    have hsmallW : C.c1 (1 / 2) (δI / 2 / 2) * N'' * (x⁻¹ * θ) ≤ 1 / 2 := by
      rw [e4]
      have h := hc1 (1 / 2) (δI / 4) (by norm_num) (by positivity)
      calc C.c1 (1 / 2) (δI / 4) * N'' * (x⁻¹ * θ) = x⁻¹ * (C.c1 (1 / 2) (δI / 4) * N'' * θ) := by
            ring
        _ ≤ 1 * (1 / 2) := mul_le_mul hxi hsmall₁ (by positivity) zero_le_one
        _ = 1 / 2 := one_mul _
    have hW := hP.chains hG hsep (by positivity) hr1W hsmallW
    rw [e4] at hW
    have hB := (hF0.mono_rate hG (by linarith : δI / 4 ≤ δI)).comp hG hsep hW (by positivity)
      hr1
    rw [e8] at hB
    refine ⟨hF0, hP, ?_, hAexp, hsmallW⟩
    refine ((hA.mono_rate hG (by linarith)).union hG hB).mono_const hG (le_of_eq ?_)
    ring
  have hinv : ContinuousOn (fun x : ℝ ↦ (x : ℂ)⁻¹) (Ici γr) :=
    Complex.continuous_ofReal.continuousOn.inv₀ fun x hx ↦
      Complex.ofReal_ne_zero.2 (by have : γr ≤ x := hx; linarith)
  refine
    { isDataFamilyOn := fun x hx ↦ (H x hx).2.2.1
      isPairFunction := fun x _ ↦ ?_
      continuousOn := ?_
      isExpansion := fun x hx Φ hΦ σ hσ ↦ ?_ }
  · -- the terms depend on the second entry only
    have hF0p : ((resolventZeroFamily F₀ Sb (C.c1 (1 / 2) (δU / 2))).eval x).IsPairFunction 𝔔 :=
      (isPairFunction_unitStepFamily_smul _).union ((hF₀p.smul _).chains.smul _)
    exact ((hF₀p.smul _).chains.smul _).union (hF0p.comp ((hF₁p.smul _).comp hF0p).chains)
  · -- the terms are continuous in `x`
    have hA : ∀ ι Φ, ContinuousOn
        (fun x ↦ (shiftedZeroFamily F₀ (C.c1 (1 / 2) (δU / 2))).term x ι Φ) (Ici γr) := by
      unfold shiftedZeroFamily
      exact ParamWalkTermFamily.continuousOn_smul_term (w := fun x : ℝ ↦ (x : ℂ)⁻¹) hinv
        (ParamWalkTermFamily.continuousOn_chains_term (c := C.c1 (1 / 2) (δU / 2))
          (F := (ParamWalkTermFamily.const F₀).smul fun x : ℝ ↦ -(x : ℂ)⁻¹)
          (ParamWalkTermFamily.continuousOn_smul_term (F := ParamWalkTermFamily.const F₀)
            (w := fun x : ℝ ↦ -(x : ℂ)⁻¹) hinv.neg fun _ _ ↦ continuousOn_const))
    have hF0 : ∀ ι Φ, ContinuousOn
        (fun x ↦ (resolventZeroFamily F₀ Sb (C.c1 (1 / 2) (δU / 2))).term x ι Φ) (Ici γr) :=
      ParamWalkTermFamily.continuousOn_union_term
        (F := (ParamWalkTermFamily.const (unitStepFamily hD RW Sb)).smul
          fun x : ℝ ↦ (x : ℂ)⁻¹)
        (F' := shiftedZeroFamily F₀ (C.c1 (1 / 2) (δU / 2)))
        (ParamWalkTermFamily.continuousOn_smul_term
          (F := ParamWalkTermFamily.const (unitStepFamily hD RW Sb)) hinv
          fun _ _ ↦ continuousOn_const) hA
    have hP := ParamWalkTermFamily.continuousOn_comp_term (c := C.c1 (1 / 4) δI)
      (F := (ParamWalkTermFamily.const F₁).smul fun _ : ℝ ↦ (-1 : ℂ))
      (F' := resolventZeroFamily F₀ Sb (C.c1 (1 / 2) (δU / 2)))
      (ParamWalkTermFamily.continuousOn_smul_term (F := ParamWalkTermFamily.const F₁)
        (w := fun _ : ℝ ↦ (-1 : ℂ)) continuousOn_const fun _ _ ↦ continuousOn_const) hF0
    exact ParamWalkTermFamily.continuousOn_union_term
      (F := shiftedZeroFamily F₀ (C.c1 (1 / 2) (δU / 2))) hA
      (ParamWalkTermFamily.continuousOn_comp_term (c := C.c1 (1 / 4) (δI / 4))
        (F := resolventZeroFamily F₀ Sb (C.c1 (1 / 2) (δU / 2))) hF0
        (ParamWalkTermFamily.continuousOn_chains_term (c := C.c1 (1 / 2) (δI / 4)) hP))
  · -- the expansion
    obtain ⟨hF0, hP, hTot, hAexp, hsmallW⟩ := H x hx
    have hx0 : 0 < x := by have : γr ≤ x := hx; linarith
    have hadm := hΦ.admissible
    have hR : IsIdempotentElem R := restrS_isIdempotentElem S n Sb
    set Γ0 := GammaS hG S n Set.univ Φ.U 0 σ Sb with hΓ0
    set ΓJ := GammaS hG S n Set.univ Φ.U Φ.J σ Sb - Γ0 with hΓJ
    have e0 := hexp₀ Φ hΦ σ hσ
    have e1 := hexp₁ Φ hΦ σ hσ
    have hΓ0l : R * Γ0 = Γ0 := (e0.comp_eq_of_isCompressedBy hF₀.isCompressedBy).1
    have hΓ0r : Γ0 * R = Γ0 := (e0.comp_eq_of_isCompressedBy hF₀.isCompressedBy).2
    have hΓJl : R * ΓJ = ΓJ := (e1.comp_eq_of_isCompressedBy hF₁.isCompressedBy).1
    have hΓJr : ΓJ * R = ΓJ := (e1.comp_eq_of_isCompressedBy hF₁.isCompressedBy).2
    obtain ⟨J₁, hJ₁, hJ₁', hAe⟩ : ∃ J : 𝔻 →L[ℂ] 𝔻, (1 + (x : ℂ)⁻¹ • Γ0) * J = 1 ∧
        J * (1 + (x : ℂ)⁻¹ • Γ0) = 1 ∧
        ((shiftedZeroFamily F₀ (C.c1 (1 / 2) (δU / 2))).eval x).IsExpansion Φ
          ((x : ℂ)⁻¹ • (J - 1) : 𝔻 →L[ℂ] 𝔻) :=
      hAexp Φ hadm Γ0 e0
    -- `(x + Γ^0)^{-1} = x^{-1}1_S + x^{-1}(J₁ - 1)`
    have hxR : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hx0.ne'
    have hΓY : Γ0 * ((x : ℂ)⁻¹ • R) = (x : ℂ)⁻¹ • Γ0 := by
      change Γ0.comp ((x : ℂ)⁻¹ • R) = _
      rw [ContinuousLinearMap.comp_smul]
      exact congrArg _ hΓ0r
    have hJ₁c : (1 + Γ0 * ((x : ℂ)⁻¹ • R)) * J₁ = 1 := by rw [hΓY]; exact hJ₁
    have hJ₁c' : J₁ * (1 + Γ0 * ((x : ℂ)⁻¹ • R)) = 1 := by rw [hΓY]; exact hJ₁'
    have hY := (IsCornerInverse.smul_self hR hxR).add hΓ0l hΓ0r hJ₁c hJ₁c'
    rw [smul_mul_assoc, mul_sub_one_of_mul_eq_one (R := R) (Γ := Γ0) hΓ0l hJ₁c] at hY
    set Y0 : 𝔻 →L[ℂ] 𝔻 := (x : ℂ)⁻¹ • R + (x : ℂ)⁻¹ • (J₁ - 1) with hY0
    have hF0e : ((resolventZeroFamily F₀ Sb (C.c1 (1 / 2) (δU / 2))).eval x).IsExpansion Φ Y0 :=
      ((unitStepFamily_isExpansion (hD := hD) (RW := RW) Φ).smul (x : ℂ)⁻¹).union hAe
    -- `(I + Γ^J Y0)^{-1} - I`
    have hPe := WalkTermFamily.IsExpansion.comp hsep (hF₁.smul hG (-1)).isFamily hF0.isFamily
      hκ hκ hκ hδI hr1I (by
        simp only [Int.cast_zero, abs_zero, mul_zero, zero_mul, Nat.cast_mul, Nat.cast_pow]
        positivity) hadm (e1.smul (-1)) hF0e (C.c1 (1 / 4) δI)
    have hK : 1 + ΓJ * Y0 = ContinuousLinearMap.id ℂ _ - ((-1 : ℂ) • ΓJ).comp Y0 := by
      rw [ContinuousLinearMap.smul_comp, neg_one_smul, sub_neg_eq_add]
      rfl
    obtain ⟨J₂, hJ₂c, hJ₂c', hWe⟩ : ∃ J : 𝔻 →L[ℂ] 𝔻, (1 + ΓJ * Y0) * J = 1 ∧
        J * (1 + ΓJ * Y0) = 1 ∧
        ((((F₁.smul (-1)).comp (C.c1 (1 / 4) δI)
          ((resolventZeroFamily F₀ Sb (C.c1 (1 / 2) (δU / 2))).eval x)).chains
            (C.c1 (1 / 2) (δI / 4))).IsExpansion Φ (J - 1 : 𝔻 →L[ℂ] 𝔻)) := by
      obtain ⟨J, h₁, h₂, h₃⟩ := WalkTermFamily.IsExpansion.chains hP.isFamily hκ
        (by positivity) hr1W hsep hsmallW hadm hPe (C.c1 (1 / 2) (δI / 4))
      exact ⟨J, hK ▸ h₁, hK ▸ h₂, h₃⟩
    have hX := hY.add hΓJl hΓJr hJ₂c hJ₂c'
    rw [add_assoc, hΓJ, add_sub_cancel] at hX
    -- the family `ℬ(x)`
    have hWfam := hP.chains hG hsep (by positivity) hr1W hsmallW
    rw [e4] at hWfam
    have hBe := WalkTermFamily.IsExpansion.comp hsep
      (hF0.mono_rate hG (by linarith : δI / 4 ≤ δI)).isFamily hWfam.isFamily hκ hκ hκ
      (by positivity) hr1 (by
        simp only [Int.cast_zero, abs_zero, mul_zero, zero_mul, Nat.cast_mul, Nat.cast_pow]
        positivity) hadm hF0e hWe (C.c1 (1 / 4) (δI / 4))
    have e : (x : ℂ)⁻¹ • (J₁ - 1) + Y0 * (J₂ - 1) = Y0 + Y0 * (J₂ - 1) - (x : ℂ)⁻¹ • R := by
      rw [hY0]
      abel
    have hBe' : (((resolventZeroFamily F₀ Sb (C.c1 (1 / 2) (δU / 2))).eval x).comp
        (C.c1 (1 / 4) (δI / 4)) ((((F₁.smul (-1)).comp (C.c1 (1 / 4) δI)
          ((resolventZeroFamily F₀ Sb (C.c1 (1 / 2) (δU / 2))).eval x)).chains
            (C.c1 (1 / 2) (δI / 4))))).IsExpansion Φ (Y0 * (J₂ - 1) : 𝔻 →L[ℂ] 𝔻) := hBe
    have hexpX : ((shiftedNeumannFamily F₀ F₁ Sb (C.c1 (1 / 2) (δU / 2)) (C.c1 (1 / 4) δI)
        (C.c1 (1 / 2) (δI / 4)) (C.c1 (1 / 4) (δI / 4))).eval x).IsExpansion Φ
          (Y0 + Y0 * (J₂ - 1) - (x : ℂ)⁻¹ • R : 𝔻 →L[ℂ] 𝔻) :=
      e ▸ hAe.union hBe'
    -- `X` maps the data with values in `𝔤^c` to such data
    have hm1 := hexpX.mapsTo hTot.mapsToOn hadm (isClosed_lieCData hG _)
    have hm2 := (unitStepFamily_isExpansion (hD := hD) (RW := RW) (Sb := Sb) Φ).mapsTo
      (unitDataFamily_mapsToOn hG 𝔔) hadm (isClosed_lieCData hG _)
    refine ⟨Y0 + Y0 * (J₂ - 1), ContinuousLinearMap.IsInverseOn.of_isCornerInverse hX
      fun f hf ↦ ?_, ?_⟩
    · have hXf : (Y0 + Y0 * (J₂ - 1)) f =
          (Y0 + Y0 * (J₂ - 1) - (x : ℂ)⁻¹ • R) f + (x : ℂ)⁻¹ • R f := by
        rw [sub_apply, smul_apply, sub_add_cancel]
      rw [hXf]
      exact (lieCData hG _).add_mem (hm1 hf) ((lieCData hG _).smul_mem _ (hm2 hf))
    · exact hexpX

end CoreLean.WilsonLoop
