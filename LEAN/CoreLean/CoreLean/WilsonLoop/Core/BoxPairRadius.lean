module

public import CoreLean.WilsonLoop.Core.BoxBackgroundFamily
public import CoreLean.WilsonLoop.Core.BoxPairTransform
public import CoreLean.WilsonLoop.Core.ChainFirstFields

/-!
# Changing the radius of a box at a complex pair

## Main statement

`MinimiserConstants.IsFreeDataConstants.exists_boxPair_eq_of_le` compares the
background, the matched field and the matching transformation on two polydiscs.

## Implementation notes

Keep the same outer field and the same smallness threshold for critical extensions.
On the common polydisc the two holomorphic families agree by uniqueness on real
arguments. This lets the estimates use the size of the data even when the centre
was fixed on a larger polydisc.

## References

Core `prop:free-data`(i),(iii), `def:box-pair`(i), `prop:first-configuration`.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open GaugeGroup AverageHolo RelativeAverage

variable {N L : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]
  {r : ℝ} {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput}
  {eMc : ℕ} {c₉ B₈ : ℝ}

/-- In `def:box-pair`(i), changing the radius of the free-data family leaves
the field before gauge fixing unchanged. Only the outer bonds enter its rows.
Use `prop:free-data` at the varied real fields for uniqueness. -/
private theorem boxPairField_eq_of_le (hc : K.IsFreeDataConstants hr hG eMc c₉ B₈)
    {C : CubeSystem} {𝔫 : StageNumbers C G} (h𝔫 : 𝔫.UsesMinimiserConstants K hr hG eMc)
    (hM₂ : eMc ≤ C.eM₂) {n : ℕ} {hn : n ≤ C.k} (hn₁ : 1 ≤ n)
    {Z Λ : Finset (Site C.size)} (hR : C.IsFreeDataRegion n hn Z Λ)
    {V : GField G (C.cellNum n)} {ε ε' : ℝ} (he : 0 ≤ ε') (hle : ε' ≤ ε)
    (hV : C.PlaqSmallOn n hn Z ε' V)
    (h16 : B₈ * (C.M : ℝ) ^ 16 * (5 * ε) ≤ c₉)
    (h5 : (C.M : ℝ) ^ 5 * C.R n * (5 * ε) ≤ c₉)
    (hb : B₈ * (C.M : ℝ) ^ 6 * (2 * ε) < Real.log 2)
    {W : Config N (C.cellNum n)} (hW : G.IsMoveOn (C.outerBonds n hn Z Λ) V.toConfig ε' W)
    (h : LatticeSymm (C.cellNum n)) (ρ B₆ : ℝ) :
    𝔫.cubeTest.boxPairField 𝔫.𝔱 n hn Z Λ (c₉ * (C.M : ℝ)⁻¹ ^ 10)
      (𝔫.cubeTest.boxPairCentre 𝔫.𝔱 n hn Z Λ (c₉ * (C.M : ℝ)⁻¹ ^ 10) h V
        (2 * ε) (B₈ * (C.M : ℝ) ^ 6 * (2 * ε)) ρ B₆) W =
    𝔫.cubeTest.boxPairField 𝔫.𝔱 n hn Z Λ (c₉ * (C.M : ℝ)⁻¹ ^ 10)
      (𝔫.cubeTest.boxPairCentre 𝔫.𝔱 n hn Z Λ (c₉ * (C.M : ℝ)⁻¹ ^ 10) h V
        (2 * ε') (B₈ * (C.M : ℝ) ^ 6 * (2 * ε')) ρ B₆) W := by
  have hB := hc.one_le
  have hε := he.trans hle
  have hM : (1 : ℝ) ≤ C.M := by exact_mod_cast (pow_pos C.L_pos _ : 0 < C.M)
  have hf (a : ℝ) (ha : ε' ≤ a) (ha' : a ≤ ε) := (hc.property C h𝔫.L_eq h𝔫.eMc_le_mT
    hM₂ 𝔫.𝔱 n hn hn₁ Z Λ hR V V (2 * a) (GField.self_mem_extensions _ V)
    (hV.mono (by linarith)) ((mul_le_mul_of_nonneg_left (by linarith : 2 * a ≤ 5 * ε)
      (by positivity)).trans h16) ((mul_le_mul_of_nonneg_left (by linarith : 2 * a ≤ 5 * ε)
        (by positivity)).trans h5)).holomorphic
  rw [← h𝔫.cubeTest_eq] at hf
  have h₁ := (CubeTestParams.isFreeDataFamily_freeDataFamily (hf ε hle le_rfl)).mono
    (by linarith : ε' ≤ 2 * ε) le_rfl
  have h₂ := (CubeTestParams.isFreeDataFamily_freeDataFamily (hf ε' le_rfl hle)).mono
    (by linarith : ε' ≤ 2 * ε') (show _ ≤ B₈ * (C.M : ℝ) ^ 6 * (2 * ε) by gcongr)
  obtain ⟨B', hB', hWB⟩ := hW.exists_form 𝔫.cubeTest.hG he
  have hlog : ε' < Real.log 2 := lt_of_le_of_lt ((show ε' ≤ 2 * ε by linarith).trans
    (le_mul_of_one_le_left (by positivity) (one_le_mul_of_one_le_of_one_le hB
      (one_le_pow₀ hM)))) hb
  have hrows (a : ℝ) : 𝔫.cubeTest.boxPairRows n hn Z Λ
      (𝔫.cubeTest.boxPairCentre 𝔫.𝔱 n hn Z Λ (c₉ * (C.M : ℝ)⁻¹ ^ 10) h V
        (2 * a) (B₈ * (C.M : ℝ) ^ 6 * (2 * a)) ρ B₆) W = B' :=
    CubeTestParams.boxPairRows_of_eq_expU
      (fun c ↦ ((norm_le_pi_norm B' c).trans hB').trans_lt hlog) hWB
  have hEq := h₁.eq h₂ hb hR (fun B hB' ↦ by
    rw [h𝔫.cubeTest_eq]
    exact (hc.freeDataProperty_vary h𝔫.L_eq h𝔫.eMc_le_mT hM₂ 𝔫.𝔱 hn hn₁ hR
      (GField.self_mem_extensions _ V) (hV.mono hle) h16 h5
      (B' := B) (fun c ↦ (hB' c).trans hle)).orbit) hB'
  funext μ x
  simp only [CubeTestParams.boxPairField, hrows]
  simp only [CubeTestParams.boxPairCentre, hEq]

/-- The three box objects used by `prop:first-configuration` are independent
of the polydisc on which the centre was constructed. The plaquettes of the
real outer field and the complex move need only be tested at the smaller
size `ε'`. The larger size pays for the orbit test at the varied fields. -/
theorem MinimiserConstants.IsFreeDataConstants.exists_boxPair_eq_of_le
    (hc : K.IsFreeDataConstants hr hG eMc c₉ B₈) :
    ∃ c > (0 : ℝ), ∀ {C : CubeSystem} {𝔫 : StageNumbers C G},
      𝔫.UsesMinimiserConstants K hr hG eMc → eMc ≤ C.eM₂ →
      ∀ {n : ℕ} {ℓ : Label C n} {P : ROperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx},
      ℓ.IsSmallOld P.toOperationParams X → ∀ {ε ε' : ℝ}, 0 ≤ ε' → ε' ≤ ε →
      (C.M : ℝ) ^ 16 * ε ≤ c → (C.M : ℝ) ^ 5 * C.R n * ε ≤ c →
      ∀ {V : GField G (C.cellNum n)},
      C.PlaqSmallOn n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X) ε' V →
      ∀ (R : SignedPerm (Fin 4)) (ρ B₆ : ℝ) {z z' : BoxPairCentre C n G},
      z = ℓ.boxPairCentreAt P X 𝔫 R c₉ B₈ ρ B₆ ε V →
      z' = ℓ.boxPairCentreAt P X 𝔫 R c₉ B₈ ρ B₆ ε' V →
      ∀ {W : Config N (C.cellNum n)},
      G.IsMoveOn (C.outerBonds n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
        (ℓ.treatedBox P.toOperationParams X)) V.toConfig ε' W →
      ℓ.boxPairBackgroundAt P X 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) z W =
        ℓ.boxPairBackgroundAt P X 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) z' W ∧
      ℓ.boxPairMatchedFieldAt P 𝔫 (c₉ * (C.M : ℝ)⁻¹ ^ 10) X R z W =
        ℓ.boxPairMatchedFieldAt P 𝔫 (c₉ * (C.M : ℝ)⁻¹ ^ 10) X R z' W ∧
      ℓ.boxPairTransformAt P X 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) z W =
        ℓ.boxPairTransformAt P X 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) z' W := by
  have hB := hc.one_le
  have hc₉ := hc.pos
  refine ⟨min (c₉ / (5 * B₈)) (1 / (4 * B₈)), by positivity, ?_⟩
  intro C 𝔫 h𝔫 hM₂ n ℓ P X hX ε ε' he hle h16 h5 V hv R ρ B₆ z z' hz hz' W hw
  have hm : (1 : ℝ) ≤ C.M := by exact_mod_cast (pow_pos C.L_pos _ : 0 < C.M)
  have h6 := (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ hm (by norm_num : 6 ≤ 16)) (he.trans hle)).trans h16
  have hlog : B₈ * (C.M : ℝ) ^ 6 * (2 * ε) < Real.log 2 := by
    have := (le_div_iff₀' (by positivity)).1 (h6.trans (min_le_right _ _))
    linarith [Real.log_two_gt_d9]
  have h₁ := (le_div_iff₀' (by positivity)).1 (h16.trans (min_le_left _ _))
  have h₂ := (le_div_iff₀' (by positivity)).1 (h5.trans (min_le_left _ _))
  have h₃ := le_mul_of_one_le_left (show 0 ≤ (C.M : ℝ) ^ 5 * C.R n * ε from
    mul_nonneg (by positivity) (he.trans hle)) hB
  have H := boxPairField_eq_of_le hc h𝔫 hM₂ hX.one_le hX.isFreeDataRegion he hle hv
    (by linarith only [h₁]) (by linarith only [h₂, h₃]) hlog hw (LatticeSymm.ofSignedPerm R) ρ B₆
  subst z z'
  simp only [Label.boxPairBackgroundAt, Label.boxPairMatchedFieldAt, Label.boxPairTransformAt,
    CubeTestParams.boxPairBackground, CubeTestParams.boxPairTransform,
    CubeTestParams.boxPairMatchedField, CubeTestParams.boxPairMatch, Label.boxPairCentreAt, H,
    and_self]

end CoreLean.WilsonLoop
