module

public import CoreLean.WilsonLoop.Core.AdmissibleDepthBound
public import CoreLean.WilsonLoop.Proof.StepDensity

/-!
# The radii of the boundary fields are small — Core `cor:left-behind-pairs`

The boundary field at which a boundary term is read at a third pair is a boundary field for the term
if `𝔡_i ≤ 1/64` (`IsThirdBoundaryField.isBoundaryField`).  Core `def:other-terms`(ii) asks for
`𝔡_i ∈ (0, 1]` only, and Core `thm:step-density` takes `𝔡_i = c_hg_{i-1}²/ε_{i-1}`.  With the
thresholds of `def:admissible`(iv) this is at most `(3/2)(c_h/A₀)ĝ_{i-1}(log ĝ_{i-1}⁻²)^{-p₀}`, so
that the bound holds for `γ` small, as the Core uses it with `1/16`.

## Main statements

* `AdmissibleConstants.eventually_mul_coupling_sq_div_le`: `c g_i²/ε_i ≤ η` at all scales of every
  admissible system with a small last coupling.
* `RunData.IsConstructionSetting.eventually_fieldRadius_le`: **`𝔡_i ≤ η` for the densities of a
  run**, and in particular for `η = 1/64`.

## References

* Core `def:admissible`, `def:other-terms`(ii), `thm:step-density`, `cor:left-behind-pairs`,
  `lem:chain-boundary-fields`.
-/

@[expose] public section

open Filter Topology

namespace CoreLean.WilsonLoop

/-- **`c g_i²/ε_i ≤ η` at every scale of every admissible system with a small last coupling** (Core
`def:admissible`(i), (iv)), for any `c` and `η > 0`: the quotient is at most
`(3/2)(|c|/A₀) ĝ_i (log ĝ_i⁻²)^{-p₀}`. -/
theorem AdmissibleConstants.eventually_mul_coupling_sq_div_le (a : AdmissibleConstants) (c : ℝ)
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ γ in 𝓝[>] (0 : ℝ), ∀ ⦃S : ParameterSystem⦄ ⦃ĝ : ℕ → ℝ⦄, S.IsAdmissible a ĝ →
      ĝ S.k ≤ γ → ∀ i ≤ S.k, c * S.coupling i ^ 2 / S.ε i ≤ η := by
  have hA := a.A₀_pos
  filter_upwards [a.eventually_forall_ref
    (((tendsto_couplingThreshold (3 / 2 * |c| / a.A₀) (-a.p₀)).eventually (ge_mem_nhds hη)).and
      (Ioo_mem_nhdsGT zero_lt_one))] with γ hγ S ĝ h hg i hi
  obtain ⟨hθ, h₀, h₁⟩ := hγ h hg i hi
  refine le_trans ?_ hθ
  have hx := Real.log_zpow_neg_two_pos h₀ h₁
  have hgi := h.coupling_pos hi
  have hsq : S.coupling i ^ 2 ≤ 3 / 2 * ĝ i ^ 2 := by
    calc S.coupling i ^ 2 ≤ (√(3 / 2) * ĝ i) ^ 2 := by gcongr; exact h.coupling_le_ref i hi
      _ = 3 / 2 * ĝ i ^ 2 := by rw [mul_pow, Real.sq_sqrt (by norm_num)]
  rw [h.ε_eq i hi, couplingThreshold, couplingThreshold, Real.rpow_neg hx.le]
  set y := Real.log (ĝ i ^ (-2 : ℤ)) ^ a.p₀
  have hy : 0 < y := Real.rpow_pos_of_pos hx _
  calc c * S.coupling i ^ 2 / (a.A₀ * ĝ i * y)
      ≤ |c| * (3 / 2 * ĝ i ^ 2) / (a.A₀ * ĝ i * y) := by
        gcongr
        exact le_abs_self c
    _ = 3 / 2 * |c| / a.A₀ * ĝ i * y⁻¹ := by
        field_simp

/-- **The radii `𝔡_i = c_hg_{i-1}²/ε_{i-1}` of the boundary fields are small for `γ` small** (Core
`thm:step-density`, `lem:chain-boundary-fields`), at all scales of a run in the setting of the
construction.  With `η = 1/64` this is the hypothesis on the radii of
`IsThirdBoundaryField.isBoundaryField`. -/
theorem RunData.IsConstructionSetting.eventually_fieldRadius_le {N : ℕ} [NeZero N]
    {G : GaugeGroup N} [CompactSpace G.carrier] (K : DensityConstructionConstants)
    (a : AdmissibleConstants) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ γ in 𝓝[>] (0 : ℝ), ∀ ⦃C : CubeSystem⦄ ⦃𝔇 : RunData C G⦄ ⦃P : ParameterSystem⦄ ⦃ĝ : ℕ → ℝ⦄,
      𝔇.IsConstructionSetting K a P ĝ → ĝ P.k ≤ γ → ∀ (margin : ℝ) (i : ℕ), 1 ≤ i → i ≤ C.k →
        (𝔇.c.boundaryRadii margin).field i ≤ η := by
  filter_upwards [a.eventually_mul_coupling_sq_div_le K.ch hη] with γ hγ C 𝔇 P ĝ h hg margin i h₁ hi
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' h₁
  have hi' : i ≤ C.k := (Nat.le_succ i).trans hi
  change 𝔇.c.boundaryFieldRadius (i + 1) ≤ η
  rw [h.boundaryFieldRadius_succ hi']
  have hadm := h.isAdmissible
  obtain rfl := h.toCubeSystem_eq
  exact hγ hadm hg i hi'

end CoreLean.WilsonLoop
