module

public import CoreLean.WilsonLoop.Core.ComponentCost
public import CoreLean.WilsonLoop.Core.OldRegionFactorIntegral

/-!
# From the parts of the lumped term to the real integral — Core `prop:lumped-real`

`HasRealLumpedBounds` lists the comparisons needed at a real evaluation of `def:left-behind`.
`re_lumped_le` sums them on the body. `lintegral_lumped_le` integrates the resulting bound
over all orientations, keeping the coefficient of the Gaussian exactly as in `eq:lumped-real`.

The values in `ComponentCostPoint` can be those at the new background or at real points of
the construction pairs. The identification of these values and the estimates on the parts
are inputs. In particular, a bound on the Wilson part alone does not control (K5).
-/

@[expose] public section

noncomputable section

open Finset MeasureTheory
open scoped ENNReal

namespace CoreLean.WilsonLoop.Label.IsSmallOld

variable {N n : ℕ} {G : GaugeGroup N}
  {S : ParameterSystem} {ℓ : Label S.toCubeSystem n} {P : ROperationParams}
  {X : Finset (S.pi n ℓ.ord_le).Idx} {𝔫 : StageNumbers S.toCubeSystem G}
  {ρ : ℓ.RChoice} {A : Finset (TermIndex S.toCubeSystem)}

/-- The outstanding estimates in Core `prop:lumped-real` at one real field. The errors
`δ` on attached terms and `ε` on the Wilson part leave `η - δ - ε` for the other (K4)
pieces. Here `a` is minus the old action and `q` the retained positive Gaussian form. -/
structure HasRealLumpedBounds (p : ℓ.ComponentCostPoint P X 𝔫) (ρ : ℓ.RChoice)
    (A : Finset (TermIndex S.toCubeSystem)) (KZ B E K' stage box a Ĉ q η δ ε : ℝ) : Prop where
  /-- (K1)–(K3) after removing the terms not attached to `Z`. -/
  attached : (∑ Y ∈ (ℓ.bodyCubes X 0).powerset, (p.values.common ρ.treated Y +
    p.values.old ρ.treated Y + p.values.new ρ.treated Y)).re - p.labelCost ρ A ≤ Ĉ + B + E + δ
  /-- The real Wilson estimate at the evaluation. -/
  wilson : (p.values.wilson X).re ≤ a + ε
  /-- The remaining (K4) pieces on the body, including the outer cubes. -/
  pieces : (∑ Y ∈ (ℓ.bodyCubes X 0).powerset, p.values.wilsonTerm ρ.treated Y).re -
    (p.values.wilson X).re ≤ η - δ - ε
  /-- (K0), (K5)–(K7), after dropping the nonpositive gauge action and retaining half
  of the lower bound on the quadratic form. -/
  component : (p.values.component X).re ≤ KZ + K' + stage + box - q

private theorem sum_body_component (h𝒳 : ℓ.AreSmallOld P.toOperationParams ρ.treated)
    (hρ : X ∈ ρ.treated) (v : ℓ.LeftBehindValues (TermIndex S.toCubeSystem)) :
    (∑ Y ∈ (ℓ.bodyCubes X 0).powerset,
      ∑ U ∈ ρ.treated.filter (fun U ↦ ℓ.bodyCubes U 0 = Y), v.component U) =
      v.component X := by
  simp_rw [sum_filter]
  rw [sum_comm, sum_eq_single_of_mem X hρ]
  · simp
  intro U hu hne
  have hsub : ¬ ℓ.bodyCubes U 0 ⊆ ℓ.bodyCubes X 0 := by
    have hne' := (CubeGrid.unionSites_nonempty.2
      (nonempty_of_mem_largeComponents (ρ.treated_subset hu))).mono
        (unionSites_subset_bodyDomain (ℓ := ℓ) (k := 0))
    rw [← unionSites_bodyCubes, CubeGrid.unionSites_nonempty] at hne'
    obtain ⟨z, hz⟩ := hne'
    exact fun hs ↦ disjoint_left.1 (h𝒳.disjoint_bodyCubes hρ hu hne) (hs hz) hz
  simp [hsub]

/-- Core `eq:lumped-real` before replacing the sum at the argument by its supremum.
Disjointness of bodies ensures that only the component `X` contributes (K0), (K5)–(K7). -/
theorem re_lumped_le (h𝒳 : ℓ.AreSmallOld P.toOperationParams ρ.treated)
    (hρ : X ∈ ρ.treated) {p : ℓ.ComponentCostPoint P X 𝔫}
    {KZ B E K' stage box a Ĉ q η δ ε : ℝ}
    (h : HasRealLumpedBounds p ρ A KZ B E K' stage box a Ĉ q η δ ε) :
    (p.values.lumped ρ.treated X).re ≤ a + Ĉ - q +
      (KZ + B + E + η + (K' + p.labelCost ρ A + stage + box)) := by
  rw [LeftBehindValues.lumped]
  unfold LeftBehindValues.term
  rw [sum_add_distrib, sum_body_component h𝒳 hρ, sum_add_distrib,
    Complex.add_re, Complex.add_re]
  linarith only [h.attached, h.wilson, h.pieces, h.component]

private theorem integral_product_le {k η u b ω d : ℝ} {m Q T : ℝ≥0∞}
    (hm : ENNReal.ofReal (Real.exp u) * m ≤ ENNReal.ofReal (Real.exp b))
    (hQ : Q ≤ ENNReal.ofReal (Real.exp ω) * T)
    (hT : ENNReal.ofReal (Real.exp k) * T ≤ ENNReal.ofReal (Real.exp (-d))) :
    ENNReal.ofReal (Real.exp (k + η + u)) * m * Q ≤
      ENNReal.ofReal (Real.exp (b + η + ω - d)) := by
  have hadd (x y : ℝ) : ENNReal.ofReal (Real.exp (x + y)) =
      ENNReal.ofReal (Real.exp x) * ENNReal.ofReal (Real.exp y) := by
    rw [Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]
  simp only [sub_eq_add_neg, hadd]
  refine (mul_le_mul' le_rfl hQ).trans ?_
  calc
    _ = ENNReal.ofReal (Real.exp u) * m * ENNReal.ofReal (Real.exp η) *
          ENNReal.ofReal (Real.exp ω) * (ENNReal.ofReal (Real.exp k) * T) := by ac_rfl
    _ ≤ _ := mul_le_mul' (mul_le_mul' (mul_le_mul' hm le_rfl) le_rfl) hT

variable [CompactSpace G.carrier]

/-- Core `cor:component-integral`, first inequality, given `eq:lumped-real` at almost every
field, the exponential form of `lem:component-cost`, `lem:old-region-factor`, and the order-`h`
consequence of `eq:large-field-factor` after `def:relative-factor`. The last hypothesis
is stated directly on the weighted factor, with `k = K_Z + B_h + E_h` and `d = c⋆ ℓ_h^p / 4`. -/
theorem lintegral_lumped_le (hX : ℓ.IsSmallOld P.toOperationParams X)
    (hL : 28 ≤ S.L) (𝔫 : StageNumbers S.toCubeSystem G) (t : ℕ → ℝ≥0∞)
    (O : ℓ.OldRegionFields G P X) (φ : ℕ → Site S.size → ℝ) (Ĉ : O.Φ → ℝ)
    (F : (Σ R, hX.TreatedVariables hL 𝔫 O R) → ℂ)
    {γ₀ k η u b ω d : ℝ} {T : ℝ≥0∞}
    (hf : ∀ R, ∀ᵐ f ∂hX.treatedMeasure hL 𝔫 t O R,
      (F ⟨R, f⟩).re ≤ O.oldExponent 𝔫 φ Ĉ f.2 - γ₀ / 8 * outerNormSq f.1 + (k + η + u))
    (hm : ∀ R, ENNReal.ofReal (Real.exp u) * hX.treatedMass hL 𝔫 t R γ₀ ≤
      ENNReal.ofReal (Real.exp b))
    (hQ : O.oldRegionIntegral 𝔫 φ Ĉ ≤ ENNReal.ofReal (Real.exp ω) * T)
    (hT : ENNReal.ofReal (Real.exp k) * T ≤ ENNReal.ofReal (Real.exp (-d))) :
    ∫⁻ f, ENNReal.ofReal (Real.exp (F f).re) ∂hX.treatedMeasureMean hL 𝔫 t O ≤
      ENNReal.ofReal (Real.exp (b + η + ω - d)) := by
  rw [lintegral_treatedMeasureMean]
  refine (mul_le_mul' le_rfl (sum_le_sum fun R _ ↦
    (hX.lintegral_exp_re_treatedMeasure_le hL 𝔫 t R O (T := fun f ↦ F ⟨R, f⟩)
      (a := O.oldExponent 𝔫 φ Ĉ) (hf R)).trans (integral_product_le (hm R) hQ hT))).trans ?_
  rw [sum_const, card_univ, nsmul_eq_mul, ← mul_assoc,
    ENNReal.inv_mul_cancel (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
      (ENNReal.natCast_ne_top _), one_mul]

end CoreLean.WilsonLoop.Label.IsSmallOld
