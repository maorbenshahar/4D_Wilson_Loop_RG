module

public import CoreLean.WilsonLoop.Core.ComponentEvaluationBounds
public import CoreLean.WilsonLoop.Core.LumpedOscillation

/-!
# Integral at a complex pair — Core `prop:component-integral-complex`(iii)

* `lumpedCore_eq` separates the terms paid for at the real point by the component cost.
* `norm_integral_lumped_le` applies the real integral argument to the shifted exponent.
  The factor estimates are those of `cor:component-integral`, before integration.
* `eventually_componentChange_le` absorbs the change for every `p⋆ > 4r + 1`.
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory
open scoped ENNReal Topology

namespace CoreLean.WilsonLoop

namespace Label.LeftBehindValues

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : OperationParams} {ι : Type*}
  {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {X : Finset (C.pi n ℓ.ord_le).Idx}
  {v v₀ : ℓ.LeftBehindValues ι} {A : Finset ι}

open Classical in
/-- Unattached (K1)–(K3) in the body, before taking real parts in `def:component-cost`. -/
def labelPart (v : ℓ.LeftBehindValues ι) (𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx))
    (X : Finset (C.pi n ℓ.ord_le).Idx) (A : Finset ι) : ℂ :=
  let u := { v with both := v.both \ A, oldOnly := v.oldOnly \ A }
  ∑ Y ∈ (ℓ.bodyCubes X 0).powerset, (u.common 𝒳 Y + u.old 𝒳 Y + v.new 𝒳 Y)

/-- The summands of `𝖥°_X` of Core `prop:component-integral-complex`(i).
Only the component at this body supplies (K0), (K6) and (K7). -/
theorem lumpedCore_eq (h : ℓ.AreSmallOld P 𝒳) (hx : X ∈ 𝒳) (A : Finset ι) (w : ℂ) :
    v.lumpedCore 𝒳 X A w = v.labelPart 𝒳 X A +
      (∑ Y ∈ (ℓ.bodyCubes X 0).powerset, v.wilsonTerm 𝒳 Y) + v.component X - w := by
  classical
  simp only [lumpedCore, labelPart, sum_add_distrib, h.sum_body_filter hx Subset.rfl,
    ite_eq_left hx]

/-- The net attached readings, including the minus sign at the pair (Core
`prop:component-integral-complex`(ii)). -/
def attachedPart (v : ℓ.LeftBehindValues ι) (X : Finset (C.pi n ℓ.ord_le).Idx)
    (A : Finset ι) : ℂ :=
  (∑ i ∈ A, v.bodyRead X i) - v.attachedAtPair X A

/-- Pointwise step in Core `prop:component-integral-complex`(iii). The real estimate
is on the part without (K5), so we never subtract an upper bound for a real weight. -/
theorem re_lumped_sub_le {w w₀ : ℂ} {D a K B E Ĉ γ₀ q : ℝ} (ha : v.InBody 𝒳 X A)
    (hreal : (v₀.lumpedCore 𝒳 X A w₀).re ≤ a - Ĉ + K)
    (hc : v.HasComponentChange v₀ 𝒳 X A w w₀ D)
    (ht : (v.attachedPart X A).re ≤ B + E + Ĉ)
    (hw : w.re ≤ -(3 / 16 * γ₀ * q)) (hg : 0 ≤ γ₀) (hq : 0 ≤ q) :
    (v.lumped 𝒳 X - D).re ≤ a - γ₀ / 8 * q + (K + B + E) := by
  have hh := (Complex.re_le_norm _).trans hc
  rw [Complex.sub_re] at hh
  rw [attachedPart, Complex.sub_re] at ht
  rw [lumped_eq_core_add ha w]
  simp only [Complex.sub_re, Complex.ofReal_re, Complex.add_re]
  linarith only [hreal, hh, ht, hw, mul_nonneg hg hq]

end Label.LeftBehindValues

namespace Label.IsSmallOld

variable {N n : ℕ} {G : GaugeGroup N} {S : ParameterSystem} {ℓ : Label S.toCubeSystem n}
  {P : ROperationParams} {X : Finset (S.pi n ℓ.ord_le).Idx}
  {ρ : ℓ.RChoice} {𝔫 : StageNumbers S.toCubeSystem G}

/-- The part of Core `prop:lumped-real` needed at `P₀`. The component estimate
is (K0), (K6), (K7) before adding (K5), and the Wilson and piece estimates are the
corresponding fields of `HasRealLumpedBounds` with any unused error returned to `η`. -/
theorem re_lumpedCore_le (h : ℓ.AreSmallOld P.toOperationParams ρ.treated) (hx : X ∈ ρ.treated)
    {p : ℓ.ComponentCostPoint P X 𝔫} {A : Finset (TermIndex S.toCubeSystem)} {w : ℂ}
    {KZ K' stage box a η ε u : ℝ}
    (hc : (p.values.component X).re - w.re ≤ KZ + K' + stage + box)
    (hw : (p.values.wilson X).re ≤ a + ε)
    (hp : (∑ Y ∈ (ℓ.bodyCubes X 0).powerset, p.values.wilsonTerm ρ.treated Y).re -
      (p.values.wilson X).re ≤ η - ε)
    (hu : K' + p.labelCost ρ A + stage + box ≤ u) :
    (p.values.lumpedCore ρ.treated X A w).re ≤ a + (KZ + η + u) := by
  change K' + (p.values.labelPart ρ.treated X A).re + stage + box ≤ u at hu
  rw [LeftBehindValues.lumpedCore_eq h hx, Complex.sub_re, Complex.add_re, Complex.add_re]
  linarith only [hc, hw, hp, hu]

variable [CompactSpace G.carrier]

/-- Core `prop:component-integral-complex`(iii), both inequalities. Any nonnegative
uniform bound `M` works, in particular the supremum norm of a bounded Borel observable.
`hm`, `hQ`, `hT` and `herr` are the mass, old integral, relative factor and numerical
bounds used in `cor:component-integral`. -/
theorem norm_integral_lumped_le (hX : ℓ.IsSmallOld P.toOperationParams X)
    (hL : 28 ≤ S.L) (𝔫 : StageNumbers S.toCubeSystem G) (t : ℕ → ℝ≥0∞)
    (O : ℓ.OldRegionFields G P X) (φ : ℕ → Site S.size → ℝ) (Ĉ : O.Φ → ℝ)
    {ι : Type*} {𝒳 : Finset (Finset (S.pi n ℓ.ord_le).Idx)} {A : Finset ι}
    (v v₀ : (Σ R, hX.TreatedVariables hL 𝔫 O R) → ℓ.LeftBehindValues ι)
    (w w₀ : (Σ R, hX.TreatedVariables hL 𝔫 O R) → ℂ)
    {γ₀ D KZ B E η u b ω d g : ℝ} {T : ℝ≥0∞} (hg : 0 ≤ γ₀)
    (hf : ∀ R, ∀ᵐ f ∂hX.treatedMeasure hL 𝔫 t O R,
      (v ⟨R, f⟩).InBody 𝒳 X A ∧
      ((v₀ ⟨R, f⟩).lumpedCore 𝒳 X A (w₀ ⟨R, f⟩)).re ≤
        O.oldExponent 𝔫 φ Ĉ f.2 - Ĉ f.2.2 + (KZ + η + u) ∧
      (v ⟨R, f⟩).HasComponentChange (v₀ ⟨R, f⟩) 𝒳 X A (w ⟨R, f⟩) (w₀ ⟨R, f⟩) D ∧
      ((v ⟨R, f⟩).attachedPart X A).re ≤ B + E + Ĉ f.2.2 ∧
      (w ⟨R, f⟩).re ≤ -(3 / 16 * γ₀ * outerNormSq f.1))
    (hm : ∀ R, ENNReal.ofReal (Real.exp u) * hX.treatedMass hL 𝔫 t R γ₀ ≤
      ENNReal.ofReal (Real.exp b))
    (hQ : O.oldRegionIntegral 𝔫 φ Ĉ ≤ ENNReal.ofReal (Real.exp ω) * T)
    (hT : ENNReal.ofReal (Real.exp (KZ + B + E)) * T ≤ ENNReal.ofReal (Real.exp (-d)))
    (herr : b + η + ω - d ≤ -(g / 8)) (hD : D ≤ g / 16)
    (Φ : (Σ R, hX.TreatedVariables hL 𝔫 O R) → ℂ) {M : ℝ} (hM : 0 ≤ M)
    (hΦ : ∀ f, ‖Φ f‖ ≤ M) :
    ‖∫ f, Φ f * Complex.exp ((v f).lumped 𝒳 X) ∂hX.treatedMeasureMean hL 𝔫 t O‖ ≤
      Real.exp (D - g / 8) * M ∧
    Real.exp (D - g / 8) * M ≤ Real.exp (-(g / 16)) * M := by
  let F := fun f ↦ (v f).lumped 𝒳 X - (D : ℂ)
  have hi : (∫⁻ f, ENNReal.ofReal (Real.exp (F f).re) ∂hX.treatedMeasureMean hL 𝔫 t O) ≤
      ENNReal.ofReal (Real.exp (-(g / 8))) := by
    refine (hX.lintegral_lumped_le hL 𝔫 t O φ Ĉ F ?_ hm hQ hT).trans
      (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 herr))
    intro R
    filter_upwards [hf R] with f h
    obtain ⟨ha, hr, hc, ht, hw⟩ := h
    have hq : 0 ≤ outerNormSq f.1 := sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _
    rw [show KZ + B + E + η + u = KZ + η + u + B + E by ring]
    exact LeftBehindValues.re_lumped_sub_le ha hr hc ht hw hg hq
  refine ⟨(norm_integral_le_lintegral_norm _).trans ?_,
    mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith only [hD])) hM⟩
  rw [← ENNReal.toReal_ofReal (show 0 ≤ Real.exp (D - g / 8) * M by positivity)]
  apply ENNReal.toReal_mono ENNReal.ofReal_ne_top
  rw [sub_eq_add_neg, Real.exp_add, mul_right_comm, ENNReal.ofReal_mul (by positivity)]
  refine le_trans ?_ (mul_le_mul' le_rfl hi)
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun f ↦ ?_
  rw [← ENNReal.ofReal_mul (by positivity), norm_mul, Complex.norm_exp, mul_right_comm,
    ← Real.exp_add]
  simp only [F, Complex.sub_re, Complex.ofReal_re, add_sub_cancel]
  rw [mul_comm]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hΦ f) (Real.exp_pos _).le)

end Label.IsSmallOld

/-- The last absorption of Core `prop:component-integral-complex`(iii).
Use the depth estimate with the full gap `p⋆ - (4r + 1)`. -/
theorem AdmissibleConstants.eventually_componentChange_le (a : AdmissibleConstants)
    {L : ℕ} (hL : 1 < L) (M : ℕ) {p c Cstar C₁₄ : ℝ}
    (hp : 4 * a.r + 1 < p) (hc : 0 < c) (hb : 0 ≤ C₁₄) :
    ∀ᶠ γ in 𝓝[>] (0 : ℝ), ∀ ⦃S : ParameterSystem⦄ ⦃ĝ : ℕ → ℝ⦄, S.IsAdmissible a ĝ →
      ĝ S.k ≤ γ → S.L = L → S.M = M → ∀ n ≤ S.k,
      componentChange Cstar C₁₄ (Real.log (ĝ n ^ (-2 : ℤ))) a.r (S.depth a ĝ n) S.M ≤
        c * Real.log (ĝ n ^ (-2 : ℤ)) ^ p / 16 := by
  let B := 2 * C₁₄ * M ^ 5 + 1
  have hB : 0 ≤ B := by unfold B; positivity
  filter_upwards [a.eventually_forall_log_ref (eventually_ge_atTop 1),
    a.eventually_mul_depth_le_rpow hL (16 * (2 * Cstar + B) / c) (sub_pos.mpr hp)]
    with γ H Hd S ĝ h hg hL' hM n hn
  set x := Real.log (ĝ n ^ (-2 : ℤ))
  have hx : 1 ≤ x := H h hg n hn
  have hx' := zero_lt_one.trans_le hx
  have hN : (1 : ℝ) ≤ S.depth a ĝ n := by
    exact_mod_cast (show 1 ≤ S.depth a ĝ n from le_max_of_le_left (Nat.succ_pos _))
  have he := one_le_mul_of_one_le_of_one_le
    (Real.one_le_rpow hx (by linarith [a.two_le_r] : 0 ≤ 4 * a.r + 1)) hN
  rw [componentChange, hM]
  calc
    _ ≤ (2 * Cstar + B) * (x ^ (4 * a.r + 1) * S.depth a ĝ n) := by
      have := le_mul_of_one_le_right hB he
      unfold B at *
      linarith only [this]
    _ = c * (16 * (2 * Cstar + B) / c * S.depth a ĝ n) * x ^ (4 * a.r + 1) / 16 := by
      field_simp
    _ ≤ c * x ^ (p - (4 * a.r + 1)) * x ^ (4 * a.r + 1) / 16 := by
      gcongr
      exact Hd h hg hL' n hn
    _ = _ := by rw [mul_assoc, ← Real.rpow_add hx', sub_add_cancel]

end CoreLean.WilsonLoop
