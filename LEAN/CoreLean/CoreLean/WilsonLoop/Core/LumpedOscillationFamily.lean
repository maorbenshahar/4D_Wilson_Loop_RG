module

public import CoreLean.WilsonLoop.Core.ConstructionFamilies
public import CoreLean.WilsonLoop.Core.Density
public import CoreLean.WilsonLoop.Core.EvaluationFamilies
public import CoreLean.WilsonLoop.Core.LumpedOscillation
public import CoreLean.WilsonLoop.ForMathlib.Analysis.PowerBounds

/-!
# Oscillation along a family of evaluation pairs — Core `lem:lumped-oscillation`

The additional power of the logarithm in `relicCount` absorbs the depth and the
constant terms. We take one small-coupling threshold before choosing a family.
`IsConstructionFamily` supplies the real point by `lem:real-point`. For
`IsEvaluationFamily` it suffices to compare with any one fixed evaluation
over the common base field.
-/

@[expose] public section

noncomputable section

open Filter Finset
open scoped Topology

namespace CoreLean.WilsonLoop

/-- The lower bound for the number of a relic from `def:other-terms`(iii) used in
the last comparison of Core `lem:lumped-oscillation`. -/
theorem ParameterSystem.IsAdmissible.le_relicCount {a : AdmissibleConstants}
    {S : ParameterSystem} {ĝ : ℕ → ℝ} (hs : S.IsAdmissible a ĝ) {n : ℕ} (hn : n ≤ S.k)
    (hx : 0 < Real.log (ĝ n ^ (-2 : ℤ))) :
    2 * PolymerGrid.D7 * 104 ^ 4 * Real.log (ĝ n ^ (-2 : ℤ)) ^ (4 * a.r + 2) ≤
      relicCount S.toCubeSystem ĝ n := by
  have hd := PolymerGrid.D7_pos
  have he : (4 * a.r + 2 : ℝ) = a.r * (4 : ℕ) + (2 : ℕ) := by push_cast; ring
  rw [relicCount, Real.log_inv_sq_eq_log_zpow, he, Real.rpow_add hx,
    Real.rpow_mul_natCast hx.le, Real.rpow_natCast, mul_pow]
  have hR := hs.log_rpow_le_R hn
  rw [← mul_assoc, mul_assoc (2 * PolymerGrid.D7)]
  gcongr

private theorem twice_componentChange_le {x r Cstar C₁₄ Cosc U : ℝ} {N M : ℕ}
    (hx : 1 ≤ x) (hr : 0 ≤ r) (hN : 1 ≤ N) (hu : 0 < U)
    (h : (4 * |Cstar| + 4 * |C₁₄| * M ^ 5 + 2 + 2 * |Cosc|) / U * N ≤ x) :
    2 * componentChange Cstar C₁₄ x r N M + 2 * Cosc * x ^ (4 * r + 1) ≤
      U * x ^ (4 * r + 2) := by
  have hx₀ := one_pos.trans_le hx
  have he := Real.one_le_rpow hx (by positivity : 0 ≤ 4 * r + 1)
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hunit := one_le_mul_of_one_le_of_one_le he hn
  rw [div_mul_eq_mul_div, div_le_iff₀ hu] at h
  rw [show 4 * r + 2 = 4 * r + 1 + 1 by ring, Real.rpow_add_one hx₀.ne' (4 * r + 1)]
  unfold componentChange
  have h₁ := mul_le_mul_of_nonneg_right (le_abs_self Cstar) (zero_le_one.trans hunit)
  have h₂ := mul_le_mul_of_nonneg_right (le_abs_self C₁₄) (show (0 : ℝ) ≤ M ^ 5 by positivity)
  have h₃ := mul_le_mul_of_nonneg_right (le_abs_self Cosc) (zero_le_one.trans he)
  have h₄ := mul_le_mul_of_nonneg_left hunit (show 0 ≤ |C₁₄| * (M : ℝ) ^ 5 by positivity)
  have h₅ := mul_le_mul_of_nonneg_left hn (show 0 ≤ |Cosc| * x ^ (4 * r + 1) by positivity)
  linarith only [h₁, h₂, h₃, h₄, h₅, hunit, mul_le_mul_of_nonneg_right h (zero_le_one.trans he)]

/-- **Payment by the relic number** in Core `lem:lumped-oscillation`. Both the constants
of `prop:component-integral-complex`(i) and the oscillation coefficient are fixed before
the threshold on the reference coupling. -/
theorem AdmissibleConstants.eventually_twice_componentChange_le_relicCount
    (a : AdmissibleConstants) {L : ℕ} (hL : 1 < L) (M : ℕ) {B₀ : ℝ} (hB₀ : 0 < B₀)
    (Cstar C₁₄ Cosc : ℝ) :
    ∀ᶠ γ in 𝓝[>] (0 : ℝ), ∀ ⦃S : ParameterSystem⦄ ⦃ĝ : ℕ → ℝ⦄, S.IsAdmissible a ĝ →
      ĝ S.k ≤ γ → S.L = L → S.M = M → ∀ n ≤ S.k,
      2 * componentChange Cstar C₁₄ (Real.log (ĝ n ^ (-2 : ℤ))) a.r (S.depth a ĝ n) S.M +
        2 * Cosc * Real.log (ĝ n ^ (-2 : ℤ)) ^ (4 * a.r + 1) ≤
          B₀ * relicCount S.toCubeSystem ĝ n := by
  let U := B₀ * (2 * PolymerGrid.D7 * 104 ^ 4)
  have hu : 0 < U := by have := PolymerGrid.D7_pos; unfold U; positivity
  filter_upwards [a.eventually_mul_depth_le_rpow hL
    ((4 * |Cstar| + 4 * |C₁₄| * M ^ 5 + 2 + 2 * |Cosc|) / U) one_pos,
    a.eventually_forall_log_ref (eventually_ge_atTop 1)] with γ hdepth hlog S ĝ hs hg hSL hSM n hn
  have hx := hlog hs hg n hn
  have h := hdepth hs hg hSL n hn
  rw [Real.rpow_one, ← hSM] at h
  have hN : 1 ≤ S.depth a ĝ n := le_trans (Nat.le_add_left _ _) CubeSystem.depthStart_succ_le_depth
  refine (twice_componentChange_le hx (zero_le_two.trans a.two_le_r) hN hu h).trans ?_
  unfold U
  rw [mul_assoc B₀]
  exact mul_le_mul_of_nonneg_left (hs.le_relicCount hn (one_pos.trans_le hx)) hB₀.le

/-- A fixed-field comparison with a reference value for `lem:lumped-oscillation`.
The weights and the partition of the attached indices may be chosen separately for
each comparison. -/
def Label.LeftBehindValues.HasLumpedComparison {S : ParameterSystem} {n : ℕ}
    {ℓ : Label S.toCubeSystem n} {ι : Type*} (v v₀ : ℓ.LeftBehindValues ι)
    (𝒳 : Finset (Finset (S.pi n ℓ.ord_le).Idx)) (X : Finset (S.pi n ℓ.ord_le).Idx)
    (a : AdmissibleConstants) (ĝ : ℕ → ℝ) (h : ℕ) (C Cstar C₁₄ : ℝ) : Prop :=
  ∃ A I w w₀ b, v.HasLumpedBounds v₀ 𝒳 X A I w w₀ a ĝ h C Cstar C₁₄ b

/-- The two estimates needed at order `n` in the consequence of Core
`lem:lumped-oscillation`, uniform in the label, the field and the choice of a pair. -/
structure LumpedFamilyBound (ι : Type*) (S : ParameterSystem) (a : AdmissibleConstants)
    (ĝ : ℕ → ℝ) (n : ℕ) (C Cstar C₁₄ B₀ : ℝ) : Prop where
  /-- Comparison with the real point. -/
  fromReal : ∀ {ℓ : Label S.toCubeSystem n} {v v₀ : ℓ.LeftBehindValues ι}
    {𝒳 : Finset (Finset (S.pi n ℓ.ord_le).Idx)} {X : Finset (S.pi n ℓ.ord_le).Idx} {h : ℕ},
    h < n → n - h ≤ S.depth a ĝ n → v.HasLumpedComparison v₀ 𝒳 X a ĝ h C Cstar C₁₄ →
    ‖v.lumped 𝒳 X - v₀.lumped 𝒳 X‖ ≤
      componentChange Cstar C₁₄ (Real.log (ĝ n ^ (-2 : ℤ))) a.r (S.depth a ĝ n) S.M +
        (1 + 2 * C) * Real.log (ĝ n ^ (-2 : ℤ)) ^ (4 * a.r + 1)
  /-- Twice the loss fits the prescribed number for a relic at this scale. -/
  relic : 2 * componentChange Cstar C₁₄ (Real.log (ĝ n ^ (-2 : ℤ))) a.r (S.depth a ĝ n) S.M +
      2 * (1 + 2 * C) * Real.log (ĝ n ^ (-2 : ℤ)) ^ (4 * a.r + 1) ≤
        B₀ * relicCount S.toCubeSystem ĝ n

/-- The same threshold works for all the families of Core `lem:lumped-oscillation`.
Use `ι = TermIndex S.toCubeSystem` for `def:left-behind`. -/
theorem AdmissibleConstants.eventually_lumpedFamilyBound (a : AdmissibleConstants)
    {L : ℕ} (hL : 1 < L) (M : ℕ) (hp : 3 * a.r < a.p₀ + a.q₀) {C B₀ : ℝ}
    (hC : 0 ≤ C) (hB₀ : 0 < B₀) (Cstar C₁₄ : ℝ) :
    ∀ᶠ γ in 𝓝[>] (0 : ℝ), ∀ ⦃S : ParameterSystem⦄ ⦃ĝ : ℕ → ℝ⦄, S.IsAdmissible a ĝ →
      ĝ S.k ≤ γ → S.L = L → S.M = M → ∀ n ≤ S.k, ∀ ι : Type*,
        LumpedFamilyBound ι S a ĝ n C Cstar C₁₄ B₀ := by
  filter_upwards [a.eventually_norm_lumped_sub_le hL M hp hC,
    a.eventually_twice_componentChange_le_relicCount hL M hB₀ Cstar C₁₄ (1 + 2 * C)]
    with γ H H' S ĝ hs hg hSL hSM n hn ι
  refine ⟨?_, H' hs hg hSL hSM n hn⟩
  rintro ℓ v v₀ 𝒳 X h hh hd ⟨A, I, w, w₀, b, hv⟩
  exact H hs hg hSL hSM hh hd hv

variable {S : ParameterSystem} {n h : ℕ} {ℓ : Label S.toCubeSystem n} {ι : Type*}
  {𝒳 : Finset (Finset (S.pi n ℓ.ord_le).Idx)} {X : Finset (S.pi n ℓ.ord_le).Idx}
  {a : AdmissibleConstants} {ĝ : ℕ → ℝ} {C Cstar C₁₄ B₀ : ℝ}

/-- The two comparisons in Core `lem:lumped-oscillation` through a common real point. -/
theorem LumpedFamilyBound.norm_sub_le (H : LumpedFamilyBound ι S a ĝ n C Cstar C₁₄ B₀)
    (hh : h < n) (hd : n - h ≤ S.depth a ĝ n) {v v' v₀ : ℓ.LeftBehindValues ι}
    (hv : v.HasLumpedComparison v₀ 𝒳 X a ĝ h C Cstar C₁₄)
    (hv' : v'.HasLumpedComparison v₀ 𝒳 X a ĝ h C Cstar C₁₄) :
    ‖v.lumped 𝒳 X - v'.lumped 𝒳 X‖ ≤
      2 * componentChange Cstar C₁₄ (Real.log (ĝ n ^ (-2 : ℤ))) a.r (S.depth a ĝ n) S.M +
      2 * (1 + 2 * C) * Real.log (ĝ n ^ (-2 : ℤ)) ^ (4 * a.r + 1) ∧
    ‖v.lumped 𝒳 X - v'.lumped 𝒳 X‖ ≤ B₀ * relicCount S.toCubeSystem ĝ n := by
  have ht := norm_sub_le_norm_sub_add_norm_sub (v.lumped 𝒳 X) (v₀.lumped 𝒳 X) (v'.lumped 𝒳 X)
  rw [norm_sub_rev (v₀.lumped 𝒳 X)] at ht
  suffices hl : ‖v.lumped 𝒳 X - v'.lumped 𝒳 X‖ ≤
      2 * componentChange Cstar C₁₄ (Real.log (ĝ n ^ (-2 : ℤ))) a.r (S.depth a ĝ n) S.M +
      2 * (1 + 2 * C) * Real.log (ĝ n ^ (-2 : ℤ)) ^ (4 * a.r + 1) from
    ⟨hl, hl.trans H.relic⟩
  exact (ht.trans (add_le_add (H.fromReal hh hd hv) (H.fromReal hh hd hv'))).trans_eq (by ring)

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
  {P : PairSpaceParams N S.toCubeSystem G} {Ω : ℕ → Finset (Site S.size)}
  {D : ℕ → Set (Finset (Site S.size))} {R : EvaluationRadii} {Y : Finset (Site S.size)}
  {U : SupportField G Y} {J : Type*} {F : FormationDomain J} {φ : (J → ℂ) → PairOn N Y}
  {d : Set (PairOn N Y)} {v : PairOn N Y → ℓ.LeftBehindValues ι} {p : PairOn N Y}

/-- **Any two values along an evaluation family** (Core `def:evaluation-pairs`,
`lem:lumped-oscillation`). Here `d` is the domain at the fixed field. For these
families only the gauge field of the base is recorded, so supply the comparison
with one fixed real evaluation over that field. -/
theorem IsEvaluationFamily.norm_lumped_sub_le {ρ : EvaluationRoots S.toCubeSystem G}
    (hf : IsEvaluationFamily P Ω D R ρ F n Y φ U)
    (H : LumpedFamilyBound ι S a ĝ n C Cstar C₁₄ B₀) (hh : h < n) (hd : n - h ≤ S.depth a ĝ n)
    (hdom : ∀ z ∈ F, φ z ∈ d)
    (hv : ∀ q ∈ d, IsEvaluationPair P Ω D R ρ n Y q U →
      (v q).HasLumpedComparison (v p) 𝒳 X a ĝ h C Cstar C₁₄)
    {z z' : J → ℂ} (hz : z ∈ F) (hz' : z' ∈ F) :
    ‖(v (φ z)).lumped 𝒳 X - (v (φ z')).lumped 𝒳 X‖ ≤
      2 * componentChange Cstar C₁₄ (Real.log (ĝ n ^ (-2 : ℤ))) a.r (S.depth a ĝ n) S.M +
      2 * (1 + 2 * C) * Real.log (ĝ n ^ (-2 : ℤ)) ^ (4 * a.r + 1) ∧
    ‖(v (φ z)).lumped 𝒳 X - (v (φ z')).lumped 𝒳 X‖ ≤ B₀ * relicCount S.toCubeSystem ĝ n :=
  H.norm_sub_le hh hd (hv _ (hdom _ hz) (hf.isEvaluationPair hz))
    (hv _ (hdom _ hz') (hf.isEvaluationPair hz'))

/-- **The consequence with the real point of the formation** (Core `lem:real-point`,
`lem:lumped-oscillation`). Each invocation of the comparison uses the very same
real point `p`, without requiring `p` to be in the parameter image. -/
theorem IsConstructionFamily.norm_lumped_sub_le {𝓚 : ConstructionClasses S.toCubeSystem G}
    {𝓡 : 𝓚.RealRoots} {o : ℕ∞} {κ : ConstructionKind} {𝔄 : (J → ℂ) → Form1 N S.size}
    (hf : IsConstructionFamily P D R 𝓡 F o κ Ω n Y φ U 𝔄 p)
    (H : LumpedFamilyBound ι S a ĝ n C Cstar C₁₄ B₀) (hh : h < n) (hd : n - h ≤ S.depth a ĝ n)
    (hdom : ∀ z ∈ F, φ z ∈ d)
    (hv : ∀ q ∈ d, ∀ A, HasRealPoint P D R 𝓡 o κ Ω n Y q U A p →
      (v q).HasLumpedComparison (v p) 𝒳 X a ĝ h C Cstar C₁₄)
    {z z' : J → ℂ} (hz : z ∈ F) (hz' : z' ∈ F) :
    ‖(v (φ z)).lumped 𝒳 X - (v (φ z')).lumped 𝒳 X‖ ≤
      2 * componentChange Cstar C₁₄ (Real.log (ĝ n ^ (-2 : ℤ))) a.r (S.depth a ĝ n) S.M +
      2 * (1 + 2 * C) * Real.log (ĝ n ^ (-2 : ℤ)) ^ (4 * a.r + 1) ∧
    ‖(v (φ z)).lumped 𝒳 X - (v (φ z')).lumped 𝒳 X‖ ≤ B₀ * relicCount S.toCubeSystem ĝ n :=
  H.norm_sub_le hh hd (hv _ (hdom _ hz) _ (hf.hasRealPoint hz))
    (hv _ (hdom _ hz') _ (hf.hasRealPoint hz'))

end CoreLean.WilsonLoop
