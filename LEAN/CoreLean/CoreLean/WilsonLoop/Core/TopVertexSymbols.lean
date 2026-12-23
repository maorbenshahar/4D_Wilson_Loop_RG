import CoreLean.WilsonLoop.Core.TopVertexBounds
import CoreLean.WilsonLoop.Core.TorusSymbolBounds
import CoreLean.WilsonLoop.Core.VertexFamilyIntegrand
import CoreLean.WilsonLoop.ForMathlib.Analysis.Normed.Operator.FiniteDimension

/-!
# From finite-volume vertex bounds to the top-level symbol

## Main definitions

* `HasBoundedTopFibresAlong` bounds the product of the propagator and vertex constants.
* `HasTopFibreBoundsAlong` gives the finite-volume estimates in `S-prop:top-level`
  (c)–(d) for the four blocks of a determinant. It only tests labels with `2q ≠ 0`.

## Main statements

* `IsVertexFamilyAlong.hasTopVertexBoundsAt` gives `S-eq:top-vertices` on the regular set.
* `IsVertexFamilyAlong.norm_oneLoopSymbol_le` gives `S-eq:top-integral` there.

## Implementation notes

We use the same fundamental chart and real form as `HasVertexSymbolsAlong`. The return
vertex is read on the shifted fibre. The constants survive taking limits, including at
momenta of order two. No common threshold in the amplitude or in the level is needed.

## References

Supplement `S-lem:top-taylor` (iii), `S-prop:top-level` (c)–(e), `S-eq:top-vertices`,
`S-eq:top-integral`.
-/

open Filter Function Representation
open scoped Matrix.Norms.L2Operator Real

noncomputable section

namespace CoreLean.WilsonLoop

section Weights

variable {ι α : Type*} [Fintype ι] (l : Filter α) (K : α → ℕ)

/-- Each singular line in `S-eq:top-integral` gives a scalar symbol off its pole. -/
theorem isTorusSymbolAlong_rpow_momentumDist_add_zsmul {S : Finset ℤ} {k : ℤ} (hk : k ∈ S)
    (s : ℝ) :
    IsTorusSymbolAlong (ι := ι) l K S
      (fun _ q' q ↦ momentumDist (torusMomentum q' + k • torusMomentum q) ^ s)
      fun q p ↦ momentumDist (q + k • p) ^ s where
  periodic_left ℓ hℓ q p := by rw [add_comm q, add_assoc, momentumDist_add_of_mem hℓ]
  periodic_right ℓ hℓ q p := by
    rw [smul_add, ← add_assoc, add_comm _ (k • ℓ),
      momentumDist_add_of_mem ((EuclideanSpace.cubicLattice ι π).zsmul_mem hℓ k)]
  continuousOn := (continuous_momentumDist.comp
    (continuous_fst.add (continuous_snd.const_smul k))).continuousOn.rpow_const fun x hx ↦
      Or.inl (hx.2 k hk).ne'
  eventually_apply_torusMomentum := .of_forall fun _ _ _ _ ↦ rfl

/-- The weight of the second vertex in `S-eq:top-vertices` is a symbol of its grid values. -/
theorem isTorusSymbolAlong_topVertexWeight :
    IsTorusSymbolAlong (ι := ι) l K {-1, 0, 1}
      (fun _ q' q ↦ topVertexWeight (torusMomentum q') (torusMomentum q)) topVertexWeight := by
  have h (k : ℤ) (hk : k ∈ ({-1, 0, 1} : Finset ℤ)) :=
    isTorusSymbolAlong_rpow_momentumDist_add_zsmul (ι := ι) l K hk (-2)
  have h₁ := IsTorusSymbolAlong.const (ι := ι) (l := l) (K := K) {-1, 0, 1} (1 : ℝ)
  unfold topVertexWeight
  simpa only [one_smul, neg_smul, sub_eq_add_neg] using
    (h₁.add (h 1 (by simp))).add (h (-1) (by simp))

end Weights

attribute [local instance] AddAction.prodSnd

variable {D E V' : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup V'] [NormedSpace ℂ V'] [FiniteDimensional ℂ V'] [Fintype D]
  {α : Type*} {K : α → ℕ} [∀ a, NeZero (K a)] {Y V : α → Type*}
  [∀ a, AddAction (Site (K a)) (Y a)] [∀ a, NormedAddCommGroup (V a)]
  [∀ a, NormedSpace ℝ (V a)]

variable (l : Filter α) in
/-- The finite-volume estimates of `S-prop:top-level` (c)–(d) before passing to symbols.
All norms are per cell. The hypothesis `2q ≠ 0` separates the two parts of the real wave
as in `S-lem:top-taylor` (iii). The propagator constant `B` and the vertex constant `C`
transform inversely under a change of units. -/
structure HasTopFibreBoundsAlong (c : ∀ a, AddAction.FundamentalChart (Site (K a)) D (Y a))
    (e : ∀ a, RealForm (V a) (Y a → V'))
    (A : ∀ a, Site (K a) → (Fin 4 × Site (K a) → E) → V a →L[ℝ] V a) (B C : ℝ) : Prop where
  /-- The inverse on an internal line. -/
  propagator : ∀ᶠ a in l, ∀ q : Site (K a), (2 : ℤ) • q ≠ 0 → ∀ q' ∉ AddSubgroup.zmultiples q,
    ‖LinearMap.toContinuousLinearMap (blochFibre (c a) (c a) (planeWave q')
      ((e a).extend (Ring.inverse (A a q 0) : V a →L[ℝ] V a)))‖ ≤
      B * momentumDist (torusMomentum q') ^ (-2 : ℝ)
  /-- The first vertex at the positive frequency. -/
  vertex (ν : Fin 4) (X : E) : ∀ᶠ a in l, ∀ q : Site (K a), (2 : ℤ) • q ≠ 0 →
    ∀ q' ∉ AddSubgroup.zmultiples q,
      ‖LinearMap.toContinuousLinearMap (blochFibre (c a) (c a) (planeWave q')
        (complexVertex (e a) (e a) (A a q) X (planeWaveField q (Pi.single ν 1))))‖ ≤ C * ‖X‖
  /-- The first vertex at the negative frequency. -/
  vertex' (μ : Fin 4) (X : E) : ∀ᶠ a in l, ∀ q : Site (K a), (2 : ℤ) • q ≠ 0 →
    ∀ q' ∉ AddSubgroup.zmultiples q,
      ‖LinearMap.toContinuousLinearMap (blochFibre (c a) (c a) (planeWave q')
        (complexVertex (e a) (e a) (A a q) X (star (planeWaveField q (Pi.single μ 1)))))‖ ≤
        C * ‖X‖
  /-- The mixed second vertex has an inverse square for each shifted line. -/
  vertex₂ (μ ν : Fin 4) (X : E) : ∀ᶠ a in l, ∀ q : Site (K a), (2 : ℤ) • q ≠ 0 →
    ∀ q' ∉ AddSubgroup.zmultiples q,
      ‖LinearMap.toContinuousLinearMap (blochFibre (c a) (c a) (planeWave q')
        (complexVertex₂ (e a) (e a) (A a q) X (star (planeWaveField q (Pi.single μ 1)))
          (planeWaveField q (Pi.single ν 1))))‖ ≤
        C * topVertexWeight (torusMomentum q') (torusMomentum q) * ‖X‖ ^ 2

variable (l : Filter α) in
/-- The product of the two constants controls a determinant in `S-eq:top-integral`.
In fine-lattice units the factors for the Laplacian scale as `L^(2j)` and `L^(-2j)`,
respectively (`Core/LevelOperators.lean`). Only their product must be uniform. -/
def HasBoundedTopFibresAlong (c : ∀ a, AddAction.FundamentalChart (Site (K a)) D (Y a))
    (e : ∀ a, RealForm (V a) (Y a → V'))
    (A : ∀ a, Site (K a) → (Fin 4 × Site (K a) → E) → V a →L[ℝ] V a) (R : ℝ) : Prop :=
  ∃ B C : ℝ, 0 ≤ B ∧ 0 ≤ C ∧ B * C ≤ R ∧ HasTopFibreBoundsAlong l c e A B C

private theorem regular_internal_lines {q p : EuclideanSpace ℝ (Fin 4)}
    (hx : (q, p) ∈ torusSymbolRegularSet {-1, 0, 1}) :
    0 < momentumDist q ∧ 0 < momentumDist (q + p) :=
  ⟨by simpa using hx.2 0 (by simp), by simpa using hx.2 1 (by simp)⟩

namespace IsVertexFamilyAlong

variable [TopologicalSpace (Module.End ℂ (D → V'))] [IsModuleTopology ℂ (Module.End ℂ (D → V'))]
  {l : Filter α} [l.NeBot] {c : ∀ a, AddAction.FundamentalChart (Site (K a)) D (Y a)}
  {e : ∀ a, RealForm (V a) (Y a → V')}
  {ρ : ∀ a, Representation ℝ (Multiplicative (Site (K a))) (V a)}
  {A : ∀ a, Site (K a) → (Fin 4 × Site (K a) → E) → V a →L[ℝ] V a}
  {σ : VertexSymbols E D V' D V'} {B C R : ℝ}

/-- The bounds `S-eq:top-vertices` for the symbols, with the same constant as for finite
volume. The first vertices require only the two lines `q` and `q + p` to be regular. -/
theorem hasTopVertexBoundsAt (h : IsVertexFamilyAlong l c c e e ρ ρ A σ)
    (hK : Tendsto K l atTop) (hb : HasTopFibreBoundsAlong l c e A B C)
    {q p : EuclideanSpace ℝ (Fin 4)} (hx : (q, p) ∈ torusSymbolRegularSet {-1, 0, 1}) :
    σ.HasTopVertexBoundsAt C q p := by
  have hc : Continuous (fun T : Module.End ℂ (D → V') ↦ LinearMap.toContinuousLinearMap T) :=
    continuous_id.toContinuousLinearMap
  have hk : (2 : ℤ) ≠ 0 := by norm_num
  obtain ⟨hq, hp⟩ := regular_internal_lines hx
  constructor
  · intro ν X
    exact ((h.hasVertexSymbols.vertex ν X).map hc).norm_le_of_eventually_zsmul_ne_zero
      (IsTorusSymbolAlong.const _ (C * ‖X‖)) hK hk (hb.vertex ν X) (q := q) (p := p)
      (torusSymbolRegularSet_anti (by simp) hx)
  · intro μ X
    exact ((h.hasVertexSymbols.vertex' μ X).map hc).norm_le_of_eventually_zsmul_ne_zero
      (IsTorusSymbolAlong.const _ (C * ‖X‖)) hK hk (hb.vertex' μ X) (q := q + p) (p := p)
      ⟨hx.1, by simp [hq, hp]⟩
  · intro μ ν X
    have hw := (isTorusSymbolAlong_topVertexWeight (ι := Fin 4) l K).map
      (φ := fun w ↦ C * w * ‖X‖ ^ 2) (by fun_prop)
    exact ((h.hasVertexSymbols.vertex₂ μ ν X).map hc).norm_le_of_eventually_zsmul_ne_zero
      hw hK hk (hb.vertex₂ μ ν X) hx

variable [∀ a, FiniteDimensional ℝ (V a)]

/-- At nonzero internal momentum the inverse symbol has a pole of degree at most two
by the corresponding estimate on the tori (`S-prop:top-level` (c)–(d)). -/
theorem norm_ringInverse_f₀_le (h : IsVertexFamilyAlong l c c e e ρ ρ A σ)
    (hK : Tendsto K l atTop) (hb : HasTopFibreBoundsAlong l c e A B C)
    (hU : ∀ᶠ a in l, ∀ q, IsUnit (A a q 0)) (hs : ∀ q, 0 < momentumDist q → IsUnit (σ.f₀ q))
    {q : EuclideanSpace ℝ (Fin 4)} (hq : 0 < momentumDist q) :
    ‖LinearMap.toContinuousLinearMap (Ring.inverse (σ.f₀ q))‖ ≤ B * momentumDist q ^ (-2 : ℝ) := by
  have hc : Continuous (fun T : Module.End ℂ (D → V') ↦ LinearMap.toContinuousLinearMap T) :=
    continuous_id.toContinuousLinearMap
  have hw := (isTorusSymbolAlong_rpow_momentumDist_add_zsmul (ι := Fin 4) l K
    (S := {0}) (k := 0) (by simp) (-2)).map (φ := fun w ↦ B * w) (by fun_prop)
  simp only [zero_smul, add_zero] at hw
  have hi := (h.isTorusSymbolAlong_blochFibre_extend_ringInverse_zero hU hs).map hc
  exact hi.norm_le_of_eventually_zsmul_ne_zero hw hK (by norm_num : (2 : ℤ) ≠ 0)
    hb.propagator (q := q) (p := q) ⟨hq, by simpa using hq⟩

/-- The bound `S-eq:top-integral` for the symbol of a determinant, uniformly in the
volume and at all regular pairs. Only the dimension of the cell enters the prefactor. -/
theorem norm_oneLoopSymbol_le [FiniteDimensional ℝ E] (h : IsVertexFamilyAlong l c c e e ρ ρ A σ)
    (hK : Tendsto K l atTop) (hb : HasBoundedTopFibresAlong l c e A R)
    (hU : ∀ᶠ a in l, ∀ q, IsUnit (A a q 0)) (hs : ∀ q, 0 < momentumDist q → IsUnit (σ.f₀ q))
    {q p : EuclideanSpace ℝ (Fin 4)} (hx : (q, p) ∈ torusSymbolRegularSet {-1, 0, 1}) :
    ‖oneLoopSymbol (fun r ↦ Ring.inverse (σ.f₀ r)) σ.s₁ σ.s₁' σ.s₂ q p‖ ≤
      4 * Module.finrank ℂ (D → V') * (R + R ^ 2) * topIntegralWeight q p := by
  obtain ⟨B, C, hB, hC, hBC, hb⟩ := hb
  obtain ⟨hq, hp⟩ := regular_internal_lines hx
  have h₀ := h.norm_ringInverse_f₀_le hK hb hU hs hq
  have h₀' := h.norm_ringInverse_f₀_le hK hb hU hs hp
  refine ((h.hasTopVertexBoundsAt hK hb hx).norm_oneLoopSymbol_le
    (s₀ := fun r ↦ Ring.inverse (σ.f₀ r)) hC h₀ h₀').trans ?_
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left
      (add_le_add hBC (pow_le_pow_left₀ (mul_nonneg hB hC) hBC 2)) (by positivity))
    (topIntegralWeight_nonneg q p)

end IsVertexFamilyAlong

end CoreLean.WilsonLoop
