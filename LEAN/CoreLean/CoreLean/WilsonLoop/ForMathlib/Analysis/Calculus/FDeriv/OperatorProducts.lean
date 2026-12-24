module

public import CoreLean.WilsonLoop.ForMathlib.Analysis.Calculus.FDeriv.Mul
public import CoreLean.WilsonLoop.ForMathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM

/-!
# The derivative of products of families of operators, on a vector

The rules for composites, transposes and inverses of families of operators of real Hilbert spaces,
with the values of the derivatives.  In the derivative of `S N⁻¹ R^*`, for a symmetric `N`, the
operators `S` and `R` occur only next to `N⁻¹`.

## Main statements

* `HasFDerivAt.exists_clm_comp`, `HasFDerivAt.exists_adjoint`,
  `DifferentiableAt.adjoint_comp_self`, `HasFDerivAt.exists_comp_ringInverse_comp_adjoint`.
-/

@[expose] public section

open ContinuousLinearMap

noncomputable section

variable {P E H K : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {x : P}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K]

/-- The derivative of a composite, on a vector. -/
theorem HasFDerivAt.exists_clm_comp {f : P → E →L[ℝ] H} {g : P → H →L[ℝ] K}
    {f' : P →L[ℝ] E →L[ℝ] H} {g' : P →L[ℝ] H →L[ℝ] K} (hg : HasFDerivAt g g' x)
    (hf : HasFDerivAt f f' x) : ∃ h' : P →L[ℝ] E →L[ℝ] K,
      HasFDerivAt (fun y ↦ g y ∘L f y) h' x ∧ ∀ v, h' v = g x ∘L f' v + g' v ∘L f x :=
  ⟨_, hg.clm_comp hf, fun _ ↦ rfl⟩

variable [CompleteSpace E] [CompleteSpace H] [CompleteSpace K]

omit [CompleteSpace K] in
/-- The derivative of the adjoints, on a vector. -/
theorem HasFDerivAt.exists_adjoint {f : P → E →L[ℝ] H} {f' : P →L[ℝ] E →L[ℝ] H}
    (hf : HasFDerivAt f f' x) : ∃ h' : P →L[ℝ] H →L[ℝ] E,
      HasFDerivAt (fun y ↦ adjoint (f y)) h' x ∧ ∀ v, h' v = adjoint (f' v) :=
  ⟨_, (realAdjoint (𝕜 := ℝ) (V := E) (W := H)).hasFDerivAt.comp x hf, fun _ ↦ rfl⟩

omit [CompleteSpace K] in
/-- A square `f^* f` is differentiable where `f` is. -/
theorem DifferentiableAt.adjoint_comp_self {f : P → E →L[ℝ] H} (hf : DifferentiableAt ℝ f x) :
    DifferentiableAt ℝ (fun y ↦ ContinuousLinearMap.adjoint (f y) ∘L f y) x := by
  obtain ⟨_, h₁, -⟩ := hf.hasFDerivAt.exists_adjoint
  obtain ⟨_, h₂, -⟩ := h₁.exists_clm_comp hf.hasFDerivAt
  exact h₂.differentiableAt

omit [CompleteSpace H] in
/-- **The derivative of `S N⁻¹ R^*`** for a symmetric `N`, on a vector, in terms of `S N⁻¹` and
`R N⁻¹`. -/
theorem HasFDerivAt.exists_comp_ringInverse_comp_adjoint {S : P → E →L[ℝ] H} {R : P → E →L[ℝ] K}
    {N : P → E →L[ℝ] E} {S' : P →L[ℝ] E →L[ℝ] H} {R' : P →L[ℝ] E →L[ℝ] K}
    {N' : P →L[ℝ] E →L[ℝ] E} (hS : HasFDerivAt S S' x) (hR : HasFDerivAt R R' x)
    (hN : HasFDerivAt N N' x) (hNs : adjoint (N x) = N x) (hu : IsUnit (N x)) :
    ∃ h' : P →L[ℝ] K →L[ℝ] H,
      HasFDerivAt (fun y ↦ S y ∘L Ring.inverse (N y) ∘L adjoint (R y)) h' x ∧ ∀ v, h' v =
        S' v ∘L adjoint (R x ∘L Ring.inverse (N x)) +
          (S x ∘L Ring.inverse (N x)) ∘L adjoint (R' v) -
          (S x ∘L Ring.inverse (N x)) ∘L N' v ∘L adjoint (R x ∘L Ring.inverse (N x)) := by
  have hG : adjoint (Ring.inverse (N x)) = Ring.inverse (N x) := by
    rw [← star_eq_adjoint, ← Ring.inverse_star, star_eq_adjoint, hNs]
  obtain ⟨h₁, hG₁, hG₂⟩ : ∃ h' : P →L[ℝ] E →L[ℝ] E, HasFDerivAt (fun y ↦ Ring.inverse (N y)) h' x ∧
      ∀ v, h' v = -(Ring.inverse (N x) ∘L N' v ∘L Ring.inverse (N x)) :=
    ⟨_, hN.ringInverse hu, fun _ ↦ rfl⟩
  obtain ⟨_, hR₁, hR₂⟩ := hR.exists_adjoint
  obtain ⟨_, h₂, h₂'⟩ := hG₁.exists_clm_comp hR₁
  obtain ⟨_, h₃, h₃'⟩ := hS.exists_clm_comp h₂
  refine ⟨_, h₃, fun v ↦ ?_⟩
  rw [h₃', h₂', hR₂, hG₂, adjoint_comp, hG]
  simp only [comp_add, comp_neg, neg_comp, comp_assoc]
  abel
