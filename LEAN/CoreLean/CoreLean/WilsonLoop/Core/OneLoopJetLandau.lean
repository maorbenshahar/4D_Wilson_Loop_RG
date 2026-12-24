module

public import CoreLean.WilsonLoop.Core.OneLoopJetGauge

/-!
# The propagator and the minimiser of a level to the first order in the background

Let `Δ_𝖺 = CᵀC + E + D R Dᵀ + QᵀQ` be the operator of the Landau gauge in a background field, `C`
the covariant curvature and `E` the defect of its square, which vanishes at the trivial background.
If the changes of `C`, `D`, `Q`, `P` and `E` have the degree `0`, then so have the propagator
`Δ_𝖺⁻¹` and the minimiser `H = Δ_𝖺⁻¹ Qᵀ (Q Δ_𝖺⁻¹ Qᵀ)⁻¹`, to the first order in the field
(Supplement `S-prop:current-terms`(d)).  At the field `0` bounds of `Δ_𝖺⁻¹`, `C Δ_𝖺⁻¹`,
`R Dᵀ Δ_𝖺⁻¹` and a lower bound of `Q Δ_𝖺⁻¹ Qᵀ` are used.

## Main definitions

* `sumSquares C N T Q`: the operator `CᵀC + N + TᵀT + QᵀQ`.
* `IsOneLoopLandauData`: the operators `C`, `E`, `D`, `Q`, `P` with these bounds.

## Main statements

* `landauProjectionL_square`: `D R Dᵀ = (R Dᵀ)ᵀ R Dᵀ`.
* `isOneLoopJet_ringInverse_sumSquares`: the inverse of a sum of squares.
* `IsOneLoopLandauData.propagator_jet`, `IsOneLoopLandauData.minimiser_jet`.

## References

* Supplement `S-prop:current-terms`(d); Core `def:landau-operators`(ii).
-/

@[expose] public section

open Filter Representation AddAction ContinuousLinearMap

noncomputable section

namespace CoreLean.WilsonLoop

open scoped LinearMap.ModuleTopology InnerProductSpace Topology

attribute [local instance] AddAction.prodSnd

/-- **The gauge-fixing term is a square**, `D R Dᵀ = (R Dᵀ)ᵀ R Dᵀ`, where `Δ'_𝖺` and `P G'² Pᵀ` are
invertible: `R` is a symmetric projection. -/
theorem landauProjectionL_square {𝕜 X Y Z : Type*} [RCLike 𝕜] [NormedAddCommGroup X]
    [InnerProductSpace 𝕜 X] [FiniteDimensional 𝕜 X] [CompleteSpace X] [NormedAddCommGroup Y]
    [InnerProductSpace 𝕜 Y] [FiniteDimensional 𝕜 Y] [CompleteSpace Y] [NormedAddCommGroup Z]
    [InnerProductSpace 𝕜 Z] [FiniteDimensional 𝕜 Z] [CompleteSpace Z] {D : Y →L[𝕜] X}
    {P : Y →L[𝕜] Z} {a : ℝ} (hu : IsUnit (constraintLaplacianL D P a))
    (hP : IsUnit (averageInverseSqL (constraintLaplacianL D P a) P)) :
    D ∘L landauProjectionL D P a ∘L adjoint D =
      adjoint (landauProjectionL D P a ∘L adjoint D) ∘L landauProjectionL D P a ∘L adjoint D := by
  have hs : Function.Surjective (P : Y →ₗ[𝕜] Z) := fun z ↦
    ⟨_, congrFun (congrArg DFunLike.coe (Ring.mul_inverse_cancel _ hP)) z⟩
  have hR := isSymmetricProjection_landauProjection (D := (D : Y →ₗ[𝕜] X)) (a := a)
    (by rw [← coe_constraintLaplacianL]; exact hu.map (toLinearMapRingHom (R₁ := 𝕜) (M₁ := Y))) hs
  rw [← coe_landauProjectionL] at hR
  have hRR : landauProjectionL D P a ∘L landauProjectionL D P a = landauProjectionL D P a :=
    coe_injective hR.isIdempotentElem.eq
  have hRa : adjoint (landauProjectionL D P a) = landauProjectionL D P a :=
    ((eq_adjoint_iff _ _).2 fun x y ↦ hR.isSymmetric x y).symm
  rw [adjoint_comp, adjoint_adjoint, hRa, comp_assoc, ← comp_assoc (landauProjectionL D P a)
    (landauProjectionL D P a), hRR]

variable {D₀ D₁ D₂ D₃ D₄ E E₀ V₀ : Type*} [Fintype D₀] [Fintype D₁] [Fintype D₂] [Fintype D₃]
  [Fintype D₄] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup E₀] [InnerProductSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  [AddCommGroup V₀] [Module ℂ V₀] {α : Type*} {K : α → ℕ} [∀ a, NeZero (K a)]
  {Y₀ Y₁ Y₂ Y₃ Y₄ : α → Type*} [∀ a, Fintype (Y₀ a)] [∀ a, Fintype (Y₁ a)] [∀ a, Fintype (Y₂ a)]
  [∀ a, Fintype (Y₃ a)] [∀ a, Fintype (Y₄ a)]
  [∀ a, AddAction (Site (K a)) (Y₀ a)] [∀ a, AddAction (Site (K a)) (Y₁ a)]
  [∀ a, AddAction (Site (K a)) (Y₂ a)] [∀ a, AddAction (Site (K a)) (Y₃ a)]
  [∀ a, AddAction (Site (K a)) (Y₄ a)]

/-- The sum `CᵀC + N + TᵀT + QᵀQ` of three squares and a defect. -/
def sumSquares {X W Y Z : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W] [NormedAddCommGroup Y]
    [InnerProductSpace ℝ Y] [CompleteSpace Y] [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
    [CompleteSpace Z] (C : X →L[ℝ] W) (N : X →L[ℝ] X) (T : X →L[ℝ] Y) (Q : X →L[ℝ] Z) :
    X →L[ℝ] X :=
  adjoint C ∘L C + N + adjoint T ∘L T + adjoint Q ∘L Q

section SumSquares

variable {X W Y Z : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]

private theorem adjoint_sumSquares_zero [CompleteSpace X] [CompleteSpace W] [CompleteSpace Y]
    [CompleteSpace Z] (C : X →L[ℝ] W) (T : X →L[ℝ] Y) (Q : X →L[ℝ] Z) :
    adjoint (sumSquares C 0 T Q) = sumSquares C 0 T Q := by
  simp only [sumSquares, map_add, adjoint_comp, adjoint_adjoint, map_zero]

private theorem comp_sumSquares_sub [CompleteSpace X] [CompleteSpace W] [CompleteSpace Y]
    [CompleteSpace Z] (G : X →L[ℝ] X) (C C₀ : X →L[ℝ] W) (N : X →L[ℝ] X) (T T₀ : X →L[ℝ] Y)
    (Q Q₀ : X →L[ℝ] Z) :
    G ∘L (adjoint C ∘L C - adjoint C₀ ∘L C₀) ∘L adjoint G + G ∘L N ∘L adjoint G +
        G ∘L (adjoint T ∘L T - adjoint T₀ ∘L T₀) ∘L adjoint G +
        G ∘L (adjoint Q ∘L Q - adjoint Q₀ ∘L Q₀) ∘L adjoint G =
      G ∘L (sumSquares C N T Q - sumSquares C₀ 0 T₀ Q₀) ∘L adjoint G := by
  simp only [sumSquares, comp_add, add_comp, comp_sub, sub_comp, add_zero]
  abel

/-- **The Landau operator is a sum of squares and the defect** where `Δ'_𝖺` and `P G'² Pᵀ` are
invertible. -/
theorem landauOperatorL_eq_sumSquares [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y]
    [FiniteDimensional ℝ Z] {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [CompleteSpace W] {C : X →L[ℝ] W} {N : X →L[ℝ] X} {D : Y →L[ℝ] X}
    {Q : X →L[ℝ] Z} {P : Y →L[ℝ] V} (hu : IsUnit (constraintLaplacianL D P 1))
    (hP : IsUnit (averageInverseSqL (constraintLaplacianL D P 1) P)) :
    landauOperatorL (adjoint C ∘L C + N) D Q P 1 1 =
      sumSquares C N (landauProjectionL D P 1 ∘L adjoint D) Q := by
  rw [landauOperatorL, landauProjectionL_square hu hP, RCLike.ofReal_one, one_smul, sumSquares]

end SumSquares

/-- The constant of the change of a sum of squares between two inverses. -/
def sumSquaresSubConst (M L : ℝ) : ℝ :=
  72 * (M + 6 * M * M) ^ 2 * M + 6 * M * (6 * M * M) + 72 * (M + 6 * M * M) ^ 2 * L +
    72 * (M + 6 * M * M) ^ 2 * (M + M)

/-- The change of the sum of squares between two inverses. -/
private theorem isOneLoopJet_comp_sumSquares_sub {l : Filter α}
    {c₀ : ∀ a, FundamentalChart (Site (K a)) D₀ (Y₀ a)}
    {c₁ : ∀ a, FundamentalChart (Site (K a)) D₁ (Y₁ a)}
    {c₃ : ∀ a, FundamentalChart (Site (K a)) D₃ (Y₃ a)}
    {c₄ : ∀ a, FundamentalChart (Site (K a)) D₄ (Y₄ a)} {e₀ : RealForm E₀ V₀}
    {ρ₀ : ∀ a, Representation ℝ (Multiplicative (Site (K a))) (PiLp 2 fun _ : Y₀ a ↦ E₀)}
    {ρ₁ : ∀ a, Representation ℝ (Multiplicative (Site (K a))) (PiLp 2 fun _ : Y₁ a ↦ E₀)}
    {ρ₃ : ∀ a, Representation ℝ (Multiplicative (Site (K a))) (PiLp 2 fun _ : Y₃ a ↦ E₀)}
    {ρ₄ : ∀ a, Representation ℝ (Multiplicative (Site (K a))) (PiLp 2 fun _ : Y₄ a ↦ E₀)}
    {C : ∀ a, Site (K a) → (Fin 4 × Site (K a) → E) →
      PiLp 2 (fun _ : Y₁ a ↦ E₀) →L[ℝ] PiLp 2 fun _ : Y₃ a ↦ E₀}
    {N : ∀ a, Site (K a) → (Fin 4 × Site (K a) → E) →
      PiLp 2 (fun _ : Y₁ a ↦ E₀) →L[ℝ] PiLp 2 fun _ : Y₁ a ↦ E₀}
    {T : ∀ a, Site (K a) → (Fin 4 × Site (K a) → E) →
      PiLp 2 (fun _ : Y₁ a ↦ E₀) →L[ℝ] PiLp 2 fun _ : Y₀ a ↦ E₀}
    {Q : ∀ a, Site (K a) → (Fin 4 × Site (K a) → E) →
      PiLp 2 (fun _ : Y₁ a ↦ E₀) →L[ℝ] PiLp 2 fun _ : Y₄ a ↦ E₀}
    {G : ∀ a, Site (K a) → PiLp 2 (fun _ : Y₁ a ↦ E₀) →L[ℝ] PiLp 2 fun _ : Y₁ a ↦ E₀} {M L : ℝ}
    [FiniteDimensional ℝ E]
    (hN0 : ∀ a q, N a q 0 = 0) (hG' : ∀ a q, adjoint (G a q) = G a q)
    (hG₀ : IsOneLoopVertexFamily (E := E) l c₁ c₁ e₀ e₀ ρ₁ ρ₁ (fun a q _ ↦ G a q) 0 0 M)
    (hCG : IsOneLoopVertexFamily (E := E) l c₁ c₃ e₀ e₀ ρ₁ ρ₃ (fun a q _ ↦ C a q 0 ∘L G a q) 0 0 M)
    (hTG : IsOneLoopVertexFamily (E := E) l c₁ c₀ e₀ e₀ ρ₁ ρ₀ (fun a q _ ↦ T a q 0 ∘L G a q) 0 0 M)
    (hC : IsOneLoopJet l c₁ c₃ e₀ e₀ ρ₁ ρ₃ (fun a q B ↦ C a q B - C a q 0) 0 0 M)
    (hT : IsOneLoopJet l c₁ c₀ e₀ e₀ ρ₁ ρ₀ (fun a q B ↦ T a q B - T a q 0) 0 0 L)
    (hQ : IsOneLoopJet l c₁ c₄ e₀ e₀ ρ₁ ρ₄ Q 0 0 M)
    (hN : IsOneLoopJet l c₁ c₁ e₀ e₀ ρ₁ ρ₁ N 0 0 M) :
    IsOneLoopJet l c₁ c₁ e₀ e₀ ρ₁ ρ₁ (fun a q B ↦ G a q ∘L (sumSquares (C a q B) (N a q B) (T a q B)
      (Q a q B) - sumSquares (C a q 0) (N a q 0) (T a q 0) (Q a q 0)) ∘L adjoint (G a q)) 0 0
        (sumSquaresSubConst M L) := by
  have hM := hG₀.nonneg
  have hle : M ≤ M + 6 * M * M := by nlinarith [mul_nonneg hM hM]
  have hle' : 6 * M * M ≤ M + 6 * M * M := by linarith
  have hQ0 : IsOneLoopVertexFamily (E := E) l c₁ c₄ e₀ e₀ ρ₁ ρ₄ (fun a q _ ↦ Q a q 0) 0 0 M := by
    obtain ⟨A, hA, h0, -⟩ := id hQ
    exact hA.apply_zero.congr fun a q _ ↦ (h0 a q).symm
  have hGC := hCG.adjoint.congr (B := fun a q _ ↦ G a q ∘L adjoint (C a q 0)) fun a q _ ↦ by
    rw [adjoint_comp, hG']
  have hGT := hTG.adjoint.congr (B := fun a q _ ↦ G a q ∘L adjoint (T a q 0)) fun a q _ ↦ by
    rw [adjoint_comp, hG']
  have hGQ := (hG₀.comp hQ0.adjoint le_rfl le_rfl (add_zero 0)).mono hle'
  have hG₁ := hG₀.mono hle
  have h₁ := IsOneLoopJet.comp_square_sub (w := 0) hG₁ hG₁ (hGC.mono hle) (hGC.mono hle) hC le_rfl
    le_rfl le_rfl le_rfl (by simp) (by simp)
  have h₂ := IsOneLoopJet.comp_square_sub (w := 0) hG₁ hG₁ (hGT.mono hle) (hGT.mono hle) hT le_rfl
    le_rfl le_rfl le_rfl (by simp) (by simp)
  have h₃ := IsOneLoopJet.comp_square_sub (w := 0) hG₁ hG₁ hGQ hGQ hQ.sub_apply_zero le_rfl
    le_rfl le_rfl le_rfl (by simp) (by simp)
  have h₄ := hG₀.isOneLoopJet.comp (hN.comp hG₀.adjoint.isOneLoopJet le_rfl le_rfl (add_zero 0))
    le_rfl le_rfl (add_zero 0)
  exact (((h₁.add h₄).add h₂).add h₃).congr fun a q B ↦ by
    rw [hN0]
    exact comp_sumSquares_sub _ _ _ _ _ _ _ _

/-- **The inverse of a sum of squares `CᵀC + N + TᵀT + QᵀQ` to the first order in the field**
(Supplement `S-prop:current-terms`(d)), for a defect `N` with `N(0) = 0`: at the field `0` bounds of
the inverse `G`, of `C G` and of `T G` are used, and otherwise the changes of `C` and `T`. -/
theorem isOneLoopJet_ringInverse_sumSquares {l : Filter α}
    {c₀ : ∀ a, FundamentalChart (Site (K a)) D₀ (Y₀ a)}
    {c₁ : ∀ a, FundamentalChart (Site (K a)) D₁ (Y₁ a)}
    {c₃ : ∀ a, FundamentalChart (Site (K a)) D₃ (Y₃ a)}
    {c₄ : ∀ a, FundamentalChart (Site (K a)) D₄ (Y₄ a)} {e₀ : RealForm E₀ V₀}
    {ρ₀ : ∀ a, Representation ℝ (Multiplicative (Site (K a))) (PiLp 2 fun _ : Y₀ a ↦ E₀)}
    {ρ₁ : ∀ a, Representation ℝ (Multiplicative (Site (K a))) (PiLp 2 fun _ : Y₁ a ↦ E₀)}
    {ρ₃ : ∀ a, Representation ℝ (Multiplicative (Site (K a))) (PiLp 2 fun _ : Y₃ a ↦ E₀)}
    {ρ₄ : ∀ a, Representation ℝ (Multiplicative (Site (K a))) (PiLp 2 fun _ : Y₄ a ↦ E₀)}
    {C : ∀ a, Site (K a) → (Fin 4 × Site (K a) → E) →
      PiLp 2 (fun _ : Y₁ a ↦ E₀) →L[ℝ] PiLp 2 fun _ : Y₃ a ↦ E₀}
    {N : ∀ a, Site (K a) → (Fin 4 × Site (K a) → E) →
      PiLp 2 (fun _ : Y₁ a ↦ E₀) →L[ℝ] PiLp 2 fun _ : Y₁ a ↦ E₀}
    {T : ∀ a, Site (K a) → (Fin 4 × Site (K a) → E) →
      PiLp 2 (fun _ : Y₁ a ↦ E₀) →L[ℝ] PiLp 2 fun _ : Y₀ a ↦ E₀}
    {Q : ∀ a, Site (K a) → (Fin 4 × Site (K a) → E) →
      PiLp 2 (fun _ : Y₁ a ↦ E₀) →L[ℝ] PiLp 2 fun _ : Y₄ a ↦ E₀}
    {G : ∀ a, Site (K a) → PiLp 2 (fun _ : Y₁ a ↦ E₀) →L[ℝ] PiLp 2 fun _ : Y₁ a ↦ E₀} {M L : ℝ}
    [FiniteDimensional ℝ E]
    (hN0 : ∀ a q, N a q 0 = 0)
    (hu : ∀ a q, IsUnit (sumSquares (C a q 0) (N a q 0) (T a q 0) (Q a q 0)))
    (hG : ∀ a q, G a q = Ring.inverse (sumSquares (C a q 0) (N a q 0) (T a q 0) (Q a q 0)))
    (hG₀ : IsOneLoopVertexFamily (E := E) l c₁ c₁ e₀ e₀ ρ₁ ρ₁ (fun a q _ ↦ G a q) 0 0 M)
    (hCG : IsOneLoopVertexFamily (E := E) l c₁ c₃ e₀ e₀ ρ₁ ρ₃ (fun a q _ ↦ C a q 0 ∘L G a q) 0 0 M)
    (hTG : IsOneLoopVertexFamily (E := E) l c₁ c₀ e₀ e₀ ρ₁ ρ₀ (fun a q _ ↦ T a q 0 ∘L G a q) 0 0 M)
    (hC : IsOneLoopJet l c₁ c₃ e₀ e₀ ρ₁ ρ₃ (fun a q B ↦ C a q B - C a q 0) 0 0 M)
    (hT : IsOneLoopJet l c₁ c₀ e₀ e₀ ρ₁ ρ₀ (fun a q B ↦ T a q B - T a q 0) 0 0 L)
    (hQ : IsOneLoopJet l c₁ c₄ e₀ e₀ ρ₁ ρ₄ Q 0 0 M)
    (hN : IsOneLoopJet l c₁ c₁ e₀ e₀ ρ₁ ρ₁ N 0 0 M) :
    IsOneLoopJet l c₁ c₁ e₀ e₀ ρ₁ ρ₁ (fun a q B ↦
      Ring.inverse (sumSquares (C a q B) (N a q B) (T a q B) (Q a q B))) 0 0
        (M + (6 * (M + M) * M + 6 * M * (M + M) + sumSquaresSubConst M L)) := by
  have hs (a q) : adjoint (sumSquares (C a q 0) (N a q 0) (T a q 0) (Q a q 0)) =
      sumSquares (C a q 0) (N a q 0) (T a q 0) (Q a q 0) := by
    rw [hN0]
    exact adjoint_sumSquares_zero _ _ _
  have hG' (a q) : adjoint (G a q) = G a q := by
    rw [hG, ← star_eq_adjoint, ← Ring.inverse_star, star_eq_adjoint, hs]
  refine IsOneLoopJet.ringInverse_of_sub hs (.of_forall hu) ?_ hG hG₀
    (isOneLoopJet_comp_sumSquares_sub hN0 hG' hG₀ hCG hTG hC hT hQ hN)
  filter_upwards [hC.eventually_differentiableAt, hT.eventually_differentiableAt,
    hQ.eventually_differentiableAt, hN.eventually_differentiableAt] with a hC hT hQ hN q
  have hC' : DifferentiableAt ℝ (C a q) 0 := by simpa using (hC q).add_const (C a q 0)
  have hT' : DifferentiableAt ℝ (T a q) 0 := by simpa using (hT q).add_const (T a q 0)
  exact ((hC'.adjoint_comp_self.add (hN q)).add hT'.adjoint_comp_self).add (hQ q).adjoint_comp_self

/-- **The operators of the Landau gauge with uniform bounds to the first order in the field**
(Supplement `S-prop:current-terms`(d)): `D`, `P` as in `IsOneLoopGaugeData`, a map `C` to the
`2`-forms, the average `Q`, and a defect `N` which vanishes at the field `0`.  The norms of `C` and
`D` themselves are not bounded. -/
structure IsOneLoopLandauData (l : Filter α)
    (c₀ : ∀ a, FundamentalChart (Site (K a)) D₀ (Y₀ a))
    (c₁ : ∀ a, FundamentalChart (Site (K a)) D₁ (Y₁ a))
    (c₂ : ∀ a, FundamentalChart (Site (K a)) D₂ (Y₂ a))
    (c₃ : ∀ a, FundamentalChart (Site (K a)) D₃ (Y₃ a))
    (c₄ : ∀ a, FundamentalChart (Site (K a)) D₄ (Y₄ a)) (e₀ : RealForm E₀ V₀)
    (ρ₀ : ∀ a, Representation ℝ (Multiplicative (Site (K a))) (PiLp 2 fun _ : Y₀ a ↦ E₀))
    (ρ₁ : ∀ a, Representation ℝ (Multiplicative (Site (K a))) (PiLp 2 fun _ : Y₁ a ↦ E₀))
    (ρ₂ : ∀ a, Representation ℝ (Multiplicative (Site (K a))) (PiLp 2 fun _ : Y₂ a ↦ E₀))
    (ρ₃ : ∀ a, Representation ℝ (Multiplicative (Site (K a))) (PiLp 2 fun _ : Y₃ a ↦ E₀))
    (ρ₄ : ∀ a, Representation ℝ (Multiplicative (Site (K a))) (PiLp 2 fun _ : Y₄ a ↦ E₀))
    (C : ∀ a, Site (K a) → (Fin 4 × Site (K a) → E) →
      PiLp 2 (fun _ : Y₁ a ↦ E₀) →L[ℝ] PiLp 2 fun _ : Y₃ a ↦ E₀)
    (N : ∀ a, Site (K a) → (Fin 4 × Site (K a) → E) →
      PiLp 2 (fun _ : Y₁ a ↦ E₀) →L[ℝ] PiLp 2 fun _ : Y₁ a ↦ E₀)
    (D : ∀ a, Site (K a) → (Fin 4 × Site (K a) → E) →
      PiLp 2 (fun _ : Y₀ a ↦ E₀) →L[ℝ] PiLp 2 fun _ : Y₁ a ↦ E₀)
    (Q : ∀ a, Site (K a) → (Fin 4 × Site (K a) → E) →
      PiLp 2 (fun _ : Y₁ a ↦ E₀) →L[ℝ] PiLp 2 fun _ : Y₄ a ↦ E₀)
    (P : ∀ a, Site (K a) → (Fin 4 × Site (K a) → E) →
      PiLp 2 (fun _ : Y₀ a ↦ E₀) →L[ℝ] PiLp 2 fun _ : Y₂ a ↦ E₀) (γ M : ℝ) : Prop where
  gauge : IsOneLoopGaugeData l c₀ c₁ c₂ e₀ ρ₀ ρ₁ ρ₂ D P γ M
  defect_zero : ∀ a q, N a q 0 = 0
  isUnit : ∀ a q, IsUnit (landauOperatorL (adjoint (C a q 0) ∘L C a q 0 + N a q 0) (D a q 0)
    (Q a q 0) (P a q 0) 1 1)
  /-- `Q Δ_𝖺⁻¹ Qᵀ` is bounded below. -/
  averageCovariance_ge : ∀ a q f, γ * ‖f‖ ^ 2 ≤ ⟪f, averageCovarianceL (landauOperatorL
    (adjoint (C a q 0) ∘L C a q 0 + N a q 0) (D a q 0) (Q a q 0) (P a q 0) 1 1) (Q a q 0) f⟫_ℝ
  curvature_sub : IsOneLoopJet l c₁ c₃ e₀ e₀ ρ₁ ρ₃ (fun a q B ↦ C a q B - C a q 0) 0 0 M
  defect : IsOneLoopJet l c₁ c₁ e₀ e₀ ρ₁ ρ₁ N 0 0 M
  average : IsOneLoopJet l c₁ c₄ e₀ e₀ ρ₁ ρ₄ Q 0 0 M
  /-- `Δ_𝖺⁻¹`. -/
  propagator : IsOneLoopVertexFamily (E := E) l c₁ c₁ e₀ e₀ ρ₁ ρ₁ (fun a q _ ↦ Ring.inverse
    (landauOperatorL (adjoint (C a q 0) ∘L C a q 0 + N a q 0) (D a q 0) (Q a q 0) (P a q 0) 1 1))
      0 0 M
  /-- `C Δ_𝖺⁻¹`. -/
  curvature_comp_propagator : IsOneLoopVertexFamily (E := E) l c₁ c₃ e₀ e₀ ρ₁ ρ₃ (fun a q _ ↦
    C a q 0 ∘L Ring.inverse (landauOperatorL (adjoint (C a q 0) ∘L C a q 0 + N a q 0) (D a q 0)
      (Q a q 0) (P a q 0) 1 1)) 0 0 M
  /-- `R Dᵀ Δ_𝖺⁻¹`. -/
  divergence_comp_propagator : IsOneLoopVertexFamily (E := E) l c₁ c₀ e₀ e₀ ρ₁ ρ₀ (fun a q _ ↦
    (landauProjectionL (D a q 0) (P a q 0) 1 ∘L adjoint (D a q 0)) ∘L Ring.inverse
      (landauOperatorL (adjoint (C a q 0) ∘L C a q 0 + N a q 0) (D a q 0) (Q a q 0) (P a q 0)
        1 1)) 0 0 M

/-- The constant of `Δ_𝖺⁻¹` to the first order. -/
def landauPropagatorConst (γ M : ℝ) : ℝ :=
  M + (6 * (M + M) * M + 6 * M * (M + M) +
    sumSquaresSubConst M (M + (gaugeReductionJetConst γ M + gaugeReductionJetConst γ M)))

/-- The constant of the minimiser to the first order. -/
def minimiserJetConst (γ M : ℝ) : ℝ :=
  let g := landauPropagatorConst γ M
  let m := 6 * M * (6 * g * M)
  6 * (6 * g * M) * (coerciveInverseConst γ m + 4 * coerciveInverseConst γ m ^ 2 * m +
    16 * coerciveInverseConst γ m ^ 3 * m ^ 2)

namespace IsOneLoopLandauData

variable {l : Filter α} {c₀ : ∀ a, FundamentalChart (Site (K a)) D₀ (Y₀ a)}
  {c₁ : ∀ a, FundamentalChart (Site (K a)) D₁ (Y₁ a)}
  {c₂ : ∀ a, FundamentalChart (Site (K a)) D₂ (Y₂ a)}
  {c₃ : ∀ a, FundamentalChart (Site (K a)) D₃ (Y₃ a)}
  {c₄ : ∀ a, FundamentalChart (Site (K a)) D₄ (Y₄ a)} {e₀ : RealForm E₀ V₀}
  {ρ₀ : ∀ a, Representation ℝ (Multiplicative (Site (K a))) (PiLp 2 fun _ : Y₀ a ↦ E₀)}
  {ρ₁ : ∀ a, Representation ℝ (Multiplicative (Site (K a))) (PiLp 2 fun _ : Y₁ a ↦ E₀)}
  {ρ₂ : ∀ a, Representation ℝ (Multiplicative (Site (K a))) (PiLp 2 fun _ : Y₂ a ↦ E₀)}
  {ρ₃ : ∀ a, Representation ℝ (Multiplicative (Site (K a))) (PiLp 2 fun _ : Y₃ a ↦ E₀)}
  {ρ₄ : ∀ a, Representation ℝ (Multiplicative (Site (K a))) (PiLp 2 fun _ : Y₄ a ↦ E₀)}
  {C : ∀ a, Site (K a) → (Fin 4 × Site (K a) → E) →
    PiLp 2 (fun _ : Y₁ a ↦ E₀) →L[ℝ] PiLp 2 fun _ : Y₃ a ↦ E₀}
  {N : ∀ a, Site (K a) → (Fin 4 × Site (K a) → E) →
    PiLp 2 (fun _ : Y₁ a ↦ E₀) →L[ℝ] PiLp 2 fun _ : Y₁ a ↦ E₀}
  {D : ∀ a, Site (K a) → (Fin 4 × Site (K a) → E) →
    PiLp 2 (fun _ : Y₀ a ↦ E₀) →L[ℝ] PiLp 2 fun _ : Y₁ a ↦ E₀}
  {Q : ∀ a, Site (K a) → (Fin 4 × Site (K a) → E) →
    PiLp 2 (fun _ : Y₁ a ↦ E₀) →L[ℝ] PiLp 2 fun _ : Y₄ a ↦ E₀}
  {P : ∀ a, Site (K a) → (Fin 4 × Site (K a) → E) →
    PiLp 2 (fun _ : Y₀ a ↦ E₀) →L[ℝ] PiLp 2 fun _ : Y₂ a ↦ E₀} {γ M : ℝ}
  [FiniteDimensional ℝ E]
  (h : IsOneLoopLandauData l c₀ c₁ c₂ c₃ c₄ e₀ ρ₀ ρ₁ ρ₂ ρ₃ ρ₄ C N D Q P γ M)
  [l.NeBot] (hK : Tendsto K l atTop)
include h

omit [FiniteDimensional ℝ E] [l.NeBot] in
/-- `P G'² Pᵀ` is invertible at the field `0`. -/
private theorem isUnit_averageInverseSq (a q) : IsUnit (averageInverseSqL
    (constraintLaplacianL (D a q 0) (P a q 0) 1) (P a q 0)) :=
  ContinuousLinearMap.isUnit_of_forall_mul_sq_le_re_inner (𝕜 := ℝ) h.gauge.pos
    (h.gauge.averageInverseSq_ge a q)

include hK

/-- **The propagator `Δ_𝖺⁻¹` to the first order in the field** (Supplement
`S-prop:current-terms`(d); Core `def:landau-operators`(ii)). -/
theorem propagator_jet : IsOneLoopJet l c₁ c₁ e₀ e₀ ρ₁ ρ₁ (fun a q B ↦ Ring.inverse
    (landauOperatorL (adjoint (C a q B) ∘L C a q B + N a q B) (D a q B) (Q a q B) (P a q B) 1 1))
      0 0 (landauPropagatorConst γ M) := by
  have h0 (a q) := landauOperatorL_eq_sumSquares (C := C a q 0) (N := N a q 0) (Q := Q a q 0)
    (h.gauge.isUnit a q) (h.isUnit_averageInverseSq a q)
  have key := isOneLoopJet_ringInverse_sumSquares (C := C) (N := N) (Q := Q)
    (T := fun a q B ↦ landauProjectionL (D a q B) (P a q B) 1 ∘L adjoint (D a q B))
    (G := fun a q ↦ Ring.inverse (landauOperatorL (adjoint (C a q 0) ∘L C a q 0 + N a q 0)
      (D a q 0) (Q a q 0) (P a q 0) 1 1)) h.defect_zero (fun a q ↦ by
        rw [← h0]
        exact h.isUnit a q)
    (fun a q ↦ congrArg Ring.inverse (h0 a q)) h.propagator h.curvature_comp_propagator
    h.divergence_comp_propagator h.curvature_sub (h.gauge.landauProjection_comp_adjoint_sub hK)
    h.average h.defect
  refine key.congr_of_eventuallyEq (fun a q ↦ congrArg Ring.inverse (h0 a q)) ?_
  filter_upwards [h.gauge.eventually_isUnit] with a ha q
  exact (ha q).mono fun B hB ↦ congrArg Ring.inverse (landauOperatorL_eq_sumSquares hB.1 hB.2)

/-- **The minimiser `Δ_𝖺⁻¹ Qᵀ (Q Δ_𝖺⁻¹ Qᵀ)⁻¹` to the first order in the field** (Supplement
`S-prop:current-terms`(d); Core `def:landau-operators`(ii)). -/
theorem minimiser_jet : IsOneLoopJet l c₄ c₁ e₀ e₀ ρ₄ ρ₁ (fun a q B ↦ minimiserL
    (landauOperatorL (adjoint (C a q B) ∘L C a q B + N a q B) (D a q B) (Q a q B) (P a q B) 1 1)
      (Q a q B)) 0 0 (minimiserJetConst γ M) := by
  have hG := (h.propagator_jet hK).comp h.average.adjoint le_rfl le_rfl (add_zero 0)
  have hS := (h.average.comp hG le_rfl le_rfl (add_zero 0)).ringInverse_of_coercive hK h.gauge.pos
    (.of_forall fun a q ↦ h.averageCovariance_ge a q)
  exact (hG.comp hS le_rfl le_rfl (add_zero 0)).congr fun _ _ _ ↦ by
    rw [minimiserL, averageCovarianceL, comp_assoc]

end IsOneLoopLandauData

end CoreLean.WilsonLoop
