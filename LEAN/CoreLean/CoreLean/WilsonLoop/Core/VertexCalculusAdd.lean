import CoreLean.WilsonLoop.Core.VertexCalculus

/-!
# The vertices of sums of families of maps

Supplement `S-eq:vertex-symbols` and `S-sec:symbols`, "Symbols": the operators of the cosets are
sums of products of local operators, such as `𝐇 + D Dᵀ + Q₀`.  The vertices of a sum of two
families, twice differentiable at `0`, are the sums of their vertices (`complexVertex_add`,
`complexVertex₂_add`), so the symbols of the vertices add (`HasVertexSymbols.add`).  With
`HasVertexSymbols.comp` and `HasVertexSymbols.add_const` (`Core.VertexCalculus`) this is the
calculus of the vertices of the polynomials in the families.

## Main statements

* `complexVertex_add`, `complexVertex₂_add`, `complexVertex_neg`, `complexVertex₂_neg`: the
  vertices of a sum and of a negative.
* `HasVertexSymbols.add`, `HasVertexSymbols.neg`, `HasVertexSymbols.sub`: the symbols of the
  vertices of a sum, a negative and a difference.

## References

* Supplement `S-eq:vertex-symbols`, `S-sec:symbols` ("Symbols").
-/

open Filter Finset Representation

noncomputable section

namespace CoreLean.WilsonLoop

/-! ### The vertices of a sum -/

section Vertex

variable {β E V W V₁ W₁ : Type*} [Fintype β] [DecidableEq β] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W] [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup W₁] [Module ℂ W₁]
  (e : RealForm V V₁) (e' : RealForm W W₁) {F G : (β → E) → V →L[ℝ] W}

/-- **The vertex of first order of a sum** is the sum of the vertices:
`(F + G)~₁[w ⊗ X] = F̃₁[w ⊗ X] + G̃₁[w ⊗ X]`. -/
theorem complexVertex_add (hF : DifferentiableAt ℝ F 0) (hG : DifferentiableAt ℝ G 0) (X : E)
    (w : β → ℂ) :
    complexVertex e e' (fun b ↦ F b + G b) X w =
      complexVertex e e' F X w + complexVertex e e' G X w := by
  simp only [complexVertex_apply, fderiv_fun_add hF hG, add_apply,
    ContinuousLinearMap.toLinearMap_add, map_add, smul_add, sum_add_distrib]

/-- **The vertex of second order of a sum** is the sum of the vertices:
`(F + G)~₂[w ⊗ X, w' ⊗ X] = F̃₂[w ⊗ X, w' ⊗ X] + G̃₂[w ⊗ X, w' ⊗ X]`. -/
theorem complexVertex₂_add (hF : ContDiffAt ℝ 2 F 0) (hG : ContDiffAt ℝ 2 G 0) (X : E)
    (w w' : β → ℂ) :
    complexVertex₂ e e' (fun b ↦ F b + G b) X w w' =
      complexVertex₂ e e' F X w w' + complexVertex₂ e e' G X w w' := by
  simp only [complexVertex₂_apply, fderiv_fderiv_add hF hG, add_apply,
    ContinuousLinearMap.toLinearMap_add, map_add, smul_add, sum_add_distrib]

/-- **The vertex of first order of a negative** is the negative of the vertex. -/
@[simp]
theorem complexVertex_neg (X : E) (w : β → ℂ) :
    complexVertex e e' (fun b ↦ -F b) X w = -complexVertex e e' F X w := by
  simp only [complexVertex_apply, fderiv_fun_neg, neg_apply, ContinuousLinearMap.toLinearMap_neg,
    map_neg, smul_neg, sum_neg_distrib]

/-- **The vertex of second order of a negative** is the negative of the vertex. -/
@[simp]
theorem complexVertex₂_neg (X : E) (w w' : β → ℂ) :
    complexVertex₂ e e' (fun b ↦ -F b) X w w' = -complexVertex₂ e e' F X w w' := by
  have h : fderiv ℝ (fun b ↦ -F b) = fun b ↦ -fderiv ℝ F b := funext fun _ ↦ fderiv_fun_neg
  simp only [complexVertex₂_apply, h, fderiv_fun_neg, neg_apply,
    ContinuousLinearMap.toLinearMap_neg, map_neg, smul_neg, sum_neg_distrib]

end Vertex

/-! ### The symbols of the vertices of a sum -/

section HasVertexSymbols

variable {D D' E V' W' : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [AddCommGroup V'] [Module ℂ V'] [AddCommGroup W'] [Module ℂ W']
  [TopologicalSpace ((D → V') →ₗ[ℂ] (D' → W'))] [ContinuousAdd ((D → V') →ₗ[ℂ] (D' → W'))]
  {Y Y' V W : ℕ+ → Type*} [∀ K : ℕ+, AddAction (Site K) (Y K)]
  [∀ K : ℕ+, AddAction (Site K) (Y' K)]
  [∀ K, NormedAddCommGroup (V K)] [∀ K, NormedSpace ℝ (V K)]
  [∀ K, NormedAddCommGroup (W K)] [∀ K, NormedSpace ℝ (W K)]
  {c : ∀ K : ℕ+, AddAction.FundamentalChart (Site K) D (Y K)}
  {c' : ∀ K : ℕ+, AddAction.FundamentalChart (Site K) D' (Y' K)}
  {e : ∀ K : ℕ+, RealForm (V K) (Y K → V')} {e' : ∀ K : ℕ+, RealForm (W K) (Y' K → W')}

/-- **The symbols of the vertices of a sum** (Supplement `S-eq:vertex-symbols`, `S-sec:symbols`):
if the families `F_K(q)` and `G_K(q)`, twice differentiable at `0`, have vertices with the
symbols `s` and `t` (`HasVertexSymbols`), then the vertices of `b ↦ F(b) + G(b)` have the symbols
`s + t`. -/
theorem HasVertexSymbols.add
    {F G : ∀ K : ℕ+, Site K → (Fin 4 × Site K → E) → V K →L[ℝ] W K}
    (hF₂ : ∀ K q, ContDiffAt ℝ 2 (F K q) 0) (hG₂ : ∀ K q, ContDiffAt ℝ 2 (G K q) 0)
    {s₁ s₁' t₁ t₁' : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) → Fin 4 → E →
      (D → V') →ₗ[ℂ] (D' → W')}
    {s₂ t₂ : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) → Fin 4 → Fin 4 → E →
      (D → V') →ₗ[ℂ] (D' → W')}
    (hvF : HasVertexSymbols c c' e e' F s₁ s₁' s₂)
    (hvG : HasVertexSymbols c c' e e' G t₁ t₁' t₂) :
    HasVertexSymbols c c' e e' (fun K q b ↦ F K q b + G K q b)
      (fun p' p ν X ↦ s₁ p' p ν X + t₁ p' p ν X)
      (fun p' p μ X ↦ s₁' p' p μ X + t₁' p' p μ X)
      (fun p' p μ ν X ↦ s₂ p' p μ ν X + t₂ p' p μ ν X) where
  vertex ν X := ((hvF.vertex ν X).add (hvG.vertex ν X)).congr (fun K q' q ↦ by
    rw [complexVertex_add (e K) (e' K) ((hF₂ K q).differentiableAt (by simp))
      ((hG₂ K q).differentiableAt (by simp)), blochFibre_add]) fun _ _ ↦ rfl
  vertex' μ X := ((hvF.vertex' μ X).add (hvG.vertex' μ X)).congr (fun K q' q ↦ by
    rw [complexVertex_add (e K) (e' K) ((hF₂ K q).differentiableAt (by simp))
      ((hG₂ K q).differentiableAt (by simp)), blochFibre_add]) fun _ _ ↦ rfl
  vertex₂ μ ν X := ((hvF.vertex₂ μ ν X).add (hvG.vertex₂ μ ν X)).congr (fun K q' q ↦ by
    rw [complexVertex₂_add (e K) (e' K) (hF₂ K q) (hG₂ K q), blochFibre_add]) fun _ _ ↦ rfl

omit [ContinuousAdd ((D → V') →ₗ[ℂ] (D' → W'))] in
/-- **The symbols of the vertices of a negative** are the negatives of the symbols. -/
theorem HasVertexSymbols.neg [ContinuousNeg ((D → V') →ₗ[ℂ] (D' → W'))]
    {F : ∀ K : ℕ+, Site K → (Fin 4 × Site K → E) → V K →L[ℝ] W K}
    {s₁ s₁' : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) → Fin 4 → E →
      (D → V') →ₗ[ℂ] (D' → W')}
    {s₂ : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) → Fin 4 → Fin 4 → E →
      (D → V') →ₗ[ℂ] (D' → W')}
    (hvF : HasVertexSymbols c c' e e' F s₁ s₁' s₂) :
    HasVertexSymbols c c' e e' (fun K q b ↦ -F K q b) (fun p' p ν X ↦ -s₁ p' p ν X)
      (fun p' p μ X ↦ -s₁' p' p μ X) (fun p' p μ ν X ↦ -s₂ p' p μ ν X) where
  vertex ν X := (hvF.vertex ν X).neg.congr (fun K q' q ↦ by
    rw [complexVertex_neg, blochFibre_neg]) fun _ _ ↦ rfl
  vertex' μ X := (hvF.vertex' μ X).neg.congr (fun K q' q ↦ by
    rw [complexVertex_neg, blochFibre_neg]) fun _ _ ↦ rfl
  vertex₂ μ ν X := (hvF.vertex₂ μ ν X).neg.congr (fun K q' q ↦ by
    rw [complexVertex₂_neg, blochFibre_neg]) fun _ _ ↦ rfl

/-- **The symbols of the vertices of a difference** (`HasVertexSymbols.add`,
`HasVertexSymbols.neg`): the vertices of `b ↦ F(b) - G(b)` have the symbols `s - t`. -/
theorem HasVertexSymbols.sub [ContinuousNeg ((D → V') →ₗ[ℂ] (D' → W'))]
    {F G : ∀ K : ℕ+, Site K → (Fin 4 × Site K → E) → V K →L[ℝ] W K}
    (hF₂ : ∀ K q, ContDiffAt ℝ 2 (F K q) 0) (hG₂ : ∀ K q, ContDiffAt ℝ 2 (G K q) 0)
    {s₁ s₁' t₁ t₁' : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) → Fin 4 → E →
      (D → V') →ₗ[ℂ] (D' → W')}
    {s₂ t₂ : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) → Fin 4 → Fin 4 → E →
      (D → V') →ₗ[ℂ] (D' → W')}
    (hvF : HasVertexSymbols c c' e e' F s₁ s₁' s₂)
    (hvG : HasVertexSymbols c c' e e' G t₁ t₁' t₂) :
    HasVertexSymbols c c' e e' (fun K q b ↦ F K q b - G K q b)
      (fun p' p ν X ↦ s₁ p' p ν X - t₁ p' p ν X)
      (fun p' p μ X ↦ s₁' p' p μ X - t₁' p' p μ X)
      (fun p' p μ ν X ↦ s₂ p' p μ ν X - t₂ p' p μ ν X) := by
  simpa only [sub_eq_add_neg] using
    hvF.add hF₂ (fun K q ↦ (hG₂ K q).neg) hvG.neg

end HasVertexSymbols

end CoreLean.WilsonLoop
