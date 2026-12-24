module

public import CoreLean.WilsonLoop.Core.TorusFibreSymbol
public import CoreLean.WilsonLoop.Core.VertexChainRule

/-!
# The fibres of the vertices at the Bloch waves at every pair of labels

Supplement `S-sec:symbols` ("Symbols"), `S-eq:vertex-symbols`, `S-lem:top-taylor` (i).  The
symbols of the vertices of a family `G_a(q)` of maps of a field `z` at the Bloch waves
(`HasBlochVertexSymbolsAlong`) are read, as the one-loop integrands are, only at the labels
`q ≠ 0`, `q' ∉ ℤq` off their singular points.  The second derivatives of the maps built from the
operators of the levels by composites, adjoints and inverses (the projection
`Π(X) = 1 - Q(X)ᵀ(Q(X)Q(X)ᵀ)⁻¹Q(X)` of the criticality map `F₂ = ΠJ`) also need the fibres of
the vertices at the labels `q' ∈ ℤq`: `DΠ(0)[ψ_{-q}u](DJ(0)ψ_q u')` is the fibre at `q' = q` of
the vertex of `Π` at the Bloch wave of `-q`.  For the local operators and their composites,
adjoints and fibrewise inverses (where the inverted symbol is invertible at every momentum), these
fibres have symbols continuous everywhere, the same at every pair of labels.

This file names that data: the vertices of `G` at the Bloch waves of `q`, `-q` and `0`, and of
second order at those of `-q` and `q`, have **fibre symbols** (`IsTorusFibreSymbolAlong`)
`g₁(p', p)`, `g₁'(p', p)`, `g₁₀(p')`, `g₂(p', p)` (`HasBlochVertexFibresAlong`).  They are symbols
of the vertices with their singular points
(`HasBlochVertexFibresAlong.toHasBlochVertexSymbolsAlong`), so the chain rule for the symbols of
the vertices (`HasBlochVertexSymbolsAlong.hasVertexSymbolsAlong_comp`) applies to them unchanged.

## Main definitions

* `HasBlochVertexFibresAlong l c c' cz e e' ez G g₁ g₁' g₁₀ g₂`: the fibres of the vertices of `G`
  at the Bloch waves have the fibre symbols `g₁`, `g₁'`, `g₁₀`, `g₂` at every pair of labels.

## Main statements

* `HasBlochVertexFibresAlong.toHasBlochVertexSymbolsAlong`: fibre symbols of the vertices are
  symbols of the vertices.
* `complexDerivMap_congr_of_eventuallyEq`, `complexDeriv₂Map_congr_of_eventuallyEq`,
  `HasBlochVertexFibresAlong.congr'`: maps which agree near `0` have the same vertices.

## Implementation notes

* The rules of the calculus of the vertices (composites, inverses) are to be proved once, for the
  vertices read through any `IsTorusSymbolOn`, and not again for the fibre symbols.
* `complexDerivMap_congr_of_eventuallyEq` and `complexDeriv₂Map_congr_of_eventuallyEq` are about
  the derivatives of `Core/VertexChainRule.lean` and belong next to `complexDerivMap` and
  `complexDeriv₂Map` there; they are here to leave that file, with its many dependents, untouched.

## References

* Supplement (`BALABAN_SUPPLEMENT.tex`) `S-sec:symbols` ("Symbols"), `S-eq:vertex-symbols`,
  `S-lem:top-taylor` (i).
-/

@[expose] public section

open Filter Function Representation AddAction

noncomputable section

namespace CoreLean.WilsonLoop

variable {D D' Dz V' W' Z' : Type*} [AddCommGroup V'] [Module ℂ V'] [AddCommGroup W'] [Module ℂ W']
  [AddCommGroup Z'] [Module ℂ Z'] [TopologicalSpace ((D → V') →ₗ[ℂ] (D' → W'))]
  {α : Type*} {K : α → ℕ} [∀ a, NeZero (K a)] {Y Y' Yz V W Z : α → Type*}
  [∀ a, AddAction (Site (K a)) (Y a)] [∀ a, AddAction (Site (K a)) (Y' a)]
  [∀ a, AddAction (Site (K a)) (Yz a)]
  [∀ a, NormedAddCommGroup (V a)] [∀ a, NormedSpace ℝ (V a)] [∀ a, NormedAddCommGroup (W a)]
  [∀ a, NormedSpace ℝ (W a)] [∀ a, NormedAddCommGroup (Z a)] [∀ a, NormedSpace ℝ (Z a)]

variable (l : Filter α) (c : ∀ a, FundamentalChart (Site (K a)) D (Y a))
  (c' : ∀ a, FundamentalChart (Site (K a)) D' (Y' a))
  (cz : ∀ a, FundamentalChart (Site (K a)) Dz (Yz a))
  (e : ∀ a, RealForm (V a) (Y a → V')) (e' : ∀ a, RealForm (W a) (Y' a → W'))
  (ez : ∀ a, RealForm (Z a) (Yz a → Z'))

/-- **The fibres of the vertices of a family of maps of a field `z` at the Bloch waves have fibre
symbols along `l`** (Supplement `S-sec:symbols`, "Symbols", `S-eq:vertex-symbols`): at every pair
of labels `q'`, `q`, the fibres at the plane wave of `q'` of the derivative of first order of
`G_a(q)` at `0`, at the Bloch waves of `q`, `-q` and `0` with the values `u` on the cell, and of
the derivative of second order at the Bloch waves of `-q` and `q`, are the fibre symbols
(`IsTorusFibreSymbolAlong`), continuous and periodic, `g₁(p', p) u`, `g₁'(p', p) u`, `g₁₀(p') u`
and `g₂(p', p) u u'` at the momenta of the labels.

This is `HasBlochVertexSymbolsAlong` without its singular points, read at the labels `q = 0` and
`q' ∈ ℤq` as well (`toHasBlochVertexSymbolsAlong`). -/
structure HasBlochVertexFibresAlong (G : ∀ a, Site (K a) → Z a → V a →L[ℝ] W a)
    (g₁ g₁' : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) →
      (Dz → Z') →ₗ[ℂ] (D → V') →ₗ[ℂ] (D' → W'))
    (g₁₀ : EuclideanSpace ℝ (Fin 4) → (Dz → Z') →ₗ[ℂ] (D → V') →ₗ[ℂ] (D' → W'))
    (g₂ : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) →
      (Dz → Z') →ₗ[ℂ] (Dz → Z') →ₗ[ℂ] (D → V') →ₗ[ℂ] (D' → W')) : Prop where
  /-- The vertices at the Bloch waves of `q` have the fibre symbols `g₁`. -/
  vertex : ∀ u, IsTorusFibreSymbolAlong l K (fun a q' q ↦ blochFibre (c a) (c' a) (planeWave q')
    (complexDerivMap (ez a) (e a) (e' a) (G a q) (blochWave (cz a) (planeWave q) u)))
      fun p' p ↦ g₁ p' p u
  /-- The vertices at the Bloch waves of `-q` have the fibre symbols `g₁'`. -/
  vertex' : ∀ u, IsTorusFibreSymbolAlong l K (fun a q' q ↦ blochFibre (c a) (c' a)
    (planeWave q') (complexDerivMap (ez a) (e a) (e' a) (G a q)
      (blochWave (cz a) (planeWave (-q)) u))) fun p' p ↦ g₁' p' p u
  /-- The vertices at the Bloch waves of `0` have the fibre symbols `g₁₀`. -/
  vertex₀ : ∀ u, IsTorusFibreSymbolAlong l K (fun a q' q ↦ blochFibre (c a) (c' a)
    (planeWave q') (complexDerivMap (ez a) (e a) (e' a) (G a q)
      (blochWave (cz a) (planeWave 0) u))) fun p' _ ↦ g₁₀ p' u
  /-- The vertices of second order at the Bloch waves of `-q` and `q` have the fibre symbols
  `g₂`. -/
  vertex₂ : ∀ u u', IsTorusFibreSymbolAlong l K (fun a q' q ↦ blochFibre (c a) (c' a)
    (planeWave q') (complexDeriv₂Map (ez a) (e a) (e' a) (G a q)
      (blochWave (cz a) (planeWave (-q)) u) (blochWave (cz a) (planeWave q) u')))
      fun p' p ↦ g₂ p' p u u'

/-! ### Families which agree near `0` -/

section Congr

variable {Z₀ Vz₀ V₀ W₀ V₁ W₁ : Type*} [NormedAddCommGroup Z₀] [NormedSpace ℝ Z₀]
  [AddCommGroup Vz₀] [Module ℂ Vz₀] [NormedAddCommGroup V₀] [NormedSpace ℝ V₀]
  [NormedAddCommGroup W₀] [NormedSpace ℝ W₀] [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup W₁]
  [Module ℂ W₁] (ez₀ : RealForm Z₀ Vz₀) (e₀ : RealForm V₀ V₁) (e₀' : RealForm W₀ W₁)
  {G₀ G₀' : Z₀ → V₀ →L[ℝ] W₀}

/-- **Maps which agree near `0` have the same complex derivative at `0`.** -/
theorem complexDerivMap_congr_of_eventuallyEq (h : G₀' =ᶠ[nhds 0] G₀) :
    complexDerivMap ez₀ e₀ e₀' G₀' = complexDerivMap ez₀ e₀ e₀' G₀ := by
  rw [complexDerivMap, complexDerivMap, h.fderiv_eq]

/-- **Maps which agree near `0` have the same complex second derivative at `0`.** -/
theorem complexDeriv₂Map_congr_of_eventuallyEq (h : G₀' =ᶠ[nhds 0] G₀) :
    complexDeriv₂Map ez₀ e₀ e₀' G₀' = complexDeriv₂Map ez₀ e₀ e₀' G₀ := by
  rw [complexDeriv₂Map, complexDeriv₂Map, h.fderiv.fderiv_eq]

end Congr

namespace HasBlochVertexFibresAlong

variable {l c c' cz e e' ez} {G G' : ∀ a, Site (K a) → Z a → V a →L[ℝ] W a}
  {g₁ g₁' : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) →
    (Dz → Z') →ₗ[ℂ] (D → V') →ₗ[ℂ] (D' → W')}
  {g₁₀ : EuclideanSpace ℝ (Fin 4) → (Dz → Z') →ₗ[ℂ] (D → V') →ₗ[ℂ] (D' → W')}
  {g₂ : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) →
    (Dz → Z') →ₗ[ℂ] (Dz → Z') →ₗ[ℂ] (D → V') →ₗ[ℂ] (D' → W')}

/-- **Fibre symbols of the vertices are symbols of the vertices**
(`IsTorusFibreSymbolAlong.isTorusSymbolAlong`), with the singular points of
`HasBlochVertexSymbolsAlong`. -/
theorem toHasBlochVertexSymbolsAlong
    (h : HasBlochVertexFibresAlong l c c' cz e e' ez G g₁ g₁' g₁₀ g₂) :
    HasBlochVertexSymbolsAlong l c c' cz e e' ez G g₁ g₁' g₁₀ g₂ where
  vertex u := (h.vertex u).isTorusSymbolAlong _
  vertex' u := (h.vertex' u).isTorusSymbolAlong _
  vertex₀ u := (h.vertex₀ u).isTorusSymbolAlong _
  vertex₂ u u' := (h.vertex₂ u u').isTorusSymbolAlong _

/-- **The fibre symbols of the vertices of families which agree eventually**: if eventually along
`l` the maps `G'_a(q)` agree with `G_a(q)` near `0`, their vertices are those of `G`. -/
theorem congr' (h : HasBlochVertexFibresAlong l c c' cz e e' ez G g₁ g₁' g₁₀ g₂)
    (hG : ∀ᶠ a in l, ∀ q, G' a q =ᶠ[nhds 0] G a q) :
    HasBlochVertexFibresAlong l c c' cz e e' ez G' g₁ g₁' g₁₀ g₂ where
  vertex u := (h.vertex u).congr' (by
    filter_upwards [hG] with a ha q' q _
    rw [complexDerivMap_congr_of_eventuallyEq _ _ _ (ha q)]) fun _ _ ↦ rfl
  vertex' u := (h.vertex' u).congr' (by
    filter_upwards [hG] with a ha q' q _
    rw [complexDerivMap_congr_of_eventuallyEq _ _ _ (ha q)]) fun _ _ ↦ rfl
  vertex₀ u := (h.vertex₀ u).congr' (by
    filter_upwards [hG] with a ha q' q _
    rw [complexDerivMap_congr_of_eventuallyEq _ _ _ (ha q)]) fun _ _ ↦ rfl
  vertex₂ u u' := (h.vertex₂ u u').congr' (by
    filter_upwards [hG] with a ha q' q _
    rw [complexDeriv₂Map_congr_of_eventuallyEq _ _ _ (ha q)]) fun _ _ ↦ rfl

end HasBlochVertexFibresAlong

end CoreLean.WilsonLoop
