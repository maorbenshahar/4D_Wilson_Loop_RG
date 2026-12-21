import CoreLean.WilsonLoop.Core.VertexChainRule
import CoreLean.WilsonLoop.Core.VertexFamilyIntegrand

/-!
# Symbols of the vertices along a subfamily of tori, and the germs at `0`

The symbols of a family of tori indexed along a filter `l` (`IsTorusSymbolAlong`,
`HasBlochVertexSymbolsAlong`) only speak of the tori eventually along `l`.  So they are the same
on the family reindexed along any map `f : β → α` (along `l.comap f`), and conversely they come
back from such a reindexing when the range of `f` is in `l`.  Reindexing
along the inclusion of the indices where some property holds turns the hypotheses of a rule which
hold eventually along `l` into hypotheses which hold everywhere; the rules of the symbols of the
vertices (`HasBlochVertexSymbolsAlong.comp`, `HasBlochVertexSymbolsAlong.inverse`,
`HasBlochVertexSymbolsAlong.adjoint`) take their hypotheses in this form.

The vertices are derivatives at `0`, so the symbols of a family depend only on its germs at `0`,
eventually along `l` (`HasBlochVertexSymbolsAlong.congr_of_eventuallyEq`).

## Main statements

* `HasBlochVertexSymbolsAlong.comap`, `HasBlochVertexSymbolsAlong.of_comap`: the symbols of the
  vertices at the Bloch waves of a family are those of its reindexings, and conversely when the
  range of the reindexing is in the filter (`IsTorusSymbolAlong.comap`,
  `IsTorusSymbolAlong.of_comap`; `HasVertexSymbolsAlong.comap` for the vertices of the top
  lattice, `Core/VertexFamilyIntegrand.lean`).
* `IsTorusSymbolAlong.of_comap_subtype`, `HasBlochVertexSymbolsAlong.of_comap_subtype`: the same
  along the indices where a property holds eventually.
* `HasBlochVertexSymbolsAlong.congr_of_eventuallyEq`: the symbols of the vertices depend only on
  the germs at `0` of the families, eventually along `l`.

## References

* Supplement (`BALABAN_SUPPLEMENT.tex`) `S-sec:symbols` ("Symbols"), `S-eq:vertex-symbols`.
-/

open Filter AddAction
open scoped Topology

noncomputable section

namespace CoreLean.WilsonLoop

/-! ### Symbols along a subfamily -/

/-- **A symbol along a subfamily which contains eventually every index is a symbol along the
filter**: `IsTorusSymbolAlong.of_comap` for the inclusion of the indices where `p` holds. -/
theorem IsTorusSymbolAlong.of_comap_subtype {ι : Type*} [Fintype ι] {E : Type*}
    [TopologicalSpace E] {α : Type*} {l : Filter α} {K : α → ℕ} {S : Finset ℤ}
    {g : ∀ a, (ι → ZMod (K a)) → (ι → ZMod (K a)) → E}
    {M : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → E} {p : α → Prop} (hp : ∀ᶠ a in l, p a)
    (h : IsTorusSymbolAlong (l.comap ((↑) : Subtype p → α)) (fun b ↦ K b) S (fun b ↦ g b) M) :
    IsTorusSymbolAlong l K S g M :=
  h.of_comap (by rwa [Subtype.range_coe_subtype])

/-! ### Symbols of the vertices along a reindexing -/

section Vertices

attribute [local instance] AddAction.prodSnd

variable {D D' Dz V' W' Z' : Type*} [AddCommGroup V'] [Module ℂ V'] [AddCommGroup W']
  [Module ℂ W'] [AddCommGroup Z'] [Module ℂ Z'] [TopologicalSpace ((D → V') →ₗ[ℂ] (D' → W'))]
  {α β : Type*} {l : Filter α} {K : α → ℕ} [∀ a, NeZero (K a)] {Y Y' Yz V W Z : α → Type*}
  [∀ a, AddAction (Site (K a)) (Y a)] [∀ a, AddAction (Site (K a)) (Y' a)]
  [∀ a, AddAction (Site (K a)) (Yz a)]
  [∀ a, NormedAddCommGroup (V a)] [∀ a, NormedSpace ℝ (V a)] [∀ a, NormedAddCommGroup (W a)]
  [∀ a, NormedSpace ℝ (W a)] [∀ a, NormedAddCommGroup (Z a)] [∀ a, NormedSpace ℝ (Z a)]
  {c : ∀ a, FundamentalChart (Site (K a)) D (Y a)}
  {c' : ∀ a, FundamentalChart (Site (K a)) D' (Y' a)}
  {cz : ∀ a, FundamentalChart (Site (K a)) Dz (Yz a)}
  {e : ∀ a, RealForm (V a) (Y a → V')} {e' : ∀ a, RealForm (W a) (Y' a → W')}
  {ez : ∀ a, RealForm (Z a) (Yz a → Z')} {G G' : ∀ a, Site (K a) → Z a → V a →L[ℝ] W a}
  {g₁ g₁' : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) →
    (Dz → Z') →ₗ[ℂ] (D → V') →ₗ[ℂ] (D' → W')}
  {g₁₀ : EuclideanSpace ℝ (Fin 4) → (Dz → Z') →ₗ[ℂ] (D → V') →ₗ[ℂ] (D' → W')}
  {g₂ : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) →
    (Dz → Z') →ₗ[ℂ] (Dz → Z') →ₗ[ℂ] (D → V') →ₗ[ℂ] (D' → W')}

namespace HasBlochVertexSymbolsAlong

/-- **The symbols of the vertices of a family of tori are those of every reindexing of the
family**, along the filter `l.comap f` (`IsTorusSymbolAlong.comap`). -/
theorem comap (h : HasBlochVertexSymbolsAlong l c c' cz e e' ez G g₁ g₁' g₁₀ g₂) (f : β → α) :
    HasBlochVertexSymbolsAlong (l.comap f) (fun b ↦ c (f b)) (fun b ↦ c' (f b))
      (fun b ↦ cz (f b)) (fun b ↦ e (f b)) (fun b ↦ e' (f b)) (fun b ↦ ez (f b))
      (fun b ↦ G (f b)) g₁ g₁' g₁₀ g₂ where
  vertex u := (h.vertex u).comap f
  vertex' u := (h.vertex' u).comap f
  vertex₀ u := (h.vertex₀ u).comap f
  vertex₂ u u' := (h.vertex₂ u u').comap f

/-- **The symbols of the vertices of a reindexing whose range is in the filter are those of the
family** (`IsTorusSymbolAlong.of_comap`). -/
theorem of_comap {f : β → α} (hf : Set.range f ∈ l)
    (h : HasBlochVertexSymbolsAlong (l.comap f) (fun b ↦ c (f b)) (fun b ↦ c' (f b))
      (fun b ↦ cz (f b)) (fun b ↦ e (f b)) (fun b ↦ e' (f b)) (fun b ↦ ez (f b))
      (fun b ↦ G (f b)) g₁ g₁' g₁₀ g₂) :
    HasBlochVertexSymbolsAlong l c c' cz e e' ez G g₁ g₁' g₁₀ g₂ where
  vertex u := (h.vertex u).of_comap hf
  vertex' u := (h.vertex' u).of_comap hf
  vertex₀ u := (h.vertex₀ u).of_comap hf
  vertex₂ u u' := (h.vertex₂ u u').of_comap hf

/-- **The symbols of the vertices along a subfamily which contains eventually every index are
those of the family**: `of_comap` for the inclusion of the indices where `p` holds. -/
theorem of_comap_subtype {p : α → Prop} (hp : ∀ᶠ a in l, p a)
    (h : HasBlochVertexSymbolsAlong (l.comap ((↑) : Subtype p → α)) (fun b ↦ c b)
      (fun b ↦ c' b) (fun b ↦ cz b) (fun b ↦ e b) (fun b ↦ e' b) (fun b ↦ ez b) (fun b ↦ G b)
      g₁ g₁' g₁₀ g₂) :
    HasBlochVertexSymbolsAlong l c c' cz e e' ez G g₁ g₁' g₁₀ g₂ :=
  of_comap (by rwa [Subtype.range_coe_subtype]) h

/-- **The symbols of the vertices depend only on the germs at `0` of the families**, eventually
along `l`: the vertices are the derivatives at `0` (`complexDerivMap`, `complexDeriv₂Map`). -/
theorem congr_of_eventuallyEq (h : HasBlochVertexSymbolsAlong l c c' cz e e' ez G g₁ g₁' g₁₀ g₂)
    (hG : ∀ᶠ a in l, ∀ q, G a q =ᶠ[𝓝 0] G' a q) :
    HasBlochVertexSymbolsAlong l c c' cz e e' ez G' g₁ g₁' g₁₀ g₂ := by
  have h₁ : ∀ᶠ a in l, ∀ q, complexDerivMap (ez a) (e a) (e' a) (G a q) =
      complexDerivMap (ez a) (e a) (e' a) (G' a q) :=
    hG.mono fun a ha q ↦ by rw [complexDerivMap, complexDerivMap, (ha q).fderiv_eq]
  have h₂ : ∀ᶠ a in l, ∀ q, complexDeriv₂Map (ez a) (e a) (e' a) (G a q) =
      complexDeriv₂Map (ez a) (e a) (e' a) (G' a q) :=
    hG.mono fun a ha q ↦ by rw [complexDeriv₂Map, complexDeriv₂Map, (ha q).fderiv.fderiv_eq]
  exact
    { vertex u := (h.vertex u).congr' (h₁.mono fun a ha q' q ↦ by rw [ha]) fun _ _ ↦ rfl
      vertex' u := (h.vertex' u).congr' (h₁.mono fun a ha q' q ↦ by rw [ha]) fun _ _ ↦ rfl
      vertex₀ u := (h.vertex₀ u).congr' (h₁.mono fun a ha q' q ↦ by rw [ha]) fun _ _ ↦ rfl
      vertex₂ u u' := (h.vertex₂ u u').congr' (h₂.mono fun a ha q' q ↦ by rw [ha])
        fun _ _ ↦ rfl }

end HasBlochVertexSymbolsAlong

end Vertices

end CoreLean.WilsonLoop
