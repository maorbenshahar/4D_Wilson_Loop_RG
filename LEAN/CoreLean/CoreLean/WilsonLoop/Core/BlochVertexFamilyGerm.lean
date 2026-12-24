module

public import CoreLean.WilsonLoop.Core.BlochVertexComap
public import CoreLean.WilsonLoop.Core.BlochVertexFamily

/-!
# Bloch vertex families depend only on the germs at zero

## Main statements

* `IsBlochVertexFamilyAlong.congr_of_eventuallyEq` allows the neighbourhood
  where two families agree to depend on the torus and the momentum.

## References

Supplement `S-eq:vertex-symbols`.
-/

@[expose] public section

open Filter Representation AddAction Topology

namespace CoreLean.WilsonLoop

variable {D D' Dz V' W' Z' : Type*} [AddCommGroup V'] [Module ℂ V'] [AddCommGroup W']
  [Module ℂ W'] [AddCommGroup Z'] [Module ℂ Z'] [TopologicalSpace ((D → V') →ₗ[ℂ] (D' → W'))]
  {α : Type*} {l : Filter α} {K : α → ℕ} [∀ a, NeZero (K a)] {Y Y' Yz V W Z : α → Type*}
  [∀ a, AddAction (Site (K a)) (Y a)] [∀ a, AddAction (Site (K a)) (Y' a)]
  [∀ a, AddAction (Site (K a)) (Yz a)]
  [∀ a, NormedAddCommGroup (V a)] [∀ a, NormedSpace ℝ (V a)] [∀ a, NormedAddCommGroup (W a)]
  [∀ a, NormedSpace ℝ (W a)] [∀ a, NormedAddCommGroup (Z a)] [∀ a, NormedSpace ℝ (Z a)]
  {c : ∀ a, FundamentalChart (Site (K a)) D (Y a)}
  {c' : ∀ a, FundamentalChart (Site (K a)) D' (Y' a)}
  {cz : ∀ a, FundamentalChart (Site (K a)) Dz (Yz a)}
  {e : ∀ a, RealForm (V a) (Y a → V')} {e' : ∀ a, RealForm (W a) (Y' a → W')}
  {ez : ∀ a, RealForm (Z a) (Yz a → Z')}
  {ζ : ∀ a, Representation ℝ (Multiplicative (Site (K a))) (Z a)}
  {ρ : ∀ a, Representation ℝ (Multiplicative (Site (K a))) (V a)}
  {σ : ∀ a, Representation ℝ (Multiplicative (Site (K a))) (W a)}
  {A B : ∀ a, Site (K a) → Z a → V a →L[ℝ] W a} {s : BlochVertexSymbols Dz Z' D V' D' W'}

/-- **The Bloch data depend only on the germs at zero** (Supplement `S-eq:vertex-symbols`): they are
unchanged if the two families agree near the zero field on each sufficiently large torus, at each
momentum `q` of the torus.  The translates of a field near zero are near zero as well. -/
theorem IsBlochVertexFamilyAlong.congr_of_eventuallyEq
    (h : IsBlochVertexFamilyAlong l c c' cz e e' ez ζ ρ σ A s)
    (hζ : ∀ᶠ a in l, ∀ g, ContinuousAt (ζ a g) 0)
    (he : ∀ᶠ a in l, ∀ q, A a q =ᶠ[𝓝 0] B a q) :
    IsBlochVertexFamilyAlong l c c' cz e e' ez ζ ρ σ B s where
  isComplexification_left := h.isComplexification_left
  isComplexification_right := h.isComplexification_right
  isComplexification_field := h.isComplexification_field
  isCovariantNear := by
    filter_upwards [h.isCovariantNear, hζ, he] with a ha hc heq q g
    have ht : Tendsto (ζ a g) (𝓝 0) (𝓝 0) := by simpa using (hc g).tendsto
    filter_upwards [ha q g, heq q, ht.eventually (heq q)] with z hz h₀ h₁
    rw [← h₁, ← h₀, hz]
  contDiffAt := (h.contDiffAt.and he).mono fun _ ha q ↦
    (ha.1 q).congr_of_eventuallyEq (ha.2 q).symm
  symbol_zero := h.symbol_zero.congr'
    (he.mono fun a ha _ q _ ↦ by rw [(ha q).eq_of_nhds]) fun _ _ ↦ rfl
  hasBlochVertexSymbols :=
    h.hasBlochVertexSymbols.congr_of_eventuallyEq (he.mono fun _ ha q ↦ (ha q).symm)

end CoreLean.WilsonLoop
