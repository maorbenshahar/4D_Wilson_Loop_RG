import CoreLean.WilsonLoop.Core.BlochVertexFamilyLinear

/-!
# Constants in the calculus of the Bloch vertex families

Supplement `S-sec:symbols` ("Symbols"): the operators of the levels are composites of families in
the fields with fixed operators, such as the gauge parameter `φ` and the lift `H` at `U = 1`.  A
family constant in the fields `z`, commuting with the translations and with the fibre symbol `c₀`,
is a Bloch vertex family with the symbols `BlochVertexSymbols.const c₀`: its vertices vanish.  The
rules on the one-point cell are in `Core/VertexFamilyConst.lean`.

## Main statements

* `complexDerivMap_const`, `complexDeriv₂Map_const`: a constant family has no vertices.
* `IsBlochVertexFamilyAlong.zero`, `IsBlochVertexFamilyAlong.const`.

## References

* Supplement (`BALABAN_SUPPLEMENT.tex`) `S-sec:symbols` ("Symbols"), `S-eq:vertex-symbols`.
-/

open Filter Representation AddAction

noncomputable section

namespace CoreLean.WilsonLoop

attribute [local instance] AddAction.prodSnd

section Deriv

variable {V W Z V₁ W₁ Vz : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W] [NormedAddCommGroup Z] [NormedSpace ℝ Z] [AddCommGroup V₁] [Module ℂ V₁]
  [AddCommGroup W₁] [Module ℂ W₁] [AddCommGroup Vz] [Module ℂ Vz]
  (ez : RealForm Z Vz) (e : RealForm V V₁) (e' : RealForm W W₁)

/-- **A family constant in the field has no vertices.** -/
@[simp]
theorem complexDerivMap_const (C : V →L[ℝ] W) :
    complexDerivMap ez e e' (fun _ : Z ↦ C) = 0 :=
  ez.ext_incl fun z ↦ by simp

/-- **A family constant in the field has no vertices of second order.** -/
@[simp]
theorem complexDeriv₂Map_const (C : V →L[ℝ] W) :
    complexDeriv₂Map ez e e' (fun _ : Z ↦ C) = 0 :=
  ez.ext_incl fun z ↦ ez.ext_incl fun z' ↦ by simp

end Deriv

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

/-- **The vertices at the Bloch waves of a family constant in the fields have the symbols `0`**
(`complexDerivMap_const`, `complexDeriv₂Map_const`). -/
theorem HasBlochVertexSymbolsAlong.const (C : ∀ a, Site (K a) → V a →L[ℝ] W a) :
    HasBlochVertexSymbolsAlong l c c' cz e e' ez (fun a q _ ↦ C a q) 0 0 0 0 where
  vertex _ := (IsTorusSymbolAlong.const _ 0).congr
    (fun _ _ _ ↦ by rw [complexDerivMap_const, LinearMap.zero_apply, blochFibre_zero])
    fun _ _ ↦ rfl
  vertex' _ := (IsTorusSymbolAlong.const _ 0).congr
    (fun _ _ _ ↦ by rw [complexDerivMap_const, LinearMap.zero_apply, blochFibre_zero])
    fun _ _ ↦ rfl
  vertex₀ _ := (IsTorusSymbolAlong.const _ 0).congr
    (fun _ _ _ ↦ by rw [complexDerivMap_const, LinearMap.zero_apply, blochFibre_zero])
    fun _ _ ↦ rfl
  vertex₂ _ _ := (IsTorusSymbolAlong.const _ 0).congr
    (fun _ _ _ ↦ by rw [complexDeriv₂Map_const, LinearMap.zero_apply, LinearMap.zero_apply,
      blochFibre_zero]) fun _ _ ↦ rfl

namespace IsBlochVertexFamilyAlong

/-- **The zero family is a Bloch vertex family with the symbols `0`.** -/
theorem zero (hζ : ∀ a, (ez a).IsComplexification (ζ a) (translation ℂ Z' (Site (K a)) (Yz a)))
    (hρ : ∀ a, (e a).IsComplexification (ρ a) (translation ℂ V' (Site (K a)) (Y a)))
    (hσ : ∀ a, (e' a).IsComplexification (σ a) (translation ℂ W' (Site (K a)) (Y' a))) :
    IsBlochVertexFamilyAlong l c c' cz e e' ez ζ ρ σ (fun _ _ _ ↦ 0) 0 where
  toIsCovariantFamilyAlong := .zero hρ hσ
  isComplexification_field := hζ
  hasBlochVertexSymbols := HasBlochVertexSymbolsAlong.const fun _ _ ↦ 0

variable [IsModuleTopology ℂ ((D → V') →ₗ[ℂ] (D' → W'))]

/-- **The rule for families constant in the fields**: if the maps `C_a(q)` commute with the
translations and have the fibre symbol `c₀`, then `z ↦ C_a(q)` is a Bloch vertex family with the
symbols `const c₀`: the symbol `c₀` at `0` (`IsCovariantFamilyAlong.const`), and no vertices
(`HasBlochVertexSymbolsAlong.const`). -/
theorem const (hζ : ∀ a, (ez a).IsComplexification (ζ a) (translation ℂ Z' (Site (K a)) (Yz a)))
    (hρ : ∀ a, (e a).IsComplexification (ρ a) (translation ℂ V' (Site (K a)) (Y a)))
    (hσ : ∀ a, (e' a).IsComplexification (σ a) (translation ℂ W' (Site (K a)) (Y' a)))
    {C : ∀ a, Site (K a) → V a →L[ℝ] W a}
    (hC : ∀ a q, (ρ a).IsIntertwiningMap (σ a) (C a q : V a →ₗ[ℝ] W a))
    {c₀ : EuclideanSpace ℝ (Fin 4) → (D → V') →ₗ[ℂ] (D' → W')}
    (hc₀ : IsTorusSymbolAlong l K {0} (fun a q' q ↦ blochFibre (c a) (c' a) (planeWave q')
      ((e a).extendHom (e' a) (C a q : V a →ₗ[ℝ] W a))) fun p' _ ↦ c₀ p') :
    IsBlochVertexFamilyAlong l c c' cz e e' ez ζ ρ σ (fun a q _ ↦ C a q)
      (BlochVertexSymbols.const c₀) where
  toIsCovariantFamilyAlong := .const hρ hσ hC hc₀
  isComplexification_field := hζ
  hasBlochVertexSymbols := HasBlochVertexSymbolsAlong.const C

end IsBlochVertexFamilyAlong

end CoreLean.WilsonLoop
