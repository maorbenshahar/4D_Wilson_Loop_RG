import CoreLean.WilsonLoop.Core.VertexCalculusAdd
import CoreLean.WilsonLoop.Core.VertexInverse

/-!
# Vertex families: the calculus of the symbols of the vertices

Supplement `S-prop:bare-polarisation`, Step 2, and `S-sec:symbols` ("Symbols"): the families of
the bare functional are built from those of `D`, `Dᵀ` and `𝐇` by composition, inversion and
the addition of the regularisations `Q₀`, `P₀`, and the symbols of their vertices follow along.
Each rule needs, besides the symbols of the vertices of the factors (`HasVertexSymbols`), that
the factors be covariant near `0` under the translations, of class `C²` at `0`, and that their
values at `0` have fibre symbols.  A **vertex family** (`IsVertexFamily`) bundles these data, so
that the rules are dot calls which carry the symbol at `0` along:

* `IsVertexFamily.comp`: `b ↦ Γ(b) F(b)`, with the symbol `g₀(p') f₀(p')` at `0` and the symbols
  of the Leibniz rules (`HasVertexSymbols.comp`);
* `IsVertexFamily.inverse`, `IsVertexFamily.ringInverse`: `b ↦ A(b)⁻¹`, given the symbol at `0`
  of the inverse (`HasVertexSymbols.inverse`);
* `IsVertexFamily.add_const`: `b ↦ A(b) + C` for `C` commuting with the translations, with the
  symbol `f₀(p') + c₀(p')` at `0` (`HasVertexSymbols.add_const`), and `IsVertexFamily.const_sub`
  for `b ↦ C - A(b)`, `IsVertexFamily.one_sub` for `b ↦ 1 - A(b)`;
* `IsVertexFamily.add`, `IsVertexFamily.neg`, `IsVertexFamily.sub`: sums, negatives and
  differences, with the sums of the symbols (`HasVertexSymbols.add`).

## Main definitions

* `IsVertexFamily c c' e e' ρ σ A f₀ s₁ s₁' s₂`: `A` is a vertex family, with the symbol `f₀` at
  `0` and the symbols `s₁`, `s₁'`, `s₂` of its vertices.

## References

* Supplement `S-prop:bare-polarisation` (Step 2), `S-eq:vertex-symbols`, `S-sec:symbols`
  ("Symbols").
-/

open Representation

noncomputable section

namespace CoreLean.WilsonLoop

attribute [local instance] AddAction.prodSnd

section Def

variable {D D' E V' W' : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [AddCommGroup V'] [Module ℂ V'] [AddCommGroup W'] [Module ℂ W']
  [TopologicalSpace ((D → V') →ₗ[ℂ] (D' → W'))]
  {Y Y' V W : ℕ+ → Type*} [∀ K : ℕ+, AddAction (Site K) (Y K)] [∀ K : ℕ+, AddAction (Site K) (Y' K)]
  [∀ K, NormedAddCommGroup (V K)] [∀ K, NormedSpace ℝ (V K)]
  [∀ K, NormedAddCommGroup (W K)] [∀ K, NormedSpace ℝ (W K)]

/-- **A vertex family** (Supplement `S-prop:bare-polarisation`, Step 2; `S-sec:symbols`,
"Symbols"): families `A_K(q)` of maps of the real fields of the tori `(ℤ/K)^4`, between
representations `ρ`, `σ` of the translations complexified along `e`, `e'`, which are covariant
near `0` under the translations of the fields, of class `C²` at `0`, whose values at `0` have the
fibre symbol `f₀(p')` off the cosets `ℤψ_q`, and whose vertices have the symbols `s₁`, `s₁'`,
`s₂` (`HasVertexSymbols`).  These are the data of the rules for composites, inverses and
constants (`IsVertexFamily.comp`, `IsVertexFamily.inverse`, `IsVertexFamily.add_const`). -/
structure IsVertexFamily (c : ∀ K : ℕ+, AddAction.FundamentalChart (Site K) D (Y K))
    (c' : ∀ K : ℕ+, AddAction.FundamentalChart (Site K) D' (Y' K))
    (e : ∀ K : ℕ+, RealForm (V K) (Y K → V')) (e' : ∀ K : ℕ+, RealForm (W K) (Y' K → W'))
    (ρ : ∀ K : ℕ+, Representation ℝ (Multiplicative (Site K)) (V K))
    (σ : ∀ K : ℕ+, Representation ℝ (Multiplicative (Site K)) (W K))
    (A : ∀ K : ℕ+, Site K → (Fin 4 × Site K → E) → V K →L[ℝ] W K)
    (f₀ : EuclideanSpace ℝ (Fin 4) → (D → V') →ₗ[ℂ] (D' → W'))
    (s₁ s₁' : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) → Fin 4 → E →
      (D → V') →ₗ[ℂ] (D' → W'))
    (s₂ : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) → Fin 4 → Fin 4 → E →
      (D → V') →ₗ[ℂ] (D' → W')) : Prop where
  /-- The translations of the complex fields of the source complexify `ρ`. -/
  isComplexification_left : ∀ K, (e K).IsComplexification (ρ K) (translation ℂ V' (Site K) (Y K))
  /-- The translations of the complex fields of the target complexify `σ`. -/
  isComplexification_right :
    ∀ K, (e' K).IsComplexification (σ K) (translation ℂ W' (Site K) (Y' K))
  /-- The family is covariant near `0` under the translations of the fields. -/
  isCovariantNear : ∀ (K : ℕ+) q,
    (translation ℝ E (Site K) (Fin 4 × Site K)).IsCovariantNear (ρ K) (σ K) (A K q) 0
  /-- The family is of class `C²` at `0`. -/
  contDiffAt : ∀ K q, ContDiffAt ℝ 2 (A K q) 0
  /-- The fibres of the complex extensions of the values at `0` have the symbol `f₀`. -/
  symbol_zero : IsTorusSymbolOf {0} (fun K q' q ↦ blochFibre (c K) (c' K) (planeWave q')
    ((e K).extendHom (e' K) (A K q 0 : V K →ₗ[ℝ] W K))) fun p' _ ↦ f₀ p'
  /-- The vertices have the symbols `s₁`, `s₁'`, `s₂`. -/
  hasVertexSymbols : HasVertexSymbols c c' e e' A s₁ s₁' s₂

end Def

section Rules

variable {D D' D'' E V' W' U' : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  [AddCommGroup V'] [Module ℂ V'] [AddCommGroup W'] [Module ℂ W'] [AddCommGroup U'] [Module ℂ U']
  [FiniteDimensional ℂ V'] [FiniteDimensional ℂ W'] [FiniteDimensional ℂ U'] [Finite D]
  [Finite D'] [Finite D'']
  [TopologicalSpace ((D → V') →ₗ[ℂ] (D' → W'))] [IsModuleTopology ℂ ((D → V') →ₗ[ℂ] (D' → W'))]
  {Y Y' Y'' V W U : ℕ+ → Type*} [∀ K : ℕ+, AddAction (Site K) (Y K)]
  [∀ K : ℕ+, AddAction (Site K) (Y' K)] [∀ K : ℕ+, AddAction (Site K) (Y'' K)]
  [∀ K, NormedAddCommGroup (V K)] [∀ K, NormedSpace ℝ (V K)] [∀ K, FiniteDimensional ℝ (V K)]
  [∀ K, NormedAddCommGroup (W K)] [∀ K, NormedSpace ℝ (W K)] [∀ K, FiniteDimensional ℝ (W K)]
  [∀ K, NormedAddCommGroup (U K)] [∀ K, NormedSpace ℝ (U K)]
  {c : ∀ K : ℕ+, AddAction.FundamentalChart (Site K) D (Y K)}
  {c' : ∀ K : ℕ+, AddAction.FundamentalChart (Site K) D' (Y' K)}
  {c'' : ∀ K : ℕ+, AddAction.FundamentalChart (Site K) D'' (Y'' K)}
  {e : ∀ K : ℕ+, RealForm (V K) (Y K → V')} {e' : ∀ K : ℕ+, RealForm (W K) (Y' K → W')}
  {e'' : ∀ K : ℕ+, RealForm (U K) (Y'' K → U')}
  {ρ : ∀ K : ℕ+, Representation ℝ (Multiplicative (Site K)) (V K)}
  {σ : ∀ K : ℕ+, Representation ℝ (Multiplicative (Site K)) (W K)}
  {π : ∀ K : ℕ+, Representation ℝ (Multiplicative (Site K)) (U K)}
  {A : ∀ K : ℕ+, Site K → (Fin 4 × Site K → E) → V K →L[ℝ] W K}
  {f₀ : EuclideanSpace ℝ (Fin 4) → (D → V') →ₗ[ℂ] (D' → W')}
  {s₁ s₁' : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) → Fin 4 → E →
    (D → V') →ₗ[ℂ] (D' → W')}
  {s₂ : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) → Fin 4 → Fin 4 → E →
    (D → V') →ₗ[ℂ] (D' → W')}

namespace IsVertexFamily

omit [FiniteDimensional ℝ E] [FiniteDimensional ℂ V'] [FiniteDimensional ℂ W'] [Finite D]
  [Finite D'] [Finite D''] [∀ K, FiniteDimensional ℝ (V K)] [∀ K, FiniteDimensional ℝ (W K)]
  [IsModuleTopology ℂ ((D → V') →ₗ[ℂ] (D' → W'))] in
/-- A vertex family with the symbol `f₀` at `0` has every symbol `f₀'` equal to `f₀` at `0`. -/
theorem congr_symbol_zero (h : IsVertexFamily c c' e e' ρ σ A f₀ s₁ s₁' s₂)
    {f₀' : EuclideanSpace ℝ (Fin 4) → (D → V') →ₗ[ℂ] (D' → W')} (hf : ∀ p', f₀ p' = f₀' p') :
    IsVertexFamily c c' e e' ρ σ A f₀' s₁ s₁' s₂ :=
  { h with symbol_zero := h.symbol_zero.congr (fun _ _ _ ↦ rfl) fun p' _ ↦ hf p' }

omit [FiniteDimensional ℂ V'] [Finite D] in
/-- **The rule for composites** (Supplement `S-eq:vertex-symbols`, `S-sec:symbols`): if `F` and
`Γ` are vertex families with the symbols `f₀`, `g₀` at `0`, then so is `b ↦ Γ(b) F(b)`, with the
symbol `g₀(p') f₀(p')` at `0` (`IsTorusSymbolOf.blochFibre_extendHom_comp_zero`) and the symbols
of the Leibniz rules for its vertices (`HasVertexSymbols.comp`). -/
theorem comp [TopologicalSpace ((D' → W') →ₗ[ℂ] (D'' → U'))]
    [IsModuleTopology ℂ ((D' → W') →ₗ[ℂ] (D'' → U'))]
    [TopologicalSpace ((D → V') →ₗ[ℂ] (D'' → U'))]
    [IsModuleTopology ℂ ((D → V') →ₗ[ℂ] (D'' → U'))]
    {Γ : ∀ K : ℕ+, Site K → (Fin 4 × Site K → E) → W K →L[ℝ] U K}
    {g₀ : EuclideanSpace ℝ (Fin 4) → (D' → W') →ₗ[ℂ] (D'' → U')}
    {t₁ t₁' : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) → Fin 4 → E →
      (D' → W') →ₗ[ℂ] (D'' → U')}
    {t₂ : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) → Fin 4 → Fin 4 → E →
      (D' → W') →ₗ[ℂ] (D'' → U')}
    (hΓ : IsVertexFamily c' c'' e' e'' σ π Γ g₀ t₁ t₁' t₂)
    (hF : IsVertexFamily c c' e e' ρ σ A f₀ s₁ s₁' s₂) :
    IsVertexFamily c c'' e e'' ρ π (fun K q b ↦ (Γ K q b).comp (A K q b))
      (fun p' ↦ g₀ p' ∘ₗ f₀ p')
      (fun p' p ν X ↦ t₁ p' p ν X ∘ₗ f₀ p' + g₀ (p' + p) ∘ₗ s₁ p' p ν X)
      (fun p' p μ X ↦ t₁' p' p μ X ∘ₗ f₀ p' + g₀ (p' - p) ∘ₗ s₁' p' p μ X)
      (fun p' p μ ν X ↦ t₂ p' p μ ν X ∘ₗ f₀ p' + t₁' (p' + p) p μ X ∘ₗ s₁ p' p ν X +
        t₁ (p' - p) p ν X ∘ₗ s₁' p' p μ X + g₀ p' ∘ₗ s₂ p' p μ ν X) where
  isComplexification_left := hF.isComplexification_left
  isComplexification_right := hΓ.isComplexification_right
  isCovariantNear K q := (hΓ.isCovariantNear K q).comp (hF.isCovariantNear K q)
  contDiffAt K q := (hΓ.contDiffAt K q).clm_comp (hF.contDiffAt K q)
  symbol_zero := IsTorusSymbolOf.blochFibre_extendHom_comp_zero hF.isComplexification_left
    hF.isComplexification_right hF.isCovariantNear hF.symbol_zero hΓ.symbol_zero
  hasVertexSymbols := HasVertexSymbols.comp hF.isComplexification_left
    hF.isComplexification_right hF.isCovariantNear hF.contDiffAt hΓ.contDiffAt hF.symbol_zero
    hΓ.symbol_zero hF.hasVertexSymbols hΓ.hasVertexSymbols

omit [FiniteDimensional ℝ E] [FiniteDimensional ℂ V'] [FiniteDimensional ℂ W'] [Finite D]
  [Finite D'] [Finite D''] [∀ K, FiniteDimensional ℝ (V K)] [∀ K, FiniteDimensional ℝ (W K)] in
/-- **The rule for constants**: if `A` is a vertex family with the symbol `f₀` at `0` and the
maps `C_K(q)` commute with the translations and have the fibre symbol `c₀`, then `b ↦ A(b) + C`
is a vertex family with the symbol `f₀(p') + c₀(p')` at `0` and the same symbols of the vertices
(`HasVertexSymbols.add_const`). -/
theorem add_const (h : IsVertexFamily c c' e e' ρ σ A f₀ s₁ s₁' s₂)
    {C : ∀ K : ℕ+, Site K → V K →L[ℝ] W K}
    (hC : ∀ K q, (ρ K).IsIntertwiningMap (σ K) (C K q : V K →ₗ[ℝ] W K))
    {c₀ : EuclideanSpace ℝ (Fin 4) → (D → V') →ₗ[ℂ] (D' → W')}
    (hc₀ : IsTorusSymbolOf {0} (fun K q' q ↦ blochFibre (c K) (c' K) (planeWave q')
      ((e K).extendHom (e' K) (C K q : V K →ₗ[ℝ] W K))) fun p' _ ↦ c₀ p') :
    IsVertexFamily c c' e e' ρ σ (fun K q b ↦ A K q b + C K q) (fun p' ↦ f₀ p' + c₀ p')
      s₁ s₁' s₂ where
  isComplexification_left := h.isComplexification_left
  isComplexification_right := h.isComplexification_right
  isCovariantNear K q := (h.isCovariantNear K q).add_const (hC K q)
  contDiffAt K q := (h.contDiffAt K q).add contDiffAt_const
  symbol_zero := by
    have := IsModuleTopology.toContinuousAdd ℂ ((D → V') →ₗ[ℂ] (D' → W'))
    refine (h.symbol_zero.add hc₀).congr (fun K q' q ↦ ?_) fun _ _ ↦ rfl
    rw [ContinuousLinearMap.toLinearMap_add, map_add, blochFibre_add]
  hasVertexSymbols := h.hasVertexSymbols.add_const C

omit [FiniteDimensional ℝ E] [FiniteDimensional ℂ V'] [FiniteDimensional ℂ W'] [Finite D]
  [Finite D'] [Finite D''] [∀ K, FiniteDimensional ℝ (V K)] [∀ K, FiniteDimensional ℝ (W K)] in
/-- **The rule for sums** (Supplement `S-eq:vertex-symbols`, `S-sec:symbols`): if `A` and `B` are
vertex families with the symbols `f₀`, `g₀` at `0`, then so is `b ↦ A(b) + B(b)`, with the symbol
`f₀(p') + g₀(p')` at `0` and the sums of the symbols of the vertices (`HasVertexSymbols.add`). -/
theorem add (hA : IsVertexFamily c c' e e' ρ σ A f₀ s₁ s₁' s₂)
    {B : ∀ K : ℕ+, Site K → (Fin 4 × Site K → E) → V K →L[ℝ] W K}
    {g₀ : EuclideanSpace ℝ (Fin 4) → (D → V') →ₗ[ℂ] (D' → W')}
    {t₁ t₁' : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) → Fin 4 → E →
      (D → V') →ₗ[ℂ] (D' → W')}
    {t₂ : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) → Fin 4 → Fin 4 → E →
      (D → V') →ₗ[ℂ] (D' → W')}
    (hB : IsVertexFamily c c' e e' ρ σ B g₀ t₁ t₁' t₂) :
    IsVertexFamily c c' e e' ρ σ (fun K q b ↦ A K q b + B K q b) (fun p' ↦ f₀ p' + g₀ p')
      (fun p' p ν X ↦ s₁ p' p ν X + t₁ p' p ν X) (fun p' p μ X ↦ s₁' p' p μ X + t₁' p' p μ X)
      (fun p' p μ ν X ↦ s₂ p' p μ ν X + t₂ p' p μ ν X) :=
  have := IsModuleTopology.toContinuousAdd ℂ ((D → V') →ₗ[ℂ] (D' → W'))
  { isComplexification_left := hA.isComplexification_left
    isComplexification_right := hA.isComplexification_right
    isCovariantNear := fun K q ↦ (hA.isCovariantNear K q).add (hB.isCovariantNear K q)
    contDiffAt := fun K q ↦ (hA.contDiffAt K q).add (hB.contDiffAt K q)
    symbol_zero := (hA.symbol_zero.add hB.symbol_zero).congr (fun K q' q ↦ by
      rw [ContinuousLinearMap.toLinearMap_add, map_add, blochFibre_add]) fun _ _ ↦ rfl
    hasVertexSymbols := hA.hasVertexSymbols.add hA.contDiffAt hB.contDiffAt hB.hasVertexSymbols }

omit [FiniteDimensional ℝ E] [FiniteDimensional ℂ V'] [FiniteDimensional ℂ W'] [Finite D]
  [Finite D'] [Finite D''] [∀ K, FiniteDimensional ℝ (V K)] [∀ K, FiniteDimensional ℝ (W K)] in
/-- **The rule for negatives**: if `A` is a vertex family with the symbol `f₀` at `0`, then so is
`b ↦ -A(b)`, with the symbol `-f₀(p')` at `0` and the negatives of the symbols of the vertices
(`HasVertexSymbols.neg`). -/
theorem neg (h : IsVertexFamily c c' e e' ρ σ A f₀ s₁ s₁' s₂) :
    IsVertexFamily c c' e e' ρ σ (fun K q b ↦ -A K q b) (fun p' ↦ -f₀ p')
      (fun p' p ν X ↦ -s₁ p' p ν X) (fun p' p μ X ↦ -s₁' p' p μ X)
      (fun p' p μ ν X ↦ -s₂ p' p μ ν X) :=
  have := IsModuleTopology.continuousNeg ℂ ((D → V') →ₗ[ℂ] (D' → W'))
  { isComplexification_left := h.isComplexification_left
    isComplexification_right := h.isComplexification_right
    isCovariantNear := fun K q ↦ (h.isCovariantNear K q).neg
    contDiffAt := fun K q ↦ (h.contDiffAt K q).neg
    symbol_zero := h.symbol_zero.neg.congr (fun K q' q ↦ by
      rw [ContinuousLinearMap.toLinearMap_neg, map_neg, blochFibre_neg]) fun _ _ ↦ rfl
    hasVertexSymbols := h.hasVertexSymbols.neg }

omit [FiniteDimensional ℝ E] [FiniteDimensional ℂ V'] [FiniteDimensional ℂ W'] [Finite D]
  [Finite D'] [Finite D''] [∀ K, FiniteDimensional ℝ (V K)] [∀ K, FiniteDimensional ℝ (W K)] in
/-- **The rule for differences** (`IsVertexFamily.add`, `IsVertexFamily.neg`): if `A` and `B` are
vertex families with the symbols `f₀`, `g₀` at `0`, then so is `b ↦ A(b) - B(b)`, with the symbol
`f₀(p') - g₀(p')` at `0` and the differences of the symbols of the vertices. -/
theorem sub (hA : IsVertexFamily c c' e e' ρ σ A f₀ s₁ s₁' s₂)
    {B : ∀ K : ℕ+, Site K → (Fin 4 × Site K → E) → V K →L[ℝ] W K}
    {g₀ : EuclideanSpace ℝ (Fin 4) → (D → V') →ₗ[ℂ] (D' → W')}
    {t₁ t₁' : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) → Fin 4 → E →
      (D → V') →ₗ[ℂ] (D' → W')}
    {t₂ : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) → Fin 4 → Fin 4 → E →
      (D → V') →ₗ[ℂ] (D' → W')}
    (hB : IsVertexFamily c c' e e' ρ σ B g₀ t₁ t₁' t₂) :
    IsVertexFamily c c' e e' ρ σ (fun K q b ↦ A K q b - B K q b) (fun p' ↦ f₀ p' - g₀ p')
      (fun p' p ν X ↦ s₁ p' p ν X - t₁ p' p ν X) (fun p' p μ X ↦ s₁' p' p μ X - t₁' p' p μ X)
      (fun p' p μ ν X ↦ s₂ p' p μ ν X - t₂ p' p μ ν X) := by
  simpa only [sub_eq_add_neg] using hA.add hB.neg

omit [FiniteDimensional ℝ E] [FiniteDimensional ℂ V'] [FiniteDimensional ℂ W'] [Finite D]
  [Finite D'] [Finite D''] [∀ K, FiniteDimensional ℝ (V K)] [∀ K, FiniteDimensional ℝ (W K)] in
/-- **The rule for a constant minus a family** (`IsVertexFamily.neg`, `IsVertexFamily.add_const`):
if `A` is a vertex family with the symbol `f₀` at `0` and the maps `C_K(q)` commute with the
translations and have the fibre symbol `c₀`, then `b ↦ C - A(b)` is a vertex family with the
symbol `c₀(p') - f₀(p')` at `0` and the negatives of the symbols of the vertices of `A`. -/
theorem const_sub (h : IsVertexFamily c c' e e' ρ σ A f₀ s₁ s₁' s₂)
    {C : ∀ K : ℕ+, Site K → V K →L[ℝ] W K}
    (hC : ∀ K q, (ρ K).IsIntertwiningMap (σ K) (C K q : V K →ₗ[ℝ] W K))
    {c₀ : EuclideanSpace ℝ (Fin 4) → (D → V') →ₗ[ℂ] (D' → W')}
    (hc₀ : IsTorusSymbolOf {0} (fun K q' q ↦ blochFibre (c K) (c' K) (planeWave q')
      ((e K).extendHom (e' K) (C K q : V K →ₗ[ℝ] W K))) fun p' _ ↦ c₀ p') :
    IsVertexFamily c c' e e' ρ σ (fun K q b ↦ C K q - A K q b) (fun p' ↦ c₀ p' - f₀ p')
      (fun p' p ν X ↦ -s₁ p' p ν X) (fun p' p μ X ↦ -s₁' p' p μ X)
      (fun p' p μ ν X ↦ -s₂ p' p μ ν X) := by
  simpa only [neg_add_eq_sub] using h.neg.add_const hC hc₀

omit [FiniteDimensional ℝ E] [FiniteDimensional ℂ V'] [FiniteDimensional ℂ W'] [Finite D]
  [Finite D'] [Finite D''] [∀ K, FiniteDimensional ℝ (V K)] [∀ K, FiniteDimensional ℝ (W K)]
  [IsModuleTopology ℂ ((D → V') →ₗ[ℂ] (D' → W'))] in
/-- **The identity has the fibre symbol `1`**: the fibres of the complex extension of the
identity are the identities (`RealForm.extend_id`, `blochFibre_id`). -/
theorem _root_.CoreLean.WilsonLoop.isTorusSymbolOf_blochFibre_extendHom_one (S : Finset ℤ)
    [TopologicalSpace ((D → V') →ₗ[ℂ] (D → V'))] :
    IsTorusSymbolOf S (fun K q' (_ : Site K) ↦ blochFibre (c K) (c K) (planeWave q')
      ((e K).extendHom (e K) ((1 : V K →L[ℝ] V K) : V K →ₗ[ℝ] V K))) fun _ _ ↦ 1 where
  periodic_left _ _ _ _ := rfl
  periodic_right _ _ _ _ := rfl
  continuousOn := continuousOn_const
  eventually_apply_torusMomentum := .of_forall fun K _ _ q' _ ↦ by
    simp only [ContinuousLinearMap.toLinearMap_one, RealForm.extendHom_self, Module.End.one_eq_id,
      RealForm.extend_id, blochFibre_id]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℂ V'] [FiniteDimensional ℂ W'] [Finite D]
  [Finite D'] [Finite D''] [∀ K, FiniteDimensional ℝ (V K)] [∀ K, FiniteDimensional ℝ (W K)]
  [IsModuleTopology ℂ ((D → V') →ₗ[ℂ] (D' → W'))] in
/-- **The rule for `1` minus a family of operators** (`IsVertexFamily.const_sub` with the
identity, `isTorusSymbolOf_blochFibre_extendHom_one`): if `A` is a vertex family with the symbol
`f₀` at `0`, then `b ↦ 1 - A(b)` is a vertex family with the symbol `1 - f₀(p')` at `0`, such as
`1 - Π̃` for the projection `Π̃` of the cosets. -/
theorem one_sub [TopologicalSpace ((D → V') →ₗ[ℂ] (D → V'))]
    [IsModuleTopology ℂ ((D → V') →ₗ[ℂ] (D → V'))]
    {A : ∀ K : ℕ+, Site K → (Fin 4 × Site K → E) → V K →L[ℝ] V K}
    {f₀ : EuclideanSpace ℝ (Fin 4) → (D → V') →ₗ[ℂ] (D → V')}
    {s₁ s₁' : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) → Fin 4 → E →
      (D → V') →ₗ[ℂ] (D → V')}
    {s₂ : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) → Fin 4 → Fin 4 → E →
      (D → V') →ₗ[ℂ] (D → V')}
    (h : IsVertexFamily c c e e ρ ρ A f₀ s₁ s₁' s₂) :
    IsVertexFamily c c e e ρ ρ (fun K q b ↦ 1 - A K q b) (fun p' ↦ 1 - f₀ p')
      (fun p' p ν X ↦ -s₁ p' p ν X) (fun p' p μ X ↦ -s₁' p' p μ X)
      (fun p' p μ ν X ↦ -s₂ p' p μ ν X) :=
  h.const_sub (C := fun _ _ ↦ 1)
    (fun K _ ↦ by
      simpa only [ContinuousLinearMap.toLinearMap_one, Module.End.one_eq_id] using
        (ρ K).isIntertwiningMap_id)
    (isTorusSymbolOf_blochFibre_extendHom_one {0})

omit [Finite D''] in
/-- **The rule for inverses** (Supplement `S-prop:bare-polarisation`, Step 2): if `A` is a vertex
family invertible at `0` and the fibres of the complex extensions of the inverses at `0` have the
symbol `g₀`, then `b ↦ A(b)⁻¹` is a vertex family with the symbol `g₀` at `0` and the symbols of
the expansion of the inverse for its vertices (`HasVertexSymbols.inverse`). -/
theorem inverse [TopologicalSpace ((D' → W') →ₗ[ℂ] (D → V'))]
    [IsModuleTopology ℂ ((D' → W') →ₗ[ℂ] (D → V'))]
    (h : IsVertexFamily c c' e e' ρ σ A f₀ s₁ s₁' s₂) (hA₀ : ∀ K q, (A K q 0).IsInvertible)
    {g₀ : EuclideanSpace ℝ (Fin 4) → (D' → W') →ₗ[ℂ] (D → V')}
    (hg₀ : IsTorusSymbolOf {0} (fun K q' q ↦ blochFibre (c' K) (c K) (planeWave q')
      ((e' K).extendHom (e K) ((A K q 0).inverse : W K →ₗ[ℝ] V K))) fun p' _ ↦ g₀ p') :
    IsVertexFamily c' c e' e σ ρ (fun K q b ↦ (A K q b).inverse) g₀
      (fun p' p ν X ↦ -(g₀ (p' + p) ∘ₗ s₁ p' p ν X ∘ₗ g₀ p'))
      (fun p' p μ X ↦ -(g₀ (p' - p) ∘ₗ s₁' p' p μ X ∘ₗ g₀ p'))
      (fun p' p μ ν X ↦
        g₀ p' ∘ₗ s₁' (p' + p) p μ X ∘ₗ g₀ (p' + p) ∘ₗ s₁ p' p ν X ∘ₗ g₀ p' +
          g₀ p' ∘ₗ s₁ (p' - p) p ν X ∘ₗ g₀ (p' - p) ∘ₗ s₁' p' p μ X ∘ₗ g₀ p' -
          g₀ p' ∘ₗ s₂ p' p μ ν X ∘ₗ g₀ p') where
  isComplexification_left := h.isComplexification_right
  isComplexification_right := h.isComplexification_left
  isCovariantNear K q := (h.isCovariantNear K q).inverse
  contDiffAt K q := (h.contDiffAt K q).clm_inverse (hA₀ K q)
  symbol_zero := hg₀
  hasVertexSymbols := h.hasVertexSymbols.inverse h.isComplexification_left
    h.isComplexification_right h.isCovariantNear h.contDiffAt hA₀ hg₀

omit [Finite D''] in
/-- **The rule for inverses of families of operators** (`IsVertexFamily.inverse` for
`Ring.inverse`, `ContinuousLinearMap.ringInverse_eq_inverse`): the fibre symbols of the inverses
at `0` of the families regularised on the cosets `ℤψ_q` are given by
`isTorusSymbolOf_blochFibre_extend_ringInverse_add_realBlochProj`. -/
theorem ringInverse [TopologicalSpace ((D → V') →ₗ[ℂ] (D → V'))]
    [IsModuleTopology ℂ ((D → V') →ₗ[ℂ] (D → V'))]
    {A : ∀ K : ℕ+, Site K → (Fin 4 × Site K → E) → V K →L[ℝ] V K}
    {f₀ : EuclideanSpace ℝ (Fin 4) → (D → V') →ₗ[ℂ] (D → V')}
    {s₁ s₁' : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) → Fin 4 → E →
      (D → V') →ₗ[ℂ] (D → V')}
    {s₂ : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) → Fin 4 → Fin 4 → E →
      (D → V') →ₗ[ℂ] (D → V')}
    (h : IsVertexFamily c c e e ρ ρ A f₀ s₁ s₁' s₂) (hA₀ : ∀ K q, IsUnit (A K q 0))
    {g₀ : EuclideanSpace ℝ (Fin 4) → (D → V') →ₗ[ℂ] (D → V')}
    (hg₀ : IsTorusSymbolOf {0} (fun K q' q ↦ blochFibre (c K) (c K) (planeWave q')
      ((e K).extend ((Ring.inverse (A K q 0) : V K →L[ℝ] V K) : V K →ₗ[ℝ] V K)))
      fun p' _ ↦ g₀ p') :
    IsVertexFamily c c e e ρ ρ (fun K q b ↦ Ring.inverse (A K q b)) g₀
      (fun p' p ν X ↦ -(g₀ (p' + p) ∘ₗ s₁ p' p ν X ∘ₗ g₀ p'))
      (fun p' p μ X ↦ -(g₀ (p' - p) ∘ₗ s₁' p' p μ X ∘ₗ g₀ p'))
      (fun p' p μ ν X ↦
        g₀ p' ∘ₗ s₁' (p' + p) p μ X ∘ₗ g₀ (p' + p) ∘ₗ s₁ p' p ν X ∘ₗ g₀ p' +
          g₀ p' ∘ₗ s₁ (p' - p) p ν X ∘ₗ g₀ (p' - p) ∘ₗ s₁' p' p μ X ∘ₗ g₀ p' -
          g₀ p' ∘ₗ s₂ p' p μ ν X ∘ₗ g₀ p') := by
  simp only [ContinuousLinearMap.ringInverse_eq_inverse, ← RealForm.extendHom_self] at hg₀ ⊢
  exact h.inverse (fun K q ↦ (hA₀ K q).isInvertible) hg₀

end IsVertexFamily

end Rules

end CoreLean.WilsonLoop
