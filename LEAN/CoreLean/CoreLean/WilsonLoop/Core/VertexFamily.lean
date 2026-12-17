import CoreLean.WilsonLoop.Core.VertexCalculusAdd
import CoreLean.WilsonLoop.Core.VertexInverse
import CoreLean.WilsonLoop.Core.VertexSymbols

/-!
# Vertex families: the calculus of the symbols of the vertices

Supplement `S-prop:bare-polarisation`, Step 2, and `S-sec:symbols` ("Symbols"): the families of
the bare functional are built from those of `D`, `Dᵀ` and `𝐇` by composition, inversion and
the addition of the regularisations `Q₀`, `P₀`, and the symbols of their vertices follow along.
Each rule needs, besides the symbols of the vertices of the factors (`HasVertexSymbolsAlong`),
that the factors be covariant near `0` under the translations, of class `C²` at `0`, and that
their values at `0` have fibre symbols.  A **vertex family** (`IsVertexFamilyAlong`, on the tori
`(ℤ/K_a)^4` along a filter on the indices `a`; `IsVertexFamily` for all the tori `K : ℕ+`)
bundles these data, with the four symbols bundled as `VertexSymbols`, so that the rules are dot
calls whose symbols are the operations of `VertexSymbols`:

* `IsVertexFamilyAlong.comp`: `b ↦ Γ(b) F(b)` has the symbols `τ.comp σ`
  (`HasVertexSymbolsAlong.comp`);
* `IsVertexFamilyAlong.inverse`, `IsVertexFamilyAlong.ringInverse`: `b ↦ A(b)⁻¹` has the symbols
  `σ.inverse g₀`, given the symbol `g₀` at `0` of the inverse (`HasVertexSymbolsAlong.inverse`);
* `IsVertexFamilyAlong.add_const`: `b ↦ A(b) + C` for `C` commuting with the translations has the
  symbols `σ + const c₀` (`HasVertexSymbolsAlong.add_const`), and `IsVertexFamilyAlong.const_sub`
  for `b ↦ C - A(b)`, `IsVertexFamilyAlong.one_sub` for `b ↦ 1 - A(b)`;
* `IsVertexFamilyAlong.add`, `IsVertexFamilyAlong.neg`, `IsVertexFamilyAlong.sub`: sums,
  negatives and differences, with the sums of the symbols (`HasVertexSymbolsAlong.add`);
* `IsVertexFamilyAlong.withSymbolZero`, `IsVertexFamilyAlong.congr_symbol_zero`: the symbol at
  `0` may be replaced by any other symbol at `0` of the family;
  `IsVertexFamilyAlong.withVertexSymbols`: the symbols of the vertices by any other symbols of the
  vertices.

## Main definitions

* `IsVertexFamilyAlong l c c' e e' ρ σ A s`: `A` is a vertex family along `l`, with the symbol
  `s.f₀` at `0` and the symbols `s.s₁`, `s.s₁'`, `s.s₂` of its vertices.
* `IsVertexFamily c c' e e' ρ σ A s`: the same on all the tori `(ℤ/K)^4`, `K : ℕ+`.

## Implementation notes

The symbols are bundled (`VertexSymbols`) rather than written out as functions: the symbols of a
composite written out repeat those of its factors, and the kernel's check of nested composites of
families with explicit symbols timed out.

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
  {α : Type*} {l : Filter α} {K : α → ℕ} [∀ a, NeZero (K a)]
  {Y Y' V W : α → Type*} [∀ a, AddAction (Site (K a)) (Y a)] [∀ a, AddAction (Site (K a)) (Y' a)]
  [∀ a, NormedAddCommGroup (V a)] [∀ a, NormedSpace ℝ (V a)]
  [∀ a, NormedAddCommGroup (W a)] [∀ a, NormedSpace ℝ (W a)]

variable (l) in
/-- **A vertex family** (Supplement `S-prop:bare-polarisation`, Step 2; `S-sec:symbols`,
"Symbols"): families `A_a(q)` of maps of the real fields of the tori `(ℤ/K_a)^4`, along a filter
`l` on the indices `a`, between representations `ρ`, `σ` of the translations complexified along
`e`, `e'`, which are covariant near `0` under the translations of the fields, of class `C²` at
`0`, whose values at `0` have the fibre symbol `s.f₀(p')` off the cosets `ℤψ_q`, and whose
vertices have the symbols `s.s₁`, `s.s₁'`, `s.s₂` (`HasVertexSymbolsAlong`), the symbols being
eventual along `l`.  These are the data of the rules for composites, inverses and constants
(`IsVertexFamilyAlong.comp`, `IsVertexFamilyAlong.inverse`, `IsVertexFamilyAlong.add_const`). -/
structure IsVertexFamilyAlong (c : ∀ a, AddAction.FundamentalChart (Site (K a)) D (Y a))
    (c' : ∀ a, AddAction.FundamentalChart (Site (K a)) D' (Y' a))
    (e : ∀ a, RealForm (V a) (Y a → V')) (e' : ∀ a, RealForm (W a) (Y' a → W'))
    (ρ : ∀ a, Representation ℝ (Multiplicative (Site (K a))) (V a))
    (σ : ∀ a, Representation ℝ (Multiplicative (Site (K a))) (W a))
    (A : ∀ a, Site (K a) → (Fin 4 × Site (K a) → E) → V a →L[ℝ] W a)
    (s : VertexSymbols E D V' D' W') : Prop where
  /-- The translations of the complex fields of the source complexify `ρ`. -/
  isComplexification_left :
    ∀ a, (e a).IsComplexification (ρ a) (translation ℂ V' (Site (K a)) (Y a))
  /-- The translations of the complex fields of the target complexify `σ`. -/
  isComplexification_right :
    ∀ a, (e' a).IsComplexification (σ a) (translation ℂ W' (Site (K a)) (Y' a))
  /-- The family is covariant near `0` under the translations of the fields. -/
  isCovariantNear : ∀ (a : α) q,
    (translation ℝ E (Site (K a)) (Fin 4 × Site (K a))).IsCovariantNear (ρ a) (σ a) (A a q) 0
  /-- The family is of class `C²` at `0`. -/
  contDiffAt : ∀ a q, ContDiffAt ℝ 2 (A a q) 0
  /-- The fibres of the complex extensions of the values at `0` have the symbol `s.f₀`. -/
  symbol_zero : IsTorusSymbolAlong l K {0} (fun a q' q ↦ blochFibre (c a) (c' a) (planeWave q')
    ((e a).extendHom (e' a) (A a q 0 : V a →ₗ[ℝ] W a))) fun p' _ ↦ s.f₀ p'
  /-- The vertices have the symbols `s.s₁`, `s.s₁'`, `s.s₂`. -/
  hasVertexSymbols : HasVertexSymbolsAlong l c c' e e' A s.s₁ s.s₁' s.s₂

/-- **A vertex family on the tori `(ℤ/K)^4`, `K : ℕ+`** (`IsVertexFamilyAlong` for the family of
all the tori). -/
abbrev IsVertexFamily {Y Y' V W : ℕ+ → Type*} [∀ K : ℕ+, AddAction (Site K) (Y K)]
    [∀ K : ℕ+, AddAction (Site K) (Y' K)] [∀ K, NormedAddCommGroup (V K)]
    [∀ K, NormedSpace ℝ (V K)] [∀ K, NormedAddCommGroup (W K)] [∀ K, NormedSpace ℝ (W K)]
    (c : ∀ K : ℕ+, AddAction.FundamentalChart (Site K) D (Y K))
    (c' : ∀ K : ℕ+, AddAction.FundamentalChart (Site K) D' (Y' K))
    (e : ∀ K : ℕ+, RealForm (V K) (Y K → V')) (e' : ∀ K : ℕ+, RealForm (W K) (Y' K → W'))
    (ρ : ∀ K : ℕ+, Representation ℝ (Multiplicative (Site K)) (V K))
    (σ : ∀ K : ℕ+, Representation ℝ (Multiplicative (Site K)) (W K))
    (A : ∀ K : ℕ+, Site K → (Fin 4 × Site K → E) → V K →L[ℝ] W K)
    (s : VertexSymbols E D V' D' W') : Prop :=
  IsVertexFamilyAlong Filter.atTop (K := fun K : ℕ+ ↦ (K : ℕ)) c c' e e' ρ σ A s

end Def

section Rules

variable {D D' D'' E V' W' U' : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [AddCommGroup V'] [Module ℂ V'] [AddCommGroup W'] [Module ℂ W'] [AddCommGroup U'] [Module ℂ U']
  [TopologicalSpace ((D → V') →ₗ[ℂ] (D' → W'))] [IsModuleTopology ℂ ((D → V') →ₗ[ℂ] (D' → W'))]
  {α : Type*} {l : Filter α} {K : α → ℕ} [∀ a, NeZero (K a)]
  {Y Y' Y'' V W U : α → Type*} [∀ a, AddAction (Site (K a)) (Y a)]
  [∀ a, AddAction (Site (K a)) (Y' a)] [∀ a, AddAction (Site (K a)) (Y'' a)]
  [∀ a, NormedAddCommGroup (V a)] [∀ a, NormedSpace ℝ (V a)]
  [∀ a, NormedAddCommGroup (W a)] [∀ a, NormedSpace ℝ (W a)]
  [∀ a, NormedAddCommGroup (U a)] [∀ a, NormedSpace ℝ (U a)]
  {c : ∀ a, AddAction.FundamentalChart (Site (K a)) D (Y a)}
  {c' : ∀ a, AddAction.FundamentalChart (Site (K a)) D' (Y' a)}
  {c'' : ∀ a, AddAction.FundamentalChart (Site (K a)) D'' (Y'' a)}
  {e : ∀ a, RealForm (V a) (Y a → V')} {e' : ∀ a, RealForm (W a) (Y' a → W')}
  {e'' : ∀ a, RealForm (U a) (Y'' a → U')}
  {ρ : ∀ a, Representation ℝ (Multiplicative (Site (K a))) (V a)}
  {σ : ∀ a, Representation ℝ (Multiplicative (Site (K a))) (W a)}
  {π : ∀ a, Representation ℝ (Multiplicative (Site (K a))) (U a)}
  {A : ∀ a, Site (K a) → (Fin 4 × Site (K a) → E) → V a →L[ℝ] W a}
  {s : VertexSymbols E D V' D' W'}

open VertexSymbols

/-- **The identity has the fibre symbol `1`**: the fibres of the complex extension of the
identity are the identities (`RealForm.extend_id`, `blochFibre_id`). -/
theorem isTorusSymbolAlong_blochFibre_extendHom_one (S : Finset ℤ)
    [TopologicalSpace ((D → V') →ₗ[ℂ] (D → V'))] :
    IsTorusSymbolAlong l K S (fun a q' (_ : Site (K a)) ↦ blochFibre (c a) (c a) (planeWave q')
      ((e a).extendHom (e a) ((1 : V a →L[ℝ] V a) : V a →ₗ[ℝ] V a))) fun _ _ ↦ 1 where
  periodic_left _ _ _ _ := rfl
  periodic_right _ _ _ _ := rfl
  continuousOn := continuousOn_const
  eventually_apply_torusMomentum := .of_forall fun a _ _ q' _ ↦ by
    simp only [ContinuousLinearMap.toLinearMap_one, RealForm.extendHom_self, Module.End.one_eq_id,
      RealForm.extend_id, blochFibre_id]

namespace IsVertexFamilyAlong

omit [IsModuleTopology ℂ ((D → V') →ₗ[ℂ] (D' → W'))] in
/-- **The symbol at `0` of a vertex family may be replaced by any symbol at `0` of the family**:
if the fibres of the values at `0` also have the symbol `g₀`, then `A` is a vertex family with the
symbols `s.withSymbolZero g₀`. -/
theorem withSymbolZero (h : IsVertexFamilyAlong l c c' e e' ρ σ A s)
    {g₀ : EuclideanSpace ℝ (Fin 4) → (D → V') →ₗ[ℂ] (D' → W')}
    (hg₀ : IsTorusSymbolAlong l K {0} (fun a q' q ↦ blochFibre (c a) (c' a) (planeWave q')
      ((e a).extendHom (e' a) (A a q 0 : V a →ₗ[ℝ] W a))) fun p' _ ↦ g₀ p') :
    IsVertexFamilyAlong l c c' e e' ρ σ A (s.withSymbolZero g₀) :=
  { h with symbol_zero := hg₀ }

omit [IsModuleTopology ℂ ((D → V') →ₗ[ℂ] (D' → W'))] in
/-- **The symbols of the vertices may be replaced**: a vertex family with the symbols `s` is one
with the symbols of the vertices replaced by any symbols `t₁`, `t₁'`, `t₂` of its vertices
(`HasVertexSymbolsAlong`), the symbol at `0` kept: the twin of
`IsVertexFamilyAlong.withSymbolZero`. -/
theorem withVertexSymbols (h : IsVertexFamilyAlong l c c' e e' ρ σ A s)
    {t₁ t₁' : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) → Fin 4 → E →
      (D → V') →ₗ[ℂ] (D' → W')}
    {t₂ : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) → Fin 4 → Fin 4 → E →
      (D → V') →ₗ[ℂ] (D' → W')}
    (hv : HasVertexSymbolsAlong l c c' e e' A t₁ t₁' t₂) :
    IsVertexFamilyAlong l c c' e e' ρ σ A (s.withVertexSymbols t₁ t₁' t₂) :=
  { h with hasVertexSymbols := hv }

omit [IsModuleTopology ℂ ((D → V') →ₗ[ℂ] (D' → W'))] in
/-- A vertex family with the symbol `s.f₀` at `0` has every symbol `g₀` equal to `s.f₀` at `0`. -/
theorem congr_symbol_zero (h : IsVertexFamilyAlong l c c' e e' ρ σ A s)
    {g₀ : EuclideanSpace ℝ (Fin 4) → (D → V') →ₗ[ℂ] (D' → W')} (hg : ∀ p', s.f₀ p' = g₀ p') :
    IsVertexFamilyAlong l c c' e e' ρ σ A (s.withSymbolZero g₀) :=
  h.withSymbolZero (h.symbol_zero.congr (fun _ _ _ ↦ rfl) fun p' _ ↦ hg p')

/-- **The rule for constants**: if `A` is a vertex family with the symbols `s` and the maps
`C_a(q)` commute with the translations and have the fibre symbol `c₀`, then `b ↦ A(b) + C` is a
vertex family with the symbols `s + const c₀`: the symbol `s.f₀(p') + c₀(p')` at `0` and the same
symbols of the vertices (`HasVertexSymbolsAlong.add_const`). -/
theorem add_const (h : IsVertexFamilyAlong l c c' e e' ρ σ A s)
    {C : ∀ a, Site (K a) → V a →L[ℝ] W a}
    (hC : ∀ a q, (ρ a).IsIntertwiningMap (σ a) (C a q : V a →ₗ[ℝ] W a))
    {c₀ : EuclideanSpace ℝ (Fin 4) → (D → V') →ₗ[ℂ] (D' → W')}
    (hc₀ : IsTorusSymbolAlong l K {0} (fun a q' q ↦ blochFibre (c a) (c' a) (planeWave q')
      ((e a).extendHom (e' a) (C a q : V a →ₗ[ℝ] W a))) fun p' _ ↦ c₀ p') :
    IsVertexFamilyAlong l c c' e e' ρ σ (fun a q b ↦ A a q b + C a q) (s + const c₀) where
  isComplexification_left := h.isComplexification_left
  isComplexification_right := h.isComplexification_right
  isCovariantNear a q := (h.isCovariantNear a q).add_const (hC a q)
  contDiffAt a q := (h.contDiffAt a q).add contDiffAt_const
  symbol_zero := by
    have := IsModuleTopology.toContinuousAdd ℂ ((D → V') →ₗ[ℂ] (D' → W'))
    refine (h.symbol_zero.add hc₀).congr (fun a q' q ↦ ?_) fun _ _ ↦ rfl
    rw [ContinuousLinearMap.toLinearMap_add, map_add, blochFibre_add]
  hasVertexSymbols := by
    simpa only [add_s₁, add_s₁', add_s₂, const_s₁, const_s₁', const_s₂, add_zero] using
      h.hasVertexSymbols.add_const C

/-- **The rule for sums** (Supplement `S-eq:vertex-symbols`, `S-sec:symbols`): if `A` and `B` are
vertex families with the symbols `s` and `t`, then `b ↦ A(b) + B(b)` is a vertex family with the
symbols `s + t` (`HasVertexSymbolsAlong.add`). -/
theorem add (hA : IsVertexFamilyAlong l c c' e e' ρ σ A s)
    {B : ∀ a, Site (K a) → (Fin 4 × Site (K a) → E) → V a →L[ℝ] W a}
    {t : VertexSymbols E D V' D' W'} (hB : IsVertexFamilyAlong l c c' e e' ρ σ B t) :
    IsVertexFamilyAlong l c c' e e' ρ σ (fun a q b ↦ A a q b + B a q b) (s + t) :=
  have := IsModuleTopology.toContinuousAdd ℂ ((D → V') →ₗ[ℂ] (D' → W'))
  { isComplexification_left := hA.isComplexification_left
    isComplexification_right := hA.isComplexification_right
    isCovariantNear := fun a q ↦ (hA.isCovariantNear a q).add (hB.isCovariantNear a q)
    contDiffAt := fun a q ↦ (hA.contDiffAt a q).add (hB.contDiffAt a q)
    symbol_zero := (hA.symbol_zero.add hB.symbol_zero).congr (fun a q' q ↦ by
      rw [ContinuousLinearMap.toLinearMap_add, map_add, blochFibre_add]) fun _ _ ↦ rfl
    hasVertexSymbols := hA.hasVertexSymbols.add hA.contDiffAt hB.contDiffAt hB.hasVertexSymbols }

/-- **The rule for negatives**: if `A` is a vertex family with the symbols `s`, then `b ↦ -A(b)`
is a vertex family with the symbols `-s` (`HasVertexSymbolsAlong.neg`). -/
theorem neg (h : IsVertexFamilyAlong l c c' e e' ρ σ A s) :
    IsVertexFamilyAlong l c c' e e' ρ σ (fun a q b ↦ -A a q b) (-s) :=
  have := IsModuleTopology.continuousNeg ℂ ((D → V') →ₗ[ℂ] (D' → W'))
  { isComplexification_left := h.isComplexification_left
    isComplexification_right := h.isComplexification_right
    isCovariantNear := fun a q ↦ (h.isCovariantNear a q).neg
    contDiffAt := fun a q ↦ (h.contDiffAt a q).neg
    symbol_zero := h.symbol_zero.neg.congr (fun a q' q ↦ by
      rw [ContinuousLinearMap.toLinearMap_neg, map_neg, blochFibre_neg]) fun _ _ ↦ rfl
    hasVertexSymbols := h.hasVertexSymbols.neg }

/-- **The rule for differences** (`IsVertexFamilyAlong.add`, `IsVertexFamilyAlong.neg`): if `A`
and `B` are vertex families with the symbols `s` and `t`, then `b ↦ A(b) - B(b)` is a vertex
family with the symbols `s - t`. -/
theorem sub (hA : IsVertexFamilyAlong l c c' e e' ρ σ A s)
    {B : ∀ a, Site (K a) → (Fin 4 × Site (K a) → E) → V a →L[ℝ] W a}
    {t : VertexSymbols E D V' D' W'} (hB : IsVertexFamilyAlong l c c' e e' ρ σ B t) :
    IsVertexFamilyAlong l c c' e e' ρ σ (fun a q b ↦ A a q b - B a q b) (s - t) := by
  simpa only [sub_eq_add_neg] using hA.add hB.neg

/-- **The rule for a constant minus a family** (`IsVertexFamilyAlong.neg`,
`IsVertexFamilyAlong.add_const`): if `A` is a vertex family with the symbols `s` and the maps
`C_a(q)` commute with the translations and have the fibre symbol `c₀`, then `b ↦ C - A(b)` is a
vertex family with the symbols `const c₀ - s`. -/
theorem const_sub (h : IsVertexFamilyAlong l c c' e e' ρ σ A s)
    {C : ∀ a, Site (K a) → V a →L[ℝ] W a}
    (hC : ∀ a q, (ρ a).IsIntertwiningMap (σ a) (C a q : V a →ₗ[ℝ] W a))
    {c₀ : EuclideanSpace ℝ (Fin 4) → (D → V') →ₗ[ℂ] (D' → W')}
    (hc₀ : IsTorusSymbolAlong l K {0} (fun a q' q ↦ blochFibre (c a) (c' a) (planeWave q')
      ((e a).extendHom (e' a) (C a q : V a →ₗ[ℝ] W a))) fun p' _ ↦ c₀ p') :
    IsVertexFamilyAlong l c c' e e' ρ σ (fun a q b ↦ C a q - A a q b) (const c₀ - s) := by
  simpa only [neg_add_eq_sub] using h.neg.add_const hC hc₀

/-- **The rule for `1` minus a family of operators** (`IsVertexFamilyAlong.const_sub` with the
identity, `isTorusSymbolAlong_blochFibre_extendHom_one`): if `A` is a vertex family with the symbols
`s`, then `b ↦ 1 - A(b)` is a vertex family with the symbols `const 1 - s`, such as `1 - Π̃` for
the projection `Π̃` of the cosets. -/
theorem one_sub [TopologicalSpace ((D → V') →ₗ[ℂ] (D → V'))]
    [IsModuleTopology ℂ ((D → V') →ₗ[ℂ] (D → V'))]
    {A : ∀ a, Site (K a) → (Fin 4 × Site (K a) → E) → V a →L[ℝ] V a}
    {s : VertexSymbols E D V' D V'} (h : IsVertexFamilyAlong l c c e e ρ ρ A s) :
    IsVertexFamilyAlong l c c e e ρ ρ (fun a q b ↦ 1 - A a q b) (const 1 - s) :=
  h.const_sub (C := fun _ _ ↦ 1)
    (fun a _ ↦ by
      simpa only [ContinuousLinearMap.toLinearMap_one, Module.End.one_eq_id] using
        (ρ a).isIntertwiningMap_id)
    (isTorusSymbolAlong_blochFibre_extendHom_one {0})

/-! The rules for composites and inverses use the finite dimensions. -/

variable [FiniteDimensional ℝ E] [FiniteDimensional ℂ V'] [FiniteDimensional ℂ W']
  [FiniteDimensional ℂ U'] [Finite D] [Finite D'] [Finite D''] [∀ a, FiniteDimensional ℝ (V a)]
  [∀ a, FiniteDimensional ℝ (W a)]

omit [FiniteDimensional ℂ V'] [Finite D] in
/-- **The rule for composites** (Supplement `S-eq:vertex-symbols`, `S-sec:symbols`): if `F` and
`Γ` are vertex families with the symbols `s` and `t`, then `b ↦ Γ(b) F(b)` is a vertex family
with the symbols `t.comp s`: the symbol `g₀(p') f₀(p')` at `0`
(`IsTorusSymbolAlong.blochFibre_extendHom_comp_zero`) and the symbols of the Leibniz rules for its
vertices (`HasVertexSymbolsAlong.comp`). -/
theorem comp [TopologicalSpace ((D' → W') →ₗ[ℂ] (D'' → U'))]
    [IsModuleTopology ℂ ((D' → W') →ₗ[ℂ] (D'' → U'))]
    [TopologicalSpace ((D → V') →ₗ[ℂ] (D'' → U'))]
    [IsModuleTopology ℂ ((D → V') →ₗ[ℂ] (D'' → U'))]
    {Γ : ∀ a, Site (K a) → (Fin 4 × Site (K a) → E) → W a →L[ℝ] U a}
    {t : VertexSymbols E D' W' D'' U'}
    (hΓ : IsVertexFamilyAlong l c' c'' e' e'' σ π Γ t)
    (hF : IsVertexFamilyAlong l c c' e e' ρ σ A s) :
    IsVertexFamilyAlong l c c'' e e'' ρ π (fun a q b ↦ (Γ a q b).comp (A a q b)) (t.comp s) where
  isComplexification_left := hF.isComplexification_left
  isComplexification_right := hΓ.isComplexification_right
  isCovariantNear a q := (hΓ.isCovariantNear a q).comp (hF.isCovariantNear a q)
  contDiffAt a q := (hΓ.contDiffAt a q).clm_comp (hF.contDiffAt a q)
  symbol_zero := IsTorusSymbolAlong.blochFibre_extendHom_comp_zero hF.isComplexification_left
    hF.isComplexification_right hF.isCovariantNear hF.symbol_zero hΓ.symbol_zero
  hasVertexSymbols := HasVertexSymbolsAlong.comp hF.isComplexification_left
    hF.isComplexification_right hF.isCovariantNear hF.contDiffAt hΓ.contDiffAt hF.symbol_zero
    hΓ.symbol_zero hF.hasVertexSymbols hΓ.hasVertexSymbols

omit [Finite D''] in
/-- **The rule for inverses** (Supplement `S-prop:bare-polarisation`, Step 2): if `A` is a vertex
family with the symbols `s`, invertible at `0`, and the fibres of the complex extensions of the
inverses at `0` have the symbol `g₀`, then `b ↦ A(b)⁻¹` is a vertex family with the symbols
`s.inverse g₀`: the symbol `g₀` at `0` and the symbols of the expansion of the inverse for its
vertices (`HasVertexSymbolsAlong.inverse`). -/
theorem inverse [TopologicalSpace ((D' → W') →ₗ[ℂ] (D → V'))]
    [IsModuleTopology ℂ ((D' → W') →ₗ[ℂ] (D → V'))]
    (h : IsVertexFamilyAlong l c c' e e' ρ σ A s) (hA₀ : ∀ a q, (A a q 0).IsInvertible)
    {g₀ : EuclideanSpace ℝ (Fin 4) → (D' → W') →ₗ[ℂ] (D → V')}
    (hg₀ : IsTorusSymbolAlong l K {0} (fun a q' q ↦ blochFibre (c' a) (c a) (planeWave q')
      ((e' a).extendHom (e a) ((A a q 0).inverse : W a →ₗ[ℝ] V a))) fun p' _ ↦ g₀ p') :
    IsVertexFamilyAlong l c' c e' e σ ρ (fun a q b ↦ (A a q b).inverse) (s.inverse g₀) where
  isComplexification_left := h.isComplexification_right
  isComplexification_right := h.isComplexification_left
  isCovariantNear a q := (h.isCovariantNear a q).inverse
  contDiffAt a q := (h.contDiffAt a q).clm_inverse (hA₀ a q)
  symbol_zero := hg₀
  hasVertexSymbols := h.hasVertexSymbols.inverse h.isComplexification_left
    h.isComplexification_right h.isCovariantNear h.contDiffAt hA₀ hg₀

omit [Finite D''] in
/-- **The rule for inverses of families of operators** (`IsVertexFamilyAlong.inverse` for
`Ring.inverse`, `ContinuousLinearMap.ringInverse_eq_inverse`): the fibre symbols of the inverses
at `0` of the families regularised on the cosets `ℤψ_q` are given by
`isTorusSymbolAlong_blochFibre_extend_ringInverse_add_realBlochProj`. -/
theorem ringInverse [TopologicalSpace ((D → V') →ₗ[ℂ] (D → V'))]
    [IsModuleTopology ℂ ((D → V') →ₗ[ℂ] (D → V'))]
    {A : ∀ a, Site (K a) → (Fin 4 × Site (K a) → E) → V a →L[ℝ] V a}
    {s : VertexSymbols E D V' D V'}
    (h : IsVertexFamilyAlong l c c e e ρ ρ A s) (hA₀ : ∀ a q, IsUnit (A a q 0))
    {g₀ : EuclideanSpace ℝ (Fin 4) → (D → V') →ₗ[ℂ] (D → V')}
    (hg₀ : IsTorusSymbolAlong l K {0} (fun a q' q ↦ blochFibre (c a) (c a) (planeWave q')
      ((e a).extend ((Ring.inverse (A a q 0) : V a →L[ℝ] V a) : V a →ₗ[ℝ] V a)))
      fun p' _ ↦ g₀ p') :
    IsVertexFamilyAlong l c c e e ρ ρ (fun a q b ↦ Ring.inverse (A a q b)) (s.inverse g₀) := by
  simp only [ContinuousLinearMap.ringInverse_eq_inverse, ← RealForm.extendHom_self] at hg₀ ⊢
  exact h.inverse (fun a q ↦ (hA₀ a q).isInvertible) hg₀

end IsVertexFamilyAlong

end Rules

end CoreLean.WilsonLoop
