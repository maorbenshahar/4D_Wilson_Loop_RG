import CoreLean.WilsonLoop.Core.BlochVertexAdjoint

/-!
# Bloch vertex families: the calculus of the symbols of the vertices at the Bloch waves

Supplement `S-sec:symbols` ("Symbols"), `S-eq:vertex-symbols`: the operators of a step, such as
`Γ = C^* Δ C`, are composites and transposes of families `z ↦ A(z)` of maps of the `ℓ²` fields of
the coarse lattice indexed by a field `z` of a finer lattice, and the symbols of their vertices at
the Bloch waves follow along.  Each rule needs, besides the symbols of the vertices of the factors
(`HasBlochVertexSymbolsAlong`), that the factors be covariant near `0` under the translations, of
class `C²` at `0`, and that their values at `0` have fibre symbols.  A **Bloch vertex family**
(`IsBlochVertexFamilyAlong`) bundles these data, with the five symbols bundled as
`BlochVertexSymbols`, so that the rules are dot calls whose symbols are the operations of
`BlochVertexSymbols`, as `IsVertexFamilyAlong` does for the families of the fields of the coarse
lattice itself:

* `IsBlochVertexFamilyAlong.comp`: `z ↦ Γ(z) F(z)` has the symbols `t.comp s`
  (`HasBlochVertexSymbolsAlong.comp`, `IsTorusSymbolAlong.blochFibre_extendHom_comp_zero`);
* `IsBlochVertexFamilyAlong.inverse`: `z ↦ A(z)⁻¹` has the symbols `s.inverse g₀`, `g₀` the fibre
  symbol of the inverse at `0` (`HasBlochVertexSymbolsAlong.inverse`);
* `IsBlochVertexFamilyAlong.adjoint`: `z ↦ A(z)ᵀ` has the symbols `s.adjoint eZ e₀ e₀'`
  (`HasBlochVertexSymbolsAlong.adjoint`, `IsTorusSymbolAlong.blochFibre_extendHom_adjoint_zero`).

The covariance and the smoothness are asked eventually along the filter only: the families of the
steps are those of tori of large side.

## Main definitions

* `BlochVertexSymbols`: the symbol at `0` and the four symbols of the vertices at the Bloch waves,
  with `BlochVertexSymbols.comp`, `BlochVertexSymbols.inverse` and `BlochVertexSymbols.adjoint`.
* `IsBlochVertexFamilyAlong l c c' cz e e' ez ζ ρ σ A s`: `A` is a Bloch vertex family along `l`.

## Main statements

* `IsBlochVertexFamilyAlong.comp`: the rule for composites.
* `IsBlochVertexFamilyAlong.inverse`: the rule for inverses.
* `IsBlochVertexFamilyAlong.adjoint`: the rule for transposes.

## Implementation notes

The symbols are bundled, as for `IsVertexFamilyAlong`: the symbols of a composite written out
repeat those of its factors.

## References

* Supplement (`BALABAN_SUPPLEMENT.tex`) `S-sec:symbols` ("Symbols"), `S-eq:vertex-symbols`.
-/

open Filter Representation AddAction

noncomputable section

namespace CoreLean.WilsonLoop

attribute [local instance] AddAction.prodSnd

/-! ### The symbols -/

/-- **The symbols of a Bloch vertex family** (Supplement `S-eq:vertex-symbols`): the fibre
symbol `f₀(p')` of the value at `0`, and the symbols of the vertices at the Bloch waves with the
values `u` on the cell (`HasBlochVertexSymbolsAlong`): `g₁(p', p) u` at those of `q`,
`g₁'(p', p) u` at those of `-q`, `g₁₀(p') u` at those of `0`, and `g₂(p', p) u u'` for the
second derivative at those of `-q` and `q`. -/
@[ext]
structure BlochVertexSymbols (Dz Z' D V' D' W' : Type*) [AddCommGroup Z'] [Module ℂ Z']
    [AddCommGroup V'] [Module ℂ V'] [AddCommGroup W'] [Module ℂ W'] where
  /-- The fibre symbol of the family at `z = 0`. -/
  f₀ : EuclideanSpace ℝ (Fin 4) → (D → V') →ₗ[ℂ] (D' → W')
  /-- The symbols of the vertices at the Bloch waves of `q`. -/
  g₁ : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) →
    (Dz → Z') →ₗ[ℂ] (D → V') →ₗ[ℂ] (D' → W')
  /-- The symbols of the vertices at the Bloch waves of `-q`. -/
  g₁' : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) →
    (Dz → Z') →ₗ[ℂ] (D → V') →ₗ[ℂ] (D' → W')
  /-- The symbols of the vertices at the Bloch waves of `0`. -/
  g₁₀ : EuclideanSpace ℝ (Fin 4) → (Dz → Z') →ₗ[ℂ] (D → V') →ₗ[ℂ] (D' → W')
  /-- The symbols of the vertices of second order at the Bloch waves of `-q` and `q`. -/
  g₂ : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) →
    (Dz → Z') →ₗ[ℂ] (Dz → Z') →ₗ[ℂ] (D → V') →ₗ[ℂ] (D' → W')

namespace BlochVertexSymbols

variable {Dz Z' D V' D' W' D'' U' : Type*} [AddCommGroup Z'] [Module ℂ Z'] [AddCommGroup V']
  [Module ℂ V'] [AddCommGroup W'] [Module ℂ W'] [AddCommGroup U'] [Module ℂ U']

/-- **The symbols of a composite** (Supplement `S-eq:vertex-symbols`): the symbols of
`z ↦ Γ(z) F(z)` from those `t` of `Γ` and `s` of `F`, by the Leibniz rules with each factor at
its quasi-momentum (`HasBlochVertexSymbolsAlong.comp`):
* `g₀(p') f₀(p')` at `0`;
* `t₁(p', p) u f₀(p') + g₀(p' + p) s₁(p', p) u` at the Bloch waves of `q`;
* `t₁'(p', p) u f₀(p') + g₀(p' - p) s₁'(p', p) u` at those of `-q`;
* `t₁₀(p') u f₀(p') + g₀(p') s₁₀(p') u` at those of `0`;
* `t₂(p', p) u u' f₀(p') + t₁'(p' + p, p) u s₁(p', p) u' + t₁(p' - p, p) u' s₁'(p', p) u +
  g₀(p') s₂(p', p) u u'` for the vertices of second order. -/
@[simps]
def comp (t : BlochVertexSymbols Dz Z' D' W' D'' U') (s : BlochVertexSymbols Dz Z' D V' D' W') :
    BlochVertexSymbols Dz Z' D V' D'' U' where
  f₀ p' := t.f₀ p' ∘ₗ s.f₀ p'
  g₁ p' p := LinearMap.lcomp ℂ _ (s.f₀ p') ∘ₗ t.g₁ p' p +
    LinearMap.llcomp ℂ _ _ _ (t.f₀ (p' + p)) ∘ₗ s.g₁ p' p
  g₁' p' p := LinearMap.lcomp ℂ _ (s.f₀ p') ∘ₗ t.g₁' p' p +
    LinearMap.llcomp ℂ _ _ _ (t.f₀ (p' - p)) ∘ₗ s.g₁' p' p
  g₁₀ p' := LinearMap.lcomp ℂ _ (s.f₀ p') ∘ₗ t.g₁₀ p' +
    LinearMap.llcomp ℂ _ _ _ (t.f₀ p') ∘ₗ s.g₁₀ p'
  g₂ p' p := (t.g₂ p' p).compr₂ (LinearMap.lcomp ℂ _ (s.f₀ p')) +
    (LinearMap.llcomp ℂ _ _ _).compl₁₂ (t.g₁' (p' + p) p) (s.g₁ p' p) +
    ((LinearMap.llcomp ℂ _ _ _).compl₁₂ (t.g₁ (p' - p) p) (s.g₁' p' p)).flip +
    (s.g₂ p' p).compr₂ (LinearMap.llcomp ℂ _ _ _ (t.f₀ p'))

/-- **The symbols of the inverses** (`HasBlochVertexSymbolsAlong.inverse`): the symbols of
`z ↦ A(z)⁻¹` from those `s` of `A` and the fibre symbol `g₀` of the inverse at `0`, by the
expansion of the inverse with each factor at its quasi-momentum:
* `g₀(p')` at `0`;
* `-g₀(p' + p) s₁(p', p) u g₀(p')` at the Bloch waves of `q`;
* `-g₀(p' - p) s₁'(p', p) u g₀(p')` at those of `-q`;
* `-g₀(p') s₁₀(p') u g₀(p')` at those of `0`;
* `g₀(p') s₁'(p' + p, p) u g₀(p' + p) s₁(p', p) u' g₀(p') +
  g₀(p') s₁(p' - p, p) u' g₀(p' - p) s₁'(p', p) u g₀(p') - g₀(p') s₂(p', p) u u' g₀(p')` for the
  vertices of second order. -/
@[simps]
def inverse (g₀ : EuclideanSpace ℝ (Fin 4) → (D' → W') →ₗ[ℂ] (D → V'))
    (s : BlochVertexSymbols Dz Z' D V' D' W') : BlochVertexSymbols Dz Z' D' W' D V' where
  f₀ := g₀
  g₁ p' p := -(LinearMap.llcomp ℂ _ _ _ (g₀ (p' + p)) ∘ₗ LinearMap.lcomp ℂ _ (g₀ p') ∘ₗ s.g₁ p' p)
  g₁' p' p := -(LinearMap.llcomp ℂ _ _ _ (g₀ (p' - p)) ∘ₗ LinearMap.lcomp ℂ _ (g₀ p') ∘ₗ
    s.g₁' p' p)
  g₁₀ p' := -(LinearMap.llcomp ℂ _ _ _ (g₀ p') ∘ₗ LinearMap.lcomp ℂ _ (g₀ p') ∘ₗ s.g₁₀ p')
  g₂ p' p := (LinearMap.llcomp ℂ _ _ _).compl₁₂
      (LinearMap.llcomp ℂ _ _ _ (g₀ p') ∘ₗ s.g₁' (p' + p) p)
      (LinearMap.llcomp ℂ _ _ _ (g₀ (p' + p)) ∘ₗ LinearMap.lcomp ℂ _ (g₀ p') ∘ₗ s.g₁ p' p) +
    ((LinearMap.llcomp ℂ _ _ _).compl₁₂
      (LinearMap.llcomp ℂ _ _ _ (g₀ p') ∘ₗ s.g₁ (p' - p) p)
      (LinearMap.llcomp ℂ _ _ _ (g₀ (p' - p)) ∘ₗ LinearMap.lcomp ℂ _ (g₀ p') ∘ₗ
        s.g₁' p' p)).flip -
    (s.g₂ p' p).compr₂ (LinearMap.llcomp ℂ _ _ _ (g₀ p') ∘ₗ LinearMap.lcomp ℂ _ (g₀ p'))

variable {Z₀ E₀ E₀' V₀ W₀ : Type*} [AddCommGroup Z₀] [Module ℝ Z₀]
  [NormedAddCommGroup E₀] [InnerProductSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  [NormedAddCommGroup E₀'] [InnerProductSpace ℝ E₀'] [FiniteDimensional ℝ E₀'] [AddCommGroup V₀]
  [Module ℂ V₀] [AddCommGroup W₀] [Module ℂ W₀] [Fintype D] [Fintype D']

/-- **The symbols of the transposes** (`HasBlochVertexSymbolsAlong.adjoint`): the symbols of
`z ↦ A(z)ᵀ` from those `s` of `A`, with `T^*` the adjoint for the extended inner products of the
cells (`RealForm.adjoint`) and `ū` the conjugate of the values on the cell along `eZ`
(`RealForm.conjAdjoint`, `RealForm.conjAdjoint₂`):
* `f₀(p')^*` at `0`;
* `u ↦ g₁'(p' + p, p)(ū)^*` at the Bloch waves of `q`;
* `u ↦ g₁(p' - p, p)(ū)^*` at those of `-q`;
* `u ↦ g₁₀(p')(ū)^*` at those of `0`;
* `(u, u') ↦ g₂(p', p)(ū', ū)^*` for the vertices of second order. -/
@[simps]
def adjoint (eZ : RealForm Z₀ Z') (e₀ : RealForm E₀ V₀) (e₀' : RealForm E₀' W₀)
    (s : BlochVertexSymbols Dz Z' D V₀ D' W₀) : BlochVertexSymbols Dz Z' D' W₀ D V₀ where
  f₀ p' := (RealForm.piLp (fun _ : D ↦ e₀) 2).adjoint (RealForm.piLp (fun _ : D' ↦ e₀') 2)
    (s.f₀ p')
  g₁ p' p := (RealForm.pi fun _ : Dz ↦ eZ).conjAdjoint (RealForm.piLp (fun _ : D ↦ e₀) 2)
    (RealForm.piLp (fun _ : D' ↦ e₀') 2) (s.g₁' (p' + p) p)
  g₁' p' p := (RealForm.pi fun _ : Dz ↦ eZ).conjAdjoint (RealForm.piLp (fun _ : D ↦ e₀) 2)
    (RealForm.piLp (fun _ : D' ↦ e₀') 2) (s.g₁ (p' - p) p)
  g₁₀ p' := (RealForm.pi fun _ : Dz ↦ eZ).conjAdjoint (RealForm.piLp (fun _ : D ↦ e₀) 2)
    (RealForm.piLp (fun _ : D' ↦ e₀') 2) (s.g₁₀ p')
  g₂ p' p := (RealForm.pi fun _ : Dz ↦ eZ).conjAdjoint₂ (RealForm.piLp (fun _ : D ↦ e₀) 2)
    (RealForm.piLp (fun _ : D' ↦ e₀') 2) (s.g₂ p' p).flip

end BlochVertexSymbols

/-! ### Bloch vertex families -/

section Def

variable {D D' Dz V' W' Z' : Type*} [AddCommGroup V'] [Module ℂ V'] [AddCommGroup W']
  [Module ℂ W'] [AddCommGroup Z'] [Module ℂ Z'] [TopologicalSpace ((D → V') →ₗ[ℂ] (D' → W'))]
  {α : Type*} {K : α → ℕ} [∀ a, NeZero (K a)] {Y Y' Yz V W Z : α → Type*}
  [∀ a, AddAction (Site (K a)) (Y a)] [∀ a, AddAction (Site (K a)) (Y' a)]
  [∀ a, AddAction (Site (K a)) (Yz a)]
  [∀ a, NormedAddCommGroup (V a)] [∀ a, NormedSpace ℝ (V a)] [∀ a, NormedAddCommGroup (W a)]
  [∀ a, NormedSpace ℝ (W a)] [∀ a, NormedAddCommGroup (Z a)] [∀ a, NormedSpace ℝ (Z a)]

/-- **A Bloch vertex family** (Supplement `S-sec:symbols`, "Symbols", `S-eq:vertex-symbols`):
families `A_a(q)` of maps, indexed by the fields `z` of a finer lattice, of the real fields of the
tori `(ℤ/K_a)^4`, along a filter `l` on the indices `a`, between representations `ρ`, `σ` of the
translations complexified along `e`, `e'`, the translations `ζ` of the fields `z` complexified
along `ez`, which are eventually along `l` covariant near `0` under the translations and of class
`C²` at `0`, whose values at `0` have the fibre symbol `s.f₀(p')` off the cosets `ℤψ_q`, and whose
vertices at the Bloch waves have the symbols `s.g₁`, `s.g₁'`, `s.g₁₀`, `s.g₂`
(`HasBlochVertexSymbolsAlong`).  These are the data of the rules for composites, inverses and
transposes (`IsBlochVertexFamilyAlong.comp`, `IsBlochVertexFamilyAlong.inverse`,
`IsBlochVertexFamilyAlong.adjoint`). -/
structure IsBlochVertexFamilyAlong (l : Filter α) (c : ∀ a, FundamentalChart (Site (K a)) D (Y a))
    (c' : ∀ a, FundamentalChart (Site (K a)) D' (Y' a))
    (cz : ∀ a, FundamentalChart (Site (K a)) Dz (Yz a))
    (e : ∀ a, RealForm (V a) (Y a → V')) (e' : ∀ a, RealForm (W a) (Y' a → W'))
    (ez : ∀ a, RealForm (Z a) (Yz a → Z'))
    (ζ : ∀ a, Representation ℝ (Multiplicative (Site (K a))) (Z a))
    (ρ : ∀ a, Representation ℝ (Multiplicative (Site (K a))) (V a))
    (σ : ∀ a, Representation ℝ (Multiplicative (Site (K a))) (W a))
    (A : ∀ a, Site (K a) → Z a → V a →L[ℝ] W a) (s : BlochVertexSymbols Dz Z' D V' D' W') :
    Prop where
  /-- The translations of the complex fields `z` complexify `ζ`. -/
  isComplexification_field :
    ∀ a, (ez a).IsComplexification (ζ a) (translation ℂ Z' (Site (K a)) (Yz a))
  /-- The translations of the complex fields of the source complexify `ρ`. -/
  isComplexification_left :
    ∀ a, (e a).IsComplexification (ρ a) (translation ℂ V' (Site (K a)) (Y a))
  /-- The translations of the complex fields of the target complexify `σ`. -/
  isComplexification_right :
    ∀ a, (e' a).IsComplexification (σ a) (translation ℂ W' (Site (K a)) (Y' a))
  /-- The family is eventually covariant near `0` under the translations of the fields. -/
  isCovariantNear : ∀ᶠ a in l, ∀ q, (ζ a).IsCovariantNear (ρ a) (σ a) (A a q) 0
  /-- The family is eventually of class `C²` at `0`. -/
  contDiffAt : ∀ᶠ a in l, ∀ q, ContDiffAt ℝ 2 (A a q) 0
  /-- The fibres of the complex extensions of the values at `0` have the symbol `s.f₀`. -/
  symbol_zero : IsTorusSymbolAlong l K {0} (fun a q' q ↦ blochFibre (c a) (c' a) (planeWave q')
    ((e a).extendHom (e' a) (A a q 0 : V a →ₗ[ℝ] W a))) fun p' _ ↦ s.f₀ p'
  /-- The vertices at the Bloch waves have the symbols `s.g₁`, `s.g₁'`, `s.g₁₀`, `s.g₂`. -/
  hasBlochVertexSymbols : HasBlochVertexSymbolsAlong l c c' cz e e' ez A s.g₁ s.g₁' s.g₁₀ s.g₂

end Def

/-! ### The rule for composites -/

section Comp

variable {D D' D'' Dz V' W' U' Z' : Type*} [AddCommGroup V'] [Module ℂ V'] [AddCommGroup W']
  [Module ℂ W'] [AddCommGroup U'] [Module ℂ U'] [AddCommGroup Z'] [Module ℂ Z']
  [FiniteDimensional ℂ W'] [FiniteDimensional ℂ U'] [Finite D'] [Finite D'']
  [TopologicalSpace ((D → V') →ₗ[ℂ] (D' → W'))] [IsModuleTopology ℂ ((D → V') →ₗ[ℂ] (D' → W'))]
  [TopologicalSpace ((D' → W') →ₗ[ℂ] (D'' → U'))]
  [IsModuleTopology ℂ ((D' → W') →ₗ[ℂ] (D'' → U'))]
  [TopologicalSpace ((D → V') →ₗ[ℂ] (D'' → U'))] [IsModuleTopology ℂ ((D → V') →ₗ[ℂ] (D'' → U'))]
  {α : Type*} {l : Filter α} {K : α → ℕ} [∀ a, NeZero (K a)]
  {Y Y' Y'' Yz V W U Z : α → Type*} [∀ a, AddAction (Site (K a)) (Y a)]
  [∀ a, AddAction (Site (K a)) (Y' a)] [∀ a, AddAction (Site (K a)) (Y'' a)]
  [∀ a, AddAction (Site (K a)) (Yz a)]
  [∀ a, NormedAddCommGroup (V a)] [∀ a, NormedSpace ℝ (V a)] [∀ a, FiniteDimensional ℝ (V a)]
  [∀ a, NormedAddCommGroup (W a)] [∀ a, NormedSpace ℝ (W a)] [∀ a, FiniteDimensional ℝ (W a)]
  [∀ a, NormedAddCommGroup (U a)] [∀ a, NormedSpace ℝ (U a)]
  [∀ a, NormedAddCommGroup (Z a)] [∀ a, NormedSpace ℝ (Z a)] [∀ a, FiniteDimensional ℝ (Z a)]
  {c : ∀ a, FundamentalChart (Site (K a)) D (Y a)}
  {c' : ∀ a, FundamentalChart (Site (K a)) D' (Y' a)}
  {c'' : ∀ a, FundamentalChart (Site (K a)) D'' (Y'' a)}
  {cz : ∀ a, FundamentalChart (Site (K a)) Dz (Yz a)}
  {e : ∀ a, RealForm (V a) (Y a → V')} {e' : ∀ a, RealForm (W a) (Y' a → W')}
  {e'' : ∀ a, RealForm (U a) (Y'' a → U')} {ez : ∀ a, RealForm (Z a) (Yz a → Z')}
  {ζ : ∀ a, Representation ℝ (Multiplicative (Site (K a))) (Z a)}
  {ρ : ∀ a, Representation ℝ (Multiplicative (Site (K a))) (V a)}
  {σ : ∀ a, Representation ℝ (Multiplicative (Site (K a))) (W a)}
  {π : ∀ a, Representation ℝ (Multiplicative (Site (K a))) (U a)}

/-- **The rule for composites** (Supplement `S-eq:vertex-symbols`, `S-sec:symbols`): if `F` and
`Γ` are Bloch vertex families with the symbols `s` and `t`, then `z ↦ Γ(z) F(z)` is a Bloch vertex
family with the symbols `t.comp s`: the symbol `g₀(p') f₀(p')` at `0`
(`IsTorusSymbolAlong.blochFibre_extendHom_comp_zero`, on the indices where `F` is covariant) and
the symbols of the Leibniz rules for its vertices (`HasBlochVertexSymbolsAlong.comp`). -/
theorem IsBlochVertexFamilyAlong.comp {F : ∀ a, Site (K a) → Z a → V a →L[ℝ] W a}
    {Γ : ∀ a, Site (K a) → Z a → W a →L[ℝ] U a} {s : BlochVertexSymbols Dz Z' D V' D' W'}
    {t : BlochVertexSymbols Dz Z' D' W' D'' U'}
    (hΓ : IsBlochVertexFamilyAlong l c' c'' cz e' e'' ez ζ σ π Γ t)
    (hF : IsBlochVertexFamilyAlong l c c' cz e e' ez ζ ρ σ F s) :
    IsBlochVertexFamilyAlong l c c'' cz e e'' ez ζ ρ π (fun a q z ↦ (Γ a q z).comp (F a q z))
      (t.comp s) where
  isComplexification_field := hF.isComplexification_field
  isComplexification_left := hF.isComplexification_left
  isComplexification_right := hΓ.isComplexification_right
  isCovariantNear := by
    filter_upwards [hΓ.isCovariantNear, hF.isCovariantNear] with a hΓa hFa q
    exact (hΓa q).comp (hFa q)
  contDiffAt := by
    filter_upwards [hΓ.contDiffAt, hF.contDiffAt] with a hΓa hFa q
    exact (hΓa q).clm_comp (hFa q)
  symbol_zero := by
    -- read on the indices where `F` is covariant
    let p (a : α) := ∀ q, (ζ a).IsCovariantNear (ρ a) (σ a) (F a q) 0
    refine IsTorusSymbolAlong.of_comap_subtype (p := p) hF.isCovariantNear ?_
    exact IsTorusSymbolAlong.blochFibre_extendHom_comp_zero
      (fun a : Subtype p ↦ hF.isComplexification_left a)
      (fun a : Subtype p ↦ hF.isComplexification_right a) (fun a : Subtype p ↦ a.2)
      (hF.symbol_zero.comap _) (hΓ.symbol_zero.comap _)
  hasBlochVertexSymbols := hF.hasBlochVertexSymbols.comp hF.isComplexification_field
    hF.isComplexification_left hF.isComplexification_right hF.isCovariantNear hF.contDiffAt
    hΓ.contDiffAt hF.symbol_zero hΓ.symbol_zero hΓ.hasBlochVertexSymbols

end Comp

/-! ### The rule for inverses -/

section Inverse

variable {D D' Dz V' W' Z' : Type*} [AddCommGroup V'] [Module ℂ V'] [AddCommGroup W']
  [Module ℂ W'] [AddCommGroup Z'] [Module ℂ Z'] [FiniteDimensional ℂ V'] [FiniteDimensional ℂ W']
  [Finite D] [Finite D']
  [TopologicalSpace ((D → V') →ₗ[ℂ] (D' → W'))] [IsModuleTopology ℂ ((D → V') →ₗ[ℂ] (D' → W'))]
  [TopologicalSpace ((D' → W') →ₗ[ℂ] (D → V'))] [IsModuleTopology ℂ ((D' → W') →ₗ[ℂ] (D → V'))]
  {α : Type*} {l : Filter α} {K : α → ℕ} [∀ a, NeZero (K a)]
  {Y Y' Yz V W Z : α → Type*} [∀ a, AddAction (Site (K a)) (Y a)]
  [∀ a, AddAction (Site (K a)) (Y' a)] [∀ a, AddAction (Site (K a)) (Yz a)]
  [∀ a, NormedAddCommGroup (V a)] [∀ a, NormedSpace ℝ (V a)] [∀ a, FiniteDimensional ℝ (V a)]
  [∀ a, NormedAddCommGroup (W a)] [∀ a, NormedSpace ℝ (W a)] [∀ a, FiniteDimensional ℝ (W a)]
  [∀ a, NormedAddCommGroup (Z a)] [∀ a, NormedSpace ℝ (Z a)] [∀ a, FiniteDimensional ℝ (Z a)]
  {c : ∀ a, FundamentalChart (Site (K a)) D (Y a)}
  {c' : ∀ a, FundamentalChart (Site (K a)) D' (Y' a)}
  {cz : ∀ a, FundamentalChart (Site (K a)) Dz (Yz a)}
  {e : ∀ a, RealForm (V a) (Y a → V')} {e' : ∀ a, RealForm (W a) (Y' a → W')}
  {ez : ∀ a, RealForm (Z a) (Yz a → Z')}
  {ζ : ∀ a, Representation ℝ (Multiplicative (Site (K a))) (Z a)}
  {ρ : ∀ a, Representation ℝ (Multiplicative (Site (K a))) (V a)}
  {σ : ∀ a, Representation ℝ (Multiplicative (Site (K a))) (W a)}

/-- **The rule for inverses** (Supplement `S-prop:bare-polarisation`, Step 2; `S-sec:symbols`,
"Symbols"): if `A` is a Bloch vertex family with the symbols `s`, eventually invertible at `0`,
and the fibres of the complex extensions of the inverses at `0` have the symbol `g₀`, then
`z ↦ A(z)⁻¹` is a Bloch vertex family with the symbols `s.inverse g₀`
(`HasBlochVertexSymbolsAlong.inverse`).  This is `IsVertexFamilyAlong.inverse` for the families
of the fields of a finer lattice. -/
theorem IsBlochVertexFamilyAlong.inverse {A : ∀ a, Site (K a) → Z a → V a →L[ℝ] W a}
    {s : BlochVertexSymbols Dz Z' D V' D' W'}
    (h : IsBlochVertexFamilyAlong l c c' cz e e' ez ζ ρ σ A s)
    (hA₀ : ∀ᶠ a in l, ∀ q, (A a q 0).IsInvertible)
    {g₀ : EuclideanSpace ℝ (Fin 4) → (D' → W') →ₗ[ℂ] (D → V')}
    (hg₀ : IsTorusSymbolAlong l K {0} (fun a q' q ↦ blochFibre (c' a) (c a) (planeWave q')
      ((e' a).extendHom (e a) ((A a q 0).inverse : W a →ₗ[ℝ] V a))) fun p' _ ↦ g₀ p') :
    IsBlochVertexFamilyAlong l c' c cz e' e ez ζ σ ρ (fun a q z ↦ (A a q z).inverse)
      (s.inverse g₀) where
  isComplexification_field := h.isComplexification_field
  isComplexification_left := h.isComplexification_right
  isComplexification_right := h.isComplexification_left
  isCovariantNear := by
    filter_upwards [h.isCovariantNear] with a ha q
    exact (ha q).inverse
  contDiffAt := by
    filter_upwards [h.contDiffAt, hA₀] with a ha ha₀ q
    exact (ha q).clm_inverse (ha₀ q)
  symbol_zero := hg₀
  hasBlochVertexSymbols := h.hasBlochVertexSymbols.inverse h.isComplexification_field
    h.isComplexification_left h.isComplexification_right h.isCovariantNear h.contDiffAt hA₀ hg₀

end Inverse

/-! ### The rule for transposes -/

section Adjoint

variable {D D' Dz E₀ E₀' Z₀ V₀ W₀ Z' : Type*} [Fintype D] [Fintype D']
  [NormedAddCommGroup E₀] [InnerProductSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  [NormedAddCommGroup E₀'] [InnerProductSpace ℝ E₀'] [FiniteDimensional ℝ E₀']
  [NormedAddCommGroup Z₀] [NormedSpace ℝ Z₀] [FiniteDimensional ℝ Z₀]
  [AddCommGroup V₀] [Module ℂ V₀] [AddCommGroup W₀] [Module ℂ W₀] [AddCommGroup Z'] [Module ℂ Z']
  [TopologicalSpace ((D → V₀) →ₗ[ℂ] (D' → W₀))] [IsModuleTopology ℂ ((D → V₀) →ₗ[ℂ] (D' → W₀))]
  [TopologicalSpace ((D' → W₀) →ₗ[ℂ] (D → V₀))] [IsModuleTopology ℂ ((D' → W₀) →ₗ[ℂ] (D → V₀))]
  {α : Type*} {l : Filter α} {K : α → ℕ} [∀ a, NeZero (K a)] {Y Y' Yz : α → Type*}
  [∀ a, Fintype (Y a)] [∀ a, Fintype (Y' a)] [∀ a, Fintype (Yz a)]
  [∀ a, AddAction (Site (K a)) (Y a)] [∀ a, AddAction (Site (K a)) (Y' a)]
  [∀ a, AddAction (Site (K a)) (Yz a)]
  {c : ∀ a, FundamentalChart (Site (K a)) D (Y a)}
  {c' : ∀ a, FundamentalChart (Site (K a)) D' (Y' a)}
  {cz : ∀ a, FundamentalChart (Site (K a)) Dz (Yz a)}
  {e₀ : RealForm E₀ V₀} {e₀' : RealForm E₀' W₀} {eZ : RealForm Z₀ Z'}
  {ζ : ∀ a, Representation ℝ (Multiplicative (Site (K a))) (Yz a → Z₀)}
  {ρ : ∀ a, Representation ℝ (Multiplicative (Site (K a))) (PiLp 2 fun _ : Y a ↦ E₀)}
  {σ : ∀ a, Representation ℝ (Multiplicative (Site (K a))) (PiLp 2 fun _ : Y' a ↦ E₀')}

/-- **The rule for transposes** (implicit in Supplement `S-sec:symbols`, "Symbols", and
`S-eq:vertex-symbols`): if `A` is a Bloch vertex family of maps of the `ℓ²` fields of the tori
with the symbols `s`, between representations complexified to the translations (hence unitary,
`RealForm.IsComplexification.isUnitary_of_translation`), then its transposes `z ↦ A(z)ᵀ` are a
Bloch vertex family with the symbols `s.adjoint eZ e₀ e₀'`: the symbol `f₀(p')^*` at `0`
(`IsTorusSymbolAlong.blochFibre_extendHom_adjoint_zero`, on the indices where `A` is covariant)
and the adjoints of the symbols of the vertices at the conjugate values
(`HasBlochVertexSymbolsAlong.adjoint`). -/
theorem IsBlochVertexFamilyAlong.adjoint
    {A : ∀ a, Site (K a) → (Yz a → Z₀) →
      (PiLp 2 fun _ : Y a ↦ E₀) →L[ℝ] (PiLp 2 fun _ : Y' a ↦ E₀')}
    {s : BlochVertexSymbols Dz Z' D V₀ D' W₀}
    (h : IsBlochVertexFamilyAlong l c c' cz (fun a ↦ RealForm.piLp (fun _ : Y a ↦ e₀) 2)
      (fun a ↦ RealForm.piLp (fun _ : Y' a ↦ e₀') 2) (fun a ↦ RealForm.pi fun _ : Yz a ↦ eZ)
      ζ ρ σ A s) :
    IsBlochVertexFamilyAlong l c' c cz (fun a ↦ RealForm.piLp (fun _ : Y' a ↦ e₀') 2)
      (fun a ↦ RealForm.piLp (fun _ : Y a ↦ e₀) 2) (fun a ↦ RealForm.pi fun _ : Yz a ↦ eZ)
      ζ σ ρ (fun a q z ↦ ContinuousLinearMap.adjoint (A a q z)) (s.adjoint eZ e₀ e₀') where
  isComplexification_field := h.isComplexification_field
  isComplexification_left := h.isComplexification_right
  isComplexification_right := h.isComplexification_left
  isCovariantNear := by
    filter_upwards [h.isCovariantNear] with a ha q
    exact (ha q).adjoint (h.isComplexification_left a).isUnitary_of_translation
      (h.isComplexification_right a).isUnitary_of_translation
  contDiffAt := by
    filter_upwards [h.contDiffAt] with a ha q
    exact ContinuousLinearMap.realAdjoint.contDiff.comp_contDiffAt _ (ha q)
  symbol_zero := by
    -- read on the indices where `A` is covariant
    let p (a : α) := ∀ q, (ζ a).IsCovariantNear (ρ a) (σ a) (A a q) 0
    refine IsTorusSymbolAlong.of_comap_subtype (p := p) h.isCovariantNear ?_
    exact (h.symbol_zero.comap _).blochFibre_extendHom_adjoint_zero
      (fun a : Subtype p ↦ h.isComplexification_left a)
      (fun a : Subtype p ↦ h.isComplexification_right a) fun a : Subtype p ↦ a.2
  hasBlochVertexSymbols := h.hasBlochVertexSymbols.adjoint h.isComplexification_field
    h.isComplexification_left h.isComplexification_right h.isCovariantNear h.contDiffAt

end Adjoint

end CoreLean.WilsonLoop
