import CoreLean.WilsonLoop.Core.BlochVertexComap
import CoreLean.WilsonLoop.Core.VertexCalculus

/-!
# The vertices at the Bloch waves of composites and inverses of families

Supplement `S-sec:symbols` ("Symbols"), `S-eq:vertex-symbols`: the operators of the steps are
composites of operators `G(z)` of a field `z` of a finer lattice, such as `Γ = C^* Δ C`.  This file
gives the symbols of the vertices of a composite `z ↦ Γ(z) F(z)` and of an inverse `z ↦ A(z)⁻¹` at
the Bloch waves of the coarse lattice (`HasBlochVertexSymbolsAlong`) from those of the factors, as
`HasVertexSymbolsAlong.comp` and `HasVertexSymbolsAlong.inverse` do for the families of the fields
of the coarse lattice itself.

* The Leibniz rules and the expansion of the inverse at the complex fields
  (`complexDerivMap_comp`, `complexDeriv₂Map_comp`, `complexDerivMap_inverse`,
  `complexDeriv₂Map_inverse`, `Core/ComplexDerivCalculus.lean`).
* The derivatives of a family covariant under the translations at the Bloch waves of `k ψ_q`
  shift the quasi-momenta by `k ψ_q` (`isTwistedIntertwiningMap_complexDerivMap_blochWave`,
  `isTwistedIntertwiningMap_complexDeriv₂Map_blochWave`), so the fibres of the terms of the
  Leibniz rules and of the expansion of the inverse are composites of fibres at shifted
  quasi-momenta (`IsTorusSymbolAlong.blochFibre_leibniz`, `IsTorusSymbolAlong.blochFibre_leibniz₂`,
  `IsTorusSymbolAlong.blochFibre_inverse`, `IsTorusSymbolAlong.blochFibre_inverse₂`).

## Main statements

* `isTwistedIntertwiningMap_complexDerivMap_blochWave`,
  `isTwistedIntertwiningMap_complexDeriv₂Map_blochWave`: the derivatives of a covariant family at
  the Bloch waves shift the quasi-momenta.
* `HasBlochVertexSymbolsAlong.comp`: **the symbols of the vertices of a composite at the Bloch
  waves**.
* `HasBlochVertexSymbolsAlong.inverse`: **the symbols of the vertices of the inverses at the Bloch
  waves**.

## References

* Supplement (`BALABAN_SUPPLEMENT.tex`) `S-sec:symbols` ("Symbols"), `S-eq:vertex-symbols`,
  `S-prop:bare-polarisation`.
-/

open Filter Function Representation AddAction
open scoped Topology

noncomputable section

namespace CoreLean.WilsonLoop

/-! ### The derivatives at the Bloch waves shift the quasi-momenta

The forms `ψ_{k q}` of the shifts are those of `IsTorusSymbolAlong.blochFibre_comp`. -/

section BlochWave

variable {K : ℕ} [NeZero K] {Dz Z' V' W' Yz Y Y' Z V W : Type*} [AddCommGroup Z'] [Module ℂ Z']
  [AddCommGroup V'] [Module ℂ V'] [AddCommGroup W'] [Module ℂ W'] [AddAction (Site K) Yz]
  [AddAction (Site K) Y] [AddAction (Site K) Y'] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [FiniteDimensional ℝ Z] [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  {ζ : Representation ℝ (Multiplicative (Site K)) Z}
  {ρ : Representation ℝ (Multiplicative (Site K)) V}
  {σ : Representation ℝ (Multiplicative (Site K)) W} {ez : RealForm Z (Yz → Z')}
  {e : RealForm V (Y → V')} {e' : RealForm W (Y' → W')} {G : Z → V →L[ℝ] W}
  (hζ : ez.IsComplexification ζ (translation ℂ Z' (Site K) Yz))
  (he : e.IsComplexification ρ (translation ℂ V' (Site K) Y))
  (he' : e'.IsComplexification σ (translation ℂ W' (Site K) Y'))
  (hG : ζ.IsCovariantNear ρ σ G 0) (cz : FundamentalChart (Site K) Dz Yz)

include hζ he he' hG

/-- **The derivative at the Bloch waves of `k ψ_q` shifts the quasi-momenta by `k ψ_q`**
(`isTwistedIntertwiningMap_complexDerivMap`, `blochWave_mem_isotypic`). -/
theorem isTwistedIntertwiningMap_complexDerivMap_blochWave (k : ℤ) (q : Site K) (u : Dz → Z') :
    (translation ℂ V' (Site K) Y).IsTwistedIntertwiningMap (translation ℂ W' (Site K) Y')
      (planeWave (k • q)) (complexDerivMap ez e e' G (blochWave cz (planeWave (k • q)) u)) :=
  isTwistedIntertwiningMap_complexDerivMap hζ he he' hG (blochWave_mem_isotypic cz _ u)

/-- **The second derivative at the Bloch waves of `-ψ_q` and `ψ_q` keeps the quasi-momenta**
(`isTwistedIntertwiningMap_complexDeriv₂Map`, `blochWave_mem_isotypic`). -/
theorem isTwistedIntertwiningMap_complexDeriv₂Map_blochWave (q : Site K) (u u' : Dz → Z') :
    (translation ℂ V' (Site K) Y).IsTwistedIntertwiningMap (translation ℂ W' (Site K) Y')
      (planeWave ((0 : ℤ) • q)) (complexDeriv₂Map ez e e' G (blochWave cz (planeWave (-q)) u)
        (blochWave cz (planeWave q) u')) := by
  rw [zero_smul, ← neg_add_cancel q, planeWave_add]
  exact isTwistedIntertwiningMap_complexDeriv₂Map hζ he he' hG (blochWave_mem_isotypic cz _ u)
    (blochWave_mem_isotypic cz _ u')

end BlochWave

/-! ### The symbols of the vertices of composites at the Bloch waves -/

section Symbols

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

/-- **The symbols of the vertices of a composite at the Bloch waves** (Supplement
`S-eq:vertex-symbols`, `S-sec:symbols`): let `F_a(q)` and `Γ_a(q)` be families of maps of a field
`z`, twice differentiable at `0`, whose vertices at the Bloch waves have the symbols `s` and `t`
(`HasBlochVertexSymbolsAlong`) and whose values at `0` have the fibre symbols `f₀(p')` and
`g₀(p')`, the first family covariant near `0` under the translations (so that its derivatives at
the Bloch waves of `ψ` shift the quasi-momenta by `ψ`).  Then the vertices of `z ↦ Γ(z) F(z)` at
the Bloch waves have the symbols given by the Leibniz rules (`complexDerivMap_comp`,
`complexDeriv₂Map_comp`) with each factor at its quasi-momentum:
* `t₁(p', p) u f₀(p') + g₀(p' + p) s₁(p', p) u` at the Bloch waves of `q`;
* `t₁'(p', p) u f₀(p') + g₀(p' - p) s₁'(p', p) u` at those of `-q`;
* `t₁₀(p') u f₀(p') + g₀(p') s₁₀(p') u` at those of `0`;
* `t₂(p', p) u u' f₀(p') + t₁'(p' + p, p) u s₁(p', p) u' + t₁(p' - p, p) u' s₁'(p', p) u +
  g₀(p') s₂(p', p) u u'` for the vertices of second order.

The hypotheses on the families need only hold eventually along `l`: the symbols are read on the
indices where they hold (`HasBlochVertexSymbolsAlong.of_comap_subtype`). -/
theorem HasBlochVertexSymbolsAlong.comp
    {ζ : ∀ a, Representation ℝ (Multiplicative (Site (K a))) (Z a)}
    {ρ : ∀ a, Representation ℝ (Multiplicative (Site (K a))) (V a)}
    {σ : ∀ a, Representation ℝ (Multiplicative (Site (K a))) (W a)}
    (hζ : ∀ a, (ez a).IsComplexification (ζ a) (translation ℂ Z' (Site (K a)) (Yz a)))
    (hρ : ∀ a, (e a).IsComplexification (ρ a) (translation ℂ V' (Site (K a)) (Y a)))
    (hσ : ∀ a, (e' a).IsComplexification (σ a) (translation ℂ W' (Site (K a)) (Y' a)))
    {F : ∀ a, Site (K a) → Z a → V a →L[ℝ] W a} {Γ : ∀ a, Site (K a) → Z a → W a →L[ℝ] U a}
    (hF : ∀ᶠ a in l, ∀ q, (ζ a).IsCovariantNear (ρ a) (σ a) (F a q) 0)
    (hF₂ : ∀ᶠ a in l, ∀ q, ContDiffAt ℝ 2 (F a q) 0)
    (hΓ₂ : ∀ᶠ a in l, ∀ q, ContDiffAt ℝ 2 (Γ a q) 0)
    {f₀ : EuclideanSpace ℝ (Fin 4) → (D → V') →ₗ[ℂ] (D' → W')}
    {g₀ : EuclideanSpace ℝ (Fin 4) → (D' → W') →ₗ[ℂ] (D'' → U')}
    (hf₀ : IsTorusSymbolAlong l K {0} (fun a q' q ↦ blochFibre (c a) (c' a) (planeWave q')
      ((e a).extendHom (e' a) (F a q 0 : V a →ₗ[ℝ] W a))) fun p' _ ↦ f₀ p')
    (hg₀ : IsTorusSymbolAlong l K {0} (fun a q' q ↦ blochFibre (c' a) (c'' a) (planeWave q')
      ((e' a).extendHom (e'' a) (Γ a q 0 : W a →ₗ[ℝ] U a))) fun p' _ ↦ g₀ p')
    {s₁ s₁' : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) →
      (Dz → Z') →ₗ[ℂ] (D → V') →ₗ[ℂ] (D' → W')}
    {s₁₀ : EuclideanSpace ℝ (Fin 4) → (Dz → Z') →ₗ[ℂ] (D → V') →ₗ[ℂ] (D' → W')}
    {s₂ : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) →
      (Dz → Z') →ₗ[ℂ] (Dz → Z') →ₗ[ℂ] (D → V') →ₗ[ℂ] (D' → W')}
    {t₁ t₁' : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) →
      (Dz → Z') →ₗ[ℂ] (D' → W') →ₗ[ℂ] (D'' → U')}
    {t₁₀ : EuclideanSpace ℝ (Fin 4) → (Dz → Z') →ₗ[ℂ] (D' → W') →ₗ[ℂ] (D'' → U')}
    {t₂ : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) →
      (Dz → Z') →ₗ[ℂ] (Dz → Z') →ₗ[ℂ] (D' → W') →ₗ[ℂ] (D'' → U')}
    (hvF : HasBlochVertexSymbolsAlong l c c' cz e e' ez F s₁ s₁' s₁₀ s₂)
    (hvΓ : HasBlochVertexSymbolsAlong l c' c'' cz e' e'' ez Γ t₁ t₁' t₁₀ t₂) :
    HasBlochVertexSymbolsAlong l c c'' cz e e'' ez (fun a q z ↦ (Γ a q z).comp (F a q z))
      (fun p' p ↦ LinearMap.lcomp ℂ _ (f₀ p') ∘ₗ t₁ p' p +
        LinearMap.llcomp ℂ _ _ _ (g₀ (p' + p)) ∘ₗ s₁ p' p)
      (fun p' p ↦ LinearMap.lcomp ℂ _ (f₀ p') ∘ₗ t₁' p' p +
        LinearMap.llcomp ℂ _ _ _ (g₀ (p' - p)) ∘ₗ s₁' p' p)
      (fun p' ↦ LinearMap.lcomp ℂ _ (f₀ p') ∘ₗ t₁₀ p' +
        LinearMap.llcomp ℂ _ _ _ (g₀ p') ∘ₗ s₁₀ p')
      (fun p' p ↦ (t₂ p' p).compr₂ (LinearMap.lcomp ℂ _ (f₀ p')) +
        (LinearMap.llcomp ℂ _ _ _).compl₁₂ (t₁' (p' + p) p) (s₁ p' p) +
        ((LinearMap.llcomp ℂ _ _ _).compl₁₂ (t₁ (p' - p) p) (s₁' p' p)).flip +
        (s₂ p' p).compr₂ (LinearMap.llcomp ℂ _ _ _ (g₀ p'))) := by
  -- restrict to the indices where the hypotheses on the factors hold
  let p (a : α) := (∀ q, (ζ a).IsCovariantNear (ρ a) (σ a) (F a q) 0) ∧
    (∀ q, ContDiffAt ℝ 2 (F a q) 0) ∧ ∀ q, ContDiffAt ℝ 2 (Γ a q) 0
  refine of_comap_subtype (p := p) (hF.and (hF₂.and hΓ₂)) ?_
  obtain ⟨hs₁, hs₁', hs₁₀, hs₂⟩ := hvF.comap ((↑) : Subtype p → α)
  obtain ⟨ht₁, ht₁', ht₁₀, ht₂⟩ := hvΓ.comap ((↑) : Subtype p → α)
  replace hf₀ := hf₀.comap ((↑) : Subtype p → α)
  replace hg₀ := hg₀.comap ((↑) : Subtype p → α)
  -- the factor at `0` commutes with the translations, and the derivatives at the Bloch waves
  -- shift the quasi-momenta by their characters
  have hF₀ (a : Subtype p) (q : Site (K a)) :=
    isIntertwiningMap_extendHom_of_covariant (hρ a) (hσ a) (a.2.1 q)
  have hF₁ (k : ℤ) (u : Dz → Z') (a : Subtype p) (q : Site (K a)) :=
    isTwistedIntertwiningMap_complexDerivMap_blochWave (hζ a) (hρ a) (hσ a) (a.2.1 q) (cz a) k q u
  have hF₂' (u u' : Dz → Z') (a : Subtype p) (q : Site (K a)) :=
    isTwistedIntertwiningMap_complexDeriv₂Map_blochWave (hζ a) (hρ a) (hσ a) (a.2.1 q) (cz a) q u u'
  have hd (a : Subtype p) (q : Site (K a)) := (a.2.2.1 q).differentiableAt (by simp)
  have hdΓ (a : Subtype p) (q : Site (K a)) := (a.2.2.2 q).differentiableAt (by simp)
  -- the Leibniz rules, each factor at its quasi-momentum
  refine ⟨fun u ↦ ?_, fun u ↦ ?_, fun u ↦ ?_, fun u u' ↦ ?_⟩
  · refine (IsTorusSymbolAlong.blochFibre_leibniz 1 (by decide) (by decide) hF₀
      (fun a q ↦ by simpa only [one_smul] using hF₁ 1 u a q) hf₀ hg₀ (hs₁ u) (ht₁ u)).congr
      (fun a q' q ↦ ?_) fun p' p ↦ ?_
    · rw [complexDerivMap_comp (ez a) (e a) (e' a) (e'' a) (hdΓ a q) (hd a q)]
    · rw [one_smul]
      rfl
  · refine (IsTorusSymbolAlong.blochFibre_leibniz (-1) (by decide) (by decide) hF₀
      (fun a q ↦ by simpa only [neg_one_smul] using hF₁ (-1) u a q) hf₀ hg₀ (hs₁' u)
      (ht₁' u)).congr (fun a q' q ↦ ?_) fun p' p ↦ ?_
    · rw [complexDerivMap_comp (ez a) (e a) (e' a) (e'' a) (hdΓ a q) (hd a q)]
    · rw [neg_one_smul, sub_eq_add_neg]
      rfl
  · refine (IsTorusSymbolAlong.blochFibre_leibniz 0 (by decide) (by decide) hF₀
      (fun a q ↦ by simpa only [zero_smul] using hF₁ 0 u a q) hf₀ hg₀ (hs₁₀ u)
      (ht₁₀ u)).congr (fun a q' q ↦ ?_) fun p' p ↦ ?_
    · rw [complexDerivMap_comp (ez a) (e a) (e' a) (e'' a) (hdΓ a q) (hd a q)]
    · rw [zero_smul, add_zero]
      rfl
  · refine (IsTorusSymbolAlong.blochFibre_leibniz₂ 1 (-1) 0 (by decide) (by decide) (by decide)
      (by decide) hF₀ (fun a q ↦ by simpa only [one_smul] using hF₁ 1 u' a q)
      (fun a q ↦ by simpa only [neg_one_smul] using hF₁ (-1) u a q) (hF₂' u u') hf₀ hg₀
      (hs₁ u') (hs₁' u) (hs₂ u u') (ht₁ u') (ht₁' u) (ht₂ u u')).congr (fun a q' q ↦ ?_)
      fun p' p ↦ ?_
    · rw [complexDeriv₂Map_comp (ez a) (e a) (e' a) (e'' a) (a.2.2.2 q) (a.2.2.1 q)]
    · rw [one_smul, neg_one_smul, zero_smul, add_zero, sub_eq_add_neg]
      rfl

end Symbols

/-! ### The symbols of the vertices of inverses at the Bloch waves -/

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

/-- **The symbols of the vertices of the inverses at the Bloch waves** (Supplement
`S-prop:bare-polarisation`, Step 2; `S-sec:symbols`, "Symbols"): let `A_a(q)` be families of maps
of a field `z`, covariant near `0` under the translations and of class `C²` at `0`, with
`A_a(q)(0)` invertible, whose vertices at the Bloch waves have the symbols `s`
(`HasBlochVertexSymbolsAlong`) and whose inverses at `0` have the fibre symbol `g₀(p')`.  Then the
vertices of the inverses `z ↦ A_a(q)(z)⁻¹` at the Bloch waves have the symbols of the expansion of
the inverse (`complexDerivMap_inverse`, `complexDeriv₂Map_inverse`) with each factor at its
quasi-momentum:
* `-g₀(p' + p) s₁(p', p) u g₀(p')` at the Bloch waves of `q`;
* `-g₀(p' - p) s₁'(p', p) u g₀(p')` at those of `-q`;
* `-g₀(p') s₁₀(p') u g₀(p')` at those of `0`;
* `g₀(p') s₁'(p' + p, p) u g₀(p' + p) s₁(p', p) u' g₀(p') +
  g₀(p') s₁(p' - p, p) u' g₀(p' - p) s₁'(p', p) u g₀(p') - g₀(p') s₂(p', p) u u' g₀(p')` for the
  vertices of second order.

The singular points stay those allowed by `HasBlochVertexSymbolsAlong`: the internal lines at
`p' ± p` of the inverse sit at `p' ≡ ∓p`.  The fibre symbol `g₀` of the inverse at `0` is the
inverse of that of `A_a(q)(0)` off its singular points; for the families regularised on the coset
`ℤψ_q` it is given by `isTorusSymbolAlong_blochFibre_extend_ringInverse_add_realBlochProj`.

This is `HasVertexSymbolsAlong.inverse` for the families of the fields of a finer lattice.

The hypotheses on the families need only hold eventually along `l`: the symbols are read on the
indices where they hold (`HasBlochVertexSymbolsAlong.of_comap_subtype`). -/
theorem HasBlochVertexSymbolsAlong.inverse
    {ζ : ∀ a, Representation ℝ (Multiplicative (Site (K a))) (Z a)}
    {ρ : ∀ a, Representation ℝ (Multiplicative (Site (K a))) (V a)}
    {σ : ∀ a, Representation ℝ (Multiplicative (Site (K a))) (W a)}
    (hζ : ∀ a, (ez a).IsComplexification (ζ a) (translation ℂ Z' (Site (K a)) (Yz a)))
    (hρ : ∀ a, (e a).IsComplexification (ρ a) (translation ℂ V' (Site (K a)) (Y a)))
    (hσ : ∀ a, (e' a).IsComplexification (σ a) (translation ℂ W' (Site (K a)) (Y' a)))
    {A : ∀ a, Site (K a) → Z a → V a →L[ℝ] W a}
    (hA : ∀ᶠ a in l, ∀ q, (ζ a).IsCovariantNear (ρ a) (σ a) (A a q) 0)
    (hA₂ : ∀ᶠ a in l, ∀ q, ContDiffAt ℝ 2 (A a q) 0)
    (hA₀ : ∀ᶠ a in l, ∀ q, (A a q 0).IsInvertible)
    {g₀ : EuclideanSpace ℝ (Fin 4) → (D' → W') →ₗ[ℂ] (D → V')}
    (hg₀ : IsTorusSymbolAlong l K {0} (fun a q' q ↦ blochFibre (c' a) (c a) (planeWave q')
      ((e' a).extendHom (e a) ((A a q 0).inverse : W a →ₗ[ℝ] V a))) fun p' _ ↦ g₀ p')
    {s₁ s₁' : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) →
      (Dz → Z') →ₗ[ℂ] (D → V') →ₗ[ℂ] (D' → W')}
    {s₁₀ : EuclideanSpace ℝ (Fin 4) → (Dz → Z') →ₗ[ℂ] (D → V') →ₗ[ℂ] (D' → W')}
    {s₂ : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) →
      (Dz → Z') →ₗ[ℂ] (Dz → Z') →ₗ[ℂ] (D → V') →ₗ[ℂ] (D' → W')}
    (hv : HasBlochVertexSymbolsAlong l c c' cz e e' ez A s₁ s₁' s₁₀ s₂) :
    HasBlochVertexSymbolsAlong l c' c cz e' e ez (fun a q z ↦ (A a q z).inverse)
      (fun p' p ↦ -(LinearMap.llcomp ℂ _ _ _ (g₀ (p' + p)) ∘ₗ LinearMap.lcomp ℂ _ (g₀ p') ∘ₗ
        s₁ p' p))
      (fun p' p ↦ -(LinearMap.llcomp ℂ _ _ _ (g₀ (p' - p)) ∘ₗ LinearMap.lcomp ℂ _ (g₀ p') ∘ₗ
        s₁' p' p))
      (fun p' ↦ -(LinearMap.llcomp ℂ _ _ _ (g₀ p') ∘ₗ LinearMap.lcomp ℂ _ (g₀ p') ∘ₗ s₁₀ p'))
      (fun p' p ↦ (LinearMap.llcomp ℂ _ _ _).compl₁₂
          (LinearMap.llcomp ℂ _ _ _ (g₀ p') ∘ₗ s₁' (p' + p) p)
          (LinearMap.llcomp ℂ _ _ _ (g₀ (p' + p)) ∘ₗ LinearMap.lcomp ℂ _ (g₀ p') ∘ₗ s₁ p' p) +
        ((LinearMap.llcomp ℂ _ _ _).compl₁₂
          (LinearMap.llcomp ℂ _ _ _ (g₀ p') ∘ₗ s₁ (p' - p) p)
          (LinearMap.llcomp ℂ _ _ _ (g₀ (p' - p)) ∘ₗ LinearMap.lcomp ℂ _ (g₀ p') ∘ₗ
            s₁' p' p)).flip -
        (s₂ p' p).compr₂ (LinearMap.llcomp ℂ _ _ _ (g₀ p') ∘ₗ LinearMap.lcomp ℂ _ (g₀ p'))) := by
  -- restrict to the indices where the hypotheses on the family hold
  let p (a : α) := (∀ q, (ζ a).IsCovariantNear (ρ a) (σ a) (A a q) 0) ∧
    (∀ q, ContDiffAt ℝ 2 (A a q) 0) ∧ ∀ q, (A a q 0).IsInvertible
  refine of_comap_subtype (p := p) (hA.and (hA₂.and hA₀)) ?_
  obtain ⟨hs₁, hs₁', hs₁₀, hs₂⟩ := hv.comap ((↑) : Subtype p → α)
  replace hg₀ := hg₀.comap ((↑) : Subtype p → α)
  -- the inverse at `0` commutes with the translations, and the derivatives at the Bloch waves
  -- shift the quasi-momenta by their characters
  have hB₀ (a : Subtype p) (q : Site (K a)) :=
    isIntertwiningMap_extendHom_of_covariant (hσ a) (hρ a) (a.2.1 q).inverse
  have hA₁ (k : ℤ) (u : Dz → Z') (a : Subtype p) (q : Site (K a)) :=
    isTwistedIntertwiningMap_complexDerivMap_blochWave (hζ a) (hρ a) (hσ a) (a.2.1 q) (cz a) k q u
  have hA₂' (u u' : Dz → Z') (a : Subtype p) (q : Site (K a)) :=
    isTwistedIntertwiningMap_complexDeriv₂Map_blochWave (hζ a) (hρ a) (hσ a) (a.2.1 q) (cz a) q u u'
  have hd (a : Subtype p) (q : Site (K a)) := (a.2.2.1 q).differentiableAt (by simp)
  -- the expansion of the inverse, each factor at its quasi-momentum
  refine ⟨fun u ↦ ?_, fun u ↦ ?_, fun u ↦ ?_, fun u u' ↦ ?_⟩
  · refine (IsTorusSymbolAlong.blochFibre_inverse 1 (by decide) hB₀
      (fun a q ↦ by simpa only [one_smul] using hA₁ 1 u a q) hg₀ (hs₁ u)).congr
      (fun a q' q ↦ ?_) fun p' p ↦ ?_
    · rw [complexDerivMap_inverse (ez a) (e a) (e' a) (hd a q) (a.2.2.2 q)]
    · rw [one_smul]
      rfl
  · refine (IsTorusSymbolAlong.blochFibre_inverse (-1) (by decide) hB₀
      (fun a q ↦ by simpa only [neg_one_smul] using hA₁ (-1) u a q) hg₀ (hs₁' u)).congr
      (fun a q' q ↦ ?_) fun p' p ↦ ?_
    · rw [complexDerivMap_inverse (ez a) (e a) (e' a) (hd a q) (a.2.2.2 q)]
    · rw [neg_one_smul, sub_eq_add_neg]
      rfl
  · refine (IsTorusSymbolAlong.blochFibre_inverse 0 (by decide) hB₀
      (fun a q ↦ by simpa only [zero_smul] using hA₁ 0 u a q) hg₀ (hs₁₀ u)).congr
      (fun a q' q ↦ ?_) fun p' p ↦ ?_
    · rw [complexDerivMap_inverse (ez a) (e a) (e' a) (hd a q) (a.2.2.2 q)]
    · rw [zero_smul, add_zero]
      rfl
  · refine (IsTorusSymbolAlong.blochFibre_inverse₂ 1 (-1) 0 (by decide) hB₀
      (fun a q ↦ by simpa only [one_smul] using hA₁ 1 u' a q)
      (fun a q ↦ by simpa only [neg_one_smul] using hA₁ (-1) u a q) (hA₂' u u') hg₀ (hs₁ u')
      (hs₁' u) (hs₂ u u')).congr (fun a q' q ↦ ?_) fun p' p ↦ ?_
    · rw [complexDeriv₂Map_inverse (ez a) (e a) (e' a) (a.2.2.1 q) (a.2.2.2 q)]
    · simp only [one_smul, neg_one_smul, zero_smul, add_zero, add_neg_cancel_right,
        neg_add_cancel_right, sub_eq_add_neg]
      rfl

end Inverse

end CoreLean.WilsonLoop
