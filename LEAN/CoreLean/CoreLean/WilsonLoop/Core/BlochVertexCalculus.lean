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
* The derivatives of a family covariant under the translations at Bloch waves of `ψ`, `ψ'` shift
  the quasi-momenta by `ψ`, `ψ + ψ'` (`isTwistedIntertwiningMap_complexDerivMap`,
  `isTwistedIntertwiningMap_complexDeriv₂Map`), so the fibres of the terms of the Leibniz rules
  are composites of fibres at shifted quasi-momenta (`IsTorusSymbolAlong.blochFibre_leibniz`,
  `IsTorusSymbolAlong.blochFibre_leibniz₂`).

## Main statements

* `isIntertwiningMap_complexDerivMap`, `isTwistedIntertwiningMap_complexDerivMap`,
  `isTwistedIntertwiningMap_complexDeriv₂Map`: the derivatives of a covariant family shift the
  quasi-momenta.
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

/-! ### The derivatives of covariant families shift the quasi-momenta -/

section Twisted

variable {H Z Vz V W V₁ W₁ : Type*} [AddCommGroup H] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [FiniteDimensional ℝ Z] [AddCommGroup Vz] [Module ℂ Vz] [NormedAddCommGroup V]
  [NormedSpace ℝ V] [FiniteDimensional ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
  [FiniteDimensional ℝ W] [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup W₁] [Module ℂ W₁]
  {ζ : Representation ℝ (Multiplicative H) Z} {ρ : Representation ℝ (Multiplicative H) V}
  {σ : Representation ℝ (Multiplicative H) W} {ζ₁ : Representation ℂ (Multiplicative H) Vz}
  {ρ₁ : Representation ℂ (Multiplicative H) V₁} {σ₁ : Representation ℂ (Multiplicative H) W₁}
  {ez : RealForm Z Vz} {e : RealForm V V₁} {e' : RealForm W W₁} {G : Z → V →L[ℝ] W}

/-- **The derivative of a covariant family at the complex fields intertwines the translations**:
if `G(ζ_g z) = σ(g) G(z) ρ(g)⁻¹` near `0`, then `z̃ ↦ G̃₁[z̃]` intertwines the complexification
`ζ₁` of `ζ` with the conjugation by the complexifications `ρ₁`, `σ₁`. -/
theorem isIntertwiningMap_complexDerivMap (hζ : ez.IsComplexification ζ ζ₁)
    (he : e.IsComplexification ρ ρ₁) (he' : e'.IsComplexification σ σ₁)
    (hG : ζ.IsCovariantNear ρ σ G 0) :
    ζ₁.IsIntertwiningMap (ρ₁.linHom σ₁) (complexDerivMap ez e e' G) := by
  refine isIntertwiningMap_iff_comp.2 fun g ↦ ez.ext_incl fun x ↦ ?_
  have h := Representation.fderiv_apply_of_covariant (hG g) x
  rw [map_zero] at h
  simp only [LinearMap.comp_apply, ← hζ g x, complexDerivMap_incl, h,
    he.extendHom_linHom_apply he']

/-- **The derivative of a covariant family at a Bloch wave of `ψ` shifts the quasi-momenta by
`ψ`** (`isIntertwiningMap_complexDerivMap`). -/
theorem isTwistedIntertwiningMap_complexDerivMap (hζ : ez.IsComplexification ζ ζ₁)
    (he : e.IsComplexification ρ ρ₁) (he' : e'.IsComplexification σ σ₁)
    (hG : ζ.IsCovariantNear ρ σ G 0) {ψ : AddChar H ℂ} {z : Vz} (hz : z ∈ ζ₁.isotypic ψ) :
    ρ₁.IsTwistedIntertwiningMap σ₁ ψ (complexDerivMap ez e e' G z) := by
  simpa using (isIntertwiningMap_complexDerivMap hζ he he' hG).isTwistedIntertwiningMap
    |>.apply_of_mem_isotypic hz

/-- **The second derivative of a covariant family at the complex fields intertwines the
translations**: `z̃ ↦ G̃₂[z̃, ·]` intertwines `ζ₁` with the conjugation by `ζ₁` and by the
conjugation by `ρ₁`, `σ₁`. -/
theorem isIntertwiningMap_complexDeriv₂Map (hζ : ez.IsComplexification ζ ζ₁)
    (he : e.IsComplexification ρ ρ₁) (he' : e'.IsComplexification σ σ₁)
    (hG : ζ.IsCovariantNear ρ σ G 0) :
    ζ₁.IsIntertwiningMap (ζ₁.linHom (ρ₁.linHom σ₁)) (complexDeriv₂Map ez e e' G) := by
  refine isIntertwiningMap_iff_comp.2 fun g ↦ ez.ext_incl fun x ↦ ez.ext_incl fun y ↦ ?_
  have h := Representation.fderiv_fderiv_apply_of_covariant (hG g) x (ζ g⁻¹ y)
  rw [map_zero, ← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one, one_apply_eq_self] at h
  rw [LinearMap.comp_apply, ← hζ g x, complexDeriv₂Map_incl_incl, h,
    he.extendHom_linHom_apply he']
  simp only [linHom_apply, LinearMap.comp_apply, ← hζ g⁻¹ y, complexDeriv₂Map_incl_incl]

/-- **The second derivative of a covariant family at Bloch waves of `ψ` and `ψ'` shifts the
quasi-momenta by `ψ + ψ'`** (`isIntertwiningMap_complexDeriv₂Map`). -/
theorem isTwistedIntertwiningMap_complexDeriv₂Map (hζ : ez.IsComplexification ζ ζ₁)
    (he : e.IsComplexification ρ ρ₁) (he' : e'.IsComplexification σ σ₁)
    (hG : ζ.IsCovariantNear ρ σ G 0) {ψ ψ' : AddChar H ℂ} {z z' : Vz} (hz : z ∈ ζ₁.isotypic ψ)
    (hz' : z' ∈ ζ₁.isotypic ψ') :
    ρ₁.IsTwistedIntertwiningMap σ₁ (ψ + ψ') (complexDeriv₂Map ez e e' G z z') := by
  have h := (isIntertwiningMap_complexDeriv₂Map hζ he he' hG).isTwistedIntertwiningMap
    |>.apply_of_mem_isotypic hz
  rw [zero_add] at h
  exact h.apply_of_mem_isotypic hz'

end Twisted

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
  g₀(p') s₂(p', p) u u'` for the vertices of second order. -/
theorem HasBlochVertexSymbolsAlong.comp
    {ζ : ∀ a, Representation ℝ (Multiplicative (Site (K a))) (Z a)}
    {ρ : ∀ a, Representation ℝ (Multiplicative (Site (K a))) (V a)}
    {σ : ∀ a, Representation ℝ (Multiplicative (Site (K a))) (W a)}
    (hζ : ∀ a, (ez a).IsComplexification (ζ a) (translation ℂ Z' (Site (K a)) (Yz a)))
    (hρ : ∀ a, (e a).IsComplexification (ρ a) (translation ℂ V' (Site (K a)) (Y a)))
    (hσ : ∀ a, (e' a).IsComplexification (σ a) (translation ℂ W' (Site (K a)) (Y' a)))
    {F : ∀ a, Site (K a) → Z a → V a →L[ℝ] W a} {Γ : ∀ a, Site (K a) → Z a → W a →L[ℝ] U a}
    (hF : ∀ a q, (ζ a).IsCovariantNear (ρ a) (σ a) (F a q) 0)
    (hF₂ : ∀ a q, ContDiffAt ℝ 2 (F a q) 0) (hΓ₂ : ∀ a q, ContDiffAt ℝ 2 (Γ a q) 0)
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
  obtain ⟨hs₁, hs₁', hs₁₀, hs₂⟩ := hvF
  obtain ⟨ht₁, ht₁', ht₁₀, ht₂⟩ := hvΓ
  -- the factor at `0` commutes with the translations, and the derivatives at the Bloch waves
  -- shift the quasi-momenta by their characters
  have hF₀ (a : α) (q : Site (K a)) :
      (translation ℂ V' (Site (K a)) (Y a)).IsTwistedIntertwiningMap
        (translation ℂ W' (Site (K a)) (Y' a)) (planeWave ((0 : ℤ) • q))
        ((e a).extendHom (e' a) (F a q 0 : V a →ₗ[ℝ] W a)) := by
    rw [zero_smul, planeWave_zero_eq_zero]
    exact ((hρ a).isIntertwiningMap_extendHom (hσ a)
      (hF a q).isIntertwiningMap_apply_zero).isTwistedIntertwiningMap
  have hF₁ (k : ℤ) (u : Dz → Z') (a : α) (q : Site (K a)) :=
    isTwistedIntertwiningMap_complexDerivMap (hζ a) (hρ a) (hσ a) (hF a q)
      (blochWave_mem_isotypic (cz a) (planeWave (k • q)) u)
  have hF₂' (u u' : Dz → Z') (a : α) (q : Site (K a)) :
      (translation ℂ V' (Site (K a)) (Y a)).IsTwistedIntertwiningMap
        (translation ℂ W' (Site (K a)) (Y' a)) (planeWave ((0 : ℤ) • q))
        (complexDeriv₂Map (ez a) (e a) (e' a) (F a q) (blochWave (cz a) (planeWave (-q)) u)
          (blochWave (cz a) (planeWave q) u')) := by
    rw [zero_smul, ← neg_add_cancel q, planeWave_add]
    exact isTwistedIntertwiningMap_complexDeriv₂Map (hζ a) (hρ a) (hσ a) (hF a q)
      (blochWave_mem_isotypic (cz a) _ u) (blochWave_mem_isotypic (cz a) _ u')
  have hd (a : α) (q : Site (K a)) := (hF₂ a q).differentiableAt (by simp)
  have hdΓ (a : α) (q : Site (K a)) := (hΓ₂ a q).differentiableAt (by simp)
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
    · rw [complexDeriv₂Map_comp (ez a) (e a) (e' a) (e'' a) (hΓ₂ a q) (hF₂ a q)]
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

open scoped LinearMap.ModuleTopology in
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

This is `HasVertexSymbolsAlong.inverse` for the families of the fields of a finer lattice. -/
theorem HasBlochVertexSymbolsAlong.inverse
    {ζ : ∀ a, Representation ℝ (Multiplicative (Site (K a))) (Z a)}
    {ρ : ∀ a, Representation ℝ (Multiplicative (Site (K a))) (V a)}
    {σ : ∀ a, Representation ℝ (Multiplicative (Site (K a))) (W a)}
    (hζ : ∀ a, (ez a).IsComplexification (ζ a) (translation ℂ Z' (Site (K a)) (Yz a)))
    (hρ : ∀ a, (e a).IsComplexification (ρ a) (translation ℂ V' (Site (K a)) (Y a)))
    (hσ : ∀ a, (e' a).IsComplexification (σ a) (translation ℂ W' (Site (K a)) (Y' a)))
    {A : ∀ a, Site (K a) → Z a → V a →L[ℝ] W a}
    (hA : ∀ a q, (ζ a).IsCovariantNear (ρ a) (σ a) (A a q) 0)
    (hA₂ : ∀ a q, ContDiffAt ℝ 2 (A a q) 0) (hA₀ : ∀ a q, (A a q 0).IsInvertible)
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
  have := IsModuleTopology.isTopologicalAddGroup ℂ ((D' → W') →ₗ[ℂ] (D → V'))
  obtain ⟨hs₁, hs₁', hs₁₀, hs₂⟩ := hv
  -- the inverse at `0` commutes with the translations, and the derivatives at the Bloch waves
  -- shift the quasi-momenta by their characters
  have hB₀ (a : α) (q : Site (K a)) :
      (translation ℂ W' (Site (K a)) (Y' a)).IsTwistedIntertwiningMap
        (translation ℂ V' (Site (K a)) (Y a)) (planeWave ((0 : ℤ) • q))
        ((e' a).extendHom (e a) ((A a q 0).inverse : W a →ₗ[ℝ] V a)) := by
    rw [zero_smul, planeWave_zero_eq_zero]
    exact ((hσ a).isIntertwiningMap_extendHom (hρ a)
      (hA a q).inverse.isIntertwiningMap_apply_zero).isTwistedIntertwiningMap
  have hA₁ (k : ℤ) (u : Dz → Z') (a : α) (q : Site (K a)) :
      (translation ℂ V' (Site (K a)) (Y a)).IsTwistedIntertwiningMap
        (translation ℂ W' (Site (K a)) (Y' a)) (planeWave (k • q))
        (complexDerivMap (ez a) (e a) (e' a) (A a q) (blochWave (cz a) (planeWave (k • q)) u)) :=
    isTwistedIntertwiningMap_complexDerivMap (hζ a) (hρ a) (hσ a) (hA a q)
      (blochWave_mem_isotypic (cz a) _ u)
  have hA₂' (u u' : Dz → Z') (a : α) (q : Site (K a)) :
      (translation ℂ V' (Site (K a)) (Y a)).IsTwistedIntertwiningMap
        (translation ℂ W' (Site (K a)) (Y' a)) (planeWave ((0 : ℤ) • q))
        (complexDeriv₂Map (ez a) (e a) (e' a) (A a q) (blochWave (cz a) (planeWave (-q)) u)
          (blochWave (cz a) (planeWave q) u')) := by
    rw [zero_smul, ← neg_add_cancel q, planeWave_add]
    exact isTwistedIntertwiningMap_complexDeriv₂Map (hζ a) (hρ a) (hσ a) (hA a q)
      (blochWave_mem_isotypic (cz a) _ u) (blochWave_mem_isotypic (cz a) _ u')
  have hd (a : α) (q : Site (K a)) := (hA₂ a q).differentiableAt (by simp)
  -- `ã⁻¹ Ã₁[z̃] ã⁻¹` at the Bloch waves of `q`, `-q` and `0`
  have h₁ (u : Dz → Z') := IsTorusSymbolAlong.blochFibre_comp (c' := c) 0 hB₀ hg₀
    (IsTorusSymbolAlong.blochFibre_comp (c' := c') 1
      (fun a q ↦ by simpa only [one_smul] using hA₁ 1 u a q) (hs₁ u) hg₀)
  have h₁' (u : Dz → Z') := IsTorusSymbolAlong.blochFibre_comp (c' := c) 0 hB₀ hg₀
    (IsTorusSymbolAlong.blochFibre_comp (c' := c') (-1)
      (fun a q ↦ by simpa only [neg_one_smul] using hA₁ (-1) u a q) (hs₁' u) hg₀)
  refine ⟨fun u ↦ ?_, fun u ↦ ?_, fun u ↦ ?_, fun u u' ↦ ?_⟩
  · refine ((h₁ u).neg.mono (S' := {0, 1}) (by decide)).congr (fun a q' q ↦ ?_) fun p' p ↦ ?_
    · rw [complexDerivMap_inverse (ez a) (e a) (e' a) (hd a q) (hA₀ a q), blochFibre_neg]
      rfl
    · simp only [zero_smul, add_zero, one_smul]
      rfl
  · refine ((h₁' u).neg.mono (S' := {-1, 0}) (by decide)).congr (fun a q' q ↦ ?_)
      fun p' p ↦ ?_
    · rw [complexDerivMap_inverse (ez a) (e a) (e' a) (hd a q) (hA₀ a q), blochFibre_neg]
      rfl
    · simp only [zero_smul, add_zero, neg_one_smul, sub_eq_add_neg]
      rfl
  · have h := IsTorusSymbolAlong.blochFibre_comp (c' := c) 0 hB₀ hg₀
      (IsTorusSymbolAlong.blochFibre_comp (c' := c') 0
        (fun a q ↦ by simpa only [zero_smul] using hA₁ 0 u a q) (hs₁₀ u) hg₀)
    refine (h.neg.mono (S' := {0}) (by decide)).congr (fun a q' q ↦ ?_) fun p' p ↦ ?_
    · rw [complexDerivMap_inverse (ez a) (e a) (e' a) (hd a q) (hA₀ a q), blochFibre_neg]
      rfl
    · simp only [zero_smul, add_zero]
      rfl
  · have h₂ := IsTorusSymbolAlong.blochFibre_comp (c' := c) 0 hB₀ hg₀
      (IsTorusSymbolAlong.blochFibre_comp (c' := c') 1
        (fun a q ↦ by simpa only [one_smul] using hA₁ 1 u' a q) (hs₁ u') (h₁' u))
    have h₃ := IsTorusSymbolAlong.blochFibre_comp (c' := c) 0 hB₀ hg₀
      (IsTorusSymbolAlong.blochFibre_comp (c' := c') (-1)
        (fun a q ↦ by simpa only [neg_one_smul] using hA₁ (-1) u a q) (hs₁' u) (h₁ u'))
    have h₄ := IsTorusSymbolAlong.blochFibre_comp (c' := c) 0 hB₀ hg₀
      (IsTorusSymbolAlong.blochFibre_comp (c' := c') 0 (hA₂' u u') (hs₂ u u') hg₀)
    refine (((h₂.mono (S' := {-1, 0, 1}) (by decide)).add
      (h₃.mono (S' := {-1, 0, 1}) (by decide))).sub
      (h₄.mono (S' := {-1, 0, 1}) (by decide))).congr (fun a q' q ↦ ?_) fun p' p ↦ ?_
    · rw [complexDeriv₂Map_inverse (ez a) (e a) (e' a) (hA₂ a q) (hA₀ a q), blochFibre_sub,
        blochFibre_add]
      rfl
    · simp only [zero_smul, add_zero, one_smul, neg_one_smul, sub_eq_add_neg,
        add_neg_cancel_right, neg_add_cancel_right]
      rfl

end Inverse

end CoreLean.WilsonLoop
