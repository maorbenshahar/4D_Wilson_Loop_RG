import CoreLean.WilsonLoop.Core.BlochVertexAdjoint
import CoreLean.WilsonLoop.Core.BlochVertexFibres
import CoreLean.WilsonLoop.Core.ComplexDerivLinear
import CoreLean.WilsonLoop.Core.VertexSymbolOn

/-!
# The fibre symbols of the vertices of composites, inverses and transposes

Supplement `S-sec:symbols` ("Symbols"), `S-eq:vertex-symbols`, `S-prop:bare-polarisation`,
Step 2.  The fibres of the vertices at the Bloch waves of the local operators have fibre symbols,
continuous everywhere and read at every pair of labels (`HasBlochVertexFibresAlong`); so have
those of their composites, of their inverses where the inverted fibre symbol is defined at every
momentum, and of their transposes.  The symbols are those of the rules for the symbols of the
vertices (`HasBlochVertexSymbolsAlong.comp`, `HasBlochVertexSymbolsAlong.inverse`,
`HasBlochVertexSymbolsAlong.adjoint`, with the operations `BlochVertexSymbols.comp`, `.inverse`,
`.adjoint`): both are the rules for the vertices at every reading of the symbols
(`IsTorusSymbolOn.blochFibre_complexDerivMap_comp`, …, `Core/VertexSymbolOn.lean`,
`Core/VertexSymbolOnAdjoint.lean`), here read at every pair of labels, where the conditions on
the readings are trivial.

These are the rules by which the projection `Π(X) = 1 - Q(X)ᵀ(Q(X)Q(X)ᵀ)⁻¹Q(X)` of the criticality
map inherits fibre symbols from the average `Q(X)`, whose fibre at the labels `q' ∈ ℤq` enters
the cross terms `DΠ(0)[a](DJ(0)b)` of the second derivative of the criticality map.

## Main statements

* `HasBlochVertexFibresAlong.comp`: the fibre symbols of the vertices of a composite.
* `HasBlochVertexFibresAlong.inverse`: the fibre symbols of the vertices of the inverses.
* `HasBlochVertexFibresAlong.adjoint`: the fibre symbols of the vertices of the transposes.

## References

* Supplement (`BALABAN_SUPPLEMENT.tex`) `S-sec:symbols` ("Symbols"), `S-eq:vertex-symbols`,
  `S-prop:bare-polarisation`.
-/

open Filter Function Representation AddAction

noncomputable section

namespace CoreLean.WilsonLoop

/-! ### Composites -/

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

/-- **The fibre symbols of the vertices of a composite** (Supplement `S-eq:vertex-symbols`,
`S-sec:symbols`): if the vertices at the Bloch waves of `F` and `Γ` have the fibre symbols `s`
and `t` (`HasBlochVertexFibresAlong`), their values at `0` the fibre symbols `f₀(p')` and
`g₀(p')`, `F` is covariant near `0` under the translations and both are of class `C²` at `0`,
then the vertices of `z ↦ Γ(z) F(z)` have the fibre symbols of the Leibniz rules, those of
`HasBlochVertexSymbolsAlong.comp`, at every pair of labels
(`IsTorusSymbolOn.blochFibre_complexDerivMap_comp`,
`IsTorusSymbolOn.blochFibre_complexDeriv₂Map_comp`). -/
theorem HasBlochVertexFibresAlong.comp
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
    (hf₀ : IsTorusFibreSymbolAlong l K (fun a q' q ↦ blochFibre (c a) (c' a) (planeWave q')
      ((e a).extendHom (e' a) (F a q 0 : V a →ₗ[ℝ] W a))) fun p' _ ↦ f₀ p')
    (hg₀ : IsTorusFibreSymbolAlong l K (fun a q' q ↦ blochFibre (c' a) (c'' a) (planeWave q')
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
    (hvF : HasBlochVertexFibresAlong l c c' cz e e' ez F s₁ s₁' s₁₀ s₂)
    (hvΓ : HasBlochVertexFibresAlong l c' c'' cz e' e'' ez Γ t₁ t₁' t₁₀ t₂) :
    HasBlochVertexFibresAlong l c c'' cz e e'' ez (fun a q z ↦ (Γ a q z).comp (F a q z))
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
  have hF₀ := hF.mono fun a ha q ↦ isIntertwiningMap_extendHom_of_covariant (hρ a) (hσ a) (ha q)
  have hF₁ (k : ℤ) (u : Dz → Z') := hF.mono fun a ha q ↦
    isTwistedIntertwiningMap_complexDerivMap_blochWave (hζ a) (hρ a) (hσ a) (ha q) (cz a) k q u
  have hd := (hF₂.and hΓ₂).mono fun a ha q ↦
    (⟨ha.1 q, ha.2 q⟩ : ContDiffAt ℝ 2 (F a q) 0 ∧ ContDiffAt ℝ 2 (Γ a q) 0)
  have hd₁ := hd.mono fun a ha q ↦
    (⟨(ha q).1.differentiableAt (by simp), (ha q).2.differentiableAt (by simp)⟩ :
      DifferentiableAt ℝ (F a q) 0 ∧ DifferentiableAt ℝ (Γ a q) 0)
  refine ⟨fun u ↦ ?_, fun u ↦ ?_, fun u ↦ ?_, fun u u' ↦ ?_⟩
  · refine (IsTorusSymbolOn.blochFibre_complexDerivMap_comp (f₀ := fun p' _ ↦ f₀ p')
      (g₀ := fun p' _ ↦ g₀ p') 1 hF₀
      ((hF₁ 1 u).mono fun a ha q ↦ by simpa only [one_smul] using ha q) hd₁ hf₀ hg₀ (hs₁ u)
      (ht₁ u) (.univ 1)).congr (fun _ _ _ ↦ rfl) fun p' p ↦ ?_
    rw [one_smul]
    rfl
  · refine (IsTorusSymbolOn.blochFibre_complexDerivMap_comp (f₀ := fun p' _ ↦ f₀ p')
      (g₀ := fun p' _ ↦ g₀ p') (-1) hF₀
      ((hF₁ (-1) u).mono fun a ha q ↦ by simpa only [neg_one_smul] using ha q) hd₁ hf₀ hg₀
      (hs₁' u) (ht₁' u) (.univ (-1))).congr (fun _ _ _ ↦ rfl) fun p' p ↦ ?_
    rw [neg_one_smul, sub_eq_add_neg]
    rfl
  · refine (IsTorusSymbolOn.blochFibre_complexDerivMap_comp (f₀ := fun p' _ ↦ f₀ p')
      (g₀ := fun p' _ ↦ g₀ p') 0 hF₀
      ((hF₁ 0 u).mono fun a ha q ↦ by simpa only [zero_smul] using ha q) hd₁ hf₀ hg₀
      (hs₁₀ u) (ht₁₀ u) (.univ 0)).congr (fun _ _ _ ↦ rfl) fun p' p ↦ ?_
    rw [zero_smul, add_zero]
    rfl
  · refine (IsTorusSymbolOn.blochFibre_complexDeriv₂Map_comp (f₀ := fun p' _ ↦ f₀ p')
      (g₀ := fun p' _ ↦ g₀ p') 1 (-1) 0 hF₀
      ((hF₁ 1 u').mono fun a ha q ↦ by simpa only [one_smul] using ha q)
      ((hF₁ (-1) u).mono fun a ha q ↦ by simpa only [neg_one_smul] using ha q)
      (hF.mono fun a ha q ↦ isTwistedIntertwiningMap_complexDeriv₂Map_blochWave (hζ a) (hρ a)
        (hσ a) (ha q) (cz a) q u u') hd hf₀ (hs₁ u') (hs₁' u) (hs₂ u u') (ht₂ u u') (ht₁' u)
      (ht₁ u') hg₀ (.univ 1) (.univ (-1)) (.univ 0)).congr (fun _ _ _ ↦ rfl) fun p' p ↦ ?_
    rw [one_smul, neg_one_smul, zero_smul, add_zero, sub_eq_add_neg]
    rfl

end Comp

/-! ### Inverses -/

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

/-- **The fibre symbols of the vertices of the inverses** (Supplement `S-prop:bare-polarisation`,
Step 2; `S-sec:symbols`, "Symbols"): if the vertices at the Bloch waves of `A` have the fibre
symbols `s` (`HasBlochVertexFibresAlong`), `A` is covariant near `0` under the translations and of
class `C²` at `0` with `A_a(q)(0)` invertible, and the inverses at `0` have the fibre symbol
`g₀(p')` at every label, then the vertices of `z ↦ A(z)⁻¹` have the fibre symbols of the expansion
of the inverse, those of `HasBlochVertexSymbolsAlong.inverse`, at every pair of labels
(`IsTorusSymbolOn.blochFibre_complexDerivMap_inverse`,
`IsTorusSymbolOn.blochFibre_complexDeriv₂Map_inverse`).  For the inverses of local operators,
`g₀(p')` is the inverse of their fibre symbol, which must be invertible at every momentum. -/
theorem HasBlochVertexFibresAlong.inverse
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
    (hg₀ : IsTorusFibreSymbolAlong l K (fun a q' q ↦ blochFibre (c' a) (c a) (planeWave q')
      ((e' a).extendHom (e a) ((A a q 0).inverse : W a →ₗ[ℝ] V a))) fun p' _ ↦ g₀ p')
    {s₁ s₁' : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) →
      (Dz → Z') →ₗ[ℂ] (D → V') →ₗ[ℂ] (D' → W')}
    {s₁₀ : EuclideanSpace ℝ (Fin 4) → (Dz → Z') →ₗ[ℂ] (D → V') →ₗ[ℂ] (D' → W')}
    {s₂ : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) →
      (Dz → Z') →ₗ[ℂ] (Dz → Z') →ₗ[ℂ] (D → V') →ₗ[ℂ] (D' → W')}
    (hv : HasBlochVertexFibresAlong l c c' cz e e' ez A s₁ s₁' s₁₀ s₂) :
    HasBlochVertexFibresAlong l c' c cz e' e ez (fun a q z ↦ (A a q z).inverse)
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
  obtain ⟨hs₁, hs₁', hs₁₀, hs₂⟩ := hv
  have hB₀ := hA.mono fun a ha q ↦
    isIntertwiningMap_extendHom_of_covariant (hσ a) (hρ a) (ha q).inverse
  have hA₁ (k : ℤ) (u : Dz → Z') := hA.mono fun a ha q ↦
    isTwistedIntertwiningMap_complexDerivMap_blochWave (hζ a) (hρ a) (hσ a) (ha q) (cz a) k q u
  have hd := (hA₂.and hA₀).mono fun a ha q ↦
    (⟨ha.1 q, ha.2 q⟩ : ContDiffAt ℝ 2 (A a q) 0 ∧ (A a q 0).IsInvertible)
  have hd₁ := hd.mono fun a ha q ↦
    (⟨(ha q).1.differentiableAt (by simp), (ha q).2⟩ :
      DifferentiableAt ℝ (A a q) 0 ∧ (A a q 0).IsInvertible)
  refine ⟨fun u ↦ ?_, fun u ↦ ?_, fun u ↦ ?_, fun u u' ↦ ?_⟩
  · refine (IsTorusSymbolOn.blochFibre_complexDerivMap_inverse (g₀ := fun p' _ ↦ g₀ p') 1 hB₀
      ((hA₁ 1 u).mono fun a ha q ↦ by simpa only [one_smul] using ha q) hd₁ hg₀ (hs₁ u) hg₀
      (.univ 1)).congr (fun _ _ _ ↦ rfl) fun p' p ↦ ?_
    rw [one_smul]
    rfl
  · refine (IsTorusSymbolOn.blochFibre_complexDerivMap_inverse (g₀ := fun p' _ ↦ g₀ p') (-1) hB₀
      ((hA₁ (-1) u).mono fun a ha q ↦ by simpa only [neg_one_smul] using ha q) hd₁ hg₀ (hs₁' u)
      hg₀ (.univ (-1))).congr (fun _ _ _ ↦ rfl) fun p' p ↦ ?_
    rw [neg_one_smul, sub_eq_add_neg]
    rfl
  · refine (IsTorusSymbolOn.blochFibre_complexDerivMap_inverse (g₀ := fun p' _ ↦ g₀ p') 0 hB₀
      ((hA₁ 0 u).mono fun a ha q ↦ by simpa only [zero_smul] using ha q) hd₁ hg₀ (hs₁₀ u) hg₀
      (.univ 0)).congr (fun _ _ _ ↦ rfl) fun p' p ↦ ?_
    rw [zero_smul, add_zero]
    rfl
  · refine (IsTorusSymbolOn.blochFibre_complexDeriv₂Map_inverse (g₀ := fun p' _ ↦ g₀ p') 1 (-1) 0
      hB₀
      ((hA₁ 1 u').mono fun a ha q ↦ by simpa only [one_smul] using ha q)
      ((hA₁ (-1) u).mono fun a ha q ↦ by simpa only [neg_one_smul] using ha q)
      (hA.mono fun a ha q ↦ isTwistedIntertwiningMap_complexDeriv₂Map_blochWave (hζ a) (hρ a)
        (hσ a) (ha q) (cz a) q u u') hd hg₀ (hs₁ u') (hs₁' u) (hs₂ u u') hg₀ (hs₁ u') (hs₁' u)
      (fun j _ ↦ .univ j) (.univ (-1)) (.univ 1)).congr (fun _ _ _ ↦ rfl) fun p' p ↦ ?_
    simp only [one_smul, neg_one_smul, zero_smul, add_zero, add_neg_cancel_right,
      neg_add_cancel_right, sub_eq_add_neg]
    rfl

end Inverse

/-! ### Transposes -/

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
  {A : ∀ a, Site (K a) → (Yz a → Z₀) →
    (PiLp 2 fun _ : Y a ↦ E₀) →L[ℝ] (PiLp 2 fun _ : Y' a ↦ E₀')}

/-- **The fibre symbols of the vertices of the transposes** (implicit in Supplement
`S-sec:symbols`, "Symbols", and `S-eq:vertex-symbols`): if the family `A` of maps of the `ℓ²`
fields of the tori, between representations complexified to the translations, is covariant near
`0` and of class `C²` there, and its vertices at the Bloch waves have the fibre symbols `g₁`,
`g₁'`, `g₁₀`, `g₂`, then the vertices of its transposes `z ↦ A(z)ᵀ` have the fibre symbols of
`HasBlochVertexSymbolsAlong.adjoint`, at every pair of labels
(`IsTorusSymbolOn.blochFibre_complexDerivMap_adjoint`,
`IsTorusSymbolOn.blochFibre_complexDeriv₂Map_adjoint`): the conjugate of a Bloch wave of `ψ_q` is
the Bloch wave of `ψ_{-q}` (`RealForm.pi_conjₛₗ_blochWave_planeWave`). -/
theorem HasBlochVertexFibresAlong.adjoint
    (hζ : ∀ a, (RealForm.pi fun _ : Yz a ↦ eZ).IsComplexification (ζ a)
      (translation ℂ Z' (Site (K a)) (Yz a)))
    (hρ : ∀ a, (RealForm.piLp (fun _ : Y a ↦ e₀) 2).IsComplexification (ρ a)
      (translation ℂ V₀ (Site (K a)) (Y a)))
    (hσ : ∀ a, (RealForm.piLp (fun _ : Y' a ↦ e₀') 2).IsComplexification (σ a)
      (translation ℂ W₀ (Site (K a)) (Y' a)))
    (hA : ∀ᶠ a in l, ∀ q, (ζ a).IsCovariantNear (ρ a) (σ a) (A a q) 0)
    (hA₂ : ∀ᶠ a in l, ∀ q, ContDiffAt ℝ 2 (A a q) 0)
    {g₁ g₁' : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) →
      (Dz → Z') →ₗ[ℂ] (D → V₀) →ₗ[ℂ] (D' → W₀)}
    {g₁₀ : EuclideanSpace ℝ (Fin 4) → (Dz → Z') →ₗ[ℂ] (D → V₀) →ₗ[ℂ] (D' → W₀)}
    {g₂ : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) →
      (Dz → Z') →ₗ[ℂ] (Dz → Z') →ₗ[ℂ] (D → V₀) →ₗ[ℂ] (D' → W₀)}
    (h : HasBlochVertexFibresAlong l c c' cz (fun a ↦ RealForm.piLp (fun _ : Y a ↦ e₀) 2)
      (fun a ↦ RealForm.piLp (fun _ : Y' a ↦ e₀') 2) (fun a ↦ RealForm.pi fun _ : Yz a ↦ eZ) A
      g₁ g₁' g₁₀ g₂) :
    HasBlochVertexFibresAlong l c' c cz (fun a ↦ RealForm.piLp (fun _ : Y' a ↦ e₀') 2)
      (fun a ↦ RealForm.piLp (fun _ : Y a ↦ e₀) 2) (fun a ↦ RealForm.pi fun _ : Yz a ↦ eZ)
      (fun a q z ↦ ContinuousLinearMap.adjoint (A a q z))
      (fun p' p ↦ (RealForm.pi fun _ : Dz ↦ eZ).conjAdjoint (RealForm.piLp (fun _ : D ↦ e₀) 2)
        (RealForm.piLp (fun _ : D' ↦ e₀') 2) (g₁' (p' + p) p))
      (fun p' p ↦ (RealForm.pi fun _ : Dz ↦ eZ).conjAdjoint (RealForm.piLp (fun _ : D ↦ e₀) 2)
        (RealForm.piLp (fun _ : D' ↦ e₀') 2) (g₁ (p' - p) p))
      (fun p' ↦ (RealForm.pi fun _ : Dz ↦ eZ).conjAdjoint (RealForm.piLp (fun _ : D ↦ e₀) 2)
        (RealForm.piLp (fun _ : D' ↦ e₀') 2) (g₁₀ p'))
      (fun p' p ↦ (RealForm.pi fun _ : Dz ↦ eZ).conjAdjoint₂ (RealForm.piLp (fun _ : D ↦ e₀) 2)
        (RealForm.piLp (fun _ : D' ↦ e₀') 2) (g₂ p' p).flip) := by
  -- on the indices where `A` is covariant, the transposes are covariant too, and the derivatives
  -- of both at the Bloch waves of `ψ_{k q}` shift the quasi-momenta by `ψ_{k q}`
  have hAt (a : α) (ha : ∀ q, (ζ a).IsCovariantNear (ρ a) (σ a) (A a q) 0) (q : Site (K a)) :=
    (ha q).adjoint (hρ a).isUnitary_of_translation (hσ a).isUnitary_of_translation
  have hT (k : ℤ) (u : Dz → Z') := hA.mono fun a ha q ↦
    isTwistedIntertwiningMap_complexDerivMap_blochWave (hζ a) (hρ a) (hσ a) (ha q) (cz a) k q u
  have hTt (k : ℤ) (u : Dz → Z') := hA.mono fun a ha q ↦
    isTwistedIntertwiningMap_complexDerivMap_blochWave (hζ a) (hσ a) (hρ a) (hAt a ha q) (cz a) k
      q u
  have hc (a : α) := RealForm.pi_conjₛₗ_blochWave_planeWave eZ (cz a)
  set cZ := RealForm.pi fun _ : Dz ↦ eZ
  -- the vertices of the transposes are the adjoints of those of `A` at the conjugate Bloch waves
  refine ⟨fun u ↦ ?_, fun u ↦ ?_, fun u ↦ ?_, fun u u' ↦ ?_⟩
  · refine (IsTorusSymbolOn.blochFibre_complexDerivMap_adjoint 1 (fun a q ↦ hc a q u)
      ((hT (-1) (cZ.conjₛₗ u)).mono fun a ha q ↦ by simpa only [neg_one_zsmul] using ha q)
      ((hTt 1 u).mono fun a ha q ↦ by simpa only [one_zsmul] using ha q)
      (h.vertex' (cZ.conjₛₗ u)) (.univ _)).congr
      (fun _ _ _ ↦ rfl) fun p' p ↦ by rw [one_zsmul]; rfl
  · refine (IsTorusSymbolOn.blochFibre_complexDerivMap_adjoint (-1)
      (fun a q ↦ by rw [hc a (-q) u, neg_neg])
      ((hT 1 (cZ.conjₛₗ u)).mono fun a ha q ↦ by simpa only [neg_neg, one_zsmul] using ha q)
      ((hTt (-1) u).mono fun a ha q ↦ by simpa only [neg_one_zsmul] using ha q)
      (h.vertex (cZ.conjₛₗ u)) (.univ _)).congr
      (fun _ _ _ ↦ rfl) fun p' p ↦ by rw [neg_one_zsmul, ← sub_eq_add_neg]; rfl
  · refine (IsTorusSymbolOn.blochFibre_complexDerivMap_adjoint 0
      (fun a q ↦ by rw [hc a 0 u, neg_zero])
      ((hT 0 (cZ.conjₛₗ u)).mono fun a ha q ↦ by simpa only [neg_zero, zero_zsmul] using ha q)
      ((hTt 0 u).mono fun a ha q ↦ by simpa only [zero_zsmul] using ha q)
      (h.vertex₀ (cZ.conjₛₗ u)) (.univ _)).congr
      (fun _ _ _ ↦ rfl) fun p' p ↦ by rw [zero_zsmul, add_zero]; rfl
  · refine (IsTorusSymbolOn.blochFibre_complexDeriv₂Map_adjoint 0
      (fun a q ↦ by rw [hc a (-q) u, neg_neg]) (fun a q ↦ hc a q u') hA₂
      (hA.mono fun a ha q ↦ by
        simpa only [neg_zero] using isTwistedIntertwiningMap_complexDeriv₂Map_blochWave (hζ a)
          (hρ a) (hσ a) (ha q) (cz a) q (cZ.conjₛₗ u') (cZ.conjₛₗ u))
      (hA.mono fun a ha q ↦ isTwistedIntertwiningMap_complexDeriv₂Map_blochWave (hζ a) (hσ a)
        (hρ a) (hAt a ha q) (cz a) q u u')
      (h.vertex₂ (cZ.conjₛₗ u') (cZ.conjₛₗ u)) (.univ _)).congr
      (fun _ _ _ ↦ rfl) fun p' p ↦ by rw [zero_zsmul, add_zero]; rfl

end Adjoint

/-! ### Negatives and sums with constants -/

section Linear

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
  {ez : ∀ a, RealForm (Z a) (Yz a → Z')} {F : ∀ a, Site (K a) → Z a → V a →L[ℝ] W a}
  {s₁ s₁' : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) →
    (Dz → Z') →ₗ[ℂ] (D → V') →ₗ[ℂ] (D' → W')}
  {s₁₀ : EuclideanSpace ℝ (Fin 4) → (Dz → Z') →ₗ[ℂ] (D → V') →ₗ[ℂ] (D' → W')}
  {s₂ : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) →
    (Dz → Z') →ₗ[ℂ] (Dz → Z') →ₗ[ℂ] (D → V') →ₗ[ℂ] (D' → W')}

namespace HasBlochVertexFibresAlong

/-- **The fibre symbols of the vertices of a negative** are the negatives of the fibre symbols
(`complexDerivMap_neg`, `complexDeriv₂Map_neg`). -/
theorem neg [ContinuousNeg ((D → V') →ₗ[ℂ] (D' → W'))]
    (hF : HasBlochVertexFibresAlong l c c' cz e e' ez F s₁ s₁' s₁₀ s₂) :
    HasBlochVertexFibresAlong l c c' cz e e' ez (fun a q z ↦ -F a q z) (-s₁) (-s₁') (-s₁₀)
      (-s₂) where
  vertex u := (hF.vertex u).neg.congr (fun a q' q ↦ by
    rw [complexDerivMap_neg, LinearMap.neg_apply, blochFibre_neg]) fun _ _ ↦ rfl
  vertex' u := (hF.vertex' u).neg.congr (fun a q' q ↦ by
    rw [complexDerivMap_neg, LinearMap.neg_apply, blochFibre_neg]) fun _ _ ↦ rfl
  vertex₀ u := (hF.vertex₀ u).neg.congr (fun a q' q ↦ by
    rw [complexDerivMap_neg, LinearMap.neg_apply, blochFibre_neg]) fun _ _ ↦ rfl
  vertex₂ u u' := (hF.vertex₂ u u').neg.congr (fun a q' q ↦ by
    rw [complexDeriv₂Map_neg, LinearMap.neg_apply, LinearMap.neg_apply, blochFibre_neg])
    fun _ _ ↦ rfl

/-- **The vertices of a sum with a constant** are those of the family. -/
theorem add_const (hF : HasBlochVertexFibresAlong l c c' cz e e' ez F s₁ s₁' s₁₀ s₂)
    (C : ∀ a, Site (K a) → V a →L[ℝ] W a) :
    HasBlochVertexFibresAlong l c c' cz e e' ez (fun a q z ↦ F a q z + C a q) s₁ s₁' s₁₀ s₂ where
  vertex u := by simpa only [complexDerivMap_add_const] using hF.vertex u
  vertex' u := by simpa only [complexDerivMap_add_const] using hF.vertex' u
  vertex₀ u := by simpa only [complexDerivMap_add_const] using hF.vertex₀ u
  vertex₂ u u' := by simpa only [complexDeriv₂Map_add_const] using hF.vertex₂ u u'

/-- **The vertices of a constant minus a family** are the negatives of those of the family
(`HasBlochVertexFibresAlong.neg`, `HasBlochVertexFibresAlong.add_const`): for instance those of
`Π(X) = 1 - Q(X)ᵀ(Q(X)Q(X)ᵀ)⁻¹Q(X)`. -/
theorem const_sub [ContinuousNeg ((D → V') →ₗ[ℂ] (D' → W'))]
    (hF : HasBlochVertexFibresAlong l c c' cz e e' ez F s₁ s₁' s₁₀ s₂)
    (C : ∀ a, Site (K a) → V a →L[ℝ] W a) :
    HasBlochVertexFibresAlong l c c' cz e e' ez (fun a q z ↦ C a q - F a q z) (-s₁) (-s₁')
      (-s₁₀) (-s₂) := by
  simpa only [neg_add_eq_sub] using hF.neg.add_const C

end HasBlochVertexFibresAlong

end Linear

end CoreLean.WilsonLoop
