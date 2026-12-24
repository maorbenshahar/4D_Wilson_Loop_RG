module

public import CoreLean.WilsonLoop.Core.BlochVertexSymbolsOn
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Calculus.FDeriv.MapInverse

/-!
# The vertices of the orthogonal projection onto the kernel of a family

Supplement `S-sec:symbols` ("Symbols"), `S-eq:vertex-symbols`, `S-lem:top-taylor` (i).  For a
family `Q(z)` of maps of the `ℓ²` fields of the
tori with `Q(0)Q(0)ᵀ` invertible, the orthogonal projection onto the kernel of `Q(z)` is
`Π(z) = 1 - Q(z)ᵀ(Q(z)Q(z)ᵀ)⁻¹Q(z)`.  If `Q` is covariant near `0` under the translations and of
class `C²` there, its vertices at the Bloch waves have symbols on a reading of the singular shifts
(`HasBlochVertexSymbolsOn`), and its value at `0` and the inverse of its Gram operator at `0` have
symbols there, then the vertices of `Π` have symbols on the same reading
(`HasBlochVertexSymbolsOn.id_sub_adjoint_comp_inverse_comp`): the rules of the transposes, the
composites, the inverses and the differences (`HasBlochVertexSymbolsOn.adjoint`, `.comp`,
`.inverse`, `.const_sub`), with the symbols at `0` of the composite and the transpose
(`IsTorusSymbolOn.blochFibre_extendHom_comp_zero`,
`IsTorusSymbolOn.blochFibre_extendHom_adjoint_zero`).

## Main statements

* `HasBlochVertexSymbolsOn.id_sub_adjoint_comp_inverse_comp`: **the vertices of
  `1 - Qᵀ(QQᵀ)⁻¹Q` have symbols**.

## References

* Supplement `S-sec:symbols`, `S-eq:vertex-symbols`.
-/

@[expose] public section

open Filter Function Representation AddAction

namespace CoreLean.WilsonLoop

/-! ### The projection onto the kernel -/

section Projection

variable {D D' Dz E₀ E₀' Z₀ V₀ W₀ Z' : Type*} [Finite D] [Finite D']
  [NormedAddCommGroup E₀] [InnerProductSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  [NormedAddCommGroup E₀'] [InnerProductSpace ℝ E₀'] [FiniteDimensional ℝ E₀']
  [NormedAddCommGroup Z₀] [NormedSpace ℝ Z₀] [FiniteDimensional ℝ Z₀]
  [AddCommGroup V₀] [Module ℂ V₀] [AddCommGroup W₀] [Module ℂ W₀] [AddCommGroup Z'] [Module ℂ Z']
  [FiniteDimensional ℂ V₀] [FiniteDimensional ℂ W₀]
  [TopologicalSpace ((D → V₀) →ₗ[ℂ] (D' → W₀))] [IsModuleTopology ℂ ((D → V₀) →ₗ[ℂ] (D' → W₀))]
  [TopologicalSpace ((D' → W₀) →ₗ[ℂ] (D → V₀))] [IsModuleTopology ℂ ((D' → W₀) →ₗ[ℂ] (D → V₀))]
  [TopologicalSpace ((D' → W₀) →ₗ[ℂ] (D' → W₀))] [IsModuleTopology ℂ ((D' → W₀) →ₗ[ℂ] (D' → W₀))]
  [TopologicalSpace ((D → V₀) →ₗ[ℂ] (D → V₀))] [IsModuleTopology ℂ ((D → V₀) →ₗ[ℂ] (D → V₀))]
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
  {Q : ∀ a, Site (K a) → (Yz a → Z₀) →
    (PiLp 2 fun _ : Y a ↦ E₀) →L[ℝ] (PiLp 2 fun _ : Y' a ↦ E₀')}
  {R : Finset ℤ → Set (EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4))}
  {L : ∀ a, Site (K a) → Site (K a) → Prop}

/-- **The vertices of the projection onto the kernel have symbols** (Supplement `S-sec:symbols`,
"Symbols", `S-eq:vertex-symbols`): on a reading of the singular shifts (`IsShiftReading`), let
`Q` be a family of maps of the `ℓ²` fields of the tori, between representations complexified to
the translations, covariant near `0` and of class `C²` there, with `Q(0)Q(0)ᵀ` invertible, whose
vertices at the Bloch waves have symbols (`HasBlochVertexSymbolsOn`) and whose value at `0` and the
inverse of the Gram operator `(Q(0)Q(0)ᵀ)⁻¹` have the symbols `q₀(p')` and `g₀(p')` on `R {0}`.
Then the vertices of `z ↦ 1 - Q(z)ᵀ(Q(z)Q(z)ᵀ)⁻¹Q(z)`, the orthogonal projection onto the kernel
of `Q(z)`, have symbols on the same reading: those given by the rules of the transposes, the
composites, the inverses and the differences (`HasBlochVertexSymbolsOn.adjoint`, `.comp`,
`.inverse`, `.const_sub`), with the symbols at `0` `q₀(p')^*` of `Q(0)ᵀ` and `g₀(p') q₀(p')` of
`(Q(0)Q(0)ᵀ)⁻¹Q(0)` (`IsTorusSymbolOn.blochFibre_extendHom_adjoint_zero`,
`IsTorusSymbolOn.blochFibre_extendHom_comp_zero`). -/
theorem HasBlochVertexSymbolsOn.id_sub_adjoint_comp_inverse_comp (hR : IsShiftReading K R L)
    (hζ : ∀ a, (RealForm.pi fun _ : Yz a ↦ eZ).IsComplexification (ζ a)
      (translation ℂ Z' (Site (K a)) (Yz a)))
    (hρ : ∀ a, (RealForm.piLp (fun _ : Y a ↦ e₀) 2).IsComplexification (ρ a)
      (translation ℂ V₀ (Site (K a)) (Y a)))
    (hσ : ∀ a, (RealForm.piLp (fun _ : Y' a ↦ e₀') 2).IsComplexification (σ a)
      (translation ℂ W₀ (Site (K a)) (Y' a)))
    (hQ : ∀ᶠ a in l, ∀ q, (ζ a).IsCovariantNear (ρ a) (σ a) (Q a q) 0)
    (hQ₂ : ∀ᶠ a in l, ∀ q, ContDiffAt ℝ 2 (Q a q) 0)
    (hG : ∀ᶠ a in l, ∀ q, ((Q a q 0).comp (ContinuousLinearMap.adjoint (Q a q 0))).IsInvertible)
    {q₀ : EuclideanSpace ℝ (Fin 4) → (D → V₀) →ₗ[ℂ] (D' → W₀)}
    {g₀ : EuclideanSpace ℝ (Fin 4) → (D' → W₀) →ₗ[ℂ] (D' → W₀)}
    (hq₀ : IsTorusSymbolOn l K (R {0}) L (fun a q' q ↦ blochFibre (c a) (c' a) (planeWave q')
      ((RealForm.piLp (fun _ : Y a ↦ e₀) 2).extendHom (RealForm.piLp (fun _ : Y' a ↦ e₀') 2)
        (Q a q 0 : _ →ₗ[ℝ] _))) fun p' _ ↦ q₀ p')
    (hg₀ : IsTorusSymbolOn l K (R {0}) L (fun a q' q ↦ blochFibre (c' a) (c' a) (planeWave q')
      ((RealForm.piLp (fun _ : Y' a ↦ e₀') 2).extendHom (RealForm.piLp (fun _ : Y' a ↦ e₀') 2)
        (((Q a q 0).comp (ContinuousLinearMap.adjoint (Q a q 0))).inverse : _ →ₗ[ℝ] _)))
      fun p' _ ↦ g₀ p')
    {s₁ s₁' : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) →
      (Dz → Z') →ₗ[ℂ] (D → V₀) →ₗ[ℂ] (D' → W₀)}
    {s₁₀ : EuclideanSpace ℝ (Fin 4) → (Dz → Z') →ₗ[ℂ] (D → V₀) →ₗ[ℂ] (D' → W₀)}
    {s₂ : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) →
      (Dz → Z') →ₗ[ℂ] (Dz → Z') →ₗ[ℂ] (D → V₀) →ₗ[ℂ] (D' → W₀)}
    (hv : HasBlochVertexSymbolsOn R L l c c' cz (fun a ↦ RealForm.piLp (fun _ : Y a ↦ e₀) 2)
      (fun a ↦ RealForm.piLp (fun _ : Y' a ↦ e₀') 2) (fun a ↦ RealForm.pi fun _ : Yz a ↦ eZ) Q
      s₁ s₁' s₁₀ s₂) :
    ∃ t₁ t₁' t₁₀ t₂, HasBlochVertexSymbolsOn R L l c c cz
      (fun a ↦ RealForm.piLp (fun _ : Y a ↦ e₀) 2) (fun a ↦ RealForm.piLp (fun _ : Y a ↦ e₀) 2)
      (fun a ↦ RealForm.pi fun _ : Yz a ↦ eZ)
      (fun a q z ↦ ContinuousLinearMap.id ℝ _ - (ContinuousLinearMap.adjoint (Q a q z)).comp
        (((Q a q z).comp (ContinuousLinearMap.adjoint (Q a q z))).inverse.comp (Q a q z)))
      t₁ t₁' t₁₀ t₂ := by
  have := Fintype.ofFinite D
  have := Fintype.ofFinite D'
  have := IsModuleTopology.isTopologicalAddGroup ℂ ((D → V₀) →ₗ[ℂ] (D → V₀))
  -- the transposes
  have hQt := hQ.mono fun a ha q ↦
    (ha q).adjoint (hρ a).isUnitary_of_translation (hσ a).isUnitary_of_translation
  have hQt₂ : ∀ᶠ a in l, ∀ q, ContDiffAt ℝ 2 (fun z ↦ ContinuousLinearMap.adjoint (Q a q z)) 0 :=
    hQ₂.mono fun a ha q ↦
      (ContinuousLinearMap.realAdjoint (V := PiLp 2 fun _ : Y a ↦ E₀)
        (W := PiLp 2 fun _ : Y' a ↦ E₀')).contDiff.contDiffAt.comp _ (ha q)
  have hqt := hq₀.blochFibre_extendHom_adjoint_zero hρ hσ hQ
  have hvt := hv.adjoint hR hζ hρ hσ hQ hQ₂
  -- the Gram operators `QQᵀ` and their inverses
  have hvG := hvt.comp hR hζ hσ hρ hQt hQt₂ hQ₂ hqt hq₀ hv
  have hGcov := (hQ.and hQt).mono fun a ha q ↦ (ha.1 q).comp (ha.2 q)
  have hG₂ := (hQ₂.and hQt₂).mono fun a ha q ↦ (ha.1 q).clm_comp (ha.2 q)
  have hvI := hvG.inverse hR hζ hσ hσ hGcov hG₂ hG hg₀
  have hI₂ : ∀ᶠ a in l, ∀ q, ContDiffAt ℝ 2 (fun z ↦ ((Q a q z).comp
      (ContinuousLinearMap.adjoint (Q a q z))).inverse) 0 :=
    (hG₂.and hG).mono fun a ha q ↦ by
      obtain ⟨e, he⟩ := ha.2 q
      exact ContDiffAt.comp _ (g := ContinuousLinearMap.inverse)
        (by rw [← he]; exact contDiffAt_map_inverse e) (ha.1 q)
  -- `(QQᵀ)⁻¹Q`, then `Qᵀ(QQᵀ)⁻¹Q`
  have hr₀ := IsTorusSymbolOn.blochFibre_extendHom_comp_zero hρ hσ
    (Γ := fun a q z ↦ ((Q a q z).comp (ContinuousLinearMap.adjoint (Q a q z))).inverse) hQ hq₀ hg₀
  have hvR := hv.comp hR hζ hρ hσ hQ hQ₂ hI₂ hq₀ hg₀ hvI
  have hRcov := (hQ.and hGcov).mono fun a ha q ↦ (ha.2 q).inverse.comp (ha.1 q)
  have hR₂ := (hQ₂.and hI₂).mono fun a ha q ↦ (ha.2 q).clm_comp (ha.1 q)
  exact ⟨_, _, _, _, (hvR.comp hR hζ hρ hσ hRcov hR₂ hQt₂ hr₀ hqt hvt).const_sub
    fun a q ↦ ContinuousLinearMap.id ℝ _⟩

end Projection

end CoreLean.WilsonLoop
