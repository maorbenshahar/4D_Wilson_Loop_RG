import CoreLean.WilsonLoop.Core.VertexCalculus
import CoreLean.WilsonLoop.ForMathlib.Analysis.Calculus.FDeriv.MapInverse
import CoreLean.WilsonLoop.ForMathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible

/-!
# The vertices of the inverses of families of maps

Supplement `S-prop:bare-polarisation`, Step 2: the factor `1 + S_D 𝒲` of the Feynman gauge
determinant contains the inverses `S_D = (Dᵀ D)⁻²` and `h_⊥⁻¹` of families of operators, whose
vertices are those of the expansion of the inverse.  For a family `A` with `a = A(0)` invertible,
at the complex fields (`complexVertex`, `complexVertex₂`):
* `(A⁻¹)~₁[w] = -ã⁻¹ Ã₁[w] ã⁻¹` (`complexVertex_inverse`);
* `(A⁻¹)~₂[w, w'] = ã⁻¹ Ã₁[w] ã⁻¹ Ã₁[w'] ã⁻¹ + ã⁻¹ Ã₁[w'] ã⁻¹ Ã₁[w] ã⁻¹ - ã⁻¹ Ã₂[w, w'] ã⁻¹`
  (`complexVertex₂_inverse`),
from the derivatives of the inverses of a family (`fderiv_clm_inverse_apply`,
`fderiv_fderiv_clm_inverse_apply`).

On the tori, if the vertices of a covariant family have symbols (`HasVertexSymbols`) and the
fibres of `ã⁻¹` have the symbol `g₀(p')`, the vertices of the inverses have the symbols of these
formulas with each factor at its quasi-momentum (`HasVertexSymbolsAlong.inverse`):
* `-g₀(p' + p) s₁(p', p) g₀(p')` at the plane waves;
* `-g₀(p' - p) s₁'(p', p) g₀(p')` at the conjugate plane waves;
* `g₀(p') s₁'(p' + p, p) g₀(p' + p) s₁(p', p) g₀(p') + g₀(p') s₁(p' - p, p) g₀(p' - p) s₁'(p', p)
  g₀(p') - g₀(p') s₂(p', p) g₀(p')` for the vertices of second order.

The inverse `ã⁻¹` is singular where the symbol of `ã` is not invertible; on the tori the families
are regularised on the coset `ℤψ_q` (by `Q₀`, `P₀`, the real Bloch projections
`Representation.realBlochProj`), which vanish on the fibres off `ℤψ_q`, so that `g₀` is the
inverse of the symbol of `ã` off `p' ≡ 0`
(`isTorusSymbolAlong_blochFibre_extend_ringInverse_add_realBlochProj`).  The internal lines
`g₀(p' ± p)` of the vertices sit at the singular points `p' ≡ ∓p` that `HasVertexSymbols` allows,
so the singular sets do not grow.

## Main statements

* `complexVertex_inverse`, `complexVertex₂_inverse`: the vertices of the inverses.
* `HasVertexSymbolsAlong.inverse`: the symbols of the vertices of the inverses (for families of
  operators and `Ring.inverse`, see `IsVertexFamilyAlong.ringInverse`).

## References

* Supplement `S-prop:bare-polarisation` (Step 2), `S-eq:vertex-symbols`, `S-sec:symbols`
  ("Symbols").
-/

open Filter Finset Function Representation
open scoped Topology

noncomputable section

namespace CoreLean.WilsonLoop

attribute [local instance] AddAction.prodSnd

/-! ### The vertices of the inverses -/

section Vertex

variable {β E V W V₁ W₁ : Type*} [Fintype β] [DecidableEq β] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup W₁]
  [Module ℂ W₁] (e : RealForm V V₁) (e' : RealForm W W₁) {A : (β → E) → V →L[ℝ] W}

/-- **The vertex of first order of the inverses** (Supplement `S-prop:bare-polarisation`,
Step 2): for a family with `a = A(0)` invertible, `(A⁻¹)~₁[w] = -ã⁻¹ Ã₁[w] ã⁻¹`
(`fderiv_clm_inverse_apply`). -/
theorem complexVertex_inverse (hA : DifferentiableAt ℝ A 0) (h₀ : (A 0).IsInvertible) (X : E)
    (w : β → ℂ) :
    complexVertex e' e (fun b ↦ (A b).inverse) X w =
      -(e'.extendHom e ((A 0).inverse : W →ₗ[ℝ] V) ∘ₗ complexVertex e e' A X w ∘ₗ
        e'.extendHom e ((A 0).inverse : W →ₗ[ℝ] V)) := by
  simp only [complexVertex_apply, fderiv_clm_inverse_apply hA h₀,
    ContinuousLinearMap.toLinearMap_neg, ContinuousLinearMap.toLinearMap_comp, map_neg,
    RealForm.extendHom_comp _ e', RealForm.extendHom_comp _ e]
  ext v
  simp only [LinearMap.neg_apply, LinearMap.comp_apply, LinearMap.sum_apply,
    LinearMap.smul_apply, map_sum, map_smul, smul_neg, sum_neg_distrib]

/-- **The vertex of second order of the inverses** (Supplement `S-prop:bare-polarisation`,
Step 2): for a family of class `C²` at `0` with `a = A(0)` invertible,
`(A⁻¹)~₂[w, w'] = ã⁻¹ Ã₁[w] ã⁻¹ Ã₁[w'] ã⁻¹ + ã⁻¹ Ã₁[w'] ã⁻¹ Ã₁[w] ã⁻¹ - ã⁻¹ Ã₂[w, w'] ã⁻¹`
(`fderiv_fderiv_clm_inverse_apply`). -/
theorem complexVertex₂_inverse (hA : ContDiffAt ℝ 2 A 0) (h₀ : (A 0).IsInvertible) (X : E)
    (w w' : β → ℂ) :
    complexVertex₂ e' e (fun b ↦ (A b).inverse) X w w' =
      e'.extendHom e ((A 0).inverse : W →ₗ[ℝ] V) ∘ₗ complexVertex e e' A X w ∘ₗ
          e'.extendHom e ((A 0).inverse : W →ₗ[ℝ] V) ∘ₗ complexVertex e e' A X w' ∘ₗ
            e'.extendHom e ((A 0).inverse : W →ₗ[ℝ] V) +
        e'.extendHom e ((A 0).inverse : W →ₗ[ℝ] V) ∘ₗ complexVertex e e' A X w' ∘ₗ
          e'.extendHom e ((A 0).inverse : W →ₗ[ℝ] V) ∘ₗ complexVertex e e' A X w ∘ₗ
            e'.extendHom e ((A 0).inverse : W →ₗ[ℝ] V) -
        e'.extendHom e ((A 0).inverse : W →ₗ[ℝ] V) ∘ₗ complexVertex₂ e e' A X w w' ∘ₗ
          e'.extendHom e ((A 0).inverse : W →ₗ[ℝ] V) := by
  simp only [complexVertex₂_apply, complexVertex_apply, fderiv_fderiv_clm_inverse_apply hA h₀,
    ContinuousLinearMap.toLinearMap_add, ContinuousLinearMap.toLinearMap_sub,
    ContinuousLinearMap.toLinearMap_comp, map_add, map_sub, RealForm.extendHom_comp _ e',
    RealForm.extendHom_comp _ e]
  ext v
  simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.sum_apply,
    LinearMap.smul_apply, map_sum, map_smul, smul_add, smul_sub, sum_add_distrib, sum_sub_distrib,
    smul_sum, smul_smul]
  congr 2
  · rw [sum_comm]
    exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by rw [mul_comm]

end Vertex

/-! ### The symbols of the vertices of the inverses -/

section HasVertexSymbols

variable {D D' E V' W' : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  [AddCommGroup V'] [Module ℂ V'] [AddCommGroup W'] [Module ℂ W'] [FiniteDimensional ℂ V']
  [FiniteDimensional ℂ W'] [Finite D] [Finite D']
  [TopologicalSpace ((D → V') →ₗ[ℂ] (D' → W'))] [IsModuleTopology ℂ ((D → V') →ₗ[ℂ] (D' → W'))]
  [TopologicalSpace ((D' → W') →ₗ[ℂ] (D → V'))] [IsModuleTopology ℂ ((D' → W') →ₗ[ℂ] (D → V'))]
  {α : Type*} {l : Filter α} {K : α → ℕ} [∀ a, NeZero (K a)]
  {Y Y' V W : α → Type*} [∀ a, AddAction (Site (K a)) (Y a)]
  [∀ a, AddAction (Site (K a)) (Y' a)]
  [∀ a, NormedAddCommGroup (V a)] [∀ a, NormedSpace ℝ (V a)] [∀ a, FiniteDimensional ℝ (V a)]
  [∀ a, NormedAddCommGroup (W a)] [∀ a, NormedSpace ℝ (W a)] [∀ a, FiniteDimensional ℝ (W a)]
  {c : ∀ a, AddAction.FundamentalChart (Site (K a)) D (Y a)}
  {c' : ∀ a, AddAction.FundamentalChart (Site (K a)) D' (Y' a)}
  {e : ∀ a, RealForm (V a) (Y a → V')} {e' : ∀ a, RealForm (W a) (Y' a → W')}
  {ρ : ∀ a, Representation ℝ (Multiplicative (Site (K a))) (V a)}
  {σ : ∀ a, Representation ℝ (Multiplicative (Site (K a))) (W a)}
  {s₁ s₁' : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) → Fin 4 → E →
    (D → V') →ₗ[ℂ] (D' → W')}
  {s₂ : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) → Fin 4 → Fin 4 → E →
    (D → V') →ₗ[ℂ] (D' → W')}
  {g₀ : EuclideanSpace ℝ (Fin 4) → (D' → W') →ₗ[ℂ] (D → V')}

open scoped LinearMap.ModuleTopology in
/-- **The symbols of the vertices of the inverses** (Supplement `S-prop:bare-polarisation`,
Step 2; `S-sec:symbols`, "Symbols"): let `A_a(q)` be families of maps, covariant near `0` under
the translations and of class `C²` at `0`, with `A_a(q)(0)` invertible, whose vertices have the
symbols `s` (`HasVertexSymbols`) and whose inverses at `0` have the fibre symbol `g₀(p')`.  Then
the vertices of the inverses `b ↦ A_a(q)(b)⁻¹` have the symbols of the expansion of the inverse
(`complexVertex_inverse`, `complexVertex₂_inverse`) with each factor at its quasi-momentum:
* `-g₀(p' + p) s₁(p', p) g₀(p')` at the plane waves;
* `-g₀(p' - p) s₁'(p', p) g₀(p')` at the conjugate plane waves;
* `g₀(p') s₁'(p' + p, p) g₀(p' + p) s₁(p', p) g₀(p') +
  g₀(p') s₁(p' - p, p) g₀(p' - p) s₁'(p', p) g₀(p') - g₀(p') s₂(p', p) g₀(p')` for the vertices
  of second order.

The singular points stay those allowed by `HasVertexSymbols`: the internal lines at `p' ± p` of
the inverse sit at `p' ≡ ∓p`.  The fibre symbol `g₀` of the inverse at `0` is the inverse of that
of `A_a(q)(0)` off its singular points; for the families regularised on the coset `ℤψ_q` it is
given by `isTorusSymbolAlong_blochFibre_extend_ringInverse_add_realBlochProj`. -/
theorem HasVertexSymbolsAlong.inverse
    (hρ : ∀ a, (e a).IsComplexification (ρ a) (translation ℂ V' (Site (K a)) (Y a)))
    (hσ : ∀ a, (e' a).IsComplexification (σ a) (translation ℂ W' (Site (K a)) (Y' a)))
    {A : ∀ a, Site (K a) → (Fin 4 × Site (K a) → E) → V a →L[ℝ] W a}
    (hA : ∀ (a : α) q,
      (translation ℝ E (Site (K a)) (Fin 4 × Site (K a))).IsCovariantNear (ρ a) (σ a) (A a q) 0)
    (hA₂ : ∀ a q, ContDiffAt ℝ 2 (A a q) 0) (hA₀ : ∀ a q, (A a q 0).IsInvertible)
    (hg₀ : IsTorusSymbolAlong l K {0} (fun a q' q ↦ blochFibre (c' a) (c a) (planeWave q')
      ((e' a).extendHom (e a) ((A a q 0).inverse : W a →ₗ[ℝ] V a))) fun p' _ ↦ g₀ p')
    (hv : HasVertexSymbolsAlong l c c' e e' A s₁ s₁' s₂) :
    HasVertexSymbolsAlong l c' c e' e (fun a q b ↦ (A a q b).inverse)
      (fun p' p ν X ↦ -(g₀ (p' + p) ∘ₗ s₁ p' p ν X ∘ₗ g₀ p'))
      (fun p' p μ X ↦ -(g₀ (p' - p) ∘ₗ s₁' p' p μ X ∘ₗ g₀ p'))
      (fun p' p μ ν X ↦
        g₀ p' ∘ₗ s₁' (p' + p) p μ X ∘ₗ g₀ (p' + p) ∘ₗ s₁ p' p ν X ∘ₗ g₀ p' +
          g₀ p' ∘ₗ s₁ (p' - p) p ν X ∘ₗ g₀ (p' - p) ∘ₗ s₁' p' p μ X ∘ₗ g₀ p' -
          g₀ p' ∘ₗ s₂ p' p μ ν X ∘ₗ g₀ p') := by
  have := IsModuleTopology.isTopologicalAddGroup ℂ ((D' → W') →ₗ[ℂ] (D → V'))
  obtain ⟨hs₁, hs₁', hs₂⟩ := hv
  -- the inverse at `0` commutes with the translations, and the vertices shift the
  -- quasi-momenta by the characters of their coefficients
  have hB₀ (a : α) (q : Site (K a)) :=
    isTwistedIntertwiningMap_extendHom_zero (hσ a) (hρ a) (hA a q).inverse q
  have hA₁ (a : α) (q : Site (K a)) :=
    isTwistedIntertwiningMap_complexVertex_planeWaveField (hρ a) (hσ a) (hA a q) q
  have hA₁' (a : α) (q : Site (K a)) :=
    isTwistedIntertwiningMap_complexVertex_star_planeWaveField (hρ a) (hσ a) (hA a q) q
  have hA₂' (a : α) (q : Site (K a)) :=
    isTwistedIntertwiningMap_complexVertex₂_star_planeWaveField (hρ a) (hσ a) (hA a q) q
  -- each term of the expansion is a composite of fibres at shifted quasi-momenta
  -- `ã⁻¹ Ã₁[w] ã⁻¹` at the plane waves and at the conjugate plane waves
  have h₁ (ν : Fin 4) (X : E) := IsTorusSymbolAlong.blochFibre_comp (c' := c) 0 hB₀ hg₀
    (IsTorusSymbolAlong.blochFibre_comp (c' := c') 1 (hA₁ · · ν X) (hs₁ ν X) hg₀)
  have h₁' (μ : Fin 4) (X : E) := IsTorusSymbolAlong.blochFibre_comp (c' := c) 0 hB₀ hg₀
    (IsTorusSymbolAlong.blochFibre_comp (c' := c') (-1) (hA₁' · · μ X) (hs₁' μ X) hg₀)
  refine ⟨fun ν X ↦ ?_, fun μ X ↦ ?_, fun μ ν X ↦ ?_⟩
  · refine ((h₁ ν X).neg.mono (S' := {0, 1}) (by decide)).congr (fun a q' q ↦ ?_) fun p' p ↦ ?_
    · rw [complexVertex_inverse (e a) (e' a) ((hA₂ a q).differentiableAt (by simp)) (hA₀ a q),
        blochFibre_neg]
      rfl
    · simp only [zero_smul, add_zero, one_smul]
      rfl
  · refine ((h₁' μ X).neg.mono (S' := {-1, 0}) (by decide)).congr (fun a q' q ↦ ?_)
      fun p' p ↦ ?_
    · rw [complexVertex_inverse (e a) (e' a) ((hA₂ a q).differentiableAt (by simp)) (hA₀ a q),
        blochFibre_neg]
      rfl
    · simp only [zero_smul, add_zero, neg_one_smul, sub_eq_add_neg]
      rfl
  · have h₂ := IsTorusSymbolAlong.blochFibre_comp (c' := c) 0 hB₀ hg₀
      (IsTorusSymbolAlong.blochFibre_comp (c' := c') 1 (hA₁ · · ν X) (hs₁ ν X) (h₁' μ X))
    have h₃ := IsTorusSymbolAlong.blochFibre_comp (c' := c) 0 hB₀ hg₀
      (IsTorusSymbolAlong.blochFibre_comp (c' := c') (-1) (hA₁' · · μ X) (hs₁' μ X) (h₁ ν X))
    have h₄ := IsTorusSymbolAlong.blochFibre_comp (c' := c) 0 hB₀ hg₀
      (IsTorusSymbolAlong.blochFibre_comp (c' := c') 0 (hA₂' · · μ ν X) (hs₂ μ ν X) hg₀)
    refine (((h₂.mono (S' := {-1, 0, 1}) (by decide)).add
      (h₃.mono (S' := {-1, 0, 1}) (by decide))).sub
      (h₄.mono (S' := {-1, 0, 1}) (by decide))).congr (fun a q' q ↦ ?_) fun p' p ↦ ?_
    · rw [complexVertex₂_inverse (e a) (e' a) (hA₂ a q) (hA₀ a q), blochFibre_sub,
        blochFibre_add]
      rfl
    · simp only [zero_smul, add_zero, one_smul, neg_one_smul, sub_eq_add_neg,
        add_neg_cancel_right, neg_add_cancel_right]
      rfl

end HasVertexSymbols

end CoreLean.WilsonLoop
