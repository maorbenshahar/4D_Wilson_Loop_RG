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
formulas with each factor at its quasi-momentum (`HasVertexSymbols.inverse`):
* `-g₀(p' + p) s₁(p', p) g₀(p')` at the plane waves;
* `-g₀(p' - p) s₁'(p', p) g₀(p')` at the conjugate plane waves;
* `g₀(p') s₁'(p' + p, p) g₀(p' + p) s₁(p', p) g₀(p') + g₀(p') s₁(p' - p, p) g₀(p' - p) s₁'(p', p)
  g₀(p') - g₀(p') s₂(p', p) g₀(p')` for the vertices of second order.

The inverse `ã⁻¹` is singular where the symbol of `ã` is not invertible; on the tori the families
are regularised on the coset `ℤψ_q` (by `Q₀`, `P₀`, the real Bloch projections
`Representation.realBlochProj`), which vanish on the fibres off `ℤψ_q`, so that `g₀` is the
inverse of the symbol of `ã` off `p' ≡ 0`
(`isTorusSymbolOf_blochFibre_extend_ringInverse_add_realBlochProj`).  The internal lines
`g₀(p' ± p)` of the vertices sit at the singular points `p' ≡ ∓p` that `HasVertexSymbols` allows,
so the singular sets do not grow.

## Main statements

* `complexVertex_inverse`, `complexVertex₂_inverse`: the vertices of the inverses.
* `HasVertexSymbols.inverse`: the symbols of the vertices of the inverses;
  `HasVertexSymbols.ringInverse`: the same for families of operators and `Ring.inverse`.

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
  {Y Y' V W : ℕ+ → Type*} [∀ K : ℕ+, AddAction (Site K) (Y K)]
  [∀ K : ℕ+, AddAction (Site K) (Y' K)]
  [∀ K, NormedAddCommGroup (V K)] [∀ K, NormedSpace ℝ (V K)] [∀ K, FiniteDimensional ℝ (V K)]
  [∀ K, NormedAddCommGroup (W K)] [∀ K, NormedSpace ℝ (W K)] [∀ K, FiniteDimensional ℝ (W K)]
  {c : ∀ K : ℕ+, AddAction.FundamentalChart (Site K) D (Y K)}
  {c' : ∀ K : ℕ+, AddAction.FundamentalChart (Site K) D' (Y' K)}
  {e : ∀ K : ℕ+, RealForm (V K) (Y K → V')} {e' : ∀ K : ℕ+, RealForm (W K) (Y' K → W')}
  {ρ : ∀ K : ℕ+, Representation ℝ (Multiplicative (Site K)) (V K)}
  {σ : ∀ K : ℕ+, Representation ℝ (Multiplicative (Site K)) (W K)}
  {s₁ s₁' : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) → Fin 4 → E →
    (D → V') →ₗ[ℂ] (D' → W')}
  {s₂ : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) → Fin 4 → Fin 4 → E →
    (D → V') →ₗ[ℂ] (D' → W')}
  {g₀ : EuclideanSpace ℝ (Fin 4) → (D' → W') →ₗ[ℂ] (D → V')}

/-- **The symbols of the vertices of the inverses** (Supplement `S-prop:bare-polarisation`,
Step 2; `S-sec:symbols`, "Symbols"): let `A_K(q)` be families of maps, covariant near `0` under
the translations and of class `C²` at `0`, with `A_K(q)(0)` invertible, whose vertices have the
symbols `s` (`HasVertexSymbols`) and whose inverses at `0` have the fibre symbol `g₀(p')`.  Then
the vertices of the inverses `b ↦ A_K(q)(b)⁻¹` have the symbols of the expansion of the inverse
(`complexVertex_inverse`, `complexVertex₂_inverse`) with each factor at its quasi-momentum:
* `-g₀(p' + p) s₁(p', p) g₀(p')` at the plane waves;
* `-g₀(p' - p) s₁'(p', p) g₀(p')` at the conjugate plane waves;
* `g₀(p') s₁'(p' + p, p) g₀(p' + p) s₁(p', p) g₀(p') +
  g₀(p') s₁(p' - p, p) g₀(p' - p) s₁'(p', p) g₀(p') - g₀(p') s₂(p', p) g₀(p')` for the vertices
  of second order.

The singular points stay those allowed by `HasVertexSymbols`: the internal lines at `p' ± p` of
the inverse sit at `p' ≡ ∓p`.  The fibre symbol `g₀` of the inverse at `0` is the inverse of that
of `A_K(q)(0)` off its singular points; for the families regularised on the coset `ℤψ_q` it is
given by `isTorusSymbolOf_blochFibre_extend_ringInverse_add_realBlochProj`. -/
theorem HasVertexSymbols.inverse
    (hρ : ∀ K, (e K).IsComplexification (ρ K) (translation ℂ V' (Site K) (Y K)))
    (hσ : ∀ K, (e' K).IsComplexification (σ K) (translation ℂ W' (Site K) (Y' K)))
    {A : ∀ K : ℕ+, Site K → (Fin 4 × Site K → E) → V K →L[ℝ] W K}
    (hA : ∀ (K : ℕ+) q,
      (translation ℝ E (Site K) (Fin 4 × Site K)).IsCovariantNear (ρ K) (σ K) (A K q) 0)
    (hA₂ : ∀ K q, ContDiffAt ℝ 2 (A K q) 0) (hA₀ : ∀ K q, (A K q 0).IsInvertible)
    (hg₀ : IsTorusSymbolOf {0} (fun K q' q ↦ blochFibre (c' K) (c K) (planeWave q')
      ((e' K).extendHom (e K) ((A K q 0).inverse : W K →ₗ[ℝ] V K))) fun p' _ ↦ g₀ p')
    (hv : HasVertexSymbols c c' e e' A s₁ s₁' s₂) :
    HasVertexSymbols c' c e' e (fun K q b ↦ (A K q b).inverse)
      (fun p' p ν X ↦ -(g₀ (p' + p) ∘ₗ s₁ p' p ν X ∘ₗ g₀ p'))
      (fun p' p μ X ↦ -(g₀ (p' - p) ∘ₗ s₁' p' p μ X ∘ₗ g₀ p'))
      (fun p' p μ ν X ↦
        g₀ p' ∘ₗ s₁' (p' + p) p μ X ∘ₗ g₀ (p' + p) ∘ₗ s₁ p' p ν X ∘ₗ g₀ p' +
          g₀ p' ∘ₗ s₁ (p' - p) p ν X ∘ₗ g₀ (p' - p) ∘ₗ s₁' p' p μ X ∘ₗ g₀ p' -
          g₀ p' ∘ₗ s₂ p' p μ ν X ∘ₗ g₀ p') := by
  -- the operators between the cells of the same space carry their module topologies
  let : TopologicalSpace ((D → V') →ₗ[ℂ] (D → V')) := moduleTopology ℂ _
  have : IsModuleTopology ℂ ((D → V') →ₗ[ℂ] (D → V')) := ⟨rfl⟩
  let : TopologicalSpace ((D' → W') →ₗ[ℂ] (D' → W')) := moduleTopology ℂ _
  have : IsModuleTopology ℂ ((D' → W') →ₗ[ℂ] (D' → W')) := ⟨rfl⟩
  have := IsModuleTopology.isTopologicalAddGroup ℂ ((D' → W') →ₗ[ℂ] (D → V'))
  obtain ⟨hs₁, hs₁', hs₂⟩ := hv
  -- the inverse at `0` commutes with the translations, and the vertices shift the
  -- quasi-momenta by the characters of their coefficients
  have hB₀ (K : ℕ+) (q : Site K) :=
    isTwistedIntertwiningMap_extendHom_zero (hσ K) (hρ K) (hA K q).inverse q
  have hA₁ (K : ℕ+) (q : Site K) :=
    isTwistedIntertwiningMap_complexVertex_planeWaveField (hρ K) (hσ K) (hA K q) q
  have hA₁' (K : ℕ+) (q : Site K) :=
    isTwistedIntertwiningMap_complexVertex_star_planeWaveField (hρ K) (hσ K) (hA K q) q
  have hA₂' (K : ℕ+) (q : Site K) :=
    isTwistedIntertwiningMap_complexVertex₂_star_planeWaveField (hρ K) (hσ K) (hA K q) q
  -- each term of the expansion is a composite of fibres at shifted quasi-momenta
  -- `ã⁻¹ Ã₁[w] ã⁻¹` at the plane waves and at the conjugate plane waves
  have h₁ (ν : Fin 4) (X : E) := IsTorusSymbolOf.blochFibre_comp (c' := c) 0 hB₀ hg₀
    (IsTorusSymbolOf.blochFibre_comp (c' := c') 1 (hA₁ · · ν X) (hs₁ ν X) hg₀)
  have h₁' (μ : Fin 4) (X : E) := IsTorusSymbolOf.blochFibre_comp (c' := c) 0 hB₀ hg₀
    (IsTorusSymbolOf.blochFibre_comp (c' := c') (-1) (hA₁' · · μ X) (hs₁' μ X) hg₀)
  have hfib (K : ℕ+) (q' : Site K) (T : (Y' K → W') →ₗ[ℂ] (Y K → V')) :
      blochFibre (c' K) (c K) (planeWave q') (-T) = -blochFibre (c' K) (c K) (planeWave q') T := by
    simp only [blochFibre, LinearMap.neg_comp, LinearMap.comp_neg]
  have hfib' (K : ℕ+) (q' : Site K) (T T' : (Y' K → W') →ₗ[ℂ] (Y K → V')) :
      blochFibre (c' K) (c K) (planeWave q') (T - T') =
        blochFibre (c' K) (c K) (planeWave q') T - blochFibre (c' K) (c K) (planeWave q') T' := by
    simp only [blochFibre, LinearMap.sub_comp, LinearMap.comp_sub]
  refine ⟨fun ν X ↦ ?_, fun μ X ↦ ?_, fun μ ν X ↦ ?_⟩
  · refine ((h₁ ν X).neg.mono (S' := {0, 1}) (by decide)).congr (fun K q' q ↦ ?_) fun p' p ↦ ?_
    · rw [complexVertex_inverse (e K) (e' K) ((hA₂ K q).differentiableAt (by simp)) (hA₀ K q),
        hfib]
      rfl
    · simp only [zero_smul, add_zero, one_smul]
      rfl
  · refine ((h₁' μ X).neg.mono (S' := {-1, 0}) (by decide)).congr (fun K q' q ↦ ?_)
      fun p' p ↦ ?_
    · rw [complexVertex_inverse (e K) (e' K) ((hA₂ K q).differentiableAt (by simp)) (hA₀ K q),
        hfib]
      rfl
    · simp only [zero_smul, add_zero, neg_one_smul, sub_eq_add_neg]
      rfl
  · have h₂ := IsTorusSymbolOf.blochFibre_comp (c' := c) 0 hB₀ hg₀
      (IsTorusSymbolOf.blochFibre_comp (c' := c') 1 (hA₁ · · ν X) (hs₁ ν X) (h₁' μ X))
    have h₃ := IsTorusSymbolOf.blochFibre_comp (c' := c) 0 hB₀ hg₀
      (IsTorusSymbolOf.blochFibre_comp (c' := c') (-1) (hA₁' · · μ X) (hs₁' μ X) (h₁ ν X))
    have h₄ := IsTorusSymbolOf.blochFibre_comp (c' := c) 0 hB₀ hg₀
      (IsTorusSymbolOf.blochFibre_comp (c' := c') 0 (hA₂' · · μ ν X) (hs₂ μ ν X) hg₀)
    refine (((h₂.mono (S' := {-1, 0, 1}) (by decide)).add
      (h₃.mono (S' := {-1, 0, 1}) (by decide))).sub
      (h₄.mono (S' := {-1, 0, 1}) (by decide))).congr (fun K q' q ↦ ?_) fun p' p ↦ ?_
    · rw [complexVertex₂_inverse (e K) (e' K) (hA₂ K q) (hA₀ K q), hfib',
        blochFibre_add]
      rfl
    · simp only [zero_smul, add_zero, one_smul, neg_one_smul, sub_eq_add_neg,
        add_neg_cancel_right, neg_add_cancel_right]
      rfl

/-- **The symbols of the vertices of the inverses of families of operators**
(`HasVertexSymbols.inverse` for `Ring.inverse`, `ContinuousLinearMap.ringInverse_eq_inverse`):
for families of operators of the real fields, covariant near `0`, of class `C²` at `0` and
invertible at `0`, whose vertices have the symbols `s` and whose inverses at `0` have the fibre
symbol `g₀(p')`, the vertices of `b ↦ A_K(q)(b)⁻¹` have the symbols
`-g₀(p' + p) s₁(p', p) g₀(p')`, `-g₀(p' - p) s₁'(p', p) g₀(p')` and
`g₀(p') s₁'(p' + p, p) g₀(p' + p) s₁(p', p) g₀(p') +
g₀(p') s₁(p' - p, p) g₀(p' - p) s₁'(p', p) g₀(p') - g₀(p') s₂(p', p) g₀(p')`.  The fibre symbols of
the inverses of the regularised families are given by
`isTorusSymbolOf_blochFibre_extend_ringInverse_add_realBlochProj`. -/
theorem HasVertexSymbols.ringInverse [TopologicalSpace ((D → V') →ₗ[ℂ] (D → V'))]
    [IsModuleTopology ℂ ((D → V') →ₗ[ℂ] (D → V'))]
    (hρ : ∀ K, (e K).IsComplexification (ρ K) (translation ℂ V' (Site K) (Y K)))
    {A : ∀ K : ℕ+, Site K → (Fin 4 × Site K → E) → V K →L[ℝ] V K}
    (hA : ∀ (K : ℕ+) q,
      (translation ℝ E (Site K) (Fin 4 × Site K)).IsCovariantNear (ρ K) (ρ K) (A K q) 0)
    (hA₂ : ∀ K q, ContDiffAt ℝ 2 (A K q) 0) (hA₀ : ∀ K q, IsUnit (A K q 0))
    {g₀ : EuclideanSpace ℝ (Fin 4) → (D → V') →ₗ[ℂ] (D → V')}
    (hg₀ : IsTorusSymbolOf {0} (fun K q' q ↦ blochFibre (c K) (c K) (planeWave q')
      ((e K).extend ((Ring.inverse (A K q 0) : V K →L[ℝ] V K) : V K →ₗ[ℝ] V K)))
      fun p' _ ↦ g₀ p')
    {s₁ s₁' : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) → Fin 4 → E →
      (D → V') →ₗ[ℂ] (D → V')}
    {s₂ : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) → Fin 4 → Fin 4 → E →
      (D → V') →ₗ[ℂ] (D → V')}
    (hv : HasVertexSymbols c c e e A s₁ s₁' s₂) :
    HasVertexSymbols c c e e (fun K q b ↦ Ring.inverse (A K q b))
      (fun p' p ν X ↦ -(g₀ (p' + p) ∘ₗ s₁ p' p ν X ∘ₗ g₀ p'))
      (fun p' p μ X ↦ -(g₀ (p' - p) ∘ₗ s₁' p' p μ X ∘ₗ g₀ p'))
      (fun p' p μ ν X ↦
        g₀ p' ∘ₗ s₁' (p' + p) p μ X ∘ₗ g₀ (p' + p) ∘ₗ s₁ p' p ν X ∘ₗ g₀ p' +
          g₀ p' ∘ₗ s₁ (p' - p) p ν X ∘ₗ g₀ (p' - p) ∘ₗ s₁' p' p μ X ∘ₗ g₀ p' -
          g₀ p' ∘ₗ s₂ p' p μ ν X ∘ₗ g₀ p') := by
  simp only [ContinuousLinearMap.ringInverse_eq_inverse, ← RealForm.extendHom_self] at hg₀ ⊢
  exact hv.inverse hρ hρ hA hA₂ (fun K q ↦ (hA₀ K q).isInvertible) hg₀

end HasVertexSymbols

end CoreLean.WilsonLoop
