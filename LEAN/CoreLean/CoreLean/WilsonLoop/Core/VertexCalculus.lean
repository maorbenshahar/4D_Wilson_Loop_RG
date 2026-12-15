import CoreLean.WilsonLoop.Core.OneLoopSymbol
import CoreLean.WilsonLoop.ForMathlib.Analysis.Calculus.FDeriv.SecondComp
import CoreLean.WilsonLoop.ForMathlib.Topology.Algebra.Module.ModuleTopology

/-!
# The calculus of the vertices of families of maps

Supplement `S-eq:vertex-symbols` and `S-sec:symbols`, "Symbols": the vertices `V¹`, `V²` of the
operators of the cosets are the first and second derivatives along `b ↦ e^{ib}` of products of
local operators, such as `D_Uᵀ D_U`.  This file computes the vertices of a composite
`b ↦ Γ(b) F(b)` of two families of maps from those of the factors, by the Leibniz rule, and the
symbols of its vertices from the symbols of those of the factors and of the factors at `b = 0`.

At the complex fields, the vertex of first order of the composite is
`(ΓF)~₁[w] = Γ̃₁[w] F̃(0) + Γ̃(0) F̃₁[w]` (`complexVertex_comp`), and that of second order is
`(ΓF)~₂[w, w'] = Γ̃₂[w, w'] F̃(0) + Γ̃₁[w] F̃₁[w'] + Γ̃₁[w'] F̃₁[w] + Γ̃(0) F̃₂[w, w']`
(`complexVertex₂_comp`, from the Leibniz rule `fderiv_fderiv_clm_comp_apply`).  A constant added
to a family does not change its vertices (`complexVertex_add_const`).

When the families are covariant under the translations, the vertex at a plane wave of `ψ` moves
the quasi-momenta by `ψ` (`isTwistedIntertwiningMap_complexVertex`), so the fibre of a product of
vertices is a product of fibres at shifted quasi-momenta
(`Representation.IsTwistedIntertwiningMap.blochFibre_comp`), and the symbols of the products are
products of symbols at shifted momenta (`IsTorusSymbolOf.blochFibre_comp`).  Together:

* `HasVertexSymbols.comp`: if the vertices of `F` and `Γ` have symbols (`HasVertexSymbols`) and the
  fibres of `F̃(0)`, `Γ̃(0)` have the symbols `f₀(p')`, `g₀(p')`, then the vertices of `ΓF` have the
  symbols `t₁(p', p) f₀(p') + g₀(p' + p) s₁(p', p)`, and so on, with the internal lines of the
  composite at the shifted momenta;
* `HasVertexSymbols.add_const`: a constant added to the family keeps the symbols.

## Main statements

* `complexVertex_comp`, `complexVertex₂_comp`: the Leibniz rules for the vertices.
* `complexVertex_add_const`, `complexVertex₂_add_const`: constants have no vertices.
* `isTwistedIntertwiningMap_complexVertex`, `isTwistedIntertwiningMap_complexVertex₂`: the vertices
  of a covariant family at plane waves shift the quasi-momenta.
* `HasFibreSymbol.isTorusSymbolOf`: a periodic fibre symbol is a symbol on the labels of the tori.
* `IsTorusSymbolOf.blochFibre_comp`: the symbol of the fibres of a composite.
* `isTwistedIntertwiningMap_complexVertex_planeWaveField`,
  `isTwistedIntertwiningMap_complexVertex_star_planeWaveField`,
  `isTwistedIntertwiningMap_complexVertex₂_star_planeWaveField`,
  `isTwistedIntertwiningMap_extendHom_zero`: the shifts of the vertices at the plane waves.
* `IsTorusSymbolOf.blochFibre_extendHom_comp_zero`: the symbol of a composite at `0`.
* `HasVertexSymbols.comp`, `HasVertexSymbols.add_const`.

## References

* Supplement `S-eq:vertex-symbols`, `S-sec:symbols` ("Symbols"), `S-prop:bare-polarisation`.
-/

open Filter Finset Function Representation
open scoped Topology Real

noncomputable section

namespace CoreLean.WilsonLoop

attribute [local instance] AddAction.prodSnd

/-! ### The Leibniz rules for the vertices -/

section Leibniz

variable {β E V W U V₁ W₁ U₁ : Type*} [Fintype β] [DecidableEq β] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W] [NormedAddCommGroup U] [NormedSpace ℝ U] [AddCommGroup V₁] [Module ℂ V₁]
  [AddCommGroup W₁] [Module ℂ W₁] [AddCommGroup U₁] [Module ℂ U₁]
  (e : RealForm V V₁) (e' : RealForm W W₁) (e'' : RealForm U U₁)
  {F : (β → E) → V →L[ℝ] W} {Γ : (β → E) → W →L[ℝ] U}

/-- **The Leibniz rule for the vertices of first order** (Supplement `S-eq:vertex-symbols`): the
vertex of the composite `b ↦ Γ(b) F(b)` at the complex field `w ⊗ X` is
`Γ̃₁[w] F̃(0) + Γ̃(0) F̃₁[w]`. -/
theorem complexVertex_comp (hΓ : DifferentiableAt ℝ Γ 0) (hF : DifferentiableAt ℝ F 0) (X : E)
    (w : β → ℂ) :
    complexVertex e e'' (fun b ↦ (Γ b).comp (F b)) X w =
      complexVertex e' e'' Γ X w ∘ₗ e.extendHom e' (F 0 : V →ₗ[ℝ] W) +
        e'.extendHom e'' (Γ 0 : W →ₗ[ℝ] U) ∘ₗ complexVertex e e' F X w := by
  simp only [complexVertex_apply, fderiv_clm_comp hΓ hF, add_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.compL_apply,
    ContinuousLinearMap.flip_apply, ContinuousLinearMap.toLinearMap_add,
    ContinuousLinearMap.toLinearMap_comp, map_add, RealForm.extendHom_comp _ e']
  ext v
  simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sum_apply,
    LinearMap.smul_apply, map_sum, map_smul, smul_add, sum_add_distrib]
  exact add_comm _ _

/-- **The Leibniz rule for the vertices of second order** (Supplement `S-eq:vertex-symbols`): the
vertex of the composite `b ↦ Γ(b) F(b)` at the complex fields `w ⊗ X`, `w' ⊗ X` is
`Γ̃₂[w, w'] F̃(0) + Γ̃₁[w] F̃₁[w'] + Γ̃₁[w'] F̃₁[w] + Γ̃(0) F̃₂[w, w']`. -/
theorem complexVertex₂_comp (hΓ : ContDiffAt ℝ 2 Γ 0) (hF : ContDiffAt ℝ 2 F 0) (X : E)
    (w w' : β → ℂ) :
    complexVertex₂ e e'' (fun b ↦ (Γ b).comp (F b)) X w w' =
      complexVertex₂ e' e'' Γ X w w' ∘ₗ e.extendHom e' (F 0 : V →ₗ[ℝ] W) +
        complexVertex e' e'' Γ X w ∘ₗ complexVertex e e' F X w' +
        complexVertex e' e'' Γ X w' ∘ₗ complexVertex e e' F X w +
        e'.extendHom e'' (Γ 0 : W →ₗ[ℝ] U) ∘ₗ complexVertex₂ e e' F X w w' := by
  simp only [complexVertex₂_apply, complexVertex_apply, fderiv_fderiv_clm_comp_apply hΓ hF,
    ContinuousLinearMap.toLinearMap_add, ContinuousLinearMap.toLinearMap_comp, map_add,
    RealForm.extendHom_comp _ e']
  ext v
  simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sum_apply,
    LinearMap.smul_apply, map_sum, map_smul, smul_add, sum_add_distrib, smul_sum, smul_smul]
  congr 2
  · congr 1
    rw [sum_comm]
    exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by rw [mul_comm]

/-- **A constant has no vertex of first order**: `b ↦ F(b) + C` has the vertices of `F`. -/
@[simp]
theorem complexVertex_add_const (C : V →L[ℝ] W) (X : E) (w : β → ℂ) :
    complexVertex e e' (fun b ↦ F b + C) X w = complexVertex e e' F X w := by
  simp only [complexVertex, fderiv_add_const]

/-- **A constant has no vertex of second order**: `b ↦ F(b) + C` has the vertices of `F`. -/
@[simp]
theorem complexVertex₂_add_const (C : V →L[ℝ] W) (X : E) (w w' : β → ℂ) :
    complexVertex₂ e e' (fun b ↦ F b + C) X w w' = complexVertex₂ e e' F X w w' := by
  have : fderiv ℝ (fun b ↦ F b + C) = fderiv ℝ F := funext fun _ ↦ fderiv_add_const C
  simp only [complexVertex₂, this]

end Leibniz

/-! ### The vertices of covariant families shift the quasi-momenta -/

section Twisted

variable {H β E V W V₁ W₁ : Type*} [AddCommGroup H] [AddAction H β] [Fintype β] [DecidableEq β]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup V]
  [NormedSpace ℝ V] [FiniteDimensional ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
  [FiniteDimensional ℝ W] [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup W₁] [Module ℂ W₁]
  {ρ : Representation ℝ (Multiplicative H) V} {σ : Representation ℝ (Multiplicative H) W}
  {ρ₁ : Representation ℂ (Multiplicative H) V₁} {σ₁ : Representation ℂ (Multiplicative H) W₁}
  {e : RealForm V V₁} {e' : RealForm W W₁} {A : (β → E) → V →L[ℝ] W}

omit [DecidableEq β] [FiniteDimensional ℝ E] [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] in
/-- **The extension of a covariant family at `0` commutes with the translations**: if
`A(τ_g x) = σ(g) A(x) ρ(g)⁻¹` near `0`, the complex extension of `A(0)` intertwines the
complexifications. -/
theorem isIntertwiningMap_extendHom_of_covariant (he : e.IsComplexification ρ ρ₁)
    (he' : e'.IsComplexification σ σ₁)
    (hA : (translation ℝ E H β).IsCovariantNear ρ σ A 0) :
    ρ₁.IsIntertwiningMap σ₁ (e.extendHom e' (A 0 : V →ₗ[ℝ] W)) := by
  refine he.isIntertwiningMap_extendHom he' ?_
  rw [← isTwistedIntertwiningMap_zero_iff, ← mem_isotypic_linHom_iff]
  intro h
  simpa only [map_zero, AddChar.zero_apply, one_smul] using ((hA _).self_of_nhds).symm

/-- **The vertex of first order of a covariant family at a plane wave of `ψ` shifts the
quasi-momenta by `ψ`**: if `A(τ_g x) = σ(g) A(x) ρ(g)⁻¹` near `0` and `w` is in the isotypic
component of `ψ`, then `Ã₁[w ⊗ X]` is `ψ`-twisted for the complexifications. -/
theorem isTwistedIntertwiningMap_complexVertex (he : e.IsComplexification ρ ρ₁)
    (he' : e'.IsComplexification σ σ₁)
    (hA : (translation ℝ E H β).IsCovariantNear ρ σ A 0)
    (X : E) {ψ : AddChar H ℂ} {w : β → ℂ} (hw : w ∈ (translation ℂ ℂ H β).isotypic ψ) :
    ρ₁.IsTwistedIntertwiningMap σ₁ ψ (complexVertex e e' A X w) := by
  refine mem_isotypic_linHom_iff.1 (LinearMap.extendSingle_mem_isotypic (fun g x ↦ ?_) X hw)
  simp only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe, ContinuousLinearMap.coeLM_apply]
  have h := Representation.fderiv_apply_of_covariant (hA g) x
  rw [map_zero] at h
  rw [h, he.extendHom_linHom_apply he']

/-- **The vertex of second order of a covariant family at plane waves of `ψ` and `ψ'` shifts the
quasi-momenta by `ψ + ψ'`**. -/
theorem isTwistedIntertwiningMap_complexVertex₂ (he : e.IsComplexification ρ ρ₁)
    (he' : e'.IsComplexification σ σ₁)
    (hA : (translation ℝ E H β).IsCovariantNear ρ σ A 0)
    (X : E) {ψ ψ' : AddChar H ℂ} {w w' : β → ℂ} (hw : w ∈ (translation ℂ ℂ H β).isotypic ψ)
    (hw' : w' ∈ (translation ℂ ℂ H β).isotypic ψ') :
    ρ₁.IsTwistedIntertwiningMap σ₁ (ψ + ψ') (complexVertex₂ e e' A X w w') := by
  refine mem_isotypic_linHom_iff.1
    (LinearMap.extendSingle₂_mem_isotypic (fun g x y ↦ ?_) X hw hw')
  simp only [LinearMap.compr₂_apply, LinearMap.comp_apply, ContinuousLinearMap.coeLM_apply,
    ContinuousLinearMap.toLinearMap₁₂_apply, ContinuousLinearMap.coeLMₛₗ_apply]
  have h := Representation.fderiv_fderiv_apply_of_covariant (hA g) x y
  rw [map_zero] at h
  exact (congrArg (e.extendHom e') h).trans (he.extendHom_linHom_apply he' g _)

end Twisted

/-! ### The symbols of composites -/

section Symbols

/-- The plane wave of a multiple of a label is the multiple of the plane wave. -/
theorem planeWave_zsmul {d N : ℕ} [NeZero N] (k : ℤ) (q : Fin d → ZMod N) :
    planeWave (k • q) = k • planeWave q :=
  map_zsmul planeWaveAddEquiv k q

variable {D D' D'' V' W' U' : Type*} [AddCommGroup V'] [Module ℂ V'] [AddCommGroup W']
  [Module ℂ W'] [AddCommGroup U'] [Module ℂ U'] [FiniteDimensional ℂ W'] [FiniteDimensional ℂ U']
  [Finite D'] [Finite D'']
  [TopologicalSpace ((D → V') →ₗ[ℂ] (D' → W'))] [IsModuleTopology ℂ ((D → V') →ₗ[ℂ] (D' → W'))]
  [TopologicalSpace ((D' → W') →ₗ[ℂ] (D'' → U'))]
  [IsModuleTopology ℂ ((D' → W') →ₗ[ℂ] (D'' → U'))]
  [TopologicalSpace ((D → V') →ₗ[ℂ] (D'' → U'))] [IsModuleTopology ℂ ((D → V') →ₗ[ℂ] (D'' → U'))]
  {Y Y' Y'' : ℕ+ → Type*} [∀ K : ℕ+, AddAction (Site K) (Y K)]
  [∀ K : ℕ+, AddAction (Site K) (Y' K)] [∀ K : ℕ+, AddAction (Site K) (Y'' K)]
  {c : ∀ K : ℕ+, AddAction.FundamentalChart (Site K) D (Y K)}
  {c' : ∀ K : ℕ+, AddAction.FundamentalChart (Site K) D' (Y' K)}
  {c'' : ∀ K : ℕ+, AddAction.FundamentalChart (Site K) D'' (Y'' K)}

omit [FiniteDimensional ℂ W'] [Finite D'] [IsModuleTopology ℂ ((D → V') →ₗ[ℂ] (D' → W'))] in
/-- **A fibre symbol is a symbol on the labels of the tori**: if the fibres of the operators `T_K`
at the plane waves are `s` at the momenta of the labels (`HasFibreSymbol`), with `s` periodic and
continuous off `p ≡ 0`, then `s(p')` is the symbol of their fibres at the plane waves of `q'`,
regular off `p' ≡ 0`.  These are the factors at `b = 0` of the families, which commute with the
translations. -/
theorem HasFibreSymbol.isTorusSymbolOf {T : ∀ K : ℕ+, (Y K → V') →ₗ[ℂ] (Y' K → W')}
    {s : EuclideanSpace ℝ (Fin 4) → (D → V') →ₗ[ℂ] (D' → W')} (h : HasFibreSymbol atTop c c' T s)
    (hper : ∀ ℓ ∈ EuclideanSpace.cubicLattice (Fin 4) π, ∀ p, s (p + ℓ) = s p)
    (hcont : ContinuousOn s {p | 0 < momentumDist p}) :
    IsTorusSymbolOf {0} (fun K q' _ ↦ blochFibre (c K) (c' K) (planeWave q') (T K))
      fun p' _ ↦ s p' := by
  refine ⟨fun ℓ hℓ p' _ ↦ hper ℓ hℓ p', fun _ _ _ _ ↦ rfl,
    hcont.comp continuous_fst.continuousOn fun x hx ↦ by simpa using hx.2 0 (by simp), ?_⟩
  filter_upwards [h] with K hK q _ q' _
  exact (hK q').symm

/-- **The symbol of the fibres of a composite** (Supplement `S-sec:symbols`, "Symbols": the
internal lines are at the shifted quasi-momenta).  If the maps `T_K(q)` shift the quasi-momenta
by `k ψ_q` and the fibres of `T` and `T'` at the plane waves have the symbols `M`, `M'`, then the
fibres of `T' T` have the symbol `M'(p' + k p, p) M(p', p)`, regular off the singular points of
`M` and the shifted singular points of `M'`. -/
theorem IsTorusSymbolOf.blochFibre_comp {S S' : Finset ℤ} (k : ℤ)
    {T : ∀ K : ℕ+, Site K → (Y K → V') →ₗ[ℂ] (Y' K → W')}
    {T' : ∀ K : ℕ+, Site K → (Y' K → W') →ₗ[ℂ] (Y'' K → U')}
    (hT : ∀ (K : ℕ+) (q : Site K), (translation ℂ V' (Site K) (Y K)).IsTwistedIntertwiningMap
      (translation ℂ W' (Site K) (Y' K)) (planeWave (k • q)) (T K q))
    {M : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) → (D → V') →ₗ[ℂ] (D' → W')}
    {M' : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) → (D' → W') →ₗ[ℂ] (D'' → U')}
    (h : IsTorusSymbolOf S (fun K q' q ↦ blochFibre (c K) (c' K) (planeWave q') (T K q)) M)
    (h' : IsTorusSymbolOf S' (fun K q' q ↦ blochFibre (c' K) (c'' K) (planeWave q') (T' K q))
      M') :
    IsTorusSymbolOf (S ∪ S'.image (· + k))
      (fun K q' q ↦ blochFibre (c K) (c'' K) (planeWave q') (T' K q ∘ₗ T K q))
      fun p' p ↦ M' (p' + k • p) p ∘ₗ M p' p :=
  (h.map₂_shift h' k LinearMap.continuous_uncurry_comp).congr (fun K q' q ↦ by
    rw [(hT K q).blochFibre_comp (c' := c' K), planeWave_add, add_comm]) fun _ _ ↦ rfl

end Symbols

/-! ### The vertices at the plane waves shift the quasi-momenta

The forms `ψ_{k q}` of the shifts are those of `IsTorusSymbolOf.blochFibre_comp`. -/

section PlaneWave

variable {K : ℕ} [NeZero K] {E V W V' W' Y Y' : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [AddCommGroup V'] [Module ℂ V'] [AddCommGroup W'] [Module ℂ W'] [AddAction (Site K) Y]
  [AddAction (Site K) Y'] {ρ : Representation ℝ (Multiplicative (Site K)) V}
  {σ : Representation ℝ (Multiplicative (Site K)) W} {e : RealForm V (Y → V')}
  {e' : RealForm W (Y' → W')} {A : (Fin 4 × Site K → E) → V →L[ℝ] W}

/-- **The vertex of first order at the plane wave of `q` shifts the quasi-momenta by `ψ_q`**
(`isTwistedIntertwiningMap_complexVertex`). -/
theorem isTwistedIntertwiningMap_complexVertex_planeWaveField
    (he : e.IsComplexification ρ (translation ℂ V' (Site K) Y))
    (he' : e'.IsComplexification σ (translation ℂ W' (Site K) Y'))
    (hA : (translation ℝ E (Site K) (Fin 4 × Site K)).IsCovariantNear ρ σ A 0) (q : Site K)
    (ν : Fin 4) (X : E) :
    (translation ℂ V' (Site K) Y).IsTwistedIntertwiningMap (translation ℂ W' (Site K) Y')
      (planeWave ((1 : ℤ) • q)) (complexVertex e e' A X (planeWaveField q (Pi.single ν 1))) := by
  rw [one_zsmul]
  exact isTwistedIntertwiningMap_complexVertex he he' hA X (planeWaveField_mem_isotypic q _)

/-- **The vertex of first order at the conjugate plane wave of `q` shifts the quasi-momenta by
`-ψ_q`** (`isTwistedIntertwiningMap_complexVertex`). -/
theorem isTwistedIntertwiningMap_complexVertex_star_planeWaveField
    (he : e.IsComplexification ρ (translation ℂ V' (Site K) Y))
    (he' : e'.IsComplexification σ (translation ℂ W' (Site K) Y'))
    (hA : (translation ℝ E (Site K) (Fin 4 × Site K)).IsCovariantNear ρ σ A 0) (q : Site K)
    (μ : Fin 4) (X : E) :
    (translation ℂ V' (Site K) Y).IsTwistedIntertwiningMap (translation ℂ W' (Site K) Y')
      (planeWave ((-1 : ℤ) • q))
      (complexVertex e e' A X (star (planeWaveField q (Pi.single μ 1)))) := by
  rw [planeWave_zsmul, neg_one_zsmul]
  exact isTwistedIntertwiningMap_complexVertex he he' hA X (star_planeWaveField_mem_isotypic q _)

/-- **The vertex of second order at the conjugate plane wave and the plane wave of `q` keeps the
quasi-momenta** (`isTwistedIntertwiningMap_complexVertex₂`). -/
theorem isTwistedIntertwiningMap_complexVertex₂_star_planeWaveField
    (he : e.IsComplexification ρ (translation ℂ V' (Site K) Y))
    (he' : e'.IsComplexification σ (translation ℂ W' (Site K) Y'))
    (hA : (translation ℝ E (Site K) (Fin 4 × Site K)).IsCovariantNear ρ σ A 0) (q : Site K)
    (μ ν : Fin 4) (X : E) :
    (translation ℂ V' (Site K) Y).IsTwistedIntertwiningMap (translation ℂ W' (Site K) Y')
      (planeWave ((0 : ℤ) • q)) (complexVertex₂ e e' A X
        (star (planeWaveField q (Pi.single μ 1))) (planeWaveField q (Pi.single ν 1))) := by
  rw [planeWave_zsmul, zero_zsmul]
  simpa only [neg_add_cancel] using isTwistedIntertwiningMap_complexVertex₂ he he' hA X
    (star_planeWaveField_mem_isotypic q _) (planeWaveField_mem_isotypic q _)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] in
/-- **The extension of a covariant family at `0` keeps the quasi-momenta**
(`isIntertwiningMap_extendHom_of_covariant`). -/
theorem isTwistedIntertwiningMap_extendHom_zero
    (he : e.IsComplexification ρ (translation ℂ V' (Site K) Y))
    (he' : e'.IsComplexification σ (translation ℂ W' (Site K) Y'))
    (hA : (translation ℝ E (Site K) (Fin 4 × Site K)).IsCovariantNear ρ σ A 0) (q : Site K) :
    (translation ℂ V' (Site K) Y).IsTwistedIntertwiningMap (translation ℂ W' (Site K) Y')
      (planeWave ((0 : ℤ) • q)) (e.extendHom e' (A 0 : V →ₗ[ℝ] W)) := by
  rw [planeWave_zsmul, zero_zsmul]
  exact (isIntertwiningMap_extendHom_of_covariant he he' hA).isTwistedIntertwiningMap

end PlaneWave

/-! ### The symbols of the vertices of composites -/

section HasVertexSymbols

variable {D D' D'' E V' W' U' : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  [AddCommGroup V'] [Module ℂ V'] [AddCommGroup W'] [Module ℂ W'] [AddCommGroup U'] [Module ℂ U']
  [FiniteDimensional ℂ W'] [FiniteDimensional ℂ U'] [Finite D'] [Finite D'']
  [TopologicalSpace ((D → V') →ₗ[ℂ] (D' → W'))] [IsModuleTopology ℂ ((D → V') →ₗ[ℂ] (D' → W'))]
  [TopologicalSpace ((D' → W') →ₗ[ℂ] (D'' → U'))]
  [IsModuleTopology ℂ ((D' → W') →ₗ[ℂ] (D'' → U'))]
  [TopologicalSpace ((D → V') →ₗ[ℂ] (D'' → U'))] [IsModuleTopology ℂ ((D → V') →ₗ[ℂ] (D'' → U'))]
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

omit [FiniteDimensional ℝ E] [FiniteDimensional ℂ W'] [Finite D']
  [IsModuleTopology ℂ ((D → V') →ₗ[ℂ] (D' → W'))] [∀ K, FiniteDimensional ℝ (V K)]
  [∀ K, FiniteDimensional ℝ (W K)] in
/-- **A constant added to a family keeps the symbols of its vertices.** -/
theorem HasVertexSymbols.add_const
    {A : ∀ K : ℕ+, Site K → (Fin 4 × Site K → E) → V K →L[ℝ] W K}
    {s₁ s₁' : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) → Fin 4 → E →
      (D → V') →ₗ[ℂ] (D' → W')}
    {s₂ : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) → Fin 4 → Fin 4 → E →
      (D → V') →ₗ[ℂ] (D' → W')}
    (h : HasVertexSymbols c c' e e' A s₁ s₁' s₂) (C : ∀ K : ℕ+, Site K → V K →L[ℝ] W K) :
    HasVertexSymbols c c' e e' (fun K q b ↦ A K q b + C K q) s₁ s₁' s₂ where
  vertex ν X := by simpa only [complexVertex_add_const] using h.vertex ν X
  vertex' μ X := by simpa only [complexVertex_add_const] using h.vertex' μ X
  vertex₂ μ ν X := by simpa only [complexVertex₂_add_const] using h.vertex₂ μ ν X

omit [FiniteDimensional ℝ E] [∀ K, FiniteDimensional ℝ (V K)] [∀ K, FiniteDimensional ℝ (W K)] in
/-- **The symbol of a composite at `0`**: if `F_K(q)` is covariant near `0` and the extensions of
`F_K(q)(0)` and `Γ_K(q)(0)` have the fibre symbols `f₀(p')` and `g₀(p')`, then that of
`Γ_K(q)(0) F_K(q)(0)` has the fibre symbol `g₀(p') f₀(p')` (`IsTorusSymbolOf.blochFibre_comp`). -/
theorem IsTorusSymbolOf.blochFibre_extendHom_comp_zero
    {ρ : ∀ K : ℕ+, Representation ℝ (Multiplicative (Site K)) (V K)}
    {σ : ∀ K : ℕ+, Representation ℝ (Multiplicative (Site K)) (W K)}
    (hρ : ∀ K, (e K).IsComplexification (ρ K) (translation ℂ V' (Site K) (Y K)))
    (hσ : ∀ K, (e' K).IsComplexification (σ K) (translation ℂ W' (Site K) (Y' K)))
    {F : ∀ K : ℕ+, Site K → (Fin 4 × Site K → E) → V K →L[ℝ] W K}
    {Γ : ∀ K : ℕ+, Site K → (Fin 4 × Site K → E) → W K →L[ℝ] U K}
    (hF : ∀ (K : ℕ+) q,
      (translation ℝ E (Site K) (Fin 4 × Site K)).IsCovariantNear (ρ K) (σ K) (F K q) 0)
    {f₀ : EuclideanSpace ℝ (Fin 4) → (D → V') →ₗ[ℂ] (D' → W')}
    {g₀ : EuclideanSpace ℝ (Fin 4) → (D' → W') →ₗ[ℂ] (D'' → U')}
    (hf₀ : IsTorusSymbolOf {0} (fun K q' q ↦ blochFibre (c K) (c' K) (planeWave q')
      ((e K).extendHom (e' K) (F K q 0 : V K →ₗ[ℝ] W K))) fun p' _ ↦ f₀ p')
    (hg₀ : IsTorusSymbolOf {0} (fun K q' q ↦ blochFibre (c' K) (c'' K) (planeWave q')
      ((e' K).extendHom (e'' K) (Γ K q 0 : W K →ₗ[ℝ] U K))) fun p' _ ↦ g₀ p') :
    IsTorusSymbolOf {0} (fun K q' q ↦ blochFibre (c K) (c'' K) (planeWave q')
      ((e K).extendHom (e'' K) ((Γ K q 0).comp (F K q 0) : V K →ₗ[ℝ] U K)))
      fun p' _ ↦ g₀ p' ∘ₗ f₀ p' :=
  ((blochFibre_comp 0 (fun K q ↦ isTwistedIntertwiningMap_extendHom_zero (hρ K) (hσ K) (hF K q) q)
    hf₀ hg₀).mono (S' := {0}) (by decide)).congr
    (fun K _ _ ↦ by rw [ContinuousLinearMap.toLinearMap_comp, RealForm.extendHom_comp _ (e' K)])
    fun _ _ ↦ by rw [zero_smul, add_zero]

/-- **The symbols of the vertices of a composite** (Supplement `S-eq:vertex-symbols`,
`S-sec:symbols`): let `F_K(q)` and `Γ_K(q)` be families of maps, twice differentiable at `0`,
whose vertices have the symbols `s` and `t` (`HasVertexSymbols`) and whose values at `0` have the
fibre symbols `f₀(p')` and `g₀(p')`, the first family covariant near `0` under the translations
(so that its vertices shift the quasi-momenta by the characters of their fields).  Then
the vertices of `b ↦ Γ(b) F(b)` have the symbols given by the Leibniz rules
(`complexVertex_comp`, `complexVertex₂_comp`) with each factor at its quasi-momentum:
* `t₁(p', p) f₀(p') + g₀(p' + p) s₁(p', p)` at the plane waves;
* `t₁'(p', p) f₀(p') + g₀(p' - p) s₁'(p', p)` at the conjugate plane waves;
* `t₂(p', p) f₀(p') + t₁'(p' + p, p) s₁(p', p) + t₁(p' - p, p) s₁'(p', p) + g₀(p') s₂(p', p)`
  for the vertices of second order. -/
theorem HasVertexSymbols.comp
    {ρ : ∀ K : ℕ+, Representation ℝ (Multiplicative (Site K)) (V K)}
    {σ : ∀ K : ℕ+, Representation ℝ (Multiplicative (Site K)) (W K)}
    (hρ : ∀ K, (e K).IsComplexification (ρ K) (translation ℂ V' (Site K) (Y K)))
    (hσ : ∀ K, (e' K).IsComplexification (σ K) (translation ℂ W' (Site K) (Y' K)))
    {F : ∀ K : ℕ+, Site K → (Fin 4 × Site K → E) → V K →L[ℝ] W K}
    {Γ : ∀ K : ℕ+, Site K → (Fin 4 × Site K → E) → W K →L[ℝ] U K}
    (hF : ∀ (K : ℕ+) q,
      (translation ℝ E (Site K) (Fin 4 × Site K)).IsCovariantNear (ρ K) (σ K) (F K q) 0)
    (hF₂ : ∀ K q, ContDiffAt ℝ 2 (F K q) 0) (hΓ₂ : ∀ K q, ContDiffAt ℝ 2 (Γ K q) 0)
    {f₀ : EuclideanSpace ℝ (Fin 4) → (D → V') →ₗ[ℂ] (D' → W')}
    {g₀ : EuclideanSpace ℝ (Fin 4) → (D' → W') →ₗ[ℂ] (D'' → U')}
    (hf₀ : IsTorusSymbolOf {0} (fun K q' q ↦ blochFibre (c K) (c' K) (planeWave q')
      ((e K).extendHom (e' K) (F K q 0 : V K →ₗ[ℝ] W K))) fun p' _ ↦ f₀ p')
    (hg₀ : IsTorusSymbolOf {0} (fun K q' q ↦ blochFibre (c' K) (c'' K) (planeWave q')
      ((e' K).extendHom (e'' K) (Γ K q 0 : W K →ₗ[ℝ] U K))) fun p' _ ↦ g₀ p')
    {s₁ s₁' : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) → Fin 4 → E →
      (D → V') →ₗ[ℂ] (D' → W')}
    {s₂ : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) → Fin 4 → Fin 4 → E →
      (D → V') →ₗ[ℂ] (D' → W')}
    {t₁ t₁' : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) → Fin 4 → E →
      (D' → W') →ₗ[ℂ] (D'' → U')}
    {t₂ : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) → Fin 4 → Fin 4 → E →
      (D' → W') →ₗ[ℂ] (D'' → U')}
    (hvF : HasVertexSymbols c c' e e' F s₁ s₁' s₂)
    (hvΓ : HasVertexSymbols c' c'' e' e'' Γ t₁ t₁' t₂) :
    HasVertexSymbols c c'' e e'' (fun K q b ↦ (Γ K q b).comp (F K q b))
      (fun p' p ν X ↦ t₁ p' p ν X ∘ₗ f₀ p' + g₀ (p' + p) ∘ₗ s₁ p' p ν X)
      (fun p' p μ X ↦ t₁' p' p μ X ∘ₗ f₀ p' + g₀ (p' - p) ∘ₗ s₁' p' p μ X)
      (fun p' p μ ν X ↦ t₂ p' p μ ν X ∘ₗ f₀ p' + t₁' (p' + p) p μ X ∘ₗ s₁ p' p ν X +
        t₁ (p' - p) p ν X ∘ₗ s₁' p' p μ X + g₀ p' ∘ₗ s₂ p' p μ ν X) := by
  have := IsModuleTopology.toContinuousAdd ℂ ((D → V') →ₗ[ℂ] (D'' → U'))
  obtain ⟨hs₁, hs₁', hs₂⟩ := hvF
  obtain ⟨ht₁, ht₁', ht₂⟩ := hvΓ
  -- the factor at `0` commutes with the translations, and the vertices shift the quasi-momenta
  -- by the characters of their coefficients
  have hF₀' (K : ℕ+) (q : Site K) :=
    isTwistedIntertwiningMap_extendHom_zero (hρ K) (hσ K) (hF K q) q
  have hF₁ (K : ℕ+) (q : Site K) := isTwistedIntertwiningMap_complexVertex_planeWaveField (hρ K)
    (hσ K) (hF K q) q
  have hF₁' (K : ℕ+) (q : Site K) := isTwistedIntertwiningMap_complexVertex_star_planeWaveField
    (hρ K) (hσ K) (hF K q) q
  have hF₂' (K : ℕ+) (q : Site K) := isTwistedIntertwiningMap_complexVertex₂_star_planeWaveField
    (hρ K) (hσ K) (hF K q) q
  -- each term of the Leibniz rules is a composite of fibres at shifted quasi-momenta
  have hcomp := @IsTorusSymbolOf.blochFibre_comp
  refine ⟨fun ν X ↦ ?_, fun μ X ↦ ?_, fun μ ν X ↦ ?_⟩
  · have h₁ := (hcomp (c' := c') 0 hF₀' hf₀ (ht₁ ν X)).mono (S' := {0, 1}) (by decide)
    have h₂ := (hcomp (c' := c') 1 (hF₁ · · ν X) (hs₁ ν X) hg₀).mono (S' := {0, 1}) (by decide)
    refine (h₁.add h₂).congr (fun K q' q ↦ ?_) fun p' p ↦ ?_
    · rw [complexVertex_comp (e K) (e' K) (e'' K) ((hΓ₂ K q).differentiableAt (by simp))
        ((hF₂ K q).differentiableAt (by simp)), blochFibre_add]
    · simp only [zero_smul, add_zero, one_smul]
  · have h₁ := (hcomp (c' := c') 0 hF₀' hf₀ (ht₁' μ X)).mono (S' := {-1, 0}) (by decide)
    have h₂ := (hcomp (c' := c') (-1) (hF₁' · · μ X) (hs₁' μ X) hg₀).mono (S' := {-1, 0})
      (by decide)
    refine (h₁.add h₂).congr (fun K q' q ↦ ?_) fun p' p ↦ ?_
    · rw [complexVertex_comp (e K) (e' K) (e'' K) ((hΓ₂ K q).differentiableAt (by simp))
        ((hF₂ K q).differentiableAt (by simp)), blochFibre_add]
    · simp only [zero_smul, add_zero, neg_one_smul, sub_eq_add_neg]
  · have h₁ := (hcomp (c' := c') 0 hF₀' hf₀ (ht₂ μ ν X)).mono (S' := {-1, 0, 1}) (by decide)
    have h₂ := (hcomp (c' := c') 1 (hF₁ · · ν X) (hs₁ ν X) (ht₁' μ X)).mono
      (S' := {-1, 0, 1}) (by decide)
    have h₃ := (hcomp (c' := c') (-1) (hF₁' · · μ X) (hs₁' μ X) (ht₁ ν X)).mono
      (S' := {-1, 0, 1}) (by decide)
    have h₄ := (hcomp (c' := c') 0 (hF₂' · · μ ν X) (hs₂ μ ν X) hg₀).mono (S' := {-1, 0, 1})
      (by decide)
    refine (((h₁.add h₂).add h₃).add h₄).congr (fun K q' q ↦ ?_) fun p' p ↦ ?_
    · rw [complexVertex₂_comp (e K) (e' K) (e'' K) (hΓ₂ K q) (hF₂ K q), blochFibre_add,
        blochFibre_add, blochFibre_add]
    · simp only [zero_smul, add_zero, one_smul, neg_one_smul, sub_eq_add_neg]

end HasVertexSymbols

end CoreLean.WilsonLoop
