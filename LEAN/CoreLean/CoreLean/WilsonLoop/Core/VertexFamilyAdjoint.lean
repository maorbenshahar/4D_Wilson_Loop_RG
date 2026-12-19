import CoreLean.WilsonLoop.Core.FibreSymbolAdjoint
import CoreLean.WilsonLoop.Core.VertexFamily
import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.Complex.RealFormTopology
import CoreLean.WilsonLoop.ForMathlib.RepresentationTheory.LinHom

/-!
# The adjoint rule of the vertex families

Supplement `S-sec:symbols` ("Symbols": the symbol of the transpose of an operator is the conjugate
transpose of its symbol) and `S-eq:vertex-symbols`: if a family `b ↦ A(b)` of maps of the real
`ℓ²` fields of the tori is a vertex family (`IsVertexFamilyAlong`), so is the family of its
transposes `b ↦ A(b)ᵀ`, and its symbols are the adjoints of those of `A`, read at shifted
momenta.

The vertex of `Aᵀ` at a complex field `w` is the adjoint of the vertex of `A` at `w̄`
(`complexVertex_adjoint`): the derivatives of `Aᵀ` are the transposes of those of `A`, and the
complex extension of a transpose is the adjoint of the extension (`RealForm.adjoint_extendHom`),
conjugate linear in the coefficient.  At the plane wave `e^{ip·x}` the vertex of `A` at its
conjugate shifts the quasi-momenta by `-p`; the adjoint of a map which shifts them by `-p` shifts
them by `p`, and its fibre at `p'` is the adjoint of the fibre of the map at `p' + p`
(`Representation.IsTwistedIntertwiningMap.isAdjointPair_blochFibre`,
`blochFibre_adjoint_of_isTwistedIntertwiningMap`).  So, with `T^*` the adjoint for the extended
inner products of the cells (`RealForm.adjoint`),

* `s₁(Aᵀ)(p', p) = s₁'(A)(p' + p, p)^*`, singular at `p' ≡ 0, -p`;
* `s₁'(Aᵀ)(p', p) = s₁(A)(p' - p, p)^*`, singular at `p' ≡ 0, p`;
* `s₂(Aᵀ)(p', p)_{μν} = s₂(A)(p', p)_{νμ}^*`, the second derivative being symmetric
  (`complexVertex₂_comm`);

and the symbol at `0` of `Aᵀ` is `f₀(p')^*` (`VertexSymbols.adjoint`).

## Main definitions

* `ContinuousLinearMap.realAdjoint`: the adjoint of the operators of real Hilbert spaces as a
  continuous linear equivalence.
* `VertexSymbols.adjoint`: the symbols of the transposes.

## Main statements

* `complexVertex_adjoint`, `complexVertex₂_adjoint`, `complexVertex₂_comm`.
* `Representation.IsTwistedIntertwiningMap.isAdjointPair_blochFibre`: the fibres of adjoint maps
  which shift the quasi-momenta are adjoint, at the shifted characters.
* `blochFibre_adjoint_of_isTwistedIntertwiningMap`: on the `ℓ²` fields of a torus,
  `(T^*)^(p') = T̂(p' - kp)^*` for `T` shifting the quasi-momenta by `kp`.
* `IsTorusSymbolAlong.shift`: a symbol read at a shifted internal momentum.
* `Representation.IsCovariantNear.adjoint`: the transposes of a covariant family are covariant,
  for unitary representations.
* `HasVertexSymbolsAlong.adjoint`, `IsVertexFamilyAlong.adjoint`: **the adjoint rule**.

## References

* Supplement (`BALABAN_SUPPLEMENT.tex`) `S-sec:symbols` ("Symbols"), `S-eq:vertex-symbols`,
  `S-prop:top-level` (d).
-/

open Filter Function Representation AddAction
open scoped ComplexConjugate InnerProductSpace

noncomputable section

/-! ### The adjoint as a real continuous linear equivalence -/

section RealAdjoint

variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]

/-- **The adjoint of the operators of real Hilbert spaces** as a real continuous linear
equivalence (`ContinuousLinearMap.adjoint`, whose conjugation is trivial over `ℝ`). -/
def ContinuousLinearMap.realAdjoint : (V →L[ℝ] W) ≃L[ℝ] (W →L[ℝ] V) where
  toFun := ContinuousLinearMap.adjoint
  invFun := ContinuousLinearMap.adjoint
  map_add' := map_add _
  map_smul' r T := by simp
  left_inv := ContinuousLinearMap.adjoint_adjoint
  right_inv := ContinuousLinearMap.adjoint_adjoint
  continuous_toFun := ContinuousLinearMap.adjoint.continuous
  continuous_invFun := ContinuousLinearMap.adjoint.continuous

@[simp]
theorem ContinuousLinearMap.realAdjoint_apply (T : V →L[ℝ] W) :
    ContinuousLinearMap.realAdjoint T = ContinuousLinearMap.adjoint T :=
  rfl

end RealAdjoint

/-! ### The Bloch fibres of adjoint maps which shift the quasi-momenta -/

namespace Representation

variable {k H D D' X Y V W : Type*} [CommRing k] [AddCommGroup H] [AddAction H X] [AddAction H Y]
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W] {I : k →+* k}
  [Fintype H] [Fintype D] [Fintype D'] [Fintype X] [Fintype Y]
  (c : FundamentalChart H D X) (c' : FundamentalChart H D' Y)

/-- **The Bloch fibres of adjoint maps which shift the quasi-momenta are adjoint**: if `T` shifts
the quasi-momenta by `ψ` and `T'` by `ψ'`, and they are adjoint for the forms `b_X`, `b'_Y` summed
over the points (`LinearMap.piSum`), then for characters with `(ψ + χ)(h) I(χ'(h)) = 1` and
`χ(h) I((ψ' + χ')(h)) = 1` the fibres `T̂(χ)` and `T̂'(χ')` are adjoint for the forms summed over
the cells (`IsIntertwiningMap.isAdjointPair_blochFibre` for `ψ = ψ' = 0`). -/
theorem IsTwistedIntertwiningMap.isAdjointPair_blochFibre [IsDomain k]
    [NeZero (Fintype.card H : k)] {b : V →ₗ[k] V →ₛₗ[I] k} {b' : W →ₗ[k] W →ₛₗ[I] k}
    {ψ ψ' : AddChar H k} {T : (X → V) →ₗ[k] (Y → W)} {T' : (Y → W) →ₗ[k] (X → V)}
    (hT : (translation k V H X).IsTwistedIntertwiningMap (translation k W H Y) ψ T)
    (hT' : (translation k W H Y).IsTwistedIntertwiningMap (translation k V H X) ψ' T')
    (h : LinearMap.IsAdjointPair (LinearMap.piSum X b) (LinearMap.piSum Y b') T T')
    {χ χ' : AddChar H k} (hχ : ∀ h, (ψ + χ) h * I (χ' h) = 1)
    (hχ' : ∀ h, χ h * I ((ψ' + χ') h) = 1) :
    LinearMap.IsAdjointPair (LinearMap.piSum D b) (LinearMap.piSum D' b')
      (blochFibre c c' χ T) (blochFibre c' c χ' T') := fun v w ↦ by
  have := h (blochWave c χ v) (blochWave c' χ' w)
  rw [hT.apply_blochWave (c' := c'), hT'.apply_blochWave (c' := c),
    piSum_blochWave_blochWave c' b' hχ, piSum_blochWave_blochWave c b hχ'] at this
  exact mul_left_cancel₀ (NeZero.ne _) this

end Representation

namespace CoreLean.WilsonLoop

attribute [local instance] AddAction.prodSnd

/-! ### The fibres of adjoints on the `ℓ²` fields of a torus -/

section Fibre

variable {K : ℕ} [NeZero K] {D D' E₀ E₀' V₀ W₀ Y Y' : Type*} [Fintype D] [Fintype D']
  [NormedAddCommGroup E₀] [InnerProductSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  [NormedAddCommGroup E₀'] [InnerProductSpace ℝ E₀'] [FiniteDimensional ℝ E₀']
  [AddCommGroup V₀] [Module ℂ V₀] [AddCommGroup W₀] [Module ℂ W₀] [Fintype Y] [Fintype Y']
  [AddAction (Site K) Y] [AddAction (Site K) Y'] (e₀ : RealForm E₀ V₀) (e₀' : RealForm E₀' W₀)
  {c : FundamentalChart (Site K) D Y} {c' : FundamentalChart (Site K) D' Y'}

/-- **The fibre of the adjoint of a map which shifts the quasi-momenta** (Supplement
`S-sec:symbols`, "Symbols"): if `T` shifts the quasi-momenta of the `ℓ²` fields of the torus by
`kψ_q` and its adjoint `T^*` (`RealForm.adjoint` of the extended inner products) by `-kψ_q`, then
the fibre of `T^*` at the plane wave of `q'` is the adjoint of the fibre of `T` at the plane wave
of `q' - kq` (`Representation.IsTwistedIntertwiningMap.isAdjointPair_blochFibre`,
`RealForm.eq_adjoint_of_isAdjointPair`). -/
theorem blochFibre_adjoint_of_isTwistedIntertwiningMap {T : (Y → V₀) →ₗ[ℂ] (Y' → W₀)} (k : ℤ)
    (q q' : Site K)
    (hT : (translation ℂ V₀ (Site K) Y).IsTwistedIntertwiningMap (translation ℂ W₀ (Site K) Y')
      (planeWave (k • q)) T)
    (hT' : (translation ℂ W₀ (Site K) Y').IsTwistedIntertwiningMap (translation ℂ V₀ (Site K) Y)
      (planeWave ((-k) • q))
      ((RealForm.piLp (fun _ : Y ↦ e₀) 2).adjoint (RealForm.piLp (fun _ : Y' ↦ e₀') 2) T)) :
    blochFibre c' c (planeWave q')
        ((RealForm.piLp (fun _ : Y ↦ e₀) 2).adjoint (RealForm.piLp (fun _ : Y' ↦ e₀') 2) T) =
      (RealForm.piLp (fun _ : D ↦ e₀) 2).adjoint (RealForm.piLp (fun _ : D' ↦ e₀') 2)
        (blochFibre c c' (planeWave (q' - k • q)) T) := by
  have : NeZero (Fintype.card (Site K) : ℂ) := ⟨Nat.cast_ne_zero.2 Fintype.card_ne_zero⟩
  refine RealForm.eq_adjoint_of_isAdjointPair _ _ ?_
  rw [RealForm.sesqExtend_piLp_inner, RealForm.sesqExtend_piLp_inner]
  refine hT.isAdjointPair_blochFibre c c' hT' ?_ (fun x ↦ ?_) fun x ↦ ?_
  · rw [← RealForm.sesqExtend_piLp_inner, ← RealForm.sesqExtend_piLp_inner]
    exact RealForm.isAdjointPair_adjoint _ _ T
  · rw [← planeWave_add, add_sub_cancel]
    exact AddChar.mul_conj_apply _ x
  · rw [← planeWave_add, neg_zsmul, neg_add_eq_sub]
    exact AddChar.mul_conj_apply _ x

end Fibre

/-! ### Symbols at a shifted internal momentum -/

/-- **A symbol read at a shifted internal momentum**: if `M` is a symbol of `g`, then
`M(p' + kp, p)` is a symbol of `g_a(q' + kq, q)`, singular at the shifted singular points
(`IsTorusSymbolAlong.map₂_shift` with a constant). -/
theorem IsTorusSymbolAlong.shift {ι E : Type*} [Fintype ι] [TopologicalSpace E] {α : Type*}
    {l : Filter α} {K : α → ℕ} [∀ a, NeZero (K a)] {S : Finset ℤ}
    {g : ∀ a, (ι → ZMod (K a)) → (ι → ZMod (K a)) → E}
    {M : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → E} (h : IsTorusSymbolAlong l K S g M) (k : ℤ) :
    IsTorusSymbolAlong l K (S.image (· + k)) (fun a q' q ↦ g a (q' + k • q) q)
      fun p' p ↦ M (p' + k • p) p := by
  simpa only [Finset.empty_union] using
    (IsTorusSymbolAlong.const (l := l) (K := K) ∅ ()).map₂_shift h k
      (φ := fun x (_ : Unit) ↦ x) continuous_fst

/-! ### The vertices of the transposes -/

section Vertex

variable {β E V W V₁ W₁ : Type*} [Fintype β] [DecidableEq β] [NormedAddCommGroup E]
  [NormedSpace ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup W₁] [Module ℂ W₁]
  (e : RealForm V V₁) (e' : RealForm W W₁)

/-- The complex extension of the transpose of a continuous linear map is the adjoint of its
extension (`RealForm.adjoint_extendHom`). -/
theorem RealForm.extendHom_adjoint_continuousLinearMap (T : V →L[ℝ] W) :
    e'.extendHom e (ContinuousLinearMap.adjoint T : W →ₗ[ℝ] V) =
      e.adjoint e' (e.extendHom e' (T : V →ₗ[ℝ] W)) := by
  rw [RealForm.adjoint_extendHom, ContinuousLinearMap.adjoint_toLinearMap]

/-- **The vertex of the transposes is the adjoint of the vertex at the conjugate field**:
`(Aᵀ)~₁[w] = (Ã₁[w̄])^*`. -/
theorem complexVertex_adjoint (A : (β → E) → V →L[ℝ] W) (X : E) (w : β → ℂ) :
    complexVertex e' e (fun b ↦ ContinuousLinearMap.adjoint (A b)) X w =
      e.adjoint e' (complexVertex e e' A X (star w)) := by
  have hd : fderiv ℝ (fun b ↦ ContinuousLinearMap.adjoint (A b)) 0 =
      (ContinuousLinearMap.realAdjoint (V := V) (W := W)).toContinuousLinearMap.comp
        (fderiv ℝ A 0) :=
    ContinuousLinearMap.realAdjoint.comp_fderiv (f := A)
  rw [complexVertex_apply, complexVertex_apply, ← RealForm.adjointₛₗ_apply, map_sum]
  simp only [hd, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearMap.realAdjoint_apply, RealForm.extendHom_adjoint_continuousLinearMap,
    LinearMap.map_smulₛₗ, RealForm.adjointₛₗ_apply, Pi.star_apply, RCLike.star_def,
    Complex.conj_conj]

/-- **The vertex of second order of the transposes is the adjoint of the vertex at the conjugate
fields**: `(Aᵀ)~₂[w, w'] = (Ã₂[w̄, w̄'])^*`. -/
theorem complexVertex₂_adjoint (A : (β → E) → V →L[ℝ] W) (X : E) (w w' : β → ℂ) :
    complexVertex₂ e' e (fun b ↦ ContinuousLinearMap.adjoint (A b)) X w w' =
      e.adjoint e' (complexVertex₂ e e' A X (star w) (star w')) := by
  have hd : fderiv ℝ (fderiv ℝ fun b ↦ ContinuousLinearMap.adjoint (A b)) 0 =
      ((ContinuousLinearEquiv.refl ℝ (β → E)).arrowCongr
        (ContinuousLinearMap.realAdjoint (V := V) (W := W))).toContinuousLinearMap.comp
        (fderiv ℝ (fderiv ℝ A) 0) := by
    have h₁ : fderiv ℝ (fun b ↦ ContinuousLinearMap.adjoint (A b)) = fun x ↦
        (ContinuousLinearMap.realAdjoint (V := V) (W := W)).toContinuousLinearMap.comp
          (fderiv ℝ A x) :=
      funext fun x ↦ ContinuousLinearMap.realAdjoint.comp_fderiv (f := A)
    rw [h₁]
    exact fderiv_continuousLinearEquiv_comp _ _ _
  rw [complexVertex₂_apply, complexVertex₂_apply, ← RealForm.adjointₛₗ_apply, map_sum]
  simp only [hd, map_sum, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.arrowCongr_apply, ContinuousLinearEquiv.refl_symm,
    ContinuousLinearEquiv.refl_apply, ContinuousLinearMap.realAdjoint_apply,
    RealForm.extendHom_adjoint_continuousLinearMap, LinearMap.map_smulₛₗ,
    RealForm.adjointₛₗ_apply, Pi.star_apply, RCLike.star_def, map_mul, Complex.conj_conj]

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] in
/-- **The vertex of second order of a `C²` family is symmetric** in its two fields, the second
derivative being symmetric (`ContDiffAt.isSymmSndFDerivAt`). -/
theorem complexVertex₂_comm {A : (β → E) → V →L[ℝ] W} (hA : ContDiffAt ℝ 2 A 0)
    (X : E) (w w' : β → ℂ) :
    complexVertex₂ e e' A X w w' = complexVertex₂ e e' A X w' w := by
  rw [complexVertex₂_apply, complexVertex₂_apply, Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun b' _ ↦ ?_
  rw [mul_comm, hA.isSymmSndFDerivAt (by simp) (Pi.single b' X) (Pi.single b X)]

end Vertex

/-! ### The covariance of the transposes -/

/-- **The transposes of a family covariant near `x₀` are covariant near `x₀`**, for unitary
representations: `(σ(g) A ρ(g)⁻¹)ᵀ = ρ(g) Aᵀ σ(g)⁻¹`
(`Representation.IsUnitary.adjoint_linHom_apply`). -/
theorem _root_.Representation.IsCovariantNear.adjoint {G E V W : Type*} [Group G]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {τ : Representation ℝ G E} {ρ : Representation ℝ G V} {σ : Representation ℝ G W}
    {A : E → V →L[ℝ] W} {x₀ : E} (hA : τ.IsCovariantNear ρ σ A x₀) (hρ : ρ.IsUnitary)
    (hσ : σ.IsUnitary) :
    τ.IsCovariantNear σ ρ (fun x ↦ ContinuousLinearMap.adjoint (A x)) x₀ := fun g ↦ by
  filter_upwards [hA g] with x hx
  rw [← ContinuousLinearMap.adjoint_toLinearMap, ← ContinuousLinearMap.adjoint_toLinearMap, hx,
    hρ.adjoint_linHom_apply hσ]

/-! ### The symbols of the transposes -/

namespace VertexSymbols

variable {E D D' E₀ E₀' V₀ W₀ : Type*} [Fintype D] [Fintype D']
  [NormedAddCommGroup E₀] [InnerProductSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  [NormedAddCommGroup E₀'] [InnerProductSpace ℝ E₀'] [FiniteDimensional ℝ E₀']
  [AddCommGroup V₀] [Module ℂ V₀] [AddCommGroup W₀] [Module ℂ W₀]

/-- **The symbols of the transposes** (`HasVertexSymbolsAlong.adjoint`): from the symbols `σ` of
a family `A`, with `T^*` the adjoint for the extended inner products of the cells
(`RealForm.adjoint`):
* `f₀(p')^*` at `0`;
* `s₁'(p' + p, p)^*` at the plane waves;
* `s₁(p' - p, p)^*` at the conjugate plane waves;
* `s₂(p', p)_{νμ}^*` for the vertices of second order. -/
@[simps]
def adjoint (e₀ : RealForm E₀ V₀) (e₀' : RealForm E₀' W₀) (σ : VertexSymbols E D V₀ D' W₀) :
    VertexSymbols E D' W₀ D V₀ where
  f₀ p' := (RealForm.piLp (fun _ : D ↦ e₀) 2).adjoint (RealForm.piLp (fun _ : D' ↦ e₀') 2)
    (σ.f₀ p')
  s₁ p' p ν X := (RealForm.piLp (fun _ : D ↦ e₀) 2).adjoint (RealForm.piLp (fun _ : D' ↦ e₀') 2)
    (σ.s₁' (p' + p) p ν X)
  s₁' p' p μ X := (RealForm.piLp (fun _ : D ↦ e₀) 2).adjoint (RealForm.piLp (fun _ : D' ↦ e₀') 2)
    (σ.s₁ (p' - p) p μ X)
  s₂ p' p μ ν X := (RealForm.piLp (fun _ : D ↦ e₀) 2).adjoint
    (RealForm.piLp (fun _ : D' ↦ e₀') 2) (σ.s₂ p' p ν μ X)

end VertexSymbols

/-! ### The adjoint rule -/

section Rule

variable {D D' E E₀ E₀' V₀ W₀ : Type*} [Fintype D] [Fintype D']
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup E₀] [InnerProductSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  [NormedAddCommGroup E₀'] [InnerProductSpace ℝ E₀'] [FiniteDimensional ℝ E₀']
  [AddCommGroup V₀] [Module ℂ V₀] [AddCommGroup W₀] [Module ℂ W₀]
  [TopologicalSpace ((D → V₀) →ₗ[ℂ] (D' → W₀))] [IsModuleTopology ℂ ((D → V₀) →ₗ[ℂ] (D' → W₀))]
  [TopologicalSpace ((D' → W₀) →ₗ[ℂ] (D → V₀))] [IsModuleTopology ℂ ((D' → W₀) →ₗ[ℂ] (D → V₀))]
  {α : Type*} {l : Filter α} {K : α → ℕ} [∀ a, NeZero (K a)] {Y Y' : α → Type*}
  [∀ a, Fintype (Y a)] [∀ a, Fintype (Y' a)] [∀ a, AddAction (Site (K a)) (Y a)]
  [∀ a, AddAction (Site (K a)) (Y' a)]
  {c : ∀ a, FundamentalChart (Site (K a)) D (Y a)}
  {c' : ∀ a, FundamentalChart (Site (K a)) D' (Y' a)}
  {e₀ : RealForm E₀ V₀} {e₀' : RealForm E₀' W₀}
  {ρ : ∀ a, Representation ℝ (Multiplicative (Site (K a))) (PiLp 2 fun _ : Y a ↦ E₀)}
  {σ : ∀ a, Representation ℝ (Multiplicative (Site (K a))) (PiLp 2 fun _ : Y' a ↦ E₀')}
  {A : ∀ a, Site (K a) → (Fin 4 × Site (K a) → E) →
    (PiLp 2 fun _ : Y a ↦ E₀) →L[ℝ] (PiLp 2 fun _ : Y' a ↦ E₀')}

/-- **The symbols of the vertices of the transposes** (Supplement `S-eq:vertex-symbols`,
`S-sec:symbols`, "Symbols"): if the family `A` of maps of the `ℓ²` fields of the tori, between
unitary representations of the translations complexified on the fields with values in `V₀`, `W₀`,
is covariant near `0` and of class `C²` there, and its vertices have the symbols `s₁`, `s₁'`,
`s₂`, then the vertices of its transposes `b ↦ A(b)ᵀ` have the symbols `s₁'(p' + p, p)^*`,
`s₁(p' - p, p)^*` and `s₂(p', p)_{νμ}^*`: the vertex of `Aᵀ` at a field is the adjoint of the
vertex of `A` at the conjugate field (`complexVertex_adjoint`, `complexVertex₂_adjoint`,
`complexVertex₂_comm`), which shifts the quasi-momenta the other way, and its fibre is the adjoint
of the fibre at the shifted momentum (`blochFibre_adjoint_of_isTwistedIntertwiningMap`). -/
theorem HasVertexSymbolsAlong.adjoint
    (hρ : ∀ a, (RealForm.piLp (fun _ : Y a ↦ e₀) 2).IsComplexification (ρ a)
      (translation ℂ V₀ (Site (K a)) (Y a)))
    (hσ : ∀ a, (RealForm.piLp (fun _ : Y' a ↦ e₀') 2).IsComplexification (σ a)
      (translation ℂ W₀ (Site (K a)) (Y' a)))
    (hρu : ∀ a, (ρ a).IsUnitary) (hσu : ∀ a, (σ a).IsUnitary)
    (hA : ∀ (a : α) q,
      (translation ℝ E (Site (K a)) (Fin 4 × Site (K a))).IsCovariantNear (ρ a) (σ a) (A a q) 0)
    (hA₂ : ∀ a q, ContDiffAt ℝ 2 (A a q) 0)
    {s₁ s₁' : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) → Fin 4 → E →
      (D → V₀) →ₗ[ℂ] (D' → W₀)}
    {s₂ : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) → Fin 4 → Fin 4 → E →
      (D → V₀) →ₗ[ℂ] (D' → W₀)}
    (h : HasVertexSymbolsAlong l c c' (fun a ↦ RealForm.piLp (fun _ : Y a ↦ e₀) 2)
      (fun a ↦ RealForm.piLp (fun _ : Y' a ↦ e₀') 2) A s₁ s₁' s₂) :
    HasVertexSymbolsAlong l c' c (fun a ↦ RealForm.piLp (fun _ : Y' a ↦ e₀') 2)
      (fun a ↦ RealForm.piLp (fun _ : Y a ↦ e₀) 2)
      (fun a q b ↦ ContinuousLinearMap.adjoint (A a q b))
      (fun p' p ν X ↦ (RealForm.piLp (fun _ : D ↦ e₀) 2).adjoint
        (RealForm.piLp (fun _ : D' ↦ e₀') 2) (s₁' (p' + p) p ν X))
      (fun p' p μ X ↦ (RealForm.piLp (fun _ : D ↦ e₀) 2).adjoint
        (RealForm.piLp (fun _ : D' ↦ e₀') 2) (s₁ (p' - p) p μ X))
      (fun p' p μ ν X ↦ (RealForm.piLp (fun _ : D ↦ e₀) 2).adjoint
        (RealForm.piLp (fun _ : D' ↦ e₀') 2) (s₂ p' p ν μ X)) := by
  have hadj := RealForm.continuous_adjoint (RealForm.piLp (fun _ : D ↦ e₀) 2)
    (RealForm.piLp (fun _ : D' ↦ e₀') 2)
  -- the transposes are covariant, so their vertices shift the quasi-momenta too
  have hAt (a : α) (q : Site (K a)) := (hA a q).adjoint (hρu a) (hσu a)
  refine ⟨fun ν X ↦ ?_, fun μ X ↦ ?_, fun μ ν X ↦ ?_⟩
  · refine (((h.vertex' ν X).shift 1).map hadj).mono (S' := {0, 1}) (by decide) |>.congr
      (fun a q' q ↦ ?_) fun p' p ↦ by rw [one_zsmul]
    have hT' := isTwistedIntertwiningMap_complexVertex_planeWaveField (hσ a) (hρ a) (hAt a q) q
      ν X
    rw [complexVertex_adjoint] at hT' ⊢
    rw [blochFibre_adjoint_of_isTwistedIntertwiningMap e₀ e₀' (-1) q q'
      (isTwistedIntertwiningMap_complexVertex_star_planeWaveField (hρ a) (hσ a) (hA a q) q ν X)
      (by rwa [neg_neg]), neg_one_zsmul, sub_neg_eq_add, one_zsmul]
  · refine (((h.vertex μ X).shift (-1)).map hadj).mono (S' := {-1, 0}) (by decide) |>.congr
      (fun a q' q ↦ ?_) fun p' p ↦ by rw [neg_one_zsmul, sub_eq_add_neg]
    have hT' := isTwistedIntertwiningMap_complexVertex_star_planeWaveField (hσ a) (hρ a)
      (hAt a q) q μ X
    rw [complexVertex_adjoint, star_star] at hT' ⊢
    rw [blochFibre_adjoint_of_isTwistedIntertwiningMap e₀ e₀' 1 q q'
      (isTwistedIntertwiningMap_complexVertex_planeWaveField (hρ a) (hσ a) (hA a q) q μ X)
      hT', neg_one_zsmul, one_zsmul, sub_eq_add_neg]
  · refine ((h.vertex₂ ν μ X).map hadj).congr (fun a q' q ↦ ?_) fun _ _ ↦ rfl
    have hT' := isTwistedIntertwiningMap_complexVertex₂_star_planeWaveField (hσ a) (hρ a)
      (hAt a q) q μ ν X
    have hc := complexVertex₂_comm (RealForm.piLp (fun _ : Y a ↦ e₀) 2)
      (RealForm.piLp (fun _ : Y' a ↦ e₀') 2) (hA₂ a q) X (planeWaveField q (Pi.single μ 1))
      (star (planeWaveField q (Pi.single ν 1)))
    rw [complexVertex₂_adjoint, star_star, hc] at hT' ⊢
    rw [blochFibre_adjoint_of_isTwistedIntertwiningMap e₀ e₀' 0 q q'
      (isTwistedIntertwiningMap_complexVertex₂_star_planeWaveField (hρ a) (hσ a) (hA a q) q ν μ
        X) (by rwa [neg_zero]), zero_smul, sub_zero]

/-- **The adjoint rule** (Supplement `S-sec:symbols`, "Symbols": the symbol of the transpose is
the conjugate transpose of the symbol; `S-eq:vertex-symbols`): if `A` is a vertex family of maps
of the `ℓ²` fields of the tori with the symbols `s`, between unitary representations of the
translations, then its transposes `b ↦ A(b)ᵀ` are a vertex family with the symbols
`s.adjoint e₀ e₀'` (`HasVertexSymbolsAlong.adjoint`; the symbol `f₀(p')^*` at `0`,
`blochFibre_adjoint_of_isTwistedIntertwiningMap` with no shift). -/
theorem IsVertexFamilyAlong.adjoint {s : VertexSymbols E D V₀ D' W₀}
    (h : IsVertexFamilyAlong l c c' (fun a ↦ RealForm.piLp (fun _ : Y a ↦ e₀) 2)
      (fun a ↦ RealForm.piLp (fun _ : Y' a ↦ e₀') 2) ρ σ A s)
    (hρu : ∀ a, (ρ a).IsUnitary) (hσu : ∀ a, (σ a).IsUnitary) :
    IsVertexFamilyAlong l c' c (fun a ↦ RealForm.piLp (fun _ : Y' a ↦ e₀') 2)
      (fun a ↦ RealForm.piLp (fun _ : Y a ↦ e₀) 2) σ ρ
      (fun a q b ↦ ContinuousLinearMap.adjoint (A a q b)) (s.adjoint e₀ e₀') where
  isComplexification_left := h.isComplexification_right
  isComplexification_right := h.isComplexification_left
  isCovariantNear a q := (h.isCovariantNear a q).adjoint (hρu a) (hσu a)
  contDiffAt a q := by
    exact ContinuousLinearMap.realAdjoint.contDiff.comp_contDiffAt _ (h.contDiffAt a q)
  symbol_zero := by
    refine (h.symbol_zero.map (RealForm.continuous_adjoint (RealForm.piLp (fun _ : D ↦ e₀) 2)
      (RealForm.piLp (fun _ : D' ↦ e₀') 2))).congr (fun a q' q ↦ ?_) fun _ _ ↦ rfl
    have hT' := isTwistedIntertwiningMap_extendHom_zero (h.isComplexification_right a)
      (h.isComplexification_left a) ((h.isCovariantNear a q).adjoint (hρu a) (hσu a)) q
    rw [RealForm.extendHom_adjoint_continuousLinearMap] at hT' ⊢
    rw [blochFibre_adjoint_of_isTwistedIntertwiningMap e₀ e₀' 0 q q'
      (isTwistedIntertwiningMap_extendHom_zero (h.isComplexification_left a)
        (h.isComplexification_right a) (h.isCovariantNear a q) q) (by rwa [neg_zero]),
      zero_smul, sub_zero]
  hasVertexSymbols := h.hasVertexSymbols.adjoint h.isComplexification_left
    h.isComplexification_right hρu hσu h.isCovariantNear h.contDiffAt

end Rule

end CoreLean.WilsonLoop
