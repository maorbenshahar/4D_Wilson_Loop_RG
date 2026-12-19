import CoreLean.WilsonLoop.Core.OneLoopSymbol
import CoreLean.WilsonLoop.Core.TorusSymbolLinear
import CoreLean.WilsonLoop.ForMathlib.Analysis.Calculus.ContDiff.Differentiable
import CoreLean.WilsonLoop.ForMathlib.Analysis.Calculus.FDeriv.EquivGerm
import CoreLean.WilsonLoop.ForMathlib.RepresentationTheory.BlochFibreWave
import CoreLean.WilsonLoop.ForMathlib.RepresentationTheory.ContinuousLinearEquiv

/-!
# The chain rule for the symbols of the vertices

Supplement `S-sec:symbols` ("Symbols"), `S-eq:vertex-symbols`, `S-lem:top-taylor`: the operators of
the levels at the configuration `U(B)` in the Landau gauge are families `B ↦ G(Φ(B))` of an
operator `G(z)` of a field `z` of a finer lattice (a coordinate of the configuration, such as its
logarithm) along an analytic map `B ↦ Φ(B)` of the fields `B` of the top lattice, `Φ(0) = 0`.  The
vertices of such a composite are read off the derivatives of `G` and of `Φ` at `0`:

* `Ã₁[w ⊗ X] = G̃₁[Φ̃₁[w ⊗ X]]` (`complexVertex_comp_complexFieldDeriv`);
* `Ã₂[w ⊗ X, w' ⊗ X] = G̃₂[Φ̃₁[w ⊗ X], Φ̃₁[w' ⊗ X]] + G̃₁[Φ̃₂[w ⊗ X, w' ⊗ X]]`
  (`complexVertex₂_comp_complexFieldDeriv`),

with `Φ̃₁`, `Φ̃₂` the complex extensions of the first and second derivatives of `Φ` at `0` at the
complex fields (`complexFieldDeriv`, `complexFieldDeriv₂`; the second derivative is twice the
coefficient of second order of the Taylor series) and `G̃₁`, `G̃₂` those of the derivatives of `G`
at `0` along the real form of the fields `z` (`complexDerivMap`, `complexDeriv₂Map`).  The vertex
of a family of the fields is its derivative extended to the complex field `w ⊗ X`
(`complexVertex_eq_complexDerivMap`).

At the plane waves of the label `q` of the top lattice, the derivatives of a covariant `Φ` are
Bloch waves on the finer lattice, of the quasi-momenta `p`, `-p` and `0`
(`complexFieldDeriv_mem_isotypic`, `complexFieldDeriv₂_mem_isotypic`), whose values on a cell
have symbols `φ₁(p)`, `φ₁'(p)`, `φ₂(p)` (`HasTaylorSymbolsAlong`,
`HasTaylorSymbolsAlong.of_isCovariantNear`).  The fibres of the vertices of `G` at such Bloch waves
are linear in their values on the cell, with symbols `g₁(p', p)`, `g₁'(p', p)`, `g₁₀(p')`,
`g₂(p', p)` (`HasBlochVertexSymbolsAlong`).  Then the vertices of the composite have the symbols

* `s₁(p', p)_ν[X] = g₁(p', p)[φ₁(p)_ν X]`, `s₁'(p', p)_μ[X] = g₁'(p', p)[φ₁'(p)_μ X]`,
* `s₂(p', p)_{μν}[X] = g₂(p', p)[φ₁'(p)_μ X, φ₁(p)_ν X] + g₁₀(p')[φ₂(p)_{μν} X]`

(`HasBlochVertexSymbolsAlong.hasVertexSymbolsAlong_comp`): **the chain rule for the symbols of the
vertices**.  The symbols are read through the coordinates of the values on the cell, a
finite-dimensional space (`IsTorusSymbolAlong.linearMap_apply`,
`IsTorusSymbolAlong.linearMap_apply₂`).

## Main definitions

* `complexFieldDeriv ez Φ X w`, `complexFieldDeriv₂ ez Φ X w w'`: the derivatives of `Φ` at `0` at
  the complex fields `w ⊗ X`.
* `complexDerivMap ez e e' G`, `complexDeriv₂Map ez e e' G`: the complex (bi)linear extensions of
  the derivatives of `G` at `0`.
* `HasTaylorSymbolsAlong l cz ez Φ φ₁ φ₁' φ₂`: the derivatives of `Φ` at the plane waves are Bloch
  waves with the symbols `φ₁`, `φ₁'`, `φ₂` on the cell.
* `HasBlochVertexSymbolsAlong l c c' cz e e' ez G g₁ g₁' g₁₀ g₂`: the vertices of `G` at the Bloch
  waves have the symbols `g₁`, `g₁'`, `g₁₀`, `g₂`.

## Main statements

* `LinearMap.extendSingle_comp`, `complexVertex_eq_complexDerivMap`: the vertices as derivatives
  at complex fields.
* `complexVertex_comp_complexFieldDeriv`, `complexVertex₂_comp_complexFieldDeriv`: the vertices of
  a composite.
* `complexFieldDeriv_mem_isotypic`, `complexFieldDeriv₂_mem_isotypic`: the derivatives of a
  covariant map at the plane waves are Bloch waves; `HasTaylorSymbolsAlong.of_isCovariantNear`.
* `HasBlochVertexSymbolsAlong.hasVertexSymbolsAlong_comp`: **the chain rule for the symbols of the
  vertices**.

## References

* Supplement (`BALABAN_SUPPLEMENT.tex`) `S-sec:symbols` ("Symbols"), `S-eq:vertex-symbols`,
  `S-lem:top-taylor`.
-/

open Filter Function Representation AddAction
open scoped Topology

noncomputable section

namespace CoreLean.WilsonLoop

/-! ### The derivatives at the complex fields -/

/-- **A complex linear map after a real linear map of the fields, at the complex fields**:
`(T ∘ L)~[w ⊗ X] = T(L̃[w ⊗ X])`. -/
theorem LinearMap.extendSingle_comp {β E M M' : Type*} [Fintype β] [DecidableEq β]
    [AddCommGroup E] [Module ℝ E] [AddCommGroup M] [Module ℂ M] [AddCommGroup M'] [Module ℂ M']
    (T : M →ₗ[ℂ] M') (L : (β → E) →ₗ[ℝ] M) (X : E) (w : β → ℂ) :
    ((T.restrictScalars ℝ) ∘ₗ L).extendSingle X w = T (L.extendSingle X w) := by
  simp only [LinearMap.extendSingle_apply, map_sum, map_smul, LinearMap.comp_apply,
    LinearMap.restrictScalars_apply]

section ComplexDeriv

variable {β E Z Vz : Type*} [Fintype β] [DecidableEq β] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [NormedAddCommGroup Z] [NormedSpace ℝ Z] [AddCommGroup Vz] [Module ℂ Vz]
  (ez : RealForm Z Vz)

/-- **The derivative at `0` of a map of the fields at a complex field** `w ⊗ X`:
`Φ̃₁[w ⊗ X] = Σ_b w(b) DΦ(0)[X 𝟙_b]`, in the complex space `Vz` of which `Z` is a real form
(`LinearMap.extendSingle`). -/
def complexFieldDeriv (Φ : (β → E) → Z) (X : E) (w : β → ℂ) : Vz :=
  (ez.incl ∘ₗ (fderiv ℝ Φ 0 : (β → E) →ₗ[ℝ] Z)).extendSingle X w

theorem complexFieldDeriv_apply (Φ : (β → E) → Z) (X : E) (w : β → ℂ) :
    complexFieldDeriv ez Φ X w = ∑ b, w b • ez.incl (fderiv ℝ Φ 0 (Pi.single b X)) :=
  LinearMap.extendSingle_apply _ X w

/-- **The second derivative at `0` of a map of the fields at two complex fields** `w ⊗ X`,
`w' ⊗ X`: `Φ̃₂[w ⊗ X, w' ⊗ X] = Σ_{b, b'} w(b) w'(b') D²Φ(0)[X 𝟙_b, X 𝟙_{b'}]`
(`LinearMap.extendSingle₂`), twice the coefficient of second order of the Taylor series. -/
def complexFieldDeriv₂ (Φ : (β → E) → Z) (X : E) (w w' : β → ℂ) : Vz :=
  LinearMap.extendSingle₂ ((fderiv ℝ (fderiv ℝ Φ) 0).toLinearMap₁₂.compr₂ ez.incl) X w w'

theorem complexFieldDeriv₂_apply (Φ : (β → E) → Z) (X : E) (w w' : β → ℂ) :
    complexFieldDeriv₂ ez Φ X w w' = ∑ b, ∑ b', (w b * w' b') •
      ez.incl (fderiv ℝ (fderiv ℝ Φ) 0 (Pi.single b X) (Pi.single b' X)) :=
  rfl

variable {V W V₁ W₁ : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W] [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup W₁] [Module ℂ W₁]
  (e : RealForm V V₁) (e' : RealForm W W₁)

/-- **The derivative at `0` of a family of maps of a field `z`, extended to the complex fields**:
`G̃₁[z̃]`, complex linear in `z̃ ∈ Vz`, with `G̃₁[z] = (DG(0) z)~` on the real fields
(`complexDerivMap_incl`; `RealForm.extendLinear`, `RealForm.extendHom`). -/
def complexDerivMap (G : Z → V →L[ℝ] W) : Vz →ₗ[ℂ] V₁ →ₗ[ℂ] W₁ :=
  ez.extendLinear
    ((e.extendHom e' ∘ₗ ContinuousLinearMap.coeLM ℝ) ∘ₗ (fderiv ℝ G 0 : Z →ₗ[ℝ] V →L[ℝ] W))

@[simp]
theorem complexDerivMap_incl (G : Z → V →L[ℝ] W) (z : Z) :
    complexDerivMap ez e e' G (ez.incl z) = e.extendHom e' (fderiv ℝ G 0 z : V →ₗ[ℝ] W) := by
  simp [complexDerivMap]

/-- **The second derivative at `0` of a family of maps of a field `z`, extended to the complex
fields**: `G̃₂[z̃, z̃']`, complex bilinear, with `G̃₂[z, z'] = (D²G(0)[z, z'])~` on the real fields
(`complexDeriv₂Map_incl_incl`). -/
def complexDeriv₂Map (G : Z → V →L[ℝ] W) : Vz →ₗ[ℂ] Vz →ₗ[ℂ] V₁ →ₗ[ℂ] W₁ :=
  ez.extendLinear ((ez.extendLinearEquiv.toLinearMap.restrictScalars ℝ) ∘ₗ
    (fderiv ℝ (fderiv ℝ G) 0).toLinearMap₁₂.compr₂ (e.extendHom e' ∘ₗ ContinuousLinearMap.coeLM ℝ))

@[simp]
theorem complexDeriv₂Map_incl_incl (G : Z → V →L[ℝ] W) (z z' : Z) :
    complexDeriv₂Map ez e e' G (ez.incl z) (ez.incl z') =
      e.extendHom e' (fderiv ℝ (fderiv ℝ G) 0 z z' : V →ₗ[ℝ] W) := by
  simp [complexDeriv₂Map, RealForm.extendLinearEquiv_apply]

/-- **The vertex of a family of maps of the fields is its derivative at the complex field**
`w ⊗ X`: `Ã₁[w ⊗ X] = Ã'(0)[w ⊗ X]`, the fields `β → E` being a real form of the complex fields
`β → E'` (`RealForm.extendLinear_pi_smul_incl`). -/
theorem complexVertex_eq_complexDerivMap {E' : Type*} [AddCommGroup E'] [Module ℂ E']
    (eE : RealForm E E') (A : (β → E) → V →L[ℝ] W) (X : E) (w : β → ℂ) :
    complexVertex e e' A X w =
      complexDerivMap (RealForm.pi fun _ : β ↦ eE) e e' A fun b ↦ w b • eE.incl X :=
  (RealForm.extendLinear_pi_smul_incl eE _ X w).symm

/-- **The vertex of first order of a composite** `b ↦ G(Φ(b))`, `Φ(0) = 0`:
`Ã₁[w ⊗ X] = G̃₁[Φ̃₁[w ⊗ X]]`, the chain rule read at the complex fields.  The family need only
agree with the composite near `0`. -/
theorem complexVertex_comp_complexFieldDeriv {A : (β → E) → V →L[ℝ] W} {G : Z → V →L[ℝ] W}
    {Φ : (β → E) → Z} (hA : A =ᶠ[𝓝 0] fun b ↦ G (Φ b)) (hG : DifferentiableAt ℝ G 0)
    (hΦ : DifferentiableAt ℝ Φ 0) (hΦ₀ : Φ 0 = 0) (X : E) (w : β → ℂ) :
    complexVertex e e' A X w = complexDerivMap ez e e' G (complexFieldDeriv ez Φ X w) := by
  have hd : fderiv ℝ A 0 = (fderiv ℝ G 0).comp (fderiv ℝ Φ 0) := by
    rw [hA.fderiv_eq, show (fun b ↦ G (Φ b)) = G ∘ Φ from rfl,
      fderiv_comp 0 (by rw [hΦ₀]; exact hG) hΦ, hΦ₀]
  rw [complexFieldDeriv, ← LinearMap.extendSingle_comp, complexVertex]
  congr 2
  refine LinearMap.ext fun h ↦ ?_
  simp [hd]

/-- **The vertex of second order of a composite** `b ↦ G(Φ(b))`, `Φ(0) = 0`:
`Ã₂[w ⊗ X, w' ⊗ X] = G̃₂[Φ̃₁[w ⊗ X], Φ̃₁[w' ⊗ X]] + G̃₁[Φ̃₂[w ⊗ X, w' ⊗ X]]`, the chain rule of the
second order (`fderiv_fderiv_comp_apply`) read at the complex fields. -/
theorem complexVertex₂_comp_complexFieldDeriv {A : (β → E) → V →L[ℝ] W} {G : Z → V →L[ℝ] W}
    {Φ : (β → E) → Z} (hA : A =ᶠ[𝓝 0] fun b ↦ G (Φ b)) (hG : ContDiffAt ℝ 2 G 0)
    (hΦ : ContDiffAt ℝ 2 Φ 0) (hΦ₀ : Φ 0 = 0) (X : E) (w w' : β → ℂ) :
    complexVertex₂ e e' A X w w' =
      complexDeriv₂Map ez e e' G (complexFieldDeriv ez Φ X w) (complexFieldDeriv ez Φ X w') +
        complexDerivMap ez e e' G (complexFieldDeriv₂ ez Φ X w w') := by
  have hd (u v : β → E) : fderiv ℝ (fderiv ℝ A) 0 u v =
      fderiv ℝ (fderiv ℝ G) 0 (fderiv ℝ Φ 0 u) (fderiv ℝ Φ 0 v) +
        fderiv ℝ G 0 (fderiv ℝ (fderiv ℝ Φ) 0 u v) := by
    rw [hA.fderiv.fderiv_eq]
    have := fderiv_fderiv_comp_apply (f := G) (g := Φ) (by rw [hΦ₀]; exact hG) hΦ u v
    rw [hΦ₀] at this
    exact this
  have h₁ : complexDeriv₂Map ez e e' G (complexFieldDeriv ez Φ X w) (complexFieldDeriv ez Φ X w') =
      ∑ b, ∑ b', (w b * w' b') • e.extendHom e'
        (fderiv ℝ (fderiv ℝ G) 0 (fderiv ℝ Φ 0 (Pi.single b X)) (fderiv ℝ Φ 0 (Pi.single b' X)) :
          V →ₗ[ℝ] W) := by
    simp only [complexFieldDeriv_apply, map_sum, map_smul, LinearMap.sum_apply,
      LinearMap.smul_apply,
      complexDeriv₂Map_incl_incl, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp only [mul_comm]
  have h₂ : complexDerivMap ez e e' G (complexFieldDeriv₂ ez Φ X w w') =
      ∑ b, ∑ b', (w b * w' b') • e.extendHom e'
        (fderiv ℝ G 0 (fderiv ℝ (fderiv ℝ Φ) 0 (Pi.single b X) (Pi.single b' X)) :
          V →ₗ[ℝ] W) := by
    simp only [complexFieldDeriv₂_apply, map_sum, map_smul, complexDerivMap_incl]
  rw [complexVertex₂_apply, h₁, h₂, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b' _ ↦ ?_
  rw [hd, ContinuousLinearMap.toLinearMap_add, map_add, smul_add]

end ComplexDeriv

/-! ### The derivatives of equivariant maps -/

/-- **A map equivariant near `x₀`**: `Φ(τ_g x) = ζ(g) Φ(x)` for every `g` and every `x` near `x₀`,
the vector-valued twin of `Representation.IsCovariantNear` (the configuration `U(B)` of the
translated field is the translated configuration near `B = 0`). -/
def _root_.Representation.IsEquivariantNear {G F Z : Type*} [Group G] [AddCommGroup F] [Module ℝ F]
    [TopologicalSpace F] [AddCommGroup Z] [Module ℝ Z] (τ : Representation ℝ G F)
    (ζ : Representation ℝ G Z) (Φ : F → Z) (x₀ : F) : Prop :=
  ∀ g, ∀ᶠ x in 𝓝 x₀, Φ (τ g x) = ζ g (Φ x)

section IsEquivariantNear

variable {G F Z : Type*} [Group G] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z] {τ : Representation ℝ G F}
  {ζ : Representation ℝ G Z} {Φ : F → Z}

/-- **The derivative at `0` of a map equivariant near `0` is equivariant**: `DΦ(0)[τ_g X] =
ζ(g) DΦ(0)[X]` (`ContinuousLinearEquiv.fderiv_apply_of_comp_eventuallyEq_comp`; no
differentiability is needed). -/
theorem _root_.Representation.IsEquivariantNear.fderiv_apply (h : τ.IsEquivariantNear ζ Φ 0)
    (g : G) (X : F) :
    fderiv ℝ Φ 0 (τ g X) = ζ g (fderiv ℝ Φ 0 X) := by
  have := ContinuousLinearEquiv.fderiv_apply_of_comp_eventuallyEq_comp
    (τ.toContinuousLinearEquiv g) (ζ.toContinuousLinearEquiv g) (f := Φ) (g := Φ) (x := 0)
    ((h g).mono fun x hx ↦ by simpa using hx) X
  simpa using this

/-- **The second derivative at `0` of a map equivariant near `0` is equivariant**:
`D²Φ(0)[τ_g X, τ_g Y] = ζ(g) D²Φ(0)[X, Y]`. -/
theorem _root_.Representation.IsEquivariantNear.fderiv_fderiv_apply
    (h : τ.IsEquivariantNear ζ Φ 0) (g : G) (X Y : F) :
    fderiv ℝ (fderiv ℝ Φ) 0 (τ g X) (τ g Y) = ζ g (fderiv ℝ (fderiv ℝ Φ) 0 X Y) := by
  have := ContinuousLinearEquiv.fderiv_fderiv_apply_of_comp_eventuallyEq_comp
    (τ.toContinuousLinearEquiv g) (ζ.toContinuousLinearEquiv g) (f := Φ) (g := Φ) (x := 0)
    ((h g).mono fun x hx ↦ by simpa using hx) X Y
  simpa using this

end IsEquivariantNear

section Equivariant

variable {β E Z Vz H : Type*} [Fintype β] [DecidableEq β] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [FiniteDimensional ℝ Z] [AddCommGroup Vz] [Module ℂ Vz] [AddCommGroup H] [AddAction H β]
  {ez : RealForm Z Vz} {ζ : Representation ℝ (Multiplicative H) Z}
  {σ : Representation ℂ (Multiplicative H) Vz} {Φ : (β → E) → Z}

/-- **The derivative of an equivariant map at a Bloch wave of `ψ` is a Bloch wave of `ψ`**: if
`Φ` is equivariant near `0` under the translations of the fields and `ζ`, and `σ` complexifies
`ζ`, then `Φ̃₁[w ⊗ X]` lies in the isotypic component of `ψ` with `w`
(`LinearMap.extendSingle_mem_isotypic`). -/
theorem complexFieldDeriv_mem_isotypic (hζ : ez.IsComplexification ζ σ)
    (hΦ : (translation ℝ E H β).IsEquivariantNear ζ Φ 0) (X : E) {ψ : AddChar H ℂ} {w : β → ℂ}
    (hw : w ∈ (translation ℂ ℂ H β).isotypic ψ) : complexFieldDeriv ez Φ X w ∈ σ.isotypic ψ :=
  LinearMap.extendSingle_mem_isotypic (fun g x ↦ by
    simp only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe, hΦ.fderiv_apply, hζ g]) X hw

/-- **The second derivative of an equivariant map at Bloch waves of `ψ` and `ψ'` is a Bloch wave
of `ψ + ψ'`** (`LinearMap.extendSingle₂_mem_isotypic`). -/
theorem complexFieldDeriv₂_mem_isotypic (hζ : ez.IsComplexification ζ σ)
    (hΦ : (translation ℝ E H β).IsEquivariantNear ζ Φ 0) (X : E) {ψ ψ' : AddChar H ℂ}
    {w w' : β → ℂ} (hw : w ∈ (translation ℂ ℂ H β).isotypic ψ)
    (hw' : w' ∈ (translation ℂ ℂ H β).isotypic ψ') :
    complexFieldDeriv₂ ez Φ X w w' ∈ σ.isotypic (ψ + ψ') :=
  LinearMap.extendSingle₂_mem_isotypic (fun g x y ↦ by
    simp [hΦ.fderiv_fderiv_apply, hζ g]) X hw hw'

end Equivariant

/-- The plane wave of `-q` is the conjugate character. -/
theorem planeWave_neg {d n : ℕ} [NeZero n] (q : Fin d → ZMod n) :
    planeWave (-q) = -planeWave q := by
  ext x
  simp [planeWave_apply, AddChar.neg_apply, neg_dotProduct]

/-- The plane wave of `0` is the trivial character `0`. -/
theorem planeWave_zero_eq_zero {d n : ℕ} [NeZero n] :
    planeWave (0 : Fin d → ZMod n) = 0 := by
  ext x
  simp

/-! ### The symbols of the derivatives of a map of the fields -/

section Taylor

attribute [local instance] AddAction.prodSnd

variable {Dz E Z' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [AddCommGroup Z'] [Module ℂ Z']
  {α : Type*} {K : α → ℕ} [∀ a, NeZero (K a)] {Yz Z : α → Type*}
  [∀ a, AddAction (Site (K a)) (Yz a)] [∀ a, NormedAddCommGroup (Z a)] [∀ a, NormedSpace ℝ (Z a)]

variable (l : Filter α) (cz : ∀ a, FundamentalChart (Site (K a)) Dz (Yz a))
  (ez : ∀ a, RealForm (Z a) (Yz a → Z'))

/-- **The Taylor coefficients of a map of the fields have symbols along `l`** (Supplement
`S-lem:top-taylor` (i): the coefficients `A_n` of `U(τ)` commute with the translations of
`T^{(k)}`; `S-sec:symbols`, "Symbols"): for maps `Φ_a` from the fields of the tori `(ℤ/K_a)^4` to
fields `z` on finer lattices with the fundamental charts `cz a`, the coefficients of first order at
the plane wave of `q` and at its conjugate are Bloch waves of `q` and `-q`, the coefficient of
second order at the pair is a Bloch wave of `0` (a field invariant under the translations), and
their values on the cell have symbols `φ₁(p)`, `φ₁'(p)`, `φ₂(p)` in the momentum `p` of `q`,
continuous off `p ≡ 0`, read through every coordinate of the values on the cell.

For a map covariant under the translations near `0` the coefficients are Bloch waves; the fields
`mem_isotypic`, `mem_isotypic'`, `mem_isotypic₂` record this. -/
structure HasTaylorSymbolsAlong (Φ : ∀ a, (Fin 4 × Site (K a) → E) → Z a)
    (φ₁ φ₁' : EuclideanSpace ℝ (Fin 4) → Fin 4 → E → Dz → Z')
    (φ₂ : EuclideanSpace ℝ (Fin 4) → Fin 4 → Fin 4 → E → Dz → Z') : Prop where
  /-- The coefficient of first order at the plane wave of `q` is a Bloch wave of `q`. -/
  mem_isotypic : ∀ a (q : Site (K a)) ν X, complexFieldDeriv (ez a) (Φ a) X
    (planeWaveField q (Pi.single ν 1)) ∈
      (translation ℂ Z' (Site (K a)) (Yz a)).isotypic (planeWave q)
  /-- The coefficient of first order at the conjugate plane wave is a Bloch wave of `-q`. -/
  mem_isotypic' : ∀ a (q : Site (K a)) μ X, complexFieldDeriv (ez a) (Φ a) X
    (star (planeWaveField q (Pi.single μ 1))) ∈
      (translation ℂ Z' (Site (K a)) (Yz a)).isotypic (planeWave (-q))
  /-- The coefficient of second order at the pair is a Bloch wave of `0`. -/
  mem_isotypic₂ : ∀ a (q : Site (K a)) μ ν X, complexFieldDeriv₂ (ez a) (Φ a) X
    (star (planeWaveField q (Pi.single μ 1))) (planeWaveField q (Pi.single ν 1)) ∈
      (translation ℂ Z' (Site (K a)) (Yz a)).isotypic (planeWave 0)
  /-- The values on the cell of the coefficient of first order have the symbol `φ₁`. -/
  symbol₁ : ∀ ν X (ℓ : Module.Dual ℂ (Dz → Z')), IsTorusSymbolAlong l K ∅
    (fun a _ q ↦ ℓ (blochRestrict ℂ (cz a) (complexFieldDeriv (ez a) (Φ a) X
      (planeWaveField q (Pi.single ν 1))))) fun _ p ↦ ℓ (φ₁ p ν X)
  /-- The values on the cell of the coefficient at the conjugate plane wave have the symbol
  `φ₁'`. -/
  symbol₁' : ∀ μ X (ℓ : Module.Dual ℂ (Dz → Z')), IsTorusSymbolAlong l K ∅
    (fun a _ q ↦ ℓ (blochRestrict ℂ (cz a) (complexFieldDeriv (ez a) (Φ a) X
      (star (planeWaveField q (Pi.single μ 1)))))) fun _ p ↦ ℓ (φ₁' p μ X)
  /-- The values on the cell of the coefficient of second order have the symbol `φ₂`. -/
  symbol₂ : ∀ μ ν X (ℓ : Module.Dual ℂ (Dz → Z')), IsTorusSymbolAlong l K ∅
    (fun a _ q ↦ ℓ (blochRestrict ℂ (cz a) (complexFieldDeriv₂ (ez a) (Φ a) X
      (star (planeWaveField q (Pi.single μ 1))) (planeWaveField q (Pi.single ν 1)))))
      fun _ p ↦ ℓ (φ₂ p μ ν X)

variable {l cz ez}

/-- **The derivatives of an equivariant map have symbols when their values on the cell do**: for
maps `Φ_a` equivariant near `0` under the translations of the fields and representations `ζ_a`
complexified to the translations of the complex fields `z`, the derivatives at the plane waves are
Bloch waves (`complexFieldDeriv_mem_isotypic`, `complexFieldDeriv₂_mem_isotypic`,
`planeWaveField_mem_isotypic`, `star_planeWaveField_mem_isotypic`), so the symbols of their values
on the cell are all `HasTaylorSymbolsAlong` asks. -/
theorem HasTaylorSymbolsAlong.of_isEquivariantNear [FiniteDimensional ℝ E]
    [∀ a, FiniteDimensional ℝ (Z a)] {Φ : ∀ a, (Fin 4 × Site (K a) → E) → Z a}
    {ζ : ∀ a, Representation ℝ (Multiplicative (Site (K a))) (Z a)}
    (hζ : ∀ a, (ez a).IsComplexification (ζ a) (translation ℂ Z' (Site (K a)) (Yz a)))
    (hΦ : ∀ a, (translation ℝ E (Site (K a)) (Fin 4 × Site (K a))).IsEquivariantNear (ζ a) (Φ a) 0)
    {φ₁ φ₁' : EuclideanSpace ℝ (Fin 4) → Fin 4 → E → Dz → Z'}
    {φ₂ : EuclideanSpace ℝ (Fin 4) → Fin 4 → Fin 4 → E → Dz → Z'}
    (h₁ : ∀ ν X (ℓ : Module.Dual ℂ (Dz → Z')), IsTorusSymbolAlong l K ∅
      (fun a _ q ↦ ℓ (blochRestrict ℂ (cz a) (complexFieldDeriv (ez a) (Φ a) X
        (planeWaveField q (Pi.single ν 1))))) fun _ p ↦ ℓ (φ₁ p ν X))
    (h₁' : ∀ μ X (ℓ : Module.Dual ℂ (Dz → Z')), IsTorusSymbolAlong l K ∅
      (fun a _ q ↦ ℓ (blochRestrict ℂ (cz a) (complexFieldDeriv (ez a) (Φ a) X
        (star (planeWaveField q (Pi.single μ 1)))))) fun _ p ↦ ℓ (φ₁' p μ X))
    (h₂ : ∀ μ ν X (ℓ : Module.Dual ℂ (Dz → Z')), IsTorusSymbolAlong l K ∅
      (fun a _ q ↦ ℓ (blochRestrict ℂ (cz a) (complexFieldDeriv₂ (ez a) (Φ a) X
        (star (planeWaveField q (Pi.single μ 1))) (planeWaveField q (Pi.single ν 1)))))
        fun _ p ↦ ℓ (φ₂ p μ ν X)) :
    HasTaylorSymbolsAlong l cz ez Φ φ₁ φ₁' φ₂ where
  mem_isotypic a q _ X :=
    complexFieldDeriv_mem_isotypic (hζ a) (hΦ a) X (planeWaveField_mem_isotypic q _)
  mem_isotypic' a q _ X := by
    rw [planeWave_neg]
    exact complexFieldDeriv_mem_isotypic (hζ a) (hΦ a) X (star_planeWaveField_mem_isotypic q _)
  mem_isotypic₂ a q μ ν X := by
    have := complexFieldDeriv₂_mem_isotypic (hζ a) (hΦ a) X
      (star_planeWaveField_mem_isotypic q (Pi.single μ 1))
      (planeWaveField_mem_isotypic q (Pi.single ν 1))
    rwa [neg_add_cancel, ← planeWave_zero_eq_zero] at this
  symbol₁ := h₁
  symbol₁' := h₁'
  symbol₂ := h₂

end Taylor

/-! ### The symbols of the vertices at the Bloch waves -/

section Symbols

attribute [local instance] AddAction.prodSnd

variable {D D' Dz E V' W' Z' : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [AddCommGroup V'] [Module ℂ V'] [AddCommGroup W'] [Module ℂ W'] [AddCommGroup Z'] [Module ℂ Z']
  {α : Type*} {K : α → ℕ} [∀ a, NeZero (K a)] {Y Y' Yz V W Z : α → Type*}
  [∀ a, AddAction (Site (K a)) (Y a)] [∀ a, AddAction (Site (K a)) (Y' a)]
  [∀ a, AddAction (Site (K a)) (Yz a)]
  [∀ a, NormedAddCommGroup (V a)] [∀ a, NormedSpace ℝ (V a)] [∀ a, NormedAddCommGroup (W a)]
  [∀ a, NormedSpace ℝ (W a)] [∀ a, NormedAddCommGroup (Z a)] [∀ a, NormedSpace ℝ (Z a)]

variable (l : Filter α) (c : ∀ a, FundamentalChart (Site (K a)) D (Y a))
  (c' : ∀ a, FundamentalChart (Site (K a)) D' (Y' a))
  (cz : ∀ a, FundamentalChart (Site (K a)) Dz (Yz a))
  (e : ∀ a, RealForm (V a) (Y a → V')) (e' : ∀ a, RealForm (W a) (Y' a → W'))
  (ez : ∀ a, RealForm (Z a) (Yz a → Z'))

/-- **The vertices of a family of maps of a field `z` at the Bloch waves have symbols along `l`**
(Supplement `S-sec:symbols`, "Symbols", `S-eq:vertex-symbols`): the fibres at the plane wave of
`q'` of the derivative of first order of `G_a(q)` at `0`, at the Bloch waves of `q`, `-q` and `0`
with the values `u` on the cell, and of the derivative of second order at the Bloch waves of `-q`
and `q`, have symbols linear in the values on the cell:

* `g₁(p', p) u` at the Bloch waves of `q`, singular at `p' ≡ 0, -p`;
* `g₁'(p', p) u` at the Bloch waves of `-q`, singular at `p' ≡ 0, p`;
* `g₁₀(p') u` at the Bloch waves of `0`, singular at `p' ≡ 0`;
* `g₂(p', p) u u'` for the second derivative, singular at `p' ≡ 0, ±p`.

For the bond-local stencils of the fine lattice (`IsBondLocalStencil`), read in charts of a
coarser lattice affine in integer coordinates, such as the charts of the tower, the symbols are
trigonometric polynomials, produced by `hasBlochVertexSymbolsAlong_of_isBondLocalStencil`
(`Core/StencilBlochVertices.lean`). -/
structure HasBlochVertexSymbolsAlong [TopologicalSpace ((D → V') →ₗ[ℂ] (D' → W'))]
    (G : ∀ a, Site (K a) → Z a → V a →L[ℝ] W a)
    (g₁ g₁' : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) →
      (Dz → Z') →ₗ[ℂ] (D → V') →ₗ[ℂ] (D' → W'))
    (g₁₀ : EuclideanSpace ℝ (Fin 4) → (Dz → Z') →ₗ[ℂ] (D → V') →ₗ[ℂ] (D' → W'))
    (g₂ : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) →
      (Dz → Z') →ₗ[ℂ] (Dz → Z') →ₗ[ℂ] (D → V') →ₗ[ℂ] (D' → W')) : Prop where
  /-- The vertices at the Bloch waves of `q` have the symbols `g₁`. -/
  vertex : ∀ u, IsTorusSymbolAlong l K {0, 1} (fun a q' q ↦ blochFibre (c a) (c' a) (planeWave q')
    (complexDerivMap (ez a) (e a) (e' a) (G a q) (blochWave (cz a) (planeWave q) u)))
      fun p' p ↦ g₁ p' p u
  /-- The vertices at the Bloch waves of `-q` have the symbols `g₁'`. -/
  vertex' : ∀ u, IsTorusSymbolAlong l K {-1, 0} (fun a q' q ↦ blochFibre (c a) (c' a)
    (planeWave q') (complexDerivMap (ez a) (e a) (e' a) (G a q)
      (blochWave (cz a) (planeWave (-q)) u))) fun p' p ↦ g₁' p' p u
  /-- The vertices at the Bloch waves of `0` have the symbols `g₁₀`. -/
  vertex₀ : ∀ u, IsTorusSymbolAlong l K {0} (fun a q' q ↦ blochFibre (c a) (c' a) (planeWave q')
    (complexDerivMap (ez a) (e a) (e' a) (G a q) (blochWave (cz a) (planeWave 0) u)))
      fun p' _ ↦ g₁₀ p' u
  /-- The vertices of second order at the Bloch waves of `-q` and `q` have the symbols `g₂`. -/
  vertex₂ : ∀ u u', IsTorusSymbolAlong l K {-1, 0, 1} (fun a q' q ↦ blochFibre (c a) (c' a)
    (planeWave q') (complexDeriv₂Map (ez a) (e a) (e' a) (G a q)
      (blochWave (cz a) (planeWave (-q)) u) (blochWave (cz a) (planeWave q) u')))
      fun p' p ↦ g₂ p' p u u'

variable {l c c' cz e e' ez}

/-- **The chain rule for the symbols of the vertices** (Supplement `S-sec:symbols`, "Symbols",
`S-eq:vertex-symbols`, `S-lem:top-taylor`): if the families `A_a(q)` agree near `0` with the
composites `b ↦ G_a(q)(Φ_a(b))` of families `G_a(q)` of maps of the fields `z` and of maps `Φ_a`
of the fields, `Φ_a(0) = 0`, both of class `C²` at `0`, whose vertices at the Bloch waves and
whose Taylor coefficients have symbols, then the vertices of `A` have the symbols

* `s₁(p', p)_ν X = g₁(p', p)[φ₁(p)_ν X]`, `s₁'(p', p)_μ X = g₁'(p', p)[φ₁'(p)_μ X]`,
* `s₂(p', p)_{μν} X = g₂(p', p)[φ₁'(p)_μ X, φ₁(p)_ν X] + g₁₀(p')[φ₂(p)_{μν} X]`:

the vertices of the composite are those of `G` at the derivatives of `Φ`
(`complexVertex_comp_complexFieldDeriv`, `complexVertex₂_comp_complexFieldDeriv`), which are Bloch
waves, and the symbols are linear in their values on the cell
(`IsTorusSymbolAlong.linearMap_apply`, `IsTorusSymbolAlong.linearMap_apply₂`). -/
theorem HasBlochVertexSymbolsAlong.hasVertexSymbolsAlong_comp [Finite Dz] [Module.Finite ℂ Z']
    [TopologicalSpace ((D → V') →ₗ[ℂ] (D' → W'))] [IsModuleTopology ℂ ((D → V') →ₗ[ℂ] (D' → W'))]
    {G : ∀ a, Site (K a) → Z a → V a →L[ℝ] W a}
    {g₁ g₁' : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) →
      (Dz → Z') →ₗ[ℂ] (D → V') →ₗ[ℂ] (D' → W')}
    {g₁₀ : EuclideanSpace ℝ (Fin 4) → (Dz → Z') →ₗ[ℂ] (D → V') →ₗ[ℂ] (D' → W')}
    {g₂ : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) →
      (Dz → Z') →ₗ[ℂ] (Dz → Z') →ₗ[ℂ] (D → V') →ₗ[ℂ] (D' → W')}
    (hG : HasBlochVertexSymbolsAlong l c c' cz e e' ez G g₁ g₁' g₁₀ g₂)
    {Φ : ∀ a, (Fin 4 × Site (K a) → E) → Z a}
    {φ₁ φ₁' : EuclideanSpace ℝ (Fin 4) → Fin 4 → E → Dz → Z'}
    {φ₂ : EuclideanSpace ℝ (Fin 4) → Fin 4 → Fin 4 → E → Dz → Z'}
    (hΦ : HasTaylorSymbolsAlong l cz ez Φ φ₁ φ₁' φ₂)
    {A : ∀ a, Site (K a) → (Fin 4 × Site (K a) → E) → V a →L[ℝ] W a}
    (hA : ∀ a q, A a q =ᶠ[𝓝 0] fun b ↦ G a q (Φ a b)) (hG₂ : ∀ a q, ContDiffAt ℝ 2 (G a q) 0)
    (hΦ₂ : ∀ a, ContDiffAt ℝ 2 (Φ a) 0) (hΦ₀ : ∀ a, Φ a 0 = 0) :
    HasVertexSymbolsAlong l c c' e e' A (fun p' p ν X ↦ g₁ p' p (φ₁ p ν X))
      (fun p' p μ X ↦ g₁' p' p (φ₁' p μ X))
      (fun p' p μ ν X ↦ g₂ p' p (φ₁' p μ X) (φ₁ p ν X) + g₁₀ p' (φ₂ p μ ν X)) where
  vertex ν X := by
    refine (IsTorusSymbolAlong.linearMap_apply
      (L := fun a q' q ↦ blochFibreWaveₗ (c a) (c' a) (cz a) (planeWave q') (planeWave q)
        (complexDerivMap (ez a) (e a) (e' a) (G a q))) hG.vertex
      fun ℓ ↦ (hΦ.symbol₁ ν X ℓ).mono (Finset.empty_subset _)).congr (fun a q' q ↦ ?_)
      fun _ _ ↦ rfl
    rw [blochFibreWaveₗ_apply, blochWave_blochRestrict _ _ (hΦ.mem_isotypic a q ν X),
      ← complexVertex_comp_complexFieldDeriv (ez a) (e a) (e' a) (hA a q)
        ((hG₂ a q).differentiableAt (by norm_num)) ((hΦ₂ a).differentiableAt (by norm_num))
        (hΦ₀ a)]
  vertex' μ X := by
    refine (IsTorusSymbolAlong.linearMap_apply
      (L := fun a q' q ↦ blochFibreWaveₗ (c a) (c' a) (cz a) (planeWave q') (planeWave (-q))
        (complexDerivMap (ez a) (e a) (e' a) (G a q))) hG.vertex'
      fun ℓ ↦ (hΦ.symbol₁' μ X ℓ).mono (Finset.empty_subset _)).congr (fun a q' q ↦ ?_)
      fun _ _ ↦ rfl
    rw [blochFibreWaveₗ_apply, blochWave_blochRestrict _ _ (hΦ.mem_isotypic' a q μ X),
      ← complexVertex_comp_complexFieldDeriv (ez a) (e a) (e' a) (hA a q)
        ((hG₂ a q).differentiableAt (by norm_num)) ((hΦ₂ a).differentiableAt (by norm_num))
        (hΦ₀ a)]
  vertex₂ μ ν X := by
    have h₂ := IsTorusSymbolAlong.linearMap_apply₂
      (L := fun a q' q ↦ (blochFibreWaveₗ (c a) (c' a) (cz a) (planeWave q') (planeWave q)) ∘ₗ
        (complexDeriv₂Map (ez a) (e a) (e' a) (G a q)) ∘ₗ blochWave (cz a) (planeWave (-q)))
      hG.vertex₂ (fun ℓ ↦ (hΦ.symbol₁' μ X ℓ).mono (Finset.empty_subset _))
      fun ℓ ↦ (hΦ.symbol₁ ν X ℓ).mono (Finset.empty_subset _)
    have h₁ := IsTorusSymbolAlong.linearMap_apply
      (L := fun a q' q ↦ blochFibreWaveₗ (c a) (c' a) (cz a) (planeWave q') (planeWave 0)
        (complexDerivMap (ez a) (e a) (e' a) (G a q)))
      (fun u ↦ (hG.vertex₀ u).mono (S' := {-1, 0, 1}) (by decide))
      fun ℓ ↦ (hΦ.symbol₂ μ ν X ℓ).mono (Finset.empty_subset _)
    have : ContinuousAdd ((D → V') →ₗ[ℂ] (D' → W')) := IsModuleTopology.toContinuousAdd ℂ _
    refine (h₂.add h₁).congr (fun a q' q ↦ ?_) fun _ _ ↦ rfl
    simp only [LinearMap.comp_apply, blochFibreWaveₗ_apply]
    rw [blochWave_blochRestrict _ _ (hΦ.mem_isotypic' a q μ X),
      blochWave_blochRestrict _ _ (hΦ.mem_isotypic a q ν X),
      blochWave_blochRestrict _ _ (hΦ.mem_isotypic₂ a q μ ν X), ← blochFibre_add,
      ← complexVertex₂_comp_complexFieldDeriv (ez a) (e a) (e' a) (hA a q) (hG₂ a q) (hΦ₂ a)
        (hΦ₀ a)]

end Symbols

end CoreLean.WilsonLoop
