import CoreLean.WilsonLoop.Core.BilinearBlochSymbol
import CoreLean.WilsonLoop.Core.StencilBlochVertices

/-!
# Bond-local maps and the bilinear symbols of their second derivatives

Supplement `S-sec:symbols` ("Symbols": the maps are local, with coefficients which are functions of
the configuration near the site), `S-lem:top-taylor` (i).  The maps of the fields whose second
derivatives enter the equations of the logarithm `Φ` of the configuration in the Landau gauge (the
gradient of the action, the logarithm of the relative average, the Landau gauge
`D(e^{iz})ᵀ z`) are **bond-local maps**: their value at the point `(y, d')` is a fixed function
`C_{d'}` of the field `b` on finitely many bonds near `y`,

`F(b)(y, d') = C_{d'}(b(κ_1, ι(y) + w_1), …, b(κ_J, ι(y) + w_J))`,

read at the image `ι(y)` of `y` under a decimation `ι` from the torus of the values to that of the
bonds (`IsDecimatedBondLocalMap`): `ι = id` for the maps of the fine lattice, `ι(y) = L y` for the
average to a coarse lattice.  This is the vector-valued analogue of the decimated bond-local
stencils (`IsBondLocalStencil`, Core/BondStencilVertices.lean): `F(b)` is the stencil `A(b)` of
multiplication by `C_{d'}(…)` applied to the constant field `1`.

The second derivative of `F` at `0`, extended to the complex fields, is read on the cells of a
coarser lattice `(ℤ/K)^4` whose translations act through charts affine in integer coordinates
(`FundamentalChart.IsAffineIntOver`), as the charts of the tower of the chain are.  At the Bloch
waves of `-q` and `q` with the values `u`, `u'` on the cell it is a Bloch wave of `0` whose values
on the cell are, on the large tori,

`f₂(p)[u, u'](b') = C̃²_{π'(b')}[S(-p) u (b'), S(p) u' (b')]`,

`C̃²` the complex second derivative of the coefficient at `0` (`complexFDeriv₂`) and `S(p)` the
values of the Bloch wave of momentum `p` at the slots (`stencilSlots`): a trigonometric polynomial
in `p`, the same on all the large tori (`bondMapSymbol₂`,
`hasBlochSymbol₂Along_complexFDeriv₂_of_isDecimatedBondLocalMap`).

## Main definitions

* `IsDecimatedBondLocalMap c' ι κ w C F`: the map `F` reads the field `b` at the slots
  `(κ_j, ι(y) + w_j)` through the coefficients `C_{d'}`.
* `bondMapContract₂ eE e₀' π' C`: the contraction of the second derivatives of the coefficients at
  the values on the slots.
* `bondMapSymbol₂ eE e₀' π' C S p`: the bilinear symbol, with the reading `S` of the slots.

## Main statements

* `continuous_bondMapSymbol₂_apply`, `bondMapSymbol₂_add_of_mem_cubicLattice`: the symbol is
  continuous and periodic.
* `eventually_blochRestrict_complexFDeriv₂_eq_bondMapSymbol₂` (**sorried**): on the large tori the
  values on the cell of the second derivative at the Bloch waves are the symbol.  Its proof is the
  case `q' = 0` of the explicit fibres of the vertices of a decimated bond-local stencil, read at
  the stencil of multiplication by the coefficients.
* `hasBlochSymbol₂Along_complexFDeriv₂_of_isDecimatedBondLocalMap`: the second derivatives of a
  family of bond-local maps have the bilinear symbol `bondMapSymbol₂` (`HasBlochSymbol₂Along`).

## References

* Supplement (`BALABAN_SUPPLEMENT.tex`) `S-sec:symbols` ("Symbols"), `S-lem:top-taylor` (i),
  `S-eq:vertex-symbols`.
-/

open AddAction Filter Function Representation
open scoped Topology LinearMap.ModuleTopology

noncomputable section

namespace CoreLean.WilsonLoop

/-! ### Bond-local maps -/

section Def

variable {D' J E W₀ : Type*} [NormedAddCommGroup W₀] {n n' : ℕ} {Y' : Type*}
  [AddAction (Site n') Y']

/-- **A decimated bond-local map** (Supplement `S-sec:symbols`, "Symbols": the maps are local,
functions of the configuration near the site): a map `F` from the fields `b` on the bonds of a
torus `(ℤ/n)^4` to the fields `Y' → W₀` of a torus `(ℤ/n')^4` which on the fundamental chart `c'`
reads `F(b)(y, d') = C_{d'}(b(κ_j, ι(y) + w_j))_j`: the coefficients `C_{d'}` of the field `b` at
the slots `(κ_j, x + w_j)`, the bonds of direction `κ_j` at the offsets `w_j`, read at the image
`x = ι(y)` of `y` under a decimation `ι`.  It is the vector-valued analogue of
`IsBondLocalStencil`. -/
def IsDecimatedBondLocalMap (c' : FundamentalChart (Site n') D' Y') (ι : Site n' → Site n)
    (κ : J → Fin 4) (w : J → Fin 4 → ℤ) (C : D' → (J → E) → W₀)
    (F : (Fin 4 × Site n → E) → PiLp 2 (fun _ : Y' ↦ W₀)) : Prop :=
  ∀ b y d', (F b).ofLp (c'.equiv (y, d')) = C d' fun j ↦ b (κ j, ι y + fun i ↦ (w j i : ZMod n))

end Def

/-! ### The bilinear symbol -/

section Symbol

variable {Dz Dc' D' J E E' W₀ W' : Type*} [Fintype J] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [AddCommGroup E'] [Module ℂ E'] [NormedAddCommGroup W₀] [NormedSpace ℝ W₀] [AddCommGroup W']
  [Module ℂ W'] (eE : RealForm E E') (e₀' : RealForm W₀ W') (π' : Dc' → D')
  (C : D' → (J → E) → W₀)

/-- **The contraction of the second derivatives of the coefficients of a bond-local map**: the
values `Z`, `Z'` on the slots give `b' ↦ C̃²_{π'(b')}[Z(b'), Z'(b')]`, `C̃²` the complex second
derivative at `0` (`complexFDeriv₂`). -/
def bondMapContract₂ : (Dc' → J → E') →ₗ[ℂ] (Dc' → J → E') →ₗ[ℂ] (Dc' → W') :=
  LinearMap.mk₂ ℂ (fun Z Z' b' ↦ complexFDeriv₂ (RealForm.pi fun _ : J ↦ eE) e₀' (C (π' b'))
      (Z b') (Z' b'))
    (fun _ _ _ ↦ funext fun _ ↦ by simp)
    (fun _ _ _ ↦ funext fun _ ↦ by simp)
    (fun _ _ _ ↦ funext fun _ ↦ by simp)
    (fun _ _ _ ↦ funext fun _ ↦ by simp)

@[simp]
theorem bondMapContract₂_apply (Z Z' : Dc' → J → E') (b' : Dc') :
    bondMapContract₂ eE e₀' π' C Z Z' b' =
      complexFDeriv₂ (RealForm.pi fun _ : J ↦ eE) e₀' (C (π' b')) (Z b') (Z' b') :=
  rfl

variable (S : EuclideanSpace ℝ (Fin 4) → (Dz → E') →ₗ[ℂ] (Dc' → J → E'))

/-- **The bilinear symbol of the second derivative of a bond-local map** at the Bloch waves of
`-q` and `q`, with the reading `S(p)` of the values of the Bloch waves at the slots:
`f₂(p)[u, u'](b') = C̃²_{π'(b')}[S(-p) u (b'), S(p) u' (b')]`.  For a map read on the cells of a
coarse lattice the reading is `stencilSlots`
(`eventually_blochRestrict_complexFDeriv₂_eq_bondMapSymbol₂`). -/
def bondMapSymbol₂ (p : EuclideanSpace ℝ (Fin 4)) :
    (Dz → E') →ₗ[ℂ] (Dz → E') →ₗ[ℂ] (Dc' → W') :=
  (bondMapContract₂ eE e₀' π' C).compl₁₂ (S (-p)) (S p)

theorem bondMapSymbol₂_apply (p : EuclideanSpace ℝ (Fin 4)) (u u' : Dz → E') :
    bondMapSymbol₂ eE e₀' π' C S p u u' = bondMapContract₂ eE e₀' π' C (S (-p) u) (S p u') :=
  rfl

/-- **The bilinear symbol is periodic** when the reading of the slots is. -/
theorem bondMapSymbol₂_add_of_mem_cubicLattice
    (hS : ∀ ℓ ∈ EuclideanSpace.cubicLattice (Fin 4) Real.pi, ∀ p, S (p + ℓ) = S p)
    {ℓ : EuclideanSpace ℝ (Fin 4)} (hℓ : ℓ ∈ EuclideanSpace.cubicLattice (Fin 4) Real.pi)
    (p : EuclideanSpace ℝ (Fin 4)) :
    bondMapSymbol₂ eE e₀' π' C S (p + ℓ) = bondMapSymbol₂ eE e₀' π' C S p := by
  simp only [bondMapSymbol₂, neg_add, hS _ (neg_mem hℓ), hS _ hℓ]

/-- **The bilinear symbol is continuous** when the reading of the slots is: its coordinates are
bilinear in the two readings, which take their values in a finite-dimensional space. -/
theorem continuous_bondMapSymbol₂_apply [Finite Dz] [Finite Dc']
    [FiniteDimensional ℂ E'] (hS : Continuous S) (u u' : Dz → E')
    (ℓ : Module.Dual ℂ (Dc' → W')) :
    Continuous fun p ↦ ℓ (bondMapSymbol₂ eE e₀' π' C S p u u') := by
  have h := IsModuleTopology.continuous_bilinear_of_finite_left
    (((bondMapContract₂ eE e₀' π' C).compl₁₂ (LinearMap.applyₗ u)
      (LinearMap.applyₗ u')).compr₂ ℓ)
  refine (h.comp ((hS.comp continuous_neg).prodMk hS)).congr fun p ↦ ?_
  simp only [comp_apply, LinearMap.compr₂_apply, LinearMap.compl₁₂_apply,
    LinearMap.applyₗ_apply_apply, bondMapSymbol₂_apply]

end Symbol

/-! ### The bilinear symbols of the second derivatives -/

section Main

attribute [local instance] AddAction.prodSnd

variable {α : Type*} {l : Filter α} {K N N' : α → ℕ} [∀ a, NeZero (K a)] [∀ a, NeZero (N a)]
  [∀ a, NeZero (N' a)] {Dc' D' Dz J E E' W₀ W' : Type*} [Fintype Dz] [Fintype J] [Finite Dc']
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [AddCommGroup E']
  [Module ℂ E'] [FiniteDimensional ℂ E'] [NormedAddCommGroup W₀] [NormedSpace ℝ W₀]
  [AddCommGroup W'] [Module ℂ W'] {Y' : α → Type*} [∀ a, Fintype (Y' a)]
  [∀ a, AddAction (Site (K a)) (Y' a)] [∀ a, AddAction (Site (N' a)) (Y' a)]
  [∀ a, AddAction (Site (K a)) (Site (N a))]

/-- **The second derivative of a bond-local map at the Bloch waves, read on a cell** (Supplement
`S-sec:symbols`, "Symbols"; **sorried**): on the tori `(ℤ/N_a)^4` of the bonds, `N_a = s_z K_a`,
`K_a → ∞`, let `F_a` be, eventually along `l`, bond-local maps with fixed slots and coefficients
of class `C²` at `0` (`IsDecimatedBondLocalMap`) in the fine chart `c'f` of the target torus
`(ℤ/N'_a)^4`, read on the bonds through decimations `ι_a` which map, eventually along `l`, the
residue of `z ∈ ℤ⁴` to that of `L z`, and let the charts `c'`, `cz` of the translations of the
coarse tori on the values and on the bonds be affine over the fine charts
(`FundamentalChart.IsAffineIntOver`).  Then on the
large tori the values on the cell of `F̃₂[ψ_{-q} u, ψ_q u']` are `bondMapSymbol₂` at the momentum
of `q`, with the values of the Bloch waves at the slots `(κ_j, L o'(b') + w_j)` (`stencilSlots`).

The planned proof: `F_a(b)` is the decimated bond-local stencil of multiplication by the
coefficients applied to the constant field `1`, a Bloch wave of the trivial character, and the
values on the cell are the fibre at `q' = 0` of its vertex of second order, given explicitly on
the large tori at every pair of labels by the fibres of the vertices of decimated bond-local
stencils; `HasBlochVertexSymbolsAlong` gives them only at `q' ∉ ℤq`, so the explicit form is
needed. -/
theorem eventually_blochRestrict_complexFDeriv₂_eq_bondMapSymbol₂ (hK : Tendsto K l atTop)
    {sz s' L : ℕ} (hN : ∀ a, sz * K a = N a)
    {c'f : ∀ a, FundamentalChart (Site (N' a)) D' (Y' a)}
    {c' : ∀ a, FundamentalChart (Site (K a)) Dc' (Y' a)}
    {cz : ∀ a, FundamentalChart (Site (K a)) Dz (Fin 4 × Site (N a))}
    {o' : Dc' → Fin 4 → ℤ} {π' : Dc' → D'} {oz : Dz → Fin 4 → ℤ} {πz : Dz → Fin 4 × Unit}
    (hc' : ∀ a, (c' a).IsAffineIntOver (c'f a) s' o' π')
    (hcz : ∀ a, (cz a).IsAffineIntOver
      ((AddAction.FundamentalChart.self (Site (N a))).prodSnd (Fin 4)) sz oz πz)
    {ι : ∀ a, Site (N' a) → Site (N a)}
    (hι : ∀ᶠ a in l, ∀ z : Fin 4 → ℤ,
      ι a (fun μ ↦ (z μ : ZMod (N' a))) = fun μ ↦ ((L * z μ : ℤ) : ZMod (N a)))
    {κ : J → Fin 4} {w : J → Fin 4 → ℤ} {C : D' → (J → E) → W₀}
    (hC : ∀ d', ContDiffAt ℝ 2 (C d') 0)
    {F : ∀ a, (Fin 4 × Site (N a) → E) → PiLp 2 (fun _ : Y' a ↦ W₀)}
    (hF : ∀ᶠ a in l, IsDecimatedBondLocalMap (c'f a) (ι a) κ w C (F a))
    (eE : RealForm E E') (e₀' : RealForm W₀ W') :
    ∀ᶠ a in l, ∀ (q : Site (K a)) (u u' : Dz → E'),
      blochRestrict ℂ (c' a) (complexFDeriv₂ (RealForm.pi fun _ : Fin 4 × Site (N a) ↦ eE)
        (RealForm.piLp (fun _ : Y' a ↦ e₀') 2) (F a) (blochWave (cz a) (planeWave (-q)) u)
          (blochWave (cz a) (planeWave q) u')) =
        bondMapSymbol₂ eE e₀' π' C (stencilSlots sz oz πz (fun b' μ ↦ L * o' b' μ) κ w)
          (torusMomentum q) u u' := by
  -- the planned route: the explicit fibres of the vertices of decimated bond-local stencils at
  -- every pair of labels, read at `q' = 0`
  have _ := @hasBlochVertexFibresAlong_of_isDecimatedBondLocalStencil.{0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0}
  sorry

/-- **The second derivatives of bond-local maps have bilinear symbols** (Supplement
`S-sec:symbols`, "Symbols", `S-lem:top-taylor` (i)): under the hypotheses of
`eventually_blochRestrict_complexFDeriv₂_eq_bondMapSymbol₂`, the complex second derivatives at `0`
of a family of decimated bond-local maps have the bilinear symbol `bondMapSymbol₂` at the Bloch
waves of `-q` and `q` (`HasBlochSymbol₂Along`), a continuous periodic trigonometric polynomial
(`continuous_bondMapSymbol₂_apply`, `bondMapSymbol₂_add_of_mem_cubicLattice`). -/
theorem hasBlochSymbol₂Along_complexFDeriv₂_of_isDecimatedBondLocalMap (hK : Tendsto K l atTop)
    {sz s' L : ℕ} (hN : ∀ a, sz * K a = N a)
    {c'f : ∀ a, FundamentalChart (Site (N' a)) D' (Y' a)}
    {c' : ∀ a, FundamentalChart (Site (K a)) Dc' (Y' a)}
    {cz : ∀ a, FundamentalChart (Site (K a)) Dz (Fin 4 × Site (N a))}
    {o' : Dc' → Fin 4 → ℤ} {π' : Dc' → D'} {oz : Dz → Fin 4 → ℤ} {πz : Dz → Fin 4 × Unit}
    (hc' : ∀ a, (c' a).IsAffineIntOver (c'f a) s' o' π')
    (hcz : ∀ a, (cz a).IsAffineIntOver
      ((AddAction.FundamentalChart.self (Site (N a))).prodSnd (Fin 4)) sz oz πz)
    {ι : ∀ a, Site (N' a) → Site (N a)}
    (hι : ∀ᶠ a in l, ∀ z : Fin 4 → ℤ,
      ι a (fun μ ↦ (z μ : ZMod (N' a))) = fun μ ↦ ((L * z μ : ℤ) : ZMod (N a)))
    {κ : J → Fin 4} {w : J → Fin 4 → ℤ} {C : D' → (J → E) → W₀}
    (hC : ∀ d', ContDiffAt ℝ 2 (C d') 0)
    {F : ∀ a, (Fin 4 × Site (N a) → E) → PiLp 2 (fun _ : Y' a ↦ W₀)}
    (hF : ∀ᶠ a in l, IsDecimatedBondLocalMap (c'f a) (ι a) κ w C (F a))
    (eE : RealForm E E') (e₀' : RealForm W₀ W') :
    HasBlochSymbol₂Along l cz c'
      (fun a ↦ complexFDeriv₂ (RealForm.pi fun _ : Fin 4 × Site (N a) ↦ eE)
        (RealForm.piLp (fun _ : Y' a ↦ e₀') 2) (F a))
      (bondMapSymbol₂ eE e₀' π' C (stencilSlots sz oz πz (fun b' μ ↦ L * o' b' μ) κ w)) :=
  HasBlochSymbol₂Along.of_eventually_eq l cz c'
    (eventually_blochRestrict_complexFDeriv₂_eq_bondMapSymbol₂ hK hN hc' hcz hι hC hF eE e₀')
    (fun _ hℓ p ↦ bondMapSymbol₂_add_of_mem_cubicLattice eE e₀' π' C _
      (fun _ hℓ' p ↦ stencilSlots_add_of_mem_cubicLattice _ _ _ _ _ _ p hℓ') hℓ p)
    fun u u' ℓ ↦ (continuous_bondMapSymbol₂_apply eE e₀' π' C _
      (continuous_stencilSlots sz (oz := oz) (πz := πz) (o' := fun b' μ ↦ L * o' b' μ) κ w) u u'
        ℓ).continuousOn

end Main

end CoreLean.WilsonLoop
