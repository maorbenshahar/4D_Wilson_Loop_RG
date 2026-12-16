import CoreLean.WilsonLoop.Core.BareSchurHessianSandwich
import CoreLean.WilsonLoop.Core.MomentumMonomial
import CoreLean.WilsonLoop.Core.SymbolsAtOneBounds

/-!
# The singularities of the integrand of the factor of the Feynman gauge determinant

Supplement `S-prop:bare-polarisation`, Step 2: the one-loop integrand of the factor `1 + S_D 𝒲` of
the Feynman gauge determinant (`bareFeynmanGaugeFactorSymbols`, with the propagator `1`) has
singularities of degree at most `3` at `p' ∈ {0, ±p}`.

The vertices of `S_D 𝒲` are products of the propagators `s⁻¹`, the differences `D₀`, `D₀ᵀ`, the
symbol `𝐇₀` of the Hessian, the projections `Π` and the vertices of `𝐇`, `D`, `Dᵀ`, `Dᵀ D`
(`bareFeynmanGaugeFactorSymbols_s₁_eq`, `bareFeynmanGaugeFactorSymbols_s₂_eq`), between which the
identities `𝐇₀ D₀ = 0`, `D₀ᵀ 𝐇₀ = 0` remove the terms that the norms alone would count with
degree `4` (`Core/BareSchurHessianSandwich.lean`).  Each remaining product is bounded by a
monomial in the distances `d(p' + kp)` (`momentumMonomial`): the factors at `0` are
`d^1` (`D₀`, `D₀ᵀ`), `d^2` (`𝐇₀`), `d^{-2}` (the propagators) and `d^0` (`Π`), and the vertices
are bounded on the bounded sets of momenta (`VertexSymbols.IsContinuous`).  The degrees are
then counted by `isBigO_momentumMonomial_sum_of_adjacent`.

## Main statements

* `isBigO_bareCovariantDerivativeSymbols_f₀` and its twins: the symbols at `0` of the factors as
  monomials.
* `isBigO_cellMap_comp`, `isBigO_cellMap_add`, `isBigO_cellMap_sub`, `isBigO_cellMap_neg`: the
  calculus of the bounds of the maps between the cells `D → 𝔤^c`.
* `isBigO_bareSchurHessianSymbols_s₁_comp`, `isBigO_comp_bareSchurHessianSymbols_s₁'_add` and
  their twins: the vertices of the Schur Hessian between the differences have the degree of one
  difference.
* `isBigO_bareFeynmanGaugeFactorSymbols_s₁`, `isBigO_bareFeynmanGaugeFactorSymbols_s₁'`,
  `isBigO_bareFeynmanGaugeFactorSymbols_s₂`: the degrees of the vertices of `S_D 𝒲`.
* `isBigO_oneLoopSymbol_cells`: the bound of the one-loop integrand by those of its vertices,
  for vertex symbols between the cells of `𝔤^c`.

The integrand of the factor itself is bounded in `Core/BareFeynmanGaugeIntegrand.lean`
(`isBigO_oneLoopSymbol_bareFeynmanGaugeFactorSymbols`).

## Implementation notes

The vertex symbols carry the additive groups of the submodule `𝔤^c`, and their cells
`D → 𝔤^c` the induced ones; a freshly elaborated `(D → 𝔤^c) →ₗ[ℂ] (D' → 𝔤^c)` carries
`Pi.addCommMonoid` instead.  The two are defeq, but checking it under
`LinearMap.toContinuousLinearMap` makes the kernel unfold the vertex symbols.  Hence:

* the composites are stated in `VertexSymbols.CellMap`, whose instances are those of the vertex
  symbols, and distributed with `VertexSymbols.CellMap.comp_add`, `VertexSymbols.CellMap.comp_sub`
  rather than `LinearMap.comp_add`, `LinearMap.comp_sub`;
* before the bounds are composed, the vertex symbols and the shifted momenta `p' ± p` are
  generalized (`generalize`, or an existential witness), so that the kernel cannot unfold them;
* long composites are built one factor at a time (`have`), each kernel check then meeting a
  single β-redex of the λ-terms that instantiate `isBigO_cellMap_comp`.

## References

* Supplement `S-prop:bare-polarisation` (Step 2).
-/

open Asymptotics Filter Set CoreLean.MomentumSymbols
open scoped Real LinearMap.ModuleTopology Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open _root_.CoreLean.GaugeGroup

variable {N : ℕ} {G : GaugeGroup N} (hG : G.LieInput) {K : Finset ℤ}
  {l : Filter (EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4))}

/-! ### The symbols at `0` as monomials -/

section Atoms

variable {k : ℤ} (hk : k ∈ K)
  {q : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)}
  (hq : ∀ x, q x = x.1 + k • x.2)
include hk hq

/-- **`D₀ = O(d)`** at the momentum `p' + kp` (`isBigO_forwardDifferenceSymbol`). -/
theorem isBigO_bareCovariantDerivativeSymbols_f₀ :
    (fun x ↦ LinearMap.toContinuousLinearMap ((bareCovariantDerivativeSymbols hG).f₀ (q x)))
      =O[l] momentumMonomial K (Pi.single k 1) := by
  rw [← momentumMonomial_single_eq hk hq, bareCovariantDerivativeSymbols_f₀]
  simpa only [Real.rpow_one] using isBigO_forwardDifferenceSymbol hG l q

/-- **`D₀ᵀ = O(d)`** at the momentum `p' + kp` (`isBigO_backwardDifferenceSymbol`). -/
theorem isBigO_bareAdjointCovariantDerivativeSymbols_f₀ :
    (fun x ↦ LinearMap.toContinuousLinearMap
      ((bareAdjointCovariantDerivativeSymbols hG).f₀ (q x))) =O[l]
      momentumMonomial K (Pi.single k 1) := by
  rw [← momentumMonomial_single_eq hk hq, bareAdjointCovariantDerivativeSymbols_f₀]
  simpa only [Real.rpow_one] using isBigO_backwardDifferenceSymbol hG l q

/-- **`𝐇₀ = O(d²)`** at the momentum `p' + kp` (`isBigO_hessianSymbol`). -/
theorem isBigO_bareLevelHessianSymbols_f₀ :
    (fun x ↦ LinearMap.toContinuousLinearMap ((bareLevelHessianSymbols hG).f₀ (q x))) =O[l]
      momentumMonomial K (Pi.single k 2) := by
  rw [← momentumMonomial_single_eq hk hq, bareLevelHessianSymbols_f₀]
  exact isBigO_hessianSymbol hG l q

/-- **The ghost propagator is `O(d⁻²)`** at the momentum `p' + kp`
(`isBigO_toContinuousLinearMap_inv_Del0_smul_one`). -/
theorem isBigO_bareGhostInverseSymbols_f₀ :
    (fun x ↦ LinearMap.toContinuousLinearMap ((bareGhostInverseSymbols hG).f₀ (q x))) =O[l]
      momentumMonomial K (Pi.single k (-2)) := by
  rw [← momentumMonomial_single_eq hk hq, bareGhostInverseSymbols_f₀]
  exact isBigO_toContinuousLinearMap_inv_Del0_smul_one l q

/-- **The propagator of the internal lines is `O(d⁻²)`** at the momentum `p' + kp`
(`isBigO_toContinuousLinearMap_inv_Del0_smul_one`). -/
theorem isBigO_bareCosetFeynmanInverseSymbols_f₀ :
    (fun x ↦ LinearMap.toContinuousLinearMap ((bareCosetFeynmanInverseSymbols hG).f₀ (q x)))
      =O[l] momentumMonomial K (Pi.single k (-2)) := by
  rw [← momentumMonomial_single_eq hk hq, bareCosetFeynmanInverseSymbols_f₀]
  exact isBigO_toContinuousLinearMap_inv_Del0_smul_one l q

end Atoms

/-- **`Π = 1 - Π_D` is bounded** (`isBigO_one_sub_gradientProjSymbol`). -/
theorem isBigO_bareOneSubCosetRangeProjSymbols_f₀
    (q : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)) :
    (fun x ↦ LinearMap.toContinuousLinearMap ((bareOneSubCosetRangeProjSymbols hG).f₀ (q x)))
      =O[l] momentumMonomial K 0 := by
  simp only [bareOneSubCosetRangeProjSymbols_f₀_eq_one_sub_gradientProjSymbol]
  exact (isBigO_one_sub_gradientProjSymbol hG l q).trans isBigO_one_momentumMonomial_zero

/-- **The internal line `Π s⁻¹ Π 𝐇₀` is bounded** at the momentum `p' + kp`: the propagator
`s⁻¹` and `𝐇₀` have the opposite degrees. -/
theorem isBigO_bareSchurInternalLineSymbols_f₀ {k : ℤ} (hk : k ∈ K)
    {q : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)}
    (hq : ∀ x, q x = x.1 + k • x.2) :
    (fun x ↦ LinearMap.toContinuousLinearMap ((bareSchurInternalLineSymbols hG).f₀ (q x)))
      =O[l] momentumMonomial K 0 := by
  simp only [bareSchurInternalLineSymbols_f₀_eq_comp]
  have hP := isBigO_bareOneSubCosetRangeProjSymbols_f₀ hG (l := l) (K := K) q
  have h := hP.toContinuousLinearMap_comp_momentumMonomial
    ((isBigO_bareCosetFeynmanInverseSymbols_f₀ hG hk hq).toContinuousLinearMap_comp_momentumMonomial
      (hP.toContinuousLinearMap_comp_momentumMonomial (isBigO_bareLevelHessianSymbols_f₀ hG hk hq)))
  convert h using 2
  ext j
  simp only [Pi.add_apply, Pi.zero_apply, Pi.single_apply]
  split_ifs <;> norm_num

/-! ### The calculus of the bounds on the maps between the cells -/

/-- The linear maps `(D → V) →ₗ[ℂ] (D' → W)` between the cells, with the additive monoids of the
additive groups `V` and `W`: the type of the symbols of `VertexSymbols`, whose cells carry these
instances (see the implementation note). -/
abbrev VertexSymbols.CellMap (D V D' W : Type*) [AddCommGroup V] [Module ℂ V] [AddCommGroup W]
    [Module ℂ W] : Type _ :=
  (D → V) →ₗ[ℂ] (D' → W)

namespace VertexSymbols.CellMap

variable {D D' D'' V W U : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup U] [Module ℂ U]

/-- `LinearMap.comp_add` between the cells, with their instances (see the implementation note). -/
theorem comp_add (g : CellMap D' W D'' U) (a b : CellMap D V D' W) :
    (g ∘ₗ (a + b : CellMap D V D' W) : CellMap D V D'' U) =
      (g ∘ₗ a + g ∘ₗ b : CellMap D V D'' U) :=
  LinearMap.comp_add _ _ _

/-- `LinearMap.comp_sub` between the cells, with their instances. -/
theorem comp_sub (g : CellMap D' W D'' U) (a b : CellMap D V D' W) :
    (g ∘ₗ (a - b : CellMap D V D' W) : CellMap D V D'' U) =
      (g ∘ₗ a - g ∘ₗ b : CellMap D V D'' U) :=
  LinearMap.comp_sub _ _ _

end VertexSymbols.CellMap

section Cells

variable {D D' D'' : Type*} [Fintype D] [Fintype D'] [Fintype D''] {α : Type*} {l' : Filter α}
  {u : α → ℝ}

/-- The bound of a sum of maps between the cells `D → 𝔤^c`, with the operations of the vertex
symbols (see the implementation note). -/
theorem isBigO_cellMap_add
    {A B : α → VertexSymbols.CellMap D (G.lieCSubmodule hG) D' (G.lieCSubmodule hG)}
    (hA : (fun x ↦ LinearMap.toContinuousLinearMap (A x)) =O[l'] u)
    (hB : (fun x ↦ LinearMap.toContinuousLinearMap (B x)) =O[l'] u) :
    (fun x ↦ LinearMap.toContinuousLinearMap
      (A x + B x : VertexSymbols.CellMap D (G.lieCSubmodule hG) D' (G.lieCSubmodule hG)))
      =O[l'] u := by
  simpa only [map_add] using hA.add hB

/-- The bound of a difference of maps between the cells. -/
theorem isBigO_cellMap_sub
    {A B : α → VertexSymbols.CellMap D (G.lieCSubmodule hG) D' (G.lieCSubmodule hG)}
    (hA : (fun x ↦ LinearMap.toContinuousLinearMap (A x)) =O[l'] u)
    (hB : (fun x ↦ LinearMap.toContinuousLinearMap (B x)) =O[l'] u) :
    (fun x ↦ LinearMap.toContinuousLinearMap
      (A x - B x : VertexSymbols.CellMap D (G.lieCSubmodule hG) D' (G.lieCSubmodule hG)))
      =O[l'] u := by
  simpa only [map_sub] using hA.sub hB

/-- The bound of the negative of a map between the cells. -/
theorem isBigO_cellMap_neg
    {A : α → VertexSymbols.CellMap D (G.lieCSubmodule hG) D' (G.lieCSubmodule hG)}
    (hA : (fun x ↦ LinearMap.toContinuousLinearMap (A x)) =O[l'] u) :
    (fun x ↦ LinearMap.toContinuousLinearMap
      (-A x : VertexSymbols.CellMap D (G.lieCSubmodule hG) D' (G.lieCSubmodule hG))) =O[l'] u := by
  simpa only [map_neg] using hA.neg_left

/-- **The degrees of a composite of maps between the cells add up**
(`Asymptotics.IsBigO.toContinuousLinearMap_comp_momentumMonomial`). -/
theorem isBigO_cellMap_comp {l : Filter (EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4))}
    {A : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) →
      VertexSymbols.CellMap D' (G.lieCSubmodule hG) D'' (G.lieCSubmodule hG)}
    {B : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) →
      VertexSymbols.CellMap D (G.lieCSubmodule hG) D' (G.lieCSubmodule hG)} {e e' : ℤ → ℝ}
    (hA : (fun x ↦ LinearMap.toContinuousLinearMap (A x)) =O[l] momentumMonomial K e)
    (hB : (fun x ↦ LinearMap.toContinuousLinearMap (B x)) =O[l] momentumMonomial K e') :
    (fun x ↦ LinearMap.toContinuousLinearMap
      (A x ∘ₗ B x : VertexSymbols.CellMap D (G.lieCSubmodule hG) D'' (G.lieCSubmodule hG))) =O[l]
      momentumMonomial K (e + e') :=
  hA.toContinuousLinearMap_comp_momentumMonomial hB

end Cells

/-! ### The vertices on the bounded momenta -/

namespace VertexSymbols.IsContinuous

variable {D D' : Type*} [Fintype D] [Fintype D']
  {σ : VertexSymbols (LieSpace hG) D (G.lieCSubmodule hG) D' (G.lieCSubmodule hG)}
  (hσ : σ.IsContinuous)
  (hfst : (Prod.fst : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) →
    EuclideanSpace ℝ (Fin 4)) =O[l] fun _ ↦ (1 : ℝ))
  (hsnd : (Prod.snd : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) →
    EuclideanSpace ℝ (Fin 4)) =O[l] fun _ ↦ (1 : ℝ))
  {k : ℤ} {q : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)}
  (hq : ∀ x, q x = x.1 + k • x.2)
include hσ hfst hsnd hq

/-- The vertices of first order of continuous vertex symbols between the cells of `𝔤^c` are
bounded on the bounded momenta: their degree is `0` (`VertexSymbols.IsContinuous.isBigO_s₁`). -/
theorem isBigO_s₁_momentumMonomial (ν : Fin 4) (X : LieSpace hG) :
    (fun x ↦ LinearMap.toContinuousLinearMap (σ.s₁ (q x) x.2 ν X)) =O[l]
      momentumMonomial K 0 :=
  (hσ.isBigO_s₁ ν X (isBigO_add_zsmul_one hfst hsnd hq) hsnd).trans
    isBigO_one_momentumMonomial_zero

/-- The vertices of first order at the conjugate plane waves have degree `0`. -/
theorem isBigO_s₁'_momentumMonomial (μ : Fin 4) (X : LieSpace hG) :
    (fun x ↦ LinearMap.toContinuousLinearMap (σ.s₁' (q x) x.2 μ X)) =O[l]
      momentumMonomial K 0 :=
  (hσ.isBigO_s₁' μ X (isBigO_add_zsmul_one hfst hsnd hq) hsnd).trans
    isBigO_one_momentumMonomial_zero

/-- The vertices of second order have degree `0`. -/
theorem isBigO_s₂_momentumMonomial (μ ν : Fin 4) (X : LieSpace hG) :
    (fun x ↦ LinearMap.toContinuousLinearMap (σ.s₂ (q x) x.2 μ ν X)) =O[l]
      momentumMonomial K 0 :=
  (hσ.isBigO_s₂ μ ν X (isBigO_add_zsmul_one hfst hsnd hq) hsnd).trans
    isBigO_one_momentumMonomial_zero

end VertexSymbols.IsContinuous

/-! ### The vertices of the Schur Hessian between the differences -/

/-- Compares two exponents of momentum monomials built from `Pi.single`, pointwise on `K`. -/
local macro "exponent_le" : tactic =>
  `(tactic| (intro j _
             simp only [Pi.add_apply, Pi.zero_apply, Pi.single_apply]
             split_ifs <;> norm_num))

section Schur

variable (hl : ∀ᶠ x in l, ∀ k ∈ K, 0 < momentumDist (x.1 + k • x.2))
  (hfst : (Prod.fst : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) →
    EuclideanSpace ℝ (Fin 4)) =O[l] fun _ ↦ (1 : ℝ))
  (hsnd : (Prod.snd : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) →
    EuclideanSpace ℝ (Fin 4)) =O[l] fun _ ↦ (1 : ℝ))
  {k k' : ℤ} (hk : k ∈ K) (hk' : k' ∈ K)
  {q : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)}
  (hq : ∀ x, q x = x.1 + k • x.2) (μ ν : Fin 4) (X : LieSpace hG)
include hl hfst hsnd hk hk' hq

/-- **`𝐇_{S,1} D₀` has the degree of `D₀`** (Supplement `S-prop:bare-polarisation`, Step 2):
`𝐇_{S,1} D₀ = 𝐇₁ D₀ - 𝐇₀ Π s⁻¹ Π 𝐇₁ D₀` (`bareSchurHessianSymbols_s₁_comp`), where the internal line
at `p' + p` is bounded by `𝐇₀` against `s⁻¹`. -/
theorem isBigO_bareSchurHessianSymbols_s₁_comp (hq' : ∀ x, q x + x.2 = x.1 + k' • x.2) :
    (fun x ↦ LinearMap.toContinuousLinearMap ((bareSchurHessianSymbols hG).s₁ (q x) x.2 ν X ∘ₗ
      (bareCovariantDerivativeSymbols hG).f₀ (q x) :
        VertexSymbols.CellMap Unit (G.lieCSubmodule hG) (Fin 4 × Unit) (G.lieCSubmodule hG)))
      =O[l] momentumMonomial K (Pi.single k 1) := by
  simp only [bareSchurHessianSymbols_s₁_comp]
  have hP := isBigO_bareOneSubCosetRangeProjSymbols_f₀ hG (l := l) (K := K) fun x ↦ q x + x.2
  have h₁ := isBigO_cellMap_comp hG
    ((isContinuous_bareLevelHessianSymbols hG).isBigO_s₁_momentumMonomial hG hfst hsnd hq ν X)
    (isBigO_bareCovariantDerivativeSymbols_f₀ hG hk hq)
  refine isBigO_cellMap_sub hG (h₁.trans (isBigO_momentumMonomial_of_le hl ?_))
    ((isBigO_cellMap_comp hG (isBigO_bareLevelHessianSymbols_f₀ hG hk' hq') (isBigO_cellMap_comp hG
      hP (isBigO_cellMap_comp hG (isBigO_bareCosetFeynmanInverseSymbols_f₀ hG hk' hq')
        (isBigO_cellMap_comp hG hP h₁)))).trans (isBigO_momentumMonomial_of_le hl ?_)) <;>
  exponent_le

/-- The twin of `isBigO_bareSchurHessianSymbols_s₁_comp` at the conjugate plane waves, with the
internal line at `p' - p` (`bareSchurHessianSymbols_s₁'_comp`). -/
theorem isBigO_bareSchurHessianSymbols_s₁'_comp (hq' : ∀ x, q x - x.2 = x.1 + k' • x.2) :
    (fun x ↦ LinearMap.toContinuousLinearMap ((bareSchurHessianSymbols hG).s₁' (q x) x.2 μ X ∘ₗ
      (bareCovariantDerivativeSymbols hG).f₀ (q x) :
        VertexSymbols.CellMap Unit (G.lieCSubmodule hG) (Fin 4 × Unit) (G.lieCSubmodule hG)))
      =O[l] momentumMonomial K (Pi.single k 1) := by
  simp only [bareSchurHessianSymbols_s₁'_comp]
  have hP := isBigO_bareOneSubCosetRangeProjSymbols_f₀ hG (l := l) (K := K) fun x ↦ q x - x.2
  have h₁ := isBigO_cellMap_comp hG
    ((isContinuous_bareLevelHessianSymbols hG).isBigO_s₁'_momentumMonomial hG hfst hsnd hq μ X)
    (isBigO_bareCovariantDerivativeSymbols_f₀ hG hk hq)
  refine isBigO_cellMap_sub hG (h₁.trans (isBigO_momentumMonomial_of_le hl ?_))
    ((isBigO_cellMap_comp hG (isBigO_bareLevelHessianSymbols_f₀ hG hk' hq') (isBigO_cellMap_comp hG
      hP (isBigO_cellMap_comp hG (isBigO_bareCosetFeynmanInverseSymbols_f₀ hG hk' hq')
        (isBigO_cellMap_comp hG hP h₁)))).trans (isBigO_momentumMonomial_of_le hl ?_)) <;>
  exponent_le

/-- **`D₀ᵀ 𝐇_{S,1}'` has the degree of `D₀ᵀ`** (Supplement `S-prop:bare-polarisation`, Step 2):
the divergence at `p'` of the vertex from `p' + p` to `p'` is
`D₀ᵀ 𝐇₁' - D₀ᵀ 𝐇₁' Π s⁻¹ Π 𝐇₀` (`comp_bareSchurHessianSymbols_s₁'_add`), the internal line at
`p' + p` bounded by `𝐇₀` against `s⁻¹` (`isBigO_bareSchurInternalLineSymbols_f₀`). -/
theorem isBigO_comp_bareSchurHessianSymbols_s₁'_add (hq' : ∀ x, q x + x.2 = x.1 + k' • x.2) :
    (fun x ↦ LinearMap.toContinuousLinearMap
      ((bareAdjointCovariantDerivativeSymbols hG).f₀ (q x) ∘ₗ
        (bareSchurHessianSymbols hG).s₁' (q x + x.2) x.2 μ X :
          VertexSymbols.CellMap (Fin 4 × Unit) (G.lieCSubmodule hG) Unit (G.lieCSubmodule hG)))
      =O[l] momentumMonomial K (Pi.single k 1) := by
  simp only [comp_bareSchurHessianSymbols_s₁'_add]
  obtain ⟨r, hr⟩ : ∃ r : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) →
      EuclideanSpace ℝ (Fin 4), ∀ x, q x + x.2 = r x := ⟨_, fun _ ↦ rfl⟩
  simp only [hr]
  have hr' : ∀ x, r x = x.1 + k' • x.2 := fun x ↦ hr x ▸ hq' x
  have hDt := isBigO_bareAdjointCovariantDerivativeSymbols_f₀ hG (l := l) hk hq
  have hH₁ := (isContinuous_bareLevelHessianSymbols hG).isBigO_s₁'_momentumMonomial hG (K := K)
    hfst hsnd hr' μ X
  have hA := isBigO_cellMap_comp hG hDt hH₁
  have hB := isBigO_cellMap_comp hG hH₁ (isBigO_bareSchurInternalLineSymbols_f₀ hG hk' hr')
  have hC := isBigO_cellMap_comp hG hDt hB
  refine isBigO_cellMap_sub hG (hA.trans (isBigO_momentumMonomial_of_le hl ?_))
    (hC.trans (isBigO_momentumMonomial_of_le hl ?_)) <;>
  exponent_le

/-- The twin of `isBigO_comp_bareSchurHessianSymbols_s₁'_add`: the divergence at `p'` of the
vertex from `p' - p` to `p'` (`comp_bareSchurHessianSymbols_s₁_sub`). -/
theorem isBigO_comp_bareSchurHessianSymbols_s₁_sub (hq' : ∀ x, q x - x.2 = x.1 + k' • x.2) :
    (fun x ↦ LinearMap.toContinuousLinearMap
      ((bareAdjointCovariantDerivativeSymbols hG).f₀ (q x) ∘ₗ
        (bareSchurHessianSymbols hG).s₁ (q x - x.2) x.2 ν X :
          VertexSymbols.CellMap (Fin 4 × Unit) (G.lieCSubmodule hG) Unit (G.lieCSubmodule hG)))
      =O[l] momentumMonomial K (Pi.single k 1) := by
  simp only [comp_bareSchurHessianSymbols_s₁_sub]
  obtain ⟨r, hr⟩ : ∃ r : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) →
      EuclideanSpace ℝ (Fin 4), ∀ x, q x - x.2 = r x := ⟨_, fun _ ↦ rfl⟩
  simp only [hr]
  have hr' : ∀ x, r x = x.1 + k' • x.2 := fun x ↦ hr x ▸ hq' x
  have hDt := isBigO_bareAdjointCovariantDerivativeSymbols_f₀ hG (l := l) hk hq
  have hH₁ := (isContinuous_bareLevelHessianSymbols hG).isBigO_s₁_momentumMonomial hG (K := K)
    hfst hsnd hr' ν X
  obtain ⟨b, hb⟩ : ∃ b : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) →
      VertexSymbols.CellMap (Fin 4 × Unit) (G.lieCSubmodule hG) (Fin 4 × Unit)
        (G.lieCSubmodule hG), ∀ x, (bareLevelHessianSymbols hG).s₁ (r x) x.2 ν X = b x :=
    ⟨_, fun _ ↦ rfl⟩
  simp only [hb] at hH₁ ⊢
  have hA := isBigO_cellMap_comp hG hDt hH₁
  have hC := isBigO_cellMap_comp hG hDt
    (isBigO_cellMap_comp hG hH₁ (isBigO_bareSchurInternalLineSymbols_f₀ hG hk' hr'))
  refine isBigO_cellMap_sub hG (hA.trans (isBigO_momentumMonomial_of_le hl ?_))
    (hC.trans (isBigO_momentumMonomial_of_le hl ?_)) <;>
  exponent_le

end Schur

/-! ### The vertices of the factor family -/

section Factor

variable (hl : ∀ᶠ x in l, ∀ k ∈ K, 0 < momentumDist (x.1 + k • x.2))
  (hfst : (Prod.fst : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) →
    EuclideanSpace ℝ (Fin 4)) =O[l] fun _ ↦ (1 : ℝ))
  (hsnd : (Prod.snd : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) →
    EuclideanSpace ℝ (Fin 4)) =O[l] fun _ ↦ (1 : ℝ))
  {k k' : ℤ} (hk : k ∈ K) (hk' : k' ∈ K)
  {q : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)}
  (hq : ∀ x, q x = x.1 + k • x.2) (hq' : ∀ x, q x + x.2 = x.1 + k' • x.2) (μ ν : Fin 4)
  (X : LieSpace hG)
include hl hfst hsnd hk hk' hq hq'

/-- **The vertices of first order of `S_D 𝒲` have the degree `d(p' + p)⁻³ d(p')`** (Supplement
`S-prop:bare-polarisation`, Step 2, the term `S_D 𝒲₁` with `𝒲₁ = D₀ᵀ 𝐇_{S,1} D₀`): the vertex
from `p'` to `p' + p` is `s⁻² D₀ᵀ` at `p' + p` against `𝐇_{S,1} D₀` at `p'`
(`bareFeynmanGaugeFactorSymbols_s₁_eq`, `isBigO_bareSchurHessianSymbols_s₁_comp`). -/
theorem isBigO_bareFeynmanGaugeFactorSymbols_s₁ :
    (fun x ↦ LinearMap.toContinuousLinearMap ((bareFeynmanGaugeFactorSymbols hG).s₁ (q x) x.2 ν X))
      =O[l] momentumMonomial K (Pi.single k' (-3) + Pi.single k 1) := by
  simp only [bareFeynmanGaugeFactorSymbols_s₁_eq]
  have hX := isBigO_bareSchurHessianSymbols_s₁_comp hG hl hfst hsnd hk hk' hq ν X hq'
  obtain ⟨r, hr⟩ : ∃ r : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) →
      EuclideanSpace ℝ (Fin 4), ∀ x, q x + x.2 = r x := ⟨_, fun _ ↦ rfl⟩
  simp only [hr]
  have hr' : ∀ x, r x = x.1 + k' • x.2 := fun x ↦ hr x ▸ hq' x
  have hΓ := isBigO_bareGhostInverseSymbols_f₀ hG (l := l) hk' hr'
  have hDt := isBigO_bareAdjointCovariantDerivativeSymbols_f₀ hG (l := l) hk' hr'
  generalize bareSchurHessianSymbols hG = HS at hX ⊢
  generalize bareCovariantDerivativeSymbols hG = D at hX ⊢
  exact (isBigO_cellMap_comp hG hΓ (isBigO_cellMap_comp hG hΓ (isBigO_cellMap_comp hG hDt
    hX))).trans (isBigO_momentumMonomial_of_le hl (by exponent_le))

/-- The twin of `isBigO_bareFeynmanGaugeFactorSymbols_s₁` at the conjugate plane waves: the vertex
from `p' + p` to `p'` has the degree `d(p')⁻³ d(p' + p)`
(`bareFeynmanGaugeFactorSymbols_s₁'_eq`, `isBigO_bareSchurHessianSymbols_s₁'_comp`). -/
theorem isBigO_bareFeynmanGaugeFactorSymbols_s₁' :
    (fun x ↦ LinearMap.toContinuousLinearMap
      ((bareFeynmanGaugeFactorSymbols hG).s₁' (q x + x.2) x.2 μ X)) =O[l]
      momentumMonomial K (Pi.single k (-3) + Pi.single k' 1) := by
  simp only [bareFeynmanGaugeFactorSymbols_s₁'_eq, add_sub_cancel_right]
  obtain ⟨r, hr⟩ : ∃ r : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) →
      EuclideanSpace ℝ (Fin 4), ∀ x, q x + x.2 = r x := ⟨_, fun _ ↦ rfl⟩
  simp only [hr]
  have hr' : ∀ x, r x = x.1 + k' • x.2 := fun x ↦ hr x ▸ hq' x
  have hX := isBigO_bareSchurHessianSymbols_s₁'_comp hG hl hfst hsnd hk' hk hr' μ X
    fun x ↦ by rw [← hr, add_sub_cancel_right, hq]
  have hΓ := isBigO_bareGhostInverseSymbols_f₀ hG (l := l) hk hq
  have hDt := isBigO_bareAdjointCovariantDerivativeSymbols_f₀ hG (l := l) hk hq
  generalize bareSchurHessianSymbols hG = HS at hX ⊢
  generalize bareCovariantDerivativeSymbols hG = D at hX ⊢
  exact (isBigO_cellMap_comp hG hΓ (isBigO_cellMap_comp hG hΓ (isBigO_cellMap_comp hG hDt
    hX))).trans (isBigO_momentumMonomial_of_le hl (by exponent_le))

end Factor

/-- **The vertices of second order of `S_D 𝒲` have singularities of degree at most `3`**
(Supplement `S-prop:bare-polarisation`, Step 2: the terms of `I(ℓ, ξ)` from `𝒲₂` and from the
vertices of `(Dᵀ D)⁻¹`): on the regular pairs of `{0, ±1}` with `p` in a compact set `L` of
momenta `p ≢ 0` and `p'` bounded, the vertex `(S_D 𝒲)₂(p', p)` is
`O(Σ_{k ∈ {0, ±1}} d(p' + kp)⁻³)`.  Its eleven products (`bareFeynmanGaugeFactorSymbols_s₂_eq`,
with `D₀ᵀ 𝐇_{S,2} D₀` expanded by `comp_bareSchurHessianSymbols_s₂_comp` and the vertices of
`(Dᵀ D)⁻¹` by `bareGhostInverseSymbols_s₁'_add`, `bareGhostInverseSymbols_s₁_sub`) are monomials
singular at `p' ≡ 0` and at one of `p' ≡ ∓p`, of degree at most `3` at each
(`isBigO_momentumMonomial_sum_of_adjacent`). -/
theorem isBigO_bareFeynmanGaugeFactorSymbols_s₂ {L : Set (EuclideanSpace ℝ (Fin 4))}
    (hL : IsCompact L) (hL₀ : ∀ p ∈ L, 0 < momentumDist p)
    (hlL : l ≤ 𝓟 (regularPairs {-1, 0, 1} L))
    (hfst : (Prod.fst : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) →
      EuclideanSpace ℝ (Fin 4)) =O[l] fun _ ↦ (1 : ℝ)) (μ ν : Fin 4) (X : LieSpace hG) :
    (fun x ↦ LinearMap.toContinuousLinearMap
      ((bareFeynmanGaugeFactorSymbols hG).s₂ x.1 x.2 μ ν X)) =O[l]
      fun x ↦ ∑ k ∈ ({-1, 0, 1} : Finset ℤ), momentumDist (x.1 + k • x.2) ^ (-3 : ℝ) := by
  have hl : ∀ᶠ x in l, ∀ k ∈ ({-1, 0, 1} : Finset ℤ), 0 < momentumDist (x.1 + k • x.2) :=
    hlL (fun _ hx ↦ hx.2)
  have hsnd := (isBigO_snd_one hL (fun _ hx ↦ hx.1 : regularPairs {-1, 0, 1} L ⊆ _)).mono hlL
  have h0 : (0 : ℤ) ∈ ({-1, 0, 1} : Finset ℤ) := by decide
  have h1 : (1 : ℤ) ∈ ({-1, 0, 1} : Finset ℤ) := by decide
  have hm1 : (-1 : ℤ) ∈ ({-1, 0, 1} : Finset ℤ) := by decide
  have hx : ∀ x : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4),
      Prod.fst x = x.1 + (0 : ℤ) • x.2 := fun x ↦ by simp
  have hxp : ∀ x : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4),
      Prod.fst x + x.2 = x.1 + (1 : ℤ) • x.2 := fun x ↦ by simp
  have hxm : ∀ x : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4),
      Prod.fst x - x.2 = x.1 + (-1 : ℤ) • x.2 := fun x ↦ by simp [sub_eq_add_neg]
  simp only [bareFeynmanGaugeFactorSymbols_s₂_eq, bareGhostInverseSymbols_s₁'_add,
    bareGhostInverseSymbols_s₁_sub, comp_bareSchurHessianSymbols_s₂_comp,
    VertexSymbols.CellMap.comp_sub, VertexSymbols.CellMap.comp_add]
  have hX := isBigO_bareSchurHessianSymbols_s₁_comp hG hl hfst hsnd h0 h1 (q := Prod.fst) hx ν X
    hxp
  have hX' := isBigO_bareSchurHessianSymbols_s₁'_comp hG hl hfst hsnd h0 hm1 (q := Prod.fst) hx μ X
    hxm
  have hB := isBigO_comp_bareSchurHessianSymbols_s₁'_add hG hl hfst hsnd h0 h1 (q := Prod.fst) hx
    μ X hxp
  have hB' := isBigO_comp_bareSchurHessianSymbols_s₁_sub hG hl hfst hsnd h0 hm1 (q := Prod.fst) hx
    ν X hxm
  obtain ⟨rp, hrp⟩ : ∃ r : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) →
      EuclideanSpace ℝ (Fin 4), ∀ x, x.1 + x.2 = r x := ⟨_, fun _ ↦ rfl⟩
  obtain ⟨rm, hrm⟩ : ∃ r : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) →
      EuclideanSpace ℝ (Fin 4), ∀ x, x.1 - x.2 = r x := ⟨_, fun _ ↦ rfl⟩
  simp only [hrp, hrm] at hB hB' ⊢
  have hrp' : ∀ x, rp x = x.1 + (1 : ℤ) • x.2 := fun x ↦ hrp x ▸ hxp x
  have hrm' : ∀ x, rm x = x.1 + (-1 : ℤ) • x.2 := fun x ↦ hrm x ▸ hxm x
  have hΓ := isBigO_bareGhostInverseSymbols_f₀ hG (l := l) h0 (q := Prod.fst) hx
  have hΓp := isBigO_bareGhostInverseSymbols_f₀ hG (l := l) h1 hrp'
  have hΓm := isBigO_bareGhostInverseSymbols_f₀ hG (l := l) hm1 hrm'
  have hDt := isBigO_bareAdjointCovariantDerivativeSymbols_f₀ hG (l := l) h0 (q := Prod.fst) hx
  have hDtp := isBigO_bareAdjointCovariantDerivativeSymbols_f₀ hG (l := l) h1 hrp'
  have hDtm := isBigO_bareAdjointCovariantDerivativeSymbols_f₀ hG (l := l) hm1 hrm'
  have hD := isBigO_bareCovariantDerivativeSymbols_f₀ hG (l := l) h0 (q := Prod.fst) hx
  have hPp := isBigO_bareOneSubCosetRangeProjSymbols_f₀ hG (l := l) (K := {-1, 0, 1}) rp
  have hPm := isBigO_bareOneSubCosetRangeProjSymbols_f₀ hG (l := l) (K := {-1, 0, 1}) rm
  have hΔp := isBigO_bareCosetFeynmanInverseSymbols_f₀ hG (l := l) h1 hrp'
  have hΔm := isBigO_bareCosetFeynmanInverseSymbols_f₀ hG (l := l) hm1 hrm'
  have hΓvp := (isContinuous_bareGhostSymbols hG).isBigO_s₁'_momentumMonomial hG
    (K := {-1, 0, 1}) hfst hsnd hrp' μ X
  have hΓvm := (isContinuous_bareGhostSymbols hG).isBigO_s₁_momentumMonomial hG
    (K := {-1, 0, 1}) hfst hsnd hrm' ν X
  have hDtvp := (isContinuous_bareAdjointCovariantDerivativeSymbols hG).isBigO_s₁'_momentumMonomial
    hG (K := {-1, 0, 1}) hfst hsnd hrp' μ X
  have hDtvm := (isContinuous_bareAdjointCovariantDerivativeSymbols hG).isBigO_s₁_momentumMonomial
    hG (K := {-1, 0, 1}) hfst hsnd hrm' ν X
  have hDv := (isContinuous_bareCovariantDerivativeSymbols hG).isBigO_s₁_momentumMonomial hG
    (K := {-1, 0, 1}) hfst hsnd (q := Prod.fst) hx ν X
  have hDv' := (isContinuous_bareCovariantDerivativeSymbols hG).isBigO_s₁'_momentumMonomial hG
    (K := {-1, 0, 1}) hfst hsnd (q := Prod.fst) hx μ X
  have hH₂ := (isContinuous_bareLevelHessianSymbols hG).isBigO_s₂_momentumMonomial hG
    (K := {-1, 0, 1}) hfst hsnd (q := Prod.fst) hx μ ν X
  have hH₁ := (isContinuous_bareLevelHessianSymbols hG).isBigO_s₁_momentumMonomial hG
    (K := {-1, 0, 1}) hfst hsnd (q := Prod.fst) hx ν X
  have hH₁' := (isContinuous_bareLevelHessianSymbols hG).isBigO_s₁'_momentumMonomial hG
    (K := {-1, 0, 1}) hfst hsnd (q := Prod.fst) hx μ X
  have hH₁p := (isContinuous_bareLevelHessianSymbols hG).isBigO_s₁'_momentumMonomial hG
    (K := {-1, 0, 1}) hfst hsnd hrp' μ X
  have hH₁m := (isContinuous_bareLevelHessianSymbols hG).isBigO_s₁_momentumMonomial hG
    (K := {-1, 0, 1}) hfst hsnd hrm' ν X
  generalize bareGhostInverseSymbols hG = Γi at *
  generalize bareGhostSymbols hG = Γ at *
  generalize bareAdjointCovariantDerivativeSymbols hG = Dt at *
  generalize bareCovariantDerivativeSymbols hG = D at *
  generalize bareSchurHessianSymbols hG = HS at *
  generalize bareLevelHessianSymbols hG = H at *
  generalize bareOneSubCosetRangeProjSymbols hG = P at *
  generalize bareCosetFeynmanInverseSymbols hG = Δi at *
  have adj : ∀ {e : ℤ → ℝ} (j : ℤ), (j = 1 ∨ j = -1) → -3 ≤ e 0 → -3 ≤ e j → 0 ≤ e (-j) →
      momentumMonomial {-1, 0, 1} e =O[l]
        fun x ↦ ∑ k ∈ ({-1, 0, 1} : Finset ℤ), momentumDist (x.1 + k • x.2) ^ (-3 : ℝ) :=
    fun j hj h₀ h₁ h₂ ↦ (isBigO_momentumMonomial_sum_of_adjacent hL hL₀ hj h₀ h₁ h₂).mono hlL
  refine isBigO_cellMap_add hG (isBigO_cellMap_add hG (isBigO_cellMap_add hG (isBigO_cellMap_add hG
    (isBigO_cellMap_add hG (isBigO_cellMap_add hG (isBigO_cellMap_add hG (isBigO_cellMap_add hG
      ?_ ?_) ?_) ?_) ?_) ?_) (isBigO_cellMap_sub hG ?_ (isBigO_cellMap_add hG ?_ ?_))) ?_) ?_
  · have h1 := isBigO_cellMap_comp hG hΓvp hΓp
    have h2 := isBigO_cellMap_comp hG hΓ h1
    have h3 := isBigO_cellMap_neg hG h2
    have h4 := isBigO_cellMap_comp hG hDtp hX
    have h5 := isBigO_cellMap_comp hG hΓp h4
    have h6 := isBigO_cellMap_comp hG h3 h5
    exact h6.trans (adj 1 (by simp) (by norm_num [Pi.single_apply])
      (by norm_num [Pi.single_apply]) (by norm_num [Pi.single_apply]))
  · have h1 := isBigO_cellMap_comp hG hΓvm hΓm
    have h2 := isBigO_cellMap_comp hG hΓ h1
    have h3 := isBigO_cellMap_neg hG h2
    have h4 := isBigO_cellMap_comp hG hDtm hX'
    have h5 := isBigO_cellMap_comp hG hΓm h4
    have h6 := isBigO_cellMap_comp hG h3 h5
    exact h6.trans (adj (-1) (by simp) (by norm_num [Pi.single_apply])
      (by norm_num [Pi.single_apply]) (by norm_num [Pi.single_apply]))
  · have h1 := isBigO_cellMap_comp hG hΓvp hΓp
    have h2 := isBigO_cellMap_comp hG hΓ h1
    have h3 := isBigO_cellMap_neg hG h2
    have h4 := isBigO_cellMap_comp hG hDtp hX
    have h5 := isBigO_cellMap_comp hG h3 h4
    have h6 := isBigO_cellMap_comp hG hΓ h5
    exact h6.trans (adj 1 (by simp) (by norm_num [Pi.single_apply])
      (by norm_num [Pi.single_apply]) (by norm_num [Pi.single_apply]))
  · have h1 := isBigO_cellMap_comp hG hΓvm hΓm
    have h2 := isBigO_cellMap_comp hG hΓ h1
    have h3 := isBigO_cellMap_neg hG h2
    have h4 := isBigO_cellMap_comp hG hDtm hX'
    have h5 := isBigO_cellMap_comp hG h3 h4
    have h6 := isBigO_cellMap_comp hG hΓ h5
    exact h6.trans (adj (-1) (by simp) (by norm_num [Pi.single_apply])
      (by norm_num [Pi.single_apply]) (by norm_num [Pi.single_apply]))
  · have h1 := isBigO_cellMap_comp hG hDtvp hX
    have h2 := isBigO_cellMap_comp hG hΓ h1
    have h3 := isBigO_cellMap_comp hG hΓ h2
    exact h3.trans (adj 1 (by simp) (by norm_num [Pi.single_apply])
      (by norm_num [Pi.single_apply]) (by norm_num [Pi.single_apply]))
  · have h1 := isBigO_cellMap_comp hG hDtvm hX'
    have h2 := isBigO_cellMap_comp hG hΓ h1
    have h3 := isBigO_cellMap_comp hG hΓ h2
    exact h3.trans (adj 1 (by simp) (by norm_num [Pi.single_apply])
      (by norm_num [Pi.single_apply]) (by norm_num [Pi.single_apply]))
  · have h1 := isBigO_cellMap_comp hG hH₂ hD
    have h2 := isBigO_cellMap_comp hG hDt h1
    have h3 := isBigO_cellMap_comp hG hΓ h2
    have h4 := isBigO_cellMap_comp hG hΓ h3
    exact h4.trans (adj 1 (by simp) (by norm_num [Pi.single_apply])
      (by norm_num [Pi.single_apply]) (by norm_num [Pi.single_apply]))
  · have h1 := isBigO_cellMap_comp hG hH₁ hD
    have h2 := isBigO_cellMap_comp hG hPp h1
    have h3 := isBigO_cellMap_comp hG hΔp h2
    have h4 := isBigO_cellMap_comp hG hPp h3
    have h5 := isBigO_cellMap_comp hG hH₁p h4
    have h6 := isBigO_cellMap_comp hG hDt h5
    have h7 := isBigO_cellMap_comp hG hΓ h6
    have h8 := isBigO_cellMap_comp hG hΓ h7
    exact h8.trans (adj 1 (by simp) (by norm_num [Pi.single_apply])
      (by norm_num [Pi.single_apply]) (by norm_num [Pi.single_apply]))
  · have h1 := isBigO_cellMap_comp hG hH₁' hD
    have h2 := isBigO_cellMap_comp hG hPm h1
    have h3 := isBigO_cellMap_comp hG hΔm h2
    have h4 := isBigO_cellMap_comp hG hPm h3
    have h5 := isBigO_cellMap_comp hG hH₁m h4
    have h6 := isBigO_cellMap_comp hG hDt h5
    have h7 := isBigO_cellMap_comp hG hΓ h6
    have h8 := isBigO_cellMap_comp hG hΓ h7
    exact h8.trans (adj (-1) (by simp) (by norm_num [Pi.single_apply])
      (by norm_num [Pi.single_apply]) (by norm_num [Pi.single_apply]))
  · have h1 := isBigO_cellMap_comp hG hB hDv
    have h2 := isBigO_cellMap_comp hG hΓ h1
    have h3 := isBigO_cellMap_comp hG hΓ h2
    exact h3.trans (adj 1 (by simp) (by norm_num [Pi.single_apply])
      (by norm_num [Pi.single_apply]) (by norm_num [Pi.single_apply]))
  · have h1 := isBigO_cellMap_comp hG hB' hDv'
    have h2 := isBigO_cellMap_comp hG hΓ h1
    have h3 := isBigO_cellMap_comp hG hΓ h2
    exact h3.trans (adj 1 (by simp) (by norm_num [Pi.single_apply])
      (by norm_num [Pi.single_apply]) (by norm_num [Pi.single_apply]))

/-! ### The one-loop integrand -/

/-- **`isBigO_oneLoopSymbol` for vertex symbols between the cells of `𝔤^c`**, with the bounds of
the vertices in the instances of `VertexSymbols` (those of the calculus of the bounds above)
rather than in those of the normed space `D → 𝔤^c` of `oneLoopSymbol`. -/
theorem isBigO_oneLoopSymbol_cells {D : Type*} [Fintype D]
    {σ : VertexSymbols (LieSpace hG) D (G.lieCSubmodule hG) D (G.lieCSubmodule hG)} {α : Type*}
    {l : Filter α} {s₀ : EuclideanSpace ℝ (Fin 4) → Module.End ℂ (D → G.lieCSubmodule hG)}
    {x' x : α → EuclideanSpace ℝ (Fin 4)} {w₀ w₀' w₁ w₁' w₂ : α → ℝ}
    (h₀ : (fun y ↦ LinearMap.toContinuousLinearMap (s₀ (x' y))) =O[l] w₀)
    (h₀' : (fun y ↦ LinearMap.toContinuousLinearMap (s₀ (x' y + x y))) =O[l] w₀')
    (h₁ : ∀ ν X, (fun y ↦ LinearMap.toContinuousLinearMap (σ.s₁ (x' y) (x y) ν X)) =O[l] w₁)
    (h₁' : ∀ μ X,
      (fun y ↦ LinearMap.toContinuousLinearMap (σ.s₁' (x' y + x y) (x y) μ X)) =O[l] w₁')
    (h₂ : ∀ μ ν X,
      (fun y ↦ LinearMap.toContinuousLinearMap (σ.s₂ (x' y) (x y) μ ν X)) =O[l] w₂) :
    (fun y ↦ oneLoopSymbol s₀ σ.s₁ σ.s₁' σ.s₂ (x' y) (x y)) =O[l]
      fun y ↦ ‖w₀ y * w₂ y‖ + ‖w₀ y * w₁' y * w₀' y * w₁ y‖ :=
  isBigO_oneLoopSymbol h₀ h₀' h₁ h₁' h₂

end CoreLean.WilsonLoop
