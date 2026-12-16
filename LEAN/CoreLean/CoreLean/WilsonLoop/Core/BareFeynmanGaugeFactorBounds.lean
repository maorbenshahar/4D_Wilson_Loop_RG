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

end CoreLean.WilsonLoop
