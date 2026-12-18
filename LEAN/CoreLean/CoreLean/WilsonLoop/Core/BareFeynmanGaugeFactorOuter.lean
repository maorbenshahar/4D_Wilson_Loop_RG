import CoreLean.WilsonLoop.Core.BareFeynmanGaugeFactorContDiff
import CoreLean.WilsonLoop.Core.MomentumDist
import CoreLean.WilsonLoop.Core.OneLoopSymbolJets

/-!
# The integrand of the factor of the Feynman gauge determinant on the outer region

Supplement `S-prop:bare-polarisation`, Step 3: "In the outer region `a' ≥ a/2` … `|θ₁(ℓ, tξ)| ≤
C a⁻⁴`, `|∂_ξ θ₁(ℓ, tξ)| ≤ C a⁻⁵` for `t ∈ [0, 1]`, because the three pieces … are bounded by
`C a⁻⁴`, `C a⁻³`, and `C (a + a') a⁻⁶ a'` and a derivative in `ξ` costs at most one factor `a⁻¹`".

On the outer region `c |ξ| < |ℓ|`, `c > 1`, of the Brillouin zone (`outerPairs`) the distances
`a = d(ℓ)`, `a' = d(ℓ ± ξ)` are all comparable to `|ℓ|`, and so are the weights `a + a'` of the
vertices which vanish at zero momenta.  The degrees of Step 2 then count powers of `|ℓ|`: the
vertices of first order of `S_D 𝒲` have the degree `-1`, its vertex of second order the degree
`-2`, and each derivative in `ξ` costs one factor `|ℓ|⁻¹` (`IsBigOJet` with the cost `|ℓ|⁻¹`).  The
integrand of the factor then has jet bounds with the weight `|ℓ|⁻²`
(`isBigOJet_oneLoopSymbol_bareFeynmanGaugeFactorSymbols_outer`, from
`isBigOJet_oneLoopSymbol_one`), in particular `‖D³_ξ 𝓜(ℓ, ξ)‖ ≤ C |ℓ|⁻⁵`.

## Main definitions

* `outerPairs c`: the pairs `(ℓ, ξ)` with `ℓ` in the Brillouin zone `[-π, π]^ι` and `c |ξ| < |ℓ|`.

## Main statements

* `momentumDist_add_zsmul_pos_of_mem_outerPairs`, `momentumDist_pos_of_mem_outerPairs`: for
  `c ≥ 1`, the outer pairs are regular: `d(ℓ + kξ) > 0` for `|k| ≤ 1`.
* `VertexSymbols.IsContDiffOff.contDiffAt_toContinuousLinearMap_s₁` and its twins: vertex symbols
  smooth off `2πℤ⁴` are `C^n` in the external momentum off the singular points, in operator norm.
* `isBigO_iteratedFDeriv_bareFeynmanGaugeFactorSymbols_s₁_outer`,
  `isBigO_iteratedFDeriv_bareFeynmanGaugeFactorSymbols_s₁'_outer`,
  `isBigO_iteratedFDeriv_bareFeynmanGaugeFactorSymbols_s₂_outer` (**sorried**): the bounds of the
  derivatives in `ξ` of the vertices of `S_D 𝒲` on the outer region.
* `isBigOJet_bareFeynmanGaugeFactorSymbols_s₁_outer` and its twins: the jet bounds of the vertices.
* `isBigOJet_oneLoopSymbol_bareFeynmanGaugeFactorSymbols_outer`: the jet bounds of the integrand of
  the factor, with the weight `|ℓ|⁻²` and the cost `|ℓ|⁻¹`.

## Implementation notes

`outerPairs` is the counterpart of `innerRegularPairs` (`Core/MomentumMonomialInner.lean`), next
to which it belongs; it is defined here for now.

## References

* Supplement `S-prop:bare-polarisation` (Steps 2 and 3).
-/

open Asymptotics Filter Set EuclideanSpace
open scoped Real Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open _root_.CoreLean.GaugeGroup

/-! ### The outer region -/

section OuterPairs

variable {ι : Type*} [Fintype ι]

/-- **The outer region** (Supplement `S-prop:bare-polarisation`, Step 3, "the outer region
`|ℓ| ≥ 2|ξ|`"): the pairs `(ℓ, ξ)` with `ℓ` in the Brillouin zone `[-π, π]^ι` and `c |ξ| < |ℓ|`. -/
def outerPairs (c : ℝ) : Set (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :=
  {x | x.1 ∈ EuclideanSpace.cube ι π ∧ c * ‖x.2‖ < ‖x.1‖}

@[simp]
theorem mem_outerPairs {c : ℝ} {x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι} :
    x ∈ outerPairs c ↔ x.1 ∈ EuclideanSpace.cube ι π ∧ c * ‖x.2‖ < ‖x.1‖ :=
  Iff.rfl

/-- **The outer pairs are regular**: for `c ≥ 1` and `|k| ≤ 1`,
`d(ℓ + kξ) ≥ |ℓ| - |ξ| > 0`, as `d(ℓ) = |ℓ|` on the Brillouin zone. -/
theorem momentumDist_add_zsmul_pos_of_mem_outerPairs {c : ℝ} (hc : 1 ≤ c)
    {x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι} (hx : x ∈ outerPairs c) {k : ℤ}
    (hk : |k| ≤ 1) : 0 < momentumDist (x.1 + k • x.2) := by
  have hk' : ‖k • x.2‖ ≤ ‖x.2‖ := by
    rw [norm_zsmul ℝ]
    exact mul_le_of_le_one_left (norm_nonneg _) (by rw [Real.norm_eq_abs]; exact_mod_cast hk)
  have h := momentumDist_sub_norm_le x.1 (k • x.2)
  rw [momentumDist_of_mem_cube hx.1] at h
  nlinarith [hx.2, norm_nonneg x.2]

end OuterPairs

/-! ### The smoothness of the vertices off the singular points -/

namespace VertexSymbols.IsContDiffOff

variable {N : ℕ} {G : GaugeGroup N} {hG : G.LieInput} {D : Type*} [Fintype D]
  {σ : VertexSymbols (LieSpace hG) D (G.lieCSubmodule hG) D (G.lieCSubmodule hG)} {n : ℕ}
  (hσ : σ.IsContDiffOff n (cubicLattice (Fin 4) π)) {ℓ η : EuclideanSpace ℝ (Fin 4)}
include hσ

/-- **The vertex `s₁(ℓ, ·)` is `C^n` in the external momentum** at `η`, in operator norm, for
symbols smooth off `2πℤ⁴` and `ℓ, ℓ + η ∉ 2πℤ⁴`: the weak smoothness of the symbols in
`(p', p)` (`VertexSymbols.IsContDiffOff`) along `p ↦ (ℓ, p)`, into the finite-dimensional space
of the operators. -/
theorem contDiffAt_toContinuousLinearMap_s₁ (hℓ : 0 < momentumDist ℓ)
    (hℓη : 0 < momentumDist (ℓ + η)) (ν : Fin 4) (X : LieSpace hG) :
    ContDiffAt ℝ n (fun p ↦ LinearMap.toContinuousLinearMap (σ.s₁ ℓ p ν X)) η :=
  (((hσ.weaklyContDiffAt_s₁ ν X ℓ η (momentumDist_pos_iff.1 hℓ)
    (momentumDist_pos_iff.1 hℓη)).comp_contDiffAt_of_eq (g := fun p ↦ (ℓ, p))
      (contDiffAt_const.prodMk contDiffAt_id) rfl).map
        LinearMap.toContinuousLinearMap.toLinearMap).contDiffAt

/-- **The vertex `s₁'(ℓ + ·, ·)` is `C^n` in the external momentum** at `η`, for symbols smooth
off `2πℤ⁴` and `ℓ, ℓ + η ∉ 2πℤ⁴`. -/
theorem contDiffAt_toContinuousLinearMap_s₁' (hℓ : 0 < momentumDist ℓ)
    (hℓη : 0 < momentumDist (ℓ + η)) (μ : Fin 4) (X : LieSpace hG) :
    ContDiffAt ℝ n (fun p ↦ LinearMap.toContinuousLinearMap (σ.s₁' (ℓ + p) p μ X)) η :=
  (((hσ.weaklyContDiffAt_s₁' μ X (ℓ + η) η (momentumDist_pos_iff.1 hℓη)
    (by rw [add_sub_cancel_right]; exact momentumDist_pos_iff.1 hℓ)).comp_contDiffAt_of_eq
      (g := fun p ↦ (ℓ + p, p)) ((contDiffAt_const.add contDiffAt_id).prodMk contDiffAt_id)
        rfl).map LinearMap.toContinuousLinearMap.toLinearMap).contDiffAt

/-- **The vertex `s₂(ℓ, ·)` is `C^n` in the external momentum** at `η`, for symbols smooth off
`2πℤ⁴` and `ℓ, ℓ ± η ∉ 2πℤ⁴`. -/
theorem contDiffAt_toContinuousLinearMap_s₂ (hℓ : 0 < momentumDist ℓ)
    (hℓη : 0 < momentumDist (ℓ + η)) (hℓη' : 0 < momentumDist (ℓ - η)) (μ ν : Fin 4)
    (X : LieSpace hG) :
    ContDiffAt ℝ n (fun p ↦ LinearMap.toContinuousLinearMap (σ.s₂ ℓ p μ ν X)) η :=
  (((hσ.weaklyContDiffAt_s₂ μ ν X ℓ η (momentumDist_pos_iff.1 hℓ) (momentumDist_pos_iff.1 hℓη)
    (momentumDist_pos_iff.1 hℓη')).comp_contDiffAt_of_eq (g := fun p ↦ (ℓ, p))
      (contDiffAt_const.prodMk contDiffAt_id) rfl).map
        LinearMap.toContinuousLinearMap.toLinearMap).contDiffAt

end VertexSymbols.IsContDiffOff

/-! ### The jet bounds on the outer region -/

section Jets

variable {N : ℕ} {G : GaugeGroup N} (hG : G.LieInput) {c : ℝ}

/-- On the outer pairs, `c ≥ 1`, the momenta `ℓ`, `ℓ + ξ` and `ℓ - ξ` are regular
(`momentumDist_add_zsmul_pos_of_mem_outerPairs`). -/
theorem momentumDist_pos_of_mem_outerPairs {ι : Type*} [Fintype ι] (hc : 1 ≤ c)
    {x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι} (hx : x ∈ outerPairs c) :
    0 < momentumDist x.1 ∧ 0 < momentumDist (x.1 + x.2) ∧ 0 < momentumDist (x.1 - x.2) := by
  have h := fun (k : ℤ) (hk : |k| ≤ 1) ↦ momentumDist_add_zsmul_pos_of_mem_outerPairs hc hx hk
  refine ⟨by simpa using h 0 (by norm_num), by simpa using h 1 (by norm_num), ?_⟩
  simpa [← sub_eq_add_neg] using h (-1) (by norm_num)

/-- **The derivatives of the vertices of first order of `S_D 𝒲` on the outer region** (Supplement
`S-prop:bare-polarisation`, Step 3: "a derivative in `ξ` costs at most one factor `a⁻¹`"): on the
outer pairs, `c > 1`, the derivative of order `j` in `ξ` of the vertex `(S_D 𝒲)₁(ℓ, ξ)` from `ℓ`
to `ℓ + ξ` is `O(|ℓ|⁻¹ |ℓ|⁻ʲ)`.

The vertex is `s⁻² D₀ᵀ 𝐇_{S,1} D₀`, `s⁻²` and `D₀ᵀ` at `ℓ + ξ`, `D₀` at `ℓ`
(`bareFeynmanGaugeFactorSymbols_s₁_eq`), of degree `-4 + 1 + 1 = -2` times the weight `a + a'` of
`𝐇_{S,1}`; on the outer region all the distances are comparable to `|ℓ|`, and a derivative in `ξ`
of a factor of degree `m` has the degree `m - 1`.

**Sorried**: the jet bounds of the factors (the propagators by the derivatives of the inverse,
`D₀`, `𝐇₀` and `𝐇₁` by their vanishing at zero momentum) and of their products. -/
theorem isBigO_iteratedFDeriv_bareFeynmanGaugeFactorSymbols_s₁_outer (hc : 1 < c) (j : ℕ)
    (ν : Fin 4) (X : LieSpace hG) :
    (fun x : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) ↦ iteratedFDeriv ℝ j
      (fun p ↦ LinearMap.toContinuousLinearMap ((bareFeynmanGaugeFactorSymbols hG).s₁ x.1 p ν X))
        x.2) =O[𝓟 (outerPairs c)] fun x ↦ ‖x.1‖⁻¹ * ‖x.1‖⁻¹ ^ j := by
  sorry

/-- **The derivatives of the vertices of first order of `S_D 𝒲` at the conjugate plane waves on
the outer region**: the derivative of order `j` in `ξ` of the vertex `(S_D 𝒲)₁'(ℓ + ξ, ξ)` from
`ℓ + ξ` to `ℓ` is `O(|ℓ|⁻¹ |ℓ|⁻ʲ)`, as
`isBigO_iteratedFDeriv_bareFeynmanGaugeFactorSymbols_s₁_outer`.

**Sorried**, as `isBigO_iteratedFDeriv_bareFeynmanGaugeFactorSymbols_s₁_outer`. -/
theorem isBigO_iteratedFDeriv_bareFeynmanGaugeFactorSymbols_s₁'_outer (hc : 1 < c) (j : ℕ)
    (μ : Fin 4) (X : LieSpace hG) :
    (fun x : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) ↦ iteratedFDeriv ℝ j
      (fun p ↦ LinearMap.toContinuousLinearMap
        ((bareFeynmanGaugeFactorSymbols hG).s₁' (x.1 + p) p μ X)) x.2)
      =O[𝓟 (outerPairs c)] fun x ↦ ‖x.1‖⁻¹ * ‖x.1‖⁻¹ ^ j := by
  sorry

/-- **The derivatives of the vertex of second order of `S_D 𝒲` on the outer region** (Supplement
`S-prop:bare-polarisation`, Step 3): the derivative of order `j` in `ξ` of `(S_D 𝒲)₂(ℓ, ξ)` is
`O(|ℓ|⁻² |ℓ|⁻ʲ)`: its two channels (`bareFeynmanGaugeFactorSymbols_s₂_eq_add`) are sums of
products of total degree `-2`, counting the weights `a + a'` of the vertices which vanish at zero
momenta.

**Sorried**, as `isBigO_iteratedFDeriv_bareFeynmanGaugeFactorSymbols_s₁_outer`. -/
theorem isBigO_iteratedFDeriv_bareFeynmanGaugeFactorSymbols_s₂_outer (hc : 1 < c) (j : ℕ)
    (μ ν : Fin 4) (X : LieSpace hG) :
    (fun x : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) ↦ iteratedFDeriv ℝ j
      (fun p ↦ LinearMap.toContinuousLinearMap
        ((bareFeynmanGaugeFactorSymbols hG).s₂ x.1 p μ ν X)) x.2)
      =O[𝓟 (outerPairs c)] fun x ↦ ‖x.1‖⁻¹ ^ 2 * ‖x.1‖⁻¹ ^ j := by
  sorry

/-- **The jet bounds of the vertices of first order of `S_D 𝒲` on the outer region**: on the outer
pairs, `c > 1`, the vertex `(S_D 𝒲)₁(ℓ, ξ)`, as a function of `ξ`, has the jet bounds of every
order with the weight `|ℓ|⁻¹` and the cost `|ℓ|⁻¹`: it is smooth off `2πℤ⁴`
(`isContDiffOff_bareFeynmanGaugeFactorSymbols`), and its derivatives are bounded by
`isBigO_iteratedFDeriv_bareFeynmanGaugeFactorSymbols_s₁_outer`. -/
theorem isBigOJet_bareFeynmanGaugeFactorSymbols_s₁_outer (hc : 1 < c) (n : ℕ) (ν : Fin 4)
    (X : LieSpace hG) :
    IsBigOJet ℝ n (𝓟 (outerPairs c))
      (fun x p ↦ LinearMap.toContinuousLinearMap ((bareFeynmanGaugeFactorSymbols hG).s₁ x.1 p ν X))
      Prod.snd (fun x ↦ ‖x.1‖⁻¹) fun x ↦ ‖x.1‖⁻¹ := by
  refine ⟨eventually_principal.2 fun x hx ↦ ?_, fun j _ ↦
    isBigO_iteratedFDeriv_bareFeynmanGaugeFactorSymbols_s₁_outer hG hc j ν X⟩
  obtain ⟨h₀, h₁, -⟩ := momentumDist_pos_of_mem_outerPairs hc.le hx
  exact (isContDiffOff_bareFeynmanGaugeFactorSymbols hG).contDiffAt_toContinuousLinearMap_s₁ h₀
    h₁ ν X

/-- **The jet bounds of the vertices of first order of `S_D 𝒲` at the conjugate plane waves on the
outer region**: the vertex `(S_D 𝒲)₁'(ℓ + ξ, ξ)`, as a function of `ξ`, has the jet bounds of every
order with the weight `|ℓ|⁻¹` and the cost `|ℓ|⁻¹`. -/
theorem isBigOJet_bareFeynmanGaugeFactorSymbols_s₁'_outer (hc : 1 < c) (n : ℕ) (μ : Fin 4)
    (X : LieSpace hG) :
    IsBigOJet ℝ n (𝓟 (outerPairs c))
      (fun x p ↦ LinearMap.toContinuousLinearMap
        ((bareFeynmanGaugeFactorSymbols hG).s₁' (x.1 + p) p μ X))
      Prod.snd (fun x ↦ ‖x.1‖⁻¹) fun x ↦ ‖x.1‖⁻¹ := by
  refine ⟨eventually_principal.2 fun x hx ↦ ?_, fun j _ ↦
    isBigO_iteratedFDeriv_bareFeynmanGaugeFactorSymbols_s₁'_outer hG hc j μ X⟩
  obtain ⟨h₀, h₁, -⟩ := momentumDist_pos_of_mem_outerPairs hc.le hx
  exact (isContDiffOff_bareFeynmanGaugeFactorSymbols hG).contDiffAt_toContinuousLinearMap_s₁' h₀
    h₁ μ X

/-- **The jet bounds of the vertex of second order of `S_D 𝒲` on the outer region**: the vertex
`(S_D 𝒲)₂(ℓ, ξ)`, as a function of `ξ`, has the jet bounds of every order with the weight `|ℓ|⁻²`
and the cost `|ℓ|⁻¹`. -/
theorem isBigOJet_bareFeynmanGaugeFactorSymbols_s₂_outer (hc : 1 < c) (n : ℕ) (μ ν : Fin 4)
    (X : LieSpace hG) :
    IsBigOJet ℝ n (𝓟 (outerPairs c))
      (fun x p ↦ LinearMap.toContinuousLinearMap
        ((bareFeynmanGaugeFactorSymbols hG).s₂ x.1 p μ ν X))
      Prod.snd (fun x ↦ ‖x.1‖⁻¹ ^ 2) fun x ↦ ‖x.1‖⁻¹ := by
  refine ⟨eventually_principal.2 fun x hx ↦ ?_, fun j _ ↦
    isBigO_iteratedFDeriv_bareFeynmanGaugeFactorSymbols_s₂_outer hG hc j μ ν X⟩
  obtain ⟨h₀, h₁, h₂⟩ := momentumDist_pos_of_mem_outerPairs hc.le hx
  exact (isContDiffOff_bareFeynmanGaugeFactorSymbols hG).contDiffAt_toContinuousLinearMap_s₂ h₀
    h₁ h₂ μ ν X

variable {hG} in
/-- **`isBigOJet_oneLoopSymbol_one` for vertex symbols between the cells of `𝔤^c`**, with the jet
bounds of the vertices in the instances of `VertexSymbols` rather than in those of the normed space
`D → 𝔤^c` of `oneLoopSymbol` (see the implementation notes of
`Core/BareFeynmanGaugeFactorBounds.lean`). -/
theorem isBigOJet_oneLoopSymbol_one_cells {D : Type*} [Fintype D]
    {σ : VertexSymbols (LieSpace hG) D (G.lieCSubmodule hG) D (G.lieCSubmodule hG)} {α : Type*}
    {l : Filter α} {n : ℕ} {x' x : α → EuclideanSpace ℝ (Fin 4)} {w₁ w₁' w₂ κ : α → ℝ}
    (h₁ : ∀ ν X, IsBigOJet ℝ n l
      (fun a p ↦ LinearMap.toContinuousLinearMap (σ.s₁ (x' a) p ν X)) x w₁ κ)
    (h₁' : ∀ μ X, IsBigOJet ℝ n l
      (fun a p ↦ LinearMap.toContinuousLinearMap (σ.s₁' (x' a + p) p μ X)) x w₁' κ)
    (h₂ : ∀ μ ν X, IsBigOJet ℝ n l
      (fun a p ↦ LinearMap.toContinuousLinearMap (σ.s₂ (x' a) p μ ν X)) x w₂ κ) :
    IsBigOJet ℝ n l (fun a p ↦ oneLoopSymbol (fun _ ↦ 1) σ.s₁ σ.s₁' σ.s₂ (x' a) p) x
      (fun a ↦ ‖w₂ a‖ + ‖w₁' a * w₁ a‖) κ :=
  isBigOJet_oneLoopSymbol_one h₁ h₁' h₂

/-- **The jet bounds of the integrand of the factor on the outer region** (Supplement
`S-prop:bare-polarisation`, Step 3): on the outer pairs, `c > 1`, the one-loop integrand of the
factor family with the propagator `1`, as a function of `ξ`, has the jet bounds of every order with
the weight `|ℓ|⁻²` and the cost `|ℓ|⁻¹`: `‖D^j_ξ 𝓜(ℓ, ξ)‖ ≤ C_j |ℓ|^{-2-j}`.  The tadpole of the
vertex of second order and the bubble of the vertices of first order
(`isBigOJet_oneLoopSymbol_one`) have the weights `|ℓ|⁻²` and `|ℓ|⁻¹ |ℓ|⁻¹`. -/
theorem isBigOJet_oneLoopSymbol_bareFeynmanGaugeFactorSymbols_outer (hc : 1 < c) (n : ℕ) :
    IsBigOJet ℝ n (𝓟 (outerPairs c))
      (fun x p ↦ oneLoopSymbol (fun _ ↦ 1) (bareFeynmanGaugeFactorSymbols hG).s₁
        (bareFeynmanGaugeFactorSymbols hG).s₁' (bareFeynmanGaugeFactorSymbols hG).s₂ x.1 p)
      Prod.snd (fun x ↦ ‖x.1‖⁻¹ ^ 2) fun x ↦ ‖x.1‖⁻¹ := by
  have h₁ := isBigOJet_bareFeynmanGaugeFactorSymbols_s₁_outer hG hc n
  have h₁' := isBigOJet_bareFeynmanGaugeFactorSymbols_s₁'_outer hG hc n
  have h₂ := isBigOJet_bareFeynmanGaugeFactorSymbols_s₂_outer hG hc n
  generalize bareFeynmanGaugeFactorSymbols hG = W at h₁ h₁' h₂ ⊢
  refine (isBigOJet_oneLoopSymbol_one_cells (x' := Prod.fst) h₁ h₁' h₂).trans_isBigO
    (IsBigO.of_bound 2 (Eventually.of_forall fun x ↦ le_of_eq ?_))
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity),
    Real.norm_of_nonneg (by positivity)]
  ring

end Jets

end CoreLean.WilsonLoop
