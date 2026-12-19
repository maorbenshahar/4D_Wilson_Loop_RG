import CoreLean.WilsonLoop.Core.BondStencilVertices
import CoreLean.WilsonLoop.Core.FibreSymbol
import CoreLean.WilsonLoop.Core.VertexChainRule
import CoreLean.WilsonLoop.ForMathlib.Topology.Algebra.Module.ModuleTopology

/-!
# The vertices of bond-local stencils at the Bloch waves of a coarser lattice

Supplement `S-sec:symbols` ("Symbols": "for `N` larger than the ranges of the local operators the
fibre of each operator at `U = 1` is its infinite-volume symbol"), `S-eq:vertex-symbols`: the
operators `G(z)` of a field `z` of a fine lattice `(ℤ/N)^4` which are bond-local stencils in `z`
(`IsBondLocalStencil`) are read on the cells of a coarser lattice `(ℤ/K)^4`, `N = sK`, whose
translations act on the fine lattice through charts affine in integer coordinates,
`(h, b) ↦ (s h̃ + o(b), π(b))` (`FundamentalChart.IsAffineIntOver`), as the charts of the tower of
the chain are.  The vertices of `G` at the Bloch waves of the coarse lattice
(`HasBlochVertexSymbolsAlong`) then have symbols which are trigonometric polynomials, the same on
all the large tori (`hasBlochVertexSymbolsAlong_of_isBondLocalStencil`).

A Bloch wave of the coarse lattice is read at a fine point of integer coordinates `z` through the
decomposition `z = s k + o(b)` of the point into a coarse translation `k ∈ ℤ^4` and a point `b` of
the cell (`FundamentalChart.IsAffineIntOver.blochWave_apply_intCast`): on the large tori its value
is `χ(k) u(b)`, and at the plane waves `χ(k) = e^{ip·k}` (`planeWave_zsmul_intCast`).  The vertices
of `G` at a complex field `Z` are the stencil of the vertices of its coefficients at the values of
`Z` on the slots (`IsBondLocalStencil.complexDerivMap_apply`,
`IsBondLocalStencil.complexDeriv₂Map_apply`), so their fibres at the plane wave of `q'`, at the
Bloch waves of `q`, are sums of the vertices of the coefficients with the phases `e^{ip'·k'}` of
the shifts and `e^{ip·k}` of the slots (`stencilBlochSymbol`, `stencilBlochSymbol₂`).

## Main definitions

* `FundamentalChart.IsAffineIntOver cc cf s o π`: the coarse chart `cc` is
  `(h, b) ↦ cf(s h̃ + o(b), π(b))` in the fine chart `cf`.
* `stencilBlochSymbol`, `stencilBlochSymbol₂`: the symbols of the vertices of a bond-local stencil
  at the Bloch waves.

## Main statements

* `FundamentalChart.IsAffineIntChart.isAffineIntOver_self`,
  `FundamentalChart.IsAffineIntChart.prodSnd_isAffineIntOver`: the affine charts of the tower.
* `FundamentalChart.IsAffineIntOver.blochWave_apply_intCast`: the Bloch waves at the points of
  integer coordinates.
* `IsBondLocalStencil.complexDerivMap_apply`, `IsBondLocalStencil.complexDeriv₂Map_apply`: the
  vertices of a bond-local stencil at complex fields.
* `hasBlochVertexSymbolsAlong_of_isBondLocalStencil`: **the vertices of a bond-local stencil at
  the Bloch waves of a coarser lattice have symbols**.

## References

* Supplement (`BALABAN_SUPPLEMENT.tex`) `S-sec:symbols` ("Symbols"), `S-eq:vertex-symbols`.
-/

open Filter Function Representation
open scoped Topology LinearMap.ModuleTopology

noncomputable section

/-! ### Charts affine over a fine chart -/

namespace AddAction.FundamentalChart

variable {d K N : ℕ} {Dc D Y : Type*} [AddAction (Fin d → ZMod K) Y]
  [AddAction (Fin d → ZMod N) Y]

/-- **A chart of the coarse translations affine over a fine chart**: the point `cc(h, b)` is the
point `cf(s h̃ + o(b), π(b))` of the fine chart, `h̃` the representative of `h` in
`(-K/2, K/2]^d` (`ZMod.valMinAbs`), `o(b)` the integer offset and `π(b)` the component of the
point `b` of the cell.  The charts of the cells of the top lattice on the sites and on the bonds of
a level are of this kind over the charts of the level itself (`FundamentalChart.IsAffineIntChart`
over `FundamentalChart.self`). -/
def IsAffineIntOver (cc : FundamentalChart (Fin d → ZMod K) Dc Y)
    (cf : FundamentalChart (Fin d → ZMod N) D Y) (s : ℕ) (o : Dc → Fin d → ℤ) (π : Dc → D) :
    Prop :=
  ∀ h b, cc.equiv (h, b) = cf.equiv ((fun μ ↦ ((s * (h μ).valMinAbs + o b μ : ℤ) : ZMod N)), π b)

variable {cc : FundamentalChart (Fin d → ZMod K) Dc Y} {cf : FundamentalChart (Fin d → ZMod N) D Y}
  {s : ℕ} {o : Dc → Fin d → ℤ} {π : Dc → D}

/-- **The chart at an integer translation**: `cc(k, b) = cf(s k + o(b), π(b))` for every
`k ∈ ℤ^d`, `N = sK`. -/
theorem IsAffineIntOver.equiv_intCast (hc : cc.IsAffineIntOver cf s o π) (hN : s * K = N)
    (k : Fin d → ℤ) (b : Dc) :
    cc.equiv ((fun μ ↦ (k μ : ZMod K)), b) =
      cf.equiv ((fun μ ↦ ((s * k μ + o b μ : ℤ) : ZMod N)), π b) := by
  rw [hc]
  congr 2
  funext μ
  obtain ⟨m, hm⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ K).1
    (ZMod.coe_valMinAbs (k μ : ZMod K))
  refine (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ N).2 ⟨m, ?_⟩
  rw [← hN]
  push_cast
  linear_combination (s : ℤ) * hm

/-- **A Bloch wave at a point of integer coordinates**: on a torus larger than twice the distance
`R` of the point `z` from the offsets, the Bloch wave of `χ` with the values `u` on the cell is,
at the fine point `cf(z, d₀)`, `χ(k) u(b)` for the decomposition `z = s k + o(b)`, `π(b) = d₀`:
the sum over the decompositions in any finite set `S` containing them has this one term. -/
theorem IsAffineIntOver.blochWave_apply_intCast [Fintype Dc] [DecidableEq D] [NeZero N]
    {k V : Type*}
    [CommRing k] [AddCommGroup V] [Module k V] (hc : cc.IsAffineIntOver cf s o π)
    (hN : s * K = N) (χ : AddChar (Fin d → ZMod K) k) (u : Dc → V) (z : Fin d → ℤ) (d₀ : D)
    {R : ℕ} (hR : ∀ b μ, |z μ - o b μ| ≤ R) (hRN : 2 * R < N) (S : Finset (Fin d → ℤ))
    (hS : ∀ b (m : Fin d → ℤ), π b = d₀ → (∀ μ, z μ = s * m μ + o b μ) → m ∈ S) :
    blochWave cc χ u (cf.equiv ((fun μ ↦ (z μ : ZMod N)), d₀)) =
      ∑ b, ∑ m ∈ S, if π b = d₀ ∧ ∀ μ, z μ = s * m μ + o b μ then
        χ (fun μ ↦ (m μ : ZMod K)) • u b else 0 := by
  have : NeZero K := ⟨fun h ↦ NeZero.ne N (by rw [← hN, h, mul_zero])⟩
  obtain ⟨⟨h₀, b₀⟩, he⟩ := cc.equiv.surjective (cf.equiv ((fun μ ↦ (z μ : ZMod N)), d₀))
  have he' := he
  rw [hc] at he'
  obtain ⟨hz, hπ⟩ := Prod.ext_iff.1 (cf.equiv.injective he')
  have hs : (s : ℤ) ≠ 0 := by
    rintro h
    exact NeZero.ne N (by rw [← hN, show s = 0 by exact_mod_cast h, zero_mul])
  -- the decomposition is an equality of integers on the large tori
  have hz' : ∀ μ, z μ = s * (h₀ μ).valMinAbs + o b₀ μ := fun μ ↦ by
    refine ((ZMod.intCast_eq_intCast_iff_of_abs_sub_lt ?_).1 (congrFun hz μ)).symm
    have h1 := abs_le.1 (hR b₀ μ)
    have h2 := abs_le.1 (show |(h₀ μ).valMinAbs| ≤ ((K / 2 : ℕ) : ℤ) by
      rw [Int.abs_eq_natAbs]
      exact_mod_cast ZMod.natAbs_valMinAbs_le (h₀ μ))
    have h3 : 2 * ((K / 2 : ℕ) : ℤ) ≤ K := by exact_mod_cast Nat.mul_div_le K 2
    have h4 : (2 * R : ℤ) < N := by exact_mod_cast hRN
    have h5 : (s : ℤ) * K = N := by exact_mod_cast hN
    have hs0 : (0 : ℤ) ≤ s := by positivity
    rw [abs_lt]
    constructor <;> nlinarith
  have hmem : (fun μ ↦ (h₀ μ).valMinAbs) ∈ S := hS b₀ _ hπ hz'
  rw [← he, blochWave_apply_equiv]
  symm
  rw [Finset.sum_eq_single_of_mem b₀ (Finset.mem_univ _) fun b _ hb ↦ Finset.sum_eq_zero
      fun m _ ↦ ite_eq_right_iff.2 fun hm ↦ absurd ?_ hb,
    Finset.sum_eq_single_of_mem _ hmem fun m _ hm ↦ ite_eq_right_iff.2 fun hm' ↦ absurd ?_ hm,
    ite_eq_left ⟨hπ, hz'⟩]
  · congr 1
    exact congrArg χ (funext fun μ ↦ ZMod.coe_valMinAbs (h₀ μ))
  · funext μ
    have := (hm'.2 μ).symm.trans (hz' μ)
    exact mul_left_cancel₀ hs (by linarith)
  · have h := (hc.equiv_intCast hN m b).trans (by
      rw [show (fun μ ↦ ((s * m μ + o b μ : ℤ) : ZMod N)) = fun μ ↦ (z μ : ZMod N) from
        funext fun μ ↦ by rw [hm.2 μ], hm.1])
    exact (Prod.ext_iff.1 (cc.equiv.injective (h.trans he.symm))).2

/-- **An affine chart of a torus is affine over the chart of the torus itself**
(`FundamentalChart.IsAffineIntChart`, `FundamentalChart.self`). -/
theorem IsAffineIntChart.isAffineIntOver_self [AddAction (Fin d → ZMod K) (Fin d → ZMod N)]
    {c : FundamentalChart (Fin d → ZMod K) Dc (Fin d → ZMod N)} {o : Dc → Fin d → ℤ}
    (hc : c.IsAffineIntChart s o) :
    c.IsAffineIntOver (FundamentalChart.self (Fin d → ZMod N)) s o fun _ ↦ () :=
  fun h b ↦ hc h b

attribute [local instance] AddAction.prodSnd in
/-- **The chart of the fields with components of an affine chart is affine over the chart of the
fields with components of the torus itself** (`FundamentalChart.prodSnd`). -/
theorem IsAffineIntChart.prodSnd_isAffineIntOver [AddAction (Fin d → ZMod K) (Fin d → ZMod N)]
    {c : FundamentalChart (Fin d → ZMod K) Dc (Fin d → ZMod N)} {o : Dc → Fin d → ℤ}
    (hc : c.IsAffineIntChart s o) (ι : Type*) :
    (c.prodSnd ι).IsAffineIntOver ((FundamentalChart.self (Fin d → ZMod N)).prodSnd ι) s
      (fun b ↦ o b.2) fun b ↦ (b.1, ()) := fun h b ↦ by
  rw [prodSnd_equiv_apply, prodSnd_equiv_apply, hc h b.2, self_equiv_apply]

end AddAction.FundamentalChart

namespace CoreLean.WilsonLoop

/-! ### The plane waves at integer translations -/

/-- **The plane wave of `εq` at an integer translation** `k` of a torus larger than twice
`|εk|`: `e^{iεp·k}`, `p` the momentum of `q` (`planeWave_apply_eq_exp_torusMomentum`). -/
theorem planeWave_zsmul_intCast {d K : ℕ} [NeZero K] (ε : ℤ) (q : Fin d → ZMod K)
    (k : Fin d → ℤ) (hk : ∀ i, 2 * |ε * k i| < K) :
    planeWave (ε • q) (fun i ↦ (k i : ZMod K)) =
      Complex.exp (Complex.I * ∑ i, ((ε • torusMomentum q) i * k i : ℝ)) := by
  have h : (ε • q : Fin d → ZMod K) ⬝ᵥ (fun i ↦ (k i : ZMod K)) =
      q ⬝ᵥ fun i ↦ ((ε * k i : ℤ) : ZMod K) := by
    simp only [dotProduct, Pi.smul_apply, zsmul_eq_mul, Int.cast_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have e (i : Fin d) : ((ε * k i : ℤ) : ZMod K).valMinAbs = ε * k i :=
    ZMod.valMinAbs_intCast_of_two_mul_abs_lt (hk i)
  rw [planeWave_apply, h, ← planeWave_apply, planeWave_apply_eq_exp_torusMomentum]
  simp only [e, PiLp.smul_apply, zsmul_eq_mul]
  congr 3
  exact Finset.sum_congr rfl fun i _ ↦ by push_cast; ring

/-! ### The vertices of a bond-local stencil at complex fields -/

section Vertices

variable {D D' J P E E' V₀ W₀ V' W' : Type*} [Fintype D] [Fintype J] [Fintype P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [AddCommGroup E'] [Module ℂ E']
  [NormedAddCommGroup V₀] [NormedSpace ℝ V₀] [FiniteDimensional ℝ V₀]
  [NormedAddCommGroup W₀] [NormedSpace ℝ W₀] [AddCommGroup V'] [Module ℂ V'] [AddCommGroup W']
  [Module ℂ W'] {n : ℕ} [NeZero n] {Y Y' : Type*} [AddAction (Site n) Y] [AddAction (Site n) Y']
  [Fintype Y] [Fintype Y'] {c : AddAction.FundamentalChart (Site n) D Y}
  {c' : AddAction.FundamentalChart (Site n) D' Y'} {v : P → Fin 4 → ℤ} {κ : J → Fin 4}
  {w : J → Fin 4 → ℤ} {C : P → D' → D → (J → E) → V₀ →L[ℝ] W₀}
  {A : (Fin 4 × Site n → E) → PiLp 2 (fun _ : Y ↦ V₀) →L[ℝ] PiLp 2 (fun _ : Y' ↦ W₀)}
  (eE : RealForm E E') (e₀ : RealForm V₀ V') (e₀' : RealForm W₀ W')

/-- The values of a field on the bonds at the slots `(κ_j, x + w_j)` of the site `x`, a complex
linear map. -/
def slotValues (κ : J → Fin 4) (w : J → Fin 4 → ℤ) (x : Site n) :
    (Fin 4 × Site n → E') →ₗ[ℂ] (J → E') :=
  LinearMap.funLeft ℂ E' fun j ↦ (κ j, x + fun i ↦ (w j i : ZMod n))

omit [Fintype J] [NeZero n] in
@[simp]
theorem slotValues_apply (κ : J → Fin 4) (w : J → Fin 4 → ℤ) (x : Site n)
    (Z : Fin 4 × Site n → E') (j : J) :
    slotValues κ w x Z j = Z (κ j, x + fun i ↦ (w j i : ZMod n)) :=
  rfl

/-- **The vertex of first order of a bond-local stencil at a complex field** `Z`: the stencil
whose coefficients are the vertices `C̃¹_{r d' d}` of the coefficients at the values of `Z` on the
slots, `(G̃₁[Z] g)(x, d') = Σ_r Σ_d C̃¹_{r d' d}[(Z(κ_j, x + w_j))_j] g(x + v_r, d)`
(`IsBondLocalStencil.ofLp_fderiv_apply`; both sides are complex linear in `Z` and agree on the
real fields, `RealForm.ext_incl`). -/
theorem IsBondLocalStencil.complexDerivMap_apply (hA : IsBondLocalStencil c c' v κ w C A)
    (hC : ∀ r d' d, ContDiffAt ℝ 1 (C r d' d) 0) (Z : Fin 4 × Site n → E') (g : Y → V')
    (x : Site n) (d' : D') :
    complexDerivMap (RealForm.pi fun _ : Fin 4 × Site n ↦ eE) (RealForm.piLp (fun _ : Y ↦ e₀) 2)
        (RealForm.piLp (fun _ : Y' ↦ e₀') 2) A Z g (c'.equiv (x, d')) =
      ∑ r, ∑ d, complexDerivMap (RealForm.pi fun _ : J ↦ eE) e₀ e₀' (C r d' d)
        (slotValues κ w x Z) (g (c.equiv (x + fun i ↦ (v r i : ZMod n), d))) := by
  let T : (Fin 4 × Site n → E') →ₗ[ℂ] W' := LinearMap.proj (c'.equiv (x, d')) ∘ₗ
    (complexDerivMap (RealForm.pi fun _ : Fin 4 × Site n ↦ eE) (RealForm.piLp (fun _ : Y ↦ e₀) 2)
      (RealForm.piLp (fun _ : Y' ↦ e₀') 2) A).flip g
  let T' : (Fin 4 × Site n → E') →ₗ[ℂ] W' := ∑ r, ∑ d,
    (complexDerivMap (RealForm.pi fun _ : J ↦ eE) e₀ e₀' (C r d' d)).flip
      (g (c.equiv (x + fun i ↦ (v r i : ZMod n), d))) ∘ₗ slotValues κ w x
  have h : T = T' := RealForm.ext_incl (RealForm.pi fun _ : Fin 4 × Site n ↦ eE) fun z ↦ by
    simp only [T, T', LinearMap.comp_apply, LinearMap.flip_apply, complexDerivMap_incl,
      LinearMap.coe_proj, Function.eval, LinearMap.sum_apply]
    rw [RealForm.piLp_extendHom_apply_eq_sum e₀ e₀'
      (fun k : P × D ↦ c.equiv (x + fun i ↦ (v k.1 i : ZMod n), k.2))
      (fun k ↦ (fderiv ℝ (C k.1 d' k.2) 0
        (fun j ↦ z (κ j, x + fun i ↦ (w j i : ZMod n))) : V₀ →ₗ[ℝ] W₀))
      (fun a ↦ by
        rw [ContinuousLinearMap.coe_coe, hA.ofLp_fderiv_apply hC, Fintype.sum_prod_type]
        rfl), Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun d _ ↦ ?_
    rw [show slotValues κ w x ((RealForm.pi fun _ ↦ eE).incl z) =
      (RealForm.pi fun _ : J ↦ eE).incl fun j ↦ z (κ j, x + fun i ↦ (w j i : ZMod n)) from rfl,
      complexDerivMap_incl]
  simpa [T, T'] using LinearMap.congr_fun h Z

/-- **The vertex of second order of a bond-local stencil at complex fields** `Z`, `Z'`: the
stencil of the vertices of second order of the coefficients at the values of `Z` and `Z'` on the
slots (`IsBondLocalStencil.ofLp_fderiv_fderiv_apply`). -/
theorem IsBondLocalStencil.complexDeriv₂Map_apply (hA : IsBondLocalStencil c c' v κ w C A)
    (hC : ∀ r d' d, ContDiffAt ℝ 2 (C r d' d) 0) (Z Z' : Fin 4 × Site n → E') (g : Y → V')
    (x : Site n) (d' : D') :
    complexDeriv₂Map (RealForm.pi fun _ : Fin 4 × Site n ↦ eE) (RealForm.piLp (fun _ : Y ↦ e₀) 2)
        (RealForm.piLp (fun _ : Y' ↦ e₀') 2) A Z Z' g (c'.equiv (x, d')) =
      ∑ r, ∑ d, complexDeriv₂Map (RealForm.pi fun _ : J ↦ eE) e₀ e₀' (C r d' d)
        (slotValues κ w x Z) (slotValues κ w x Z')
        (g (c.equiv (x + fun i ↦ (v r i : ZMod n), d))) := by
  let T : (Fin 4 × Site n → E') →ₗ[ℂ] (Fin 4 × Site n → E') →ₗ[ℂ] W' :=
    (complexDeriv₂Map (RealForm.pi fun _ : Fin 4 × Site n ↦ eE)
      (RealForm.piLp (fun _ : Y ↦ e₀) 2) (RealForm.piLp (fun _ : Y' ↦ e₀') 2) A).compr₂
      (LinearMap.proj (c'.equiv (x, d')) ∘ₗ LinearMap.applyₗ g)
  let T' : (Fin 4 × Site n → E') →ₗ[ℂ] (Fin 4 × Site n → E') →ₗ[ℂ] W' := ∑ r, ∑ d,
    ((complexDeriv₂Map (RealForm.pi fun _ : J ↦ eE) e₀ e₀' (C r d' d)).compr₂
      (LinearMap.applyₗ (g (c.equiv (x + fun i ↦ (v r i : ZMod n), d))))).compl₁₂
      (slotValues κ w x) (slotValues κ w x)
  have h : T = T' := RealForm.ext_incl (RealForm.pi fun _ : Fin 4 × Site n ↦ eE) fun z ↦
    RealForm.ext_incl (RealForm.pi fun _ : Fin 4 × Site n ↦ eE) fun z' ↦ by
      simp only [T, T', LinearMap.compr₂_apply, LinearMap.comp_apply, LinearMap.applyₗ_apply_apply,
        complexDeriv₂Map_incl_incl, LinearMap.coe_proj, Function.eval, LinearMap.sum_apply,
        LinearMap.compl₁₂_apply]
      rw [RealForm.piLp_extendHom_apply_eq_sum e₀ e₀'
        (fun k : P × D ↦ c.equiv (x + fun i ↦ (v k.1 i : ZMod n), k.2))
        (fun k ↦ (fderiv ℝ (fderiv ℝ (C k.1 d' k.2)) 0
          (fun j ↦ z (κ j, x + fun i ↦ (w j i : ZMod n)))
          (fun j ↦ z' (κ j, x + fun i ↦ (w j i : ZMod n))) : V₀ →ₗ[ℝ] W₀))
        (fun a ↦ by
          rw [ContinuousLinearMap.coe_coe, hA.ofLp_fderiv_fderiv_apply hC, Fintype.sum_prod_type]
          rfl), Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun d _ ↦ ?_
      rw [show slotValues κ w x ((RealForm.pi fun _ ↦ eE).incl z) =
          (RealForm.pi fun _ : J ↦ eE).incl fun j ↦ z (κ j, x + fun i ↦ (w j i : ZMod n)) from rfl,
        show slotValues κ w x ((RealForm.pi fun _ ↦ eE).incl z') =
          (RealForm.pi fun _ : J ↦ eE).incl fun j ↦ z' (κ j, x + fun i ↦ (w j i : ZMod n)) from rfl,
        complexDeriv₂Map_incl_incl]
  have := LinearMap.congr_fun (LinearMap.congr_fun h Z) Z'
  simpa [T, T'] using this

end Vertices

/-! ### The symbols -/

/-- **The phase `e^{ip·m}` of an integer translation `m` at the momentum `p`.** -/
def intPhase {d : ℕ} (p : EuclideanSpace ℝ (Fin d)) (m : Fin d → ℤ) : ℂ :=
  Complex.exp (Complex.I * ∑ i, (p i * m i : ℝ))

theorem continuous_intPhase {d : ℕ} (m : Fin d → ℤ) :
    Continuous fun p : EuclideanSpace ℝ (Fin d) ↦ intPhase p m := by
  unfold intPhase
  fun_prop

theorem intPhase_add_of_mem_cubicLattice {d : ℕ} (p : EuclideanSpace ℝ (Fin d))
    {ℓ : EuclideanSpace ℝ (Fin d)} (hℓ : ℓ ∈ EuclideanSpace.cubicLattice (Fin d) Real.pi)
    (m : Fin d → ℤ) : intPhase (p + ℓ) m = intPhase p m :=
  exp_I_mul_sum_add_of_mem_cubicLattice p hℓ m

section Symbols

variable {D D' Dc Dc' Dz J P E E' V₀ W₀ V' W' : Type*} [Fintype Dc] [Fintype Dz] [Fintype D]
  [Fintype P] [Fintype J] [DecidableEq D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [AddCommGroup E'] [Module ℂ E']
  [NormedAddCommGroup V₀] [NormedSpace ℝ V₀] [NormedAddCommGroup W₀] [NormedSpace ℝ W₀]
  [AddCommGroup V'] [Module ℂ V'] [AddCommGroup W'] [Module ℂ W']
  (S : Finset (Fin 4 → ℤ)) (s : ℕ)

/-- **The integer translations of the decompositions of the points of a stencil**: the
candidates `(z - o(b)) / s` for the decompositions `z = s m + o(b)` of the points `o'(b') + v_r` of
the shifts and `o'(b') + w_j` of the slots
(`FundamentalChart.IsAffineIntOver.blochWave_apply_intCast`). -/
def stencilShiftSet [Fintype Dc'] (o : Dc → Fin 4 → ℤ) (o' : Dc' → Fin 4 → ℤ)
    (oz : Dz → Fin 4 → ℤ) (v : P → Fin 4 → ℤ) (w : J → Fin 4 → ℤ) : Finset (Fin 4 → ℤ) :=
  (Finset.univ : Finset (Dc' × P × Dc)).image
      (fun x μ ↦ (o' x.1 μ + v x.2.1 μ - o x.2.2 μ) / s) ∪
    (Finset.univ : Finset (Dc' × J × Dz)).image fun x μ ↦ (o' x.1 μ + w x.2.1 μ - oz x.2.2 μ) / s

/-- **The values of a Bloch wave at the shifts of a stencil, as a symbol**: at the momentum `p'`,
the values `v` on the cells `Dc` (offsets `o`, components `π`) read at the points
`o'(b') + v_r` of the component `d`, `Σ_{b, m} [π b = d, o'(b') + v_r = s m + o(b)] e^{ip'·m} v(b)`
(`FundamentalChart.IsAffineIntOver.blochWave_apply_intCast`). -/
def stencilReading (o : Dc → Fin 4 → ℤ) (π : Dc → D) (o' : Dc' → Fin 4 → ℤ) (v : P → Fin 4 → ℤ)
    (p' : EuclideanSpace ℝ (Fin 4)) : (Dc → V') →ₗ[ℂ] (P × D × Dc' → V') :=
  ∑ b, ∑ m ∈ S, intPhase p' m • LinearMap.pi fun x : P × D × Dc' ↦
    if π b = x.2.1 ∧ ∀ μ, o' x.2.2 μ + v x.1 μ = s * m μ + o b μ then LinearMap.proj b else 0

/-- **The values of a Bloch wave on the bonds at the slots of a stencil, as a symbol**: at the
momentum `P`, the values `u` on the cells `Dz` of the bonds read at the slots
`(κ_j, o'(b') + w_j)`. -/
def stencilSlots (oz : Dz → Fin 4 → ℤ) (πz : Dz → Fin 4 × Unit) (o' : Dc' → Fin 4 → ℤ)
    (κ : J → Fin 4) (w : J → Fin 4 → ℤ) (P : EuclideanSpace ℝ (Fin 4)) :
    (Dz → E') →ₗ[ℂ] (Dc' → J → E') :=
  ∑ bz, ∑ m ∈ S, intPhase P m • LinearMap.pi fun b' ↦ LinearMap.pi fun j ↦
    if πz bz = (κ j, ()) ∧ ∀ μ, o' b' μ + w j μ = s * m μ + oz bz μ then LinearMap.proj bz else 0

variable (eE : RealForm E E') (e₀ : RealForm V₀ V') (e₀' : RealForm W₀ W')

/-- **The contraction of the vertices of the coefficients of a stencil**: the values `Z̃` at the
slots and `X` at the shifts give `b' ↦ Σ_r Σ_d C̃¹_{r π'(b') d}[Z̃(b')] X(r, d, b')`. -/
def stencilContract (π' : Dc' → D') (C : P → D' → D → (J → E) → V₀ →L[ℝ] W₀) :
    (Dc' → J → E') →ₗ[ℂ] (P × D × Dc' → V') →ₗ[ℂ] (Dc' → W') :=
  LinearMap.mk₂ ℂ (fun Z X b' ↦ ∑ r, ∑ d, complexDerivMap (RealForm.pi fun _ : J ↦ eE) e₀ e₀'
      (C r (π' b') d) (Z b') (X (r, d, b')))
    (fun _ _ _ ↦ funext fun _ ↦ by simp [Finset.sum_add_distrib])
    (fun _ _ _ ↦ funext fun _ ↦ by simp [Finset.smul_sum])
    (fun _ _ _ ↦ funext fun _ ↦ by simp [Finset.sum_add_distrib])
    (fun _ _ _ ↦ funext fun _ ↦ by simp [Finset.smul_sum])

/-- **The contraction of the vertices of second order of the coefficients of a stencil.** -/
def stencilContract₂ (π' : Dc' → D') (C : P → D' → D → (J → E) → V₀ →L[ℝ] W₀) :
    (Dc' → J → E') →ₗ[ℂ] (Dc' → J → E') →ₗ[ℂ] (P × D × Dc' → V') →ₗ[ℂ] (Dc' → W') :=
  LinearMap.mk₂ ℂ (fun Z Z' ↦ LinearMap.pi fun b' ↦ ∑ r, ∑ d,
      complexDeriv₂Map (RealForm.pi fun _ : J ↦ eE) e₀ e₀' (C r (π' b') d) (Z b') (Z' b') ∘ₗ
        LinearMap.proj (r, d, b'))
    (fun _ _ _ ↦ LinearMap.ext fun _ ↦ funext fun _ ↦ by simp [Finset.sum_add_distrib])
    (fun _ _ _ ↦ LinearMap.ext fun _ ↦ funext fun _ ↦ by simp [Finset.smul_sum])
    (fun _ _ _ ↦ LinearMap.ext fun _ ↦ funext fun _ ↦ by simp [Finset.sum_add_distrib])
    (fun _ _ _ ↦ LinearMap.ext fun _ ↦ funext fun _ ↦ by simp [Finset.smul_sum])

variable (o : Dc → Fin 4 → ℤ) (π : Dc → D) (o' : Dc' → Fin 4 → ℤ) (π' : Dc' → D')
  (oz : Dz → Fin 4 → ℤ) (πz : Dz → Fin 4 × Unit) (v : P → Fin 4 → ℤ) (κ : J → Fin 4)
  (w : J → Fin 4 → ℤ) (C : P → D' → D → (J → E) → V₀ →L[ℝ] W₀)

/-- **The symbol of the vertices of first order of a bond-local stencil at the Bloch waves of
`εq`**: `u ↦ (v ↦ (b' ↦ Σ_r Σ_d C̃¹_{r π'(b') d}[Z̃_u(b')] X_v(r, d, b')))`, with the values
`Z̃_u` of the Bloch wave of `u` at the slots at the momentum `εp` (`stencilSlots`) and the values
`X_v` of the Bloch wave of `v` at the shifts at the momentum `p'` (`stencilReading`). -/
def stencilBlochSymbol (ε : ℤ) (p' p : EuclideanSpace ℝ (Fin 4)) :
    (Dz → E') →ₗ[ℂ] (Dc → V') →ₗ[ℂ] (Dc' → W') :=
  (LinearMap.lcomp ℂ (Dc' → W') (stencilReading S s o π o' v p') ∘ₗ
    stencilContract eE e₀ e₀' π' C) ∘ₗ stencilSlots S s oz πz o' κ w (ε • p)

/-- **The symbol of the vertices of second order of a bond-local stencil at the Bloch waves of
`-q` and `q`.** -/
def stencilBlochSymbol₂ (p' p : EuclideanSpace ℝ (Fin 4)) :
    (Dz → E') →ₗ[ℂ] (Dz → E') →ₗ[ℂ] (Dc → V') →ₗ[ℂ] (Dc' → W') :=
  ((stencilContract₂ eE e₀ e₀' π' C).compl₁₂ (stencilSlots S s oz πz o' κ w (-p))
    (stencilSlots S s oz πz o' κ w p)).compr₂ (LinearMap.lcomp ℂ (Dc' → W')
      (stencilReading S s o π o' v p'))

end Symbols

/-! ### The symbols are periodic trigonometric polynomials -/

section SymbolProps

variable {D D' Dc Dc' Dz J P E E' V₀ W₀ V' W' : Type*} [Fintype Dc] [Finite Dc'] [Fintype Dz]
  [Fintype D] [Fintype P] [Fintype J] [DecidableEq D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [AddCommGroup E'] [Module ℂ E'] [FiniteDimensional ℂ E']
  [NormedAddCommGroup V₀] [NormedSpace ℝ V₀] [NormedAddCommGroup W₀] [NormedSpace ℝ W₀]
  [AddCommGroup V'] [Module ℂ V'] [FiniteDimensional ℂ V'] [AddCommGroup W'] [Module ℂ W']
  [FiniteDimensional ℂ W'] (S : Finset (Fin 4 → ℤ)) (s : ℕ) (eE : RealForm E E')
  (e₀ : RealForm V₀ V') (e₀' : RealForm W₀ W') (o : Dc → Fin 4 → ℤ) (π : Dc → D)
  (o' : Dc' → Fin 4 → ℤ) (π' : Dc' → D') (oz : Dz → Fin 4 → ℤ) (πz : Dz → Fin 4 × Unit)
  (v : P → Fin 4 → ℤ) (κ : J → Fin 4) (w : J → Fin 4 → ℤ) (C : P → D' → D → (J → E) → V₀ →L[ℝ] W₀)

omit [Finite Dc'] [Fintype D] [Fintype P] [FiniteDimensional ℂ V'] in
theorem continuous_stencilReading :
    Continuous (stencilReading (V' := V') S s o π o' v) := by
  unfold stencilReading
  exact
  continuous_finsetSum _ fun _ _ ↦ continuous_finsetSum _ fun m _ ↦
    (continuous_intPhase m).smul continuous_const

omit [Finite Dc'] [Fintype J] [FiniteDimensional ℂ E'] in
theorem continuous_stencilSlots :
    Continuous (stencilSlots (E' := E') S s oz πz o' κ w) := by
  unfold stencilSlots
  exact
  continuous_finsetSum _ fun _ _ ↦ continuous_finsetSum _ fun m _ ↦
    (continuous_intPhase m).smul continuous_const

omit [Finite Dc'] [Fintype D] [Fintype P] [FiniteDimensional ℂ V'] in
theorem stencilReading_add_of_mem_cubicLattice (p' : EuclideanSpace ℝ (Fin 4))
    {ℓ : EuclideanSpace ℝ (Fin 4)} (hℓ : ℓ ∈ EuclideanSpace.cubicLattice (Fin 4) Real.pi) :
    stencilReading (V' := V') S s o π o' v (p' + ℓ) = stencilReading S s o π o' v p' := by
  simp only [stencilReading, intPhase_add_of_mem_cubicLattice _ hℓ]

omit [Finite Dc'] [Fintype J] [FiniteDimensional ℂ E'] in
theorem stencilSlots_add_of_mem_cubicLattice (P' : EuclideanSpace ℝ (Fin 4))
    {ℓ : EuclideanSpace ℝ (Fin 4)} (hℓ : ℓ ∈ EuclideanSpace.cubicLattice (Fin 4) Real.pi) :
    stencilSlots (E' := E') S s oz πz o' κ w (P' + ℓ) = stencilSlots S s oz πz o' κ w P' := by
  simp only [stencilSlots, intPhase_add_of_mem_cubicLattice _ hℓ]

omit [FiniteDimensional ℂ E'] in
/-- **The symbol of the vertices of first order is continuous** in both momenta (it is a
trigonometric polynomial). -/
theorem continuous_stencilBlochSymbol_apply (ε : ℤ) (u : Dz → E') :
    Continuous fun x : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) ↦
      stencilBlochSymbol S s eE e₀ e₀' o π o' π' oz πz v κ w C ε x.1 x.2 u :=
  Continuous.linearMap_comp
    ((IsModuleTopology.continuous_of_linearMap
      (stencilContract eE e₀ e₀' π' C ∘ₗ LinearMap.applyₗ u)).comp
      ((continuous_stencilSlots S s (oz := oz) (πz := πz) (o' := o') κ w).comp
        ((continuous_const_smul ε).comp continuous_snd)))
    ((continuous_stencilReading S s (o := o) (π := π) (o' := o') v).comp continuous_fst)

theorem continuous_stencilBlochSymbol₂_apply (u u' : Dz → E') :
    Continuous fun x : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) ↦
      stencilBlochSymbol₂ S s eE e₀ e₀' o π o' π' oz πz v κ w C x.1 x.2 u u' :=
  Continuous.linearMap_comp
    ((IsModuleTopology.continuous_bilinear_of_finite_left
      ((stencilContract₂ eE e₀ e₀' π' C).compl₁₂ (LinearMap.applyₗ u)
        (LinearMap.applyₗ u'))).comp
      ((((continuous_stencilSlots S s (oz := oz) (πz := πz) (o' := o') κ w).comp
        continuous_neg).comp continuous_snd).prodMk
        ((continuous_stencilSlots S s (oz := oz) (πz := πz) (o' := o') κ w).comp continuous_snd)))
    ((continuous_stencilReading S s (o := o) (π := π) (o' := o') v).comp continuous_fst)

end SymbolProps

/-! ### The vertices of a bond-local stencil at the Bloch waves -/

/-- A bound on the absolute values of a function on a finite type. -/
theorem exists_abs_le_of_finite {T : Type*} [Finite T] (f : T → ℤ) :
    ∃ R : ℕ, ∀ t, |f t| ≤ R := by
  have := Fintype.ofFinite T
  exact ⟨Finset.univ.sup fun t ↦ (f t).natAbs, fun t ↦ by
    rw [Int.abs_eq_natAbs]
    exact_mod_cast Finset.le_sup (f := fun t ↦ (f t).natAbs) (Finset.mem_univ t)⟩

section Main

attribute [local instance] AddAction.prodSnd

variable {α : Type*} {l : Filter α} {K N : α → ℕ} [∀ a, NeZero (K a)] [∀ a, NeZero (N a)]
  {D D' Dc Dc' Dz J P E E' V₀ W₀ V' W' : Type*} [Fintype D] [DecidableEq D]
  [Fintype Dc] [Fintype Dc'] [Fintype Dz] [Fintype J] [Fintype P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [AddCommGroup E'] [Module ℂ E'] [FiniteDimensional ℂ E']
  [NormedAddCommGroup V₀] [NormedSpace ℝ V₀] [FiniteDimensional ℝ V₀]
  [NormedAddCommGroup W₀] [NormedSpace ℝ W₀]
  [AddCommGroup V'] [Module ℂ V'] [FiniteDimensional ℂ V'] [AddCommGroup W'] [Module ℂ W']
  [FiniteDimensional ℂ W'] {Y Y' : α → Type*} [∀ a, Fintype (Y a)] [∀ a, Fintype (Y' a)]
  [∀ a, AddAction (Site (N a)) (Y a)] [∀ a, AddAction (Site (N a)) (Y' a)]
  [∀ a, AddAction (Site (K a)) (Y a)] [∀ a, AddAction (Site (K a)) (Y' a)]
  [∀ a, AddAction (Site (K a)) (Site (N a))]

/-- **The vertices of a bond-local stencil at the Bloch waves of a coarser lattice have
symbols** (Supplement `S-sec:symbols`, "Symbols", `S-eq:vertex-symbols`): on the fine tori
`(ℤ/N_a)^4`, `N_a = s K_a`, `K_a → ∞` along `l`, let the families `G_a(q)` of operators of a field
`z` on the bonds be bond-local stencils in `z` with fixed shifts, slots and coefficients
(`IsBondLocalStencil`) in the fine charts `cf`, `c'f`, and let the charts `c`, `c'`, `cz` of the
translations of the coarse tori on the fields and on the bonds be affine over the fine charts
(`FundamentalChart.IsAffineIntOver`).  Then the vertices of `G` at the Bloch waves have the
symbols `stencilBlochSymbol` (at the Bloch waves of `q`, `-q` and `0`) and `stencilBlochSymbol₂`,
continuous trigonometric polynomials, the same on all the large tori
(`HasBlochVertexSymbolsAlong`): the vertices are the stencils of the vertices of the coefficients
at the values of the Bloch waves on the slots (`IsBondLocalStencil.complexDerivMap_apply`,
`IsBondLocalStencil.complexDeriv₂Map_apply`), and these values, like those of the Bloch waves at
the shifts, are phases times values on the cell on the large tori
(`FundamentalChart.IsAffineIntOver.blochWave_apply_intCast`, `planeWave_zsmul_intCast`). -/
theorem hasBlochVertexSymbolsAlong_of_isBondLocalStencil (hK : Tendsto K l atTop) {s : ℕ}
    (hN : ∀ a, s * K a = N a) {cf : ∀ a, AddAction.FundamentalChart (Site (N a)) D (Y a)}
    {c'f : ∀ a, AddAction.FundamentalChart (Site (N a)) D' (Y' a)}
    {c : ∀ a, AddAction.FundamentalChart (Site (K a)) Dc (Y a)}
    {c' : ∀ a, AddAction.FundamentalChart (Site (K a)) Dc' (Y' a)}
    {cz : ∀ a, AddAction.FundamentalChart (Site (K a)) Dz (Fin 4 × Site (N a))}
    {o : Dc → Fin 4 → ℤ} {π : Dc → D} {o' : Dc' → Fin 4 → ℤ} {π' : Dc' → D'}
    {oz : Dz → Fin 4 → ℤ} {πz : Dz → Fin 4 × Unit}
    (hc : ∀ a, (c a).IsAffineIntOver (cf a) s o π)
    (hc' : ∀ a, (c' a).IsAffineIntOver (c'f a) s o' π')
    (hcz : ∀ a, (cz a).IsAffineIntOver
      ((AddAction.FundamentalChart.self (Site (N a))).prodSnd (Fin 4)) s oz πz)
    {v : P → Fin 4 → ℤ} {κ : J → Fin 4} {w : J → Fin 4 → ℤ}
    {C : P → D' → D → (J → E) → V₀ →L[ℝ] W₀} (hC : ∀ r d' d, ContDiffAt ℝ 2 (C r d' d) 0)
    {G : ∀ a, Site (K a) → (Fin 4 × Site (N a) → E) →
      PiLp 2 (fun _ : Y a ↦ V₀) →L[ℝ] PiLp 2 (fun _ : Y' a ↦ W₀)}
    (hG : ∀ a q, IsBondLocalStencil (cf a) (c'f a) v κ w C (G a q)) (eE : RealForm E E')
    (e₀ : RealForm V₀ V') (e₀' : RealForm W₀ W') :
    HasBlochVertexSymbolsAlong l c c' cz (fun a ↦ RealForm.piLp (fun _ : Y a ↦ e₀) 2)
      (fun a ↦ RealForm.piLp (fun _ : Y' a ↦ e₀') 2)
      (fun a ↦ RealForm.pi fun _ : Fin 4 × Site (N a) ↦ eE) G
      (stencilBlochSymbol (stencilShiftSet s o o' oz v w) s eE e₀ e₀' o π o' π' oz πz v κ w C 1)
      (stencilBlochSymbol (stencilShiftSet s o o' oz v w) s eE e₀ e₀' o π o' π' oz πz v κ w C
        (-1))
      (fun p' ↦ stencilBlochSymbol (stencilShiftSet s o o' oz v w) s eE e₀ e₀' o π o' π' oz πz v
        κ w C 0 p' 0)
      (stencilBlochSymbol₂ (stencilShiftSet s o o' oz v w) s eE e₀ e₀' o π o' π' oz πz v κ w
        C) := by
  classical
  set S := stencilShiftSet s o o' oz v w with hSdef
  -- the bounds of the decompositions and of the translations
  obtain ⟨R₁, hR₁⟩ := exists_abs_le_of_finite
    fun x : Dc' × P × Dc × Fin 4 ↦ o' x.1 x.2.2.2 + v x.2.1 x.2.2.2 - o x.2.2.1 x.2.2.2
  obtain ⟨R₂, hR₂⟩ := exists_abs_le_of_finite
    fun x : Dc' × J × Dz × Fin 4 ↦ o' x.1 x.2.2.2 + w x.2.1 x.2.2.2 - oz x.2.2.1 x.2.2.2
  obtain ⟨R₃, hR₃⟩ : ∃ R₃ : ℕ, ∀ m ∈ S, ∀ i, |m i| ≤ R₃ :=
    ⟨S.sup fun m ↦ ∑ i, (m i).natAbs, fun m hm i ↦ by
      rw [Int.abs_eq_natAbs, Nat.cast_le]
      exact (Finset.single_le_sum (fun j _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans
        (Finset.le_sup (f := fun m : Fin 4 → ℤ ↦ ∑ i, (m i).natAbs) hm)⟩
  have hev : ∀ᶠ a in l, s ≠ 0 ∧ 2 * (R₁ + R₂) < N a ∧ 2 * R₃ < K a := by
    filter_upwards [hK.eventually_ge_atTop (2 * (R₁ + R₂ + R₃) + 1)] with a ha
    have hs : s ≠ 0 := fun h ↦ NeZero.ne (N a) (by rw [← hN a, h, zero_mul])
    have : K a ≤ N a := by
      rw [← hN a]
      exact Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hs)
    exact ⟨hs, by omega, by omega⟩
  -- the decompositions lie in `S`
  have hSmem (hs : s ≠ 0) (z : Fin 4 → ℤ) (x : Fin 4 → ℤ) (m : Fin 4 → ℤ)
      (hm : ∀ μ, z μ = s * m μ + x μ) : m = fun μ ↦ (z μ - x μ) / s := funext fun μ ↦ by
    rw [hm μ, add_sub_cancel_right, Int.mul_ediv_cancel_left _ (by exact_mod_cast hs)]
  -- the phases of the translations of `S`
  have hphase : ∀ᶠ a in l, ∀ (ε : ℤ), |ε| ≤ 1 → ∀ (q : Site (K a)), ∀ m ∈ S,
      planeWave (ε • q) (fun i ↦ (m i : ZMod (K a))) = intPhase (ε • torusMomentum q) m := by
    filter_upwards [hev] with a ha ε hε q m hm
    refine planeWave_zsmul_intCast ε q m fun i ↦ ?_
    rw [abs_mul]
    have h1 := hR₃ m hm i
    have h2 : (2 * R₃ : ℤ) < K a := by exact_mod_cast ha.2.2
    nlinarith [abs_nonneg ε, abs_nonneg (m i)]
  -- the Bloch waves of the fields at the shifts
  have hread : ∀ᶠ a in l, ∀ (q' : Site (K a)) (vv : Dc → V') (b' : Dc') (r : P) (d : D),
      blochWave (c a) (planeWave q') vv
          ((cf a).equiv ((fun μ ↦ ((o' b' μ + v r μ : ℤ) : ZMod (N a))), d)) =
        stencilReading S s o π o' v (torusMomentum q') vv (r, d, b') := by
    filter_upwards [hev, hphase] with a ha hph q' vv b' r d
    rw [(hc a).blochWave_apply_intCast (hN a) _ vv (fun μ ↦ o' b' μ + v r μ) d (R := R₁ + R₂)
      (fun b μ ↦ (hR₁ (b', r, b, μ)).trans (by omega)) (by omega) S fun b m _ hm ↦ by
        rw [hSmem ha.1 _ _ m hm]
        exact Finset.mem_union_left _ (Finset.mem_image.2 ⟨(b', r, b), Finset.mem_univ _, rfl⟩)]
    simp only [stencilReading, LinearMap.sum_apply, Finset.sum_apply, LinearMap.smul_apply,
      Pi.smul_apply, LinearMap.pi_apply]
    refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun m hm ↦ ?_
    split_ifs with h
    · have := hph 1 (by norm_num) q' m hm
      rw [one_smul, one_smul] at this
      rw [LinearMap.proj_apply, this]
    · rw [LinearMap.zero_apply, smul_zero]
  -- the Bloch waves on the bonds at the slots
  have hslot : ∀ᶠ a in l, ∀ (ε : ℤ), |ε| ≤ 1 → ∀ (q : Site (K a)) (u : Dz → E') (b' : Dc'),
      slotValues κ w (fun μ ↦ ((o' b' μ : ℤ) : ZMod (N a)))
          (blochWave (cz a) (planeWave (ε • q)) u) =
        stencilSlots S s oz πz o' κ w (ε • torusMomentum q) u b' := by
    filter_upwards [hev, hphase] with a ha hph ε hε q u b'
    funext j
    have hpt : ((κ j, (fun μ ↦ ((o' b' μ : ℤ) : ZMod (N a))) +
        fun i ↦ ((w j i : ℤ) : ZMod (N a))) : Fin 4 × Site (N a)) =
        ((AddAction.FundamentalChart.self (Site (N a))).prodSnd (Fin 4)).equiv
          ((fun μ ↦ ((o' b' μ + w j μ : ℤ) : ZMod (N a))), (κ j, ())) := by
      rw [AddAction.FundamentalChart.prodSnd_equiv_apply,
        AddAction.FundamentalChart.self_equiv_apply]
      congr 1
      funext μ
      push_cast
      rfl
    rw [slotValues_apply, hpt, (hcz a).blochWave_apply_intCast (hN a) _ u
      (fun μ ↦ o' b' μ + w j μ) (κ j, ()) (R := R₁ + R₂)
      (fun bz μ ↦ (hR₂ (b', j, bz, μ)).trans (by omega)) (by omega) S fun bz m _ hm ↦ by
        rw [hSmem ha.1 _ _ m hm]
        exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨(b', j, bz), Finset.mem_univ _, rfl⟩)]
    simp only [stencilSlots, LinearMap.sum_apply, Finset.sum_apply, LinearMap.smul_apply,
      Pi.smul_apply, LinearMap.pi_apply]
    refine Finset.sum_congr rfl fun bz _ ↦ Finset.sum_congr rfl fun m hm ↦ ?_
    split_ifs with h
    · rw [LinearMap.proj_apply, hph ε hε q m hm]
    · rw [LinearMap.zero_apply, smul_zero]
  -- the point of the target cell
  have hpt' (a : α) (b' : Dc') : (c' a).equiv (0, b') =
      (c'f a).equiv ((fun μ ↦ ((o' b' μ : ℤ) : ZMod (N a))), π' b') := by
    rw [hc' a]
    simp
  have hshift (a : α) (b' : Dc') (r : P) : ((fun μ ↦ ((o' b' μ : ℤ) : ZMod (N a))) +
      fun i ↦ ((v r i : ℤ) : ZMod (N a))) = fun μ ↦ ((o' b' μ + v r μ : ℤ) : ZMod (N a)) := by
    funext μ
    push_cast
    rfl
  have hC₁ (r : P) (d' : D') (d : D) : ContDiffAt ℝ 1 (C r d' d) 0 :=
    (hC r d' d).of_le (by norm_num)
  -- the vertices of first order
  have first (ε : ℤ) (hε : |ε| ≤ 1) (u : Dz → E') (Sg : Finset ℤ) : IsTorusSymbolAlong l K Sg
      (fun a q' q ↦ blochFibre (c a) (c' a) (planeWave q')
        (complexDerivMap (RealForm.pi fun _ : Fin 4 × Site (N a) ↦ eE)
          (RealForm.piLp (fun _ : Y a ↦ e₀) 2) (RealForm.piLp (fun _ : Y' a ↦ e₀') 2) (G a q)
          (blochWave (cz a) (planeWave (ε • q)) u)))
      fun p' p ↦ stencilBlochSymbol S s eE e₀ e₀' o π o' π' oz πz v κ w C ε p' p u :=
    { periodic_left := fun ℓ hℓ p' p ↦ by
        simp only [stencilBlochSymbol, stencilReading_add_of_mem_cubicLattice _ _ _ _ _ _ _ hℓ]
      periodic_right := fun ℓ hℓ p' p ↦ by
        simp only [stencilBlochSymbol, smul_add,
          stencilSlots_add_of_mem_cubicLattice _ _ _ _ _ _ _ _ (zsmul_mem hℓ ε)]
      continuousOn := (continuous_stencilBlochSymbol_apply S s eE e₀ e₀' o π o' π' oz πz v κ w C ε
        u).continuousOn
      eventually_apply_torusMomentum := by
        filter_upwards [hread, hslot] with a hr hsl q _ q' _
        refine LinearMap.ext fun vv ↦ funext fun b' ↦ ?_
        rw [blochFibre_apply, blochRestrict_apply, hpt',
          IsBondLocalStencil.complexDerivMap_apply eE e₀ e₀' (hG a q) hC₁]
        simp only [stencilBlochSymbol, LinearMap.comp_apply, LinearMap.lcomp_apply,
          stencilContract, LinearMap.mk₂_apply]
        refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun d _ ↦ ?_
        rw [hsl ε hε q u b', hshift, hr] }
  -- the vertices of second order
  have second (u u' : Dz → E') : IsTorusSymbolAlong l K {-1, 0, 1}
      (fun a q' q ↦ blochFibre (c a) (c' a) (planeWave q')
        (complexDeriv₂Map (RealForm.pi fun _ : Fin 4 × Site (N a) ↦ eE)
          (RealForm.piLp (fun _ : Y a ↦ e₀) 2) (RealForm.piLp (fun _ : Y' a ↦ e₀') 2) (G a q)
          (blochWave (cz a) (planeWave (-q)) u) (blochWave (cz a) (planeWave q) u')))
      fun p' p ↦ stencilBlochSymbol₂ S s eE e₀ e₀' o π o' π' oz πz v κ w C p' p u u' :=
    { periodic_left := fun ℓ hℓ p' p ↦ by
        simp only [stencilBlochSymbol₂, stencilReading_add_of_mem_cubicLattice _ _ _ _ _ _ _ hℓ]
      periodic_right := fun ℓ hℓ p' p ↦ by
        simp only [stencilBlochSymbol₂, neg_add,
          stencilSlots_add_of_mem_cubicLattice _ _ _ _ _ _ _ _ (neg_mem hℓ),
          stencilSlots_add_of_mem_cubicLattice _ _ _ _ _ _ _ _ hℓ]
      continuousOn := (continuous_stencilBlochSymbol₂_apply S s eE e₀ e₀' o π o' π' oz πz v κ w
        C u u').continuousOn
      eventually_apply_torusMomentum := by
        filter_upwards [hread, hslot] with a hr hsl q _ q' _
        have hm := hsl (-1) (by norm_num) q u
        have hp := hsl 1 (by norm_num) q u'
        simp only [neg_one_zsmul, one_smul] at hm hp
        refine LinearMap.ext fun vv ↦ funext fun b' ↦ ?_
        rw [blochFibre_apply, blochRestrict_apply, hpt',
          IsBondLocalStencil.complexDeriv₂Map_apply eE e₀ e₀' (hG a q) hC]
        simp only [stencilBlochSymbol₂, LinearMap.compr₂_apply, LinearMap.compl₁₂_apply,
          LinearMap.lcomp_apply, LinearMap.comp_apply, stencilContract₂, LinearMap.mk₂_apply,
          LinearMap.pi_apply, LinearMap.sum_apply, LinearMap.coe_proj, Function.eval]
        refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun d _ ↦ ?_
        rw [hm, hp, hshift, hr] }
  exact
    { vertex := fun u ↦ (first 1 le_rfl u {0, 1}).congr (fun a q' q ↦ by rw [one_smul])
        fun _ _ ↦ rfl
      vertex' := fun u ↦ (first (-1) (by norm_num) u {-1, 0}).congr
        (fun a q' q ↦ by rw [neg_one_zsmul]) fun _ _ ↦ rfl
      vertex₀ := fun u ↦ (first 0 (by norm_num) u {0}).congr (fun a q' q ↦ by rw [zero_smul])
        fun p' p ↦ by simp only [stencilBlochSymbol, zero_smul]
      vertex₂ := second }

end Main

end CoreLean.WilsonLoop
