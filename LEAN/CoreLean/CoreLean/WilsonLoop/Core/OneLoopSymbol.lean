import CoreLean.WilsonLoop.Core.BlochFibreIntegrandFibres

/-!
# The symbol of the one-loop integrand from the symbols of the propagator and the vertices

Supplement `S-sec:symbols`, "Symbols": "`𝓜` is the one-loop integrand of its Bloch form, with
internal lines at the quasi-momenta `p'` and `p' + p` … For `N` larger than the ranges of the local
operators the fibre of each operator at `U = 1` is its infinite-volume symbol, because inverses,
projections, and Schur complements are taken fibrewise".

For a family `A` of operators of the fields of the tori `(ℤ/K)^4`, covariant under all the
translations near `0`, with a block inverse `b` of `A(0)` which commutes with them, the one-loop
integrand at the fibre `χ = ψ_{q'}` and the plane wave of `q` (`blochFibreIntegrand`) is a trace
of products of Bloch fibres (`blochFibreIntegrand_apply_eq_trace_blochFibre`): the fibres at `χ`
and `ψ_q + χ` of the propagator `b̃`, of the vertices of first order `Ã₁[w ⊗ X]`
(`complexVertex`) at the plane waves `w` of `q` and their conjugates, and of the vertex of second
order `Ã₂[w̄ ⊗ X, w ⊗ X]` (`complexVertex₂`).  If each of these fibres is a function of the
momenta `(p_{q'}, p_q)` alone, periodic and continuous off its singular points, that is, a symbol
of the family on the labels of the tori (`IsTorusSymbolOf`), then so is the integrand: its symbol
is the trace formula `oneLoopSymbol` of the symbols
(`isTorusSymbolOf_blochFibreIntegrand`):

`𝓜(p', p)_{μν} = (dim E)⁻¹ Σ_a [tr(s₀(p') s₂(p', p)_{μνa})
  - tr(s₀(p') s₁'(p' + p, p)_{μa} s₀(p' + p) s₁(p', p)_{νa})]`,

`s₀` the symbol of the propagator, `s₁` and `s₁'` those of the vertices at the plane waves and at
their conjugates, `s₂` that of the vertex of second order.  The singular points are those of the
propagators: `p' ≡ 0` for `s₀(p')` and `p' ≡ -p` for `s₀(p' + p)`; the vertex of second order
may in addition be singular at `p' ≡ p` (an internal line at `p' - p`, `blochFibreIntegrand`).

## Main definitions

* `complexVertex e A X w`, `complexVertex₂ e A X w w'`: the vertices `Ã₁[w ⊗ X]` and
  `Ã₂[w ⊗ X, w' ⊗ X]` of a family at the complex fields.
* `oneLoopSymbol E s₀ s₁ s₁' s₂`: the trace formula of the one-loop integrand in the symbols.
* `HasVertexSymbols c e A s₁ s₁' s₂`: the vertices of a family of the tori have the symbols `s₁`,
  `s₁'`, `s₂`.

## Main statements

* `torusMomentum_add_sub_mem_cubicLattice`: `p_{q + q'} ≡ p_q + p_{q'}` modulo `2πℤ^ι`.
* `blochFibreIntegrand_apply_eq_trace_complexVertex`: the integrand as a trace of fibres of the
  propagator and the vertices.
* `blochFibreIntegrand_planeWave_eq_oneLoopSymbol`: on one torus, if the fibres are the values of
  the symbols at the momenta, the integrand is `oneLoopSymbol` at the momenta.
* `isTorusSymbolOf_blochFibreIntegrand`: **the integrand has the symbol `oneLoopSymbol`** when the
  propagator and the vertices have symbols.
* `IsTorusSymbolOf.add`, `IsTorusSymbolOf.const_smul`: symbols add and scale.

## Implementation notes

* The operators on the cells `D → V'` carry any topology of a finite module
  (`IsModuleTopology`): products and traces are then continuous, so that the continuity of the
  symbols gives that of the trace formula.  On a finite-dimensional space all these topologies
  agree.
* The vertex at the conjugate plane waves is given its own symbol `s₁'`, read at the fibre
  `ψ_q + χ` of its source: the family `A` may depend on the label `q` (the operators of the cosets
  of `ψ_q` do, through the projections onto the coset `ℤψ_q`).

## References

* Supplement (`BALABAN_SUPPLEMENT.tex`) `S-sec:symbols` ("Symbols"), `S-eq:vertex-symbols`,
  `S-prop:bare-polarisation` (Step 2).
-/

open EuclideanSpace Filter Finset Function Module Representation
open scoped Topology Real

noncomputable section

namespace CoreLean.WilsonLoop

attribute [local instance] AddAction.prodSnd

/-! ### The momenta of the sums of labels -/

section Momentum

variable {ι : Type*} {N : ℕ} [NeZero N]

/-- **The momentum of a label is that of any integer representative modulo `2πℤ^ι`**: if
`v ∈ ℤ^ι` represents `q`, then `2πv/N - p_q ∈ 2πℤ^ι`. -/
theorem toLp_sub_torusMomentum_mem_cubicLattice {q : ι → ZMod N} {v : ι → ℤ}
    (hv : ∀ i, (v i : ZMod N) = q i) :
    WithLp.toLp 2 (fun i ↦ 2 * π * v i / N) - torusMomentum q ∈ cubicLattice ι π := by
  refine mem_cubicLattice.2 fun i ↦ ?_
  obtain ⟨m, hm⟩ : (N : ℤ) ∣ v i - (q i).valMinAbs := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, hv, ZMod.coe_valMinAbs, sub_self]
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
  have h : (v i : ℝ) - (q i).valMinAbs = N * m := by exact_mod_cast hm
  refine ⟨m, ?_⟩
  simp only [PiLp.sub_apply, torusMomentum_apply]
  rw [div_sub_div_same, ← mul_sub, h]
  field_simp

/-- **The momentum of a sum of labels is the sum of the momenta modulo `2πℤ^ι`**:
`p_{q + q'} - (p_q + p_{q'}) ∈ 2πℤ^ι`. -/
theorem torusMomentum_add_sub_mem_cubicLattice (q q' : ι → ZMod N) :
    torusMomentum (q + q') - (torusMomentum q + torusMomentum q') ∈ cubicLattice ι π := by
  have h := toLp_sub_torusMomentum_mem_cubicLattice (q := q + q')
    (v := fun i ↦ (q i).valMinAbs + (q' i).valMinAbs) fun i ↦ by simp
  rw [← neg_mem_iff, neg_sub]
  convert h using 2
  ext i
  simp only [PiLp.add_apply, torusMomentum_apply, Int.cast_add]
  ring

end Momentum

/-! ### Symbols add and scale -/

section IsTorusSymbolOf

variable {ι : Type*} [Fintype ι] {E : Type*} [TopologicalSpace E] {S : Finset ℤ}
  {g g' : ∀ K : ℕ+, (ι → ZMod K) → (ι → ZMod K) → E}
  {M M' : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → E}

/-- **Symbols add**: `M + M'` is a symbol of `g + g'`. -/
theorem IsTorusSymbolOf.add [Add E] [ContinuousAdd E] (h : IsTorusSymbolOf S g M)
    (h' : IsTorusSymbolOf S g' M') :
    IsTorusSymbolOf S (fun K q' q ↦ g K q' q + g' K q' q) (fun p' p ↦ M p' p + M' p' p) where
  periodic_left ℓ hℓ p' p := by rw [h.periodic_left ℓ hℓ, h'.periodic_left ℓ hℓ]
  periodic_right ℓ hℓ p' p := by rw [h.periodic_right ℓ hℓ, h'.periodic_right ℓ hℓ]
  continuousOn := h.continuousOn.add h'.continuousOn
  eventually_apply_torusMomentum := by
    filter_upwards [h.eventually_apply_torusMomentum, h'.eventually_apply_torusMomentum]
      with K hK hK' q hq q' hq'
    rw [hK q hq q' hq', hK' q hq q' hq']

/-- **Symbols scale**: `r • M` is a symbol of `r • g`. -/
theorem IsTorusSymbolOf.const_smul {R : Type*} [SMul R E] [ContinuousConstSMul R E]
    (h : IsTorusSymbolOf S g M) (r : R) :
    IsTorusSymbolOf S (fun K q' q ↦ r • g K q' q) (fun p' p ↦ r • M p' p) where
  periodic_left ℓ hℓ p' p := by rw [h.periodic_left ℓ hℓ]
  periodic_right ℓ hℓ p' p := by rw [h.periodic_right ℓ hℓ]
  continuousOn := h.continuousOn.const_smul r
  eventually_apply_torusMomentum := by
    filter_upwards [h.eventually_apply_torusMomentum] with K hK q hq q' hq'
    rw [hK q hq q' hq']

end IsTorusSymbolOf

/-! ### The vertices at the complex fields -/

section Vertex

variable {β E V Y V' : Type*} [Fintype β] [DecidableEq β] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V] [AddCommGroup V'] [Module ℂ V']

/-- **The vertex of first order of a family at a complex field** (Supplement
`S-eq:vertex-symbols`, `V¹[m_ξ β]`): `Ã₁[w ⊗ X]`, the complex extension of `DA(0)` in the
direction of the field `b ↦ w(b) X`, as an operator of the complex fields `Y → V'` of which `V` is
a real form (`LinearMap.extendSingle`). -/
def complexVertex (e : RealForm V (Y → V')) (A : (β → E) → V →L[ℝ] V) (X : E) (w : β → ℂ) :
    Module.End ℂ (Y → V') :=
  (e.extendContinuousAlgHom.toLinearMap ∘ₗ (fderiv ℝ A 0 : (β → E) →ₗ[ℝ] V →L[ℝ] V)).extendSingle
    X w

/-- **The vertex of second order of a family at two complex fields** (Supplement
`S-eq:vertex-symbols`, `V²[m_{-ξ} β', m_ξ β]`): `Ã₂[w ⊗ X, w' ⊗ X]`, the complex extension of
`D²A(0)` in the directions of the fields `b ↦ w(b) X` and `b ↦ w'(b) X`
(`LinearMap.extendSingle₂`). -/
def complexVertex₂ (e : RealForm V (Y → V')) (A : (β → E) → V →L[ℝ] V) (X : E) (w w' : β → ℂ) :
    Module.End ℂ (Y → V') :=
  LinearMap.extendSingle₂
    ((fderiv ℝ (fderiv ℝ A) 0).toLinearMap₁₂.compr₂ e.extendContinuousAlgHom.toLinearMap) X w w'

end Vertex

/-! ### The trace formula -/

section Formula

variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {P W : Type*} [Add P] [AddCommGroup W] [Module ℂ W]

/-- **The one-loop integrand in the symbols of the propagator and the vertices** (Supplement
`S-sec:symbols`, "Symbols"; `S-eq:bubble`): the matrix with the entries
`(dim E)⁻¹ Σ_a [tr(s₀(p') s₂(p', p)_{μνa})
- tr(s₀(p') s₁'(p' + p, p)_{μa} s₀(p' + p) s₁(p', p)_{νa})]`, `a` running over the orthonormal
basis of `E`: a vertex and a bubble with the propagators `s₀(p')` and `s₀(p' + p)`.  For `s₀`
the symbol of the propagator, `s₁`, `s₁'` those of the vertices at the plane waves of `p` and at
their conjugates, and `s₂` that of the vertex of second order, it is the symbol of the one-loop
integrand (`isTorusSymbolOf_blochFibreIntegrand`). -/
def oneLoopSymbol (s₀ : P → Module.End ℂ W) (s₁ s₁' : P → P → Fin 4 → E → Module.End ℂ W)
    (s₂ : P → P → Fin 4 → Fin 4 → E → Module.End ℂ W) (p' p : P) : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of fun μ ν ↦ (finrank ℝ E : ℂ)⁻¹ * ∑ a,
    (LinearMap.trace ℂ W (s₀ p' * s₂ p' p μ ν (stdOrthonormalBasis ℝ E a)) -
      LinearMap.trace ℂ W (s₀ p' * s₁' (p' + p) p μ (stdOrthonormalBasis ℝ E a) * s₀ (p' + p) *
        s₁ p' p ν (stdOrthonormalBasis ℝ E a)))

end Formula

/-! ### The integrand of a covariant family -/

section Family

variable {K : ℕ} [NeZero K] {D Y E V V' : Type*} [AddAction (Site K) Y] [Finite Y]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [AddCommGroup V'] [Module ℂ V']
  [FiniteDimensional ℂ V']

/-- **The one-loop integrand of a covariant family in the vertices** (Supplement `S-sec:symbols`,
"Symbols"): `blochFibreIntegrand_apply_eq_trace_blochFibre`, with the vertices
`Ã₁[w ⊗ X] = complexVertex e A X w` and `Ã₂[w̄ ⊗ X, w ⊗ X] = complexVertex₂ e A X w̄ w` at the plane
waves `w = e_ν e^{ip·y}` of `q` and their conjugates. -/
theorem blochFibreIntegrand_apply_eq_trace_complexVertex
    (c : AddAction.FundamentalChart (Site K) D Y) {ρ : Representation ℝ (Multiplicative (Site K)) V}
    {e : RealForm V (Y → V')} (hρσ : e.IsComplexification ρ (translation ℂ V' (Site K) Y))
    {A : (Fin 4 × Site K → E) → V →L[ℝ] V}
    (hA : ∀ g, ∀ᶠ x in 𝓝 0, (A (translation ℝ E (Site K) (Fin 4 × Site K) g x) : V →ₗ[ℝ] V) =
      ρ.linHom ρ g (A x))
    {b : V →L[ℝ] V} (hb : ρ.IsIntertwiningMap ρ (b : V →ₗ[ℝ] V)) (q : Site K)
    (χ : AddChar (Site K) ℂ) (μ ν : Fin 4) :
    blochFibreIntegrand (translation ℂ V' (Site K) Y) e b A q χ μ ν =
      (finrank ℝ E : ℂ)⁻¹ * ∑ a,
      (LinearMap.trace ℂ (D → V') (blochFibre c c χ (e.extend (b : V →ₗ[ℝ] V)) *
          blochFibre c c χ (complexVertex₂ e A (stdOrthonormalBasis ℝ E a)
            (star (planeWaveField q (Pi.single μ 1))) (planeWaveField q (Pi.single ν 1)))) -
        LinearMap.trace ℂ (D → V') (blochFibre c c χ (e.extend (b : V →ₗ[ℝ] V)) *
          blochFibre c c (planeWave q + χ) (complexVertex e A (stdOrthonormalBasis ℝ E a)
            (star (planeWaveField q (Pi.single μ 1)))) *
          blochFibre c c (planeWave q + χ) (e.extend (b : V →ₗ[ℝ] V)) *
          blochFibre c c χ (complexVertex e A (stdOrthonormalBasis ℝ E a)
            (planeWaveField q (Pi.single ν 1))))) :=
  blochFibreIntegrand_apply_eq_trace_blochFibre c hρσ hA hb q χ μ ν

/-- **On one torus the integrand is the trace formula in the fibres**: if, at the labels `q` and
`q'`, the fibres of the propagator at `ψ_{q'}` and `ψ_q + ψ_{q'}` are `s₀(p')` and `s₀(p' + p)`,
those of the vertices at the plane waves of `q` and at their conjugates are `s₁(p', p)` and
`s₁'(p' + p, p)`, and that of the vertex of second order is `s₂(p', p)`, at the vectors `X` of
the orthonormal basis of `E`, then the integrand at the fibre `ψ_{q'}` is
`oneLoopSymbol E s₀ s₁ s₁' s₂ p' p`. -/
theorem blochFibreIntegrand_planeWave_eq_oneLoopSymbol
    (c : AddAction.FundamentalChart (Site K) D Y) {ρ : Representation ℝ (Multiplicative (Site K)) V}
    {e : RealForm V (Y → V')} (hρσ : e.IsComplexification ρ (translation ℂ V' (Site K) Y))
    {A : (Fin 4 × Site K → E) → V →L[ℝ] V}
    (hA : ∀ g, ∀ᶠ x in 𝓝 0, (A (translation ℝ E (Site K) (Fin 4 × Site K) g x) : V →ₗ[ℝ] V) =
      ρ.linHom ρ g (A x))
    {b : V →L[ℝ] V} (hb : ρ.IsIntertwiningMap ρ (b : V →ₗ[ℝ] V)) {q q' : Site K}
    {P : Type*} [Add P] {p p' : P} {s₀ : P → Module.End ℂ (D → V')}
    {s₁ s₁' : P → P → Fin 4 → E → Module.End ℂ (D → V')}
    {s₂ : P → P → Fin 4 → Fin 4 → E → Module.End ℂ (D → V')}
    (h₀ : blochFibre c c (planeWave q') (e.extend (b : V →ₗ[ℝ] V)) = s₀ p')
    (h₀' : blochFibre c c (planeWave (q + q')) (e.extend (b : V →ₗ[ℝ] V)) = s₀ (p' + p))
    (h₁ : ∀ ν a, blochFibre c c (planeWave q') (complexVertex e A (stdOrthonormalBasis ℝ E a)
      (planeWaveField q (Pi.single ν 1))) = s₁ p' p ν (stdOrthonormalBasis ℝ E a))
    (h₁' : ∀ μ a, blochFibre c c (planeWave (q + q'))
      (complexVertex e A (stdOrthonormalBasis ℝ E a) (star (planeWaveField q (Pi.single μ 1)))) =
        s₁' (p' + p) p μ (stdOrthonormalBasis ℝ E a))
    (h₂ : ∀ μ ν a, blochFibre c c (planeWave q') (complexVertex₂ e A (stdOrthonormalBasis ℝ E a)
      (star (planeWaveField q (Pi.single μ 1))) (planeWaveField q (Pi.single ν 1))) =
        s₂ p' p μ ν (stdOrthonormalBasis ℝ E a)) :
    blochFibreIntegrand (translation ℂ V' (Site K) Y) e b A q (planeWave q') =
      oneLoopSymbol E s₀ s₁ s₁' s₂ p' p := by
  ext μ ν
  rw [blochFibreIntegrand_apply_eq_trace_complexVertex c hρσ hA hb, oneLoopSymbol,
    Matrix.of_apply, ← planeWave_add]
  simp only [h₀, h₀', h₁, h₁', h₂]

end Family

/-! ### The symbol of the integrand -/

section Symbol

variable {D E V' : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [AddCommGroup V'] [Module ℂ V'] [FiniteDimensional ℂ V'] [Finite D]
  [TopologicalSpace (Module.End ℂ (D → V'))] [IsModuleTopology ℂ (Module.End ℂ (D → V'))]
  {Y V : ℕ+ → Type*} [∀ K : ℕ+, AddAction (Site K) (Y K)] [∀ K, Finite (Y K)]
  [∀ K, NormedAddCommGroup (V K)] [∀ K, InnerProductSpace ℝ (V K)]
  [∀ K, FiniteDimensional ℝ (V K)]

/-- **The vertices of a family of operators of the tori have symbols** (Supplement `S-sec:symbols`,
"Symbols", and `S-eq:vertex-symbols`): on the labels of the tori `(ℤ/K)^4`, the fibres of the
vertices of the family `A_K(q)` at the plane waves of `q` are functions of the momenta `p'` of the
fibre and `p` of the label, periodic and continuous off their singular points
(`IsTorusSymbolOf`):

* the fibre at `ψ_{q'}` of the vertex `Ã₁[e_ν ψ_q ⊗ X]` (`complexVertex`), from the fibre `p'` to
  the fibre `p' + p`, is `s₁(p', p)_{νX}`, regular off `p' ≡ 0, -p`;
* the fibre at `ψ_{q'}` of the vertex `Ã₁[e_μ ψ̄_q ⊗ X]` at the conjugate plane wave, from the
  fibre `p'` to the fibre `p' - p`, is `s₁'(p', p)_{μX}`, regular off `p' ≡ 0, p`;
* the fibre at `ψ_{q'}` of the vertex of second order `Ã₂[e_μ ψ̄_q ⊗ X, e_ν ψ_q ⊗ X]`
  (`complexVertex₂`) is `s₂(p', p)_{μνX}`, regular off `p' ≡ 0, ±p`.

The singular points allow internal lines at `p' + p` in `s₁`, at `p' - p` in `s₁'`, and at both
in `s₂`, as the vertices of the operators of the cosets have (Supplement
`S-prop:bare-polarisation`, Step 2). -/
structure HasVertexSymbols (c : ∀ K : ℕ+, AddAction.FundamentalChart (Site K) D (Y K))
    (e : ∀ K : ℕ+, RealForm (V K) (Y K → V'))
    (A : ∀ K : ℕ+, Site K → (Fin 4 × Site K → E) → V K →L[ℝ] V K)
    (s₁ s₁' : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) → Fin 4 → E →
      Module.End ℂ (D → V'))
    (s₂ : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) → Fin 4 → Fin 4 → E →
      Module.End ℂ (D → V')) : Prop where
  /-- The vertices at the plane waves have the symbols `s₁`. -/
  vertex : ∀ ν X, IsTorusSymbolOf {0, 1} (fun K q' q ↦ blochFibre (c K) (c K) (planeWave q')
    (complexVertex (e K) (A K q) X (planeWaveField q (Pi.single ν 1)))) fun p' p ↦ s₁ p' p ν X
  /-- The vertices at the conjugate plane waves have the symbols `s₁'`. -/
  vertex' : ∀ μ X, IsTorusSymbolOf {-1, 0} (fun K q' q ↦ blochFibre (c K) (c K) (planeWave q')
    (complexVertex (e K) (A K q) X (star (planeWaveField q (Pi.single μ 1)))))
      fun p' p ↦ s₁' p' p μ X
  /-- The vertices of second order have the symbols `s₂`. -/
  vertex₂ : ∀ μ ν X, IsTorusSymbolOf {-1, 0, 1} (fun K q' q ↦ blochFibre (c K) (c K)
    (planeWave q') (complexVertex₂ (e K) (A K q) X (star (planeWaveField q (Pi.single μ 1)))
      (planeWaveField q (Pi.single ν 1)))) fun p' p ↦ s₂ p' p μ ν X

/-- **The one-loop integrand has a symbol when the propagator and the vertices have symbols**
(Supplement `S-sec:symbols`, "Symbols": "for `N` larger than the ranges of the local operators the
fibre of each operator at `U = 1` is its infinite-volume symbol, because inverses, projections, and
Schur complements are taken fibrewise").  Let `A_K(q)` be families of operators of the real fields
`V_K` of the tori `(ℤ/K)^4`, real forms of the complex fields `Y_K → V'` with a fundamental chart
of cell `D`, covariant near `0` under all the translations, and `b_K(q)` block inverses of
`A_K(q)(0)` commuting with them.  If, on the labels of the tori, the fibres of the propagator
`b̃_K(q)` have the symbol `s₀(p')`, regular off `p' ≡ 0`, and the vertices have the symbols `s₁`,
`s₁'`, `s₂` (`HasVertexSymbols`), then the one-loop integrand `blochFibreIntegrand` at the plane
wave of `q` has the symbol `oneLoopSymbol E s₀ s₁ s₁' s₂`, regular off `p' ≡ 0, ±p`.  The
fibre `ψ_q + ψ_{q'}` of the internal line is that of the label `q + q'`, of momentum `p' + p`
modulo `2πℤ⁴` (`torusMomentum_add_sub_mem_cubicLattice`). -/
theorem isTorusSymbolOf_blochFibreIntegrand
    (c : ∀ K : ℕ+, AddAction.FundamentalChart (Site K) D (Y K))
    {ρ : ∀ K : ℕ+, Representation ℝ (Multiplicative (Site K)) (V K)}
    {e : ∀ K : ℕ+, RealForm (V K) (Y K → V')}
    (hρσ : ∀ K, (e K).IsComplexification (ρ K) (translation ℂ V' (Site K) (Y K)))
    {A : ∀ K : ℕ+, Site K → (Fin 4 × Site K → E) → V K →L[ℝ] V K}
    (hA : ∀ K q g, ∀ᶠ x in 𝓝 0,
      (A K q (translation ℝ E (Site K) (Fin 4 × Site K) g x) : V K →ₗ[ℝ] V K) =
        (ρ K).linHom (ρ K) g (A K q x))
    {b : ∀ K : ℕ+, Site K → V K →L[ℝ] V K}
    (hb : ∀ K q, (ρ K).IsIntertwiningMap (ρ K) (b K q : V K →ₗ[ℝ] V K))
    {s₀ : EuclideanSpace ℝ (Fin 4) → Module.End ℂ (D → V')}
    {s₁ s₁' : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) → Fin 4 → E →
      Module.End ℂ (D → V')}
    {s₂ : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) → Fin 4 → Fin 4 → E →
      Module.End ℂ (D → V')}
    (h₀ : IsTorusSymbolOf {0} (fun K q' q ↦
      blochFibre (c K) (c K) (planeWave q') ((e K).extend (b K q : V K →ₗ[ℝ] V K)))
        fun p' _ ↦ s₀ p')
    (hv : HasVertexSymbols c e A s₁ s₁' s₂) :
    IsTorusSymbolOf {-1, 0, 1} (fun K q' q ↦ blochFibreIntegrand
      (translation ℂ V' (Site K) (Y K)) (e K) (b K q) (A K q) q (planeWave q'))
      (oneLoopSymbol E s₀ s₁ s₁' s₂) := by
  set L := cubicLattice (Fin 4) π
  set B := stdOrthonormalBasis ℝ E
  obtain ⟨h₁, h₁', h₂⟩ := hv
  -- the periodicity of the symbols
  have e₀ (ℓ) (hℓ : ℓ ∈ L) (x) : s₀ (x + ℓ) = s₀ x := h₀.periodic_left ℓ hℓ x 0
  have e₁ (ν X ℓ) (hℓ : ℓ ∈ L) (p' p) :
      s₁ (p' + ℓ) p ν X = s₁ p' p ν X ∧ s₁ p' (p + ℓ) ν X = s₁ p' p ν X :=
    ⟨(h₁ ν X).periodic_left ℓ hℓ p' p, (h₁ ν X).periodic_right ℓ hℓ p' p⟩
  have e₁' (μ X ℓ) (hℓ : ℓ ∈ L) (p' p) :
      s₁' (p' + ℓ) p μ X = s₁' p' p μ X ∧ s₁' p' (p + ℓ) μ X = s₁' p' p μ X :=
    ⟨(h₁' μ X).periodic_left ℓ hℓ p' p, (h₁' μ X).periodic_right ℓ hℓ p' p⟩
  have e₂ (μ ν X ℓ) (hℓ : ℓ ∈ L) (p' p) :
      s₂ (p' + ℓ) p μ ν X = s₂ p' p μ ν X ∧ s₂ p' (p + ℓ) μ ν X = s₂ p' p μ ν X :=
    ⟨(h₂ μ ν X).periodic_left ℓ hℓ p' p, (h₂ μ ν X).periodic_right ℓ hℓ p' p⟩
  refine ⟨fun ℓ hℓ p' p ↦ ?_, fun ℓ hℓ p' p ↦ ?_, ?_, ?_⟩
  · ext μ ν
    simp only [oneLoopSymbol, Matrix.of_apply, add_right_comm p' ℓ p, e₀ ℓ hℓ, (e₁ _ _ ℓ hℓ _ _).1,
      (e₁' _ _ ℓ hℓ _ _).1, (e₂ _ _ _ ℓ hℓ _ _).1]
  · ext μ ν
    simp only [oneLoopSymbol, Matrix.of_apply, ← add_assoc p' p ℓ, e₀ ℓ hℓ, (e₁ _ _ ℓ hℓ _ _).2,
      (e₁' _ _ ℓ hℓ _ _).1, (e₁' _ _ ℓ hℓ _ _).2, (e₂ _ _ _ ℓ hℓ _ _).2]
  · -- the continuity off the singular points
    have := IsModuleTopology.isTopologicalRing ℂ (Module.End ℂ (D → V'))
    have htr : Continuous (LinearMap.trace ℂ (D → V')) :=
      IsModuleTopology.continuous_of_linearMap _
    set R : Set (EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) :=
      {x | 0 < momentumDist x.2 ∧ ∀ k ∈ ({-1, 0, 1} : Finset ℤ), 0 < momentumDist (x.1 + k • x.2)}
    have hR {x} (hx : x ∈ R) : 0 < momentumDist x.2 ∧ 0 < momentumDist (x.1 - x.2) ∧
        0 < momentumDist x.1 ∧ 0 < momentumDist (x.1 + x.2) := by
      obtain ⟨h, hk⟩ := hx
      refine ⟨h, ?_, ?_, ?_⟩
      · simpa [sub_eq_add_neg] using hk (-1) (by simp)
      · simpa using hk 0 (by simp)
      · simpa using hk 1 (by simp)
    have hshift : ContinuousOn (fun x : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) ↦
        (x.1 + x.2, x.2)) R := by fun_prop
    have c₀ : ContinuousOn (fun x ↦ s₀ x.1) R := h₀.continuousOn.mono fun x hx ↦
      ⟨(hR hx).1, by simpa using (hR hx).2.2.1⟩
    have c₀' : ContinuousOn (fun x ↦ s₀ (x.1 + x.2)) R :=
      h₀.continuousOn.comp hshift fun x hx ↦ ⟨(hR hx).1, by simpa using (hR hx).2.2.2⟩
    have c₁ (ν X) : ContinuousOn (fun x ↦ s₁ x.1 x.2 ν X) R :=
      (h₁ ν X).continuousOn.mono fun x hx ↦ ⟨(hR hx).1, by simp [(hR hx).2.2.1, (hR hx).2.2.2]⟩
    have c₁' (μ X) : ContinuousOn (fun x ↦ s₁' (x.1 + x.2) x.2 μ X) R :=
      (h₁' μ X).continuousOn.comp hshift fun x hx ↦
        ⟨(hR hx).1, by simp [(hR hx).2.2.1, (hR hx).2.2.2]⟩
    refine continuousOn_pi.2 fun μ ↦ continuousOn_pi.2 fun ν ↦ ?_
    simp only [uncurry, oneLoopSymbol, Matrix.of_apply]
    refine continuousOn_const.mul (continuousOn_finsetSum _ fun a _ ↦ ?_)
    refine (htr.comp_continuousOn (c₀.mul ((h₂ μ ν (B a)).continuousOn))).sub
      (htr.comp_continuousOn (((c₀.mul (c₁' μ (B a))).mul c₀').mul (c₁ ν (B a))))
  · -- the values at the momenta of the labels
    filter_upwards [h₀.eventually_apply_torusMomentum,
      eventually_all.2 fun a : Fin 4 × Fin (finrank ℝ E) ↦
        (h₁ a.1 (B a.2)).eventually_apply_torusMomentum,
      eventually_all.2 fun a : Fin 4 × Fin (finrank ℝ E) ↦
        (h₁' a.1 (B a.2)).eventually_apply_torusMomentum,
      eventually_all.2 fun a : Fin 4 × Fin 4 × Fin (finrank ℝ E) ↦
        (h₂ a.1 a.2.1 (B a.2.2)).eventually_apply_torusMomentum]
      with K hK₀ hK₁ hK₁' hK₂ q hq q' hq'
    have hqq' : q + q' ∉ AddSubgroup.zmultiples q := fun h ↦
      hq' (by simpa using sub_mem h (AddSubgroup.mem_zmultiples q))
    have hℓ := torusMomentum_add_sub_mem_cubicLattice q q'
    have hp : torusMomentum q' + torusMomentum q =
        torusMomentum (q + q') +
          -(torusMomentum (q + q') - (torusMomentum q + torusMomentum q')) := by
      abel
    refine (blochFibreIntegrand_planeWave_eq_oneLoopSymbol (c K) (hρσ K) (hA K q) (hb K q)
      (hK₀ q hq q' hq').symm ?_ (fun ν a ↦ (hK₁ (ν, a) q hq q' hq').symm)
      (fun μ a ↦ ?_) (fun μ ν a ↦ (hK₂ (μ, ν, a) q hq q' hq').symm)).symm
    · rw [hp, e₀ _ (neg_mem hℓ)]
      exact (hK₀ q hq (q + q') hqq').symm
    · rw [hp, (e₁' _ _ _ (neg_mem hℓ) _ _).1]
      exact (hK₁' (μ, a) q hq (q + q') hqq').symm

end Symbol

end CoreLean.WilsonLoop
