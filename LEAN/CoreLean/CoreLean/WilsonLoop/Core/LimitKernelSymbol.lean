import CoreLean.WilsonLoop.Core.FibreSymbolUnique

/-!
# The continuous periodic symbols of limit kernels and of stencils

Supplement `S-sec:symbols`, "Symbols": "for `N` larger than the ranges of the local operators the
fibre of each operator at `U = 1` is its infinite-volume symbol".  A family of operators on tori
with a limit kernel of finite range (`HasLimitKernel`) has the symbol of the kernel as its fibre
symbol (`HasLimitKernel.hasFibreSymbol`), and this symbol is a continuous function of the momentum
(`continuous_kernelSymbol`), periodic modulo `2π ℤ^d` (`kernelSymbol_add_of_mem_cubicLattice`):
the form in which the symbols of the operators at `U = 1` are used, and in which they are unique
(`HasFibreSymbol.unique`).  A linear stencil with integer shifts, followed by a map of the points
such as a decimation, has such a limit kernel in affine integer charts
(`exists_hasLimitKernel_funLeft_comp_stencilOp`), hence such a symbol.

## Main statements

* `HasLimitKernel.exists_hasFibreSymbol`: a limit kernel of finite range gives a continuous
  periodic fibre symbol.
* `exists_hasFibreSymbol_funLeft_comp_stencilOp`: **a linear stencil, followed by a map of the
  points, has a continuous periodic fibre symbol** in affine integer charts of the tori.

## References

* Supplement (`BALABAN_SUPPLEMENT.tex`) `S-sec:symbols` ("Symbols").
-/

open Filter AddAction

namespace CoreLean.WilsonLoop

/-! ### Limit kernels -/

section LimitKernel

variable {α : Type*} {l : Filter α} {d : ℕ} {K : α → ℕ} [∀ m, NeZero (K m)]
  {D D' V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {X Y : α → Type*} [∀ m, DecidableEq (X m)]
  [∀ m, AddAction (Fin d → ZMod (K m)) (X m)] [∀ m, AddAction (Fin d → ZMod (K m)) (Y m)]
  [Finite D]
  [TopologicalSpace ((D → V) →ₗ[ℂ] (D' → W))] [ContinuousAdd ((D → V) →ₗ[ℂ] (D' → W))]
  [ContinuousSMul ℂ ((D → V) →ₗ[ℂ] (D' → W))]

/-- **A limit kernel of finite range gives a continuous periodic fibre symbol** (Supplement
`S-sec:symbols`, "Symbols"): as the tori grow, the fibres of a family with a limit kernel `κ`
vanishing off a finite set are eventually the symbol of `κ` (`HasLimitKernel.hasFibreSymbol`), a
continuous function of the momentum (`continuous_kernelSymbol`), periodic modulo `2π ℤ^d`
(`kernelSymbol_add_of_mem_cubicLattice`). -/
theorem HasLimitKernel.exists_hasFibreSymbol
    {c : ∀ m, FundamentalChart (Fin d → ZMod (K m)) D (X m)}
    {c' : ∀ m, FundamentalChart (Fin d → ZMod (K m)) D' (Y m)}
    {T : ∀ m, (X m → V) →ₗ[ℂ] (Y m → W)} {κ : (Fin d → ℤ) → D' → D → V →ₗ[ℂ] W}
    (h : HasLimitKernel l c c' T κ) (hK : Tendsto K l atTop) {S : Finset (Fin d → ℤ)}
    (hS : ∀ k ∉ S, κ k = 0) :
    ∃ g : EuclideanSpace ℝ (Fin d) → (D → V) →ₗ[ℂ] (D' → W),
      Continuous g ∧ MomentumPeriodic g ∧ HasFibreSymbol l c c' T g := by
  classical
  have := Fintype.ofFinite D
  exact ⟨kernelSymbol S κ, continuous_kernelSymbol S κ,
    fun _ hℓ p ↦ kernelSymbol_add_of_mem_cubicLattice S κ p hℓ, h.hasFibreSymbol hK hS⟩

end LimitKernel

/-! ### Stencils -/

section Stencil

variable {d : ℕ} {P ι ι' C D' V W : Type*} [Fintype P] [Fintype ι]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {α : Type*} {l : Filter α} {K N : α → ℕ} [∀ m, NeZero (K m)] [∀ m, NeZero (N m)]
  [∀ m, AddAction (Fin d → ZMod (K m)) (Fin d → ZMod (N m))]

attribute [local instance] AddAction.prodSnd

/-- **A linear stencil followed by a map of the points has a continuous periodic fibre symbol**
(Supplement `S-sec:symbols`, "Symbols"): on the tori `(ℤ/N_m)^d`, `N_m = s K_m`, with affine
integer charts of the translations of `(ℤ/K_m)^d` on the source
(`FundamentalChart.IsAffineIntChart`) and target charts whose points `c'(0, b)` the maps `g_m`
send to points of integer coordinates `(π b, o'(b))`, the operators `(f ↦ f ∘ g_m) ∘ S_m` of a
stencil `S_m` with integer shifts have a limit kernel of finite range
(`exists_hasLimitKernel_funLeft_comp_stencilOp`), hence a continuous periodic fibre symbol
(`HasLimitKernel.exists_hasFibreSymbol`).  With `g_m` the decimation
`y ↦ L y` of a coarser torus the operators are block averages; with `g_m = id`, stencils. -/
theorem exists_hasFibreSymbol_funLeft_comp_stencilOp [Finite C]
    [TopologicalSpace ((ι × C → V) →ₗ[ℂ] (D' → W))]
    [ContinuousAdd ((ι × C → V) →ₗ[ℂ] (D' → W))] [ContinuousSMul ℂ ((ι × C → V) →ₗ[ℂ] (D' → W))]
    (hK : Tendsto K l atTop) {s : ℕ} (hN : ∀ m, s * K m = N m) {o : C → Fin d → ℤ}
    {c : ∀ m, FundamentalChart (Fin d → ZMod (K m)) C (Fin d → ZMod (N m))}
    (hc : ∀ m, (c m).IsAffineIntChart s o) {Y : α → Type*}
    [∀ m, AddAction (Fin d → ZMod (K m)) (Y m)]
    {c' : ∀ m, FundamentalChart (Fin d → ZMod (K m)) D' (Y m)}
    (g : ∀ m, Y m → ι' × (Fin d → ZMod (N m))) {π : D' → ι'} {o' : D' → Fin d → ℤ}
    (hg : ∀ m b, g m ((c' m).equiv (0, b)) = (π b, fun μ ↦ ((o' b μ : ℤ) : ZMod (N m))))
    (ho' : (Set.range o').Finite) (v : P → Fin d → ℤ) (A : P → ι' → ι → V →ₗ[ℂ] W) :
    ∃ σ : EuclideanSpace ℝ (Fin d) → (ι × C → V) →ₗ[ℂ] (D' → W),
      Continuous σ ∧ MomentumPeriodic σ ∧ HasFibreSymbol l (fun m ↦ (c m).prodSnd ι) c'
        (fun m ↦ LinearMap.funLeft ℂ W (g m) ∘ₗ stencilOp (fun p μ ↦ (v p μ : ZMod (N m))) A)
        σ := by
  classical
  obtain ⟨S, κ, hS, h⟩ := exists_hasLimitKernel_funLeft_comp_stencilOp hK hN hc g hg ho' v A
  exact h.exists_hasFibreSymbol hK hS

end Stencil

end CoreLean.WilsonLoop
