import CoreLean.WilsonLoop.Core.VertexFamily
import CoreLean.WilsonLoop.ForMathlib.Topology.Algebra.Module.EndRingInverse

/-!
# The one-loop integrand of a vertex family

Supplement `S-sec:symbols` ("Symbols": "inverses, projections, and Schur complements are taken
fibrewise") and `S-prop:top-level` (e): the one-loop integrand of a family of operators, with the
inverse of its value at `0` as the propagator, is read off the symbols of the family alone.  For a
vertex family `A` (`IsVertexFamilyAlong`) whose value at `0` has an invertible symbol `s.f₀(p')` at
the momenta `p' ≢ 0`, the fibres of the inverse of `A(0)` have the symbol `s.f₀(p')⁻¹`
(`IsTorusSymbolAlong.blochFibre_extend_ringInverse`), and the one-loop integrand
`blochFibreIntegrand` has the symbol `oneLoopSymbol (s.f₀⁻¹) s.s₁ s.s₁' s.s₂`
(`IsVertexFamilyAlong.isTorusSymbolAlong_blochFibreIntegrand_ringInverse`).  The integrands of the
split of the top level `S-eq:top-split` are of this form.

## Main statements

* `IsTorusSymbolAlong.comap`, `IsTorusSymbolAlong.of_comap`, `HasVertexSymbolsAlong.comap`,
  `HasVertexSymbolsAlong.of_comap`: symbols along a filter and along its pullbacks.
* `IsTorusSymbolAlong.blochFibre_extend_ringInverse`: the fibres of the inverses of operators
  commuting with the translations, with invertible symbols, have the inverse symbols.
* `IsVertexFamilyAlong.isTorusSymbolAlong_blochFibre_extend_ringInverse_zero`: so do the inverses
  at `0` of a vertex family.
* `IsVertexFamilyAlong.isTorusSymbolAlong_blochFibreIntegrand`: the one-loop integrand of a vertex
  family with a propagator commuting with the translations has the symbol of the trace formula.
* `IsVertexFamilyAlong.isTorusSymbolAlong_blochFibreIntegrand_ringInverse`: the same with the
  inverse of the value at `0` as propagator, whose symbol is the inverse of the symbol at `0`.

## References

* Supplement `S-sec:symbols` ("Symbols"), `S-prop:top-level` (e).
-/

open Filter Representation

noncomputable section

namespace CoreLean.WilsonLoop

/-! ### Restricting the indices of the tori -/

section Comap

variable {ι : Type*} [Fintype ι] {E : Type*} [TopologicalSpace E] {α β : Type*} {l : Filter α}
  {K : α → ℕ} {S : Finset ℤ} {g : ∀ a, (ι → ZMod (K a)) → (ι → ZMod (K a)) → E}
  {M : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → E}

/-- **A symbol along a filter is a symbol along its pullback** to any other indices of the tori:
the symbol is eventually the family along `l`, hence along `l.comap f`. -/
theorem IsTorusSymbolAlong.comap (h : IsTorusSymbolAlong l K S g M) (f : β → α) :
    IsTorusSymbolAlong (l.comap f) (fun b ↦ K (f b)) S (fun b ↦ g (f b)) M where
  periodic_left := h.periodic_left
  periodic_right := h.periodic_right
  continuousOn := h.continuousOn
  eventually_apply_torusMomentum := h.eventually_apply_torusMomentum.comap f

/-- **A symbol on the tori of a set of indices in the filter is a symbol along the filter**: if the
range of `f : β → α` is in `l`, a symbol of the family pulled back along `f`, along
`Filter.comap f l`, is a symbol of the family along `l`.  With `f = Subtype.val` for a predicate
holding eventually along `l`, this reads a family whose rules of the symbols hold only on the tori
of large side, such as the tori of the chain which admit the step, on all the tori. -/
theorem IsTorusSymbolAlong.of_comap {f : β → α} (hf : Set.range f ∈ l)
    (h : IsTorusSymbolAlong (l.comap f) (fun b ↦ K (f b)) S (fun b ↦ g (f b)) M) :
    IsTorusSymbolAlong l K S g M where
  periodic_left := h.periodic_left
  periodic_right := h.periodic_right
  continuousOn := h.continuousOn
  eventually_apply_torusMomentum := by
    filter_upwards [Filter.eventually_comap.1 h.eventually_apply_torusMomentum, hf]
      with a ha ⟨b, hb⟩
    subst hb
    exact ha b rfl

end Comap

section VertexComap

attribute [local instance] AddAction.prodSnd

variable {D D' E V' W' : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [AddCommGroup V'] [Module ℂ V'] [AddCommGroup W'] [Module ℂ W']
  [TopologicalSpace ((D → V') →ₗ[ℂ] (D' → W'))] {α β : Type*} {l : Filter α} {K : α → ℕ}
  [∀ a, NeZero (K a)] {Y Y' V W : α → Type*} [∀ a, AddAction (Site (K a)) (Y a)]
  [∀ a, AddAction (Site (K a)) (Y' a)] [∀ a, NormedAddCommGroup (V a)] [∀ a, NormedSpace ℝ (V a)]
  [∀ a, NormedAddCommGroup (W a)] [∀ a, NormedSpace ℝ (W a)]
  {c : ∀ a, AddAction.FundamentalChart (Site (K a)) D (Y a)}
  {c' : ∀ a, AddAction.FundamentalChart (Site (K a)) D' (Y' a)}
  {e : ∀ a, RealForm (V a) (Y a → V')} {e' : ∀ a, RealForm (W a) (Y' a → W')}
  {A : ∀ a, Site (K a) → (Fin 4 × Site (K a) → E) → V a →L[ℝ] W a}
  {s₁ s₁' : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) → Fin 4 → E →
    (D → V') →ₗ[ℂ] (D' → W')}
  {s₂ : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) → Fin 4 → Fin 4 → E →
    (D → V') →ₗ[ℂ] (D' → W')}

/-- **The symbols of the vertices along a filter are symbols along its pullback**
(`IsTorusSymbolAlong.comap`). -/
theorem HasVertexSymbolsAlong.comap (h : HasVertexSymbolsAlong l c c' e e' A s₁ s₁' s₂)
    (f : β → α) :
    HasVertexSymbolsAlong (l.comap f) (fun b ↦ c (f b)) (fun b ↦ c' (f b)) (fun b ↦ e (f b))
      (fun b ↦ e' (f b)) (fun b ↦ A (f b)) s₁ s₁' s₂ where
  vertex ν X := (h.vertex ν X).comap f
  vertex' μ X := (h.vertex' μ X).comap f
  vertex₂ μ ν X := (h.vertex₂ μ ν X).comap f

/-- **Symbols of the vertices on the indices of a set in the filter are symbols along the filter**
(`IsTorusSymbolAlong.of_comap`): with `f = Subtype.val` for a predicate which holds eventually. -/
theorem HasVertexSymbolsAlong.of_comap {f : β → α} (hf : Set.range f ∈ l)
    (h : HasVertexSymbolsAlong (l.comap f) (fun b ↦ c (f b)) (fun b ↦ c' (f b))
      (fun b ↦ e (f b)) (fun b ↦ e' (f b)) (fun b ↦ A (f b)) s₁ s₁' s₂) :
    HasVertexSymbolsAlong l c c' e e' A s₁ s₁' s₂ where
  vertex ν X := (h.vertex ν X).of_comap hf
  vertex' μ X := (h.vertex' μ X).of_comap hf
  vertex₂ μ ν X := (h.vertex₂ μ ν X).of_comap hf

end VertexComap

/-! ### The symbol of an inverse -/

section Inverse

variable {D V' : Type*} [AddCommGroup V'] [Module ℂ V'] [FiniteDimensional ℂ V'] [Finite D]
  [TopologicalSpace (Module.End ℂ (D → V'))] [IsModuleTopology ℂ (Module.End ℂ (D → V'))]
  {α : Type*} {l : Filter α} {K : α → ℕ} [∀ a, NeZero (K a)]
  {Y V : α → Type*} [∀ a, AddAction (Site (K a)) (Y a)] [∀ a, AddCommGroup (V a)]
  [∀ a, Module ℝ (V a)]

/-- **The symbol of the inverses of operators commuting with the translations is the inverse of
their symbol** (Supplement `S-sec:symbols`, "Symbols": "inverses ... are taken fibrewise"): if the
fibres of the complex extensions of `T_a(q)`, operators commuting with the translations and
eventually invertible, have the symbol `f(p')`, invertible at `p' ≢ 0`, then the fibres of the
complex extensions of their inverses have the symbol `f(p')⁻¹`
(`IsIntertwiningMap.blochFibre_ringInverse`), continuous off `p' ≡ 0` since the inverse is
continuous at the invertible endomorphisms (`ContinuousOn.moduleEnd_ringInverse`). -/
theorem IsTorusSymbolAlong.blochFibre_extend_ringInverse
    (c : ∀ a, AddAction.FundamentalChart (Site (K a)) D (Y a))
    {ρ : ∀ a, Representation ℝ (Multiplicative (Site (K a))) (V a)}
    {e : ∀ a, RealForm (V a) (Y a → V')}
    (hρ : ∀ a, (e a).IsComplexification (ρ a) (translation ℂ V' (Site (K a)) (Y a)))
    {T : ∀ a, Site (K a) → Module.End ℝ (V a)}
    (hT : ∀ a q, (ρ a).IsIntertwiningMap (ρ a) (T a q)) (hU : ∀ᶠ a in l, ∀ q, IsUnit (T a q))
    {f : EuclideanSpace ℝ (Fin 4) → Module.End ℂ (D → V')}
    (hf : IsTorusSymbolAlong l K {0}
      (fun a q' q ↦ blochFibre (c a) (c a) (planeWave q') ((e a).extend (T a q)))
      fun p' _ ↦ f p')
    (hfu : ∀ p, 0 < momentumDist p → IsUnit (f p)) :
    IsTorusSymbolAlong l K {0}
      (fun a q' q ↦ blochFibre (c a) (c a) (planeWave q') ((e a).extend (Ring.inverse (T a q))))
      fun p' _ ↦ Ring.inverse (f p') where
  periodic_left ℓ hℓ p' p := by rw [hf.periodic_left ℓ hℓ p' p]
  periodic_right _ _ _ _ := rfl
  continuousOn := by
    have hreg : {x : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) |
        0 < momentumDist x.2 ∧ ∀ k ∈ ({0} : Finset ℤ), 0 < momentumDist (x.1 + k • x.2)} =
        {x | 0 < momentumDist x.2 ∧ 0 < momentumDist x.1} := by
      ext x
      simp
    have hc := hf.continuousOn
    rw [hreg] at hc ⊢
    exact ContinuousOn.moduleEnd_ringInverse
      (f := Function.uncurry fun p' (_ : EuclideanSpace ℝ (Fin 4)) ↦ f p') hc
      fun x hx ↦ hfu x.1 hx.2
  eventually_apply_torusMomentum := by
    filter_upwards [hf.eventually_apply_torusMomentum, hU] with a hfa hUa q hq q' hq'
    have hext : (e a).extend (Ring.inverse (T a q)) = Ring.inverse ((e a).extend (T a q)) := by
      obtain ⟨u, hu⟩ := hUa q
      rw [← hu, Ring.inverse_unit, ← RealForm.extendAlgHom_apply, ← RealForm.extendAlgHom_apply]
      exact (Ring.inverse_unit
        (Units.map ((e a).extendAlgHom : Module.End ℝ (V a) →* Module.End ℂ (Y a → V')) u)).symm
    have hUe : IsUnit ((e a).extend (T a q)) := by
      simpa only [RealForm.extendAlgHom_apply] using (hUa q).map (e a).extendAlgHom
    rw [hext, ((hρ a).isIntertwiningMap_extend (hT a q)).blochFibre_ringInverse hUe,
      ← hfa q hq q' hq']

end Inverse

/-! ### The symbol of the inverse of a vertex family at `0` -/

section InverseZero

attribute [local instance] AddAction.prodSnd

variable {D E V' : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [AddCommGroup V'] [Module ℂ V'] [FiniteDimensional ℂ V'] [Finite D]
  [TopologicalSpace (Module.End ℂ (D → V'))] [IsModuleTopology ℂ (Module.End ℂ (D → V'))]
  {α : Type*} {l : Filter α} {K : α → ℕ} [∀ a, NeZero (K a)] {Y V : α → Type*}
  [∀ a, AddAction (Site (K a)) (Y a)] [∀ a, NormedAddCommGroup (V a)]
  [∀ a, NormedSpace ℝ (V a)] [∀ a, FiniteDimensional ℝ (V a)]
  {c : ∀ a, AddAction.FundamentalChart (Site (K a)) D (Y a)}
  {e : ∀ a, RealForm (V a) (Y a → V')}
  {ρ : ∀ a, Representation ℝ (Multiplicative (Site (K a))) (V a)}
  {A : ∀ a, Site (K a) → (Fin 4 × Site (K a) → E) → V a →L[ℝ] V a}
  {s : VertexSymbols E D V' D V'}

namespace IsVertexFamilyAlong

/-- **The inverses at `0` of a vertex family have the inverse symbol** (Supplement
`S-sec:symbols`, "Symbols": "inverses ... are taken fibrewise"): if `A` is a vertex family with the
symbols `s`, eventually invertible at `0`, and `s.f₀(p')` is invertible at `p' ≢ 0`, then the
fibres of the complex extensions of `A(0)⁻¹` have the symbol `s.f₀(p')⁻¹`: `A(0)` commutes with the
translations (`Representation.IsCovariantNear.isIntertwiningMap_apply_zero`), so the fibres of its
inverse are the inverses of its fibres (`IsTorusSymbolAlong.blochFibre_extend_ringInverse`). -/
theorem isTorusSymbolAlong_blochFibre_extend_ringInverse_zero
    (h : IsVertexFamilyAlong l c c e e ρ ρ A s) (hU : ∀ᶠ a in l, ∀ q, IsUnit (A a q 0))
    (hs : ∀ p, 0 < momentumDist p → IsUnit (s.f₀ p)) :
    IsTorusSymbolAlong l K {0} (fun a q' q ↦ blochFibre (c a) (c a) (planeWave q')
      ((e a).extend ((Ring.inverse (A a q 0) : V a →L[ℝ] V a) : V a →ₗ[ℝ] V a)))
      fun p' _ ↦ Ring.inverse (s.f₀ p') := by
  have hcoe (a : α) (q : Site (K a)) :
      ((Ring.inverse (A a q 0) : V a →L[ℝ] V a) : V a →ₗ[ℝ] V a) =
        Ring.inverse (A a q 0 : V a →ₗ[ℝ] V a) :=
    map_ringInverse (Module.End.toContinuousLinearMap (V a)).symm _
  have hf : IsTorusSymbolAlong l K {0} (fun a q' q ↦ blochFibre (c a) (c a) (planeWave q')
      ((e a).extend (A a q 0 : V a →ₗ[ℝ] V a))) fun p' _ ↦ s.f₀ p' := by
    simpa only [RealForm.extendHom_self] using h.symbol_zero
  simp only [hcoe]
  exact hf.blochFibre_extend_ringInverse c h.isComplexification_left
    (fun a q ↦ (h.isCovariantNear a q).isIntertwiningMap_apply_zero)
    (hU.mono fun a ha q ↦ (ha q).map ContinuousLinearMap.toLinearMapRingHom) hs

end IsVertexFamilyAlong

end InverseZero

/-! ### The one-loop integrand of a vertex family -/

section Integrand

attribute [local instance] AddAction.prodSnd

variable {D E V' : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [AddCommGroup V'] [Module ℂ V'] [FiniteDimensional ℂ V'] [Finite D]
  [TopologicalSpace (Module.End ℂ (D → V'))] [IsModuleTopology ℂ (Module.End ℂ (D → V'))]
  {α : Type*} {l : Filter α} {K : α → ℕ} [∀ a, NeZero (K a)] {Y V : α → Type*}
  [∀ a, AddAction (Site (K a)) (Y a)] [∀ a, Finite (Y a)] [∀ a, NormedAddCommGroup (V a)]
  [∀ a, InnerProductSpace ℝ (V a)] [∀ a, FiniteDimensional ℝ (V a)]
  {c : ∀ a, AddAction.FundamentalChart (Site (K a)) D (Y a)}
  {e : ∀ a, RealForm (V a) (Y a → V')}
  {ρ : ∀ a, Representation ℝ (Multiplicative (Site (K a))) (V a)}
  {A : ∀ a, Site (K a) → (Fin 4 × Site (K a) → E) → V a →L[ℝ] V a}
  {s : VertexSymbols E D V' D V'}

namespace IsVertexFamilyAlong

/-- **The one-loop integrand of a vertex family has the symbol of the trace formula** (Supplement
`S-sec:symbols`, "Symbols"; `isTorusSymbolAlong_blochFibreIntegrand`): if `A` is a vertex family
with the symbols `s` and the propagators `b_a(q)` commute with the translations and have the
fibre symbol `s₀`, then the one-loop integrand of `A` with the propagator `b` at the plane wave of
`q` has the symbol `oneLoopSymbol s₀ s.s₁ s.s₁' s.s₂`. -/
theorem isTorusSymbolAlong_blochFibreIntegrand (h : IsVertexFamilyAlong l c c e e ρ ρ A s)
    {b : ∀ a, Site (K a) → V a →L[ℝ] V a}
    (hb : ∀ a q, (ρ a).IsIntertwiningMap (ρ a) (b a q : V a →ₗ[ℝ] V a))
    {s₀ : EuclideanSpace ℝ (Fin 4) → Module.End ℂ (D → V')}
    (h₀ : IsTorusSymbolAlong l K {0} (fun a q' q ↦
      blochFibre (c a) (c a) (planeWave q') ((e a).extend (b a q : V a →ₗ[ℝ] V a)))
        fun p' _ ↦ s₀ p') :
    IsTorusSymbolAlong l K {-1, 0, 1} (fun a q' q ↦ blochFibreIntegrand
      (translation ℂ V' (Site (K a)) (Y a)) (e a) (b a q) (A a q) q (planeWave q'))
      (oneLoopSymbol s₀ s.s₁ s.s₁' s.s₂) :=
  CoreLean.WilsonLoop.isTorusSymbolAlong_blochFibreIntegrand c h.isComplexification_left
    h.isCovariantNear hb h₀ h.hasVertexSymbols

/-- **The one-loop integrand of a vertex family with the inverse of its value at `0` as the
propagator** (Supplement `S-sec:symbols`, "Symbols": "inverses ... are taken fibrewise";
`S-prop:top-level` (e)): if `A` is a vertex family with the symbols `s`, eventually invertible at
`0`, and the symbol `s.f₀(p')` of `A(0)` is invertible at `p' ≢ 0`, then the one-loop integrand of
`A` with the propagator `A(0)⁻¹` has the symbol `oneLoopSymbol (s.f₀⁻¹) s.s₁ s.s₁' s.s₂`: the
inverse `A(0)⁻¹` commutes with the translations, as `A(0)` does
(`Representation.IsCovariantNear.isIntertwiningMap_apply_zero`), and its fibres have the symbol
`s.f₀(p')⁻¹` (`IsTorusSymbolAlong.blochFibre_extend_ringInverse`). -/
theorem isTorusSymbolAlong_blochFibreIntegrand_ringInverse
    (h : IsVertexFamilyAlong l c c e e ρ ρ A s) (hU : ∀ᶠ a in l, ∀ q, IsUnit (A a q 0))
    (hs : ∀ p, 0 < momentumDist p → IsUnit (s.f₀ p)) :
    IsTorusSymbolAlong l K {-1, 0, 1} (fun a q' q ↦ blochFibreIntegrand
      (translation ℂ V' (Site (K a)) (Y a)) (e a) (Ring.inverse (A a q 0)) (A a q) q
        (planeWave q'))
      (oneLoopSymbol (fun p' ↦ Ring.inverse (s.f₀ p')) s.s₁ s.s₁' s.s₂) :=
  h.isTorusSymbolAlong_blochFibreIntegrand
    (fun a q ↦ (h.isCovariantNear a q).isIntertwiningMap_apply_zero.ringInverse_continuousLinearMap)
    (h.isTorusSymbolAlong_blochFibre_extend_ringInverse_zero hU hs)

end IsVertexFamilyAlong

end Integrand

end CoreLean.WilsonLoop
