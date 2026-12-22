import CoreLean.WilsonLoop.Core.OneLoopSymbol
import CoreLean.WilsonLoop.ForMathlib.RepresentationTheory.BlochFibreLeibniz
import CoreLean.WilsonLoop.ForMathlib.Topology.Algebra.Module.ModuleTopology

/-!
# The symbols of the fibres of composites, for every reading of the symbols

Supplement `S-sec:symbols` ("Symbols"), `S-prop:bare-polarisation`, Step 2.  The fibre at the
plane wave of `q'` of a composite `T' T` of operators of the tori, where `T_a(q)` shifts the
quasi-momenta by `k ψ_q`, is the product of the fibre of `T'` at `q' + kq` and that of `T` at `q'`
(`Representation.IsTwistedIntertwiningMap.blochFibre_comp`).  So the symbols of the fibres of
composites, and of the terms of the Leibniz rules and of the expansion of the inverse
(`Representation.IsIntertwiningMap.blochFibre_leibniz`, `…_leibniz₂`, `…_neg_comp_comp`,
`…_inverseTerm₂`), are products of the symbols of the factors at shifted momenta.

This file proves these rules once, for symbols with any reading (`IsTorusSymbolOn l K R L`: the
regular set `R` of pairs of momenta, the pairs of labels `L` at which the symbol is read).  Each
factor has its own reading, and the composite is a symbol on every reading `(R, L)` whose points,
shifted as the factor is, lie in the reading of each factor.  The two readings in use are
instances:

* the symbols of the one-loop integrands (`IsTorusSymbolAlong`), whose regular sets move with the
  shifts (`IsTorusSymbolAlong.blochFibre_comp`, …, `Core/VertexCalculus.lean`);
* the fibre symbols (`IsTorusFibreSymbolAlong`), continuous everywhere and read at every pair of
  labels, where the conditions on the readings are trivial.

## Main statements

* `IsTorusSymbolOn.blochFibre_comp`, `IsTorusSymbolOn.blochFibre_comp_of_isIntertwiningMap`: the
  symbol of the fibres of a composite.
* `IsTorusSymbolOn.blochFibre_leibniz`, `IsTorusSymbolOn.blochFibre_leibniz₂`: the symbols of the
  fibres of the terms of the Leibniz rules.
* `IsTorusSymbolOn.blochFibre_inverse`, `IsTorusSymbolOn.blochFibre_inverse₂`: the symbols of the
  fibres of the terms of the expansion of the inverse.
* `shift_mem_torusSymbolRegularSet`, `AddSubgroup.add_zsmul_notMem_zmultiples`: the shifts of the
  readings of the symbols of the one-loop integrands.

## References

* Supplement (`BALABAN_SUPPLEMENT.tex`) `S-sec:symbols` ("Symbols"), `S-prop:bare-polarisation`.
-/

open Filter Function Representation

noncomputable section

/-- **A shift by a multiple of `q` keeps an element out of the multiples of `q`.** -/
theorem AddSubgroup.add_zsmul_notMem_zmultiples {G : Type*} [AddGroup G] {q q' : G}
    (h : q' ∉ AddSubgroup.zmultiples q) (k : ℤ) : q' + k • q ∉ AddSubgroup.zmultiples q :=
  mt (AddSubgroup.add_mem_cancel_right _ (zsmul_mem (AddSubgroup.mem_zmultiples q) k)).1 h

namespace CoreLean.WilsonLoop

/-- **The shift of a regular pair is regular for the singular points it moves**: if the singular
points `j + k`, `j ∈ S`, lie in `T`, then `(p' + kp, p)` is regular for `S` when `(p', p)` is
regular for `T` (`mem_torusSymbolRegularSet_image_add_iff`). -/
theorem shift_mem_torusSymbolRegularSet {ι : Type*} [Fintype ι] {S T : Finset ℤ} {k : ℤ}
    (h : S.image (· + k) ⊆ T) {x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι}
    (hx : x ∈ torusSymbolRegularSet T) : (x.1 + k • x.2, x.2) ∈ torusSymbolRegularSet S :=
  mem_torusSymbolRegularSet_image_add_iff.1 (torusSymbolRegularSet_anti h hx)

variable {D D' D'' V' W' U' : Type*} [AddCommGroup V'] [Module ℂ V'] [AddCommGroup W']
  [Module ℂ W'] [AddCommGroup U'] [Module ℂ U'] [FiniteDimensional ℂ W'] [FiniteDimensional ℂ U']
  [Finite D'] [Finite D'']
  [TopologicalSpace ((D → V') →ₗ[ℂ] (D' → W'))] [IsModuleTopology ℂ ((D → V') →ₗ[ℂ] (D' → W'))]
  [TopologicalSpace ((D' → W') →ₗ[ℂ] (D'' → U'))]
  [IsModuleTopology ℂ ((D' → W') →ₗ[ℂ] (D'' → U'))]
  [TopologicalSpace ((D → V') →ₗ[ℂ] (D'' → U'))] [IsModuleTopology ℂ ((D → V') →ₗ[ℂ] (D'' → U'))]
  {α : Type*} {l : Filter α} {K : α → ℕ} [∀ a, NeZero (K a)]
  {Y Y' Y'' : α → Type*} [∀ a, AddAction (Site (K a)) (Y a)]
  [∀ a, AddAction (Site (K a)) (Y' a)] [∀ a, AddAction (Site (K a)) (Y'' a)]
  {c : ∀ a, AddAction.FundamentalChart (Site (K a)) D (Y a)}
  {c' : ∀ a, AddAction.FundamentalChart (Site (K a)) D' (Y' a)}
  {c'' : ∀ a, AddAction.FundamentalChart (Site (K a)) D'' (Y'' a)}
  {R R₀ R₁ R₂ R₃ R₄ R₅ R₆ R₇ R₈ : Set (EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4))}
  {L L₀ L₁ L₂ L₃ L₄ L₅ L₆ L₇ L₈ : ∀ a, Site (K a) → Site (K a) → Prop}

/-! ### The symbols of composites -/

/-- **The symbol of the fibres of a composite** (Supplement `S-sec:symbols`, "Symbols": the
internal lines are at the shifted quasi-momenta).  If the maps `T_a(q)` shift the quasi-momenta
by `k ψ_q` and the fibres of `T` and `T'` at the plane waves have the symbols `M` on `(R₁, L₁)`
and `M'` on `(R₂, L₂)`, then the fibres of `T' T` have the symbol `M'(p' + k p, p) M(p', p)` on
every reading `(R, L)` which lies in `(R₁, L₁)` and, shifted by `k`, in `(R₂, L₂)`.  The shifts
need only hold eventually along `l`, as the symbols only read the tori eventually along `l`; the
same holds for the hypotheses of the rules below. -/
theorem IsTorusSymbolOn.blochFibre_comp (k : ℤ)
    {T : ∀ a, Site (K a) → (Y a → V') →ₗ[ℂ] (Y' a → W')}
    {T' : ∀ a, Site (K a) → (Y' a → W') →ₗ[ℂ] (Y'' a → U')}
    (hT : ∀ᶠ a in l, ∀ q : Site (K a),
      (translation ℂ V' (Site (K a)) (Y a)).IsTwistedIntertwiningMap
        (translation ℂ W' (Site (K a)) (Y' a)) (planeWave (k • q)) (T a q))
    {M : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) → (D → V') →ₗ[ℂ] (D' → W')}
    {M' : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) → (D' → W') →ₗ[ℂ] (D'' → U')}
    (h : IsTorusSymbolOn l K R₁ L₁
      (fun a q' q ↦ blochFibre (c a) (c' a) (planeWave q') (T a q)) M)
    (h' : IsTorusSymbolOn l K R₂ L₂
      (fun a q' q ↦ blochFibre (c' a) (c'' a) (planeWave q') (T' a q)) M')
    (hR : ∀ x ∈ R, x ∈ R₁ ∧ (x.1 + k • x.2, x.2) ∈ R₂)
    (hL : ∀ a q' q, L a q' q → L₁ a q' q ∧ L₂ a (q' + k • q) q) :
    IsTorusSymbolOn l K R L
      (fun a q' q ↦ blochFibre (c a) (c'' a) (planeWave q') (T' a q ∘ₗ T a q))
      fun p' p ↦ M' (p' + k • p) p ∘ₗ M p' p :=
  (h.map₂_shift h' k LinearMap.continuous_uncurry_comp hR hL).congr' (hT.mono fun a ha q' q _ ↦ by
    rw [(ha q).blochFibre_comp (c' := c' a), planeWave_add, add_comm]) fun _ _ ↦ rfl

/-- **The symbol of the fibres of a composite whose first factor commutes with the
translations**: if the fibres of `T` and `T'` at the plane waves have the symbols `M` on
`(R₁, L₁)` and `M'` on `(R₂, L₂)`, then the fibres of `T' T` have the symbol `M'(p', p) M(p', p)`
on every reading which lies in both (`Representation.IsIntertwiningMap.blochFibre_comp`). -/
theorem IsTorusSymbolOn.blochFibre_comp_of_isIntertwiningMap
    {T : ∀ a, Site (K a) → (Y a → V') →ₗ[ℂ] (Y' a → W')}
    {T' : ∀ a, Site (K a) → (Y' a → W') →ₗ[ℂ] (Y'' a → U')}
    (hT : ∀ᶠ a in l, ∀ q : Site (K a),
      (translation ℂ V' (Site (K a)) (Y a)).IsIntertwiningMap
        (translation ℂ W' (Site (K a)) (Y' a)) (T a q))
    {M : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) → (D → V') →ₗ[ℂ] (D' → W')}
    {M' : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) → (D' → W') →ₗ[ℂ] (D'' → U')}
    (h : IsTorusSymbolOn l K R₁ L₁
      (fun a q' q ↦ blochFibre (c a) (c' a) (planeWave q') (T a q)) M)
    (h' : IsTorusSymbolOn l K R₂ L₂
      (fun a q' q ↦ blochFibre (c' a) (c'' a) (planeWave q') (T' a q)) M')
    (hR : ∀ x ∈ R, x ∈ R₁ ∧ x ∈ R₂) (hL : ∀ a q' q, L a q' q → L₁ a q' q ∧ L₂ a q' q) :
    IsTorusSymbolOn l K R L
      (fun a q' q ↦ blochFibre (c a) (c'' a) (planeWave q') (T' a q ∘ₗ T a q))
      fun p' p ↦ M' p' p ∘ₗ M p' p :=
  ((h'.mono (fun x hx ↦ (hR x hx).2) fun a q' q hq ↦ (hL a q' q hq).2).map₂
    (h.mono (fun x hx ↦ (hR x hx).1) fun a q' q hq ↦ (hL a q' q hq).1)
    LinearMap.continuous_uncurry_comp).congr'
      (hT.mono fun a ha _ q _ ↦ ((ha q).blochFibre_comp (c' := c' a) _).symm) fun _ _ ↦ rfl

/-! ### The symbols of the terms of the Leibniz rules -/

/-- **The symbol of the fibres of the terms of first order of the Leibniz rule** (Supplement
`S-sec:symbols`, "Symbols": the internal lines are at the shifted quasi-momenta): if `F₀_a(q)`
keeps the quasi-momenta and `F₁_a(q)` shifts them by `k ψ_q`, and the fibres at the plane waves of
`F₀`, `Γ₀`, `F₁`, `Γ₁` have the symbols `f₀(p')`, `g₀(p')`, `s(p', p)`, `t(p', p)` on the readings
`(R₁, L₁)`, …, `(R₄, L₄)`, then the fibres of `Γ₁ F₀ + Γ₀ F₁` have the symbol
`t(p', p) f₀(p') + g₀(p' + k p) s(p', p)` (`Representation.IsIntertwiningMap.blochFibre_leibniz`)
on every reading which lies in those of the factors, shifted by `k` for `g₀`. -/
theorem IsTorusSymbolOn.blochFibre_leibniz (k : ℤ)
    {F₀ F₁ : ∀ a, Site (K a) → (Y a → V') →ₗ[ℂ] (Y' a → W')}
    {Γ₀ Γ₁ : ∀ a, Site (K a) → (Y' a → W') →ₗ[ℂ] (Y'' a → U')}
    (hF₀ : ∀ᶠ a in l, ∀ q : Site (K a),
      (translation ℂ V' (Site (K a)) (Y a)).IsIntertwiningMap
        (translation ℂ W' (Site (K a)) (Y' a)) (F₀ a q))
    (hF₁ : ∀ᶠ a in l, ∀ q : Site (K a),
      (translation ℂ V' (Site (K a)) (Y a)).IsTwistedIntertwiningMap
        (translation ℂ W' (Site (K a)) (Y' a)) (planeWave (k • q)) (F₁ a q))
    {f₀ : EuclideanSpace ℝ (Fin 4) → (D → V') →ₗ[ℂ] (D' → W')}
    {g₀ : EuclideanSpace ℝ (Fin 4) → (D' → W') →ₗ[ℂ] (D'' → U')}
    {s : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) → (D → V') →ₗ[ℂ] (D' → W')}
    {t : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) → (D' → W') →ₗ[ℂ] (D'' → U')}
    (hf₀ : IsTorusSymbolOn l K R₁ L₁ (fun a q' q ↦ blochFibre (c a) (c' a) (planeWave q')
      (F₀ a q)) fun p' _ ↦ f₀ p')
    (hg₀ : IsTorusSymbolOn l K R₂ L₂ (fun a q' q ↦ blochFibre (c' a) (c'' a) (planeWave q')
      (Γ₀ a q)) fun p' _ ↦ g₀ p')
    (hs : IsTorusSymbolOn l K R₃ L₃ (fun a q' q ↦ blochFibre (c a) (c' a) (planeWave q')
      (F₁ a q)) s)
    (ht : IsTorusSymbolOn l K R₄ L₄ (fun a q' q ↦ blochFibre (c' a) (c'' a) (planeWave q')
      (Γ₁ a q)) t)
    (hR : ∀ x ∈ R, x ∈ R₁ ∧ (x.1 + k • x.2, x.2) ∈ R₂ ∧ x ∈ R₃ ∧ x ∈ R₄)
    (hL : ∀ a q' q, L a q' q → L₁ a q' q ∧ L₂ a (q' + k • q) q ∧ L₃ a q' q ∧ L₄ a q' q) :
    IsTorusSymbolOn l K R L (fun a q' q ↦ blochFibre (c a) (c'' a) (planeWave q')
      (Γ₁ a q ∘ₗ F₀ a q + Γ₀ a q ∘ₗ F₁ a q))
      fun p' p ↦ t p' p ∘ₗ f₀ p' + g₀ (p' + k • p) ∘ₗ s p' p := by
  have := IsModuleTopology.toContinuousAdd ℂ ((D → V') →ₗ[ℂ] (D'' → U'))
  refine (((ht.mono (fun x hx ↦ (hR x hx).2.2.2) fun a q' q hq ↦ (hL a q' q hq).2.2.2).map₂
      (hf₀.mono (fun x hx ↦ (hR x hx).1) fun a q' q hq ↦ (hL a q' q hq).1)
      LinearMap.continuous_uncurry_comp).add
    ((hg₀.shift k (fun x hx ↦ (hR x hx).2.1) fun a q' q hq ↦ (hL a q' q hq).2.1).map₂
      (hs.mono (fun x hx ↦ (hR x hx).2.2.1) fun a q' q hq ↦ (hL a q' q hq).2.2.1)
      LinearMap.continuous_uncurry_comp)).congr'
    ((hF₀.and hF₁).mono fun a ha q' q _ ↦ ?_) fun _ _ ↦ rfl
  rw [(ha.1 q).blochFibre_leibniz (c' := c' a) (ha.2 q), planeWave_add, add_comm (planeWave q')]

/-- **The symbol of the fibres of the terms of second order of the Leibniz rule** (Supplement
`S-sec:symbols`, "Symbols"): if `F₀_a(q)` keeps the quasi-momenta and `F₁`, `F₁'`, `F₂` shift them
by `k ψ_q`, `k' ψ_q`, `k₂ ψ_q`, and the fibres of `F₀`, `Γ₀`, `F₁`, `F₁'`, `F₂`, `Γ₁`, `Γ₁'`,
`Γ₂` have the symbols `f₀`, `g₀`, `s₁`, `s₁'`, `s₂`, `t₁`, `t₁'`, `t₂` on the readings
`(R₁, L₁)`, …, `(R₈, L₈)`, then the fibres of `Γ₂ F₀ + Γ₁' F₁ + Γ₁ F₁' + Γ₀ F₂` have the symbol
`t₂(p', p) f₀(p') + t₁'(p' + k p, p) s₁(p', p) + t₁(p' + k' p, p) s₁'(p', p) +
g₀(p' + k₂ p) s₂(p', p)` (`Representation.IsIntertwiningMap.blochFibre_leibniz₂`) on every reading
which lies in those of the factors, each shifted as its factor is. -/
theorem IsTorusSymbolOn.blochFibre_leibniz₂ (k k' k₂ : ℤ)
    {F₀ F₁ F₁' F₂ : ∀ a, Site (K a) → (Y a → V') →ₗ[ℂ] (Y' a → W')}
    {Γ₀ Γ₁ Γ₁' Γ₂ : ∀ a, Site (K a) → (Y' a → W') →ₗ[ℂ] (Y'' a → U')}
    (hF₀ : ∀ᶠ a in l, ∀ q : Site (K a),
      (translation ℂ V' (Site (K a)) (Y a)).IsIntertwiningMap
        (translation ℂ W' (Site (K a)) (Y' a)) (F₀ a q))
    (hF₁ : ∀ᶠ a in l, ∀ q : Site (K a),
      (translation ℂ V' (Site (K a)) (Y a)).IsTwistedIntertwiningMap
        (translation ℂ W' (Site (K a)) (Y' a)) (planeWave (k • q)) (F₁ a q))
    (hF₁' : ∀ᶠ a in l, ∀ q : Site (K a),
      (translation ℂ V' (Site (K a)) (Y a)).IsTwistedIntertwiningMap
        (translation ℂ W' (Site (K a)) (Y' a)) (planeWave (k' • q)) (F₁' a q))
    (hF₂ : ∀ᶠ a in l, ∀ q : Site (K a),
      (translation ℂ V' (Site (K a)) (Y a)).IsTwistedIntertwiningMap
        (translation ℂ W' (Site (K a)) (Y' a)) (planeWave (k₂ • q)) (F₂ a q))
    {f₀ : EuclideanSpace ℝ (Fin 4) → (D → V') →ₗ[ℂ] (D' → W')}
    {g₀ : EuclideanSpace ℝ (Fin 4) → (D' → W') →ₗ[ℂ] (D'' → U')}
    {s₁ s₁' s₂ : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) → (D → V') →ₗ[ℂ] (D' → W')}
    {t₁ t₁' t₂ :
      EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) → (D' → W') →ₗ[ℂ] (D'' → U')}
    (hf₀ : IsTorusSymbolOn l K R₁ L₁ (fun a q' q ↦ blochFibre (c a) (c' a) (planeWave q')
      (F₀ a q)) fun p' _ ↦ f₀ p')
    (hg₀ : IsTorusSymbolOn l K R₂ L₂ (fun a q' q ↦ blochFibre (c' a) (c'' a) (planeWave q')
      (Γ₀ a q)) fun p' _ ↦ g₀ p')
    (hs₁ : IsTorusSymbolOn l K R₃ L₃ (fun a q' q ↦ blochFibre (c a) (c' a) (planeWave q')
      (F₁ a q)) s₁)
    (hs₁' : IsTorusSymbolOn l K R₄ L₄ (fun a q' q ↦ blochFibre (c a) (c' a) (planeWave q')
      (F₁' a q)) s₁')
    (hs₂ : IsTorusSymbolOn l K R₅ L₅ (fun a q' q ↦ blochFibre (c a) (c' a) (planeWave q')
      (F₂ a q)) s₂)
    (ht₁ : IsTorusSymbolOn l K R₆ L₆ (fun a q' q ↦ blochFibre (c' a) (c'' a) (planeWave q')
      (Γ₁ a q)) t₁)
    (ht₁' : IsTorusSymbolOn l K R₇ L₇ (fun a q' q ↦ blochFibre (c' a) (c'' a) (planeWave q')
      (Γ₁' a q)) t₁')
    (ht₂ : IsTorusSymbolOn l K R₈ L₈ (fun a q' q ↦ blochFibre (c' a) (c'' a) (planeWave q')
      (Γ₂ a q)) t₂)
    (hR : ∀ x ∈ R, x ∈ R₁ ∧ (x.1 + k₂ • x.2, x.2) ∈ R₂ ∧ x ∈ R₃ ∧ x ∈ R₄ ∧ x ∈ R₅ ∧
      (x.1 + k' • x.2, x.2) ∈ R₆ ∧ (x.1 + k • x.2, x.2) ∈ R₇ ∧ x ∈ R₈)
    (hL : ∀ a q' q, L a q' q → L₁ a q' q ∧ L₂ a (q' + k₂ • q) q ∧ L₃ a q' q ∧ L₄ a q' q ∧
      L₅ a q' q ∧ L₆ a (q' + k' • q) q ∧ L₇ a (q' + k • q) q ∧ L₈ a q' q) :
    IsTorusSymbolOn l K R L (fun a q' q ↦ blochFibre (c a) (c'' a) (planeWave q')
      (Γ₂ a q ∘ₗ F₀ a q + Γ₁' a q ∘ₗ F₁ a q + Γ₁ a q ∘ₗ F₁' a q + Γ₀ a q ∘ₗ F₂ a q))
      fun p' p ↦ t₂ p' p ∘ₗ f₀ p' + t₁' (p' + k • p) p ∘ₗ s₁ p' p +
        t₁ (p' + k' • p) p ∘ₗ s₁' p' p + g₀ (p' + k₂ • p) ∘ₗ s₂ p' p := by
  have := IsModuleTopology.toContinuousAdd ℂ ((D → V') →ₗ[ℂ] (D'' → U'))
  refine (((((ht₂.mono (fun x hx ↦ (hR x hx).2.2.2.2.2.2.2) fun a q' q hq ↦
      (hL a q' q hq).2.2.2.2.2.2.2).map₂
      (hf₀.mono (fun x hx ↦ (hR x hx).1) fun a q' q hq ↦ (hL a q' q hq).1)
      LinearMap.continuous_uncurry_comp).add
    ((ht₁'.shift k (fun x hx ↦ (hR x hx).2.2.2.2.2.2.1) fun a q' q hq ↦
      (hL a q' q hq).2.2.2.2.2.2.1).map₂
      (hs₁.mono (fun x hx ↦ (hR x hx).2.2.1) fun a q' q hq ↦ (hL a q' q hq).2.2.1)
      LinearMap.continuous_uncurry_comp)).add
    ((ht₁.shift k' (fun x hx ↦ (hR x hx).2.2.2.2.2.1) fun a q' q hq ↦
      (hL a q' q hq).2.2.2.2.2.1).map₂
      (hs₁'.mono (fun x hx ↦ (hR x hx).2.2.2.1) fun a q' q hq ↦ (hL a q' q hq).2.2.2.1)
      LinearMap.continuous_uncurry_comp)).add
    ((hg₀.shift k₂ (fun x hx ↦ (hR x hx).2.1) fun a q' q hq ↦ (hL a q' q hq).2.1).map₂
      (hs₂.mono (fun x hx ↦ (hR x hx).2.2.2.2.1) fun a q' q hq ↦ (hL a q' q hq).2.2.2.2.1)
      LinearMap.continuous_uncurry_comp)).congr'
    (((hF₀.and hF₁).and (hF₁'.and hF₂)).mono fun a ha q' q _ ↦ ?_) fun _ _ ↦ rfl
  rw [(ha.1.1 q).blochFibre_leibniz₂ (c' := c' a) (ha.1.2 q) (ha.2.1 q) (ha.2.2 q),
    planeWave_add, planeWave_add, planeWave_add, add_comm (planeWave q'),
    add_comm (planeWave q'), add_comm (planeWave q')]

/-! ### The symbols of the terms of the expansion of the inverse -/

section Inverse

open scoped LinearMap.ModuleTopology

variable [FiniteDimensional ℂ V'] [Finite D]
  [TopologicalSpace ((D' → W') →ₗ[ℂ] (D → V'))] [IsModuleTopology ℂ ((D' → W') →ₗ[ℂ] (D → V'))]
  {B₀ : ∀ a, Site (K a) → (Y' a → W') →ₗ[ℂ] (Y a → V')}
  {g₀ : EuclideanSpace ℝ (Fin 4) → (D' → W') →ₗ[ℂ] (D → V')}

/-- **The symbol of the fibres of the term of first order of the expansion of the inverse**
(Supplement `S-prop:bare-polarisation`, Step 2; `S-sec:symbols`, "Symbols"): if `B₀_a(q)` commutes
with the translations and `T_a(q)` shifts the quasi-momenta by `k ψ_q`, and the fibres at the
plane waves of `B₀` and `T` have the symbols `g₀(p')` on `(R₁, L₁)` and `s(p', p)` on `(R₂, L₂)`,
then the fibres of `-B₀ T B₀` have the symbol `-g₀(p' + k p) s(p', p) g₀(p')`
(`Representation.IsIntertwiningMap.blochFibre_neg_comp_comp`) on every reading which lies in
`(R₁, L₁)`, also shifted by `k`, and in `(R₂, L₂)`. -/
theorem IsTorusSymbolOn.blochFibre_inverse (k : ℤ)
    {T₁ : ∀ a, Site (K a) → (Y a → V') →ₗ[ℂ] (Y' a → W')}
    (hB₀ : ∀ᶠ a in l, ∀ q : Site (K a),
      (translation ℂ W' (Site (K a)) (Y' a)).IsIntertwiningMap
        (translation ℂ V' (Site (K a)) (Y a)) (B₀ a q))
    (hT₁ : ∀ᶠ a in l, ∀ q : Site (K a),
      (translation ℂ V' (Site (K a)) (Y a)).IsTwistedIntertwiningMap
        (translation ℂ W' (Site (K a)) (Y' a)) (planeWave (k • q)) (T₁ a q))
    {s : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) → (D → V') →ₗ[ℂ] (D' → W')}
    (hg₀ : IsTorusSymbolOn l K R₁ L₁ (fun a q' q ↦ blochFibre (c' a) (c a) (planeWave q')
      (B₀ a q)) fun p' _ ↦ g₀ p')
    (hs : IsTorusSymbolOn l K R₂ L₂ (fun a q' q ↦ blochFibre (c a) (c' a) (planeWave q')
      (T₁ a q)) s)
    (hR : ∀ x ∈ R, x ∈ R₁ ∧ (x.1 + k • x.2, x.2) ∈ R₁ ∧ x ∈ R₂)
    (hL : ∀ a q' q, L a q' q → L₁ a q' q ∧ L₁ a (q' + k • q) q ∧ L₂ a q' q) :
    IsTorusSymbolOn l K R L (fun a q' q ↦ blochFibre (c' a) (c a) (planeWave q')
      (-(B₀ a q ∘ₗ T₁ a q ∘ₗ B₀ a q))) fun p' p ↦ -(g₀ (p' + k • p) ∘ₗ s p' p ∘ₗ g₀ p') := by
  have := IsModuleTopology.isTopologicalAddGroup ℂ ((D' → W') →ₗ[ℂ] (D → V'))
  refine ((hg₀.shift k (fun x hx ↦ (hR x hx).2.1) fun a q' q hq ↦ (hL a q' q hq).2.1).map₂
    ((hs.mono (fun x hx ↦ (hR x hx).2.2) fun a q' q hq ↦ (hL a q' q hq).2.2).map₂
      (hg₀.mono (fun x hx ↦ (hR x hx).1) fun a q' q hq ↦ (hL a q' q hq).1)
      LinearMap.continuous_uncurry_comp) LinearMap.continuous_uncurry_comp).neg.congr'
      ((hB₀.and hT₁).mono fun a ha q' q _ ↦ ?_) fun _ _ ↦ rfl
  rw [(ha.1 q).blochFibre_neg_comp_comp (ha.2 q), planeWave_add, add_comm (planeWave q')]

/-- **The symbol of the fibres of the terms of second order of the expansion of the inverse**
(Supplement `S-prop:bare-polarisation`, Step 2; `S-sec:symbols`, "Symbols"): if `B₀_a(q)` commutes
with the translations and `T₁`, `T₁'`, `T₂` shift the quasi-momenta by `k ψ_q`, `k' ψ_q`,
`k₂ ψ_q`, with fibre symbols `g₀`, `s₁`, `s₁'`, `s₂` on the readings `(R₀, L₀)`, …, `(R₃, L₃)`,
then the fibres of `B₀ T₁' B₀ T₁ B₀ + B₀ T₁ B₀ T₁' B₀ - B₀ T₂ B₀` have the symbol
`g₀(p' + k p + k' p) s₁'(p' + k p, p) g₀(p' + k p) s₁(p', p) g₀(p') +
g₀(p' + k' p + k p) s₁(p' + k' p, p) g₀(p' + k' p) s₁'(p', p) g₀(p') -
g₀(p' + k₂ p) s₂(p', p) g₀(p')` (`Representation.IsIntertwiningMap.blochFibre_inverseTerm₂`) on
every reading which lies in those of the factors, each shifted as its factor is: `g₀` by `0`, `k`,
`k'`, `k + k'`, `k₂`, `s₁` by `0`, `k'`, `s₁'` by `0`, `k`. -/
theorem IsTorusSymbolOn.blochFibre_inverse₂ (k k' k₂ : ℤ)
    {T₁ T₁' T₂ : ∀ a, Site (K a) → (Y a → V') →ₗ[ℂ] (Y' a → W')}
    (hB₀ : ∀ᶠ a in l, ∀ q : Site (K a),
      (translation ℂ W' (Site (K a)) (Y' a)).IsIntertwiningMap
        (translation ℂ V' (Site (K a)) (Y a)) (B₀ a q))
    (hT₁ : ∀ᶠ a in l, ∀ q : Site (K a),
      (translation ℂ V' (Site (K a)) (Y a)).IsTwistedIntertwiningMap
        (translation ℂ W' (Site (K a)) (Y' a)) (planeWave (k • q)) (T₁ a q))
    (hT₁' : ∀ᶠ a in l, ∀ q : Site (K a),
      (translation ℂ V' (Site (K a)) (Y a)).IsTwistedIntertwiningMap
        (translation ℂ W' (Site (K a)) (Y' a)) (planeWave (k' • q)) (T₁' a q))
    (hT₂ : ∀ᶠ a in l, ∀ q : Site (K a),
      (translation ℂ V' (Site (K a)) (Y a)).IsTwistedIntertwiningMap
        (translation ℂ W' (Site (K a)) (Y' a)) (planeWave (k₂ • q)) (T₂ a q))
    {s₁ s₁' s₂ : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) → (D → V') →ₗ[ℂ] (D' → W')}
    (hg₀ : IsTorusSymbolOn l K R₀ L₀ (fun a q' q ↦ blochFibre (c' a) (c a) (planeWave q')
      (B₀ a q)) fun p' _ ↦ g₀ p')
    (hs₁ : IsTorusSymbolOn l K R₁ L₁ (fun a q' q ↦ blochFibre (c a) (c' a) (planeWave q')
      (T₁ a q)) s₁)
    (hs₁' : IsTorusSymbolOn l K R₂ L₂ (fun a q' q ↦ blochFibre (c a) (c' a) (planeWave q')
      (T₁' a q)) s₁')
    (hs₂ : IsTorusSymbolOn l K R₃ L₃ (fun a q' q ↦ blochFibre (c a) (c' a) (planeWave q')
      (T₂ a q)) s₂)
    (hR : ∀ x ∈ R, (x ∈ R₀ ∧ ∀ j ∈ ({k, k', k + k', k₂} : Finset ℤ), (x.1 + j • x.2, x.2) ∈ R₀) ∧
      (x ∈ R₁ ∧ (x.1 + k' • x.2, x.2) ∈ R₁) ∧ (x ∈ R₂ ∧ (x.1 + k • x.2, x.2) ∈ R₂) ∧ x ∈ R₃)
    (hL : ∀ a q' q, L a q' q →
      (L₀ a q' q ∧ ∀ j ∈ ({k, k', k + k', k₂} : Finset ℤ), L₀ a (q' + j • q) q) ∧
      (L₁ a q' q ∧ L₁ a (q' + k' • q) q) ∧ (L₂ a q' q ∧ L₂ a (q' + k • q) q) ∧ L₃ a q' q) :
    IsTorusSymbolOn l K R L (fun a q' q ↦ blochFibre (c' a) (c a) (planeWave q')
      (B₀ a q ∘ₗ T₁' a q ∘ₗ B₀ a q ∘ₗ T₁ a q ∘ₗ B₀ a q +
        B₀ a q ∘ₗ T₁ a q ∘ₗ B₀ a q ∘ₗ T₁' a q ∘ₗ B₀ a q - B₀ a q ∘ₗ T₂ a q ∘ₗ B₀ a q))
      fun p' p ↦
        g₀ (p' + k • p + k' • p) ∘ₗ s₁' (p' + k • p) p ∘ₗ g₀ (p' + k • p) ∘ₗ s₁ p' p ∘ₗ g₀ p' +
          g₀ (p' + k' • p + k • p) ∘ₗ s₁ (p' + k' • p) p ∘ₗ g₀ (p' + k' • p) ∘ₗ s₁' p' p ∘ₗ
            g₀ p' -
          g₀ (p' + k₂ • p) ∘ₗ s₂ p' p ∘ₗ g₀ p' := by
  have := IsModuleTopology.isTopologicalAddGroup ℂ ((D' → W') →ₗ[ℂ] (D → V'))
  -- each factor on the reading `(R, L)`, shifted as it is in the composites
  have hg₀₀ := hg₀.mono (fun x hx ↦ (hR x hx).1.1) fun a q' q hq ↦ (hL a q' q hq).1.1
  have hg (j : ℤ) (hj : j ∈ ({k, k', k + k', k₂} : Finset ℤ)) :=
    hg₀.shift j (fun x hx ↦ (hR x hx).1.2 j hj) fun a q' q hq ↦ (hL a q' q hq).1.2 j hj
  have hs₁₀ := hs₁.mono (fun x hx ↦ (hR x hx).2.1.1) fun a q' q hq ↦ (hL a q' q hq).2.1.1
  have hs₁k' := hs₁.shift k' (fun x hx ↦ (hR x hx).2.1.2) fun a q' q hq ↦ (hL a q' q hq).2.1.2
  have hs₁'₀ := hs₁'.mono (fun x hx ↦ (hR x hx).2.2.1.1) fun a q' q hq ↦ (hL a q' q hq).2.2.1.1
  have hs₁'k := hs₁'.shift k (fun x hx ↦ (hR x hx).2.2.1.2) fun a q' q hq ↦
    (hL a q' q hq).2.2.1.2
  have hs₂₀ := hs₂.mono (fun x hx ↦ (hR x hx).2.2.2) fun a q' q hq ↦ (hL a q' q hq).2.2.2
  refine ((((hg (k + k') (by simp)).map₂ (hs₁'k.map₂ ((hg k (by simp)).map₂
      (hs₁₀.map₂ hg₀₀ LinearMap.continuous_uncurry_comp) LinearMap.continuous_uncurry_comp)
      LinearMap.continuous_uncurry_comp) LinearMap.continuous_uncurry_comp).add
    ((hg (k' + k) (by simp [add_comm])).map₂ (hs₁k'.map₂ ((hg k' (by simp)).map₂
      (hs₁'₀.map₂ hg₀₀ LinearMap.continuous_uncurry_comp) LinearMap.continuous_uncurry_comp)
      LinearMap.continuous_uncurry_comp) LinearMap.continuous_uncurry_comp)).sub
    ((hg k₂ (by simp)).map₂ (hs₂₀.map₂ hg₀₀ LinearMap.continuous_uncurry_comp)
      LinearMap.continuous_uncurry_comp)).congr'
    (((hB₀.and hT₁).and (hT₁'.and hT₂)).mono fun a ha q' q _ ↦ ?_) fun p' p ↦ ?_
  · have e (j j' : ℤ) : planeWave (j' • q) + (planeWave (j • q) + planeWave q') =
        planeWave (q' + (j + j') • q) := by
      simp only [add_smul, planeWave_add]
      abel
    have e' (j : ℤ) : planeWave (j • q) + planeWave q' = planeWave (q' + j • q) := by
      rw [planeWave_add, add_comm]
    rw [(ha.1.1 q).blochFibre_inverseTerm₂ (ha.1.2 q) (ha.2.1 q) (ha.2.2 q), e, e, e', e', e']
  · simp only [add_smul, add_assoc]

end Inverse
end CoreLean.WilsonLoop
