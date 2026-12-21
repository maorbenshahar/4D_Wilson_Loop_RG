import CoreLean.WilsonLoop.Core.VertexCalculusSmul
import CoreLean.WilsonLoop.Core.VertexFamily

/-!
# Real multiples of covariant families and of vertex families

Supplement `S-sec:symbols` ("Symbols"), `S-eq:vertex-symbols`: the operators of a step are linear
combinations with real coefficients of composites of local operators, such as the form
`Δ = ½(β + βᵀ)` with `β = (Q G₁ Q^*)⁻¹ - 𝖺 - 2 H₁ h C̃^{(2)} 𝐉 + 𝐆^{(2)}`.  A real multiple
`b ↦ r A(b)` of a family is covariant and of class `C²` with it, and its symbols are the complex
multiples `(r : ℂ) f₀`, `(r : ℂ) s₁`, … of those of `A`, the complex extension of `r A` being
`(r : ℂ) Ã`.  With the rules for sums (`IsCovariantFamilyAlong.add`, `IsVertexFamilyAlong.add`)
these are the rules of the real linear combinations.

## Main statements

* `Representation.IsCovariantNear.const_smul`: real multiples of covariant families are
  covariant.
* `IsCovariantFamilyAlong.const_smul`: the rule of the covariant families for real multiples.
* `RealForm.extendHom_real_smul`: the complex extension of a real multiple.
* `IsVertexFamilyAlong.const_smul`: the rule of the vertex families for real multiples, from that
  of the symbols of the vertices (`HasVertexSymbolsAlong.const_smul`, `Core.VertexCalculusSmul`).

The symbols of vertex families (`VertexSymbols`) form a complex vector space under the
componentwise operations.

## References

* Supplement (`BALABAN_SUPPLEMENT.tex`) `S-sec:symbols` ("Symbols"), `S-eq:vertex-symbols`.
-/

open Filter Finset Representation

noncomputable section

/-! ### Covariance -/

namespace Representation

variable {𝕜 G E V W : Type*} [NontriviallyNormedField 𝕜] [Group G] [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] [NormedAddCommGroup V] [NormedSpace 𝕜 V] [NormedAddCommGroup W]
  [NormedSpace 𝕜 W] {τ : Representation 𝕜 G E} {ρ : Representation 𝕜 G V}
  {σ : Representation 𝕜 G W} {A : E → V →L[𝕜] W} {x₀ : E}

/-- **The multiples of covariant families are covariant.** -/
theorem IsCovariantNear.const_smul (hA : τ.IsCovariantNear ρ σ A x₀) (r : 𝕜) :
    τ.IsCovariantNear ρ σ (fun x ↦ r • A x) x₀ := fun g ↦ by
  filter_upwards [hA g] with x hx
  rw [ContinuousLinearMap.toLinearMap_smul, ContinuousLinearMap.toLinearMap_smul, hx, map_smul]

end Representation

namespace CoreLean.WilsonLoop

/-! ### The complex extension of a real multiple -/

/-- **The complex extension of a real multiple** `r f` is the complex multiple `(r : ℂ) f̃`. -/
theorem _root_.RealForm.extendHom_real_smul {E E' V V' : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup E'] [Module ℝ E'] [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V']
    (e : RealForm E V) (e' : RealForm E' V') (r : ℝ) (f : E →ₗ[ℝ] E') :
    e.extendHom e' (r • f) = (r : ℂ) • e.extendHom e' f := by
  rw [map_smul]
  exact (RCLike.real_smul_eq_coe_smul (K := ℂ) r _).symm

/-! ### Covariant families -/

section CovariantFamily

variable {D D' V' W' : Type*} [AddCommGroup V'] [Module ℂ V'] [AddCommGroup W'] [Module ℂ W']
  [TopologicalSpace ((D → V') →ₗ[ℂ] (D' → W'))] [IsModuleTopology ℂ ((D → V') →ₗ[ℂ] (D' → W'))]
  {α : Type*} {l : Filter α} {K : α → ℕ} [∀ a, NeZero (K a)] {Y Y' V W Z : α → Type*}
  [∀ a, AddAction (Site (K a)) (Y a)] [∀ a, AddAction (Site (K a)) (Y' a)]
  [∀ a, NormedAddCommGroup (V a)] [∀ a, NormedSpace ℝ (V a)] [∀ a, NormedAddCommGroup (W a)]
  [∀ a, NormedSpace ℝ (W a)] [∀ a, NormedAddCommGroup (Z a)] [∀ a, NormedSpace ℝ (Z a)]
  {c : ∀ a, AddAction.FundamentalChart (Site (K a)) D (Y a)}
  {c' : ∀ a, AddAction.FundamentalChart (Site (K a)) D' (Y' a)}
  {e : ∀ a, RealForm (V a) (Y a → V')} {e' : ∀ a, RealForm (W a) (Y' a → W')}
  {ζ : ∀ a, Representation ℝ (Multiplicative (Site (K a))) (Z a)}
  {ρ : ∀ a, Representation ℝ (Multiplicative (Site (K a))) (V a)}
  {σ : ∀ a, Representation ℝ (Multiplicative (Site (K a))) (W a)}
  {A : ∀ a, Site (K a) → Z a → V a →L[ℝ] W a}
  {f₀ : EuclideanSpace ℝ (Fin 4) → (D → V') →ₗ[ℂ] (D' → W')}

/-- **The rule for real multiples**: if `A` is a covariant family with the symbol `f₀` at `0`,
then `z ↦ r A(z)` is a covariant family with the symbol `(r : ℂ) f₀` at `0`. -/
theorem IsCovariantFamilyAlong.const_smul (h : IsCovariantFamilyAlong l c c' e e' ζ ρ σ A f₀)
    (r : ℝ) :
    IsCovariantFamilyAlong l c c' e e' ζ ρ σ (fun a q z ↦ r • A a q z) ((r : ℂ) • f₀) :=
  { isComplexification_left := h.isComplexification_left
    isComplexification_right := h.isComplexification_right
    isCovariantNear := h.isCovariantNear.mono fun _ ha q ↦ (ha q).const_smul r
    contDiffAt := h.contDiffAt.mono fun _ ha q ↦ (ha q).const_smul r
    symbol_zero := (h.symbol_zero.const_smul (r : ℂ)).congr (fun a q' q ↦ by
      rw [ContinuousLinearMap.toLinearMap_smul, RealForm.extendHom_real_smul, blochFibre_smul])
      fun _ _ ↦ rfl }

end CovariantFamily

/-! ### The symbols of vertex families form a complex vector space -/

namespace VertexSymbols

variable {E D V' D' W' : Type*} [AddCommGroup V'] [Module ℂ V'] [AddCommGroup W'] [Module ℂ W']

instance : SMul ℂ (VertexSymbols E D V' D' W') :=
  ⟨fun z s ↦ ⟨z • s.f₀, z • s.s₁, z • s.s₁', z • s.s₂⟩⟩

variable (z : ℂ) (s : VertexSymbols E D V' D' W')

@[simp] theorem smul_f₀ : (z • s).f₀ = z • s.f₀ := rfl
@[simp] theorem smul_s₁ : (z • s).s₁ = z • s.s₁ := rfl
@[simp] theorem smul_s₁' : (z • s).s₁' = z • s.s₁' := rfl
@[simp] theorem smul_s₂ : (z • s).s₂ = z • s.s₂ := rfl

/-- The symbols form a complex vector space under the componentwise operations. -/
instance : Module ℂ (VertexSymbols E D V' D' W') where
  one_smul _ := by ext <;> simp
  mul_smul _ _ _ := by ext <;> simp [mul_smul]
  smul_zero _ := by ext <;> simp
  smul_add _ _ _ := by ext <;> simp
  add_smul _ _ _ := by ext <;> simp [add_smul]
  zero_smul _ := by ext <;> simp

end VertexSymbols

/-! ### Vertex families -/

section VertexFamily

variable {D D' E V' W' : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [AddCommGroup V'] [Module ℂ V'] [AddCommGroup W'] [Module ℂ W']
  [TopologicalSpace ((D → V') →ₗ[ℂ] (D' → W'))] [IsModuleTopology ℂ ((D → V') →ₗ[ℂ] (D' → W'))]
  {α : Type*} {l : Filter α} {K : α → ℕ} [∀ a, NeZero (K a)]
  {Y Y' V W : α → Type*} [∀ a, AddAction (Site (K a)) (Y a)]
  [∀ a, AddAction (Site (K a)) (Y' a)]
  [∀ a, NormedAddCommGroup (V a)] [∀ a, NormedSpace ℝ (V a)]
  [∀ a, NormedAddCommGroup (W a)] [∀ a, NormedSpace ℝ (W a)]
  {c : ∀ a, AddAction.FundamentalChart (Site (K a)) D (Y a)}
  {c' : ∀ a, AddAction.FundamentalChart (Site (K a)) D' (Y' a)}
  {e : ∀ a, RealForm (V a) (Y a → V')} {e' : ∀ a, RealForm (W a) (Y' a → W')}
  {ρ : ∀ a, Representation ℝ (Multiplicative (Site (K a))) (V a)}
  {σ : ∀ a, Representation ℝ (Multiplicative (Site (K a))) (W a)}
  {A : ∀ a, Site (K a) → (Fin 4 × Site (K a) → E) → V a →L[ℝ] W a}
  {s : VertexSymbols E D V' D' W'}

/-- **The rule for real multiples** (Supplement `S-eq:vertex-symbols`, `S-sec:symbols`): if `A`
is a vertex family with the symbols `s`, then `b ↦ r A(b)` is a vertex family with the symbols
`(r : ℂ) s` (`IsCovariantFamilyAlong.const_smul`, `HasVertexSymbolsAlong.const_smul`). -/
theorem IsVertexFamilyAlong.const_smul (h : IsVertexFamilyAlong l c c' e e' ρ σ A s) (r : ℝ) :
    IsVertexFamilyAlong l c c' e e' ρ σ (fun a q b ↦ r • A a q b) ((r : ℂ) • s) :=
  { toIsCovariantFamilyAlong := h.toIsCovariantFamilyAlong.const_smul r
    hasVertexSymbols := h.hasVertexSymbols.const_smul r }

end VertexFamily

end CoreLean.WilsonLoop
