import CoreLean.WilsonLoop.Core.FibreSymbolAdjoint
import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.Complex.RealFormRangeProj
import CoreLean.WilsonLoop.ForMathlib.RepresentationTheory.ComplexificationTranslation

/-!
# The symbols of the normal equations of a system of operators

Supplement `S-sec:symbols`, "Symbols": "inverses, projections, and Schur complements are taken
fibrewise".  A map `T` of the fields which solves several linear equations `E_i T = F_i` at once,
with operators `E_i` of the fields whose joint kernel is trivial, also solves the single square
equation `(Σ_i E_iᵀ E_i) T = Σ_i E_iᵀ F_i`, the normal equations of the system.  For real
operators between the `ℓ²` fields of a family of tori, commuting with the translations, the fibres
of the complex extension of `E_iᵀ E_i` are `e_i(p)^* e_i(p)`, `e_i(p)` the symbol of `E_i`
(`HasFibreSymbol.adjoint_comp`), and the sum of these has the joint kernel of the `e_i(p)`
(`RealForm.ker_adjoint_comp_self_add_add`): it is invertible wherever the symbols have no common
kernel.  This is how a fibre equation with an invertible symbol
(`HasFibreSymbol.isTorusSymbolAlong_blochFibre_of_comp_eq`) is obtained from a system of equations
with an injective symbol which is not square.

## Main statements

* `HasFibreSymbol.sub`: symbols subtract.
* `HasFibreSymbol.adjoint_comp`: the extension of `Tᵀ F` has the symbol `t(p)^* f(p)`.
* `RealForm.ker_adjoint_comp_self_add_add`: `ker (Σ_i T_i^*T_i) = ⨅_i ker T_i`, three terms.

## References

* Supplement (`BALABAN_SUPPLEMENT.tex`) `S-sec:symbols` ("Symbols").
-/

open Filter Representation AddAction

noncomputable section

namespace RealForm

variable {E E₁ E₂ E₃ V V₁ V₂ V₃ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
  [FiniteDimensional ℝ E₁] [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]
  [FiniteDimensional ℝ E₂] [NormedAddCommGroup E₃] [InnerProductSpace ℝ E₃]
  [FiniteDimensional ℝ E₃] [AddCommGroup V] [Module ℂ V] [AddCommGroup V₁] [Module ℂ V₁]
  [AddCommGroup V₂] [Module ℂ V₂] [AddCommGroup V₃] [Module ℂ V₃]
  (e : RealForm E V) (e₁ : RealForm E₁ V₁) (e₂ : RealForm E₂ V₂) (e₃ : RealForm E₃ V₃)

/-- **`b(x, T^*T x)` is the squared norm of `T x`**: `b'(T x, T x) = |ℜ T x|² + |ℑ T x|²`
(`isAdjointPair_adjoint`, `sesqExtend_inner_self`). -/
theorem sesqExtend_adjoint_comp_self_apply (T : V →ₗ[ℂ] V₁) (x : V) :
    e.sesqExtend (innerₗ E) x (e.adjoint e₁ T (T x)) =
      (‖e₁.reHom (T x)‖ ^ 2 + ‖e₁.imHom (T x)‖ ^ 2 : ℝ) := by
  rw [← e.isAdjointPair_adjoint e₁ T, sesqExtend_inner_self]

/-- **`T₁^*T₁ + T₂^*T₂ + T₃^*T₃` has the joint kernel of the `T_i`** (the normal equations of the
system `T₁x = T₂x = T₃x = 0`): `b(x, Σ_i T_i^*T_i x) = Σ_i ‖T_i x‖²`
(`sesqExtend_adjoint_comp_self_apply`) vanishes only if every term does
(`sesqExtend_inner_self_eq_zero`). -/
theorem ker_adjoint_comp_self_add_add (T₁ : V →ₗ[ℂ] V₁) (T₂ : V →ₗ[ℂ] V₂) (T₃ : V →ₗ[ℂ] V₃) :
    LinearMap.ker (e.adjoint e₁ T₁ ∘ₗ T₁ + e.adjoint e₂ T₂ ∘ₗ T₂ + e.adjoint e₃ T₃ ∘ₗ T₃) =
      LinearMap.ker T₁ ⊓ LinearMap.ker T₂ ⊓ LinearMap.ker T₃ := by
  refine le_antisymm (fun x hx ↦ ?_) fun x hx ↦ by
    simp_all [Submodule.mem_inf, LinearMap.mem_ker]
  rw [LinearMap.mem_ker] at hx
  have h := congrArg (e.sesqExtend (innerₗ E) x) hx
  simp only [LinearMap.add_apply, LinearMap.comp_apply, map_add, map_zero,
    sesqExtend_adjoint_comp_self_apply, ← Complex.ofReal_add, Complex.ofReal_eq_zero] at h
  refine Submodule.mem_inf.2 ⟨Submodule.mem_inf.2
    ⟨LinearMap.mem_ker.2 (e₁.sesqExtend_inner_self_eq_zero.1 ?_),
      LinearMap.mem_ker.2 (e₂.sesqExtend_inner_self_eq_zero.1 ?_)⟩,
    LinearMap.mem_ker.2 (e₃.sesqExtend_inner_self_eq_zero.1 ?_)⟩ <;>
  rw [sesqExtend_inner_self, Complex.ofReal_eq_zero] <;>
  nlinarith [sq_nonneg ‖e₁.reHom (T₁ x)‖, sq_nonneg ‖e₁.imHom (T₁ x)‖,
    sq_nonneg ‖e₂.reHom (T₂ x)‖, sq_nonneg ‖e₂.imHom (T₂ x)‖,
    sq_nonneg ‖e₃.reHom (T₃ x)‖, sq_nonneg ‖e₃.imHom (T₃ x)‖]

end RealForm

namespace CoreLean.WilsonLoop

section Sub

variable {ι : Type*} {l : Filter ι} {d : ℕ} {K : ι → ℕ} [∀ m, NeZero (K m)]
  {D D' V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {X Y : ι → Type*} [∀ m, AddAction (Fin d → ZMod (K m)) (X m)]
  [∀ m, AddAction (Fin d → ZMod (K m)) (Y m)]
  {c : ∀ m, FundamentalChart (Fin d → ZMod (K m)) D (X m)}
  {c' : ∀ m, FundamentalChart (Fin d → ZMod (K m)) D' (Y m)}

/-- **Symbols subtract** (`HasFibreSymbol.add`, `HasFibreSymbol.smul`). -/
theorem HasFibreSymbol.sub {T T' : ∀ m, (X m → V) →ₗ[ℂ] (Y m → W)}
    {s s' : EuclideanSpace ℝ (Fin d) → (D → V) →ₗ[ℂ] (D' → W)} (h : HasFibreSymbol l c c' T s)
    (h' : HasFibreSymbol l c c' T' s') :
    HasFibreSymbol l c c' (fun m ↦ T m - T' m) fun p ↦ s p - s' p := by
  simpa only [sub_eq_add_neg, neg_one_smul] using h.add (h'.smul (-1))

end Sub

variable {ι : Type*} {l : Filter ι} {d : ℕ} {K : ι → ℕ} [∀ m, NeZero (K m)]
  {D D' D'' E₀ E₀' E₀'' V₀ W₀ U₀ : Type*} [Fintype D] [Fintype D'] [Fintype D'']
  [NormedAddCommGroup E₀] [InnerProductSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  [NormedAddCommGroup E₀'] [InnerProductSpace ℝ E₀'] [FiniteDimensional ℝ E₀']
  [NormedAddCommGroup E₀''] [InnerProductSpace ℝ E₀''] [FiniteDimensional ℝ E₀'']
  [AddCommGroup V₀] [Module ℂ V₀] [AddCommGroup W₀] [Module ℂ W₀] [AddCommGroup U₀] [Module ℂ U₀]
  {X Y Z : ι → Type*} [∀ m, Fintype (X m)] [∀ m, Fintype (Y m)] [∀ m, Fintype (Z m)]
  [∀ m, AddAction (Fin d → ZMod (K m)) (X m)] [∀ m, AddAction (Fin d → ZMod (K m)) (Y m)]
  [∀ m, AddAction (Fin d → ZMod (K m)) (Z m)]
  (e₀ : RealForm E₀ V₀) (e₀' : RealForm E₀' W₀) (e₀'' : RealForm E₀'' U₀)
  {c : ∀ m, FundamentalChart (Fin d → ZMod (K m)) D (X m)}
  {c' : ∀ m, FundamentalChart (Fin d → ZMod (K m)) D' (Y m)}
  {c'' : ∀ m, FundamentalChart (Fin d → ZMod (K m)) D'' (Z m)}

omit [Fintype D] [FiniteDimensional ℝ E₀] [∀ m, Fintype (X m)] in
/-- **The symbol of `Tᵀ F` is `t(p)^* f(p)`** (Supplement `S-sec:symbols`, "Symbols"): for real
operators `T_m`, `F_m` between the `ℓ²` fields of the tori commuting with the translations, whose
complex extensions have the symbols `t`, `f`, the complex extension of `T_mᵀ F_m` has the symbol
`t(p)^* f(p)`, the adjoint for the extended inner products of the cells (`HasFibreSymbol.adjoint`,
`HasFibreSymbol.comp`). -/
theorem HasFibreSymbol.adjoint_comp
    {T : ∀ m, (PiLp 2 fun _ : Y m ↦ E₀') →ₗ[ℝ] (PiLp 2 fun _ : Z m ↦ E₀'')}
    {F : ∀ m, (PiLp 2 fun _ : X m ↦ E₀) →ₗ[ℝ] (PiLp 2 fun _ : Z m ↦ E₀'')}
    {t : EuclideanSpace ℝ (Fin d) → (D' → W₀) →ₗ[ℂ] (D'' → U₀)}
    {f : EuclideanSpace ℝ (Fin d) → (D → V₀) →ₗ[ℂ] (D'' → U₀)}
    (ht : HasFibreSymbol l c' c'' (fun m ↦
      (RealForm.piLp (fun _ ↦ e₀') 2).extendHom (RealForm.piLp (fun _ ↦ e₀'') 2) (T m)) t)
    (hf : HasFibreSymbol l c c'' (fun m ↦
      (RealForm.piLp (fun _ ↦ e₀) 2).extendHom (RealForm.piLp (fun _ ↦ e₀'') 2) (F m)) f)
    (hT : ∀ᶠ m in l, (translationL2 ℝ E₀' (Fin d → ZMod (K m)) (Y m)).IsIntertwiningMap
      (translationL2 ℝ E₀'' (Fin d → ZMod (K m)) (Z m)) (T m))
    (hF : ∀ᶠ m in l, (translationL2 ℝ E₀ (Fin d → ZMod (K m)) (X m)).IsIntertwiningMap
      (translationL2 ℝ E₀'' (Fin d → ZMod (K m)) (Z m)) (F m)) :
    HasFibreSymbol l c c' (fun m ↦
      (RealForm.piLp (fun _ ↦ e₀) 2).extendHom (RealForm.piLp (fun _ ↦ e₀') 2)
        ((T m).adjoint ∘ₗ F m))
      fun p ↦ (RealForm.piLp (fun _ : D' ↦ e₀') 2).adjoint (RealForm.piLp (fun _ : D'' ↦ e₀'') 2)
        (t p) ∘ₗ f p := by
  have hTa := ht.adjoint e₀' e₀'' (hT.mono fun _ h ↦ h.extendHom_translationL2 e₀' e₀'')
    (hT.mono fun _ h ↦ h.extendHom_adjoint_translationL2 e₀' e₀'')
  simpa only [← RealForm.extendHom_comp] using
    hf.comp hTa (hF.mono fun _ h ↦ h.extendHom_translationL2 e₀ e₀'')

end CoreLean.WilsonLoop
