import CoreLean.WilsonLoop.Core.FibreSymbol
import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.Complex.RealFormSesq
import CoreLean.WilsonLoop.ForMathlib.RepresentationTheory.BlochAdjoint

/-!
# The fibre symbol of the transpose of an operator

Supplement `S-sec:symbols`, "Symbols": the fibres at `U = 1` of the operators of the levels are
their symbols, and the symbol of the transpose `Tᵀ` of a real operator `T` is the conjugate
transpose of the symbol of `T`.

For real operators `T_m` between the `ℓ²` fields `PiLp 2 (X_m → E₀)`, `PiLp 2 (Y_m → E₀')` of a
family of tori, with values in real inner product spaces `E₀`, `E₀'` (for the levels, the Lie
algebra `𝔤`), the complex extensions to the fields with values in the complexifications `V₀`, `W₀`
(`𝔤^c`) carry the extended inner products `Σ_x b₀(f x, g x)` (`RealForm.sesqExtend_piLp_inner`),
for which the extension of `T_mᵀ` is adjoint to that of `T_m` (`RealForm.isAdjointPair_extendHom`).
If both commute with the translations, their Bloch fibres at the plane wave of `q`, unitary, are
adjoint for the extended inner products of the cells
(`Representation.IsIntertwiningMap.isAdjointPair_blochFibre`).  So if the extensions of `T_m`
have the fibre symbol `s`, those of `T_mᵀ` have the symbol `p ↦ s(p)^*`, the adjoint of `s(p)` for
the extended inner products of the cells (`RealForm.adjoint`, `HasFibreSymbol.adjoint`).

## Main statements

* `AddChar.mul_conj_apply`: the values of a character of a finite group are unitary.
* `HasFibreSymbol.adjoint`: the symbol of the transposes is the adjoint of the symbol.

## References

* Supplement (`BALABAN_SUPPLEMENT.tex`) `S-sec:symbols` ("Symbols").
-/

open Filter Representation AddAction
open scoped ComplexConjugate

noncomputable section

/-- **The values of a character of a finite group are unitary**: `ψ(x) ψ̄(x) = 1`. -/
theorem AddChar.mul_conj_apply {G : Type*} [Finite G] [AddCommGroup G] (ψ : AddChar G ℂ) (x : G) :
    ψ x * conj (ψ x) = 1 := by
  rw [← AddChar.map_neg_eq_conj, ← AddChar.map_add_eq_mul, add_neg_cancel,
    AddChar.map_zero_eq_one]

namespace CoreLean.WilsonLoop

variable {ι : Type*} {l : Filter ι} {d : ℕ} {K : ι → ℕ} [∀ m, NeZero (K m)]
  {D D' E₀ E₀' V₀ W₀ : Type*} [Fintype D] [Fintype D']
  [NormedAddCommGroup E₀] [InnerProductSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  [NormedAddCommGroup E₀'] [InnerProductSpace ℝ E₀'] [FiniteDimensional ℝ E₀']
  [AddCommGroup V₀] [Module ℂ V₀] [AddCommGroup W₀] [Module ℂ W₀]
  {X Y : ι → Type*} [∀ m, Fintype (X m)] [∀ m, Fintype (Y m)]
  [∀ m, AddAction (Fin d → ZMod (K m)) (X m)] [∀ m, AddAction (Fin d → ZMod (K m)) (Y m)]

/-- **The symbol of the transposes is the adjoint of the symbol** (Supplement `S-sec:symbols`,
"Symbols").  Let `T_m` be real operators between the `ℓ²` fields of the tori with values in real
forms `E₀`, `E₀'` of `V₀`, `W₀`, whose complex extensions commute with the translations and have
the fibre symbol `s`, and whose transposes `T_mᵀ` (`LinearMap.adjoint`) have complex extensions
commuting with the translations.  Then the extensions of the transposes have the fibre symbol
`p ↦ s(p)^*`, the adjoint of `s(p)` for the extended inner products of the cells
(`RealForm.adjoint`): the fibres at the plane waves of adjoint operators are adjoint
(`Representation.IsIntertwiningMap.isAdjointPair_blochFibre`), and the adjoint is unique
(`RealForm.eq_adjoint_of_isAdjointPair`). -/
theorem HasFibreSymbol.adjoint (e₀ : RealForm E₀ V₀) (e₀' : RealForm E₀' W₀)
    {c : ∀ m, FundamentalChart (Fin d → ZMod (K m)) D (X m)}
    {c' : ∀ m, FundamentalChart (Fin d → ZMod (K m)) D' (Y m)}
    {T : ∀ m, (PiLp 2 fun _ : X m ↦ E₀) →ₗ[ℝ] (PiLp 2 fun _ : Y m ↦ E₀')}
    {s : EuclideanSpace ℝ (Fin d) → (D → V₀) →ₗ[ℂ] (D' → W₀)}
    (h : HasFibreSymbol l c c' (fun m ↦
      (RealForm.piLp (fun _ ↦ e₀) 2).extendHom (RealForm.piLp (fun _ ↦ e₀') 2) (T m)) s)
    (hT : ∀ᶠ m in l, (translation ℂ V₀ (Fin d → ZMod (K m)) (X m)).IsIntertwiningMap
      (translation ℂ W₀ (Fin d → ZMod (K m)) (Y m))
      ((RealForm.piLp (fun _ ↦ e₀) 2).extendHom (RealForm.piLp (fun _ ↦ e₀') 2) (T m)))
    (hT' : ∀ᶠ m in l, (translation ℂ W₀ (Fin d → ZMod (K m)) (Y m)).IsIntertwiningMap
      (translation ℂ V₀ (Fin d → ZMod (K m)) (X m))
      ((RealForm.piLp (fun _ ↦ e₀') 2).extendHom (RealForm.piLp (fun _ ↦ e₀) 2) (T m).adjoint)) :
    HasFibreSymbol l c' c (fun m ↦
      (RealForm.piLp (fun _ ↦ e₀') 2).extendHom (RealForm.piLp (fun _ ↦ e₀) 2) (T m).adjoint)
      fun p ↦ (RealForm.piLp (fun _ : D ↦ e₀) 2).adjoint (RealForm.piLp (fun _ : D' ↦ e₀') 2)
        (s p) := by
  filter_upwards [h, hT, hT'] with m hm hTm hT'm q
  have : NeZero (Fintype.card (Fin d → ZMod (K m)) : ℂ) :=
    ⟨Nat.cast_ne_zero.2 Fintype.card_ne_zero⟩
  refine RealForm.eq_adjoint_of_isAdjointPair _ _ ?_
  rw [← hm q, RealForm.sesqExtend_piLp_inner, RealForm.sesqExtend_piLp_inner]
  refine hTm.isAdjointPair_blochFibre (c := c m) (c' := c' m) hT'm ?_ fun x ↦
    AddChar.mul_conj_apply _ x
  rw [← RealForm.sesqExtend_piLp_inner, ← RealForm.sesqExtend_piLp_inner]
  exact RealForm.isAdjointPair_extendHom _ _ fun a c ↦ by
    simp [LinearMap.adjoint_inner_right]

end CoreLean.WilsonLoop
