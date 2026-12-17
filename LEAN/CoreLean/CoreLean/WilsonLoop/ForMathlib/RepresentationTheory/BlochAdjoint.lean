import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.SesquilinearForm.PiSum
import CoreLean.WilsonLoop.ForMathlib.RepresentationTheory.BlochFibre

/-!
# The Bloch fibres of adjoint operators

Let `b` be a sesquilinear form on `V`, linear in the first and `I`-semilinear in the second
argument.  On the functions `X → V` on a finite set it gives the form
`b_X(f, g) = Σ_x b(f x, g x)` (`LinearMap.piSum`).  If a group `H` acts on `X` with a fundamental
chart of cell `D` (`AddAction.FundamentalChart`), the Bloch waves of two characters `χ`, `χ'` with
`χ(h) I(χ'(h)) = 1` pair through the cells: `b_X(v_χ, w_{χ'}) = |H| b_D(v, w)`
(`Representation.piSum_blochWave_blochWave`).  For unitary characters and `I` the complex
conjugation, `χ' = χ`; for a bilinear form (`I = id`), `χ' = χ⁻¹`.

So the Bloch fibres of operators `T`, `T'` which commute with the translations and are adjoint
for the forms `b_X`, `b'_Y` are adjoint for the forms of the cells
(`Representation.IsIntertwiningMap.isAdjointPair_blochFibre`): the fibre of the adjoint at `χ'` is
the adjoint of the fibre at `χ`.  This is Supplement `S-sec:symbols`, "Symbols": the symbol of the
transpose of an operator at `U = 1` is the conjugate transpose of its symbol.

## Main statements

* `Representation.piSum_blochWave_blochWave`: `b_X(v_χ, w_{χ'}) = |H| b_D(v, w)`.
* `Representation.IsIntertwiningMap.isAdjointPair_blochFibre`: the fibres of adjoint operators
  are adjoint.
-/

open AddAction

namespace Representation

section BlochAdjoint

variable {k H D D' X Y V W : Type*} [CommRing k] [AddCommGroup H] [AddAction H X] [AddAction H Y]
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W] {I : k →+* k}
  [Fintype H] [Fintype D] [Fintype D'] [Fintype X] [Fintype Y]
  (c : FundamentalChart H D X) (c' : FundamentalChart H D' Y)

/-- **Bloch waves pair through the cells**: for characters `χ`, `χ'` with `χ(h) I(χ'(h)) = 1`,
`Σ_x b(v_χ(x), w_{χ'}(x)) = |H| Σ_d b(v(d), w(d))`. -/
theorem piSum_blochWave_blochWave (b : V →ₗ[k] V →ₛₗ[I] k) {χ χ' : AddChar H k}
    (hχ : ∀ h, χ h * I (χ' h) = 1) (v w : D → V) :
    LinearMap.piSum X b (blochWave c χ v) (blochWave c χ' w) =
      Fintype.card H * LinearMap.piSum D b v w := by
  rw [LinearMap.piSum_apply, LinearMap.piSum_apply, ← Fintype.sum_equiv c.equiv
    (fun p ↦ b (blochWave c χ v (c.equiv p)) (blochWave c χ' w (c.equiv p))) _ fun _ ↦ rfl,
    Fintype.sum_prod_type]
  simp only [blochWave_apply_equiv, map_smul, LinearMap.smul_apply, LinearMap.map_smulₛₗ,
    smul_eq_mul]
  simp_rw [← mul_assoc, mul_comm (I _) (χ _), hχ, one_mul, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul]

/-- **The Bloch fibres of adjoint operators are adjoint**: if `T` and `T'` commute with the
translations and are adjoint for the forms `b_X`, `b'_Y` summed over the points
(`LinearMap.piSum`), then for characters with `χ(h) I(χ'(h)) = 1` the fibres `T̂(χ)` and `T̂'(χ')`
are adjoint for the forms summed over the cells (Supplement `S-sec:symbols`, "Symbols"). -/
theorem IsIntertwiningMap.isAdjointPair_blochFibre [IsDomain k] [NeZero (Fintype.card H : k)]
    {b : V →ₗ[k] V →ₛₗ[I] k} {b' : W →ₗ[k] W →ₛₗ[I] k} {T : (X → V) →ₗ[k] (Y → W)}
    {T' : (Y → W) →ₗ[k] (X → V)}
    (hT : (translation k V H X).IsIntertwiningMap (translation k W H Y) T)
    (hT' : (translation k W H Y).IsIntertwiningMap (translation k V H X) T')
    (h : LinearMap.IsAdjointPair (LinearMap.piSum X b) (LinearMap.piSum Y b') T T')
    {χ χ' : AddChar H k} (hχ : ∀ h, χ h * I (χ' h) = 1) :
    LinearMap.IsAdjointPair (LinearMap.piSum D b) (LinearMap.piSum D' b')
      (blochFibre c c' χ T) (blochFibre c' c χ' T') := fun v w ↦ by
  have := h (blochWave c χ v) (blochWave c' χ' w)
  rw [hT.apply_blochWave (c' := c'), hT'.apply_blochWave (c' := c),
    piSum_blochWave_blochWave c' b' hχ, piSum_blochWave_blochWave c b hχ] at this
  exact mul_left_cancel₀ (NeZero.ne _) this

end BlochAdjoint

end Representation
