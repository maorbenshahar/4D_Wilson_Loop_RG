module

public import CoreLean.CubicGradient
public import CoreLean.PhiBox
public import CoreLean.StepCubePartition
public import CoreLean.WilsonLoop.Core.ParameterFamilyFields

/-!
# The gradient of the potential of a triple in divergence form

The functions `T`, `𝖣` and `𝖭` of the triple of the operators with parameters (Core
`def:operator-triple`), at every `1`-form and not only at the forms supported in `Z(σ)`, and the two
entries `K`, `p` of the divergence form `𝖭(A') = D^*_𝐔 K + p` (Supplement
`eq:gradient-representation`).

## Main definitions

For the families `E`, a centre, parameters, and a quadruple `Φ = (𝐔, K, ψ, p)`:

* `ParameterFamilies.linearise`: the linearising map `𝖣`.
* `ParameterFamilies.unshift`: `T(A') = A' - H 𝖣(A')`.
* `ParameterFamilies.movedConfig`: `W = e^{iaT(A')} 𝐔`.
* `ParameterFamilies.gradientForm`, `ParameterFamilies.gradient`: the gradient `𝖭` of the potential,
  at all bonds and on `Z(σ)`.
* `ParameterFamilies.gradientCurl`, `ParameterFamilies.gradientValue`: the entries `K` and `p`.
* `ParameterFamilies.solutionAt`: `𝓗(s; 𝔟)` with another source term.
* `ParameterFamilies.cubeAction`: `f_□(s; 𝔟) = Φ_□(𝓗(s; 𝔟))`.

## Main statements

* `ParameterFamilies.linearise_eq_tripleDcan`: at a form supported in `Z(σ)`, `𝖣` is upstream's
  `tripleDcan`, with which `ParameterFamilies.solution` is formed.

## Implementation notes

* The argument `A'` of Supplement `prop:two-run-gradients` is a form on the whole lattice, and so is
  the shifted argument `A''`, so the functions are needed at all forms.
* The maps read a form through its projection to `𝔤ᶜ`, so that their derivatives are those on the
  forms with values in `𝔤ᶜ`, and the transposes have values in `𝔤ᶜ`.
* `𝔇(A')ᵀ μ₁` with `μ₁ = Hᵀ j` is `(H 𝔇(A'))ᵀ j`, a transpose for the pairing of the `1`-forms.

## References

* Core `def:operator-triple`, `def:potential`, `eq:potential-gradients`, `lem:cubic-gradient`.
* Supplement `prop:two-run-gradients`, `eq:gradient-representation`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop.ParameterFamilies

open Lattices SequenceAverages SequenceIndex WalkLocal WalkFamilies PairConcrete ConcretePairing
  StepCubes

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {T : SeqDom} {m n : ℕ} {κ : ℝ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Form1 N (SequenceAverages.N0 T)

variable (E : ParameterFamilies T hG m n κ) (Yc : Set (Tor (ellT T.L T.mT)))
  (σ : Finset (Tor (ellT T.L T.mT))) (s : Tor (ellT T.L T.mT) → ℂ) (Φ : Quad T N)
  (A' : Form1 N (SequenceAverages.N0 T))

open Classical in
/-- **The linearising map `𝖣`** (Core `def:operator-triple`): the solution `ν` of
`ν = 𝖢(A' - Hν)` with values in `𝔤ᶜ` and `‖ν‖ ≤ a₃`, if there is one, at the projection of `A'` to
`𝔤ᶜ`. -/
def linearise : retainedTripleSetRows (S := T) (ZSigma E.hD m n Yc σ) → Mat :=
  if h : ∃ ν : retainedTripleSetRows (S := T) (ZSigma E.hD m n Yc σ) → Mat,
      (∀ c, ν c ∈ G.lieC) ∧
      retainedTripleSetLayerNorm (ZSigma E.hD m n Yc σ) (fun _ ↦ 1) ν ≤ E.a₃ ∧
      ν = retainedTripleSetRemainder (ZSigma E.hD m n Yc σ) Φ.U
        ((retainedLieProjection hG A').val - ((E.operators Yc σ s Φ).H ν).val)
    then h.choose else 0

open Classical in
/-- **At a form supported in `Z(σ)` the linearising map is that of the triple**, `tripleDcan`. -/
theorem linearise_eq_tripleDcan (A' : retainedTripleFineSpace hG (ZSigma E.hD m n Yc σ)) :
    E.linearise Yc σ s Φ A'.val =
      tripleDcan hG (ZSigma E.hD m n Yc σ) Φ.U (E.operators Yc σ s Φ) E.a₃ A' := by
  have hP : (retainedLieProjection hG A'.val).val = A'.val := by
    obtain ⟨X, hX⟩ := A'.2
    change SequenceOperators.piF1 hG Set.univ A'.val = A'.val
    rw [← hX]
    exact piF1_univ_piF1 hG _ X
  have key : ∀ p q : (retainedTripleSetRows (S := T) (ZSigma E.hD m n Yc σ) → Mat) → Prop, p = q →
      (if h : ∃ ν, p ν then h.choose else 0) = if h : ∃ ν, q ν then h.choose else 0 := by
    rintro p _ rfl
    rfl
  exact key _ _ (funext fun ν ↦ by rw [hP, Submodule.coe_sub])

/-- **`T(A') = A' - H 𝖣(A')`** (Core `def:operator-triple`). -/
def unshift : Fine := A' - ((E.operators Yc σ s Φ).H (E.linearise Yc σ s Φ A')).val

/-- **`W = e^{iaT(A')} 𝐔`** (Supplement `prop:two-run-gradients`). -/
def movedConfig : Config N (SequenceAverages.N0 T) := expMul (aC T) (E.unshift Yc σ s Φ A') Φ.U

/-- **The gradient `𝖭`** of the potential of the triple, at all bonds (Core
`def:operator-triple`). -/
def gradientForm : Fine :=
  retainedPotentialGradient hG
    (fun W ↦ retainedTripleSetPotential hG (ZSigma E.hD m n Yc σ) Φ.U Φ.J (E.operators Yc σ s Φ)
      (E.linearise Yc σ s Φ) W.val) (retainedLieProjection hG A')

/-- **The gradient `𝖭` on `Z(σ)`** (Core `def:operator-triple`). -/
def gradient : retainedTripleFineSpace hG (ZSigma E.hD m n Yc σ) :=
  retainedTripleCompress hG _ (E.gradientForm Yc σ s Φ A')

/-- **The first entry** `K = F(W) - F(𝐔) - D_𝐔 A'` (Supplement `eq:gradient-representation`). -/
def gradientCurl : Form2 N (SequenceAverages.N0 T) :=
  curv (aC T) hG (E.movedConfig Yc σ s Φ A') - curv (aC T) hG Φ.U - D1 (aC T) Φ.U A'

/-- **The transpose** `(H d)ᵀ` of a linear map `d` into the data followed by `H(s)`. -/
def liftTranspose (d : Fine →L[ℂ] (retainedTripleSetRows (S := T) (ZSigma E.hD m n Yc σ) → Mat)) :
    Fine →ₗ[ℂ] Fine :=
  transpose (pairForm1 (aC T)) (pairForm1 (aC T)) (pairForm1_nondegenerate (a0_pos T))
    (retainedTripleSetLift hG _ (E.operators Yc σ s Φ) ∘ₗ d.toLinearMap)

/-- **The last entry** (Supplement `eq:gradient-representation`), with `A = T(A')`,
`p = (𝖤 D^*_W - D^*_𝐔)F(W) - Δ'(𝐔)A' - 𝔇(A')ᵀ μ₁ - 𝔇₃(A')ᵀ μ₂`.  The form `𝖤 D^*_W F(W)` is the
gradient of the action at `A` (`gradAction`), `μ₁ = Hᵀ(𝖭₀(A) + Δ(𝐔)A)` and `μ₂ = Hᵀ 𝐉`. -/
def gradientValue : Fine :=
  gradAction (aC T) hG Φ.U (E.unshift Yc σ s Φ A') -
    Ds2 (aC T) Φ.U (curv (aC T) hG (E.movedConfig Yc σ s Φ A')) - hessOp' (aC T) hG Φ.U A' -
    E.liftTranspose Yc σ s Φ (fderiv ℂ (E.linearise Yc σ s Φ) A')
      (N0 (aC T) hG Φ.U (E.unshift Yc σ s Φ A') + hessOp (aC T) hG Φ.U (E.unshift Yc σ s Φ A')) -
    E.liftTranspose Yc σ s Φ (fderiv ℂ (fun X ↦ E.linearise Yc σ s Φ X -
      retainedTripleSetQuadratic _ Φ.U (retainedLieProjection hG X).val
        (retainedLieProjection hG X).val) A') Φ.J

/-- **The function `𝓗(s; 𝔟)` with the source term `𝔣`** in the place of `G̃(s)𝐉` (Core
`prop:parameter-field`(vii)). -/
def solutionAt (𝔟 : LBond T → Mat) (𝔣 : retainedTripleFineSpace hG (ZSigma E.hD m n Yc σ)) :
    retainedTripleFineSpace hG (ZSigma E.hD m n Yc σ) :=
  paramFieldSrc hG m n Yc σ E.ωH E.KH E.ω₀ E.K₀ E.ωT E.KT E.a₃ E.a₅
    (extendParam σ fun c ↦ s c) Φ (rowsOf _ 𝔟) 𝔣

theorem solution_eq_solutionAt (𝔟 : LBond T → Mat) :
    E.solution Yc σ s Φ 𝔟 = E.solutionAt Yc σ s Φ 𝔟 (E.force Yc σ s Φ Φ.J) := rfl

/-- **The function `f_□(s; 𝔟) = Φ_□(𝓗(s; 𝔟))`** of the cube `k` of the step (proof of Core
`lem:remainder-local`), with the cube function `Φ_□` of the weight `ζ_□` of Core
`def:step-cubes`. -/
def cubeAction {q : ℕ} (k : Fin 4 → Fin q) (𝔟 : LBond T → Mat) : ℂ :=
  DirectAction.phiBox (fun x ↦ cubeZeta (ellT T.L T.mT) (piSide (S := T) m n) k (T.ef x)) Φ.U
    (a0 T) (E.solution Yc σ s Φ 𝔟).val

end CoreLean.WilsonLoop.ParameterFamilies
