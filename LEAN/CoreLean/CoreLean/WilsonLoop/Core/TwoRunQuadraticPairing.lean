module

public import CoreLean.RetainedTripleSetStatement
public import CoreLean.WilsonLoop.Core.PullBackPairs
public import CoreLean.WilsonLoop.Core.TwoRunRowRemainder
public import CoreLean.WilsonLoop.Lattice.SpacingHomogeneity

/-!
# The quadratic defect of two runs, tested against a one-form

The residual of Supplement `eq:parameter-residual` contains the difference
`𝓛ᵀΔ^{(2)B}X - Δ^{(2)A}Q₁X` of the quadratic operators of the two runs.  Its pairing with a
`1`-form `δ` of run A is computed here from the currents and the lifts `H(s)` of the two runs,
before the Green operator of run A is applied.

## Main statements

* `Lattices.SeqDom.IsLocalShift.pairForm1_firstFormLiftT`: `⟨𝓛ᵀp, δ⟩_A = ⟨p, 𝓛δ⟩_B` for the
  pairings with the weights `a₀⁴` and `a₋₁⁴`; `TwoRunStep.pairForm1_firstFormLiftT` is the case of
  a step.
* `WalkLocal.pairForm1_retainedTripleSetQuadraticOperator`: the polarisation
  `⟨Δ^{(2)}A, W⟩ = 2⟨H 𝖢^{(2)}(A, W), 𝐉⟩` on the rows of a set, for one sequence.
* `TwoRunStep.exists_rowsA_eq`: every datum on the rows of run A is read from a datum on the rows
  of run B which vanishes off the common bonds.
* `TwoRunStep.pairForm1_quadratic_defect_eq`: the pairing of `δ` with the difference of the two
  quadratic operators.

## Implementation notes

The rows of `Z(σ)` of run B can be more than those of run A.  So the row
`ν_δ = 𝖢^{(2)A}(Q₁X, δ)` of the source is given in run B by any datum `η` which reads `ν_δ` in
run A, and the last term of the identity has `𝖢^{(2)B}(X, 𝓛δ) - η` where the source has
`Qᴬr₁^{(2)}(X, 𝓛δ)`.  The equality of these two is not used and not proved here.

The symmetry of the forms `𝖢^{(2)}` is a hypothesis.  It holds where the relative averages of the
rows are analytic at `0` (`WalkLocal.retainedTripleSetQuadratic_symm`).

## References

* Supplement `prop:two-run-parameter-fields`, `eq:parameter-residual`, `lem:moved-average`,
  `lem:form-lift`, `def:two-local-sequences`.
* Core `def:constraint-field`, `def:operator-triple`.
-/

public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

open Lattices SeqDom SequenceAverages SequenceIndex MultiscaleAverages PairConcrete
  ConcretePairing WalkLocal WalkFamilies

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-! ### The transpose of the torus lift -/

/-- An identity between pairings of `1`-forms on two lattices is kept when the two spacings are
multiplied by the same number. -/
theorem ConcretePairing.pairForm1_mul_eq_mul {n m : ℕ} [NeZero n] [NeZero m] {c b : ℂ}
    {A A' : Form1 N n} {B B' : Form1 N m} (h : pairForm1 c A A' = pairForm1 b B B') (a : ℂ) :
    pairForm1 (a * c) A A' = pairForm1 (a * b) B B' := by
  simp only [pairForm1_mul_spacing, LinearMap.smul_apply, h]

namespace Lattices.SeqDom.IsLocalShift

variable {A : SeqDom} (sh : A.IsLocalShift)

/-- **`⟨𝓛ᵀp, δ⟩_A = ⟨p, 𝓛δ⟩_B`** for the pairings of the finest lattices of the two runs, with the
weights `a₀⁴` and `a₋₁⁴` (Supplement `def:two-local-sequences`(ii), `lem:form-lift`). -/
theorem pairForm1_firstFormLiftT (U : Config N (SequenceAverages.N0 sh.fine))
    (p : Form1 N (SequenceAverages.N0 sh.fine)) (δ : Form1 N (SequenceAverages.N0 A)) :
    pairForm1 (aC A) (firstFormLiftT (h := hS A) (m := A.mT) (k := A.k) U p) δ =
      pairForm1 (aC sh.fine) p (firstFormLift (h := hS A) (m := A.mT) (k := A.k) U δ) := by
  have ha : aC sh.fine * (((2 * hS A + 1 : ℕ) : ℝ) : ℂ) = aC A := by
    rw [sh.aC_eq_mul_aC_fine, mul_comm, Complex.ofReal_natCast]
  have h := pairForm1_mul_eq_mul (transpose_spec (pairForm1 (((2 * hS A + 1 : ℕ) : ℝ) : ℂ))
    (pairForm1 1) (pairForm1_nondegenerate (by positivity))
    (firstFormLift (h := hS A) (m := A.mT) (k := A.k) U) p δ) (aC sh.fine)
  rw [ha, mul_one] at h
  exact h

/-- Different bonds of the layers of run A are different bonds of the layers of run B (Supplement
`def:two-run-step`). -/
theorem layerBond_injective (hE : sh.E = Set.univ) : Function.Injective (sh.layerBond hE) := by
  intro c c' h
  obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 (congrArg Subtype.val h)
  exact Subtype.ext (Prod.ext (Nat.succ_injective h₁) h₂)

end Lattices.SeqDom.IsLocalShift

/-! ### The quadratic operator of one sequence -/

/-- **The polarisation of `Δ^{(2)}`** on the rows of a set `Z`,
`⟨Δ^{(2)}A, W⟩ = 2⟨H 𝖢^{(2)}(A, W), 𝐉⟩` (Core `def:operator-triple`, Supplement
`prop:two-run-parameter-fields`).  The symmetry of `𝖢^{(2)}` is assumed at the two forms `A`, `W`
only. -/
theorem WalkLocal.pairForm1_retainedTripleSetQuadraticOperator [NeZero N] {S : SeqDom}
    {G : GaugeGroup N} (hG : G.LieInput) (Z : Set (Tor (ellT S.L S.mT)))
    (V : Config N (SequenceAverages.N0 S)) (J : Form1 N (SequenceAverages.N0 S))
    (op : RetainedTripleSetOperators hG Z) {A W : Form1 N (SequenceAverages.N0 S)}
    (hSym : retainedTripleSetQuadratic Z V A W = retainedTripleSetQuadratic Z V W A) :
    pairForm1 (aC S) (retainedTripleSetQuadraticOperator hG Z V J op A) W =
      2 * pairForm1 (aC S) (retainedTripleSetLift hG Z op (retainedTripleSetQuadratic Z V A W))
        J := by
  refine (symOp_spec A W).trans ?_
  change (2 : ℂ)⁻¹ *
    (2 * pairForm1 (aC S) (retainedTripleSetLift hG Z op (retainedTripleSetQuadratic Z V A W)) J +
      2 * pairForm1 (aC S) (retainedTripleSetLift hG Z op (retainedTripleSetQuadratic Z V W A)) J) =
    _
  rw [← hSym]
  ring

/-! ### The quadratic operators of two runs -/

namespace WilsonLoop.TwoRunStep

variable [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {ν : TwoRunNumbers}
  (T : TwoRunStep hG ν)

/-- **`⟨𝓛ᵀp, δ⟩_A = ⟨p, 𝓛δ⟩_B`** at the configuration `U^B` of a step of two runs (Supplement
`lem:form-lift`, `prop:two-run-parameter-fields`). -/
theorem pairForm1_firstFormLiftT (p : Form1 N (SequenceAverages.N0 T.shift.fine))
    (δ : Form1 N (SequenceAverages.N0 T.A)) :
    pairForm1 (aC T.A)
        (firstFormLiftT (h := hS T.A) (m := T.A.mT) (k := T.A.k) T.quadB.U p) δ =
      pairForm1 (aC T.shift.fine) p
        (firstFormLift (h := hS T.A) (m := T.A.mT) (k := T.A.k) T.quadB.U δ) :=
  T.shift.pairForm1_firstFormLiftT T.quadB.U p δ

variable (Yc : Set (Tor (ellT T.A.L T.A.mT))) (σ : Finset (Tor (ellT T.A.L T.A.mT)))
  (s : Tor (ellT T.A.L T.A.mT) → ℂ)

/-- **Every datum on the rows of `Z(σ)` of run A is read from one of run B**, which vanishes at the
rows of run B that are not bonds of `Z(σ)` of run A (Supplement `prop:two-run-parameter-fields`, for
`ν_δ`).  A datum with the first property alone is not unique. -/
theorem exists_rowsA_eq (hs : T.IsParameter Yc σ s)
    (μ : retainedTripleSetRows (S := T.A) (T.zA Yc σ) → Mat) :
    ∃ η : retainedTripleSetRows (S := T.shift.fine) (T.zB Yc σ) → Mat,
      T.rowsA Yc σ η = μ ∧
        ∀ b, (∀ c : retainedTripleSetRows (S := T.A) (T.zA Yc σ),
          T.shift.layerBond T.E_eq c.val ≠ b.val) → η b = 0 := by
  let e (c : retainedTripleSetRows (S := T.A) (T.zA Yc σ)) :
      retainedTripleSetRows (S := T.shift.fine) (T.zB Yc σ) :=
    ⟨T.shift.layerBond T.E_eq c.val, zA_subset_zB hs c.property⟩
  have he : Function.Injective e := fun c c' h ↦
    Subtype.ext (T.shift.layerBond_injective T.E_eq (congrArg Subtype.val h))
  refine ⟨Function.extend e μ 0, funext fun c ↦ ?_, fun b hb ↦ ?_⟩
  · rw [T.rowsA_apply Yc σ s hs]
    exact he.extend_apply μ 0 c
  · refine Function.extend_apply' (f := e) μ 0 b ?_
    rintro ⟨c, rfl⟩
    exact hb c rfl

/-- **The quadratic defect of two runs, tested against a `1`-form `δ` of run A** (Supplement, the
proof of `prop:two-run-parameter-fields`):
`⟨δ, 𝓛ᵀΔ^{(2)B}X - Δ^{(2)A}Q₁X⟩_A` is
`2(⟨H^B η, 𝐉^B⟩_B - ⟨H^A ν_δ, 𝐉^A⟩_A) + 2⟨H^B(𝖢^{(2)B}(X, 𝓛δ) - η), 𝐉^B⟩_B` for every datum `η` of
run B which reads `ν_δ = 𝖢^{(2)A}(Q₁X, δ)` in run A; `TwoRunStep.exists_rowsA_eq` gives one.

The symmetry of the two forms `𝖢^{(2)}` is assumed here (expected from Core
`prop:relative-average`(i), by `WalkLocal.retainedTripleSetQuadratic_symm`).  The source has
`Qᴬr₁^{(2)}(X, 𝓛δ)` for the difference `𝖢^{(2)B}(X, 𝓛δ) - η`. -/
theorem pairForm1_quadratic_defect_eq (X : Form1 N (SequenceAverages.N0 T.shift.fine))
    (δ : Form1 N (SequenceAverages.N0 T.A))
    (η : retainedTripleSetRows (S := T.shift.fine) (T.zB Yc σ) → Mat)
    (hA : ∀ Z W, retainedTripleSetQuadratic (S := T.A) (T.zA Yc σ) T.quadA.U Z W =
      retainedTripleSetQuadratic (S := T.A) (T.zA Yc σ) T.quadA.U W Z)
    (hB : ∀ Z W, retainedTripleSetQuadratic (S := T.shift.fine) (T.zB Yc σ) T.quadB.U Z W =
      retainedTripleSetQuadratic (S := T.shift.fine) (T.zB Yc σ) T.quadB.U W Z)
    (hη : T.rowsA Yc σ η = retainedTripleSetQuadratic (S := T.A) (T.zA Yc σ) T.quadA.U
      (T.shift.fieldMap T.quadB.U X) δ) :
    pairForm1 (aC T.A) δ
        (firstFormLiftT (h := hS T.A) (m := T.A.mT) (k := T.A.k) T.quadB.U
            (retainedTripleSetQuadraticOperator (S := T.shift.fine) hG (T.zB Yc σ) T.quadB.U
              T.quadB.J (T.opsB Yc σ s) X) -
          retainedTripleSetQuadraticOperator (S := T.A) hG (T.zA Yc σ) T.quadA.U T.quadA.J
            (T.opsA Yc σ s) (T.shift.fieldMap T.quadB.U X)) =
      2 * (pairForm1 (aC T.shift.fine)
            (retainedTripleSetLift (S := T.shift.fine) hG (T.zB Yc σ) (T.opsB Yc σ s) η)
            T.quadB.J -
          pairForm1 (aC T.A)
            (retainedTripleSetLift (S := T.A) hG (T.zA Yc σ) (T.opsA Yc σ s) (T.rowsA Yc σ η))
            T.quadA.J) +
        2 * pairForm1 (aC T.shift.fine)
          (retainedTripleSetLift (S := T.shift.fine) hG (T.zB Yc σ) (T.opsB Yc σ s)
            (retainedTripleSetQuadratic (S := T.shift.fine) (T.zB Yc σ) T.quadB.U X
              (firstFormLift (h := hS T.A) (m := T.A.mT) (k := T.A.k) T.quadB.U δ) - η))
          T.quadB.J := by
  have eA := pairForm1_retainedTripleSetQuadraticOperator (S := T.A) hG (T.zA Yc σ) T.quadA.U
    T.quadA.J (T.opsA Yc σ s) (hA (T.shift.fieldMap T.quadB.U X) δ)
  have eB := (T.pairForm1_firstFormLiftT _ δ).trans
    (pairForm1_retainedTripleSetQuadraticOperator (S := T.shift.fine) hG (T.zB Yc σ) T.quadB.U
      T.quadB.J (T.opsB Yc σ s) (hB X _))
  rw [map_sub, pairForm1_symm _ δ, pairForm1_symm _ δ, eA, eB, ← hη, map_sub, map_sub,
    LinearMap.sub_apply]
  ring

end WilsonLoop.TwoRunStep

end CoreLean
