module

public import CoreLean.WilsonLoop.Core.EvalPairRecursion
public import CoreLean.DT4b

/-!
# The `G`-transforms of upstream's evaluation data

Core `def:evaluation-pairs`(i) admits, "throughout this definition, the simultaneous
`G`-transforms of the indicated formations".  Upstream's kinds (`EvalKind`,
`Core/EvaluationPairs.lean`) have no constructor for them.  This file transforms upstream's data by
a gauge transformation of the sites (`PairData.gauge`: `𝐔^u`, `Ad_u 𝐉`, `U^u`), shows that the
moved datum is covariant (`PairData.move_gauge`, from `eq:current-covariance` and `expMul_gauge` of
`cor:direct-terms`(i)), that agreement on a set is preserved, and derives that upstream's kinds are
closed under the transforms with values in `G` over a class `𝓡` closed under them
(`EvalKind.gauge`), from the invariance of the explicit conditions and of the fields of a move.

## Main definitions

* `CoreLean.WilsonLoop.PairData.gauge`: the transform of a datum by a gauge transformation.

## Main statements

* `CoreLean.WilsonLoop.PairData.move_gauge`: the moved datum of the transform is the transform of
  the moved datum, by the transformed field and function.
* `CoreLean.WilsonLoop.PairData.IsExplicit.gauge`, `CoreLean.WilsonLoop.IsMoveField.gauge`: the
  explicit conditions and the fields of a move are invariant under the transforms with values in
  `G` (stated; their proofs are open).
* `CoreLean.WilsonLoop.EvalKind.gauge`, `CoreLean.WilsonLoop.PairData.Represents.gauge`: upstream's
  kinds, and the representation of a datum, pass to the transforms.

## References

* Core `def:evaluation-pairs`, `eq:moved-pair`, `eq:current-covariance`, `cor:direct-terms`(i).
-/

@[expose] public section

open Set

noncomputable section

namespace CoreLean

variable {N : ℕ}

open Lattices SeqDom SequenceAverages SequenceOperators RetainedSmallField PairConcrete LatticePaths
  Transports

namespace WilsonLoop

variable {S : SeqDom} {G : GaugeGroup N}

local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Torus" => Tor (ellT S.L S.mT)

/-- **The transform of a datum by a gauge transformation** `u` of the sites (Core
`def:evaluation-pairs`(i), the `G`-transforms; `def:current`(ii)): `𝐔^u(b) = u(b₋)𝐔(b)u(b₊)⁻¹`,
`(Ad_u 𝐉)(b) = Ad_{u(b₋)}𝐉(b)` and `U^u`, with the same scale, label and set. -/
@[simps]
def PairData.gauge (u : Fine → GLN) (P : PairData S N) : PairData S N where
  j := P.j
  Ω := P.Ω
  X := P.X
  Ub := P.Ub.gauge u
  J := AdF1 u P.J
  U := P.U.gauge u

/-- **The moved datum is gauge covariant** (Core `eq:moved-pair`, `cor:direct-terms`(i)): the
moved datum of the transform by `u`, with values in `G^c`, by `(Ad_u 𝐀, Ad_u ψ')` is the transform
of the moved datum by `(𝐀, ψ')`. -/
theorem PairData.move_gauge [NeZero N] (hG : G.LieInput) {u : Fine → GLN}
    (hu : ∀ x, u x ∈ G.complexified) (P : PairData S N) (j : ℕ) (Ω : ℕ → Set Torus)
    (X : Set Torus) (A : Forms) (ψ' : Form0 N (SequenceAverages.N0 S)) :
    (P.gauge u).move hG j Ω X (AdF1 u A) (AdF0 u ψ') = (P.move hG j Ω X A ψ').gauge u := by
  have hexp := expMul_gauge S P.Ub A u
  simp only [PairData.move, PairData.gauge, PairData.mk.injEq, true_and, and_true]
  refine ⟨?_, ?_⟩
  · rw [DirectAction.move_eq_expMul, DirectAction.move_eq_expMul]
    exact hexp
  · funext μ x
    rw [movedSecond_eq, hexp, D0_gauge, current_gauge _ hG _ hu, current_gauge _ hG _ hu]
    simp only [AdF1, movedSecond_eq, Ad_add, Ad_sub]

/-- **Agreement on a set passes to the transforms**: the transforms by `u` of two data which agree
on the bonds of `X` agree there. -/
theorem PairData.AgreeOn.gauge {X : Set Torus} {P P' : PairData S N} (h : P.AgreeOn X P')
    (u : Fine → GLN) :
    (P.gauge u).AgreeOn X (P'.gauge u) :=
  ⟨fun ν y hy ↦ by simp only [gauge_Ub, Config.gauge, h.Ub ν y hy],
    fun ν y hy ↦ by simp only [gauge_J, AdF1, h.J ν y hy],
    fun ν y hy ↦ by simp only [gauge_U, Config.gauge, h.U ν y hy]⟩

/-- **Agreement passes to the transforms.** -/
theorem PairData.Agree.gauge {P P' : PairData S N} (h : P.Agree P') (u : Fine → GLN) :
    (P.gauge u).Agree (P'.gauge u) :=
  ⟨h.j_eq, h.Ω_eq, h.X_eq, h.agreeOn.gauge u⟩

/-- The gauge field of the transform by `u` with values in `G` lies in `G` if that of the datum
does. -/
theorem PairData.gauge_U_mem {P : PairData S N} {u : Fine → GLN}
    (hP : ∀ μ x, P.U μ x ∈ G.carrier)
    (hu : ∀ x, u x ∈ G.carrier) (μ : Fin 4) (x : Fine) : (P.gauge u).U μ x ∈ G.carrier :=
  G.carrier.mul_mem (G.carrier.mul_mem (hu x) (hP μ x)) (G.carrier.inv_mem (hu _))

/-- The configuration of the transform by `u` with values in `G^c` lies in `G^c` if that of the
datum does. -/
theorem PairData.gauge_Ub_mem {P : PairData S N} {u : Fine → GLN}
    (hP : ∀ μ x, P.Ub μ x ∈ G.complexified)
    (hu : ∀ x, u x ∈ G.complexified) (μ : Fin 4) (x : Fine) :
    (P.gauge u).Ub μ x ∈ G.complexified :=
  G.complexified.mul_mem (G.complexified.mul_mem (hu x) (hP μ x)) (G.complexified.inv_mem (hu _))

/-- **The explicit conditions are invariant under the `G`-transforms** (Core
`def:evaluation-pairs`(i): the sets contain "the simultaneous `G`-transforms of the indicated
formations"): the transform of a datum with the explicit conditions by a gauge transformation with
values in `G ⊂ G^c` has them, with the forms `Ad_u A'`, `Ad_u K`, `Ad_u ψ`, `Ad_u p` (the norms are
those of unitary conjugation, the transports are covariant, and the gauges of (E2) are composed
with `u⁻¹`). -/
theorem PairData.IsExplicit.gauge [NeZero N] {hG : G.LieInput} {Q : PairSetting hG S}
    {ρ : StepRadii} (hComplex : G.carrier ≤ G.complexified) {s : PairSize}
    {P : PairData S N} (h : P.IsExplicit Q ρ s) {u : Fine → GLN} (hu : ∀ x, u x ∈ G.carrier) :
    (P.gauge u).IsExplicit Q ρ s := by
  sorry

/-- **The fields of a move are invariant under the `G`-transforms** (Core `def:evaluation-pairs`,
`eq:shift-domain`): for a gauge transformation `u` with values in `G`, `(Ad_u 𝐀, Ad_u ψ')` is a
field of a move of the same size at the transformed gauge field `U^u` (the five numbers are
formed with unitary conjugations and covariant differences and transports). -/
theorem IsMoveField.gauge [NeZero N] {hG : G.LieInput} {Q : PairSetting hG S} {n : ℕ}
    {X : Set Torus} {U : Config N (SequenceAverages.N0 S)} {h : ℝ} {A : Forms}
    {ψ' : Form0 N (SequenceAverages.N0 S)} (hm : IsMoveField Q n X U h A ψ') {u : Fine → GLN}
    (hu : ∀ x, u x ∈ G.carrier) : IsMoveField Q n X (U.gauge u) h (AdF1 u A) (AdF0 u ψ') := by
  sorry

section Kind

variable [NeZero N] {hG : G.LieInput} {Q : PairSetting hG S} {ρ : StepRadii}
  {𝓡 : Set (PairData S N)}

/-- **Upstream's kinds are closed under the `G`-transforms** (Core `def:evaluation-pairs`(i)) over a
class `𝓡` closed under them: the transform of a moved datum is the moved datum of the transform
(`PairData.move_gauge`), whose conditions hold by invariance (`PairData.IsExplicit.gauge`,
`IsMoveField.gauge`). -/
theorem EvalKind.gauge (hComplex : G.carrier ≤ G.complexified) {u : Fine → GLN}
    (hu : ∀ x, u x ∈ G.carrier)
    (h𝓡 : ∀ P ∈ 𝓡, P.gauge u ∈ 𝓡) {P : PairData S N} (h : EvalKind Q ρ 𝓡 P) :
    EvalKind Q ρ 𝓡 (P.gauge u) := by
  induction h with
  | root hP => exact .root (h𝓡 _ hP)
  | moved _ hE hPj hjn hΩ hX hm ih =>
    rw [← PairData.move_gauge hG (fun x ↦ hComplex (hu x))]
    exact .moved ih (hE.gauge hComplex hu) hPj hjn hΩ hX (hm.gauge hu)

/-- **The representation of a datum passes to the `G`-transforms** (Core `def:evaluation-pairs`(i)),
over a class `𝓡` closed under them. -/
theorem PairData.Represents.gauge (hComplex : G.carrier ≤ G.complexified) {u : Fine → GLN}
    (hu : ∀ x, u x ∈ G.carrier) (h𝓡 : ∀ P ∈ 𝓡, P.gauge u ∈ 𝓡) {Pd D : PairData S N}
    (h : Pd.Represents Q ρ 𝓡 D) : (Pd.gauge u).Represents Q ρ 𝓡 (D.gauge u) :=
  ⟨h.kind.gauge hComplex hu h𝓡, h.agree.gauge u, PairData.gauge_U_mem h.real_mem hu,
    PairData.gauge_Ub_mem h.pair_mem fun x ↦ hComplex (hu x)⟩

end Kind

end WilsonLoop

end CoreLean
