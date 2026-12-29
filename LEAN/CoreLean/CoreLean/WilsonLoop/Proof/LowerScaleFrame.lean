module

public import CoreLean.WilsonLoop.Core.FrameCoordinateFamily
public import CoreLean.WilsonLoop.Proof.LowerScaleReading

/-!
# The second family of the lower scales at the frame of a step

Core `prop:lower-scale-chain`: the first part of the hypothesis on the holomorphic families of the
second family (`DensitySpaces.MixedSecondFineFamilies`), the coordinates of
`lem:trivial-coordinates`, holds for the spaces of the densities of a run which are those of a frame
`Φ` with the conditions `StepFrame.HasClass`.  What is left are the readings of the arguments.

## Main statements

* `exists_mixedSecondFineFamilies_iff`: for a frame the hypothesis is that on the readings.
* `exists_lowerScalePairs_identity`: the inputs `LowerScalePairs` for the identity at a frame.

## References

Core `prop:lower-scale-chain`, `lem:trivial-coordinates`, `cor:sets-second-family`.
-/

@[expose] public section

open Set

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom RetainedSmallField PairConcrete

variable {N : ℕ} [NeZero N]

/-- **The families of Core `prop:lower-scale-chain` at a frame**: for the spaces of a frame `Φ` with
the numbers of `exists_isTrivialCoordinateFamily`, the hypothesis `MixedSecondFineFamilies` with the
bound `Λ` of the weights of `ρ_{2,j}` is the condition that the arguments are read as in the cases
(a)–(c). -/
theorem exists_mixedSecondFineFamilies_iff (G : GaugeGroup N) [CompactSpace G.carrier]
    (hG : G.LieInput) (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ))
    (R₀ : SeqDom) (hR₀ : 28 ≤ R₀.L) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) :
    ∃ (m₁ : ℕ) (c : ℝ), 0 < c ∧
    ∀ {C : CubeSystem} (Φ : StepFrame C G), Φ.HasClass → C.L = R₀.L →
      Φ.Q₀.P.SameNumbers P₀ → Φ.CoordinateNumbers m₁ c →
    ∀ {j : ℕ} {hj : j ≤ C.k}, j < C.k → Φ.ρ.ρ₀ j ≤ 2 * (C.L : ℝ) ^ 3 * Φ.ρ.ρ₀ (j + 1) →
    ∀ {X : Finset (C.pi j hj).Idx} {Z : Finset (Site C.size)}
      (hZ : (C.pi j hj).unionSites X ⊆ Z) (i : ℕ) (h s : ℝ) {Pe : Type*}
      (args : Set (TermArgument N C.size Pe)),
      Φ.Sp.MixedSecondFineFamilies hG hZ i Φ.Pd.βd h s
          (finerWeight N C.L Φ.ρ.CJ (Φ.ρ.ρ₂ j)) args ↔
        ∀ A ∈ args, IsSecondFineRead hG C hZ j i Φ.Pd.βd h s (Φ.Sp.families j hj X)
          (Φ.Sp.derived j hj X) (A.pairOn _) := by
  obtain ⟨m₁, c, hc, H⟩ := exists_isTrivialCoordinateFamily G hG hconn R₀ hR₀ P₀ hP₀
  refine ⟨m₁, c, hc, fun {C} Φ hΦ hL hSame hn j hj hjk hρ X Z hZ i h s Pe args ↦
    ⟨fun h ↦ h.reads, fun h ↦ ⟨⟨_, ?_, H Φ hΦ hL hSame hn hj hjk X hZ⟩, h⟩⟩⟩
  exact hΦ.valid.trivWeights_le_finerWeight (S := C.seqDom) hn.c_pos (hn.ρ₀_pos j) hρ

/-- **The pairs of the lower scales at the identity and a frame** (Core
`prop:lower-scale-chain`): for the spaces of a frame `Φ` with the numbers of
`exists_isTrivialCoordinateFamily`, the trivial argument satisfies the inputs `LowerScalePairs`
without a hypothesis on the families. -/
theorem exists_lowerScalePairs_identity (G : GaugeGroup N) [CompactSpace G.carrier]
    (hG : G.LieInput) (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ))
    (R₀ : SeqDom) (hR₀ : 28 ≤ R₀.L) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) :
    ∃ (m₁ : ℕ) (c : ℝ), 0 < c ∧
    ∀ {C : CubeSystem} (Φ : StepFrame C G), Φ.HasClass → C.L = R₀.L →
      Φ.Q₀.P.SameNumbers P₀ → Φ.CoordinateNumbers m₁ c →
      (∀ j < C.k, Φ.ρ.ρ₀ j ≤ 2 * (C.L : ℝ) ^ 3 * Φ.ρ.ρ₀ (j + 1)) →
    ∀ {R : EvaluationRadii}, R.CJ = Φ.ρ.CJ → (∀ j < C.k, R.ρ₂ j = Φ.ρ.ρ₂ j) →
    ∀ {Pe : Type*} {A : TermArgument N C.size Pe}, A.config = 1 → A.entry = 0 →
    ∀ {n : ℕ} (T : TermAction N C Pe) (ℓ : Label C n) (Δ : (C.pi n ℓ.ord_le).Idx)
      (𝓚 : ConstructionClasses C G) {α₀ α₁ t β' cδ : ℝ}, 0 < t → 0 ≤ α₀ → 0 ≤ α₁ →
      T.LowerScalePairs ℓ hG (fun _ ↦ {A}) Δ Φ.Pd Φ.Sp R 𝓚 α₀ α₁ t β' cδ := by
  obtain ⟨m₁, c, hc, H⟩ := exists_isTrivialCoordinateFamily G hG hconn R₀ hR₀ P₀ hP₀
  refine ⟨m₁, c, hc, ?_⟩
  intro C Φ hΦ hL hSame hn hρ R hJ hR Pe A hU hA n T ℓ Δ 𝓚 α₀ α₁ t β' cδ ht h₀ h₁
  refine TermAction.LowerScalePairs.of_identity ht h₀ h₁ hU hA
    fun j hj _ hjn i _ _ z _ _ X _ _ ↦ ⟨_, ?_, H Φ hΦ hL hSame hn hj (hjn.trans_le ℓ.ord_le) X
      (C.unionSites_subset_trivialBox (le_trans hjn ℓ.ord_le) X)⟩
  rw [hJ, hR j (hjn.trans_le ℓ.ord_le)]
  exact hΦ.valid.trivWeights_le_finerWeight (S := C.seqDom) hn.c_pos (hn.ρ₀_pos j)
    (hρ j (hjn.trans_le ℓ.ord_le))

end CoreLean.WilsonLoop

end
