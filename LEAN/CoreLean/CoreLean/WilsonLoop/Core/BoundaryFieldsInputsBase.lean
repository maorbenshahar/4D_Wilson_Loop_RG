module

public import CoreLean.WilsonLoop.Core.BaseCurrent
public import CoreLean.WilsonLoop.Core.BodyFirstField
public import CoreLean.WilsonLoop.Core.ChainCentreArgument

/-!
# The divergence form of the current of the base, on a domain of a link

The second field of `prop:boundary-fields` (Core) is evaluated in the frame of the first
configuration, and `lem:first-frame-admissible` needs the current of the base `W₀` of the pair in
the divergence form `J(W₀) = D^*_UK₀ + D_Uψ₀ + p₀` on `Y₃`, with five numbers of at most `ρ_{0,m}`
on the layer `m`.  This is (E4) for the current of the base (`lem:base-current`(ii)), which
`IsConstructionPair.hasBaseCurrentConditions_scaled` proves for the pairs of `𝔈_n(Y; θρ)`.  Here it
is brought to the form of `MinimiserConstants.SuppliesSecondBoundary.of_isMovePair`: for the
configuration `W₀` instead of the base of the pair, and on a smaller domain.

## Main statements

* `HasBaseCurrentConditions.exists_forms`: the forms on a smaller domain, for any bounds.
* `IsConstructionPair.exists_forms`: the forms with the bounds `ρ_{0,m}` at a pair of the small set.

## References

* Core `lem:base-current`(ii), `def:evaluation-pairs`, `prop:boundary-fields`,
  `lem:first-frame-admissible`.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks CubeGrid

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {C : CubeSystem} {P : PairSpaceParams N C G}
  {Ω : ℕ → Finset (Site C.size)} {j : ℕ} {X Y : Finset (Site C.size)} {q : PairOn N X}
  {U₀ : GField G C.size} {𝔄 : Form1 N C.size} {W : Config N C.size} {hG : G.LieInput}

/-- **(E4) for the current of the base, on a smaller domain** (Core `lem:base-current`): let the
current of the base of the pair `q` over `U₀` satisfy (E4) with the bounds `bd` on `X`, and let the
configuration of `q` be `e^{ia₀𝔄}W` on the bonds of `X`.  Then on `Y ⊆ X` the current of `W` has a
divergence form with five numbers of at most `ρ_m` on the layer `m`, if the bounds are at most
`ρ_m`. -/
theorem HasBaseCurrentConditions.exists_forms {bd : LayerBounds}
    (h : HasBaseCurrentConditions P Ω bd j q (SupportField.restrict X U₀) 𝔄)
    (hq : EqOnBondsIn X q.toConfig (expMul (C.spacing 0 : ℂ) 𝔄 W)) (hY : Y ⊆ X) (hj : j ≤ C.k)
    {ρ : ℕ → ℝ} (hρ : ∀ m ≤ j, bd.size m ≤ ρ m) :
    ∃ F₀ : SecondEntryForms N C.size,
      F₀.IsFormOf G (C.spacing 0 : ℂ) ((SupportField.restrict Y U₀).extend 1).toConfig Y
        (fun b ↦ current (C.spacing 0 : ℂ) hG W b.1.1 b.1.2) ∧
      ∀ m ≤ j, F₀.IsOfSizeOn ((SupportField.restrict Y U₀).extend 1).toConfig Y
        (layerOf Ω j Y m) m P.βd (ρ m) := by
  -- the base of the pair is `W` on the bonds of `X`
  have hW : EqOnBondsIn X (q.base (C.spacing 0 : ℂ) 𝔄) W := fun b hb ↦
    ((hq.expMul (C.spacing 0 : ℂ) (-𝔄)) b hb).trans (by rw [expMul_neg_expMul])
  have hU : EqOnBondsIn Y ((SupportField.restrict X U₀).extend 1).toConfig
      ((SupportField.restrict Y U₀).extend 1).toConfig :=
    ((SupportField.eqOnBondsIn_toConfig_extend_restrict X U₀ 1).mono hY).trans
      (SupportField.eqOnBondsIn_toConfig_extend_restrict Y U₀ 1).symm
  obtain ⟨F₀, hF, hs⟩ := HasLayerDivergenceConditions.congr
    (J' := fun b ↦ current (C.spacing 0 : ℂ) hG W b.1.1 b.1.2) h fun b hb ↦
      (current_congr_of_eqOnBondsIn (C.spacing 0 : ℂ) hG hW hb).symm
  exact ⟨F₀, (hF.restrict hY).congr hU, fun m hm ↦ (((hs m hm).mono hY
    (layerOf_mono Ω j hY m)).congr hU (hm.trans hj)).mono_const (hρ m hm)⟩

/-- **The forms of the current of the base at a pair of the small set** (Core
`lem:base-current`(ii)): let `q` be a pair of the constructions on `X` over `U₀`, with the field of
the move `𝔄`, which satisfies the conditions of `𝔈_j(X; θρ)`, and let its configuration be
`e^{ia₀𝔄}W₀` on the bonds of `X`.  Then on `Y ⊆ X` the current of the base `W₀` has a divergence
form with five numbers of at most `ρ_{0,m}` on the layer `m`. -/
theorem IsConstructionPair.exists_forms {D : ℕ → Set (Finset (Site C.size))}
    {R : EvaluationRadii} {𝓚 : ConstructionClasses C G} {o : ℕ∞} {κ : ConstructionKind}
    (h : IsConstructionPair P D R 𝓚 o κ Ω j X q (SupportField.restrict X U₀) 𝔄)
    (hs : HasScaledConditions P Ω R κ j q (SupportField.restrict X U₀) 𝔄)
    (hc : 𝓚.HasRootCurrents P) (hR : R.IsValidForBaseCurrent P.β C.L C.k)
    (hq : EqOnBondsIn X q.toConfig (expMul (C.spacing 0 : ℂ) 𝔄 W)) (hY : Y ⊆ X) (hj : j ≤ C.k) :
    ∃ F₀ : SecondEntryForms N C.size,
      F₀.IsFormOf G (C.spacing 0 : ℂ) ((SupportField.restrict Y U₀).extend 1).toConfig Y
        (fun b ↦ current (C.spacing 0 : ℂ) hG W b.1.1 b.1.2) ∧
      ∀ m ≤ j, F₀.IsOfSizeOn ((SupportField.restrict Y U₀).extend 1).toConfig Y
        (layerOf Ω j Y m) m P.βd (R.ρ₀ m) :=
  (h.hasBaseCurrentConditions_scaled hs hc hR).exists_forms hq hY hj fun m _ ↦
    (R.scaledBounds_le_radii P.β_pos.le P.β_lt_one.le j m).2.1

end CoreLean.WilsonLoop
