module

public import CoreLean.WilsonLoop.Core.RegularValues
public import CoreLean.WilsonLoop.Proof.ConstructionEstimates
public import CoreLean.WilsonLoop.Proof.LocalRegularValues
public import CoreLean.WilsonLoop.Proof.RegularCellBackground
public import CoreLean.WilsonLoop.Proof.RegularCellDomains
public import CoreLean.WilsonLoop.Proof.RunDensities
public import CoreLean.WilsonLoop.Proof.RunLabels

/-!
# The values of the regular sums of the densities of a construction — Core `eq:theorem-two`

Core `thm:inductive`(iii) (`Continuum Limit Drafts/BALABAN_CORE.tex`, proved in
`sec:regular-values`; [WL] `thm:densities`(iii), `eq:balaban-theorem-two`) bounds the sums of the
first family of regular terms of the densities, less the counterterm, by the numbers of the points
of the layers (`Core/RegularValues.lean`).  This file states it for the densities of the histories
of a construction of [WL], from the property that they are densities
(`ParameterConstants.TubeSetting.IsHistoryDensities`).

## Main definitions

* `ZeroCouplingSetting.WLConstruction.HasRegularValues`: the bound for all densities of the
  histories of a construction, with given numbers of the spaces of pairs.

## Main statements

* `exists_eventually_hasLocalRegularValues`: the local estimates for the densities of the histories,
  from those of every density of the Core (`exists_hasLocalRegularValues_of_isDensity`).
* `exists_eventually_hasRegularValues`: **Core `eq:theorem-two`** for the constructions with given
  constants, with a number `E₁(β')` uniform in the torus. Reduced to the local estimates
  `exists_eventually_hasLocalRegularValues`.

## Implementation notes

* **The numbers of the spaces of pairs.**  The regular terms are holomorphic on the spaces
  `𝔘^c_j`, which read the constants of the derived configurations, `β_d`, `B_r` and `M_c`.  They
  are constants of the construction in the Core, so `E₁` may depend on them, and they are fixed
  before it (`PairSpaceParams.HasNumbers`).  The property `WLConstruction.HasDensities` gives the
  spaces for each tube setting separately, without a relation between their numbers and without
  `DerivedConstants.Good`; so the bound with a uniform `E₁` applies to the densities of
  `HasDensities` only once these numbers are fixed there (ledger #89).

## References

* Core `thm:inductive`(iii), `eq:theorem-two`, `sec:regular-values`; [WL] `thm:densities`(iii),
  `eq:balaban-theorem-two`.
-/

@[expose] public section

noncomputable section

namespace CoreLean

namespace WilsonLoop

open RetainedSmallField

variable {N : ℕ}

/-- **The densities of the histories of a construction have the bound `eq:theorem-two`** (Core
`thm:inductive`(iii); [WL] `eq:balaban-theorem-two`), with the constants `K`, the numbers `P₀`,
`β_d`, `B_r`, `M_c = L^{mc}` of the spaces of pairs and the function `E₁`: on every tube setting on
a torus which admits the steps, for all spaces of the Core with these numbers, every history of the
tube and all shared data with which its densities `ϱ_n`, `n ≤ k`, are densities, with the reference
length of half the side (`TubeSetting.IsHistoryDensities`), every term of every `ϱ_n` has the bound
(`CoreTerm.HasRegularValues`) with the number `E₁(β')` for every exponent `β' ∈ (0, β_d]`. -/
def ZeroCouplingSetting.WLConstruction.HasRegularValues {G : GaugeGroup N} [NeZero N]
    [CompactSpace G.carrier] {L : ℕ} [NeZero L] {P : ZeroCouplingSetting G L} {T : TermConstants}
    (w : P.WLConstruction T) (K : DensityConstructionConstants) {hG : G.LieInput}
    (P₀ : DerivedConstants hG L) (βd Br : ℝ) (mc : ℕ) (E₁ : ℝ → ℝ) : Prop :=
  ∀ S : w.PC.TubeSetting, S.Admits → ∀ (Pp : PairSpaceParams N S.cubeSystem G)
    (derivedOver : (j : ℕ) → (hj : j ≤ S.cubeSystem.k) →
      PairSetsOver N (S.cubeSystem.pi j hj))
    (relicFamilies : (m : ℕ) → (Y : Finset (Site S.cubeSystem.size)) →
      Set (PolydiscFamily (PairOn N Y × (Site S.cubeSystem.size → (Matrix (Fin N) (Fin N) ℂ)ˣ) ×
        (Fin m → Form1 N S.cubeSystem.size)))),
    Pp.HasNumbers P₀ βd Br mc →
    ∀ (β₁ βc : ℕ → (ℕ → ℝ) → ℝ) (x : ℕ → ℝ), S.tube.IsHistory S.K S.k x →
    ∀ D : DensityCouplings N S.cubeSystem,
      S.IsHistoryDensities (w.runFamily.runData S)
        (DensitySpaces.core Pp S.ref derivedOver relicFamilies) K.refCoeff
        (S.cubeSystem.size / 2) β₁ βc x D →
      ∀ n (hn : n ≤ S.k) i, ∀ β' ∈ Set.Ioc 0 βd,
        ((S.historyDensity (w.runFamily.runData S) (β₁ + βc) x n hn).term i).HasRegularValues
          (w.runFamily.runData S).c D (E₁ β') β'

/-- **The local bounds in Core `sec:regular-values`**, uniform over the same histories and
spaces as `eq:theorem-two`.  They are those of every density of the Core whose backgrounds are
regular fields with a small constant (`exists_hasLocalRegularValues_of_isDensity`), and the
backgrounds of the history densities are such fields for small `γ`
(`eventually_background_mem_regularFields`; `prop:history-regular`(i), `thm:minimiser`(i)).
The extra factor `M⁴` of `lem:cell-smooth` is absorbed in `B`, chosen after the block size. -/
theorem exists_eventually_hasLocalRegularValues (G : GaugeGroup N) [NeZero N]
    [CompactSpace G.carrier] [ConnectedSpace G.carrier] (hsimple : G.IsSimple) (L : ℕ) [NeZero L] :
    ForallWLConstantsBeyond G L fun P T C eMc O Hc K ↦
      ∀ P₀ : DerivedConstants G.lieInput_of_compactSpace L, P₀.Good →
        ∀ βd Br : ℝ, βd ≤ P₀.βb → ∃ B : ℝ → ℝ, (∀ β', 0 ≤ B β') ∧
          P.ForallWLConstructionsBelow T C eMc O Hc
            (fun w ↦ ∀ S, (w.runFamily.runData S).c.IsConstructionConstants K S.ref)
            (fun w ↦ ∀ S : w.PC.TubeSetting, S.Admits →
              ∀ (Pp : PairSpaceParams N S.cubeSystem G) derivedOver relicFamilies,
              Pp.HasNumbers P₀ βd Br eMc →
              ∀ β₁ βc x, S.tube.IsHistory S.K S.k x → ∀ D : DensityCouplings N S.cubeSystem,
                S.IsHistoryDensities (w.runFamily.runData S)
                  (DensitySpaces.core Pp S.ref derivedOver relicFamilies) K.refCoeff
                  (S.cubeSystem.size / 2) β₁ βc x D →
                ∀ n (hn : n ≤ S.k) i, ∀ β' ∈ Set.Ioc 0 βd,
                  CoreTerm.HasLocalRegularValues
                    ((S.historyDensity (w.runFamily.runData S) (β₁ + βc) x n hn).term i)
                    (w.runFamily.runData S).c D (B β') β') := by
  -- the block size of the setting is beyond that of `lem:cell-smooth`
  by_cases hL : 49 ≤ L
  swap
  · exact ⟨fun _ ↦ default, .of_forall fun P ↦ absurd P.fortyNine_le_L hL⟩
  obtain ⟨m₀, H⟩ := exists_hasLocalRegularValues_of_isDensity (G := G) hsimple hL
  refine ⟨fun _ ↦ default, (ZeroCouplingSetting.eventually_le_blockExp fun _ ↦ m₀).mono ?_⟩
  intro P hm₀ T C _ eMc O Hc K hc _ P₀ hP₀ βd Br hd
  have hκ : polarisationKappa ≤ K.κ := by
    refine le_trans ?_ hc.two_pow_fifteen_le_κ
    unfold polarisationKappa
    linarith [Real.log_two_lt_d9]
  obtain ⟨η, B, hη, hB, H⟩ := H hP₀ hd Br eMc hm₀ K hκ
  refine ⟨B, hB, (P.eventually_background_mem_regularFields T C eMc O Hc _ hη).mono ?_⟩
  intro w hw hreg S hS Pp d r hp β₁ βc x _ D hD n hn i β' hβ
  exact H S hS w.isWLConstruction.e_eq.symm (hw S)
    (w.isWLConstruction.isWLRun.toIsSettingRun.isMinimalOrbit S) hp (hD.isDensity n hn)
    (hD.hasReferenceCoefficients.mono hn) i
    (S.isSpaced_label_historyDensity (w.runFamily.runData S) (β₁ + βc) x n hn i).separated
    (fun hn₁ ↦ hreg S (β₁ + βc) x n hn hn₁ _ ⟨i, rfl⟩) β' hβ

/-- **Core `eq:theorem-two`: the values of the regular sums** (Core `thm:inductive`(iii) for the
first family, `sec:regular-values`; [WL] `thm:densities`(iii), `eq:balaban-theorem-two`).  For a
simple group there is a threshold of the constants such that for all constants with the conditions
of [WL] beyond it and all numbers of the spaces of pairs, with the block size `M_c = L^{eMc}` of the
construction, with good constants of the derived configurations (upstream's `DerivedConstants.Good`)
and `β_d ≤ β_b` for the exponent `β_b` of `thm:background-field` (the Core has `β_b = ½(1 + β_d)`),
there is a function `E₁ ≥ 0` of the exponent `β'` such that for all small `γ` the densities of the
histories of every construction with these constants have the bound
`ZeroCouplingSetting.WLConstruction.HasRegularValues`.  The numbers `E₁(β')` depend on the constants
and on `β'` only, not on `γ`, the torus, the tube, the history, the order or the term.

*The proof of the Core.*  The background of a term is regular in the layers with small constants
(`prop:history-regular`(ii)), so in a cube of the scale of a layer `i > j` it is, in a gauge, the
exponential of a small field with a Hölder bound of its gradient (`thm:minimiser`(iv)).  In the
unit `a_j` this field is small like `L^{−(i−j)}`, and the terms of the small domains, which are
holomorphic on the spaces `𝔘^c_j`, have at it the second-order expansion of `lem:cell-smooth`,
whose quadratic part is cancelled by the counterterm `β_j A` (`lem:cell-energy`; `β_j` is a
coefficient of the family with the reference length `ℓ_r`).  The remainder is
`O(L^{−(4+β')(i−j)})` for each of the `L^{4(i−j)}` points of `T^{(j)}` in a cell of the layer `i`.
The large domains are exponentially small in `L^{i−j}`.

*What it uses of the hypotheses.*  Of the property that the densities are densities: that the first
family is one of regular terms, that its sum is invariant under the isometries which map `T^{(j)}`
onto itself at the minimal configurations for small data (`def:regular-terms`(iv),
`Density.IsDensity.regular_sum`; `lem:cell-energy` needs it), its coefficients, and that the
backgrounds are minimal; the regularity of the data comes from the run
(`TubeSetting.HasRegularHistories.historyRegular`). -/
theorem exists_eventually_hasRegularValues (G : GaugeGroup N) [CompactSpace G.carrier]
    [ConnectedSpace G.carrier] (hsimple : G.IsSimple) (L : ℕ) [NeZero L] :
    haveI := hsimple.neZero
    ForallWLConstantsBeyond G L fun P T C eMc O Hc K ↦
      ∀ P₀ : DerivedConstants G.lieInput_of_compactSpace L, P₀.Good →
        ∀ βd Br : ℝ, βd ≤ P₀.βb → ∃ E₁ : ℝ → ℝ, (∀ β', 0 ≤ E₁ β') ∧
          P.ForallWLConstructionsBelow T C eMc O Hc
            (fun w ↦ ∀ S, (w.runFamily.runData S).c.IsConstructionConstants K S.ref)
            (·.HasRegularValues K P₀ βd Br eMc E₁) := by
  have := hsimple.neZero
  refine (exists_eventually_hasLocalRegularValues G hsimple L).mono ?_
  intro P T C eMc O Hc K hc h P₀ hP₀ βd Br hd
  obtain ⟨B, hB, hlocal⟩ := h P₀ hP₀ βd Br hd
  have hκ : kappaC < K.κ := lt_of_lt_of_le (lt_add_of_pos_right _ (by norm_num : (0 : ℝ) < 2))
    hc.two_pow_nine_mul_add_two_le_κ
  have ht := regularTailBound_nonneg L K.terms.E₀_pos.le hκ
  refine ⟨fun β' ↦ regularTailBound L K.terms.E₀ K.κ + B β' + B β',
    fun β' ↦ add_nonneg (add_nonneg ht (hB β')) (hB β'), hlocal.mono ?_⟩
  intro w hw hw' S hS Pp derivedOver relicFamilies hp β₁ βc x hx D hD n hn i β' hβ y hy hχ
  obtain ⟨hr, hl⟩ := hw' S hS Pp derivedOver relicFamilies hp β₁ βc x hx D hD n hn i β' hβ
    y hy hχ
  have hs := (S.isSpaced_label_historyDensity (w.runFamily.runData S) (β₁ + βc) x n hn i).separated
  have hβ' := hβ.2.trans (hp.βd_eq ▸ Pp.βd_lt_one.le)
  refine DensityCouplings.hasRegularValues_of_cellSum hs hβ' (add_nonneg ht (hB β')) (hB β') hr ?_
  intro j hj hj₁ l hjl hln b hb
  have hjn := hjl.trans hln
  have hreg := (hD.isDensity n hn).regular j hj hj₁ hjn
  rw [(hw S).E₀_eq, (hw S).κ_eq] at hreg
  have he := Label.cellLayer_eq_of_mem_inner hln hb
  have hcell := (hl j hj hj₁ hjn b
    (CubeGrid.inner_mono (layerOf_subset _ _ _ _) hb)).norm_localCellSum_le
  rw [he] at hcell
  refine hreg.norm_cellSum_sub_le hκ K.terms.E₀_pos.le ?_ hβ' he hcell
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hj₁)
  intro X hX hΛ V hV
  exact (((hD.isDensity n hn).term i).backgroundIn y hy hχ |>.regular
    ⟨j, hjn⟩ X hX hΛ V hV).1

end WilsonLoop

end CoreLean
