import CoreLean.WilsonLoop.Core.BlochVertexFamilyLinear
import CoreLean.WilsonLoop.Core.LevelLayerAverageSymbols
import CoreLean.WilsonLoop.Core.LevelLayerCovariance
import CoreLean.WilsonLoop.Core.LevelSiteAverageSymbols
import CoreLean.WilsonLoop.GaugeGroup.LieCProjForm

/-!
# The three terms of the inverse of the fine Green operator

## Main definitions

* `levelG1TermAt` compresses a term of the inverse at the pair `(V, J(V))`.

## Main statements

* `levelG1InverseAt_one` identifies the operator at zero with the positive
  Landau operator in the units of the fine lattice.
* `eventually_exists_isBlochVertexFamilyAlong_bareLevelG1Inverse` reduces
  the vertices to those of the Landau operator and the two current corrections.
  These three families remain open.

## References

Core `def:operators`, `def:landau-operators`. Supplement `S-eq:step-form`,
`S-eq:g-one-inverse`, `S-eq:vertex-symbols`.
-/

open Filter Representation
open scoped Topology

noncomputable section

namespace CoreLean.WilsonLoop.ZeroCouplingSetting

open GaugeGroup SequenceOperators PairConcrete
open scoped TowerAction LevelAction LinearMap.ModuleTopology

attribute [local instance] AddAction.prodSnd

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}
  (P : ZeroCouplingSetting G L)

local notation "h𝔤" => G.lieInput_of_compactSpace
local notation "𝔤ᶜ" => G.lieCSubmodule h𝔤
local notation "cellForm " D => RealForm.piLp (fun _ : D ↦ LieSpace.realForm h𝔤) 2

/-- A summand of the operator inverted in Core `def:landau-operators`(iv), compressed
to real fine forms. The current is evaluated at the same field as the operators. -/
def levelG1TermAt (T : ∀ S : Lattices.SeqDom, PairConcrete.Data S N →
    Module.End ℂ (Form1 N (SequenceAverages.N0 S))) (n m j : ℕ) (hj : j ≤ n)
    (V : Config N (P.levelSize n m 0)) :
    Module.End ℝ (LieSpace.L2 h𝔤 (Fin 4 × Site (P.levelSize n m 0))) :=
  let S := P.levelSeq n m j hj
  let d : PairConcrete.Data S N := (P.levelUnitDataAt n m j hj V).pair
  LieSpace.compressForm1L2 h𝔤 ((piF1 h𝔤 d.ΩD ∘ₗ T S d).restrictScalars ℝ)

/-- At zero current both corrections in Supplement `S-eq:g-one-inverse` vanish.
The remaining `Δ_𝖺` is measured in units of the fine spacing. -/
theorem levelG1InverseAt_one (n m j : ℕ) (hj : j ≤ n) :
    P.levelG1InverseAt n m j hj 1 =
      ((P.chainScales n m).spacing 0 ^ 2)⁻¹ • P.levelDeltaAOne n m j := by
  unfold levelG1InverseAt levelUnitDataAt
  rw [Config.cast_one, levelUnitData_one_pair]
  dsimp only
  rw [Data.dA_sub_deltaPi_sub_delta2pi_eq_dA rfl, ← P.compressL2_DeltaA_levelSeq_one n m j hj]
  refine LinearMap.ext fun f ↦ ?_
  let d := pairData (N := N) (P.levelSeq n m j hj) P.r 1 0 1
  let A := DA (P.levelSeq n m j hj) h𝔤 d (LieSpace.valForm1L2 h𝔤 _ f)
  change LieSpace.projForm1L2 h𝔤 _ (piF1 h𝔤 Set.univ A) = LieSpace.projForm1L2 h𝔤 _ A
  rw [piF1_univ_eq_conj]
  exact LieSpace.projForm1L2_piForm1L h𝔤 A

/-- Positivity of the Landau operator ensures invertibility at the base point
of the inverse rule (Supplement `S-eq:g-one-inverse`). -/
theorem isUnit_levelG1InverseAt_one (n m j : ℕ) (hj : j ≤ n) :
    IsUnit (P.levelG1InverseAt n m j hj 1) := by
  rw [levelG1InverseAt_one]
  have ha : IsUnit ((P.chainScales n m).spacing 0 ^ 2)⁻¹ :=
    isUnit_iff_ne_zero.2 (inv_ne_zero (pow_ne_zero 2 ((P.chainScales n m).spacing_pos 0).ne'))
  exact IsUnit.smul ha.unit (P.isUnit_levelDeltaAOne (m := m) (hj.trans n.le_succ))

/-- At fixed step and level the spacing is independent of the torus (Core
`def:sequence`). Every torus of the chain has block size `L` and `k = n+1`. -/
theorem chainScales_spacing_eq (n m m' j : ℕ) :
    (P.chainScales n m).spacing j = (P.chainScales n m').spacing j := by
  rw [Scales.spacing, Scales.spacing, chainScales_L, chainScales_L, chainScales_k, chainScales_k]

/-- The inverse at the base point has continuous periodic symbol `a₀² Δ_𝖺(p)⁻¹`
in the units of the chain (Supplement `S-sec:symbols`). -/
theorem exists_hasFibreSymbol_ringInverse_levelG1InverseAt_one (n j : ℕ) (hj : j ≤ n) :
    ∃ g : EuclideanSpace ℝ (Fin 4) → Module.End ℂ (Fin 4 × (Fin 4 → Fin (L ^ (n + 1))) → 𝔤ᶜ),
      Continuous g ∧ MomentumPeriodic g ∧
      HasFibreSymbol atTop (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _))
        (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _))
        (fun m ↦ (cellForm (Fin 4 × Site (P.levelSize n m 0))).extend
          (Ring.inverse (P.levelG1InverseAt n m j hj 1))) g := by
  have ht := hj.trans n.le_succ
  obtain ⟨g, hc, hp, hpos, hg⟩ := P.exists_hasFibreSymbol_levelDeltaAOne n j ht
  have hi := hg.ringInverse
    (.of_forall fun _ ↦ P.isIntertwiningMap_translation_extend_levelDeltaAOne ht)
    (.of_forall fun m ↦ by
      rw [← RealForm.extendAlgHom_apply]
      exact (P.isUnit_levelDeltaAOne (m := m) ht).map _)
  let c := (P.chainScales n 0).spacing 0 ^ 2
  have hci : Continuous (fun p ↦ Ring.inverse (g p)) :=
    continuousOn_univ.1
      (hc.continuousOn.moduleEnd_ringInverse fun p _ ↦ (hpos p).isUnit)
  refine ⟨fun p ↦ (c : ℂ) • Ring.inverse (g p), hci.const_smul (c : ℂ),
    fun ℓ hℓ p ↦ by simp only [hp ℓ hℓ p], ?_⟩
  filter_upwards [hi.smul (c : ℂ)] with m hm q
  rw [levelG1InverseAt_one, Ring.inverse_smul
    (inv_ne_zero (pow_ne_zero 2 ((P.chainScales n m).spacing_pos 0).ne')), inv_inv,
    P.chainScales_spacing_eq n m 0 0, RealForm.extend_smul, RealForm.extend_ringInverse]
  exact hm q

/-- The inverse in Supplement `S-eq:g-one-inverse` is a difference of three
compressed terms at the varying current `J(V)`. -/
theorem levelG1InverseAt_eq_sub (n m j : ℕ) (hj : j ≤ n) (V : Config N (P.levelSize n m 0)) :
    P.levelG1InverseAt n m j hj V =
      P.levelG1TermAt (fun S ↦ DA S h𝔤) n m j hj V -
      P.levelG1TermAt (fun S ↦ DeltaPi S h𝔤) n m j hj V -
      P.levelG1TermAt (fun S ↦ Delta2pi S h𝔤) n m j hj V := by
  dsimp only [levelG1InverseAt, levelG1TermAt]
  have h {k : ℕ} [NeZero k] (A B : Module.End ℂ (Form1 N k)) :
      LieSpace.compressForm1L2 h𝔤 ((A - B).restrictScalars ℝ) =
        LieSpace.compressForm1L2 h𝔤 (A.restrictScalars ℝ) -
          LieSpace.compressForm1L2 h𝔤 (B.restrictScalars ℝ) := by
    refine LinearMap.ext fun f ↦ ?_
    simp only [LieSpace.compressForm1L2, LinearMap.sub_apply, LinearMap.comp_apply,
      LinearMap.restrictScalars_apply, map_sub]
  simp only [LinearMap.comp_sub]
  erw [h, h]
  rfl

/-- The Landau operator `Δ_𝖺` (Core `def:operators`(ii)–(iv), Supplement
`S-eq:g-one-inverse`). **Sorried.** Form the pinned inverse from the site average
and then `R`. Combine the Hessian, `DRD^*` and the bond constraint. -/
theorem eventually_exists_isBlochVertexFamilyAlong_bareLevelDA
    [ConnectedSpace G.carrier] :
    ∀ᶠ P in regime G L, ∀ n : ℕ, ∀ j : Fin (n + 1), ∃ s : BlochVertexSymbols _ 𝔤ᶜ _ 𝔤ᶜ _ 𝔤ᶜ,
      IsBlochVertexFamilyAlong atTop (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _))
        (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _))
        (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _))
        (fun m ↦ cellForm (Fin 4 × Site (P.levelSize n m 0)))
        (fun m ↦ cellForm (Fin 4 × Site (P.levelSize n m 0)))
        (fun m ↦ RealForm.pi fun _ : Fin 4 × Site (P.levelSize n m 0) ↦ LieSpace.realForm h𝔤)
        (fun m ↦ P.towerFieldRep n m 0) (fun m ↦ P.levelBondRep n m (.id _) 0)
        (fun m ↦ P.levelBondRep n m (.id _) 0)
        (fun m _ ↦ bareMapFamily h𝔤
          (P.levelG1TermAt (fun S ↦ DA S h𝔤) n m j j.is_le)) s := by
  have _ := @exists_isBlochVertexFamilyAlong_bareLevelSiteAverage
  have _ := @exists_isBlochVertexFamilyAlong_bareLevelSiteAverageStar
  have _ := @exists_isBlochVertexFamilyAlong_bareLevelLayerAverage
  sorry

/-- The first current correction (Core `def:landau-operators`(i),
`eq:gauge-defect`, Supplement `S-eq:g-one-inverse`). **Sorried.** Polarise
the gauge defect with `λ = G'RD^*` and contract with the varying current. -/
theorem eventually_exists_isBlochVertexFamilyAlong_bareLevelDeltaPi
    [ConnectedSpace G.carrier] :
    ∀ᶠ P in regime G L, ∀ n : ℕ, ∀ j : Fin (n + 1), ∃ s : BlochVertexSymbols _ 𝔤ᶜ _ 𝔤ᶜ _ 𝔤ᶜ,
      IsBlochVertexFamilyAlong atTop (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _))
        (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _))
        (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _))
        (fun m ↦ cellForm (Fin 4 × Site (P.levelSize n m 0)))
        (fun m ↦ cellForm (Fin 4 × Site (P.levelSize n m 0)))
        (fun m ↦ RealForm.pi fun _ : Fin 4 × Site (P.levelSize n m 0) ↦ LieSpace.realForm h𝔤)
        (fun m ↦ P.towerFieldRep n m 0) (fun m ↦ P.levelBondRep n m (.id _) 0)
        (fun m ↦ P.levelBondRep n m (.id _) 0)
        (fun m _ ↦ bareMapFamily h𝔤
          (P.levelG1TermAt (fun S ↦ DeltaPi S h𝔤) n m j j.is_le)) s := by
  sorry

/-- The second current correction (Core `def:landau-operators`(ii)–(iii),
Supplement `S-eq:g-one-inverse`). **Sorried.** Use the lift `H` of `G_π`, the
quadratic remainder of the average and the projection `1 - Dλ`. -/
theorem eventually_exists_isBlochVertexFamilyAlong_bareLevelDelta2pi
    [ConnectedSpace G.carrier] :
    ∀ᶠ P in regime G L, ∀ n : ℕ, ∀ j : Fin (n + 1), ∃ s : BlochVertexSymbols _ 𝔤ᶜ _ 𝔤ᶜ _ 𝔤ᶜ,
      IsBlochVertexFamilyAlong atTop (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _))
        (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _))
        (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _))
        (fun m ↦ cellForm (Fin 4 × Site (P.levelSize n m 0)))
        (fun m ↦ cellForm (Fin 4 × Site (P.levelSize n m 0)))
        (fun m ↦ RealForm.pi fun _ : Fin 4 × Site (P.levelSize n m 0) ↦ LieSpace.realForm h𝔤)
        (fun m ↦ P.towerFieldRep n m 0) (fun m ↦ P.levelBondRep n m (.id _) 0)
        (fun m ↦ P.levelBondRep n m (.id _) 0)
        (fun m _ ↦ bareMapFamily h𝔤
          (P.levelG1TermAt (fun S ↦ Delta2pi S h𝔤) n m j j.is_le)) s := by
  sorry

/-- The vertices of the operator to invert are the difference of the three
families of Supplement `S-eq:g-one-inverse`, at the same field. -/
theorem eventually_exists_isBlochVertexFamilyAlong_bareLevelG1Inverse
    [ConnectedSpace G.carrier] :
    ∀ᶠ P in regime G L, ∀ n : ℕ, ∀ j : Fin (n + 1), ∃ s : BlochVertexSymbols _ 𝔤ᶜ _ 𝔤ᶜ _ 𝔤ᶜ,
      IsBlochVertexFamilyAlong atTop (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _))
        (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _))
        (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _))
        (fun m ↦ cellForm (Fin 4 × Site (P.levelSize n m 0)))
        (fun m ↦ cellForm (Fin 4 × Site (P.levelSize n m 0)))
        (fun m ↦ RealForm.pi fun _ : Fin 4 × Site (P.levelSize n m 0) ↦ LieSpace.realForm h𝔤)
        (fun m ↦ P.towerFieldRep n m 0) (fun m ↦ P.levelBondRep n m (.id _) 0)
        (fun m ↦ P.levelBondRep n m (.id _) 0)
        (fun m _ ↦ bareMapFamily h𝔤 (P.levelG1InverseAt n m j j.is_le)) s := by
  filter_upwards [eventually_exists_isBlochVertexFamilyAlong_bareLevelDA,
    eventually_exists_isBlochVertexFamilyAlong_bareLevelDeltaPi,
    eventually_exists_isBlochVertexFamilyAlong_bareLevelDelta2pi] with P hA hB hC n j
  obtain ⟨_, ha⟩ := hA n j
  obtain ⟨_, hb⟩ := hB n j
  obtain ⟨_, hc⟩ := hC n j
  unfold bareMapFamily
  simp only [levelG1InverseAt_eq_sub, map_sub]
  exact ⟨_, (ha.sub hb).sub hc⟩

end CoreLean.WilsonLoop.ZeroCouplingSetting
