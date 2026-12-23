import CoreLean.WilsonLoop.Core.BlochVertexFamilyLinear
import CoreLean.WilsonLoop.Core.LevelLayerAverageSymbols
import CoreLean.WilsonLoop.Core.LevelLayerCovariance
import CoreLean.WilsonLoop.Core.LevelSiteAverageSymbols
import CoreLean.WilsonLoop.GaugeGroup.LieCProjForm

/-!
# The three terms `Δ_𝖺`, `Δ'_π`, `Δ^{(2)}_π` of the inverse of the fine Green operator

Core `def:landau-operators`(iv) defines `G_1 = (Δ_𝖺 - Δ'_π - Δ^{(2)}_π)⁻¹`.  On the old sequence of
a level the real compression of the operator inverted is the difference of those of the three terms,
at the varying current `J(V)`, and at the trivial field only `Δ_𝖺` remains.  So its vertices in the
fine field are the differences of those of the three terms.  Supplement `S-eq:g-one-inverse`
regroups the same operator as `h + DRD^* + aQ^*Q + X`, with `X = K - Δ'_π - Δ^{(2)}_π` and `K` the
difference of the hessians `𝐇` and `h`.

## Main definitions

* `ZeroCouplingSetting.HasFineBondBlochFamily`: a family of operators on the bonds of the fine
  lattices is a Bloch vertex family along the chain.
* `ZeroCouplingSetting.levelG1InverseTermAt`: the real compression of a term of `G_1⁻¹` at the pair
  `(V, J(V))`.

## Main statements

* `ZeroCouplingSetting.levelG1InverseAt_eq_sub`: `G_1⁻¹` is the difference of the three terms.
* `ZeroCouplingSetting.levelG1InverseTermAt_dA_one`,
  `ZeroCouplingSetting.levelG1InverseTermAt_deltaPi_one`,
  `ZeroCouplingSetting.levelG1InverseTermAt_delta2pi_one`: the terms at the trivial field, and
  `ZeroCouplingSetting.levelG1InverseAt_one`: there `G_1⁻¹` is the positive Landau operator, in the
  units of the fine lattice.
* `ZeroCouplingSetting.exists_hasFibreSymbol_ringInverse_levelG1InverseAt_one`: the inverse at the
  trivial field has a continuous periodic fibre symbol.
* `ZeroCouplingSetting.eventually_exists_isBlochVertexFamilyAlong_bareLevelDA`,
  `ZeroCouplingSetting.eventually_exists_isBlochVertexFamilyAlong_bareLevelDeltaPi`,
  `ZeroCouplingSetting.eventually_exists_isBlochVertexFamilyAlong_bareLevelDelta2pi`: the vertices
  of the three terms.  **Sorried.**
* `ZeroCouplingSetting.eventually_exists_isBlochVertexFamilyAlong_bareLevelG1Inverse`: the vertices
  of `G_1⁻¹`, from the three.

## References

Core `def:operators`, `def:landau-operators`. Supplement `S-eq:g-one-inverse`,
`S-eq:vertex-symbols`, `S-prop:current-terms`(d).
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

/-- **The families of operators on the fine bonds with Bloch vertices along the chain** (Supplement
`S-sec:symbols`, "Symbols", `S-eq:vertex-symbols`).  The operators `A_m(z)` act on the `𝔤`-valued
`ℓ²` functions on the bonds of the fine lattices of the tori `𝕋_m` of the chain for the step `n + 1`
and depend on the fine field `z`.  The predicate says that for some symbols they are a Bloch vertex
family under the translations of `T^{(n+1)}`, with the bonds read in the charts of its cells. -/
def HasFineBondBlochFamily (n : ℕ) (A : ∀ m, (Fin 4 × Site (P.levelSize n m 0) → LieSpace h𝔤) →
    LieSpace.L2 h𝔤 (Fin 4 × Site (P.levelSize n m 0)) →L[ℝ]
      LieSpace.L2 h𝔤 (Fin 4 × Site (P.levelSize n m 0))) : Prop :=
  ∃ s : BlochVertexSymbols _ 𝔤ᶜ _ 𝔤ᶜ _ 𝔤ᶜ,
    IsBlochVertexFamilyAlong atTop (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _))
      (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _))
      (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _))
      (fun m ↦ cellForm (Fin 4 × Site (P.levelSize n m 0)))
      (fun m ↦ cellForm (Fin 4 × Site (P.levelSize n m 0)))
      (fun m ↦ RealForm.pi fun _ : Fin 4 × Site (P.levelSize n m 0) ↦ LieSpace.realForm h𝔤)
      (fun m ↦ P.towerFieldRep n m 0) (fun m ↦ P.levelBondRep n m (.id _) 0)
      (fun m ↦ P.levelBondRep n m (.id _) 0)
      (fun m _ ↦ A m) s

/-- **A term of the operator `G_1⁻¹ = Δ_𝖺 - Δ'_π - Δ^{(2)}_π`** (Core `def:landau-operators`(iv)):
the real compression to the fine `1`-forms of `T`, at the pair `(V, J(V))` of the block term.  The
current is evaluated at the same field as the operators. -/
def levelG1InverseTermAt (T : ∀ S : Lattices.SeqDom, PairConcrete.Data S N →
    Module.End ℂ (Form1 N (SequenceAverages.N0 S))) (n m j : ℕ) (hj : j ≤ n)
    (V : Config N (P.levelSize n m 0)) :
    Module.End ℝ (LieSpace.L2 h𝔤 (Fin 4 × Site (P.levelSize n m 0))) :=
  let S := P.levelSeq n m j hj
  let d : PairConcrete.Data S N := (P.levelUnitDataAt n m j hj V).pair
  LieSpace.compressForm1L2 h𝔤 ((piF1 h𝔤 d.ΩD ∘ₗ T S d).restrictScalars ℝ)

/-- **`G_1⁻¹ = Δ_𝖺 - Δ'_π - Δ^{(2)}_π`** (Core `def:landau-operators`(iv)) on the real compressions,
at the varying current `J(V)`. -/
theorem levelG1InverseAt_eq_sub (n m j : ℕ) (hj : j ≤ n) (V : Config N (P.levelSize n m 0)) :
    P.levelG1InverseAt n m j hj V =
      P.levelG1InverseTermAt (fun S ↦ DA S h𝔤) n m j hj V -
      P.levelG1InverseTermAt (fun S ↦ DeltaPi S h𝔤) n m j hj V -
      P.levelG1InverseTermAt (fun S ↦ Delta2pi S h𝔤) n m j hj V := by
  simp only [levelG1InverseAt, levelG1InverseTermAt, LinearMap.comp_sub]
  exact (LieSpace.compressForm1L2_restrictScalars_sub h𝔤 _ _).trans
    (congrArg (· - _) (LieSpace.compressForm1L2_restrictScalars_sub h𝔤 _ _))

/-- A term which vanishes at the current `0` vanishes at the trivial field. -/
private theorem levelG1InverseTermAt_one_eq_zero {T : ∀ S : Lattices.SeqDom,
      PairConcrete.Data S N → Module.End ℂ (Form1 N (SequenceAverages.N0 S))}
    (hT : ∀ S (d : PairConcrete.Data S N), d.J = 0 → T S d = 0) (n m j : ℕ) (hj : j ≤ n) :
    P.levelG1InverseTermAt T n m j hj 1 = 0 := by
  unfold levelG1InverseTermAt levelUnitDataAt
  rw [Config.cast_one, levelUnitData_one_pair]
  dsimp only
  rw [hT _ _ rfl, LinearMap.comp_zero]
  exact LinearMap.ext fun _ ↦ map_zero (LieSpace.projForm1L2 h𝔤 _)

/-- **`Δ'_π = 0` at the trivial field**, where the current vanishes (Core
`def:landau-operators`(i)). -/
@[simp]
theorem levelG1InverseTermAt_deltaPi_one (n m j : ℕ) (hj : j ≤ n) :
    P.levelG1InverseTermAt (fun S ↦ DeltaPi S h𝔤) n m j hj 1 = 0 :=
  P.levelG1InverseTermAt_one_eq_zero (fun _ _ ↦ Data.deltaPi_eq_zero) n m j hj

/-- **`Δ^{(2)}_π = 0` at the trivial field**, where the current vanishes (Core
`def:landau-operators`(iii)). -/
@[simp]
theorem levelG1InverseTermAt_delta2pi_one (n m j : ℕ) (hj : j ≤ n) :
    P.levelG1InverseTermAt (fun S ↦ Delta2pi S h𝔤) n m j hj 1 = 0 :=
  P.levelG1InverseTermAt_one_eq_zero (fun _ _ h ↦ by
    rw [Delta2pi, Data.delta2_eq_zero h, LinearMap.zero_comp, LinearMap.comp_zero]) n m j hj

/-- **`Δ_𝖺` at the trivial field** is `a₀⁻²` times the Landau operator `levelDeltaAOne` of the chain
in the units of the levels (Core `def:operators`(iv)). -/
theorem levelG1InverseTermAt_dA_one (n m j : ℕ) (hj : j ≤ n) :
    P.levelG1InverseTermAt (fun S ↦ DA S h𝔤) n m j hj 1 =
      ((P.chainScales n m).spacing 0 ^ 2)⁻¹ • P.levelDeltaAOne n m j := by
  unfold levelG1InverseTermAt levelUnitDataAt
  rw [Config.cast_one, levelUnitData_one_pair, ← P.compressL2_DeltaA_levelSeq_one n m j hj]
  dsimp only
  refine LinearMap.ext fun f ↦ ?_
  let d := pairData (N := N) (P.levelSeq n m j hj) P.r 1 0 1
  let A := DA (P.levelSeq n m j hj) h𝔤 d (LieSpace.valForm1L2 h𝔤 _ f)
  change LieSpace.projForm1L2 h𝔤 _ (piF1 h𝔤 Set.univ A) = LieSpace.projForm1L2 h𝔤 _ A
  rw [piF1_univ_eq_conj]
  exact LieSpace.projForm1L2_piForm1L h𝔤 A

/-- **`G_1⁻¹ = Δ_𝖺` at the trivial field**, in the units of the fine spacing (Core
`def:landau-operators`(iv)): both corrections by the current vanish. -/
theorem levelG1InverseAt_one (n m j : ℕ) (hj : j ≤ n) :
    P.levelG1InverseAt n m j hj 1 =
      ((P.chainScales n m).spacing 0 ^ 2)⁻¹ • P.levelDeltaAOne n m j := by
  rw [levelG1InverseAt_eq_sub, levelG1InverseTermAt_deltaPi_one, levelG1InverseTermAt_delta2pi_one,
    sub_zero, sub_zero, levelG1InverseTermAt_dA_one]

/-- Positivity of the Landau operator ensures invertibility at the base point
of the inverse rule (Core `def:landau-operators`(iv)). -/
theorem isUnit_levelG1InverseAt_one (n m j : ℕ) (hj : j ≤ n) :
    IsUnit (P.levelG1InverseAt n m j hj 1) := by
  rw [levelG1InverseAt_one]
  have ha : IsUnit ((P.chainScales n m).spacing 0 ^ 2)⁻¹ :=
    isUnit_iff_ne_zero.2 (inv_ne_zero (pow_ne_zero 2 ((P.chainScales n m).spacing_pos 0).ne'))
  exact IsUnit.smul ha.unit (P.isUnit_levelDeltaAOne (m := m) (hj.trans n.le_succ))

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

/-- **The vertices of the Landau operator `Δ_𝖺`** (Core `def:operators`(ii)–(iv), Supplement
`S-eq:vertex-symbols`). **Sorried.** Form the pinned inverse from the site average
and then `R`. Combine the Hessian, `DRD^*` and the bond constraint. -/
theorem eventually_exists_isBlochVertexFamilyAlong_bareLevelDA
    [ConnectedSpace G.carrier] :
    ∀ᶠ P in regime G L, ∀ n : ℕ, ∀ j : Fin (n + 1),
      P.HasFineBondBlochFamily n fun m ↦
        bareMapFamily h𝔤 (P.levelG1InverseTermAt (fun S ↦ DA S h𝔤) n m j j.is_le) := by
  have _ := @exists_isBlochVertexFamilyAlong_bareLevelSiteAverage
  have _ := @exists_isBlochVertexFamilyAlong_bareLevelSiteAverageStar
  have _ := @exists_isBlochVertexFamilyAlong_bareLevelLayerAverage
  sorry

/-- **The vertices of the first correction `Δ'_π` by the current** (Core `def:landau-operators`(i),
`eq:gauge-defect`; Supplement `S-prop:current-terms`(d), "Regular factors"). **Sorried.** Polarise
the gauge defect with `λ = G'RD^*` and contract with the varying current. -/
theorem eventually_exists_isBlochVertexFamilyAlong_bareLevelDeltaPi
    [ConnectedSpace G.carrier] :
    ∀ᶠ P in regime G L, ∀ n : ℕ, ∀ j : Fin (n + 1),
      P.HasFineBondBlochFamily n fun m ↦
        bareMapFamily h𝔤 (P.levelG1InverseTermAt (fun S ↦ DeltaPi S h𝔤) n m j j.is_le) := by
  sorry

/-- **The vertices of the second correction `Δ^{(2)}_π` by the current** (Core
`def:landau-operators`(ii)–(iii); Supplement `S-prop:current-terms`(d), "Regular factors").
**Sorried.** Use the lift `H` of `G_π`, the quadratic remainder of the average and the projection
`1 - Dλ`. -/
theorem eventually_exists_isBlochVertexFamilyAlong_bareLevelDelta2pi
    [ConnectedSpace G.carrier] :
    ∀ᶠ P in regime G L, ∀ n : ℕ, ∀ j : Fin (n + 1),
      P.HasFineBondBlochFamily n fun m ↦
        bareMapFamily h𝔤 (P.levelG1InverseTermAt (fun S ↦ Delta2pi S h𝔤) n m j j.is_le) := by
  sorry

/-- **The vertices of `G_1⁻¹ = Δ_𝖺 - Δ'_π - Δ^{(2)}_π`** (Core `def:landau-operators`(iv),
Supplement `S-eq:vertex-symbols`) are the differences of those of the three terms, at the same
field. -/
theorem eventually_exists_isBlochVertexFamilyAlong_bareLevelG1Inverse
    [ConnectedSpace G.carrier] :
    ∀ᶠ P in regime G L, ∀ n : ℕ, ∀ j : Fin (n + 1),
      P.HasFineBondBlochFamily n fun m ↦
        bareMapFamily h𝔤 (P.levelG1InverseAt n m j j.is_le) := by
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
