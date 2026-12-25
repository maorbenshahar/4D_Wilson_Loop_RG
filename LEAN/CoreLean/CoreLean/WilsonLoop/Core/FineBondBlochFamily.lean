module

public import CoreLean.WilsonLoop.Core.BlochVertexFamilyGerm
public import CoreLean.WilsonLoop.Core.BlochVertexFamilyLinear
public import CoreLean.WilsonLoop.Core.ExpFieldChart
public import CoreLean.WilsonLoop.Core.FibreSymbolCoercive
public import CoreLean.WilsonLoop.Core.FieldComplexification
public import CoreLean.WilsonLoop.Core.TowerFibres

/-!
# The Bloch vertex families of operators on the fine bonds of the chain

## Main definitions

* `ZeroCouplingSetting.HasFineBondBlochFamily`: a family of operators on the bonds of the fine
  lattices is a Bloch vertex family along the chain, with the bonds read in the charts
  `ZeroCouplingSetting.towerBondChart` of the cells of the top lattice.

## Main statements

* `ZeroCouplingSetting.HasFineBondBlochFamily.congr`, `.sub`, `.inverse`: the rules for germs,
  differences and inverses of `IsBlochVertexFamilyAlong`, without the charts and symbols.

## References

* Supplement `S-sec:symbols`, `S-eq:vertex-symbols`.
-/

@[expose] public section

open Filter Representation
open scoped Topology

noncomputable section

namespace CoreLean.WilsonLoop.ZeroCouplingSetting

open GaugeGroup
open scoped TowerAction LinearMap.ModuleTopology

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

variable {P} {n : ℕ}
  {A B : ∀ m, (Fin 4 × Site (P.levelSize n m 0) → LieSpace G.lieInput_of_compactSpace) →
    LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelSize n m 0)) →L[ℝ]
      LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelSize n m 0))}

namespace HasFineBondBlochFamily

/-- **The predicate depends only on the germs at zero** on the large tori of the chain
(`IsBlochVertexFamilyAlong.congr_of_eventuallyEq`). -/
theorem congr (hA : P.HasFineBondBlochFamily n A) (h : ∀ᶠ m in atTop, A m =ᶠ[𝓝 0] B m) :
    P.HasFineBondBlochFamily n B :=
  let ⟨s, hs⟩ := hA
  ⟨s, hs.congr_of_eventuallyEq
    (.of_forall fun _ _ ↦ (LinearMap.continuous_of_finiteDimensional _).continuousAt)
    (h.mono fun _ hm _ ↦ hm)⟩

/-- **The rule for differences** (`IsBlochVertexFamilyAlong.sub`). -/
theorem sub (hA : P.HasFineBondBlochFamily n A) (hB : P.HasFineBondBlochFamily n B) :
    P.HasFineBondBlochFamily n fun m z ↦ A m z - B m z :=
  let ⟨_, hs⟩ := hA
  let ⟨_, ht⟩ := hB
  ⟨_, hs.sub ht⟩

/-- **The rule for inverses** (`IsBlochVertexFamilyAlong.inverse`): the operators at zero are
invertible and their inverses have a continuous periodic fibre symbol. -/
theorem inverse (hA : P.HasFineBondBlochFamily n A) (hu : ∀ m, (A m 0).IsInvertible)
    {g : EuclideanSpace ℝ (Fin 4) → Module.End ℂ (Fin 4 × (Fin 4 → Fin (L ^ (n + 1))) → 𝔤ᶜ)}
    (hc : Continuous g) (hp : MomentumPeriodic g)
    (hg : HasFibreSymbol atTop (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _))
      (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _))
      (fun m ↦ (cellForm (Fin 4 × Site (P.levelSize n m 0))).extend
        ((A m 0).inverse : _ →ₗ[ℝ] _)) g) :
    P.HasFineBondBlochFamily n fun m z ↦ (A m z).inverse :=
  let ⟨_, hs⟩ := hA
  ⟨_, hs.inverse (.of_forall fun m _ ↦ hu m) (g₀ := g) <| by
    simpa only [RealForm.extendHom_self] using
      hg.isTorusSymbolAlong_of_continuousOn hp {0} hc.continuousOn⟩

end HasFineBondBlochFamily

end CoreLean.WilsonLoop.ZeroCouplingSetting
