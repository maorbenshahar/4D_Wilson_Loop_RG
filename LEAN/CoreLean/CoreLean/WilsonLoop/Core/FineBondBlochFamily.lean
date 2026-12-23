module

public import CoreLean.WilsonLoop.Core.BareFamilyCovariance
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

* `ZeroCouplingSetting.isBlochVertexFamilyAlong_bareMapFamily`: the bare family of a map of the
  fine configurations covariant at the gauge fields, of class `C²` at `0`, with a fibre symbol at
  `0` and symbols of its vertices, is a Bloch vertex family.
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
local notation "𝔤ᵣ" => LieSpace.realForm h𝔤
local notation "cellForm " D => RealForm.piLp (fun _ : D ↦ LieSpace.realForm h𝔤) 2

/-! ### The assembly of the Bloch vertex families of the fine configurations -/

/-- **The bare family of a map of the fine configurations is a Bloch vertex family**
(`IsBlochVertexFamilyAlong`; Supplement `S-sec:symbols`, "Cosets", "Symbols"): for a step `n + 1`
and maps `A_m` of the fine configurations of the tori of the chain between the `𝔤`-valued `ℓ²`
functions on sets `Y_m`, `Y'_m` on which the translations of `T^{(n+1)}` act through
representations `ρ`, `σ` complexified to the translations of the complex fields, if `A_m` is
covariant at the gauge fields (`IsGaugeTranslationCovariant`), its bare family `z ↦ A_m(e^{iz})`
is eventually of class `C²` at `0`, the fibres of `A_m(1)` in the charts `c`, `c'` have the symbol
`s.f₀` and its vertices at the Bloch waves of the top lattice (`towerBondChart`) the symbols
`s.g₁`, …, then the bare family is a Bloch vertex family with the symbols `s`: the configurations
`e^{iz}` are gauge fields (`IsGaugeTranslationCovariant.isCovariantNear_bareMapFamily`), and the
translations of the fields complexify (`RealForm.isComplexification_translation`). -/
theorem isBlochVertexFamilyAlong_bareMapFamily {n : ℕ} {D D' : Type*} {Y Y' : ℕ → Type*}
    [∀ m, Fintype (Y m)] [∀ m, Fintype (Y' m)]
    [∀ m, AddAction (Site ((P.chainScales n m).cellNum (n + 1))) (Y m)]
    [∀ m, AddAction (Site ((P.chainScales n m).cellNum (n + 1))) (Y' m)]
    {c : ∀ m, AddAction.FundamentalChart (Site ((P.chainScales n m).cellNum (n + 1))) D (Y m)}
    {c' : ∀ m, AddAction.FundamentalChart (Site ((P.chainScales n m).cellNum (n + 1))) D' (Y' m)}
    {ρ : ∀ m, Representation ℝ (Multiplicative (Site ((P.chainScales n m).cellNum (n + 1))))
      (LieSpace.L2 h𝔤 (Y m))}
    {σ : ∀ m, Representation ℝ (Multiplicative (Site ((P.chainScales n m).cellNum (n + 1))))
      (LieSpace.L2 h𝔤 (Y' m))}
    (hρ : ∀ m, (RealForm.piLp (fun _ : Y m ↦ 𝔤ᵣ) 2).IsComplexification (ρ m)
      (translation ℂ 𝔤ᶜ (Site ((P.chainScales n m).cellNum (n + 1))) (Y m)))
    (hσ : ∀ m, (RealForm.piLp (fun _ : Y' m ↦ 𝔤ᵣ) 2).IsComplexification (σ m)
      (translation ℂ 𝔤ᶜ (Site ((P.chainScales n m).cellNum (n + 1))) (Y' m)))
    {A : ∀ m, Config N (P.levelSize n m 0) → LieSpace.L2 h𝔤 (Y m) →ₗ[ℝ]
      LieSpace.L2 h𝔤 (Y' m)}
    (hA : ∀ m, IsGaugeTranslationCovariant G (P.towerTranslationHom n m 0) (ρ m) (σ m) (A m))
    (hC : ∀ᶠ m in atTop, ContDiffAt ℝ 2 (bareMapFamily h𝔤 (A m)) 0)
    {s : BlochVertexSymbols (Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - 0)))) 𝔤ᶜ D 𝔤ᶜ D' 𝔤ᶜ}
    (h₀ : IsTorusSymbolAlong atTop (fun m ↦ (P.chainScales n m).cellNum (n + 1)) {0}
      (fun m q' _ ↦ blochFibre (c m) (c' m) (planeWave q')
        ((RealForm.piLp (fun _ : Y m ↦ 𝔤ᵣ) 2).extendHom (RealForm.piLp (fun _ : Y' m ↦ 𝔤ᵣ) 2)
          (bareMapFamily h𝔤 (A m) 0 :
            LieSpace.L2 h𝔤 (Y m) →ₗ[ℝ]
              LieSpace.L2 h𝔤 (Y' m))))
      (fun p' _ ↦ s.f₀ p'))
    (h : HasBlochVertexSymbolsAlong atTop c c' (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _))
      (fun m ↦ RealForm.piLp (fun _ : Y m ↦ 𝔤ᵣ) 2) (fun m ↦ RealForm.piLp (fun _ : Y' m ↦ 𝔤ᵣ) 2)
      (fun m ↦ RealForm.pi fun _ : Fin 4 × Site (P.levelSize n m 0) ↦
        𝔤ᵣ)
      (fun m _ ↦ bareMapFamily h𝔤 (A m)) s.g₁ s.g₁' s.g₁₀ s.g₂) :
    IsBlochVertexFamilyAlong atTop c c' (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _))
      (fun m ↦ RealForm.piLp (fun _ : Y m ↦ 𝔤ᵣ) 2) (fun m ↦ RealForm.piLp (fun _ : Y' m ↦ 𝔤ᵣ) 2)
      (fun m ↦ RealForm.pi fun _ : Fin 4 × Site (P.levelSize n m 0) ↦
        𝔤ᵣ)
      (fun m ↦ P.towerFieldRep n m 0) ρ σ
      (fun m _ ↦ bareMapFamily h𝔤 (A m)) s where
  isComplexification_left := hρ
  isComplexification_right := hσ
  isCovariantNear := .of_forall fun m _ ↦ (hA m).isCovariantNear_bareMapFamily _ _
  contDiffAt := hC.mono fun _ h _ ↦ h
  symbol_zero := h₀
  isComplexification_field _ := RealForm.isComplexification_translation _ _ _
  hasBlochVertexSymbols := h

/-! ### The operators on the fine bonds -/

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
