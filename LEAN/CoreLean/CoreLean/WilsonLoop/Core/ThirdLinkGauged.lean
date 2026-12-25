module

public import CoreLean.WilsonLoop.Core.MoveGaugeUnique
public import CoreLean.WilsonLoop.Core.ThirdLinkIdentity

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace WilsonLoop

open RetainedGauge PairConcrete

variable {N : ℕ} [NeZero N]

local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

structure CriticalExpansionNumbers.IsMoveSmall (K : CriticalExpansionNumbers) (G : GaugeGroup N)
    [CompactSpace G.carrier] (L : ℕ) : Prop where
  Cpf_nonneg : 0 ≤ K.Cpf
  B₂_nonneg : 0 ≤ K.B₂
  c₄'_le : K.c₄' ≤ DomainSeq.moveGaugeConst G L
  B₂_mul_c₅_le : K.B₂ * K.c₅ ≤ DomainSeq.moveGaugeConst G L

namespace Label

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : OperationParams} {G : GaugeGroup N}
  [CompactSpace G.carrier] {𝔟 : BoundaryParams C G} {hL : 28 ≤ C.L} {ρ : ℓ.RChoice}
  {hρ : ρ.TreatsSmallOld P} {K' : MinimiserConstants G 𝔟.r C.L} {Kd : BackgroundFieldNumbers}
  {K : CriticalExpansionNumbers} {ε₁ α₀ α₁ : ℝ} {V W₀ V₀ : Data G C.toScales}
  {VΛ Vn : GField G (C.cellNum n)} {B₃ B₃' : ℝ}

variable (ℓ) in
def thirdLinkForm (𝔟 : BoundaryParams C G) (V₀ : Data G C.toScales) (U : GField G C.size)
    (r a : ℝ) : Form1 N C.size :=
  ℓ.toDomainSeq.expansionForm 𝔟.hG ℓ.support (Data.averages 𝔟.hr U) U r a
    ((Data.piecewise (fun i hi ↦ C.bondsWithin i hi ℓ.supportPlus) V₀
      (Data.averages 𝔟.hr U)).toLayer ℓ.toDomainSeq)

theorem RChoice.ChainHyp.background_eq_gauge_gaugedMove
    (H : ρ.ChainHyp 𝔟 hL hρ K' Kd K ε₁ α₀ α₁ V W₀ VΛ Vn)
    (H₀ : ThirdLinkHyp hρ 𝔟 hL ε₁ α₀ α₁ V W₀ V₀) (hα₀ : 0 < α₀) (hα₁ : 0 ≤ α₁) (hn : n ≠ 0)
    (hK : K.c₄' ≤ regAvgSmallConst G 𝔟.r C.L) (hKm : K.IsMoveSmall G C.L)
    (h𝔱 : 𝔟.𝔱 = TransportRule.mean C.toScales 𝔟.hr 𝔟.hG)
    {PN : PropagatorNumbers C.L K'.R₂} (hE : HasCriticalExpansion K' 𝔟.hr 𝔟.hG PN K)
    {heM₁ : K'.eM₁ ≤ C.mT + C.k} (W : ℓ.toDomainSeq.Support K'.eM₁ heM₁ K'.R₂)
    (hW : W.sites = ℓ.support)
    (HU : ℓ.toDomainSeq.MinimiserHyp 𝔟.hr ℓ.supportPlus 𝔟.hG 𝔟.a₀v 𝔟.a₁v B₃)
    (HUc : (hρ.chainCutSeq hL 𝔟.M₁ 𝔟.M₁_le 𝔟.eMc_add_two_le).MinimiserUniquenessHyp 𝔟.hr
      ℓ.supportPlus 𝔟.hG 𝔟.a₀v 𝔟.a₁v B₃')
    {U : GField G C.size}
    (hU : SupportField.restrict ℓ.supportPlus U = hρ.chainCutMember 𝔟 hL V W₀)
    {b : Fin 4 × Site C.size} (hb : b ∈ bondsIn ℓ.supportPlus) :
    (ℓ.background 𝔟.toCubeTestParams 𝔟.𝔱 V₀ ⟨b, hb⟩ : GLN) =
      ((ℓ.toDomainSeq.gaugedMove (ℓ.thirdLinkForm 𝔟 V₀ U (2 * α₁) K.a₅) U.toConfig).gauge
        fun x ↦ (ℓ.toDomainSeq.axialRep 𝔟.𝔱 𝔟.hr U x : GLN)) b.1 b.2 := by
  sorry

theorem RChoice.ChainHyp.background_eq_gaugedMove
    (H : ρ.ChainHyp 𝔟 hL hρ K' Kd K ε₁ α₀ α₁ V W₀ VΛ Vn)
    (H₀ : ThirdLinkHyp hρ 𝔟 hL ε₁ α₀ α₁ V W₀ V₀) (hα₀ : 0 < α₀) (hα₁ : 0 ≤ α₁) (hn : n ≠ 0)
    (hK : K.c₄' ≤ regAvgSmallConst G 𝔟.r C.L) (hKm : K.IsMoveSmall G C.L)
    (h𝔱 : 𝔟.𝔱 = TransportRule.mean C.toScales 𝔟.hr 𝔟.hG)
    {PN : PropagatorNumbers C.L K'.R₂} (hE : HasCriticalExpansion K' 𝔟.hr 𝔟.hG PN K)
    {heM₁ : K'.eM₁ ≤ C.mT + C.k} (W : ℓ.toDomainSeq.Support K'.eM₁ heM₁ K'.R₂)
    (hW : W.sites = ℓ.support)
    (HU : ℓ.toDomainSeq.MinimiserHyp 𝔟.hr ℓ.supportPlus 𝔟.hG 𝔟.a₀v 𝔟.a₁v B₃)
    (HUc : (hρ.chainCutSeq hL 𝔟.M₁ 𝔟.M₁_le 𝔟.eMc_add_two_le).MinimiserUniquenessHyp 𝔟.hr
      ℓ.supportPlus 𝔟.hG 𝔟.a₀v 𝔟.a₁v B₃')
    {b : Fin 4 × Site C.size} (hb : b ∈ bondsIn ℓ.supportPlus)
    (hb₀ : b.2 ∈ ℓ.chainNbhd P ρ.treated 1 ∨ b.2 ∉ ℓ.chainNbhd P ρ.treated 3)
    (hb₁ : b.2 + unit _ b.1 ∈ ℓ.chainNbhd P ρ.treated 1 ∨
      b.2 + unit _ b.1 ∉ ℓ.chainNbhd P ρ.treated 3) :
    (ℓ.background 𝔟.toCubeTestParams 𝔟.𝔱 V₀ ⟨b, hb⟩ : GLN) =
      ℓ.toDomainSeq.gaugedMove
        (ℓ.thirdLinkForm 𝔟 V₀ (hρ.chainCutField 𝔟 hL V W₀) (2 * α₁) K.a₅)
        (hρ.chainCutField 𝔟 hL V W₀).toConfig b.1 b.2 := by
  sorry
#check @RChoice.ChainHyp.background_eq_gauge_gaugedMove
#check @RChoice.ChainHyp.background_eq_gaugedMove
end Label
end WilsonLoop
end CoreLean
