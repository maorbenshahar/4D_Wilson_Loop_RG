module

public import CoreLean.WilsonLoop.Core.ChainEntry
public import CoreLean.WilsonLoop.Core.PlainChainPair

/-!
# Local excesses for the plain pair

## Main statements

* `IsChainEntry.restrict` restricts the entry while changing the continuation
  of the reference field.
* `Label.AreSmallOld.plain_pair_of_chain` applies the excess and entry estimates
  to the plain arguments on a reading domain disjoint from the treated region.

## Implementation notes

The third setting uses the restriction of the base extended by one. Its field
domain contains the outgoing bonds and all the shortest paths in the unit test.

## References

Core `prop:chain-excess`, `eq:chain-entry`, `lem:chain-far` (last paragraph).
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks CubeGrid LatticeKappa LatticePaths Transports

variable {N : ℕ} {G : GaugeGroup N}

/-- Restrict `eq:chain-entry` to any reading set and replace the background by
one agreeing on the field domain. Only the first site of each Hölder test
must be in the reading set, as in Core `lem:chain-far`. -/
theorem IsChainEntry.restrict {S : Scales} {e e' R R' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT}
    {𝔖 : LocalisedSetting he R he' R'} {hG : G.LieInput} {β : ℝ}
    {U V W : Config N S.size} {B : Form1 N S.size} {q : Site S.size → ℝ}
    {X : Finset (Site S.size)} (h : IsChainEntry 𝔖.D hG U W B 𝔖.Y β q)
    (hX : X ⊆ 𝔖.Y) (hu : EqOnBondsIn 𝔖.X U V) :
    IsChainEntry 𝔖.D hG V W B X β q := by
  have h₀ := hu.mono (hX.trans 𝔖.Y_subset_X)
  have hf := (h.1.restrict hX).congr h₀
  have hp (b) (hb : b ∈ innerBondsIn X) :
      (SecondEntryForms.ofMove (S.spacing 0 : ℂ) hG V W B).p b.1 b.2 =
      (SecondEntryForms.ofMove (S.spacing 0 : ℂ) hG U W B).p b.1 b.2 := by
    simp only [SecondEntryForms.ofMove_p, Pi.sub_apply, Ds2_congr _ h₀ _ hb]
  refine ⟨{ K_mem := hf.K_mem
            K_antisymm := hf.K_antisymm
            ψ_mem := hf.ψ_mem
            p_mem := fun b hb ↦ (hp b hb).symm ▸ hf.p_mem b hb
            eq := fun b hb ↦ by rw [hp b hb]; exact hf.eq b hb }, ?_⟩
  intro x hx
  obtain ⟨hs, hk, hi⟩ := h.2 x (hX hx)
  refine ⟨fun μ hb ↦ ?_, hk, ?_⟩
  · exact (Ds2_congr _ h₀ _ hb) ▸ hs μ (innerBondsIn_mono hX hb)
  intro z hz γ hγ
  have mem {y} (hy : d1 x y + d1 y z = d1 x z) : y ∈ 𝔖.X :=
    𝔖.mem_X_of_d1_le (hX hx) (by omega)
  rw [← Config.hol_congr hu (γ := γ) fun b hb ↦
    ⟨mem (between_of_shortest hγ b hb).1, mem (between_of_shortest hγ b hb).2⟩]
  exact hi z hz γ hγ

/-- One choice of the constant dominating both `eq:chain-excess` and the
size of the forms in `eq:chain-entry`, Core `lem:chain-far`. -/
def plainExcessConst (N L : ℕ) (δ Cfl Cl Cβ : ℝ) : ℝ :=
  max (chainExcessConst L δ Cfl Cl) (5125 * N * thirdFieldConst L δ Cfl Cl Cβ)

namespace Label.AreSmallOld

variable [NeZero N] [CompactSpace G.carrier] {C : CubeSystem} {n : ℕ} {ℓ : Label C n}
  {O : ROperationParams} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)}
  {h𝒳 : ℓ.AreSmallOld O.toOperationParams 𝒳} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G}
  {ν : FlowNumbers} {Y₁ Y₂ Y₃ : Finset (C.pi n ℓ.ord_le).Idx} {Z : ℓ.ChainCentre G}
  {Λ₁ Λ₂ Λ₃ : LinkObjects N C.toScales G} {r : ℝ} {hr : G.IsLogRadius r}
  {ϑcol ϑf ϑ Cl Cfl cg t ϑ₆ : ℝ} {Cβ : ℝ → ℝ} {X : Finset (Site C.size)}

local notation "𝔖₁" =>
  thirdSetting h𝒳 (StageNumbers.toBoundaryParams 𝔫) hL (CubeGrid.unionSites (C.pi n ℓ.ord_le) Y₁)
local notation "𝔖₂" =>
  secondSetting h𝒳 (StageNumbers.toBoundaryParams 𝔫) hL (CubeGrid.unionSites (C.pi n ℓ.ord_le) Y₂)
local notation "𝔖₃" =>
  firstSetting h𝒳 (StageNumbers.toBoundaryParams 𝔫) hL (CubeGrid.unionSites (C.pi n ℓ.ord_le) Y₃)
local notation "𝒟" => chainNewSeq h𝒳 hL
local notation "𝔑" => chainSource h𝒳 hL 𝔫 ν Y₁ Y₂ Y₃ Z (LinkObjects.cutoff Λ₁)
  (LinkObjects.cutoff Λ₂) (LinkObjects.cutoff Λ₃) (LinkObjects.argument Λ₁)
  (LinkObjects.argument Λ₂) (LinkObjects.argument Λ₃)
local notation "𝔫₁" => nearChainSource h𝒳 hL 𝔫 ν Y₁ Y₂ Y₃ Z (LinkObjects.cutoff Λ₁)
  (LinkObjects.cutoff Λ₂) (LinkObjects.cutoff Λ₃) (LinkObjects.argument Λ₁)
  (LinkObjects.argument Λ₂) (LinkObjects.argument Λ₃)
local notation "η" => C.spacing 0
local notation "δ" => movedForm η Λ₁.field (-Λ₃.argument.fluctuation)
local notation "W" => expMul (η : ℂ) Λ₁.field Λ₁.argument.config
local notation "K" => plainExcessConst N C.L ν.rate Cfl Cl (Cβ ν.βd)
local notation "q" => thirdFieldConst C.L ν.rate Cfl Cl (Cβ ν.βd)

/-- **The local excesses** for the last paragraph of `lem:chain-far`, on any
subset of the third domain outside the treated region. These bounds from
`prop:chain-excess` apply before specialising to plain arguments. -/
theorem chain_excess_on_reading_set {hG : G.LieInput}
    (H : h𝒳.IsBasedLinkChain hL 𝔫 hr hG ν ϑcol ϑf ϑ Cl Cfl cg Cβ Y₁ Y₂ Y₃ Z Λ₁ Λ₂ Λ₃ t)
    (hGc : G.carrier ≤ G.complexified) (hCβ : 0 ≤ Cβ ν.βd) (hβ₀ : 0 < ν.βd)
    (hβ₁ : ν.βd ≤ 1) (hlog₂ : (𝔖₂).IsLogMove Λ₂.cutoff Λ₂.argument Λ₂.move)
    (hlog₁ : (𝔖₁).IsLogMove Λ₁.cutoff Λ₁.argument Λ₁.move)
    (h𝔑 : ∀ y ∈ (C.pi n ℓ.ord_le).unionSites Y₃, 𝔑 y ≤ ϑ₆)
    (hϑ₆ : 5 * thirdLinkConst C.L ν.rate Cfl Cl (Cβ ν.βd) * ϑ₆ ≤ 1)
    (hsmall : 512 * (C.L : ℝ) ^ 2 * Real.sqrt N *
      (t + Λ₃.baseConst + q * ϑ₆) ≤ 1)
    (hex : 10240 * Real.sqrt N * ((C.L : ℝ) ^ 2 * t + Λ₁.baseConst +
      chainExcessConst C.L ν.rate Cfl Cl * ϑ₆) ≤ 1)
    (hXY : X ⊆ (C.pi n ℓ.ord_le).unionSites Y₁) (hX : Disjoint X (ℓ.treatedRegion 𝒳)) :
    EqOnBondsIn X W (expMul (η : ℂ) δ Λ₃.argument.before) ∧
    IsChainEntry ℓ.toDomainSeq hG Z.base.toConfig Λ₁.argument.config Λ₁.field X ν.βd
      (fun x ↦ q * 𝔫₁ x) ∧
    (∀ x ∈ X, unitNorm Z.base.toConfig δ ((𝒟).spacingAt x) x ≤ K * 𝔫₁ x) ∧
    (∀ x ∈ X, ∀ μ κ, μ ≠ κ → plaqCorners x μ κ ⊆ X →
      hs ((plaq W μ κ x : Matrix (Fin N) (Fin N) ℂ) - (plaq Λ₃.argument.before μ κ x :
        Matrix (Fin N) (Fin N) ℂ)) ≤ K * 𝔫₁ x * (η / (𝒟).spacingAt x) ^ 2) ∧
    ∀ x ∈ X, 5125 * N * (q * 𝔫₁ x) ≤ K * 𝔫₁ x := by
  have hY : X ⊆ (𝔖₁).Y := by
    intro x hx
    refine mem_sdiff.2 ⟨hXY hx, fun h ↦ disjoint_left.mp hX hx ?_⟩
    exact h𝒳.treatedBoxRegion_subset_treatedRegion
      (h𝒳.chainReducedRegion_subset_treatedBoxRegion
        (h𝒳.chainNbhd_three_subset_chainReducedRegion (ℓ.chainNbhd_mono (by decide) h)))
  have hu := SupportField.eqOnBondsIn_toConfig_extend_restrict (𝔖₁).X Z.base 1
  have hE {x} (hx : x ∈ (𝔖₁).Y) := chain_excess H h𝔑 hex hx
  have he := chain_entry hGc H hCβ hβ₀ hβ₁ hlog₂ hlog₁ h𝔑 hϑ₆ hsmall
  have hn (x) : 0 ≤ 𝔫₁ x := RetainedSmallField.supOn_nonneg fun _ ↦ chainSource_nonneg _
  have hle (x) : chainExcessConst C.L ν.rate Cfl Cl * 𝔫₁ x ≤ K * 𝔫₁ x :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) (hn x)
  have ha (x) (hx : x ∈ X) : (𝒟).spacingAt x = (𝔖₁).D.spacingAt x :=
    congrArg C.spacing (DomainSeq.sc_eq_of_mem_Ω_iff
      (h𝒳.mem_chainNewSeq_Ω_iff_of_notMem_treatedRegion (disjoint_left.mp hX hx)))
  refine ⟨fun b hb ↦ (hE (hY (mem_bondsIn.1 hb).1)).1 b.1,
    IsChainEntry.restrict (𝔖 := 𝔖₁) he hY hu, ?_, ?_, ?_⟩
  · intro x hx
    rw [ha x hx, ← unitNorm_congr hu ((𝔖₁).Y_subset_X (hY hx)) ((𝔖₁).add_unit_mem_X (hY hx))]
    exact (hE (hY hx)).2.1.trans (hle x)
  · intro x hx μ κ hμ hp
    rw [ha x hx]
    exact (hs_le_opNorm (NeZero.pos N) _).trans (((hE (hY hx)).2.2 x μ κ hμ
      (hp.trans hY) (mem_plaqCorners_self ..)).trans
        (mul_le_mul_of_nonneg_right (hle x) (sq_nonneg _)))
  · intro x _
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (hn x)

variable {P : PairSpaceParams N C G} {ρ : EvaluationRadii} {j : ℕ}
  {Y : Finset (Site C.size)} {Ω : ℕ → Finset (Site C.size)} {A : Form1 N C.size}
  {F : SecondEntryForms N C.size} {Cα d σ : ℝ}

local notation "V" => Λ₃.argument.before
local notation "U" => Z.base.toConfig
local notation "𝕁" => current (η : ℂ) P.setting.hG
local notation "U₃" => SupportField.restrict (LocalisedSetting.X 𝔖₃) (ChainCentre.base Z)

/-- **Explicit conditions for the plain frame**, Core `lem:chain-far`. We use the
three plain link arguments, the layer profile of the move and the hypotheses
of `prop:chain-excess`. The conditions on the original pair, the box gauges,
Lie membership and the two smallness tests are as in `plain_pair`. The weight
in the uniform layer representation is indexed by the reading layer. -/
theorem plain_pair_of_chain
    (H : h𝒳.IsBasedLinkChain hL 𝔫 hr P.setting.hG ν ϑcol ϑf ϑ Cl Cfl cg Cβ
      Y₁ Y₂ Y₃ Z Λ₁ Λ₂ Λ₃ t)
    (h₁ : Λ₁.argument.IsPlain) (h₂ : Λ₂.argument.IsPlain) (h₃ : Λ₃.argument.IsPlain)
    (hGc : G.carrier ≤ G.complexified) (hCβ : 0 ≤ Cβ ν.βd) (hb : ν.βd = P.βd)
    (hlog₂ : (𝔖₂).IsLogMove Λ₂.cutoff Λ₂.argument Λ₂.move)
    (hlog₁ : (𝔖₁).IsLogMove Λ₁.cutoff Λ₁.argument Λ₁.move)
    (h𝔑 : ∀ y ∈ (C.pi n ℓ.ord_le).unionSites Y₃, 𝔑 y ≤ ϑ₆)
    (hϑ₆ : 5 * thirdLinkConst C.L ν.rate Cfl Cl (Cβ ν.βd) * ϑ₆ ≤ 1)
    (hsmall : 512 * (C.L : ℝ) ^ 2 * Real.sqrt N * (t + Λ₃.baseConst + q * ϑ₆) ≤ 1)
    (hex : 10240 * Real.sqrt N * ((C.L : ℝ) ^ 2 * t + Λ₁.baseConst +
      chainExcessConst C.L ν.rate Cfl Cl * ϑ₆) ≤ 1)
    (hlog : Real.log 4 ≤ ν.rate / 2 * (27 * C.L ^ C.eM : ℕ))
    (hmono : ∀ i k, i ≤ k → k ≤ n → ρ.ρ₀ i ≤ ρ.ρ₀ k)
    (hσ : 0 ≤ σ) (hroom : 96 * (C.L : ℝ) ^ 4 * σ ≤ ρ.excessRoom P.β K d Cα)
    (hmove : ∀ z ∈ (𝔖₃).plusSites,
      unitNorm ((U₃).extend 1).toConfig Λ₃.argument.fluctuation ((𝒟).spacingAt z) z ≤
        σ * 2⁻¹ ^ (n - (𝒟).toDomSeq.sc z) * ρ.ρ₀ ((𝒟).toDomSeq.sc z))
    (hY₁ : X ⊆ (C.pi n ℓ.ord_le).unionSites Y₁)
    (hj : j ≤ n) (hβ : P.β ≤ 1 / 4) (hα : 1 ≤ Cα)
    (hg₀ : RadiusGrowth ρ.ρ₀) (hg₁ : RadiusGrowth ρ.ρ₁)
    (hρ : ∀ m ≤ n, ρ.ρ₀ m ≤ Cα * ρ.ρ₁ m)
    (hXY : X ⊆ Y) (hX : Disjoint X (ℓ.treatedRegion 𝒳))
    (hΩ : ∀ i ≤ j, Ω i ⊆ ℓ.toDomainSeq.Ω i) (h₀ : X ⊆ Ω 0)
    (hbox : HasLayerGauges C G P.Br Ω j X (ρ.scaledBounds P.β j).box U)
    (hpu : HasLayerPlaquettes C (𝒟).Ω n Y (ρ.scaledBounds P.β n) U)
    (hpv : HasLayerPlaquettes C (𝒟).Ω n Y (ρ.scaledBounds P.β n) V)
    (hV : EqOnBondsIn X V (expMul (η : ℂ) A U))
    (hJ : ∀ b ∈ bondsIn X, 𝕁 W b.1 b.2 ∈ G.lieC)
    (hmem : ∀ b ∈ bondsIn X, A b.1 b.2 ∈ G.lieC ∧ δ b.1 b.2 ∈ G.lieC)
    (hA : ∀ m ≤ n, IsFieldOfSizeOn C.toScales U Y (layerOf (𝒟).Ω n Y m)
      m ((ρ.scaledBounds P.β n).form m) A)
    (hF : ∀ m ≤ n, F.IsOfSizeOn U Y (layerOf (𝒟).Ω n Y m)
      m P.βd ((ρ.scaledBounds P.β n).size m))
    (hf : F.IsFormOf G (η : ℂ) U X fun b ↦ 𝕁 Λ₁.argument.config b.1.1 b.1.2)
    (ht : ∀ i ≤ j, ∀ x ∈ layerOf Ω j X i,
      unitNorm U A (C.spacing i) x ≤ 1 / 512 ∧ unitNorm U δ (C.spacing i) x ≤ 1 / 32) :
    IsLayerPairRep C G P.βd P.Br Ω j
      (LayerBounds.explicit ρ.ρ₀ ρ.ρ₁ ρ.CJ
        (fun i ↦ ρ.plainFactor P.β n j i (2⁻¹ ^ (n - i))) ρ.θ)
      (PairOn.ofConfig X W (𝕁 W)) (SupportField.restrict X Z.base) (movedForm η δ A)
      (F + SecondEntryForms.ofMove (η : ℂ) P.setting.hG U Λ₁.argument.config Λ₁.field) := by
  obtain ⟨hw, hentry, hδ, hp, hq⟩ := chain_excess_on_reading_set H hGc hCβ
    (hb.symm ▸ P.βd_pos) (hb.symm ▸ P.βd_lt_one.le) hlog₂ hlog₁ h𝔑 hϑ₆ hsmall hex hY₁ hX
  have hn (x) : 0 ≤ 𝔫₁ x := RetainedSmallField.supOn_nonneg fun _ ↦ chainSource_nonneg _
  refine plain_pair (h𝒳 := h𝒳) (hL := hL) (P := P) (d := d) hj hβ hα hg₀ hg₁ hρ
    hXY hX hΩ h₀ hbox hpu hpv hV hw hJ hmem hA hF hf (fun _ _ ↦ rfl)
    ?_ ht hδ hp hq (fun x _ ↦ hn x) ?_
  · exact hb ▸ hentry
  · intro x hx
    have he := plain_excess_le (h𝒳 := h𝒳) (hL := hL) (𝔫 := 𝔫) (Z := Z)
      (Y₁ := Y₁) (Y₂ := Y₂) (Y₃ := Y₃) (χ₁ := Λ₁.cutoff) (χ₂ := Λ₂.cutoff) (χ₃ := Λ₃.cutoff)
      h₁ h₂ h₃ H.rate_nonneg hlog (fun m ↦ (ρ.ρ₀_pos m).le) hmono hg₀ hσ hroom hmove
      (disjoint_left.mp hX hx)
    exact (le_mul_of_one_le_left (hn x) (by norm_num : (1 : ℝ) ≤ 3)).trans he

end Label.AreSmallOld

end CoreLean.WilsonLoop
