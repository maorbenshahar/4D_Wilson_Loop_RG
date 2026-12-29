module

public import CoreLean.WilsonLoop.Core.ChainBaseRunsRadii
public import CoreLean.WilsonLoop.Core.ThirdExistsApplySmall
public import CoreLean.WilsonLoop.Core.ThirdExistsRunsTerm

/-!
# The third configuration exists at the evaluation pairs

`lem:third-exists` (Core, `Continuum Limit Drafts/BALABAN_CORE.tex`) holds at the new background of
a term over every base for the chain (`Label.AreSmallOld.HasThirdOverBases`), for pairs with small
bounds.  Here it is read at the evaluation pairs of `def:evaluation-pairs`, whose radii are bounded
by those of the parameter system, over one given base.

## Main definitions

* `Label.AreSmallOld.HasThirdAtEvaluationPairs`: the lemma at the evaluation pairs over a base.

## Main statements

* `Label.AreSmallOld.HasThirdOverBases.hasThirdAtEvaluationPairs`: it follows from the lemma over
  all bases.
* `Label.AreSmallOld.BoundaryProfile.unitNorm_le_of_isWilsonMoveSmall`: at these pairs the condition
  `eq:boundary-field-condition` gives the condition on `𝐇'₁` in `eq:third-exists`.

## References

* Core, `lem:third-exists`, `eq:third-exists`, `def:evaluation-pairs`, `def:chain-base`,
  `prop:membership-moves`, `eq:boundary-field-condition`.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} {L : ℕ}
  {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams}

/-- **`lem:third-exists` at the evaluation pairs over a base** (Core), for a centre `Z` of the chain
at the reference field `U₀`, the fields `f` of the term in the components, and given functions of
`prop:second-configuration`, as in `Label.AreSmallOld.HasThirdOverBases`.  The base is `U₀` and
`W₀(b) = e^{ia₀𝐒₀(b)}U₀`, `b ∈ s`, with the constant `τ₀`.

There are families `g₃` and `g₂` of transformations of `W₀(b)` for the first two links, as in
`def:chain-base`(iii), such that the conclusion of the lemma (`Label.AreSmallOld.HasThirdAtPair`)
holds over every `W₀(b)` at every pair on `Y ⊇ Y₁` over the restriction of `U₀` which has the
explicit conditions of the evaluation pairs of the scale `n`, with radii `ρ_{0,m} ≤ α_{0,m}` and
`ρ_{1,m} ≤ α_{1,m}` for `m ≤ n`. -/
def Label.AreSmallOld.HasThirdAtEvaluationPairs {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)}
    (h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳) (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G)
    (R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)) (hr : G.IsLogRadius r)
    (K : MinimiserConstants G r L) (Kd : BackgroundFieldNumbers) (ν : FlowNumbers)
    (𝒬 : ThirdExistsNumbers) (c₉ B₈ ε εs t tΛ : ℝ) (Y₁ : Finset (Site C.size))
    (Y₂ Y₃ : Finset (C.pi n ℓ.ord_le).Idx)
    (𝒵 : ℓ.BodyCentre P.toOperationParams G 𝔫.cubeTest.hG)
    (f : Finset (C.pi n ℓ.ord_le).Idx → ComponentFields C n P.toOperationParams G)
    (Zr : MinimiserCentre G C.toScales) (Z : ℓ.ChainCentre G) (U₀ : GField G C.size)
    (M₃ M₂ : LinkMaps N C.toScales G) (v : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ)
    (A₀ : Form1 N C.size) (θ : Site C.size → ℝ) (α₀ α₁ : ℕ → ℝ) {𝔼 : Type}
    [NormedAddCommGroup 𝔼] [NormedSpace ℂ 𝔼] (s sℝ : Set 𝔼) (S₀ : 𝔼 → Form1 N C.size) (τ₀ : ℝ) :
    Prop :=
  ∃ g₃ g₂ : 𝔼 → Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ,
    (h𝒳.firstSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y₃)).IsBaseGauge
      𝔫.cubeTest.hG ν s sℝ U₀ S₀ τ₀ Zr g₃ ∧
    (h𝒳.secondSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y₂)).IsBaseGauge
      𝔫.cubeTest.hG ν s sℝ U₀ S₀ τ₀ Zr g₂ ∧
  ∀ {Y : Finset (Site C.size)}, Y₁ ⊆ Y → ∀ {U : SupportField G Y},
    SupportField.restrict Y U₀ = U →
  ∀ {Ps : PairSpaceParams N C G} {Rρ : EvaluationRadii} {κ : ConstructionKind} {q : PairOn N Y}
    {𝔄₀ : Form1 N C.size}, HasScaledConditions Ps (h𝒳.chainNewSeq hL).Ω Rρ κ n q U 𝔄₀ →
    (∀ m ≤ n, Rρ.ρ₀ m ≤ α₀ m) → (∀ m ≤ n, Rρ.ρ₁ m ≤ α₁ m) →
  ∀ {b : 𝔼}, b ∈ s → h𝒳.HasThirdAtPair hL 𝔫 R hr K Kd ν 𝒬 c₉ B₈ ε εs t tΛ Y₁ Y₂ Y₃ 𝒵 f Zr Z U₀ M₃
    M₂ v A₀ θ (S₀ b) (g₃ b) (g₂ b) τ₀ q

namespace Label.AreSmallOld

variable {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳}
  {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G} {R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)}
  {hr : G.IsLogRadius r} {K : MinimiserConstants G r L} {Kd : BackgroundFieldNumbers}
  {ν : FlowNumbers} {𝒬 : ThirdExistsNumbers} {c₉ B₈ ε εs t tΛ : ℝ} {Y₁ Y₄ : Finset (Site C.size)}
  {Y₂ Y₃ : Finset (C.pi n ℓ.ord_le).Idx} {𝒵 : ℓ.BodyCentre P.toOperationParams G 𝔫.cubeTest.hG}
  {f : Finset (C.pi n ℓ.ord_le).Idx → ComponentFields C n P.toOperationParams G}
  {Zr : MinimiserCentre G C.toScales} {Z : ℓ.ChainCentre G} {U₀ : GField G C.size}
  {M₃ M₂ : LinkMaps N C.toScales G} {v : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
  {A₀ : Form1 N C.size} {θ : Site C.size → ℝ}

/-- **`lem:third-exists` at the evaluation pairs** (Core), from the lemma over all bases: let the
numbers `α_{0,n}`, `α_{1,n}` and `r_⋄` be small (`IsWilsonMoveSmall`), let them bound those of the
lower orders, and let `U₀` and `e^{ia₀𝐒₀(b)}U₀`, `b ∈ s`, be a base for the chain with a constant
`0 ≤ τ₀ ≤ ϑ₇` and a real parameter. -/
theorem HasThirdOverBases.hasThirdAtEvaluationPairs
    (h : h𝒳.HasThirdOverBases hL 𝔫 R hr K Kd ν 𝒬 c₉ B₈ ε εs t tΛ Y₁ Y₄ Y₂ Y₃ 𝒵 f Zr Z U₀ M₃ M₂ v A₀
      θ) {α₀ α₁ : ℕ → ℝ} {rc : ℝ}
    (hsm : IsWilsonMoveSmall C n P.toOperationParams 𝒬.boxSmall 𝒬.small 𝒬.moveConst 𝒬.boxMove
      𝒬.pairConst ε rc (α₀ n) (α₁ n)) (hα : ∀ m ≤ n, α₀ m ≤ α₀ n ∧ α₁ m ≤ α₁ n)
    {𝔼 : Type} [NormedAddCommGroup 𝔼] [NormedSpace ℂ 𝔼] {X₁ : Finset (C.pi n ℓ.ord_le).Idx}
    {s sℝ : Set 𝔼} {S₀ : 𝔼 → Form1 N C.size} {KΛ τ₀ : ℝ}
    (hb : h𝒳.IsChainBase 𝔫.toBoundaryParams hL ν X₁ Y₂ Y₃ Y₄ s sℝ U₀ S₀ KΛ t τ₀) (hτ₀ : 0 ≤ τ₀)
    (hτ₀' : τ₀ ≤ 𝒬.small) (hs : (s ∩ sℝ).Nonempty) :
    h𝒳.HasThirdAtEvaluationPairs hL 𝔫 R hr K Kd ν 𝒬 c₉ B₈ ε εs t tΛ Y₁ Y₂ Y₃ 𝒵 f Zr Z U₀ M₃ M₂ v A₀
      θ α₀ α₁ s sℝ S₀ τ₀ := by
  obtain ⟨g₃, g₂, hg₃, hg₂, H⟩ := h hsm hb hτ₀ hτ₀' hs
  refine ⟨g₃, g₂, hg₃, hg₂, fun {Y} hY {U} hU {Ps Rρ κ q 𝔄₀} hq hρ₀ hρ₁ {b} hbs ↦ ?_⟩
  obtain ⟨A', F, hrep, hp, hf⟩ := hq.exists_isLayerPairRep_le
    (fun m hm ↦ (hρ₀ m hm).trans (hα m hm).1) fun m hm ↦ (hρ₁ m hm).trans (hα m hm).2
  exact H hY hU hrep hp hf hbs

omit [NeZero N] [CompactSpace G.carrier] in
/-- **The condition on `𝐇'₁` in `eq:third-exists` at an evaluation pair** (Core, the proof of
`prop:membership-moves`): if `𝐇'₁ = Ad_{k₂}⁻¹𝐇₁`, here `H`, satisfies `eq:boundary-field-condition`
for the radii `ρ_{0,m}`, with `ρ_{0,n} ≤ α` and small numbers (`IsWilsonMoveSmall`), then
`N(𝐇'₁; x) ≤ c` at the sites within `6M_c a_n` of the complement of `Y₁`. -/
theorem BoundaryProfile.unitNorm_le_of_isWilsonMoveSmall {X₁ : Finset (C.pi n ℓ.ord_le).Idx}
    {U : Config N C.size} {χ : Site C.size → ℝ} {ρ₀ : ℕ → ℝ} {ν₁ : ℝ} {H : Form1 N C.size}
    (h : h𝒳.BoundaryProfile hL 𝔫 ν ρ₀ ν₁ X₁
      (h𝒳.thirdSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites X₁)) U χ H)
    (hp : HasMoveProfile C n ν.rate ρ₀) (hν : ν₁ ≤ 6) {c₁₀ c Kc C₂₄ Cτ rc α τ : ℝ}
    (hsm : IsWilsonMoveSmall C n P.toOperationParams c₁₀ c Kc C₂₄ Cτ ε rc α τ) (hC₂₄ : 1 ≤ C₂₄)
    (hρ₀ : ρ₀ n ≤ α) {x : Site C.size}
    (hx : x ∈ ℓ.boundaryStrip 𝔫.toBoundaryParams ((C.pi n ℓ.ord_le).unionSites X₁)) :
    unitNorm U H (ℓ.toDomainSeq.spacingAt x) x ≤ c := by
  have hL₁ : (1 : ℝ) ≤ (C.L : ℝ) ^ 2 := one_le_pow₀ (Nat.one_le_cast.2 C.L_pos)
  have hM : (1 : ℝ) ≤ (C.M : ℝ) ^ 7 :=
    one_le_pow₀ (Nat.one_le_cast.2 (Nat.pow_pos C.L_pos : 0 < C.L ^ C.eM))
  have hα := hsm.plaq_nonneg
  have hαε : α ≤ ε := by nlinarith [hsm.plaq_le]
  exact (h.unitNorm_le_of_mem_boundaryStrip hp hν hx).trans (hρ₀.trans (hαε.trans
    ((le_mul_of_one_le_left (hα.trans hαε) (one_le_mul_of_one_le_of_one_le hC₂₄ hM)).trans
      hsm.box_le)))

end Label.AreSmallOld

end CoreLean.WilsonLoop
