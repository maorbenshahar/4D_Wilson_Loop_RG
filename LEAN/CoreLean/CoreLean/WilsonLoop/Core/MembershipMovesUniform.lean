module

public import CoreLean.WilsonLoop.Core.MembershipMovesBoundary

/-!
# The uniform bound on the sources of the chain

Core `prop:membership-moves`(ii). The first and second link estimates come from
`IsFirstBoxes` and `IsSecondSource`. For the last link `HasInnerBound` specifies the
two estimates needed from `prop:third-configuration` and `lem:stage-frame`.

`HasMoveSources.chainSource_le_moveSmallness` uses the first left side of
`eq:move-smallness`. Its constant is independent of the order and of the block size.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks CubeGrid

variable {N : ℕ}

open AverageHolo SequenceIndex SmallFieldBlocks

/-- The first left side of Core `eq:move-smallness`. -/
def moveSmallness (M t τ ρ₀ ρ₁ ω δ q : ℝ) : ℝ :=
  M ^ 2 * (t + τ) + M ^ 8 * (ρ₀ + ρ₁) + ω + δ + q

/-- A common upper bound `K` for the fixed constants of the source estimates gives
this choice of `K_𝔑` in Core `prop:membership-moves`(ii). -/
def moveSourceConst (K : ℝ) : ℝ := 1 + 3 * K ^ 2 + 2 * K * (2 * K + K * (1 + K) + 1)

/-- Core `eq:second-smallness` and the estimates for `s_h` and `r'_h` in the proof of
`prop:membership-moves`(ii), with one common multiplier. -/
structure MoveSizes (M t τ ρ₀ ρ₁ ω δ q K ς r' : ℝ) : Prop where
  block : 1 ≤ M
  const : 0 ≤ K
  reference : 0 ≤ t
  base : 0 ≤ τ
  radius : 0 ≤ ρ₀
  field : 0 ≤ ρ₁
  tail : 0 ≤ ω
  data : 0 ≤ δ
  stages : 0 ≤ q
  second : 0 ≤ ς
  third : 0 ≤ r'
  second_le : ς ≤ K * (M * t + τ + M ^ 7 * (ρ₀ + ρ₁))
  third_le : r' ≤ ς + K * (ρ₀ + M * ς) + ω + δ

/-- Absorb three terms from the first two links and two from the third into
`eq:move-smallness` (Core `prop:membership-moves`(ii)). -/
theorem MoveSizes.sum_le {M t τ ρ₀ ρ₁ ω δ q K ς r' : ℝ}
    (h : MoveSizes M t τ ρ₀ ρ₁ ω δ q K ς r') :
    ρ₀ + 3 * (K * M * ς) + 2 * (K * (ς + r' + q)) ≤
      moveSourceConst K * moveSmallness M t τ ρ₀ ρ₁ ω δ q := by
  set E := moveSmallness M t τ ρ₀ ρ₁ ω δ q
  have hM := h.block
  have hK := h.const
  have hρ := h.radius
  have ht := h.reference
  have hτ := h.base
  have h₁ := h.field
  have hR : ρ₀ ≤ E := by
    unfold E moveSmallness
    have h₀ := le_mul_of_one_le_left (add_nonneg hρ h₁) (one_le_pow₀ hM (n := 8))
    linarith only [h₀, h₁, h.tail, h.data, h.stages, mul_nonneg (sq_nonneg M) (add_nonneg ht hτ)]
  have hE : ω + δ + q ≤ E := by
    unfold E moveSmallness
    linarith only [show 0 ≤ M ^ 8 * (ρ₀ + ρ₁) by positivity,
      mul_nonneg (sq_nonneg M) (add_nonneg ht hτ)]
  have hς : M * ς ≤ K * E := by
    refine (mul_le_mul_of_nonneg_left h.second_le (zero_le_one.trans hM)).trans ?_
    rw [mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ hK
    unfold E moveSmallness
    linarith only [mul_le_mul_of_nonneg_right (le_self_pow₀ hM (by decide : 2 ≠ 0)) hτ,
      h.tail, h.data, h.stages]
  have hs := (le_mul_of_one_le_left h.second hM).trans hς
  have hr := mul_le_mul_of_nonneg_left (add_le_add hR hς) hK
  have hlast : ς + r' + q ≤ (2 * K + K * (1 + K) + 1) * E := by
    linarith only [hr, hs, h.third_le, hE]
  unfold moveSourceConst
  linarith only [hR, mul_le_mul_of_nonneg_left hς hK, mul_le_mul_of_nonneg_left hlast hK]

/-- The two raw source estimates of Core `prop:second-configuration` or
`prop:third-configuration` before taking suprema in `eq:chain-sources`. -/
structure LocalisedSetting.HasInnerBound {S : Scales} {e e' R R' : ℕ} {he : e ≤ S.mT}
    {he' : e' ≤ S.mT} [NeZero R'] (𝔖 : LocalisedSetting he R he' R') (U : Config N S.size)
    (β : ℝ) (J : LinkArgument N S) (b : ℝ) : Prop where
  form : ∀ y ∈ 𝔖.plusSites, unitNorm U J.inner (𝔖.D.spacingAt y) y +
    𝔖.unitHolder β U J.inner y ≤ b
  exponent : ∀ c, 𝔖.exponentSource J.exponent c ≤ b

private theorem decaySup_le_const {S : Scales} {e R : ℕ} {he : e ≤ S.mT} [NeZero R]
    {D : DomainSeq S e he R} {ι : Type*} [Finite ι] {P : ι → Prop} {p : ι → Site S.size}
    {f : ι → ℝ} {δ b : ℝ} (hδ : 0 ≤ δ) (hb : 0 ≤ b) (hf : ∀ i, P i → f i ≤ b)
    (x : Site S.size) : D.decaySup δ P p f x ≤ b := by
  refine (DomainSeq.decaySup_le_iff hb).2 fun i hi ↦ ?_
  exact (mul_le_mul_of_nonneg_left (hf i hi) (Real.exp_nonneg _)).trans
    (mul_le_of_le_one_left hb (Real.exp_le_one_iff.2
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 hδ) (D.siteDist_nonneg _ _))))

namespace Label.AreSmallOld

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
  {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {G : GaugeGroup N}
  {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G}
  {ν : FlowNumbers} {Y₁ Y₂ Y₃ : Finset (C.pi n ℓ.ord_le).Idx} {Z : ℓ.ChainCentre G}
  {χ₁ χ₂ χ₃ : Site C.size → ℝ} {J₁ J₂ J₃ : LinkArgument N C.toScales}
  {r : ℕ → ℝ} {ν₁ : ℝ}

local notation "𝔖₃" =>
  firstSetting h𝒳 (StageNumbers.toBoundaryParams 𝔫) hL (CubeGrid.unionSites (C.pi n ℓ.ord_le) Y₃)
local notation "U₃" => SupportField.restrict (LocalisedSetting.X 𝔖₃) (ChainCentre.base Z)
local notation "Dₙ" => chainNewSeq h𝒳 hL
local notation "𝔖₁" =>
  thirdSetting h𝒳 (StageNumbers.toBoundaryParams 𝔫) hL (CubeGrid.unionSites (C.pi n ℓ.ord_le) Y₁)
local notation "U₁" => SupportField.restrict (LocalisedSetting.X 𝔖₁) (ChainCentre.base Z)
local notation "𝔖₂" =>
  secondSetting h𝒳 (StageNumbers.toBoundaryParams 𝔫) hL (CubeGrid.unionSites (C.pi n ℓ.ord_le) Y₂)
local notation "U₂" => SupportField.restrict (LocalisedSetting.X 𝔖₂) (ChainCentre.base Z)
local notation "𝔑" => chainSource h𝒳 hL 𝔫 ν Y₁ Y₂ Y₃ Z χ₁ χ₂ χ₃ J₁ J₂ J₃

variable {K ς : ℝ}

/-- The raw bound for the actual first link of Core `prop:first-configuration`. -/
theorem exponentSource_first_le [NeZero N] [CompactSpace G.carrier]
    {R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)} {s e s₃ : ℝ}
    {z : Finset (C.pi n ℓ.ord_le).Idx → BoxPairCentre C n G} {B : FlowBase N C.toScales}
    {h₀ : Finset (C.pi n ℓ.ord_le).Idx → GaugeTransform G.carrier (C.cellNum n)}
    {𝔄 H : Form1 N C.size} (hY : Cubes.IsUnionOfComponents 𝒳 Y₃)
    (hB : ℓ.IsFirstBoxes P 𝒳 𝔫 R s Y₃ z Z (expMul (C.spacing 0 : ℂ) 𝔄 B.config) e s₃ h₀)
    (he : 0 ≤ e) (he' : e ≤ K * C.M * ς) (c) :
    (𝔖₃).exponentSource (ℓ.firstLinkArgument P 𝒳 𝔫 R s z B 𝔄 H).exponent c ≤ K * C.M * ς := by
  refine le_trans ?_ he'
  unfold LocalisedSetting.exponentSource
  split_ifs with hc
  · rcases firstExponent_eq_zero_or hY hB.exponent hc.1 hc.2 with h | h
    exacts [(norm_eq_zero.2 h).trans_le he, h.2.1]
  · exact he

/-- The actual second link has both bounds at `K M ς` by Core
`prop:second-configuration`(i),(ii), including at layers below `n`. -/
theorem IsSecondSource.hasInnerBound {g g₀ : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    (h : h𝒳.IsSecondSource hL 𝔫 ν Y₂ Z K ς J₂ g g₀) (hK : 0 ≤ K) (hς : 0 ≤ ς) :
    (𝔖₂).HasInnerBound ((U₂).extend 1).toConfig ν.βd J₂ (K * C.M * ς) := by
  have hM : (1 : ℝ) ≤ C.M := by exact_mod_cast (pow_pos C.L_pos _ : 0 < C.M)
  have ha (i) (hi : i ≤ n) : C.spacing i / C.spacing n ≤ C.M :=
    ((div_le_one (C.spacing_pos n)).2 (C.spacing_monotone hi)).trans hM
  constructor
  · intro y hy
    refine (h.inner_le y hy).trans ?_
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (ha _ (P.oldOrder_le n)) hK) hς
  · rintro ⟨⟨i, hi⟩, b⟩
    unfold LocalisedSetting.exponentSource
    split_ifs with hb
    · have hi' : i ≤ n := DomainSeq.le_of_mem_layerBonds (outerSetting_Ω_succ _) hb.1
      rcases hi'.eq_or_lt with hin | hin
      · subst i
        exact h.exponent_le b hb.1 hb.2
      · exact (h.exponent_le_of_lt i _ hin b hb.1 hb.2).trans
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (ha i hin.le) hK) hς)
    · positivity

/-- Core `prop:membership-moves`(ii), at every site, hence in particular on `Y₃`.
Take a common upper bound `K` for the fixed multipliers in the source estimates.
The last hypothesis is the bound on the third link, including the stages. -/
theorem HasMoveSources.chainSource_le_moveSmallness {t τ ρ₁ ω δ q r' : ℝ}
    (h : h𝒳.HasMoveSources hL 𝔫 ν Y₁ Y₂ Y₃ Z χ₁ χ₂ χ₃ J₁ J₂ J₃ r ν₁)
    (hv : ν₁ ≤ 6) (hs : MoveSizes C.M t τ (r n) ρ₁ ω δ q K ς r')
    (h₃ : ∀ c, (𝔖₃).exponentSource J₃.exponent c ≤ K * C.M * ς)
    (h₂ : (𝔖₂).HasInnerBound ((U₂).extend 1).toConfig ν.βd J₂ (K * C.M * ς))
    (h₁ : (𝔖₁).HasInnerBound ((U₁).extend 1).toConfig ν.βd J₁ (K * (ς + r' + q)))
    (x : Site C.size) :
    𝔑 x ≤ moveSourceConst K * moveSmallness C.M t τ (r n) ρ₁ ω δ q := by
  have hδ := h.profile.rate
  have hK := hs.const
  have hς := hs.second
  have hr := hs.third
  have hq := hs.stages
  have ha : 0 ≤ K * C.M * ς := by positivity
  have hb : 0 ≤ K * (ς + r' + q) := by positivity
  have hp : ν₁ / 6 * (Dₙ).layerProfile n r x ≤ r n := by
    have hm := h𝒳.sc_le_of_Ω_subset hL (D := Dₙ) (fun _ ↦ subset_rfl) x
    have hrx := h.profile.nonneg ((Dₙ).toDomSeq.sc x)
    unfold DomainSeq.layerProfile
    refine (mul_le_of_le_one_left (by positivity) (by linarith only [hv])).trans ?_
    exact (mul_le_of_le_one_left hrx (pow_le_one₀ (by norm_num) (by norm_num))).trans
      (h.profile.mono _ _ hm le_rfl)
  refine (h.chainSource_le x).trans (le_trans ?_ hs.sum_le)
  unfold chainInnerSource LocalisedSetting.fieldSource
  refine le_trans (add_le_add hp (add_le_add (add_le_add
    (decaySup_le_const (by positivity) ha h₂.form x)
    (decaySup_le_const (by positivity) hb h₁.form x))
    (decaySup_le_const (by positivity) (add_nonneg (add_nonneg ha ha) hb)
      (fun c _ ↦ add_le_add (add_le_add (h₃ c) (h₂.exponent c)) (h₁.exponent c)) x))) ?_
  exact le_of_eq (by ring)

/-- **The bound of the inner field of the last link holds for a vanishing field and exponent**, at
any level. -/
theorem hasInnerBound_of_eq_zero (h₁ : J₁.inner = 0) (he : J₁.exponent = 0) (hK : 0 ≤ K) :
    (𝔖₁).HasInnerBound ((U₁).extend 1).toConfig ν.βd J₁ K where
  form _ _ := by simpa [h₁, LocalisedSetting.unitHolder_zero] using hK
  exponent _ := by simpa [LocalisedSetting.exponentSource, he] using hK

end Label.AreSmallOld

end CoreLean.WilsonLoop
