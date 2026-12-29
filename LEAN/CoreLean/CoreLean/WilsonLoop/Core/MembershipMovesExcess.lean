module

public import CoreLean.WilsonLoop.Core.MembershipMovesRoom
public import CoreLean.WilsonLoop.Core.MembershipChainFactors
public import CoreLean.WilsonLoop.Core.DomSeqNearScales
public import CoreLean.WilsonLoop.Core.StepLayerIncrement
public import CoreLean.WilsonLoop.Core.CubeRadii

/-!
# Membership over moves — the excess outside the hole

Core `prop:membership-moves`(iii). The uniform source bound does not suffice close
to the boxes. We use the three alternatives of `prop:chain-excess`, separating
the input estimates on the box and stage sources in `HasExcessSourcesAt`.

`HasMoveSources.excess_hypothesis` gives `eq:excess-hypothesis` with the weight of
`ChainEstimates.membership_chain` and `eq:excess-profile` for the actual local
supremum on the part where the label and new layers agree.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks CubeGrid

variable {N : ℕ}

open SmallFieldBlocks

/-- The two spacing ratios in Core `prop:membership-moves`(iii) cancel the unit
of the label for the first term of either refined estimate. -/
theorem spacing_mul_refined_excess {C : CubeSystem} {i l n : ℕ} (a b : ℝ) :
    C.spacing i / C.spacing l * (C.spacing l / C.spacing n * a + b) =
      C.spacing i / C.spacing n * a + C.spacing i / C.spacing l * b := by
  rw [mul_add, ← mul_assoc, div_mul_div_cancel₀ (C.spacing_pos l).ne']

/-- The second and third forms of the excess, in the notation of Core
`prop:chain-excess`. These quantities are inputs to the numerical test, since the
refined field estimates are separate from the bounds with `𝔫₁`. -/
structure RefinedSources where
  /-- The global number `𝔔`. -/
  Q : ℝ
  /-- The stage source `𝔇(x)`. -/
  D : ℝ
  /-- The first two links with the box part of the stages, `𝔫''(x)`. -/
  early : ℝ
  /-- The rest of the third link, `𝔫'''(x)`. -/
  late : ℝ

/-- The minimum of the three bounds in Core `eq:excess-hypothesis`. -/
def RefinedSources.excess (s : RefinedSources) (localSup q ω : ℝ) : ℝ :=
  min localSup (min (q * s.Q + (ω + s.D)) (q * s.early + s.late))

namespace MoveExcessParams.IsSmall

variable {C : CubeSystem} {n i l : ℕ} {P : OperationParams} {r : ℕ → ℝ}
  {v : ℝ} {p : MoveExcessParams} {s : RefinedSources} {a : ℝ}

/-- Sites of `𝒵''` outside `𝒲₂`: the full source comes with at least `N₀` powers
of the spacing ratio (Core `prop:membership-moves`(iii)). -/
theorem reduced (h : p.IsSmall C P n r v) (ha : P.IsActive C n)
    (hi : i ≤ l) (hl : P.oldOrder n ≤ l) (hb : l ≤ P.baseOrder C n)
    (hQ : s.Q ≤ r n + 2 * p.B) (hD : s.D ≤ 2 * p.q + p.δ') :
    C.spacing i / C.spacing l * s.excess a (C.spacing l / C.spacing n) p.ω ≤ v * r i := by
  have hbase := ha.baseOrder_add_one_lt
  have hin : i < n := by omega
  have ht := C.spacing_pos i
  have hu := C.spacing_pos l
  have hv := h.room
  have he := h.box_le ha hin (D := 0) le_rfl (by
    unfold OperationParams.baseOrder at hb
    have := ha.isStartDepth.2.1
    have := ha.depth_lt
    omega)
  rw [mul_zero, neg_zero, Real.exp_zero, one_mul] at he
  refine (mul_le_mul_of_nonneg_left (le_trans (min_le_right _ _) (min_le_left _ _))
    (div_nonneg ht.le hu.le)).trans ?_
  rw [spacing_mul_refined_excess]
  have h₁ := mul_le_mul_of_nonneg_left hQ (div_nonneg ht.le (C.spacing_pos n).le)
  have h₂ := mul_le_mul_of_nonneg_left (h.tail_le hD) (div_nonneg ht.le hu.le)
  have h₃ := mul_le_mul_of_nonneg_left (h.spacing_mul_old_le hi hl (by omega)) hv
  linarith only [h₁, h₂, h₃, he, mul_pos (div_pos ht (C.spacing_pos n)) (h.pos n),
    mul_nonneg hv (h.pos i).le]

/-- The rest of a component outside `Ω_n`: the first two links and the box part
of the stages carry the unit `a_n`, the other sources the unit `a_l` (Core
`prop:membership-moves`(iii)). -/
theorem component (h : p.IsSmall C P n r v) (ha : P.IsActive C n)
    (hi : i ≤ l) (hl : P.oldOrder n ≤ l) (hn : l < n)
    {D : ℝ} (hD : 0 ≤ D) (hd : n - i < P.startDepth C n - 1 →
      8 * (C.M : ℝ) * C.R n * (C.spacing i / C.spacing n) - 2 ≤ D)
    (he : s.early ≤ v / 2 * r n + Real.exp (-(p.δ / 2 * D)) * p.B)
    (hz : s.late ≤ Real.exp (-(p.δ / 2 * (C.R n - 1 : ℝ) * C.M)) * v * r n +
      p.K * p.remainder C P n r) :
    C.spacing i / C.spacing l * s.excess a (C.spacing l / C.spacing n) p.ω ≤ v * r i := by
  have hin := hi.trans_lt hn
  have ht := C.spacing_pos i
  have hu := C.spacing_pos l
  have hv := h.room
  refine (mul_le_mul_of_nonneg_left (le_trans (min_le_right _ _) (min_le_right _ _))
    (div_nonneg ht.le hu.le)).trans ?_
  rw [spacing_mul_refined_excess]
  have hw := div_nonneg ht.le (C.spacing_pos n).le
  have hb := h.box_le ha hin hD hd
  have hx := mul_le_mul_of_nonneg_left (h.spacing_mul_radius_le_half hin le_rfl) hv
  have hy := h.last_le hi hl hn.le (hl.trans_lt hn) hz
  linarith only [hb, hx, hy, mul_le_mul_of_nonneg_left he hw, mul_nonneg hv (h.pos i).le,
    mul_nonneg hw (mul_nonneg (Real.exp_nonneg (-(p.δ / 2 * D))) (h.pos n).le)]

end MoveExcessParams.IsSmall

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

local notation "𝔫₁" => nearChainSource h𝒳 hL 𝔫 ν Y₁ Y₂ Y₃ Z χ₁ χ₂ χ₃ J₁ J₂ J₃
local notation "𝔑ᵢ" => chainInnerSource h𝒳 hL 𝔫 ν Y₁ Y₂ Y₃ Z J₁ J₂ J₃
local notation "𝒵" => treatedRegion ℓ 𝒳
local notation "𝒵''" => chainReducedRegion ℓ (ROperationParams.toOperationParams P) 𝒳

variable {p : MoveExcessParams} {x : Site C.size} {i : ℕ} {s : RefinedSources}

/-- A lower bound in units of `a_n` for the distances to all boxes from the
two-unit neighbourhood of `x` (Core `prop:membership-moves`). -/
def BoxDistanceGE (ℓ : Label C n) (P : OperationParams)
    (𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)) (x : Site C.size) (D : ℝ) : Prop :=
  ∀ y, d1 y x ≤ 2 * C.L ^ ℓ.toDomainSeq.toDomSeq.sc x →
    ∀ b ∈ ℓ.treatedBoxRegion P 𝒳, D * C.L ^ n ≤ (dinf b y : ℝ)

/-- The distance estimate of Core `prop:membership-moves`. A site in `Ω_i`
with `n₀+1 < i` has eight separating layers of blocks of side `M R_i a_i`
in its own component. Outside a component we use its ten layers at scale `n`. -/
theorem boxDistanceGE (h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳)
    (hi : i ≤ n) (hx : x ∉ 𝒵 ∨ x ∈ ℓ.Ω i)
    (hs : n - i < P.startDepth C n - 1 ∨ i = n) :
    BoxDistanceGE ℓ P.toOperationParams 𝒳 x
      (8 * (C.M : ℝ) * C.R n * (C.spacing i / C.spacing n) - 2) := by
  intro y hy b hb
  obtain ⟨T, hT, hbT⟩ := mem_treatedBoxRegion.1 hb
  have H := h𝒳 T hT
  have h₀ := H.isActive.oldOrder_lt_baseOrder
  have h₁ := H.isActive.baseOrder_add_one_lt
  have h₂ : P.baseOrder C n + 1 < i := by
    rcases hs with hs | rfl
    · have := H.isActive.isStartDepth.2.1
      have := H.isActive.depth_lt
      unfold OperationParams.baseOrder
      omega
    exact h₁
  have hbx : 8 * (C.M * C.R n * C.L ^ i) ≤ dinf b x := by
    by_cases ht : x ∈ (C.pi n ℓ.ord_le).unionSites T
    · have hΩ := hx.resolve_left (not_not_intro (mem_treatedRegion.2 ⟨T, hT, ht⟩))
      obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show i ≠ 0 by omega)
      have hb₀ := H.oldNbhd_subset_oldNbhd h₀.le (show P.baseOrder C n < j by omega)
        (by omega) (by decide : 4 ≤ 10) hbT
      have ht' : x ∉ ℓ.oldNbhd T j 8 := by
        rw [← H.sdiff_Ω j (by omega) (by omega)]
        exact fun hz ↦ (mem_sdiff.1 hz).2 hΩ
      have hh := distGE_oldNbhd (ℓ := ℓ) (X := T) (j := j) (by omega) 0 8 b hb₀ x
        (mem_compl.2 ht')
      have hR := C.R_anti hi ℓ.ord_le
      exact le_trans (by gcongr) (hh.trans (Nat.sub_le ..))
    · have hh := H.distGE_treatedBox_compl b hbT x (mem_compl.2 ht)
      exact (Nat.mul_le_mul (by decide : 8 ≤ 10)
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right C.L_pos hi))).trans (hh.trans (Nat.sub_le ..))
  have hxy := (dinf_le_d1 y x).trans (hy.trans
    (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right C.L_pos (ℓ.sc_toDomainSeq_le x))))
  have hd : 8 * (C.M * C.R n * C.L ^ i) ≤ dinf b y + 2 * C.L ^ n :=
    hbx.trans ((dinf_triangle b y x).trans (Nat.add_le_add_left hxy _))
  have hscale : C.spacing i / C.spacing n * (C.L : ℝ) ^ n = C.L ^ i := by
    have := C.L_pos
    rw [C.spacing_div_spacing_eq_inv_pow hi, inv_mul_eq_div, div_eq_iff (by positivity),
      ← pow_add, Nat.add_sub_of_le hi]
  rw [sub_mul, mul_assoc _ (C.spacing i / C.spacing n), hscale, sub_le_iff_le_add]
  rw [mul_assoc, mul_assoc, ← mul_assoc (C.M : ℝ)]
  exact_mod_cast hd

variable (h𝒳 hL 𝔫 ν Y₁ Y₂ Y₃ Z J₁ J₂ J₃ r ν₁ p x s) in
/-- Source estimates used in Core `prop:membership-moves`(iii) before applying
`eq:move-smallness`. The far estimate is `eq:box-sources-far` plus the stage
profile, multiplied by `ρ_{0,n}`. The remaining inputs concern the two refined
bounds of `prop:chain-excess` and the box distance from `eq:old-component`.
They are required only in the respective regions. -/
structure HasExcessSourcesAt : Prop where
  far : BoxDistanceGE ℓ P.toOperationParams 𝒳 x (8 * (C.M : ℝ) * C.R n - 2) →
    ∀ y ∈ (𝔖₁).Y, d1 y x ≤ 2 * C.L ^ ℓ.toDomainSeq.toDomSeq.sc x →
    𝔑ᵢ y * r n ≤ (p.farBox C n + 4 * (C.L : ℝ) ^ 4 * p.C₃₁ * p.q) *
      (Dₙ).layerProfile n r y
  reduced : x ∈ 𝒵'' → s.Q ≤ r n + 2 * p.B ∧ s.D ≤ 2 * p.q + p.δ'
  component : x ∈ 𝒵 → x ∉ ℓ.Ω n → x ∉ 𝒵'' → ∀ D : ℝ, 0 ≤ D →
    BoxDistanceGE ℓ P.toOperationParams 𝒳 x D →
    s.early ≤ ν₁ / 2 * r n + Real.exp (-(p.δ / 2 * D)) * p.B ∧
    s.late ≤ Real.exp (-(p.δ / 2 * (C.R n - 1 : ℝ) * C.M)) * ν₁ * r n +
      p.K * p.remainder C P.toOperationParams n r

/-- The factor three for the change in profile within two units
(Core `prop:membership-moves`, proof of (iii)). -/
theorem layerProfile_le_three (h : HasMoveProfile C n ν.rate r) {y : Site C.size}
    (hd : d1 y x ≤ 2 * C.L ^ (Dₙ).toDomSeq.sc x) :
    (Dₙ).layerProfile n r y ≤ 3 * (Dₙ).layerProfile n r x := by
  have hn := h𝒳.sc_le_of_Ω_subset hL (D := Dₙ) fun _ ↦ subset_rfl
  have hrm : 2 ≤ (Dₙ).toDomSeq.RM := by
    rw [DomainSeq.toDomSeq_RM]
    exact_mod_cast (show 2 ≤ 27 * C.L ^ C.eM by have := pow_pos C.L_pos C.eM; omega)
  have hy := (Dₙ).toDomSeq.sc_le_succ_of_dinf_le (by linarith only [hrm]) (x := x) (y := y)
    (by
      rw [dinf_comm]
      refine le_trans ?_ (mul_le_mul_of_nonneg_right hrm (by positivity))
      exact_mod_cast (dinf_le_d1 y x).trans hd)
  have h₀ := h.nonneg ((Dₙ).toDomSeq.sc x)
  have h₁ := h.nonneg ((Dₙ).toDomSeq.sc y)
  unfold DomainSeq.layerProfile
  rcases le_or_gt ((Dₙ).toDomSeq.sc y) ((Dₙ).toDomSeq.sc x) with he | he
  · refine le_trans ?_ (le_mul_of_one_le_left (by positivity) (by norm_num))
    exact mul_le_mul (pow_le_pow_of_le_one (by norm_num) (by norm_num)
      (Nat.sub_le_sub_left he n)) (h.mono _ _ he (hn x)) h₁ (by positivity)
  have hg := h.growth _ _ he (hn y)
  rw [show (Dₙ).toDomSeq.sc y - (Dₙ).toDomSeq.sc x = 1 by omega, pow_one] at hg
  rw [show n - (Dₙ).toDomSeq.sc x = n - (Dₙ).toDomSeq.sc y + 1 by have := hn y; omega,
    pow_succ]
  linarith only [mul_le_mul_of_nonneg_left hg
    (show 0 ≤ (2⁻¹ : ℝ) ^ (n - (Dₙ).toDomSeq.sc y) by positivity)]

/-- In `Ω_n` and outside the components, the label and new sequence have the same
unit, and the actual supremum `𝔫₁` satisfies Core `eq:excess-profile`. -/
theorem HasMoveSources.excess_profile
    (h : h𝒳.HasMoveSources hL 𝔫 ν Y₁ Y₂ Y₃ Z χ₁ χ₂ χ₃ J₁ J₂ J₃ r ν₁)
    (hp : p.IsSmall C P.toOperationParams n r ν₁)
    (hs : h𝒳.HasExcessSourcesAt hL 𝔫 ν Y₁ Y₂ Y₃ Z J₁ J₂ J₃ r ν₁ p x s)
    (hx : x ∉ 𝒵 ∨ x ∈ ℓ.Ω n) :
    ℓ.toDomainSeq.toDomSeq.sc x = (Dₙ).toDomSeq.sc x ∧
      𝔫₁ x ≤ ν₁ * (Dₙ).layerProfile n r x := by
  have he : ℓ.toDomainSeq.toDomSeq.sc x = (Dₙ).toDomSeq.sc x := by
    rcases hx with hx | hx
    · exact (DomainSeq.sc_eq_of_mem_Ω_iff
        (h𝒳.mem_chainNewSeq_Ω_iff_of_notMem_treatedRegion hx)).symm
    have h₁ := ℓ.le_sc_iff.2 hx
    have h₂ : n ≤ (Dₙ).toDomSeq.sc x :=
      ((Dₙ).toDomSeq.mem_iff x n).1 ((chainOldΩ_subset_chainNewΩ n) (h𝒳.Ω_subset_chainOldΩ n hx))
    exact le_antisymm ((ℓ.sc_toDomainSeq_le x).trans h₂)
      ((h𝒳.sc_le_of_Ω_subset hL (D := Dₙ) (fun _ ↦ subset_rfl) x).trans h₁)
  have hv := h.room
  have ht (y) : 0 ≤ (Dₙ).layerProfile n r y := mul_nonneg (by positivity) (hp.pos _).le
  refine ⟨he, (RetainedSmallField.supOn_le_iff (mul_nonneg hv (ht x))).2 fun y hy ↦ ?_⟩
  have hi' : 𝔑ᵢ y ≤ ν₁ / 6 * (Dₙ).layerProfile n r y := by
    apply le_of_mul_le_mul_right _ (hp.pos n)
    have hbox := h𝒳.boxDistanceGE (i := n) le_rfl hx (Or.inr rfl)
    rw [div_self (C.spacing_pos n).ne', mul_one] at hbox
    exact (hs.far hbox y hy.1 hy.2).trans
      ((mul_le_mul_of_nonneg_right hp.far_le (ht y)).trans_eq (by ring))
  have hd := hy.2
  rw [he] at hd
  have hl := layerProfile_le_three (ν := ν) (h𝒳 := h𝒳) (hL := hL) h.profile hd
  linarith only [h.chainSource_le y, hi', mul_le_mul_of_nonneg_left hl hv]

/-- In a treated component off `Ω_n` the new index is `n` and the label index
is strictly smaller. Outside `𝒲₂` it is at least `h`, and in `𝒵''` it is at most
`n₀` (Core `prop:membership-moves`(iii), `eq:old-component`). -/
theorem component_layers (h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳) (hL : 28 ≤ C.L)
    (hx : x ∈ ℓ.treatedRegion 𝒳) (ho : x ∉ ℓ.Ω n) (hw : x ∉ ℓ.chainNbhd P.toOperationParams 𝒳 2) :
    (h𝒳.chainNewSeq hL).toDomSeq.sc x = n ∧ P.oldOrder n ≤ ℓ.toDomainSeq.toDomSeq.sc x ∧
      ℓ.toDomainSeq.toDomSeq.sc x < n ∧
      (x ∈ ℓ.chainReducedRegion P.toOperationParams 𝒳 →
        ℓ.toDomainSeq.toDomSeq.sc x ≤ P.baseOrder C n) := by
  have hm : (h𝒳.chainNewSeq hL).toDomSeq.sc x = n := by
    refine le_antisymm (h𝒳.sc_le_of_Ω_subset hL (fun _ ↦ subset_rfl) x)
      (((h𝒳.chainNewSeq hL).toDomSeq.mem_iff x n).1 ?_)
    change x ∈ ℓ.chainNewΩ P.toOperationParams 𝒳 n
    rw [chainNewΩ, ite_eq_left le_rfl]
    exact mem_union_right _ hx
  refine ⟨hm, ℓ.le_sc_iff.2 ?_, lt_of_not_ge (mt ℓ.le_sc_iff.1 ho), ?_⟩
  · obtain ⟨T, hT, hxT⟩ := mem_treatedRegion.1 hx
    by_contra h
    exact hw (mem_chainNbhd.2 ⟨T, hT, oldNbhd_mono (by decide : 0 ≤ 2)
      ((h𝒳 T hT).sdiff_Ω_oldOrder_subset (mem_sdiff.2 ⟨hxT, h⟩))⟩)
  · intro hz
    obtain ⟨T, hT, hxT⟩ := mem_chainReducedRegion.1 hz
    have H := h𝒳 T hT
    rw [H.reducedRegion_self] at hxT
    have h₀ := H.isActive.oldOrder_lt_baseOrder
    have hb := H.isActive.baseOrder_add_one_lt
    have h₈ := oldNbhd_mono (by decide : 3 ≤ 8) hxT
    rw [← H.sdiff_Ω _ h₀.le (by omega)] at h₈
    exact Nat.le_of_lt_succ (lt_of_not_ge (mt ℓ.le_sc_iff.1 (mem_sdiff.1 h₈).2))

/-- **Core `prop:membership-moves`(iii)**, for any site of a layer `X_i` outside
`𝒲₂`. The containment of the domain label in the term label is only needed at
the site. The first inequality uses the exact weight of `eq:excess-hypothesis`.
The disjunction includes the unit identification and `eq:excess-profile` on
the far part, and the strict drop on its complement. -/
theorem HasMoveSources.excess_hypothesis
    (h : h𝒳.HasMoveSources hL 𝔫 ν Y₁ Y₂ Y₃ Z χ₁ χ₂ χ₃ J₁ J₂ J₃ r ν₁)
    (hp : p.IsSmall C P.toOperationParams n r ν₁)
    (hs : h𝒳.HasExcessSourcesAt hL 𝔫 ν Y₁ Y₂ Y₃ Z J₁ J₂ J₃ r ν₁ p x s)
    {Ω : ℕ → Finset (Site C.size)} {X : Finset (Site C.size)} {j : ℕ}
    (hi : i ≤ j) (hx : x ∈ layerOf Ω j X i) (hΩ : Ω i ⊆ ℓ.Ω i)
    (hw : x ∉ ℓ.chainNbhd P.toOperationParams 𝒳 2) :
    C.spacing i / ℓ.toDomainSeq.spacingAt x *
        s.excess (𝔫₁ x) (ℓ.toDomainSeq.spacingAt x / (Dₙ).spacingAt x) p.ω ≤
      ν₁ * chainWeight n ((Dₙ).toDomSeq.sc x) i * r i ∧
    (((x ∉ 𝒵 ∨ x ∈ ℓ.Ω n) ∧ ℓ.toDomainSeq.toDomSeq.sc x = (Dₙ).toDomSeq.sc x ∧
      𝔫₁ x ≤ ν₁ * (Dₙ).layerProfile n r x) ∨
     (x ∈ 𝒵 ∧ x ∉ ℓ.Ω n ∧ (Dₙ).toDomSeq.sc x = n ∧ i < n)) := by
  have hil := ℓ.le_sc_iff.2 (hΩ (mem_inter.1 (layerOf_subset_inter Ω X hi hx)).2)
  by_cases hf : x ∉ 𝒵 ∨ x ∈ ℓ.Ω n
  · obtain ⟨hm, he⟩ := h.excess_profile hp hs hf
    refine ⟨?_, Or.inl ⟨hf, hm, he⟩⟩
    have hd := hil.trans_eq hm
    have hv := h.room
    have hl := hp.pos ((Dₙ).toDomSeq.sc x)
    have hn := h𝒳.sc_le_of_Ω_subset hL (D := Dₙ) (fun _ ↦ subset_rfl) x
    refine (mul_le_mul_of_nonneg_left ((min_le_left _ _).trans he)
      (div_nonneg (C.spacing_pos i).le (ℓ.toDomainSeq.spacingAt_pos x).le)).trans ?_
    unfold DomainSeq.spacingAt DomainSeq.layerProfile
    rw [hm]
    rcases hd.eq_or_lt with heq | hlt
    · rw [chainWeight, ite_eq_left heq, heq, div_self (C.spacing_pos _).ne', one_mul, mul_assoc]
    rw [chainWeight, ite_eq_right hlt.ne, mul_one, mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ hv
    refine (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hl.le
      (pow_le_one₀ (by norm_num) (by norm_num))) (div_nonneg (C.spacing_pos i).le
        (C.spacing_pos _).le)).trans ?_
    exact (hp.spacing_mul_radius_le_half hlt hn).trans (by linarith [hp.pos i])
  push Not at hf
  obtain ⟨hm, hl, hn, hb⟩ := h𝒳.component_layers hL hf.1 hf.2 hw
  have hin := hil.trans_lt hn
  refine ⟨?_, Or.inr ⟨hf.1, hf.2, hm, hin⟩⟩
  obtain ⟨T, hT, -⟩ := mem_treatedRegion.1 hf.1
  have ha := (h𝒳 T hT).isActive
  unfold DomainSeq.spacingAt
  rw [hm, chainWeight, ite_eq_right hin.ne, mul_one]
  by_cases hz : x ∈ 𝒵''
  · exact hp.reduced ha hil hl (hb hz) (hs.reduced hz).1 (hs.reduced hz).2
  have apply_bound (D : ℝ) (hD : 0 ≤ D) (hbox : BoxDistanceGE ℓ P.toOperationParams 𝒳 x D)
      (hd : n - i < P.startDepth C n - 1 →
        8 * (C.M : ℝ) * C.R n * (C.spacing i / C.spacing n) - 2 ≤ D) :
      C.spacing i / ℓ.toDomainSeq.spacingAt x *
        s.excess (𝔫₁ x) (ℓ.toDomainSeq.spacingAt x / C.spacing n) p.ω ≤ ν₁ * r i := by
    obtain ⟨he, hz'⟩ := hs.component hf.1 hf.2 hz D hD hbox
    exact hp.component ha hil hl hn hD hd he hz'
  have hzero : BoxDistanceGE ℓ P.toOperationParams 𝒳 x 0 := by
    intro y _ b _
    rw [zero_mul]
    positivity
  by_cases hshort : n - i < P.startDepth C n - 1
  · have hbox := h𝒳.boxDistanceGE hin.le (Or.inr (ℓ.le_sc_iff.1 hil)) (Or.inl hshort)
    rcases le_total 0 (8 * (C.M : ℝ) * C.R n * (C.spacing i / C.spacing n) - 2) with hD | hD
    · exact apply_bound _ hD hbox (fun _ ↦ le_rfl)
    · exact apply_bound 0 le_rfl hzero (fun _ ↦ hD)
  exact apply_bound 0 le_rfl hzero (fun hlt ↦ (hshort hlt).elim)

end Label.AreSmallOld

end CoreLean.WilsonLoop
