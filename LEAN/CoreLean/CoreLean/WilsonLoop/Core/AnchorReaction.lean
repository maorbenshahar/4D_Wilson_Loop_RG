module

public import CoreLean.WilsonLoop.Core.ChainAnchorBound
public import CoreLean.WilsonLoop.Core.ChainSourceFar
public import CoreLean.WilsonLoop.Core.ExplicitConditions
public import CoreLean.WilsonLoop.Core.LayerGain
public import CoreLean.WilsonLoop.Core.SequenceSiteDistanceBall

/-!
# The frame of a chain at the anchors of a kept region — `lem:anchor-reaction`

Core (`Continuum Limit Drafts/BALABAN_CORE.tex`), `lem:anchor-reaction`, the first statement: at an
anchor `y` of a relic region of the scale `m` which lies away from the union `𝒵` of the treated
components, the transformation `k₁` of the frame of the third configuration satisfies

  `‖k₁(y)^{±1} - 1‖ ≤ (1/32) θ^a_m 2^{-(n-m)} + K_a K_𝒵 e^{½δ'd_L} e^{-½δ' d(y, 𝒵)}`,

if the field `𝔄` of the move satisfies the anchor condition `eq:anchor-move` of the region.  By
`lem:kept-anchors` the left side is at most `K_a` times the sources of the chain near `y`, which are
those of the move up to the second term.  The supremum of the sources of the move is split at the
distance `D_a a_m` from the anchor: inside the anchor condition holds, and outside the weight is
small, and the field has the profile of the layers.

The statement about the plain chain is in `Core/PlainChainFrame.lean`, the last statement of the
lemma in `Core/AnchorReactionRoom.lean`.

## Main definitions

* `anchorMoveConst`, `anchorDistance`: the numbers `c_mv` and `D_a` of `eq:anchor-constants`.

## Main statements

* `DomainSeq.exp_mul_le_of_profile`: a quantity with the profile `2^{-(n-m)}r_m` of the layers keeps
  it under the weights of the distance (Core, `lem:move-sources`(i), for every rate which beats the
  widths of the layers).
* `DomainSeq.decaySup_le_of_near`: the split of the supremum at an anchor.
* `Label.AreSmallOld.nearChainSource_le_of_anchorMove`: the bound of `𝔫₁(y)`.
* `Label.AreSmallOld.anchorBound_of_anchorMove`: `lem:anchor-reaction`, the first statement.

## References

* Core `lem:anchor-reaction`, `eq:anchor-constants`, `eq:anchor-reaction`, `eq:anchor-move`,
  `lem:kept-anchors`, `lem:move-sources`(i), `lem:factor-field`(i).
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks CubeGrid

variable {N : ℕ}

namespace DomainSeq

variable {S : Scales} {e e' R R' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT} [NeZero R] [NeZero R']
  {D : DomainSeq S e he R} {D' : DomainSeq S e' he' R'} {n : ℕ} {r : ℕ → ℝ} {σ : ℝ}

/-- **The profile of the layers under the weights of the distance** (Core, `lem:move-sources`(i)):
if `s ≤ σ 2^{-(n-m(y))} r_{m(y)}` for the index `m(y)` of the layer of `y`, then
`e^{-ε d(x, y)} s ≤ 3σ 2^{-(n-m(x))} r_{m(x)}`, for radii `r_i` which increase and grow at most as
in `lem:factor-field`(i), and for a rate `ε` with `log 4 ≤ ε RM`, where `RM a_i` is the width of the
layer `i`.  The Core has the rate `½δ_⋆`, and `2L⁴` in the place of `3`. -/
theorem exp_mul_le_of_profile {ε : ℝ} (hε₀ : 0 ≤ ε) (hε : Real.log 4 ≤ ε * (R * S.L ^ e : ℕ))
    (hr : ∀ i, 0 ≤ r i) (hmono : ∀ i j, i ≤ j → j ≤ n → r i ≤ r j)
    (hgrow : ∀ i j, i < j → j ≤ n → r j ≤ 3 / 4 * 2 ^ (j - i) * r i) (hσ : 0 ≤ σ)
    {x y : Site S.size} (hx : D.toDomSeq.sc x ≤ n) (hy : D.toDomSeq.sc y ≤ n) {s : ℝ}
    (hs : s ≤ σ * 2⁻¹ ^ (n - D.toDomSeq.sc y) * r (D.toDomSeq.sc y)) :
    Real.exp (-(ε * D.siteDist x y)) * s ≤
      3 * σ * 2⁻¹ ^ (n - D.toDomSeq.sc x) * r (D.toDomSeq.sc x) := by
  set m := D.toDomSeq.sc x with hm
  set m' := D.toDomSeq.sc y with hm'
  have hrm := hr m
  refine (mul_le_mul_of_nonneg_left hs (Real.exp_nonneg _)).trans ?_
  have hB : 0 ≤ σ * 2⁻¹ ^ (n - m') * r m' := mul_nonneg (by positivity) (hr m')
  rcases le_or_gt m' m with h | h
  · have h₁ : Real.exp (-(ε * D.siteDist x y)) ≤ 1 :=
      Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hε₀ (D.siteDist_nonneg x y)))
    have h₂ : (2⁻¹ : ℝ) ^ (n - m') ≤ 2⁻¹ ^ (n - m) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    calc _ ≤ 1 * (σ * 2⁻¹ ^ (n - m') * r m') := mul_le_mul_of_nonneg_right h₁ hB
      _ ≤ 1 * (σ * 2⁻¹ ^ (n - m) * r m) := mul_le_mul_of_nonneg_left
        (mul_le_mul (mul_le_mul_of_nonneg_left h₂ hσ) (hmono _ _ h hx) (hr m') (by positivity))
        zero_le_one
      _ ≤ 3 * (σ * 2⁻¹ ^ (n - m) * r m) := by gcongr; norm_num
      _ = _ := by ring
  · obtain ⟨t, ht⟩ : ∃ t, m' = m + 1 + t := ⟨m' - m - 1, by omega⟩
    have hd := (PathsMeet.of_mem (x := x) (mem_sdiff.1 (D.mem_sdiff_sc y)).1).le_siteDist
      (mem_sdiff.1 (D.mem_sdiff_sc x)).2
    rw [← hm, ← hm', ht] at hd
    push_cast at hd
    have h₁ : Real.exp (-(ε * D.siteDist x y)) ≤ (1 / 4 : ℝ) ^ t := by
      rw [← Real.exp_log (by norm_num : (0 : ℝ) < 1 / 4), ← Real.exp_nat_mul, one_div, Real.log_inv]
      refine Real.exp_le_exp.2 ?_
      have h₂ := mul_le_mul_of_nonneg_left hd hε₀
      have h₃ := mul_le_mul_of_nonneg_right hε (Nat.cast_nonneg (α := ℝ) t)
      push_cast at h₃
      linarith
    have h₂ : (2⁻¹ : ℝ) ^ (n - m) = 2⁻¹ ^ (n - m') * 2⁻¹ ^ (t + 1) := by
      rw [← pow_add]; congr 1; omega
    have h₄ := hgrow m m' h hy
    rw [show m' - m = t + 1 by omega] at h₄
    calc _ ≤ (1 / 4 : ℝ) ^ t * (σ * 2⁻¹ ^ (n - m') * (3 / 4 * 2 ^ (t + 1) * r m)) := by gcongr
      _ = 3 * σ * (2⁻¹ ^ (n - m') * 2⁻¹ ^ (t + 1)) * r m *
          ((1 / 4 : ℝ) ^ t * 2 ^ (t + 1) * 2 ^ (t + 1) / 4) := by
        have : (2⁻¹ : ℝ) ^ (t + 1) * 2 ^ (t + 1) = 1 := by rw [← mul_pow]; norm_num
        linear_combination (-(1 / 4 : ℝ) ^ t * σ * 2⁻¹ ^ (n - m') * (3 / 4 * 2 ^ (t + 1) * r m)) *
          this
      _ = _ := by
        rw [h₂, show (1 / 4 : ℝ) ^ t * 2 ^ (t + 1) * 2 ^ (t + 1) / 4 = 1 by
          rw [mul_assoc, ← mul_pow, pow_succ, ← mul_assoc, ← mul_pow]; norm_num, mul_one]

/-- **The supremum of the field of a move near an anchor** (Core, the proof of
`lem:anchor-reaction`): the sites within `D_a a_m` of the anchor `y` lie in the layer `m`, and there
the quantity is at most `h`; to the other sites the weighted distance is at least `D_a - 1 - d_L`
from a site `x` with `d(y, x) ≤ d_L`, and one half of the rate `½δ` gives the factor
`e^{-¼δ(D_a - 1 - d_L)}`, while the other half absorbs the profile of the layers. -/
theorem decaySup_le_of_near (hD : ∀ i, D'.Ω i ⊆ D.Ω i) {δ : ℝ} (hδ : 0 ≤ δ)
    (hlog : Real.log 4 ≤ δ / 4 * (R * S.L ^ e : ℕ)) (hr : ∀ i, 0 ≤ r i)
    (hmono : ∀ i j, i ≤ j → j ≤ n → r i ≤ r j)
    (hgrow : ∀ i j, i < j → j ≤ n → r j ≤ 3 / 4 * 2 ^ (j - i) * r i) (hσ : 0 ≤ σ)
    (hn : ∀ z, D.toDomSeq.sc z ≤ n) {P : Site S.size → Prop} {s : Site S.size → ℝ}
    {m : ℕ} {x y : Site S.size} {Da dL h : ℝ} (hDa : 0 ≤ Da) (hh : 0 ≤ h)
    (hlayer : ∀ z, (dinf y z : ℝ) ≤ Da * S.L ^ m → D.toDomSeq.sc z = m)
    (hx : (dinf y x : ℝ) ≤ Da * S.L ^ m) (hdL : D.siteDist y x ≤ dL)
    (hnear : ∀ z, P z → (dinf y z : ℝ) ≤ Da * S.L ^ m → s z ≤ h)
    (hs : ∀ z, P z → s z ≤ σ * 2⁻¹ ^ (n - D.toDomSeq.sc z) * r (D.toDomSeq.sc z)) :
    D'.decaySup (δ / 2) P id s x ≤
      h + Real.exp (-(δ / 4 * (Da - 1 - dL))) * (3 * σ * 2⁻¹ ^ (n - m) * r m) := by
  have hL : (1 : ℝ) ≤ (S.L : ℝ) ^ m := one_le_pow₀ (by exact_mod_cast S.L_pos)
  have hB : 0 ≤ 3 * σ * 2⁻¹ ^ (n - m) * r m := mul_nonneg (by positivity) (hr m)
  refine (decaySup_le_iff (by positivity)).2 fun z hz ↦ ?_
  simp only [id]
  have hdz := D'.siteDist_nonneg x z
  by_cases hyz : (dinf y z : ℝ) ≤ Da * S.L ^ m
  · refine le_add_of_le_of_nonneg ?_ (by positivity)
    refine (mul_le_mul_of_nonneg_left (hnear z hz hyz) (Real.exp_nonneg _)).trans
      (mul_le_of_le_one_left hh (Real.exp_le_one_iff.2 ?_))
    have := mul_nonneg hδ hdz
    linarith
  · refine le_add_of_nonneg_of_le hh ?_
    have hfl : ⌊Da * (S.L : ℝ) ^ m⌋₊ ≤ dinf z y := by
      rw [dinf_comm]
      exact Nat.floor_le_of_le (not_le.1 hyz).le
    have h₁ := D.div_pow_le_siteDist_of_ball (m := m) (y := y) (fun w hw ↦ by
      rw [← hlayer w ((Nat.cast_le.2 hw).trans (Nat.floor_le (by positivity)))]
      exact (mem_sdiff.1 (D.mem_sdiff_sc w)).2) hfl
    have h₂ : Da - 1 ≤ (⌊Da * (S.L : ℝ) ^ m⌋₊ : ℝ) / (S.L : ℝ) ^ m := by
      rw [le_div_iff₀ (by positivity)]
      have := Nat.lt_floor_add_one (Da * (S.L : ℝ) ^ m)
      nlinarith
    have h₃ := D.siteDist_triangle y x z
    rw [D.siteDist_comm z y] at h₁
    have h₄ := siteDist_le_of_Ω_subset hD x z
    have key := D.exp_mul_le_of_profile (ε := δ / 4) (by positivity) hlog hr hmono hgrow hσ (hn x)
      (hn z) (hs z hz)
    rw [hlayer x hx] at key
    have hexp : Real.exp (-(δ / 2) * D'.siteDist x z) ≤
        Real.exp (-(δ / 4 * (Da - 1 - dL))) * Real.exp (-(δ / 4 * D.siteDist x z)) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have h₅ := mul_le_mul_of_nonneg_left h₄ (by positivity : 0 ≤ δ / 2)
      have h₆ : δ / 4 * (Da - 1 - dL) ≤ δ / 4 * D.siteDist x z :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      linarith
    rcases le_or_gt 0 (s z) with hsz | hsz
    · calc _ ≤ Real.exp (-(δ / 4 * (Da - 1 - dL))) * Real.exp (-(δ / 4 * D.siteDist x z)) * s z :=
            mul_le_mul_of_nonneg_right hexp hsz
        _ ≤ _ := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left key (Real.exp_nonneg _)
    · exact (mul_nonpos_of_nonneg_of_nonpos (Real.exp_nonneg _) hsz.le).trans (by positivity)

end DomainSeq

/-! ### The numbers -/

/-- **The number `c_mv = 1 / (64 K_a)`** (Core, `eq:anchor-constants`). -/
def anchorMoveConst (Ka : ℝ) : ℝ := 1 / (64 * Ka)

/-- **The number `d_L`** (Core, `lem:anchor-reaction`): a site and the sites within the
`ℓ¹`-distance of two units from it are at a weighted distance of at most `8L`
(`DomainSeq.siteDist_le_of_dinf_le`). -/
def blockDistConst (L : ℕ) : ℝ := 8 * L

/-- **The number `D_a = d_L + 2 + (4/δ_⋆) log (2¹⁰ L² ĉ K_a / c_a)`** (Core,
`eq:anchor-constants`). -/
def anchorDistance (L : ℕ) (δ chat Ka ca : ℝ) : ℝ :=
  blockDistConst L + 2 + 4 / δ * Real.log (2 ^ 10 * L ^ 2 * chat * Ka / ca)

/-- `D_a ≥ d_L + 2` for `c_a ≤ 2¹⁰ L² ĉ K_a`, in particular for `c_a ≤ 1 ≤ ĉ, K_a`. -/
theorem blockDistConst_add_two_le_anchorDistance {L : ℕ} {δ chat Ka ca : ℝ} (hδ : 0 < δ)
    (hca : 0 < ca) (h : ca ≤ 2 ^ 10 * L ^ 2 * chat * Ka) :
    blockDistConst L + 2 ≤ anchorDistance L δ chat Ka ca :=
  le_add_of_nonneg_right (mul_nonneg (by positivity) (Real.log_nonneg ((one_le_div hca).2 h)))

/-- **The factor of the sites far from the anchor** (Core, the proof of `lem:anchor-reaction`):
`K_a e^{-¼δ_⋆(D_a - 1 - d_L)} · 3ĉ ≤ c_a / 64`. -/
theorem anchorDistance_exp_le {L : ℕ} (hL : 1 ≤ L) {δ chat Ka ca : ℝ} (hδ : 0 < δ) (hca : 0 < ca)
    (hchat : 0 < chat) (hKa : 0 < Ka) :
    Ka * (Real.exp (-(δ / 4 * (anchorDistance L δ chat Ka ca - 1 - blockDistConst L))) *
      (3 * chat)) ≤ ca / 64 := by
  have hL' : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hX : 0 < 2 ^ 10 * (L : ℝ) ^ 2 * chat * Ka / ca := by positivity
  have h₁ : Real.exp (-(δ / 4 * (anchorDistance L δ chat Ka ca - 1 - blockDistConst L))) ≤
      (2 ^ 10 * (L : ℝ) ^ 2 * chat * Ka / ca)⁻¹ := by
    rw [← Real.exp_log hX, ← Real.exp_neg]
    refine Real.exp_le_exp.2 (neg_le_neg ?_)
    have : δ / 4 * (anchorDistance L δ chat Ka ca - 1 - blockDistConst L) =
        δ / 4 + Real.log (2 ^ 10 * L ^ 2 * chat * Ka / ca) := by
      rw [anchorDistance]
      field_simp
      ring
    rw [this]
    linarith
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h₁ (by positivity)) hKa.le).trans ?_
  have h₂ : Ka * ((2 ^ 10 * (L : ℝ) ^ 2 * chat * Ka / ca)⁻¹ * (3 * chat)) =
      3 * ca / (2 ^ 10 * (L : ℝ) ^ 2) := by
    field_simp
  rw [h₂, div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith [mul_le_mul hL' hL' zero_le_one (by positivity)]

/-! ### The anchors of a kept region -/

namespace Label.AreSmallOld

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
  {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {G : GaugeGroup N}
  {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G}
  {ν : FlowNumbers} {Y₁ Y₂ Y₃ : Finset (C.pi n ℓ.ord_le).Idx} {Z : ℓ.ChainCentre G}
  {χ₁ χ₂ χ₃ : Site C.size → ℝ} {J₁ J₂ J₃ : LinkArgument N C.toScales}

/-- The setting of the first link. -/
local notation "𝔖₃" =>
  firstSetting h𝒳 (StageNumbers.toBoundaryParams 𝔫) hL (CubeGrid.unionSites (C.pi n ℓ.ord_le) Y₃)

/-- The restriction of the reference field to `Y₃^∼`. -/
local notation "U₃" => SupportField.restrict (LocalisedSetting.X 𝔖₃) (ChainCentre.base Z)

variable (h𝒳 hL 𝔫 Y₃ Z) in
/-- **The condition on the field of the move at an anchor `y` of the scale `m`**: the anchor
condition `eq:anchor-move`, `a_m‖𝔄(z)‖ + a_m²‖(∇𝔄)(z)‖ ≤ h` at the sites within `D_a a_m` of `y`,
and the profile `N(𝔄; z) ≤ σ 2^{-(n-m(z))} r_{m(z)}` at every site (Core, the proof of
`prop:membership-moves`, with `σ = ĉc` and `r = ρ₀`), on the set `Y₃^+` of the sites which carry
`𝔄`. -/
structure IsAnchorMove (𝔄 : Form1 N C.size) (m : ℕ) (y : Site C.size) (Da h σ : ℝ) (r : ℕ → ℝ) :
    Prop where
  /-- `eq:anchor-move` -/
  near : ∀ z ∈ (𝔖₃).plusSites, (dinf y z : ℝ) ≤ Da * C.L ^ m →
    unitNorm ((U₃).extend 1).toConfig 𝔄 (C.spacing m) z ≤ h
  /-- The size of the field of a move, layer by layer. -/
  size : ∀ z ∈ (𝔖₃).plusSites,
    unitNorm ((U₃).extend 1).toConfig 𝔄 ((h𝒳.chainNewSeq hL).spacingAt z) z ≤
      σ * 2⁻¹ ^ (n - (h𝒳.chainNewSeq hL).toDomSeq.sc z) * r ((h𝒳.chainNewSeq hL).toDomSeq.sc z)

/-- **The sources of a chain near an anchor** (Core, the proof of `lem:anchor-reaction`): the bound
of the number `𝔫₁(y)` by the anchor condition, by the profile of the layers with the factor
`e^{-¼δ_⋆(D_a - 1 - d_L)}`, and by the remainder of `lem:kept-anchors`(i). -/
theorem nearChainSource_le_of_anchorMove {δ' K𝒵 Da h σ : ℝ} {r : ℕ → ℝ} {𝔄 : Form1 N C.size}
    {m : ℕ} {y : Site C.size} (hδ : 0 ≤ ν.rate) (hK : 0 ≤ K𝒵)
    (hlog : 8 * Real.log C.L ≤ 27 * ν.rate * C.L ^ C.eM) (hr : ∀ i, 0 ≤ r i)
    (hmono : ∀ i j, i ≤ j → j ≤ n → r i ≤ r j)
    (hgrow : ∀ i j, i < j → j ≤ n → r j ≤ 3 / 4 * 2 ^ (j - i) * r i) (hσ : 0 ≤ σ) (hh : 0 ≤ h)
    (hDa : 2 ≤ Da)
    (hlayer : ∀ z, (dinf y z : ℝ) ≤ Da * C.L ^ m → (h𝒳.chainNewSeq hL).toDomSeq.sc z = m)
    (hyZ : y ∉ ℓ.treatedRegion 𝒳) (h𝔄 : h𝒳.IsAnchorMove hL 𝔫 Y₃ Z 𝔄 m y Da h σ r)
    (hfar : ∀ x t, (∀ v ∈ ℓ.treatedRegion 𝒳, t ≤ (h𝒳.chainNewSeq hL).siteDist x v) →
      chainSource h𝒳 hL 𝔫 ν Y₁ Y₂ Y₃ Z χ₁ χ₂ χ₃ J₁ J₂ J₃ x ≤
        h𝒳.moveSource hL 𝔫 ν Y₃ Z 𝔄 x + K𝒵 * Real.exp (-(δ' / 2 * t))) {t : ℝ}
    (ht : ∀ v ∈ ℓ.treatedRegion 𝒳, t ≤ (h𝒳.chainNewSeq hL).siteDist y v) :
    h𝒳.nearChainSource hL 𝔫 ν Y₁ Y₂ Y₃ Z χ₁ χ₂ χ₃ J₁ J₂ J₃ y ≤
      h + Real.exp (-(ν.rate / 4 * (Da - 1 - blockDistConst C.L))) *
          (3 * σ * 2⁻¹ ^ (n - m) * r m) +
        K𝒵 * (Real.exp (δ' / 2 * blockDistConst C.L) * Real.exp (-(δ' / 2 * t))) := by
  have hrm := hr m
  have hLm : (0 : ℝ) < (C.L : ℝ) ^ m := pow_pos (by exact_mod_cast C.L_pos) _
  have hy : (h𝒳.chainNewSeq hL).toDomSeq.sc y = m := hlayer y (by
    simp only [dinf_self, Nat.cast_zero]; positivity)
  have hy' : ℓ.toDomainSeq.toDomSeq.sc y = m := by
    rw [← hy]
    exact (DomainSeq.sc_eq_of_mem_Ω_iff (h𝒳.mem_chainNewSeq_Ω_iff_of_notMem_treatedRegion hyZ)).symm
  have hlog₄ : Real.log 4 ≤ ν.rate / 4 * (27 * C.L ^ C.eM : ℕ) := by
    have h₁ : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    have h₂ : Real.log 2 ≤ Real.log C.L :=
      Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 2 ≤ C.L))
    push_cast
    linarith
  refine (RetainedSmallField.supOn_le_iff (by positivity)).2 fun x hx ↦ ?_
  have hxy : dinf y x ≤ 2 * C.L ^ m := by
    rw [dinf_comm, ← hy']
    exact (dinf_le_d1 x y).trans hx.2
  have hxy' : (dinf y x : ℝ) ≤ Da * C.L ^ m :=
    (by exact_mod_cast hxy : (dinf y x : ℝ) ≤ 2 * C.L ^ m).trans
      (mul_le_mul_of_nonneg_right hDa hLm.le)
  have hd : (h𝒳.chainNewSeq hL).siteDist y x ≤ blockDistConst C.L := by
    refine (DomainSeq.siteDist_le_of_dinf_le _ (c := 2) ?_ (by rwa [hy])).trans_eq ?_
    · have := Nat.le_self_pow (Nat.ne_zero_of_lt C.eM₂_add_two_le) C.L
      omega
    · rw [blockDistConst]; push_cast; ring
  have h₁ := hfar x (t - blockDistConst C.L) fun v hv ↦ by
    have h₂ := ht v hv
    have h₃ := (h𝒳.chainNewSeq hL).siteDist_triangle y x v
    linarith
  have h₂ : h𝒳.moveSource hL 𝔫 ν Y₃ Z 𝔄 x ≤ _ :=
    DomainSeq.decaySup_le_of_near (𝔖₃).Ω_subset hδ hlog₄ hr hmono hgrow hσ
      (h𝒳.sc_le_of_Ω_subset hL fun _ ↦ subset_rfl) (by linarith) hh hlayer hxy' hd
      (fun z hz hyz ↦ by
        have := h𝔄.near z hz hyz
        rwa [← hlayer z hyz] at this) h𝔄.size
  refine h₁.trans (add_le_add h₂ (le_of_eq ?_))
  rw [← Real.exp_add]
  ring_nf

/-- **`lem:anchor-reaction`, the first statement** (Core, `eq:anchor-reaction`): at an anchor `y` of
the scale `m`, outside the union `𝒵` of the treated components,

  `‖k₁(y)^{±1} - 1‖ ≤ (1/32) θ^a_m 2^{-(n-m)} + K_a K_𝒵 e^{½δ'd_L} e^{-½δ' d(y, 𝒵)}`,
  `θ^a_m = c_a c ρ_{0,m}`,

if the field `𝔄` of the move satisfies the anchor condition with the number
`c_mv θ^a_m 4^{-(n-m)}` at the sites within `D_a a_m` of `y`, which lie in the layer `m` of the new
sequence (`hlayer`).

The hypotheses `hfar` and `hk` are the two parts of `lem:kept-anchors`: `hfar` is the conclusion of
`Label.AreSmallOld.chainSource_le_moveSource_add`, with `δ' = min{δ_⋆, δ₅}`, and `hk` that of
`Label.AreSmallOld.anchorBound_thirdGauge`, for `k = k₁(y)`.  The condition `hlog` follows from the
second one of `eq:layer-condition`, as `M_c ≤ M`, and `hgrow` from `lem:factor-field`(i)
(`radius_le_of_sqrt`). -/
theorem anchorBound_of_anchorMove {δ' K𝒵 Ka ca c chat : ℝ} {r : ℕ → ℝ} {𝔄 : Form1 N C.size}
    {m : ℕ} {y : Site C.size} {k : (Matrix (Fin N) (Fin N) ℂ)ˣ} (hδ : 0 < ν.rate)
    (hK : 0 ≤ K𝒵) (hKa : 0 < Ka) (hca : 0 < ca) (hc : 0 ≤ c) (hchat : 0 < chat)
    (hcaK : ca ≤ 2 ^ 10 * C.L ^ 2 * chat * Ka)
    (hlog : 8 * Real.log C.L ≤ 27 * ν.rate * C.L ^ C.eM) (hr : ∀ i, 0 ≤ r i)
    (hmono : ∀ i j, i ≤ j → j ≤ n → r i ≤ r j)
    (hgrow : ∀ i j, i < j → j ≤ n → r j ≤ 3 / 4 * 2 ^ (j - i) * r i)
    (hlayer : ∀ z, (dinf y z : ℝ) ≤ anchorDistance C.L ν.rate chat Ka ca * C.L ^ m →
      (h𝒳.chainNewSeq hL).toDomSeq.sc z = m)
    (hyZ : y ∉ ℓ.treatedRegion 𝒳)
    (h𝔄 : h𝒳.IsAnchorMove hL 𝔫 Y₃ Z 𝔄 m y (anchorDistance C.L ν.rate chat Ka ca)
      (anchorMoveConst Ka * (ca * (c * r m)) * 4⁻¹ ^ (n - m)) (chat * c) r)
    (hfar : ∀ x t, (∀ v ∈ ℓ.treatedRegion 𝒳, t ≤ (h𝒳.chainNewSeq hL).siteDist x v) →
      chainSource h𝒳 hL 𝔫 ν Y₁ Y₂ Y₃ Z χ₁ χ₂ χ₃ J₁ J₂ J₃ x ≤
        h𝒳.moveSource hL 𝔫 ν Y₃ Z 𝔄 x + K𝒵 * Real.exp (-(δ' / 2 * t)))
    (hk : AnchorBound k (Ka * h𝒳.nearChainSource hL 𝔫 ν Y₁ Y₂ Y₃ Z χ₁ χ₂ χ₃ J₁ J₂ J₃ y)) {t : ℝ}
    (ht : ∀ v ∈ ℓ.treatedRegion 𝒳, t ≤ (h𝒳.chainNewSeq hL).siteDist y v) :
    AnchorBound k (1 / 32 * (ca * (c * r m)) * 2⁻¹ ^ (n - m) +
      Ka * K𝒵 * Real.exp (δ' / 2 * blockDistConst C.L) * Real.exp (-(δ' / 2 * t))) := by
  have hrm := hr m
  have hd : (0 : ℝ) ≤ blockDistConst C.L := by rw [blockDistConst]; positivity
  have hmv : 0 ≤ anchorMoveConst Ka := by rw [anchorMoveConst]; positivity
  have h₁ := nearChainSource_le_of_anchorMove hδ.le hK hlog hr hmono hgrow (by positivity)
    (by positivity)
    ((le_add_of_nonneg_left hd).trans (blockDistConst_add_two_le_anchorDistance hδ hca hcaK))
    hlayer hyZ h𝔄 hfar ht
  have h₂ := anchorDistance_exp_le C.L_pos hδ hca hchat hKa
  have h₃ : Ka * (anchorMoveConst Ka * (ca * (c * r m)) * 4⁻¹ ^ (n - m)) ≤
      1 / 64 * (ca * (c * r m)) * 2⁻¹ ^ (n - m) := by
    have : Ka * (anchorMoveConst Ka * (ca * (c * r m)) * 4⁻¹ ^ (n - m)) =
        1 / 64 * (ca * (c * r m)) * 4⁻¹ ^ (n - m) := by
      rw [anchorMoveConst]
      field_simp
    rw [this]
    refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) (by norm_num) _) ?_
    positivity
  have h₄ := mul_le_mul_of_nonneg_right h₂ (by positivity : 0 ≤ c * r m * 2⁻¹ ^ (n - m))
  have h₅ := mul_le_mul_of_nonneg_left h₁ hKa.le
  refine ⟨hk.1.trans (h₅.trans ?_), hk.2.trans (h₅.trans ?_)⟩ <;> linarith

end Label.AreSmallOld

end CoreLean.WilsonLoop

end
