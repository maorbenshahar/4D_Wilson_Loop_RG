module

public import CoreLean.WilsonLoop.Core.BoundaryLayerCutoff
public import CoreLean.WilsonLoop.Core.ChainSourceSupport
public import CoreLean.WilsonLoop.Core.CutSourceSizes

/-!
# The sources of a chain far from the treated components — `lem:kept-anchors`(i)

Core (`Continuum Limit Drafts/BALABAN_CORE.tex`), `lem:kept-anchors`(i), `eq:sources-far`: outside
the union `𝒵` of the treated components the sum `𝔑` of the sources of a chain is that of the move
up to an exponentially small remainder,

  `𝔑(x) ≤ n'_𝔄(x) + K_𝒵 e^{-½δ' d(x, 𝒵)}`, `δ' = min{δ_⋆, δ₅}`,

with the weighted distance `d` of the new sequence.

* The terms of `𝒜°`, `𝒜°₁` and `E°_i` are weighted suprema of quantities which vanish outside `𝒵`
  (`Core/ChainSourceSupport.lean`) and are at most `𝔑 ≤ ϑ₆` in `𝒵`.
* The fields `𝐇₃`, `𝐇'₂`, `𝐇'₁` decay from `𝒵` at the rate `½δ₅` (`Core/ChainFieldDecay.lean`), and
  so do their products with the cut-offs `χ_i`, which live near the boundaries of the domains.

## Main definitions

* `Label.AreSmallOld.moveSource`: the first term `n'_𝔄(x)` of `eq:chain-sources`.
* `chainFarConst`: the number `K_𝒵`.

## Main statements

* `Label.AreSmallOld.chainSource_le_moveSource_add`: `lem:kept-anchors`(i).
* `LocalisedSetting.UnitDecaysFrom.mul_layerCutoff`: the product of a decaying field with a
  cut-off of a chain.
* `Label.AreSmallOld.unitDecaysFrom_firstSetting`, `.unitDecaysFrom_secondSetting`,
  `.unitDecaysFrom_thirdSetting`: the decay stated for the sequences of the walks is one in the
  settings of the three links.

## Implementation notes

The distance `d(x, 𝒵)` enters as in `LocalisedSetting.UnitDecaysFrom`: the bound holds for every
number `t` with `t ≤ d(x, v)` for all `v ∈ 𝒵`.  The bound holds at every site `x`; the Core states
it on `Y₃ ∖ 𝒲₂`.  The decay of the three fields is needed on the sets `S_∂` of the links only
(`LocalisedSetting.boundarySites`), where the cut-offs live.

## References

* Core `lem:kept-anchors`(i), `eq:chain-sources`, `eq:sources-far`, `def:chain-entries`,
  `prop:membership-moves`(ii).
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks CubeGrid LatticeKappa

open scoped Label

variable {N : ℕ}

/-! ### Weighted suprema of quantities with a support -/

/-- **A weighted supremum of a quantity which vanishes outside a set `T`** (Core, the proof of
`lem:kept-anchors`(i)): it is at most `K e^{-ε d(x, T)}`, for a bound `K` of the quantity, a rate
`ε` which is at most that of the supremum, and the weighted distance `d` of a sequence with larger
domains. -/
theorem DomainSeq.decaySup_le_of_support {S : Scales} {e e₁ R R₁ : ℕ} {he : e ≤ S.mT}
    {he₁ : e₁ ≤ S.mT} [NeZero R] [NeZero R₁] {D : DomainSeq S e he R} {D₁ : DomainSeq S e₁ he₁ R₁}
    (hD : ∀ i, D.Ω i ⊆ D₁.Ω i) {ι : Type*} [Finite ι] {P : ι → Prop} {p : ι → Site S.size}
    {f : ι → ℝ} {T : Finset (Site S.size)} {δ ε K t : ℝ} (hε₀ : 0 ≤ ε) (hε : ε ≤ δ) (hK : 0 ≤ K)
    (hf : ∀ i, P i → f i ≠ 0 → p i ∈ T ∧ f i ≤ K) {x : Site S.size}
    (ht : ∀ v ∈ T, t ≤ D₁.siteDist x v) :
    D.decaySup δ P p f x ≤ K * Real.exp (-(ε * t)) := by
  refine (decaySup_le_iff (by positivity)).2 fun i hi ↦ ?_
  rcases eq_or_ne (f i) 0 with h₀ | h₀
  · rw [h₀, mul_zero]
    positivity
  obtain ⟨hT, hfK⟩ := hf i hi h₀
  rw [mul_comm K]
  refine (mul_le_mul_of_nonneg_left hfK (Real.exp_nonneg _)).trans
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) hK)
  have h₁ := (ht _ hT).trans (siteDist_le_of_Ω_subset hD x (p i))
  have h₂ := mul_le_mul_of_nonneg_left h₁ hε₀
  have h₃ := mul_le_mul_of_nonneg_right hε (D.siteDist_nonneg x (p i))
  linarith

namespace LocalisedSetting

variable {S : Scales} {e e' e₁ e₂ R R' R₁ R₂ : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT}
  {he₁ : e₁ ≤ S.mT} {he₂ : e₂ ≤ S.mT} [NeZero R₁] [NeZero R₂]
  {𝔖 : LocalisedSetting he R he' R'} {D₁ : DomainSeq S e₁ he₁ R₁} {D₂ : DomainSeq S e₂ he₂ R₂}
  {V V' T Y₀ : Finset (Site S.size)} {β δ K : ℝ} {U : Config N S.size} {H : Form1 N S.size}

/-- **The decay in two settings with the same units**: the numbers `N(H; z)` and `[H]_β(z)` read the
units at `z` and the set on which the fields are given only. -/
theorem UnitDecaysFrom.congr_setting (h : 𝔖.UnitDecaysFrom D₁ V T β δ K U H) {e₃ e₄ R₃ R₄ : ℕ}
    {he₃ : e₃ ≤ S.mT} {he₄ : e₄ ≤ S.mT} {𝔖' : LocalisedSetting he₃ R₃ he₄ R₄} (hX : 𝔖.X = 𝔖'.X)
    (hsc : ∀ z ∈ V, 𝔖.D.toDomSeq.sc z = 𝔖'.D.toDomSeq.sc z) :
    𝔖'.UnitDecaysFrom D₁ V T β δ K U H := fun z hz t ht ↦ by
  have := h z hz t ht
  simpa only [unitHolder, DomainSeq.spacingAt, hX, hsc z hz] using this

/-- **The product with a cut-off function decays as the field** (Core, the proof of
`lem:kept-anchors`(i)), with the constant `(2 + 16κ)K`, at the sites near which the field decays or
the cut-off function vanishes. -/
theorem UnitDecaysFrom.mul_cutoff {G : GaugeGroup N} (h : 𝔖.UnitDecaysFrom D₁ V T β δ K U H)
    (hU : IsGField G U) {n : ℕ} {κ : ℝ} {χ : Site S.size → ℝ} (hχ : IsUnitCutoff S n κ χ)
    (hn : ∀ z ∈ V', 𝔖.D.toDomSeq.sc z ≤ n) (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1) (hK : 0 ≤ K)
    (hX : ∀ z ∈ V', 𝔖.D.unitCube z ⊆ 𝔖.X) (hV : ∀ z ∈ V', z ∉ V → ∀ x,
      dinf z x ≤ S.L ^ 𝔖.D.toDomSeq.sc z + 1 → χ x = 0) :
    𝔖.UnitDecaysFrom D₁ V' T β δ ((2 + 16 * κ) * K) U (scaleForm (fun y ↦ (χ y : ℂ)) H) := by
  intro z hz t ht
  have hκ := hχ.nonneg
  by_cases hzV : z ∈ V
  · rw [mul_assoc]
    exact (𝔖.unit_scaleForm_le hU hχ (hn z hz) hβ₀ hβ₁ (hX z hz)).trans
      (mul_le_mul_of_nonneg_left (h z hzV t ht) (by positivity))
  · rw [𝔖.unitNorm_add_unitHolder_eq_zero fun μ x hx ↦ by simp [hV z hz hzV x hx]]
    positivity

/-- **The field `χ_i𝐇_i` of a chain** (Core, `def:chain-entries` and the proof of
`lem:kept-anchors`(i)): for a cut-off `χ` at the boundary of a domain `Y°`, whose collar carries the
fields, the product `χH` decays at all sites of `Y'^+` if `H` does on the set `S_∂`, with `18K` for
`K`: at the other sites `χ` vanishes near the site. -/
theorem UnitDecaysFrom.mul_layerCutoff {G : GaugeGroup N} {M₁ n : ℕ}
    (h : 𝔖.UnitDecaysFrom D₁ (𝔖.boundarySites n Y₀) T β δ K U H) (hU : IsGField G U)
    {χ : Site S.size → ℝ} (hχ : IsLayerCutoff S e' M₁ n Y₀ χ) {g : CubeGrid S.size}
    (hX : 𝔖.X = g.enlargeSites 1 Y₀) (hg : 3 * S.L ^ n ≤ g.side) (hY : 𝔖.Y ⊆ Y₀)
    (hn : ∀ z, 𝔖.D.toDomSeq.sc z ≤ n) (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1) (hK : 0 ≤ K) (hL : 11 ≤ S.L)
    (hM₁ : M₁ ≤ S.L ^ e') (hfit : e' + n ≤ S.mT + S.k) (hMc : 16 ≤ S.L ^ e') :
    𝔖.UnitDecaysFrom D₁ 𝔖.plusSites T β δ (18 * K) U (scaleForm (fun y ↦ (χ y : ℂ)) H) := by
  have h₀ : 0 < S.L ^ n := pow_pos S.L_pos _
  have hz₀ {z : Site S.size} (hz : z ∈ 𝔖.plusSites) : z ∈ siteNbhd Y₀ 1 :=
    siteNbhd_mono hY le_rfl (mem_inter.1 hz).2
  have hsc (z) := Nat.pow_le_pow_right S.L_pos (hn z)
  have key := h.mul_cutoff (V' := 𝔖.plusSites) hU (hχ.isUnitCutoff hMc) (fun z _ ↦ hn z) hβ₀ hβ₁ hK
    (fun z hz x hx ↦ ?_) fun z hz hzV x hx ↦ hχ.eq_zero_of_notMem_siteNbhd hL hM₁ hfit fun hxY ↦
      hzV (mem_inter.2 ⟨mem_inter.2 ⟨(mem_inter.1 hz).1, hz₀ hz⟩, ?_⟩)
  · norm_num at key
    exact key
  · obtain ⟨y, hy, hzy⟩ := mem_siteNbhd.1 (hz₀ hz)
    rw [hX]
    refine g.siteNbhd_subset_enlargeSites 1 _ (mem_siteNbhd.2 ⟨y, hy, ?_⟩)
    have h₁ := 𝔖.D.mem_unitCube.1 hx
    have h₂ := dinf_triangle x z y
    have h₃ := hsc z
    omega
  · obtain ⟨y, hy, hxy⟩ := mem_siteNbhd.1 hxY
    refine mem_siteNbhd.2 ⟨y, hy, ?_⟩
    have h₂ := dinf_triangle z x y
    have h₃ := hsc z
    have h₄ : 16 * S.L ^ n ≤ S.L ^ e' * S.L ^ n := Nat.mul_le_mul_right _ hMc
    have h₅ : 6 * S.L ^ e' * S.L ^ n = 5 * S.L ^ e' * S.L ^ n + S.L ^ e' * S.L ^ n := by ring
    omega

/-- **The supremum `n^β_c(x)` of a decaying field** (Core, the proof of `lem:kept-anchors`(i)): at
most `K e^{-ε d(x, T)}`, for a rate `ε` which is at most that of the field and at most `½δ_⋆`. -/
theorem UnitDecaysFrom.fieldSource_le (h : 𝔖.UnitDecaysFrom D₁ 𝔖.plusSites T β δ K U H)
    (hK : 0 ≤ K) {ε ν : ℝ} (hε₀ : 0 ≤ ε) (hε : ε ≤ δ) (hεν : ε ≤ ν / 2)
    (hD₂ : ∀ i, D₂.Ω i ⊆ D₁.Ω i) {x : Site S.size} {t : ℝ} (ht : ∀ v ∈ T, t ≤ D₁.siteDist x v) :
    𝔖.fieldSource D₂ ν β U H x ≤ K * Real.exp (-(ε * t)) :=
  (DomainSeq.decaySup_le_iff (by positivity)).2 fun _ hy ↦
    h.exp_mul_le hK hε₀ hε hεν hD₂ hy ht

/-- The terms of the supremum over the set `S_∂` in `eq:chain-sources` of a decaying field. -/
theorem UnitDecaysFrom.exp_mul_boundarySource_le {n : ℕ}
    (h : 𝔖.UnitDecaysFrom D₁ (𝔖.boundarySites n Y₀) T β δ K U H) (hK : 0 ≤ K) {ε δ₂ : ℝ}
    (hε₀ : 0 ≤ ε) (hε : ε ≤ δ) (hε₂ : ε ≤ δ₂) (hD₂ : ∀ i, D₂.Ω i ⊆ D₁.Ω i) {x : Site S.size} {t : ℝ}
    (ht : ∀ v ∈ T, t ≤ D₁.siteDist x v) (y : Site S.size) :
    Real.exp (-δ₂ * D₂.siteDist x y) * 𝔖.boundarySource n Y₀ U H y ≤ K * Real.exp (-(ε * t)) := by
  unfold boundarySource
  split_ifs with hy
  · exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right unitHolder_nonneg)
      (Real.exp_nonneg _)).trans (h.exp_mul_le hK hε₀ hε hε₂ hD₂ hy ht)
  · rw [mul_zero]
    positivity

end LocalisedSetting

/-- **The number `K_𝒵`** (Core, `lem:kept-anchors`(i)), for the bound `ϑ₆` of `𝔑` and the number
`K_𝐇` of the decay of the three fields.  The Core has `4ϑ₆ + 96C_χK_𝐇`; here `C_χ = 18`
(`LocalisedSetting.unit_scaleForm_le`), and `K_𝐇` bounds the fields `𝐇'₂` and `𝐇'₁` as well. -/
def chainFarConst (ϑ₆ KH : ℝ) : ℝ := 3 * ϑ₆ + 57 * KH

/-! ### The three links -/

namespace Label.AreSmallOld

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
  {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {G : GaugeGroup N}

section Defs

variable (h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳) (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G)
  (ν : FlowNumbers) (Y₁ Y₂ Y₃ : Finset (C.pi n ℓ.ord_le).Idx) (Z : ℓ.ChainCentre G)

/-- The setting of the first link. -/
local notation "𝔖₃" =>
  firstSetting h𝒳 (StageNumbers.toBoundaryParams 𝔫) hL (CubeGrid.unionSites (C.pi n ℓ.ord_le) Y₃)

/-- The setting of the second link. -/
local notation "𝔖₂" =>
  secondSetting h𝒳 (StageNumbers.toBoundaryParams 𝔫) hL (CubeGrid.unionSites (C.pi n ℓ.ord_le) Y₂)

/-- The setting of the third link. -/
local notation "𝔖₁" =>
  thirdSetting h𝒳 (StageNumbers.toBoundaryParams 𝔫) hL (CubeGrid.unionSites (C.pi n ℓ.ord_le) Y₁)

/-- The restriction of the reference field to `Y₃^∼`. -/
local notation "U₃" => SupportField.restrict (LocalisedSetting.X 𝔖₃) (ChainCentre.base Z)

/-- The restriction of the reference field to `Y₂^∼`. -/
local notation "U₂" => SupportField.restrict (LocalisedSetting.X 𝔖₂) (ChainCentre.base Z)

/-- The restriction of the reference field to `Y₁^∼`. -/
local notation "U₁" => SupportField.restrict (LocalisedSetting.X 𝔖₁) (ChainCentre.base Z)

/-- **The supremum `n'_𝔄(x) = sup_y e^{-½δ_⋆ d(x, y)} N(𝔄; y)`** of the field of the move (Core,
`eq:chain-sources`, the first term): over `Y₃^+`, in the units of the new sequence. -/
def moveSource (𝔄 : Form1 N C.size) (x : Site C.size) : ℝ :=
  (𝔖₃).D'.decaySup (ν.rate / 2) (· ∈ (𝔖₃).plusSites) id
    (fun y ↦ unitNorm ((U₃).extend 1).toConfig 𝔄 ((𝔖₃).D.spacingAt y) y) x

variable {h𝒳 hL 𝔫 ν Y₁ Y₂ Y₃ Z} {χ₁ χ₂ χ₃ : Site C.size → ℝ} {J₁ J₂ J₃ : LinkArgument N C.toScales}
  {KH δ₅ ϑ₆ : ℝ}

local notation "𝔑" => chainSource h𝒳 hL 𝔫 ν Y₁ Y₂ Y₃ Z χ₁ χ₂ χ₃ J₁ J₂ J₃

/-- The side `M a_n` of the cubes of `π_n` is at least `3a_n`. -/
private theorem three_mul_le_pi_side : 3 * C.L ^ n ≤ (C.pi n ℓ.ord_le).side := by
  rw [CubeSystem.pi_side]
  exact Nat.mul_le_mul_right _ (C.three_le_L.trans (Nat.le_self_pow
    (by have := C.eM₂_add_two_le; omega) _))

/-- **The three fields with their cut-offs** in `eq:chain-sources` (Core, the proof of
`lem:kept-anchors`(i)): each of the suprema `n^β_{χ_i𝐇_i}(x)` is at most `18K_𝐇 e^{-ε d(x, 𝒵)}`. -/
private theorem fieldSource_layerCutoff_le {𝔖 : LocalisedSetting C.eM_le_mT 27
      𝔫.toBoundaryParams.heMc 27} {Y : Finset (C.pi n ℓ.ord_le).Idx} {χ : Site C.size → ℝ}
    {H : Form1 N C.size} {U : Config N C.size} {ε β : ℝ} (hU : IsGField G U)
    (hX : 𝔖.X = (C.pi n ℓ.ord_le).enlargeSites 1 ((C.pi n ℓ.ord_le).unionSites Y))
    (hY : 𝔖.Y ⊆ (C.pi n ℓ.ord_le).unionSites Y)
    (hD : ∀ i, 𝔖.D.Ω i ⊆ (h𝒳.chainNewSeq hL).Ω i) (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1) (hK : 0 ≤ KH)
    (hχ : IsLayerCutoff C.toScales 𝔫.toBoundaryParams.eMc 𝔫.toBoundaryParams.M₁ n
      ((C.pi n ℓ.ord_le).unionSites Y) χ)
    (h : 𝔖.UnitDecaysFrom (h𝒳.chainNewSeq hL)
      (𝔖.boundarySites n ((C.pi n ℓ.ord_le).unionSites Y)) (ℓ.treatedRegion 𝒳) β (δ₅ / 2) KH U H)
    (hε₀ : 0 ≤ ε) (hε : ε ≤ δ₅ / 2) (hεν : ε ≤ ν.rate / 2)
    {x : Site C.size} {t : ℝ} (ht : ∀ v ∈ ℓ.treatedRegion 𝒳, t ≤ (h𝒳.chainNewSeq hL).siteDist x v) :
    𝔖.fieldSource (𝔖₃).D' ν.rate β U (scaleForm (fun z ↦ (χ z : ℂ)) H) x ≤
      18 * KH * Real.exp (-(ε * t)) := by
  have hMc' : 16 ≤ C.L ^ 𝔫.toBoundaryParams.eMc :=
    le_trans (by omega) (Nat.le_self_pow (Nat.one_le_iff_ne_zero.1 𝔫.one_le_eMc) C.L)
  exact (h.mul_layerCutoff hU hχ hX (three_mul_le_pi_side (ℓ := ℓ)) hY
    (h𝒳.sc_le_of_Ω_subset hL hD) hβ₀ hβ₁ hK
    (by omega) 𝔫.toBoundaryParams.M₁_le
    (by have := 𝔫.toBoundaryParams.heMc; have := ℓ.ord_le; omega) hMc').fieldSource_le
      (by positivity) hε₀ hε hεν (𝔖₃).Ω_subset ht

/-- **`lem:kept-anchors`(i)** (Core, `eq:sources-far`): far from the union `𝒵` of the treated
components the sum of the sources of a chain is that of the move up to an exponentially small
remainder,

  `𝔑(x) ≤ n'_𝔄(x) + K_𝒵 e^{-½δ' d(x, 𝒵)}`, `δ' = min{δ_⋆, δ₅}`, `K_𝒵 = 3ϑ₆ + 57K_𝐇`,

for the weighted distance `d` of the new sequence.  The data of the links are

* the data `J₃` of the first link of `prop:first-configuration`, data `J₂` of the second one with
  the supports of `prop:second-configuration`(i), (ii), and data `J₁` of the third one with those of
  `prop:third-configuration`(i), (ii);
* fields `𝐇₃`, `𝐇'₂`, `𝐇'₁` which decay from `𝒵` on the sets `S_∂` of the links, with the number
  `K_𝐇` and the rate `½δ₅` (`Label.AreSmallOld.unitDecaysFrom_firstField` and the two like it, with
  `unitDecaysFrom_firstSetting` and the two like it);
* cut-offs `χ_i` as in `def:chain-entries`.

The bound `𝔑 ≤ ϑ₆` on `Y₃` is `prop:membership-moves`(ii). -/
theorem chainSource_le_moveSource_add [NeZero N] [CompactSpace G.carrier]
    (hY₁₃ : (C.pi n ℓ.ord_le).enlargeSites 1 ((C.pi n ℓ.ord_le).unionSites Y₁) ⊆
      (C.pi n ℓ.ord_le).unionSites Y₃)
    (hY₂₃ : (C.pi n ℓ.ord_le).enlargeSites 1 ((C.pi n ℓ.ord_le).unionSites Y₂) ⊆
      (C.pi n ℓ.ord_le).unionSites Y₃)
    (hδ : 0 ≤ ν.rate) (hδ₅ : 0 ≤ δ₅) (hβ₀ : 0 ≤ ν.βd) (hβ₁ : ν.βd ≤ 1) (hK : 0 ≤ KH)
    (hϑ₆ : 0 ≤ ϑ₆)
    (hχ₁ : IsLayerCutoff C.toScales 𝔫.toBoundaryParams.eMc 𝔫.toBoundaryParams.M₁ n
      ((C.pi n ℓ.ord_le).unionSites Y₁) χ₁)
    (hχ₂ : IsLayerCutoff C.toScales 𝔫.toBoundaryParams.eMc 𝔫.toBoundaryParams.M₁ n
      ((C.pi n ℓ.ord_le).unionSites Y₂) χ₂)
    (hχ₃ : IsLayerCutoff C.toScales 𝔫.toBoundaryParams.eMc 𝔫.toBoundaryParams.M₁ n
      ((C.pi n ℓ.ord_le).unionSites Y₃) χ₃)
    (hH₃ : (𝔖₃).UnitDecaysFrom (h𝒳.chainNewSeq hL)
      ((𝔖₃).boundarySites n ((C.pi n ℓ.ord_le).unionSites Y₃)) (ℓ.treatedRegion 𝒳) ν.βd (δ₅ / 2) KH
        ((U₃).extend 1).toConfig J₃.outer)
    (hH₂ : (𝔖₂).UnitDecaysFrom (h𝒳.chainNewSeq hL)
      ((𝔖₂).boundarySites n ((C.pi n ℓ.ord_le).unionSites Y₂)) (ℓ.treatedRegion 𝒳) ν.βd (δ₅ / 2) KH
        ((U₂).extend 1).toConfig J₂.outer)
    (hH₁ : (𝔖₁).UnitDecaysFrom (h𝒳.chainNewSeq hL)
      ((𝔖₁).boundarySites n ((C.pi n ℓ.ord_le).unionSites Y₁)) (ℓ.treatedRegion 𝒳) ν.βd (δ₅ / 2) KH
        ((U₁).extend 1).toConfig J₁.outer)
    {R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)} {s : ℝ}
    {z : Finset (C.pi n ℓ.ord_le).Idx → BoxPairCentre C n G} {B : FlowBase N C.toScales}
    {𝔄 H₃ : Form1 N C.size} (hJ₃ : J₃ = ℓ.firstLinkArgument P 𝒳 𝔫 R s z B 𝔄 H₃) {K₂ ς : ℝ}
    {h h₀ : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    (hJ₂ : h𝒳.IsSecondSource hL 𝔫 ν Y₂ Z K₂ ς J₂ h h₀)
    {χ : Finset (C.pi n ℓ.ord_le).Idx → Site C.size → ℝ}
    (hχ : ∀ X ∈ 𝒳, ∀ x, χ X x ≠ 0 → ∃ z ∈ ℓ.stageCells P.toOperationParams X,
      dinf x z ≤ 2 * C.L ^ ℓ.toDomainSeq.toDomSeq.sc z)
    (hJ₁ : h𝒳.IsThirdSourceSupport hL 𝔫 Y₁ χ J₁)
    (h𝔑 : ∀ y ∈ (C.pi n ℓ.ord_le).unionSites Y₃, 𝔑 y ≤ ϑ₆) {x : Site C.size} {t : ℝ}
    (ht : ∀ v ∈ ℓ.treatedRegion 𝒳, t ≤ (h𝒳.chainNewSeq hL).siteDist x v) :
    𝔑 x ≤ h𝒳.moveSource hL 𝔫 ν Y₃ Z 𝔄 x +
      chainFarConst ϑ₆ KH * Real.exp (-(min ν.rate δ₅ / 2 * t)) := by
  have hε₀ : 0 ≤ min ν.rate δ₅ / 2 := by positivity
  have hε : min ν.rate δ₅ / 2 ≤ δ₅ / 2 := by linarith [min_le_right ν.rate δ₅]
  have hεν : min ν.rate δ₅ / 2 ≤ ν.rate / 2 := by linarith [min_le_left ν.rate δ₅]
  have hD₂ (i) : (𝔖₂).D.Ω i ⊆ (h𝒳.chainNewSeq hL).Ω i := chainOldΩ_subset_chainNewΩ i
  have hD₁ (i) : (𝔖₁).D.Ω i ⊆ (h𝒳.chainNewSeq hL).Ω i :=
    (h𝒳.Ω_subset_chainOldΩ i).trans (chainOldΩ_subset_chainNewΩ i)
  have hsub₂ := ((C.pi n ℓ.ord_le).subset_enlargeSites 1 _).trans hY₂₃
  have hsub₁ := ((C.pi n ℓ.ord_le).subset_enlargeSites 1 _).trans hY₁₃
  -- the fields with their cut-offs
  have a₃ := fieldSource_layerCutoff_le (𝔖 := 𝔖₃) (Y₃ := Y₃) (ν := ν)
    (U := ((U₃).extend 1).toConfig) (fun μ x ↦ Subtype.prop _) rfl
    subset_rfl (fun _ ↦ subset_rfl) hβ₀ hβ₁ hK hχ₃ hH₃ hε₀ hε hεν ht
  have a₂ := fieldSource_layerCutoff_le (𝔖 := 𝔖₂) (Y₃ := Y₃) (ν := ν)
    (U := ((U₂).extend 1).toConfig) (fun μ x ↦ Subtype.prop _) rfl
    sdiff_subset hD₂ hβ₀ hβ₁ hK hχ₂ hH₂ hε₀ hε hεν ht
  have a₁ := fieldSource_layerCutoff_le (𝔖 := 𝔖₁) (Y₃ := Y₃) (ν := ν)
    (U := ((U₁).extend 1).toConfig) (fun μ x ↦ Subtype.prop _) rfl
    sdiff_subset hD₁ hβ₀ hβ₁ hK hχ₁ hH₁ hε₀ hε hεν ht
  have hs (y) := suprema_le_chainSource (h𝒳 := h𝒳) (hL := hL) (𝔫 := 𝔫) (ν := ν) (Y₁ := Y₁)
    (Y₂ := Y₂) (Y₃ := Y₃) (Z := Z) (χ₁ := χ₁) (χ₂ := χ₂) (χ₃ := χ₃) (J₁ := J₁) (J₂ := J₂)
    (J₃ := J₃) y
  -- the inner forms
  have b₂ : (𝔖₂).fieldSource (𝔖₃).D' ν.rate ν.βd ((U₂).extend 1).toConfig J₂.inner x ≤
      ϑ₆ * Real.exp (-(min ν.rate δ₅ / 2 * t)) :=
    DomainSeq.decaySup_le_of_support (𝔖₃).Ω_subset hε₀ hεν hϑ₆ (fun y hy hne ↦
      ⟨by_contra fun hyZ ↦ hne (hJ₂.unit_inner_eq_zero hyZ),
        (DomainSeq.le_decaySup_self (P := (· ∈ (𝔖₂).plusSites)) (p := id) hy).trans
          ((hs y).2.2.1.trans (h𝔑 y (hY₂₃ (mem_inter.1 hy).1)))⟩) ht
  have b₁ : (𝔖₁).fieldSource (𝔖₃).D' ν.rate ν.βd ((U₁).extend 1).toConfig J₁.inner x ≤
      ϑ₆ * Real.exp (-(min ν.rate δ₅ / 2 * t)) :=
    DomainSeq.decaySup_le_of_support (𝔖₃).Ω_subset hε₀ hεν hϑ₆ (fun y hy hne ↦
      ⟨by_contra fun hyZ ↦ hne (hJ₁.unit_inner_eq_zero hχ hyZ),
        (DomainSeq.le_decaySup_self (P := (· ∈ (𝔖₁).plusSites)) (p := id) hy).trans
          ((hs y).2.2.2.1.trans (h𝔑 y (hY₁₃ (mem_inter.1 hy).1)))⟩) ht
  -- the functions `E°_i`
  have b₀ : (𝔖₃).D'.decaySup (ν.rate / 2) (fun _ ↦ True)
      (fun c : (i : Fin (C.k + 1)) × (Fin 4 × Site (C.cellNum i)) ↦
        (C.cells c.1 (Fin.is_le c.1)).centre c.2.2)
      (fun c ↦ (𝔖₃).exponentSource J₃.exponent c + (𝔖₂).exponentSource J₂.exponent c +
        (𝔖₁).exponentSource J₁.exponent c) x ≤ ϑ₆ * Real.exp (-(min ν.rate δ₅ / 2 * t)) := by
    refine DomainSeq.decaySup_le_of_support (𝔖₃).Ω_subset hε₀ hεν hϑ₆ (fun c _ hne ↦ ?_) ht
    have hc : (C.cells c.1 (Fin.is_le c.1)).centre c.2.2 ∈ ℓ.treatedRegion 𝒳 ∧
        (C.cells c.1 (Fin.is_le c.1)).centre c.2.2 ∈ (C.pi n ℓ.ord_le).unionSites Y₃ := by
      by_contra hc
      refine hne ?_
      have e₃ : (𝔖₃).exponentSource J₃.exponent c = 0 := by
        refine ite_eq_right_iff.2 fun hb ↦ norm_eq_zero.2 (by_contra fun hE ↦ hc ⟨?_,
          (Scales.mem_bondsWithin.1 hb.2).1⟩)
        rw [hJ₃] at hE
        exact h𝒳.centre_mem_treatedRegion_of_firstExponent_ne_zero
          (le_of_mem_layerBonds_newSeqOn hb.1) hE
      have e₂ : (𝔖₂).exponentSource J₂.exponent c = 0 :=
        ite_eq_right_iff.2 fun hb ↦ norm_eq_zero.2 (by_contra fun hE ↦ hc
          ⟨hJ₂.centre_mem_treatedRegion hb.1 hb.2 hE,
            hsub₂ (mem_sdiff.1 (Scales.mem_bondsWithin.1 hb.2).1).1⟩)
      have e₁ : (𝔖₁).exponentSource J₁.exponent c = 0 :=
        ite_eq_right_iff.2 fun hb ↦ norm_eq_zero.2 (by_contra fun hE ↦ hc
          ⟨hJ₁.centre_mem_treatedRegion hχ hb.1 hb.2 hE,
            hsub₁ (mem_sdiff.1 (Scales.mem_bondsWithin.1 hb.2).1).1⟩)
      rw [e₃, e₂, e₁, add_zero, add_zero]
    exact ⟨hc.1, (DomainSeq.le_decaySup_self (P := fun _ ↦ True) (i := c)
      (p := fun c : (i : Fin (C.k + 1)) × (Fin 4 × Site (C.cellNum i)) ↦
        (C.cells c.1 (Fin.is_le c.1)).centre c.2.2) trivial).trans
          ((hs _).2.2.2.2.2.trans (h𝔑 _ hc.2))⟩
  -- the fields at the boundaries
  have a₀ : (𝔖₃).D'.decaySup (ν.rate / 2) (fun _ ↦ True) id
      (fun y ↦ (𝔖₃).boundarySource n ((C.pi n ℓ.ord_le).unionSites Y₃)
          ((U₃).extend 1).toConfig J₃.outer y +
        (𝔖₂).boundarySource n ((C.pi n ℓ.ord_le).unionSites Y₂)
          ((U₂).extend 1).toConfig J₂.outer y +
        (𝔖₁).boundarySource n ((C.pi n ℓ.ord_le).unionSites Y₁)
          ((U₁).extend 1).toConfig J₁.outer y) x ≤
        3 * (KH * Real.exp (-(min ν.rate δ₅ / 2 * t))) := by
    refine (DomainSeq.decaySup_le_iff (by positivity)).2 fun y _ ↦ ?_
    have c₃ := hH₃.exp_mul_boundarySource_le hK hε₀ hε hεν (𝔖₃).Ω_subset ht y
    have c₂ := hH₂.exp_mul_boundarySource_le hK hε₀ hε hεν (𝔖₃).Ω_subset ht y
    have c₁ := hH₁.exp_mul_boundarySource_le hK hε₀ hε hεν (𝔖₃).Ω_subset ht y
    rw [mul_add, mul_add]
    simp only [id]
    linarith
  have hmove : (𝔖₃).D'.decaySup (ν.rate / 2) (· ∈ (𝔖₃).plusSites) id
      (fun y ↦ unitNorm ((U₃).extend 1).toConfig J₃.fluctuation ((𝔖₃).D.spacingAt y) y) x =
        h𝒳.moveSource hL 𝔫 ν Y₃ Z 𝔄 x := by rw [hJ₃]; rfl
  unfold chainSource chainFarConst
  linarith

end Defs

/-! ### The decay in the settings of the links -/

section Transfer

variable {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳} {hL : 28 ≤ C.L} {𝔟 : BoundaryParams C G}
  {Y : Finset (C.pi n ℓ.ord_le).Idx} {V T : Finset (Site C.size)} {β δ K : ℝ} {U : Config N C.size}
  {H : Form1 N C.size} {e e' eW R R' : ℕ} {he : e ≤ C.mT} {he' : e' ≤ C.mT}
  {𝔖 : LocalisedSetting (S := C.toScales) he R he' R'}

/-- **The decay of `𝐇₃` in the setting of the first link**, from the one stated for the new sequence
with the block size of the walks (`Label.AreSmallOld.unitDecaysFrom_firstField`), which has the same
domains and hence the same units. -/
theorem unitDecaysFrom_firstSetting {hw : eW ≤ C.eM}
    (h : 𝔖.UnitDecaysFrom (h𝒳.chainNewSeq hL) V T β δ K U H)
    (hΩ : 𝔖.D.Ω = newWalkSeq[h𝒳, hL, hw].Ω)
    (hX : 𝔖.X = (C.pi n ℓ.ord_le).enlargeSites 1 ((C.pi n ℓ.ord_le).unionSites Y)) :
    (h𝒳.firstSetting 𝔟 hL ((C.pi n ℓ.ord_le).unionSites Y)).UnitDecaysFrom (h𝒳.chainNewSeq hL) V T
      β δ K U H :=
  h.congr_setting hX fun z _ ↦ DomainSeq.sc_eq_of_mem_Ω_iff fun j ↦ by rw [hΩ]; rfl

/-- **The decay of `𝐇'₁` in the setting of the third link**, from the one stated for the sequence of
the label with the block size of the walks (`Label.AreSmallOld.unitDecaysFrom_thirdField`). -/
theorem unitDecaysFrom_thirdSetting (h : 𝔖.UnitDecaysFrom (h𝒳.chainNewSeq hL) V T β δ K U H)
    (hΩ : 𝔖.D.Ω = ℓ.toDomainSeq.Ω)
    (hX : 𝔖.X = (C.pi n ℓ.ord_le).enlargeSites 1 ((C.pi n ℓ.ord_le).unionSites Y)) :
    (h𝒳.thirdSetting 𝔟 hL ((C.pi n ℓ.ord_le).unionSites Y)).UnitDecaysFrom (h𝒳.chainNewSeq hL) V T
      β δ K U H :=
  h.congr_setting hX fun z _ ↦ DomainSeq.sc_eq_of_mem_Ω_iff fun j ↦ by rw [hΩ]; rfl

/-- **The set `S_∂` of the second link is far from `𝒲₂`** (Core, `def:chain-pair`): the domain `Y₂`
is a union of cubes which contains a component of `𝒳` or is disjoint from it. -/
theorem notMem_siteNbhd_chainNbhd_of_mem_boundarySites (hY : Cubes.IsUnionOfComponents 𝒳 Y)
    {z : Site C.size}
    (hz : z ∈ (h𝒳.secondSetting 𝔟 hL ((C.pi n ℓ.ord_le).unionSites Y)).boundarySites n
      ((C.pi n ℓ.ord_le).unionSites Y)) :
    z ∉ siteNbhd (ℓ.chainNbhd P.toOperationParams 𝒳 2)
      (4 * (C.L ^ 𝔟.eMc * C.L ^ P.oldOrder n)) := by
  intro hW
  obtain ⟨w, hw, hzw⟩ := mem_siteNbhd.1 hW
  obtain ⟨X, hX, hwX⟩ := mem_chainNbhd.1 hw
  have hA := (h𝒳 X hX).isActive
  have hwΛ : w ∈ ℓ.treatedBox P.toOperationParams X := oldNbhd_mono (Nat.zero_le 4)
    ((h𝒳 X hX).oldNbhd_subset_oldNbhd le_rfl hA.oldOrder_lt_baseOrder
      (by have := hA.baseOrder_add_one_lt; omega) (by norm_num) hwX)
  obtain ⟨hz₁, hz₂⟩ := mem_inter.1 hz
  obtain ⟨y₀, hy₀, hzy₀⟩ := mem_siteNbhd.1 (mem_inter.1 hz₁).2
  obtain ⟨y₁, hy₁, hzy₁⟩ := mem_siteNbhd.1 hz₂
  -- a site outside `X` within `6M_c a_n` of `z`
  obtain ⟨y, hyX, hzy⟩ : ∃ y ∉ (C.pi n ℓ.ord_le).unionSites X,
      dinf z y ≤ 6 * C.L ^ 𝔟.eMc * C.L ^ n := by
    by_cases hXY : y₀ ∈ (C.pi n ℓ.ord_le).unionSites X
    · exact ⟨y₁, fun h ↦ mem_compl.1 hy₁
        (CubeGrid.unionSites_mono (hY.subset_of_mem_unionSites hX hXY hy₀) h), hzy₁⟩
    · exact ⟨y₀, hXY, hzy₀.trans (Nat.mul_pos (Nat.mul_pos (by norm_num)
        (pow_pos C.L_pos _)) (pow_pos C.L_pos _))⟩
  have h₁ := (h𝒳 X hX).distGE_treatedBox_compl w hwΛ y (mem_compl.2 hyX)
  have h₂ := dinf_triangle w z y
  rw [dinf_comm w z] at h₂
  have h₃ : C.L ^ 𝔟.eMc * C.L ^ P.oldOrder n ≤ C.L ^ 𝔟.eMc * C.L ^ n :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right C.L_pos (P.oldOrder_le n))
  have h₄ : C.L ^ 𝔟.eMc * C.L ^ n < C.M * C.R n * C.L ^ n := by
    refine Nat.mul_lt_mul_of_pos_right (lt_of_lt_of_le (Nat.pow_lt_pow_right C.one_lt_L
      (by have := 𝔟.eMc_add_two_le; omega : 𝔟.eMc < C.eM)) (Nat.le_mul_of_pos_right _ ?_))
      (pow_pos C.L_pos _)
    simp [CubeSystem.R, C.L_pos]
  have h₅ : 6 * C.L ^ 𝔟.eMc * C.L ^ n = 6 * (C.L ^ 𝔟.eMc * C.L ^ n) := by ring
  omega

/-- **The decay of `𝐇'₂` in the setting of the second link**, from the one stated for the outer part
of the cut sequence with the block size of the walks
(`Label.AreSmallOld.unitDecaysFrom_secondField`): on the set `S_∂` its units are those of the old
sequence, as this set is far from `𝒲₂`. -/
theorem unitDecaysFrom_secondSetting (hY : Cubes.IsUnionOfComponents 𝒳 Y) {hw : eW ≤ 𝔟.eMc}
    (h : 𝔖.UnitDecaysFrom (h𝒳.chainNewSeq hL)
      ((h𝒳.secondSetting 𝔟 hL ((C.pi n ℓ.ord_le).unionSites Y)).boundarySites n
        ((C.pi n ℓ.ord_le).unionSites Y)) T β δ K U H)
    (hΩ : 𝔖.D.Ω = outerWalkSeq[h𝒳, hL, 𝔟, hw].Ω)
    (hX : 𝔖.X = (C.pi n ℓ.ord_le).enlargeSites 1 ((C.pi n ℓ.ord_le).unionSites Y)) :
    (h𝒳.secondSetting 𝔟 hL ((C.pi n ℓ.ord_le).unionSites Y)).UnitDecaysFrom (h𝒳.chainNewSeq hL)
      ((h𝒳.secondSetting 𝔟 hL ((C.pi n ℓ.ord_le).unionSites Y)).boundarySites n
        ((C.pi n ℓ.ord_le).unionSites Y)) T β δ K U H :=
  h.congr_setting hX fun z hz ↦ (DomainSeq.sc_eq_of_mem_Ω_iff fun j ↦ by rw [hΩ]; rfl).trans
    (h𝒳.sc_chainOuterSeq_eq_of_notMem_siteNbhd 𝔟 hL
      (notMem_siteNbhd_chainNbhd_of_mem_boundarySites hY hz))

end Transfer

end Label.AreSmallOld

end CoreLean.WilsonLoop

end
