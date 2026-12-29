module

public import CoreLean.WilsonLoop.Core.ChainExcessRefinedBounds
public import CoreLean.WilsonLoop.Core.ChainSourceSupport

/-!
# Source inputs for membership over moves of a base

Core `prop:membership-moves`(ii),(iii). The sizes use the actual suprema
of `eq:second-smallness` and `prop:third-configuration`. In the component
estimate the box distance is measured in units of the last layer.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks CubeGrid RetainedSmallField

variable {N : ℕ}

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

variable {T : ChainStageData ℓ} {p : MoveExcessParams} {x : Site C.size}

local notation "πₙ" => CubeSystem.pi C n (Label.ord_le ℓ)
local notation "𝔑₂" => earlyChainSource h𝒳 hL 𝔫 ν Y₁ Y₂ Y₃ Z χ₁ χ₂ χ₃ J₁ J₂ J₃
local notation "𝔅" => stageBoxSource h𝒳 hL 𝔫 ν Y₁ Y₃ T
local notation "𝔏" => lateChainSource h𝒳 hL 𝔫 ν Y₁ Y₃ Z χ₁ J₁ T p
local notation "𝕊" => refinedSources h𝒳 hL 𝔫 ν Y₁ Y₂ Y₃ Z χ₁ χ₂ χ₃ J₁ J₂ J₃ T p
local notation "Moves" => HasMoveSources h𝒳 hL 𝔫 ν Y₁ Y₂ Y₃ Z χ₁ χ₂ χ₃ J₁ J₂ J₃ r ν₁

/-- The profile of the layers is at most the radius `ρ_{0,n}` (Core, the proof of
`prop:membership-moves`), as the radii increase with the scale. -/
theorem layerProfile_le_radius (h : HasMoveProfile C n ν.rate r) (y : Site C.size) :
    (Dₙ).layerProfile n r y ≤ r n :=
  (mul_le_of_le_one_left (h.nonneg _) (pow_le_one₀ (by norm_num) (by norm_num))).trans
    (h.mono _ _ (h𝒳.sc_le_of_Ω_subset hL (D := Dₙ) (fun _ ↦ subset_rfl) y) le_rfl)

variable (h𝒳 hL 𝔫 ν Y₂ Y₃ Z J₂ J₃) in
/-- Core `eq:second-smallness`. The box term `e` is `(C₂₄ + C₂₅) M⁷ ε`. -/
def chainSecondSize (t τ tΛ e : ℝ) : ℝ :=
  t + τ + tΛ +
    supOn (· ∈ (𝔖₃).Y) (fun y ↦ (𝔖₃).weightedUnitNorm ν.rate ((U₃).extend 1).toConfig
      J₃.fluctuation y + (𝔖₃).unitNormOn ((𝔖₃).boundarySites n (𝔖₃).Y)
        ν.rate ((U₃).extend 1).toConfig J₃.outer y) +
    supOn (· ∈ (𝔖₂).Y) ((𝔖₂).unitNormOn ((𝔖₂).boundarySites n ((πₙ).unionSites Y₂))
      ν.rate ((U₂).extend 1).toConfig J₂.outer) + e

variable (h𝒳 hL 𝔫 ν Y₁ Y₂ Z) in
/-- Core `prop:third-configuration`, `s_h` on the ten-unit collar. -/
def collarSource (Λ : LinkObjects N C.toScales G) : ℝ :=
  supOn (fun y ↦ y ∈ (𝔖₁).Y ∧ y ∈ siteNbhd (ℓ.chainNbhd P.toOperationParams 𝒳 2)
    (10 * C.L ^ 𝔫.toBoundaryParams.eMc * C.L ^ P.oldOrder n))
    ((𝔖₂).linkSource ν.rate ν.βd ((U₂).extend 1).toConfig Λ.move Λ.exponent)

variable (ℓ P 𝒳 Y₁) in
open Classical in
/-- Core `prop:third-configuration`, including the convention of zero for
`r'_h` when the domain contains no treated component. -/
def chainThirdSize (ς s ω δ : ℝ) : ℝ :=
  if ∃ X ∈ 𝒳, X ⊆ Y₁ then ς * C.spacing (P.oldOrder n) / C.spacing n + s + ω + δ else 0

private theorem boundary_le {𝔖 : LocalisedSetting C.eM_le_mT 27 𝔫.toBoundaryParams.heMc 27}
    {Y : Finset (C.pi n ℓ.ord_le).Idx} {χ : Site C.size → ℝ} {A : Form1 N C.size}
    {U : Config N C.size}
    (h : h𝒳.BoundaryProfile hL 𝔫 ν r ν₁ Y 𝔖 U χ A)
    (hp : HasMoveProfile C n ν.rate r) (hv : ν₁ ≤ 6) (y : Site C.size) :
    𝔖.unitNormOn (𝔖.boundarySites n ((πₙ).unionSites Y)) ν.rate U A y ≤ r n := by
  refine (LocalisedSetting.unitNormOn_le_iff (hp.nonneg n)).2 fun z hz ↦ ?_
  have hb := h.le_of_mem_boundarySites hz
  have hn : 0 ≤ (Dₙ).layerProfile n r z := mul_nonneg (by positivity) (hp.nonneg _)
  have hu := (le_add_of_nonneg_right LocalisedSetting.unitHolder_nonneg).trans hb
  exact (mul_le_of_le_one_left (unitNorm_nonneg (𝔖.D.spacingAt_pos z).le)
    (Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.2 hp.rate) (𝔖.D'.siteDist_nonneg _ _)))).trans
    (hu.trans ((mul_le_of_le_one_left hn (by linarith only [hv])).trans
      (layerProfile_le_radius hp z)))

/-- The weighted boundary supremum in `eq:third-smallness` at every site,
including sites of the one-step enlargement, by `eq:boundary-field-condition`. -/
theorem BoundaryProfile.unitNormOn_le
    {𝔖 : LocalisedSetting C.eM_le_mT 27 𝔫.toBoundaryParams.heMc 27}
    {Y : Finset (C.pi n ℓ.ord_le).Idx} {χ : Site C.size → ℝ} {A : Form1 N C.size}
    {U : Config N C.size}
    (h : h𝒳.BoundaryProfile hL 𝔫 ν r ν₁ Y 𝔖 U χ A)
    (hp : HasMoveProfile C n ν.rate r) (hv : ν₁ ≤ 6) (y : Site C.size) :
    𝔖.unitNormOn (𝔖.boundarySites n ((πₙ).unionSites Y)) ν.rate U A y ≤ r n :=
  boundary_le h hp hv y

variable {t τ tΛ e K ρ₁ : ℝ} {Λ : LinkObjects N C.toScales G}

local notation "ς" => chainSecondSize h𝒳 hL 𝔫 ν Y₂ Y₃ Z J₂ J₃ t τ tΛ e
local notation "sₕ" => collarSource h𝒳 hL 𝔫 ν Y₁ Y₂ Z Λ

/-- **The number `ς` of `eq:second-smallness` in terms of the radius** (Core, the proofs of
`prop:membership-moves` and `prop:boundary-fields`): the field of the move and the boundary field of
the first link are at most `ρ_{0,n}` each, and so is the boundary field of the second link. -/
theorem HasMoveSources.chainSecondSize_le_add (h : Moves) (hv : ν₁ ≤ 6) :
    ς ≤ t + τ + tΛ + 3 * r n + e := by
  have hr := h.profile.nonneg n
  unfold chainSecondSize
  suffices H : ∀ y ∈ (𝔖₃).Y, (𝔖₃).weightedUnitNorm ν.rate ((U₃).extend 1).toConfig
      J₃.fluctuation y + (𝔖₃).unitNormOn ((𝔖₃).boundarySites n (𝔖₃).Y)
        ν.rate ((U₃).extend 1).toConfig J₃.outer y ≤ r n + r n by
    linarith only [(supOn_le_iff (add_nonneg hr hr)).2 H, (supOn_le_iff hr).2
      fun y (_ : y ∈ (𝔖₂).Y) ↦ boundary_le h.second h.profile hv y]
  intro y _
  refine add_le_add ?_ (boundary_le h.first h.profile hv y)
  have hpr : 0 ≤ (Dₙ).layerProfile n r y := mul_nonneg (by positivity) (h.profile.nonneg _)
  refine le_trans ?_ ((h.move y).trans ((mul_le_of_le_one_left hpr
    (by linarith only [hv])).trans (layerProfile_le_radius h.profile y)))
  refine (LocalisedSetting.weightedUnitNorm_le_iff (DomainSeq.decaySup_nonneg
    fun z ↦ unitNorm_nonneg ((𝔖₃).D.spacingAt_pos z).le)).2 fun z hz ↦ ?_
  refine (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_)
    (unitNorm_nonneg ((𝔖₃).D.spacingAt_pos z).le)).trans
    (DomainSeq.exp_mul_le_decaySup (p := id) (i := z)
      (f := fun w ↦ unitNorm ((U₃).extend 1).toConfig J₃.fluctuation
        ((𝔖₃).D.spacingAt w) w) hz)
  simp only [id]
  have := mul_nonneg h.profile.rate ((𝔖₃).D'.siteDist_nonneg y z)
  linarith

/-- **The number `ς` of `eq:second-smallness` is small** (Core, the proof of
`prop:membership-moves`): it is at most a multiple of `Mt + τ₀ + M⁷(ρ_{0,n} + ρ_{1,n})`, by the
bounds of the move and of the boundary fields of the first two links. -/
theorem HasMoveSources.chainSecondSize_le (h : Moves) (hv : ν₁ ≤ 6) (hK : 1 ≤ K) (ht : 0 ≤ t)
    (hτ : 0 ≤ τ) (hρ : 0 ≤ ρ₁) (hΛ : tΛ ≤ (K - 1) * (C.M * t))
    (hb : e ≤ (K - 3) * (C.M ^ 7 * (r n + ρ₁))) :
    ς ≤ K * (C.M * t + τ + C.M ^ 7 * (r n + ρ₁)) := by
  have hM : (1 : ℝ) ≤ C.M := by exact_mod_cast (pow_pos C.L_pos _ : 0 < C.M)
  have hr := h.profile.nonneg n
  have hm : 3 * r n ≤ 3 * (C.M ^ 7 * (r n + ρ₁)) := by
    gcongr
    exact (le_add_of_nonneg_right hρ).trans
      (le_mul_of_one_le_left (add_nonneg hr hρ) (one_le_pow₀ hM))
  linarith only [h.chainSecondSize_le_add (t := t) (τ := τ) (tΛ := tΛ) (e := e) hv, hΛ, hb, hm,
    le_mul_of_one_le_left ht hM, le_mul_of_one_le_left hτ hK]

/-- `MoveSizes` from `eq:second-smallness`, the box and reference bounds,
and the second-link estimate restricted to the collar in `prop:membership-moves`. -/
theorem HasMoveSources.moveSizes (h : Moves) (hv : ν₁ ≤ 6)
    (hK : 4 ≤ K) (ht : 0 ≤ t) (hτ : 0 ≤ τ) (htΛ : 0 ≤ tΛ) (he : 0 ≤ e)
    (hρ : 0 ≤ ρ₁) (hw : 0 ≤ p.ω) (hd : 0 ≤ p.δ') (hq : 0 ≤ p.q)
    (hΛ : tΛ ≤ (K - 1) * (C.M * t)) (hb : e ≤ (K - 3) * (C.M ^ 7 * (r n + ρ₁)))
    (hs : ∀ y ∈ (𝔖₁).Y, y ∈ siteNbhd (ℓ.chainNbhd P.toOperationParams 𝒳 2)
      (10 * C.L ^ 𝔫.toBoundaryParams.eMc * C.L ^ P.oldOrder n) →
      (𝔖₂).linkSource ν.rate ν.βd ((U₂).extend 1).toConfig Λ.move Λ.exponent y ≤
        K * (r n + C.M * ς)) :
    MoveSizes C.M t τ (r n) ρ₁ p.ω p.δ' p.q K ς
      (chainThirdSize ℓ P 𝒳 Y₁ ς sₕ p.ω p.δ') := by
  have hM : (1 : ℝ) ≤ C.M := by exact_mod_cast (pow_pos C.L_pos _ : 0 < C.M)
  have hr := h.profile.nonneg n
  have hk : 0 ≤ K := by linarith
  have hς : 0 ≤ ς := add_nonneg (add_nonneg (add_nonneg (by positivity)
    (supOn_nonneg fun _ ↦ add_nonneg LocalisedSetting.weightedUnitNorm_nonneg
      LocalisedSetting.unitNormOn_nonneg))
    (supOn_nonneg fun _ ↦ LocalisedSetting.unitNormOn_nonneg)) he
  have hs₀ : 0 ≤ sₕ := supOn_nonneg fun _ ↦ LocalisedSetting.linkSource_nonneg
  have ha := C.spacing_pos (P.oldOrder n)
  have hn := C.spacing_pos n
  refine ⟨hM, hk, ht, hτ, hr, hρ, hw, hd, hq, hς, ?_, ?_, ?_⟩
  · unfold chainThirdSize
    split <;> positivity
  · exact h.chainSecondSize_le hv (by linarith) ht hτ hρ hΛ hb
  · have hsh : sₕ ≤ K * (r n + C.M * ς) :=
      (supOn_le_iff (by positivity)).2 fun y hy ↦ hs y hy.1 hy.2
    unfold chainThirdSize
    split
    · have ha'' : ς * C.spacing (P.oldOrder n) / C.spacing n ≤ ς :=
        (div_le_iff₀ hn).2 (mul_le_mul_of_nonneg_left (C.spacing_monotone (P.oldOrder_le n)) hς)
      gcongr
    · positivity

/-- Core `prop:membership-moves`(iii). Every site in the two-unit neighbourhood
sees the third boundary through at least `(R_n-1)M` units of the first distance. -/
theorem thirdBoundary_distance (hY : Cubes.IsUnionOfComponents 𝒳 Y₁)
    (hx : x ∈ (𝔖₁).Y) (ht : x ∈ ℓ.treatedRegion 𝒳) (ho : x ∉ ℓ.Ω n)
    {y : Site C.size} (hy : d1 y x ≤ 2 * C.L ^ ℓ.toDomainSeq.toDomSeq.sc x)
    (v : Site C.size) (hv : v ∈ (𝔖₁).boundarySites n ((πₙ).unionSites Y₁)) :
    (C.R n - 1 : ℝ) * C.M ≤ (𝔖₃).D'.siteDist y v := by
  obtain ⟨X, hX, hxX⟩ := mem_treatedRegion.1 ht
  have H := h𝒳 X hX
  have h₀ := H.oldOrder_lt
  have hs := H.sdiff_Ω (n - 1) (by omega) (by omega)
  rw [Nat.sub_add_cancel (by omega)] at hs
  have hx₈ : x ∈ ℓ.oldNbhd X (n - 1) 8 := by rw [← hs]; exact mem_sdiff.2 ⟨hxX, ho⟩
  obtain ⟨w, hw, hvw⟩ := mem_siteNbhd.1 (mem_inter.1 hv).2
  have hw' : w ∉ ℓ.oldNbhd X (n - 1) 10 := by
    rw [← H.unionSites_eq_oldNbhd]
    exact fun hwX ↦ (mem_compl.1 hw) ((πₙ).unionSites_mono
      (hY.subset_of_mem_unionSites hX hxX (mem_sdiff.1 hx).1) hwX)
  have hfar := distGE_oldNbhd (ℓ := ℓ) (X := X) (j := n - 1) (by omega) 8 2
    x hx₈ w (mem_compl.2 hw')
  rw [Nat.sub_add_cancel (by omega)] at hfar
  have hxy := (dinf_le_d1 y x).trans (hy.trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right C.L_pos (ℓ.sc_toDomainSeq_le x))))
  rw [dinf_comm] at hxy
  have hc : 6 * C.L ^ 𝔫.toBoundaryParams.eMc ≤ C.M := by
    refine le_trans (Nat.mul_le_mul_right _ (by omega : 6 ≤ C.L)) ?_
    rw [← pow_succ']
    exact Nat.pow_le_pow_right C.L_pos (by have := 𝔫.toBoundaryParams.eMc_add_two_le; omega)
  have hr : 1 ≤ C.R n := pow_pos C.L_pos _
  have hn : C.M * C.L ^ n ≤ C.M * C.R n * C.L ^ n := by
    exact Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ hr)
  have hd : C.R n * C.M * C.L ^ n ≤ dinf y v + C.M * C.L ^ n := by
    rw [Nat.mul_comm (C.R n)]
    have := Nat.mul_le_mul_right (C.L ^ n) hc
    have hm : 2 ≤ C.M := by
      have he := 𝔫.toBoundaryParams.eMc_add_two_le
      exact le_trans (by omega : 2 ≤ C.L) (Nat.le_self_pow (by omega) _)
    have := Nat.mul_le_mul_right (C.L ^ n) hm
    have := dinf_triangle x y w
    have := dinf_triangle y v w
    omega
  refine le_trans ?_ ((𝔖₃).D'.dinf_div_pow_le_siteDist (firstSetting_Ω_succ _) y v)
  rw [le_div_iff₀ (by have := C.L_pos; positivity), sub_mul, one_mul, sub_mul, sub_le_iff_le_add]
  exact_mod_cast hd

private theorem last_boundary (h : Moves) (hY : Cubes.IsUnionOfComponents 𝒳 Y₁)
    (hx : x ∈ (𝔖₁).Y) (ht : x ∈ ℓ.treatedRegion 𝒳) (ho : x ∉ ℓ.Ω n)
    {y : Site C.size} (hy : d1 y x ≤ 2 * C.L ^ ℓ.toDomainSeq.toDomSeq.sc x) :
    (𝔖₁).fieldSource (𝔖₃).D' ν.rate ν.βd ((U₁).extend 1).toConfig
      (scaleForm (fun z ↦ (χ₁ z : ℂ)) J₁.outer) y +
    (𝔖₃).D'.decaySup (ν.rate / 2) (fun _ ↦ True) id
      ((𝔖₁).boundarySource n ((πₙ).unionSites Y₁) ((U₁).extend 1).toConfig J₁.outer) y ≤
    Real.exp (-(ν.rate / 2 * (C.R n - 1 : ℝ) * C.M)) * ν₁ * r n := by
  let b := ν₁ / 1368 * r n
  have hv := h.room
  have hr := h.profile.nonneg n
  have hb : 0 ≤ b := by unfold b; positivity
  have hδ : 0 ≤ ν.rate / 2 := div_nonneg h.profile.rate zero_le_two
  have hd := thirdBoundary_distance (h𝒳 := h𝒳) (hL := hL) (𝔫 := 𝔫) (Y₃ := Y₃) hY hx ht ho hy
  have ha : (𝔖₁).UnitDecaysFrom (𝔖₃).D' ((𝔖₁).boundarySites n ((πₙ).unionSites Y₁))
      ((𝔖₁).boundarySites n ((πₙ).unionSites Y₁)) ν.βd (ν.rate / 2) b
      ((U₁).extend 1).toConfig J₁.outer := by
    intro z hz d hvd
    have hd₀ := hvd z hz
    rw [DomainSeq.siteDist_self] at hd₀
    refine (h.third.le_of_mem_boundarySites hz).trans ?_
    exact (mul_le_mul_of_nonneg_left (layerProfile_le_radius h.profile z) (by positivity)).trans
      (le_mul_of_one_le_right hb (Real.one_le_exp (neg_nonneg.2
        (mul_nonpos_of_nonneg_of_nonpos hδ hd₀))))
  have hc : 16 ≤ C.L ^ 𝔫.toBoundaryParams.eMc :=
    le_trans (by omega) (Nat.le_self_pow (Nat.one_le_iff_ne_zero.1 𝔫.one_le_eMc) C.L)
  have hg : 3 * C.L ^ n ≤ (πₙ).side := by
    refine le_trans (Nat.mul_le_mul_right _ ?_)
      (𝔫.toBoundaryParams.twelve_mul_le_pi_side hL ℓ.ord_le)
    omega
  have hm := ha.mul_layerCutoff ((U₁).extend 1).isGField_toConfig h.third.1
    (g := πₙ) rfl hg sdiff_subset ℓ.sc_toDomainSeq_le h.holder.1 h.holder.2 hb
    (by omega) 𝔫.toBoundaryParams.M₁_le
    (by have := ℓ.ord_le; have := 𝔫.toBoundaryParams.heMc; omega) hc
  refine (add_le_add (hm.fieldSource_le (by positivity) hδ le_rfl le_rfl
    (fun _ ↦ subset_rfl) hd) ((DomainSeq.decaySup_le_iff
      (mul_nonneg hb (Real.exp_nonneg _))).2 fun z _ ↦
        ha.exp_mul_boundarySource_le hb hδ le_rfl le_rfl (fun _ ↦ subset_rfl) hd z)).trans ?_
  rw [mul_assoc (ν.rate / 2)]
  unfold b
  linarith only [mul_nonneg (Real.exp_nonneg (-(ν.rate / 2 * ((C.R n - 1 : ℝ) * C.M))))
    (mul_nonneg hv hr)]

/-- The box part of the stage bound at any point of the prescribed
neighbourhood (Core `prop:membership-moves`, `eq:old-component`). -/
theorem stageBoxSource_le (hδ : 0 ≤ ν.rate) (hς : 0 ≤ T.ς) {D : ℝ}
    (hD : BoxDistanceGE ℓ P.toOperationParams 𝒳 x D)
    {y : Site C.size} (hy : d1 y x ≤ 2 * C.L ^ ℓ.toDomainSeq.toDomSeq.sc x) :
    𝔅 y ≤ Real.exp (-(ν.rate / 2 * D)) * T.ς := by
  refine (DomainSeq.decaySup_le_iff (by positivity)).2 fun z _ ↦ ?_
  rw [← le_div_iff₀' (Real.exp_pos _)]
  refine (supOn_le_iff (by positivity)).2 fun X hX ↦
    (supOn_le_iff (by positivity)).2 fun b hb ↦ ?_
  have hp : (0 : ℝ) < (C.L : ℝ) ^ n := by have := C.L_pos; positivity
  have hd : D ≤ (dinf b z : ℝ) / (C.L : ℝ) ^ n + (𝔖₃).D'.siteDist y z := by
    refine le_trans ?_ (add_le_add_right
      ((𝔖₃).D'.dinf_div_pow_le_siteDist (firstSetting_Ω_succ _) y z) _)
    rw [← add_div, le_div_iff₀ hp]
    refine (hD y hy b (mem_treatedBoxRegion.2 ⟨X, hX.1, hb⟩)).trans ?_
    rw [dinf_comm y z]
    exact_mod_cast dinf_triangle b z y
  rw [le_div_iff₀' (Real.exp_pos _), ← mul_assoc, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) hς
  simp only [id]
  linarith only [mul_le_mul_of_nonneg_left hd hδ]

local notation "Row" => (i : Fin (C.k + 1)) × (Fin 4 × Site (C.cellNum i))
local notation "Boxes" => treatedBoxRegion ℓ (ROperationParams.toOperationParams P) 𝒳

variable (h𝒳 hL 𝔫 ν Y₁ Y₂ Y₃ Z J₁ J₂ J₃ r T p) in
/-- Raw sizes used by Core `prop:membership-moves` after the three configurations.
`b` is a common bound on the five box and stage terms. The support is
allowed one last-layer unit for a bond read at its other end. The estimates
for the third link after removing the box parts are separate inputs. -/
structure MoveBoxBounds (b : ℝ) : Prop where
  rate : p.δ = ν.rate
  size : 0 ≤ T.ς
  nonneg : 0 ≤ b
  budget : 5 * b ≤ p.B
  decay : 3 * b * Real.exp (ν.rate / 2) + T.ς ≤ p.B
  block : C.M * T.ς ≤ p.B
  second : (𝔖₂).HasInnerBound ((U₂).extend 1).toConfig ν.βd J₂ b
  third : (𝔖₁).HasInnerBound ((U₁).extend 1).toConfig ν.βd J₁ b
  first : ∀ c, (𝔖₃).exponentSource J₃.exponent c ≤ b
  form : ∀ y ∈ (𝔖₂).plusSites, y ∉ siteNbhd Boxes (C.L ^ n) →
    unitNorm ((U₂).extend 1).toConfig J₂.inner ((𝔖₂).D.spacingAt y) y +
      (𝔖₂).unitHolder ν.βd ((U₂).extend 1).toConfig J₂.inner y = 0
  exponent : ∀ c : Row, (C.cells c.1 c.1.is_le).centre c.2.2 ∉ siteNbhd Boxes (C.L ^ n) →
    (𝔖₃).exponentSource J₃.exponent c + (𝔖₂).exponentSource J₂.exponent c = 0
  stage : 0 ≤ T.KE
  data : ∀ j, T.δ j ∈ Set.Icc (0 : ℝ) T.δmax
  distance : ∀ X ∈ 𝒳, ∀ y, T.χ X y ≠ 0 → P.oldOrder n ≤ ℓ.toDomainSeq.toDomSeq.sc y ∧
    ∀ j, 0 ≤ T.d X y j
  error : T.KE * (P.depth * T.δmax + p.δ') ≤ p.q
  remainder : 0 ≤ p.K
  late_form : ∀ y ∈ (𝔖₁).plusSites,
    h𝒳.lateFormBound hL 𝔫 ν Y₁ T p y ≤ p.K / 2 * p.remainder C P.toOperationParams n r
  late_row : ∀ c, h𝒳.lateExponentBound hL 𝔫 ν Y₁ T p c ≤
    p.K / 2 * p.remainder C P.toOperationParams n r

variable {b : ℝ}
local notation "Box" => MoveBoxBounds h𝒳 hL 𝔫 ν Y₁ Y₂ Y₃ Z J₁ J₂ J₃ r T p b

private theorem uniform_decay {S : Scales} {e R : ℕ} {he : e ≤ S.mT} [NeZero R]
    {D : DomainSeq S e he R} {ι : Type*} [Finite ι] {P : ι → Prop} {p : ι → Site S.size}
    {f : ι → ℝ} {δ : ℝ} (hδ : 0 ≤ δ) (hb : 0 ≤ b) (hf : ∀ i, P i → f i ≤ b)
    (x : Site S.size) : D.decaySup δ P p f x ≤ b := by
  have h := DomainSeq.decaySup_le_of_support (D := D) (p := p) (x := x)
    (T := univ) (t := 0) (fun _ ↦ subset_rfl) hδ le_rfl hb
    (fun i hi _ ↦ ⟨mem_univ _, hf i hi⟩) (fun v _ ↦ D.siteDist_nonneg x v)
  simpa using h

/-- Uniform bound on the stage part, using the number of layers from the
site up to `n` (Core `prop:chain-excess`, `prop:membership-moves`(iii)). -/
theorem MoveBoxBounds.stageSourceAt_le (H : Box) (hδ : 0 ≤ ν.rate)
    (hd : 0 ≤ p.δ') (hq : 0 ≤ p.q) (y : Site C.size) :
    h𝒳.stageSourceAt hL 𝔫 ν Y₁ T p y ≤ 2 * p.q + p.δ' := by
  unfold stageSourceAt
  refine max_le (by split <;> linarith) ((supOn_le_iff (by positivity)).2 fun X hX ↦ ?_)
  obtain ⟨hl, hdist⟩ := H.distance X hX.1 y hX.2.2
  have hm := (H.data 0).1.trans (H.data 0).2
  have hc : n - ℓ.toDomainSeq.toDomSeq.sc y ≤ P.depth := by
    unfold OperationParams.oldOrder at hl
    omega
  refine le_trans (add_le_add_left (mul_le_mul_of_nonneg_left
    (add_le_add_left ?_ _) H.stage) _) (le_trans (add_le_add_left H.error p.q) (by linarith))
  refine le_trans (sum_le_sum (g := fun _ ↦ T.δmax) ?_) ?_
  · intro j hj
    have ha : ℓ.toDomainSeq.spacingAt y / C.spacing j ≤ 1 :=
      (div_le_one (C.spacing_pos j)).2 (C.spacing_monotone (mem_Ico.1 hj).1)
    exact (mul_le_of_le_one_left (H.data j).1
      ((mul_le_of_le_one_right (div_nonneg (ℓ.toDomainSeq.spacingAt_pos _).le
        (C.spacing_pos _).le) (Real.exp_le_one_iff.2
          (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 hδ) (hdist _)))).trans ha)).trans
            (H.data j).2
  · rw [sum_const, nsmul_eq_mul, Nat.card_Ico]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) hm

/-- The reduced-region input holds on the whole lattice. The global source
uses just the first domain in its supremum (Core `prop:membership-moves`(iii)). -/
theorem MoveBoxBounds.reduced (H : Box) (h : Moves) (hv : ν₁ ≤ 6)
    (hd : 0 ≤ p.δ') (hq : 0 ≤ p.q) (x : Site C.size) :
    (𝕊 x).Q ≤ r n + 2 * p.B ∧ (𝕊 x).D ≤ 2 * p.q + p.δ' := by
  have hb := H.nonneg
  have hδ : 0 ≤ ν.rate / 2 := div_nonneg h.profile.rate zero_le_two
  refine ⟨?_, uniform_decay hδ (by positivity)
    (fun y _ ↦ H.stageSourceAt_le h.profile.rate hd hq y) x⟩
  have hr := h.profile.nonneg n
  have hB := (show 0 ≤ 5 * b by positivity).trans H.budget
  refine le_trans (add_le_add H.block ((supOn_le_iff (add_nonneg hr hB)).2 ?_))
    (by linarith)
  intro y _
  refine (h.chainSource_le y).trans (add_le_add ?_ ?_)
  · have hn : 0 ≤ (Dₙ).layerProfile n r y := mul_nonneg (by positivity) (h.profile.nonneg _)
    exact (mul_le_of_le_one_left hn (by linarith)).trans (layerProfile_le_radius h.profile y)
  · unfold chainInnerSource LocalisedSetting.fieldSource
    refine le_trans (add_le_add (add_le_add (uniform_decay hδ hb H.second.form y)
      (uniform_decay hδ hb H.third.form y))
      (uniform_decay hδ (add_nonneg (add_nonneg hb hb) hb) (fun c _ ↦
        add_le_add (add_le_add (H.first c) (H.second.exponent c)) (H.third.exponent c)) y)) ?_
    linarith only [H.budget]

/-- At a site in the two-unit neighbourhood, the first two links and
the box part of the stages have the full half-rate decay in the box
distance of Core `prop:membership-moves`. -/
theorem MoveBoxBounds.early (H : Box) (h : Moves) {D : ℝ}
    (hD : BoxDistanceGE ℓ P.toOperationParams 𝒳 x D) {y : Site C.size}
    (hy : d1 y x ≤ 2 * C.L ^ ℓ.toDomainSeq.toDomSeq.sc x) :
    𝔑₂ y + 𝔅 y ≤ ν₁ / 2 * r n + Real.exp (-(p.δ / 2 * D)) * p.B := by
  let J : LinkArgument N C.toScales :=
    { J₁ with inner := 0, outer := 0, exponent := fun _ _ _ ↦ 0 }
  have hz : h𝒳.HasMoveSources hL 𝔫 ν Y₁ Y₂ Y₃ Z χ₁ χ₂ χ₃ J J₂ J₃ r ν₁ := by
    refine ⟨h.profile, h.holder, h.room, h.move, h.first, h.second, h.third.1, fun z _ _ _ ↦ ?_⟩
    have hv := h.room
    have hr := h.profile.nonneg ((Dₙ).toDomSeq.sc z)
    simp only [J, unitNorm_zero, LocalisedSetting.unitHolder_zero, add_zero]
    unfold DomainSeq.layerProfile
    positivity
  have hδ : 0 ≤ ν.rate / 2 := div_nonneg h.profile.rate zero_le_two
  have hdist (z) (hz : z ∈ siteNbhd Boxes (C.L ^ n)) : D - 1 ≤ (𝔖₃).D'.siteDist y z := by
    obtain ⟨w, hw, hzw⟩ := mem_siteNbhd.1 hz
    refine le_trans ?_ ((𝔖₃).D'.dinf_div_pow_le_siteDist (firstSetting_Ω_succ _) y z)
    rw [le_div_iff₀ (by have := C.L_pos; positivity), sub_mul, one_mul, sub_le_iff_le_add]
    refine (hD y hy w hw).trans ?_
    rw [dinf_comm w y]
    exact_mod_cast (dinf_triangle y z w).trans (Nat.add_le_add_left hzw _)
  have hb := H.nonneg
  have hinner : h𝒳.chainInnerSource hL 𝔫 ν Y₁ Y₂ Y₃ Z J J₂ J₃ y ≤
      b * Real.exp (-(ν.rate / 2 * (D - 1))) +
        (b + b) * Real.exp (-(ν.rate / 2 * (D - 1))) := by
    have he (c) : (𝔖₁).exponentSource J.exponent c = 0 := by
      simp only [J, LocalisedSetting.exponentSource, norm_zero, ite_self]
    unfold chainInnerSource LocalisedSetting.fieldSource
    simp only [he, J, unitNorm_zero, LocalisedSetting.unitHolder_zero, add_zero,
      DomainSeq.decaySup_zero]
    refine add_le_add (DomainSeq.decaySup_le_of_support (fun _ ↦ subset_rfl) hδ le_rfl hb
      (fun z hz hn ↦ ⟨not_not.mp (mt (H.form z hz) hn), H.second.form z hz⟩) hdist)
      (DomainSeq.decaySup_le_of_support (fun _ ↦ subset_rfl) hδ le_rfl (add_nonneg hb hb)
        (fun c _ hn ↦ ⟨not_not.mp (mt (H.exponent c) hn),
          add_le_add (H.first c) (H.second.exponent c)⟩) hdist)
  rw [H.rate]
  have hv := h.room
  have hr := h.profile.nonneg n
  have hn := mul_le_mul_of_nonneg_left (layerProfile_le_radius (h𝒳 := h𝒳) (hL := hL) h.profile y)
    (show 0 ≤ ν₁ / 6 by positivity)
  refine (add_le_add ((hz.chainSource_le y).trans (add_le_add hn hinner))
    (stageBoxSource_le h.profile.rate H.size hD hy)).trans ?_
  rw [show -(ν.rate / 2 * (D - 1)) = -(ν.rate / 2 * D) + ν.rate / 2 by ring, Real.exp_add]
  linarith only [mul_nonneg hv hr, mul_le_mul_of_nonneg_left H.decay
    (Real.exp_nonneg (-(ν.rate / 2 * D)))]

/-- All the source inputs at an exterior site of the domain, with
`eq:box-sources-far` kept as the separate far-field input. The near boundary
decay is used only in a component outside `Ω_n` (Core `prop:membership-moves`). -/
theorem MoveBoxBounds.hasExcessSourcesAt (H : Box) (h : Moves) (hv : ν₁ ≤ 6)
    (hp : p.IsSmall C P.toOperationParams n r ν₁)
    (hY : Cubes.IsUnionOfComponents 𝒳 Y₁) (hx : x ∈ (𝔖₁).Y)
    (hfar : BoxDistanceGE ℓ P.toOperationParams 𝒳 x (8 * (C.M : ℝ) * C.R n - 2) →
      ∀ y ∈ (𝔖₁).Y, d1 y x ≤ 2 * C.L ^ ℓ.toDomainSeq.toDomSeq.sc x →
      h𝒳.chainInnerSource hL 𝔫 ν Y₁ Y₂ Y₃ Z J₁ J₂ J₃ y * r n ≤
        (p.farBox C n + 4 * (C.L : ℝ) ^ 4 * p.C₃₁ * p.q) * (Dₙ).layerProfile n r y) :
    h𝒳.HasExcessSourcesAt hL 𝔫 ν Y₁ Y₂ Y₃ Z J₁ J₂ J₃ r ν₁ p x (𝕊 x) where
  far := hfar
  reduced _ := H.reduced h hv hp.data hp.stages x
  component ht ho _ D _ hD := by
    have hδ : 0 ≤ ν.rate / 2 := div_nonneg h.profile.rate zero_le_two
    have hR : 0 ≤ p.remainder C P.toOperationParams n r := by
      have := hp.stages
      have := hp.data
      have := hp.tail
      have := hp.box
      have := hp.pos n
      unfold MoveExcessParams.remainder
      positivity
    have hv := h.room
    have hr := hp.pos n
    have hb := hp.box
    have hk := H.remainder
    refine ⟨(supOn_le_iff (by positivity)).2 fun y hy ↦ H.early h hD hy.2,
      (supOn_le_iff (by positivity)).2 fun y hy ↦ ?_⟩
    have hf := last_boundary h hY hx ht ho hy.2
    unfold lateChainSource thirdChainSource
    rw [H.rate]
    refine (add_le_add (add_le_add hf (uniform_decay hδ
      (show 0 ≤ p.K / 2 * p.remainder C P.toOperationParams n r by positivity)
        H.late_form y)) (uniform_decay hδ (by positivity)
          (fun c _ ↦ H.late_row c) y)).trans ?_
    exact le_of_eq (by ring)

/-- The two support requirements of `MoveBoxBounds` follow from
`prop:second-configuration` and the support of the first exponent.
The extra unit is needed for the initial end of a bond meeting a box. -/
theorem IsSecondSource.box_support {σ : ℝ} {g g₀ : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    (H : h𝒳.IsSecondSource hL 𝔫 ν Y₂ Z K σ J₂ g g₀)
    (h₃ : ∀ i hi, ∀ c ∉ C.bondsMeeting i hi Boxes, J₃.exponent i c.1 c.2 = 0) :
    (∀ y ∈ (𝔖₂).plusSites, y ∉ siteNbhd Boxes (C.L ^ n) →
      unitNorm ((U₂).extend 1).toConfig J₂.inner ((𝔖₂).D.spacingAt y) y +
        (𝔖₂).unitHolder ν.βd ((U₂).extend 1).toConfig J₂.inner y = 0) ∧
    ∀ c : Row, (C.cells c.1 c.1.is_le).centre c.2.2 ∉ siteNbhd Boxes (C.L ^ n) →
      (𝔖₃).exponentSource J₃.exponent c + (𝔖₂).exponentSource J₂.exponent c = 0 := by
  constructor
  · intro y _ hy
    refine (𝔖₂).unitNorm_add_unitHolder_eq_zero fun μ z hz ↦ H.inner_eq_zero μ z fun hzW ↦ ?_
    obtain ⟨w, hw, hzw⟩ := mem_siteNbhd.1 hzW
    have h₁ := h𝒳.distGE_chainNbhd_two_compl_chainReducedRegion w hw y
      (mem_compl.2 fun h ↦ hy (mem_siteNbhd.2 ⟨y, h𝒳.chainReducedRegion_subset_treatedBoxRegion h,
        by simp [dinf_self]⟩))
    have h₂ := Nat.pow_le_pow_right C.L_pos (h𝒳.sc_le_of_Ω_subset hL (D := (𝔖₂).D)
      (fun i ↦ chainOldΩ_subset_chainNewΩ i) y)
    have he := 𝔫.toBoundaryParams.eMc_add_two_le
    have h₃ : 8 * C.L ^ 𝔫.toBoundaryParams.eMc * C.L ^ P.oldOrder n ≤ C.M * C.L ^ n := by
      refine Nat.mul_le_mul ?_ (Nat.pow_le_pow_right C.L_pos (P.oldOrder_le n))
      refine le_trans (Nat.mul_le_mul_right _ (by omega : 8 ≤ C.L)) ?_
      rw [← pow_succ']
      exact Nat.pow_le_pow_right C.L_pos (by omega)
    have h₄ : 3 * C.L ^ n ≤ C.M * C.L ^ n := Nat.mul_le_mul_right _ <|
      C.three_le_L.trans (Nat.le_self_pow (by omega) _)
    have h₅ := dinf_triangle w z y
    rw [dinf_comm w z, dinf_comm z y] at h₅
    have := pow_pos C.L_pos n
    omega
  · intro c hc
    have hn (hi : c.1.val ≤ n) : c.2 ∉ C.bondsMeeting c.1 c.1.is_le Boxes := fun hb ↦
      hc (siteNbhd_mono subset_rfl (Nat.pow_le_pow_right C.L_pos hi)
        (Scales.centre_mem_siteNbhd_of_mem_bondsMeeting hb (Sym2.mem_mk_left _ _)))
    unfold LocalisedSetting.exponentSource
    refine Eq.trans (b := (0 : ℝ) + 0) (congrArg₂ (· + ·) ?_ ?_) (zero_add _)
    · split
      · next hb => rw [h₃ _ _ _ (hn (DomainSeq.le_of_mem_layerBonds (firstSetting_Ω_succ _) hb.1)),
          norm_zero]
      · rfl
    · split
      · next hb =>
          rw [H.exponent_eq_zero _ _ _ hb.1 hb.2 (.inr fun h ↦
            hn (DomainSeq.le_of_mem_layerBonds (outerSetting_Ω_succ _) hb.1)
              (Scales.bondsMeeting_mono h𝒳.chainReducedRegion_subset_treatedBoxRegion h)),
            norm_zero]
      · rfl

end Label.AreSmallOld

end CoreLean.WilsonLoop
