module

public import CoreLean.RetainedSupportContinuation
public import CoreLean.WilsonLoop.Core.BaseNeighbourhoodSites
public import CoreLean.WilsonLoop.Core.PropagatorNumbers
public import CoreLean.WilsonLoop.Core.RegularFieldsRestrict
public import CoreLean.WilsonLoop.Core.SiteNeighbourhood
public import CoreLean.WilsonLoop.Core.SupportBackgroundBase

/-!
# The continuation of a regular field on a support

`lem:support-continuation` of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`) continues a
regular field on a support `W` of a sequence of domains by a field which it equals on the bonds of
the layer `0`.  Upstream proves it for its own sequences and configurations
(`RetainedVariational.retained_support_continuation`); here it is stated for a sequence of domains
of fine sites, and in terms of the regular fields `𝔘_𝒩(α)` on the larger set `𝒩`.

The plaquettes of the background are read only where they are not plaquettes of `W`: on `W` off
`Ω₁` the two fields agree.

## Main statements

* `CoreLean.WilsonLoop.SupportField.restrict_extend_mem_regularFields_of_continuation`: the
  continued field lies in `𝔘_𝒩(6Nα)`.
* `CoreLean.WilsonLoop.DomainSeq.retainedBaseNeighbourhood_of_siteNbhd`: a set which contains the
  sites near `W` and near `Ω₁` is a neighbourhood as in `lem:base-setting`.
* `CoreLean.WilsonLoop.HasSupportBackgroundField.isSupportBackgroundBase_extend`: a minimal
  configuration on a support, continued so, is a base of the background field.

## References

* Core, `lem:support-continuation`, `thm:support`, `lem:base-setting`, `thm:background-field`.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

namespace CoreLean.WilsonLoop

open LatticePaths SupportCont BlockHolonomies RetainedVariational Blocks

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ}
  [NeZero R] {D : DomainSeq S e he R} {W 𝒩 : Finset (Site S.size)} {hG : G.LieInput} {α : ℝ}

/-- **The continuation of a regular field on a support** (Core, `lem:support-continuation`): let the
complement of `W` be further than `M₁ ≥ 10` from `Ω₁`, let `U ∈ 𝔘_W(α)` with `α > 0`, and let `B`
be a gauge field which equals `U` on the bonds of `W` with no end in `Ω₁`, and whose plaquettes
with corners in `𝒩`, not all in `W`, are at most `α`.  Then `U`, continued by `B`, lies in
`𝔘_𝒩(6Nα)`. -/
theorem SupportField.restrict_extend_mem_regularFields_of_continuation (hW𝒩 : W ⊆ 𝒩) {M₁ : ℕ}
    (hM₁ : 10 ≤ M₁) (hW : ∀ x ∉ W, ∀ y ∈ D.Ω 1, M₁ < dinf x y) (hα : 0 < α) {U : SupportField G W}
    (hU : U ∈ regularFields D W hG α) {B : GField G S.size}
    (hB : ∀ b (hb : b ∈ bondsIn W), b.2 ∉ D.Ω 1 → b.2 + unit _ b.1 ∉ D.Ω 1 → U ⟨b, hb⟩ = B b.1 b.2)
    (hBp : ∀ p ∈ plaquettesIn 𝒩, p ∉ plaquettesIn W → (plaqDev B p : ℝ) ≤ α) :
    SupportField.restrict 𝒩 (U.extend B) ∈ regularFields D 𝒩 hG (6 * N * α) := by
  have hN : (0 : ℝ) ≤ 6 * N * α := by positivity
  rw [← retainedBaseFieldBounds_iff_restrict_mem_regularFields hN]
  have hUp : ∀ p ∈ plaquettesIn W, (plaqDev (U.extend B) p : ℝ) ≤ α := fun p hp ↦ by
    have h := ((mem_regularFields_iff_extend U B).1 hU).1 0 (Nat.zero_le _) p
    rw [DomainSeq.Ω_zero, inter_univ, div_self (S.spacing_pos 0).ne', one_pow, mul_one] at h
    exact h hp
  have hBU : EqOnBondsIn (W \ D.Ω 1) (U.extend B) B := fun b hb ↦ by
    obtain ⟨h₀, h₁⟩ := mem_bondsIn.1 hb
    obtain ⟨h₀, o₀⟩ := mem_sdiff.1 h₀
    obtain ⟨h₁, o₁⟩ := mem_sdiff.1 h₁
    exact (SupportField.extend_of_mem B U (mem_bondsIn.2 ⟨h₀, h₁⟩)).trans (hB b _ o₀ o₁)
  have hall : ∀ x μ ν, plaqCorners x μ ν ⊆ 𝒩 → (∀ y ∈ plaqCorners x μ ν, y ∉ D.Ω 1) →
      (plaqDev B (x, μ, ν) : ℝ) ≤ α := by
    intro x μ ν hx hΩ
    by_cases hxW : plaqCorners x μ ν ⊆ W
    · have h := plaqDev_le_of_forall_mem_plaquettesIn hα.le hUp hxW
      rwa [plaqDev_congr (p := (x, μ, ν)) (eqOnBondsIn_toConfig_iff.2 (hBU.mono fun y hy ↦
        mem_sdiff.2 ⟨hxW hy, hΩ y hy⟩))] at h
    · rcases lt_trichotomy μ ν with h | rfl | h
      · exact hBp _ (mem_plaquettesIn.2 ⟨h, hx⟩) fun h' ↦ hxW (mem_plaquettesIn.1 h').2
      · simpa only [coe_plaqDev, plaq_self, Units.val_one, sub_self, hs_zero] using hα.le
      · rw [plaqDev_swap]
        rw [plaqCorners_comm] at hx hxW
        exact hBp _ (mem_plaquettesIn.2 ⟨h, hx⟩) fun h' ↦ hxW (mem_plaquettesIn.1 h').2
  have hb (T : Finset (Site S.size)) (μ : Fin 4) (x : Site S.size) :
      BondOf (Site.cast D.size_eq_N0 '' (T : Set (Site S.size))) μ (x.cast D.size_eq_N0) ↔
        (μ, x) ∈ bondsIn T := by
    rw [BondOf, ← Site.cast_add_unit, Site.cast_mem_image_cast, Site.cast_mem_image_cast,
      mem_bondsIn, mem_coe, mem_coe]
  have hΩ (x : Site S.size) :
      x.cast D.size_eq_N0 ∈ D.toSeqDom.toDomSeq.Ω 1 ↔ x ∈ D.Ω 1 := by
    rw [D.mem_toSeqDom_toDomSeq_Ω, Site.cast_symm_cast]
  have hcont : cont (Site.cast D.size_eq_N0 '' (W : Set (Site S.size)))
      ((U.extend B).toConfig.cast D.size_eq_N0) (B.toConfig.cast D.size_eq_N0) =
        (U.extend B).toConfig.cast D.size_eq_N0 := by
    refine funext fun μ ↦ funext ((Site.forall_cast D.size_eq_N0).2 fun x ↦ ?_)
    rw [cont]
    split_ifs with hx
    · rfl
    rw [hb] at hx
    rw [Config.cast_apply_cast, Config.cast_apply_cast, GField.toConfig_apply,
      GField.toConfig_apply, SupportField.extend_of_notMem B U hx]
  have h := (retained_support_continuation D.toSeqDom hG
    (Site.cast D.size_eq_N0 '' (W : Set (Site S.size)))
    (Site.cast D.size_eq_N0 '' (𝒩 : Set (Site S.size))) (Set.image_mono (coe_subset.2 hW𝒩)) hM₁
    (α' := 0) ?_ ((U.extend B).toConfig.cast D.size_eq_N0) (B.toConfig.cast D.size_eq_N0) hα le_rfl
    ?_ ?_ ?_ ((retainedBaseFieldBounds_extend_iff hα.le U B).2 hU) ?_).2
  · rwa [hcont, mul_zero, add_zero] at h
  · refine (Site.forall_cast D.size_eq_N0).2 fun x hx ↦
      (Site.forall_cast D.size_eq_N0).2 fun y hy ↦ ?_
    rw [Site.cast_mem_image_cast] at hx
    rw [dinf_cast]
    exact hW x hx y ((hΩ y).1 hy)
  · refine fun μ ↦ (Site.forall_cast D.size_eq_N0).2 fun x _ _ _ ↦ ?_
    rw [Config.cast_apply_cast]
    exact (B μ x).2
  · refine fun ν μ ↦ (Site.forall_cast D.size_eq_N0).2 fun x _ hx hx' ↦ ?_
    simp only [PlaqOf, NoCorner, ← Site.cast_add_unit, Site.cast_mem_image_cast, mem_coe, hΩ]
      at hx hx'
    rw [plaq_cast]
    refine hall x ν μ (plaqCorners_subset_iff.2 hx) ?_
    simpa only [plaqCorners, mem_insert, mem_singleton, forall_eq_or_imp, forall_eq] using hx'
  · refine fun μ ↦ (Site.forall_cast D.size_eq_N0).2 fun x _ ↦ ?_
    rw [Config.cast_apply_cast]
    exact (U.extend B μ x).2
  · refine fun μ ↦ (Site.forall_cast D.size_eq_N0).2 fun x hx h₀ h₁ ↦ ?_
    rw [hb] at hx
    rw [hΩ] at h₀
    rw [← Site.cast_add_unit, hΩ] at h₁
    rw [Config.cast_apply_cast, Config.cast_apply_cast, GField.toConfig_apply,
      GField.toConfig_apply, SupportField.extend_of_mem B U hx, hB _ hx h₀ h₁, sub_self, hs_zero]

/-- The distance from the Dirichlet domain, in units of `a₀`, to which `lem:base-setting` reads the
base field in the layer `0` (Core): `(20 + 5R₁)M₁`, and `5` for the points of the layer within `4a₀`
of the domain. -/
def PropagatorNumbers.baseRadius {L R₂ : ℕ} (Pn : PropagatorNumbers L R₂) (M₁ : ℕ) : ℕ :=
  (20 + 5 * Pn.R₁) * M₁ + 5

/-- The distance is at most the block size `M ≥ L R₂ M₁` of a sequence. -/
theorem PropagatorNumbers.baseRadius_le {L R₂ : ℕ} (Pn : PropagatorNumbers L R₂) (hL : 3 ≤ L)
    {M₁ M : ℕ} (hM₁ : 0 < M₁) (hM : L * R₂ * M₁ ≤ M) : Pn.baseRadius M₁ ≤ M := by
  refine le_trans ?_ hM
  have h := Nat.mul_le_mul_right M₁ (Pn.twenty_add_five_mul_le_R₂ (by omega))
  have h' : 20 * 1 ≤ (20 + 5 * Pn.R₁) * M₁ := Nat.mul_le_mul (Nat.le_add_right _ _) hM₁
  have h₃ : 3 * (R₂ * M₁) ≤ L * (R₂ * M₁) := Nat.mul_le_mul_right _ hL
  rw [baseRadius, mul_assoc]
  omega

/-- **A neighbourhood as in `lem:base-setting`** (Core, the remark after `def:chain-members`, "the
three cases above"): for a sequence with a block size `M ≥ L R₂ M₁` and a separation `R ≥ 1`, a set
`𝒩` which contains the sites within `(20 + 5R₁)M₁ + 5` (`PropagatorNumbers.baseRadius`) of the
Dirichlet domain `W` and the sites within `M` of `Ω₁` contains, for a point `y` of the layer `j` within `4a₀` of `W`, all the sites
within `(20 + 5R₁)M₁a_j` of `y`: for `j = 0` they are near `W`, for `j = 1` near `Ω₁`, and for
`j ≥ 2` they lie in `Ω_{j-1}` by the separation. -/
theorem DomainSeq.retainedBaseNeighbourhood_of_siteNbhd {eM₁ R₂ : ℕ}
    (Pn : PropagatorNumbers S.L R₂) (hM : S.L * R₂ * S.L ^ eM₁ ≤ S.L ^ e)
    (h₀ : siteNbhd W (Pn.baseRadius (S.L ^ eM₁)) ⊆ 𝒩)
    (h₁ : siteNbhd (D.Ω 1) (S.L ^ e) ⊆ 𝒩) :
    WalkLocal.RetainedBaseNeighbourhood D.toSeqDom eM₁ Pn.R₁ (S.toTorus W)
      (Site.cast D.size_eq_N0 '' (𝒩 : Set (Site S.size))) := by
  have hkey : (20 + 5 * Pn.R₁) * S.L ^ eM₁ * S.L ≤ S.L ^ e := by
    have h := Pn.twenty_add_five_mul_le_R₂ S.L_pos
    calc _ = S.L * (20 + 5 * Pn.R₁) * S.L ^ eM₁ := by ring
      _ ≤ S.L * R₂ * S.L ^ eM₁ := by gcongr
      _ ≤ _ := hM
  refine D.retainedBaseNeighbourhood_of_dinf fun j hj y hy _ ⟨v, hv, hvy⟩ x hx ↦ ?_
  rcases j with _ | _ | j
  · refine h₀ (mem_siteNbhd.2 ⟨v, hv, (dinf_triangle x y v).trans (add_le_add ?_ ?_)⟩)
    · simpa only [pow_zero, mul_one] using hx
    · rwa [dinf_comm]
  · exact h₁ (mem_siteNbhd.2 ⟨y, hy, hx.trans (by simpa only [zero_add, pow_one] using hkey)⟩)
  · refine h₁ (subset_siteNbhd _ _ (D.Ω_anti (by omega : 1 ≤ j + 1) ?_))
    by_contra hxΩ
    have hsep := D.sep (j + 1) (by omega) (by omega) x (mem_compl.2 hxΩ) y hy
    have h : (20 + 5 * Pn.R₁) * S.L ^ eM₁ * S.L ^ (j + 1 + 1) ≤ S.L ^ e * S.L ^ (j + 1) := by
      rw [pow_succ S.L (j + 1), ← mul_assoc, mul_right_comm]
      exact Nat.mul_le_mul_right _ hkey
    have hR : S.L ^ e * S.L ^ (j + 1) ≤ R * S.L ^ e * S.L ^ (j + 1) := by
      rw [mul_assoc R]
      exact Nat.le_mul_of_pos_left _ (NeZero.pos R)
    have := hx.trans (h.trans hR)
    omega

/-- **A continued minimal configuration is a base of the background field** (Core, `thm:support`
with `lem:support-continuation` and `thm:background-field`): let `U₀ ∈ 𝔘_W(α)`, `6Nα ≤ a^v_0`, be a
minimal configuration on the support `W` for the data `V₀`, regular with the constant `ε`, and let
`B` be a gauge field which equals `U₀` on the bonds of `W` with no end in `Ω₁`, and whose plaquettes
near `W` which are not plaquettes of `W` are at most `α`.  Then `U₀`, continued by `B`, is a base of
the background field on `W`.  The set `𝒩` near `W` is any one with the property of
`DomainSeq.retainedBaseNeighbourhood_of_siteNbhd`. -/
theorem HasSupportBackgroundField.isSupportBackgroundBase_extend [CompactSpace G.carrier] {r : ℝ}
    {K : MinimiserConstants G r S.L} {hr : G.IsLogRadius r} {Pn : PropagatorNumbers S.L K.R₂}
    {Kd : BackgroundFieldNumbers} (h : HasSupportBackgroundField K hr hG Pn Kd)
    (hD : D.FitsBlock S.L K.eM₁ K.R₂) (hM : S.L * K.R₂ * K.M₁ ≤ S.L ^ e) (hR : 27 ≤ R)
    {heM₁ : K.eM₁ ≤ S.mT + S.k} (Y : D.Support K.eM₁ heM₁ K.R₂) {V₀ : Data G S} {ε : ℝ}
    (hε : 0 ≤ ε) (hCd' : Kd.Cd' * ε ≤ K.a₁v) (hV₀ : IsRegularData hr D Y.sites V₀ ε)
    {U₀ : SupportField G Y.sites} (hU₀ : IsMinimal hr D Y.sites hG K.a₀v V₀ U₀) (hα : 0 < α)
    (hαa : 6 * N * α ≤ K.a₀v) (hreg : U₀ ∈ regularFields D Y.sites hG α)
    (h₀ : siteNbhd Y.sites (Pn.baseRadius K.M₁) ⊆ 𝒩)
    (h₁ : siteNbhd (D.Ω 1) (S.L ^ e) ⊆ 𝒩) {B : GField G S.size}
    (hB : ∀ b (hb : b ∈ bondsIn Y.sites), b.2 ∉ D.Ω 1 → b.2 + unit _ b.1 ∉ D.Ω 1 →
      U₀ ⟨b, hb⟩ = B b.1 b.2)
    (hBp : ∀ p ∈ plaquettesIn 𝒩, p ∉ plaquettesIn Y.sites → (plaqDev B p : ℝ) ≤ α) :
    D.IsSupportBackgroundBase hG Y.sites K.a₀v V₀ (U₀.extend B) (Kd.Cd * ε) Kd.B₆ := by
  have hR₂ : 10 ≤ K.R₂ * S.L ^ K.eM₁ * S.L := by
    have h := Pn.twenty_add_five_mul_le_R₂ S.L_pos
    have h' : 1 ≤ S.L ^ K.eM₁ := Nat.one_le_pow _ _ S.L_pos
    have := S.L_pos
    calc 10 ≤ K.R₂ * 1 * 1 := by omega
      _ ≤ _ := by gcongr; omega
  have hc := SupportField.restrict_extend_mem_regularFields_of_continuation
    ((subset_siteNbhd _ _).trans h₀) hR₂
    (fun x hx y hy ↦ not_le.1 fun hxy ↦ hx (Y.mem_of_dinf_le x y hy hxy)) hα hreg hB hBp
  have hN : (0 : ℝ) ≤ 6 * N * α := by positivity
  refine h.isSupportBackgroundBase hD hM hR Y hε hCd' hV₀
    (by rwa [SupportField.restrict_extend]) (D.retainedBaseNeighbourhood_of_siteNbhd Pn hM h₀ h₁) ?_
  exact (retainedBaseFieldBounds_iff_restrict_mem_regularFields (hN.trans hαa) _).2
    (regularFields_mono hαa hc)

end CoreLean.WilsonLoop
