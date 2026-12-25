module

public import CoreLean.WilsonLoop.Core.BaseNeighbourhoodSites
public import CoreLean.WilsonLoop.Core.ChainHypotheses
public import CoreLean.WilsonLoop.Core.ChainSupports
public import CoreLean.WilsonLoop.Core.EnlargeSitesDistance
public import CoreLean.WilsonLoop.Core.HistoryRegular
public import CoreLean.WilsonLoop.Core.RegularFieldsRestrict
public import CoreLean.WilsonLoop.Core.SupportBackgroundBase

/-!
# The base of the identity (i) of the chain — the remark after `def:chain-members`

The identity (i) of `prop:chain-identities` expresses `U_1` through the function `𝓗_𝒴` of the outer
part of the cut sequence at the pair of `U_{n,Λ}`.  The Core forms these operators "with the
Dirichlet domain `𝒴 ∩ W`" (the remark after `def:chain-members`), where `W` is the support of the
label, at the continuation `U_{n,Λ}` on `W⁺`; `thm:background-field` on the support `𝒴 ∩ W`
(`thm:support`) then applies at the numbers of `thm:minimiser`, `thm:propagators` and
`thm:background-field`, once

* (a) the numbers of the members are those of `thm:minimiser`;
* (b) the outer part fits these numbers, with the block size `M_c ≥ L R₂ M₁` and the separation
  `27`;
* (c) `W⁺` is a set `𝒩` as in `lem:base-setting` for the Dirichlet domain `𝒴 ∩ W` ("the three
  cases above show that `W⁺` is a set `𝒩` for this Dirichlet domain");
* (d) the continuation has the bounds `eq:base-setting` on `W⁺` ("the domains of the outer part are
  contained in those of the cut sequence … the bounds `eq:base-setting` for the outer part on `W⁺`
  … follow from `U_{1,2} ∈ 𝔘_{W⁺}(α)`"; here the member is `U_{n,Λ} ∈ 𝔘_{W⁺ ∪ 𝒵}(a^v_0)` of the new
  sequence, whose domains contain those of the outer part);
* (e) the restriction of `U_{n,Λ}` to `𝒴 ∩ W` is a minimal configuration of the outer part for the
  averages `𝖵^Λ_𝒴` (`prop:comparison`(i), with the new sequence as the first and the outer part as
  the second, and `lem:support` for `𝒴 ∩ W ⊂ 𝒴`).

This file proves (b), (c) and (d), states (e) as a named theorem, and assembles them with
`HasSupportBackgroundField` into the base of (i) (`ChainHyp.isSupportBackgroundBase_chainOuter`).

## Main statements

* `CoreLean.WilsonLoop.Label.AreSmallOld.chainOuterSeq_Ω_subset_chainNewSeq_Ω`: `Ω^𝒴_j ⊂ Ω^n_j`.
* `CoreLean.WilsonLoop.Label.AreSmallOld.retainedBaseNeighbourhood_chainOuterSeq_supportPlus`:
  (c).
* `CoreLean.WilsonLoop.Label.RChoice.ChainHyp.retainedBaseFieldBounds_chainOuterSeq_supportPlus`:
  (d).
* `CoreLean.WilsonLoop.Label.RChoice.ChainHyp.isMinimal_restrict_chainOuter`: (e).
* `CoreLean.WilsonLoop.Label.RChoice.ChainHyp.isSupportBackgroundBase_chainOuter`: a continuation of
  `U_{n,Λ}` is a base of the background field of the outer part on `𝒴 ∩ W`.

## Implementation notes

* **The numbers.**  `BoundaryParams` carries the numbers `r_G`, `M_c`, `M₁`, `a^v_0`, `a^v_1` of the
  members, not the numbers `K` of `thm:minimiser` from which they come.  The statements here take
  `K` with the hypothesis that the numbers of the members are those of `K`
  (`MinimiserConstants.cubeTestParams`, as `DensityConstants.boundaryParams` makes them) and the
  condition `M_c ≥ L R₂ M₁` of `eq:layer-condition` (`DensityConstants.L_mul_R₂_mul_M₁_le`).
  TODO(api): bundle the pair as a predicate such as `BoundaryParams.IsOfMinimiser 𝔟 K'`, with the
  projections `M₁_eq`, `a₀v_eq`, `a₁v_eq` and `L_mul_R₂_mul_M₁_le`; the pattern recurs
  (`LocalisedBackground`, `BoundaryChangeStep`).
* **The support `W`** of the label enters as a support of the sequence of the label with the sites
  `ℓ.support` (`Label.exists_support_toDomainSeq_eq_support`), from which `𝒴 ∩ W` is a support of
  the outer part (`Label.AreSmallOld.chainOuterInterSupport`).

## References

* Core, `def:chain-members` and the remark after it, `prop:chain-identities`(i) and its proof,
  `prop:comparison`(i), `lem:support`, `thm:support`, `lem:base-setting`, `eq:base-setting`,
  `eq:layer-condition`, `eq:layer-condition-operators`, `eq:separation`.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ} {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : OperationParams}
  {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)}

namespace Label

namespace AreSmallOld

variable (h𝒳 : ℓ.AreSmallOld P 𝒳) {eMc M₁ : ℕ} (hL : 28 ≤ C.L) (hM₁ : M₁ ≤ C.L ^ eMc)
  (heMc : eMc + 2 ≤ C.eM)
include h𝒳

/-- **The domains of the outer part lie in those of the new sequence** (Core, the proof of
`prop:chain-identities`(i): "the domains of the second are contained in those of the first by
`lem:chain-sequences`(i)"): `Ω^c_j ∩ 𝒴 ⊂ Ω^c_j ⊂ Ω''_j ⊂ Ω^n_j` for `j ≥ 1`, and both are the torus
for `j = 0`. -/
theorem chainOuterSeq_Ω_subset_chainNewSeq_Ω (j : ℕ) :
    (h𝒳.chainOuterSeq hL M₁ hM₁ heMc).Ω j ⊆ (h𝒳.chainNewSeq hL).Ω j := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp only [DomainSeq.Ω_zero, subset_refl]
  rw [h𝒳.chainOuterSeq_Ω hL hM₁ heMc hj, chainNewSeq_Ω]
  exact inter_subset_left.trans
    ((chainCutΩ_subset_chainOldΩ j).trans (chainOldΩ_subset_chainNewΩ j))

/-- **`W⁺` is a set `𝒩` as in `lem:base-setting` for the outer part with the Dirichlet domain
`𝒴 ∩ W`** (Core, the remark after `def:chain-members`), for the numbers `M₁ = L^{eM₁}`, `R₂` and
the range `R₁` of `thm:propagators` with `L(20 + 5R₁) + 6 ≤ R₂` (`PropagatorNumbers`), under
`M_c ≥ L R₂ M₁` (`eq:layer-condition`): for a point `y` of the layer `j` of the outer part within
`4a₀` of `𝒴 ∩ W`, every site within `(20 + 5R₁)M₁a_j` of `y` lies in `W⁺`.

The proof is the Core's, on the fine sites (`DomainSeq.retainedBaseNeighbourhood_of_dinf`), with
`(20 + 5R₁)M₁L ≤ L R₂ M₁ ≤ M_c ≤ M`.  At the order `0`, `W⁺ = 𝕋`.  Otherwise `W = Ω₁^∼` and
`W⁺ = Ω₁^{∼2}` with the cubes of `π₁`, of the side `M a₁`.  For `j = 0` the site is within
`(20 + 5R₁)M₁a₀ + 5a₀ ≤ M a₁` of `W`, hence in `W⁺`; for `j = 1`, `y ∈ Ω^𝒴_1 ⊂ Ω_1` and the site
is within `M_c a₁ ≤ M a₁` of `Ω_1`; for `j ≥ 2` the site is within `M_c a_{j-1}` of
`y ∈ Ω^𝒴_j`, hence in `Ω^𝒴_{j-1}` by the separation `27` of the outer part (`eq:separation`), and
`Ω^𝒴_{j-1} ⊂ Ω^𝒴_1 ⊂ Ω_1`.  The layer condition `y ∉ Ω^𝒴_{j+1}` is not needed. -/
theorem retainedBaseNeighbourhood_chainOuterSeq_supportPlus {eM₁ R₂ : ℕ}
    (PN : PropagatorNumbers C.L R₂)
    (hMc : C.L * R₂ * C.L ^ eM₁ ≤ C.L ^ eMc) :
    WalkLocal.RetainedBaseNeighbourhood (h𝒳.chainOuterSeq hL M₁ hM₁ heMc).toSeqDom eM₁ PN.R₁
      (C.toTorus (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.support))
      (Site.cast (h𝒳.chainOuterSeq hL M₁ hM₁ heMc).size_eq_N0 ''
        (ℓ.supportPlus : Set (Site C.size))) := by
  refine (h𝒳.chainOuterSeq hL M₁ hM₁ heMc).retainedBaseNeighbourhood_of_dinf
    fun j hj y hy _ ⟨v, hv, hvy⟩ x hx ↦ ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [ℓ.supportPlus_of_ord_eq_zero rfl]
    exact mem_univ x
  replace hn : 1 ≤ n := hn
  set g := C.pi 1 (hn.trans ℓ.ord_le)
  -- `W⁺ = W^∼`, the union of `W` and of the cubes of `π₁` which touch it, of the side `M L`
  have hWplus : ℓ.supportPlus = g.enlargeSites 1 ℓ.support := by
    rw [ℓ.support_of_one_le hn, g.enlargeSites_unionSites, ℓ.supportPlus_of_one_le hn]
    rfl
  have hside : g.side = C.M * C.L := by rw [C.pi_side, pow_one]
  rw [hWplus]
  -- the numbers: `(20 + 5R₁) M₁ L ≤ M_c ≤ M`
  have hL₀ : 0 < C.L := C.L_pos
  have hkey : (20 + 5 * PN.R₁) * C.L ^ eM₁ * C.L ≤ C.L ^ eMc := by
    have h₁ := PN.twenty_add_five_mul_le_R₂ hL₀
    calc (20 + 5 * PN.R₁) * C.L ^ eM₁ * C.L = C.L * (20 + 5 * PN.R₁) * C.L ^ eM₁ := by ring
      _ ≤ C.L * R₂ * C.L ^ eM₁ := by gcongr
      _ ≤ _ := hMc
  have hMcM : C.L ^ eMc ≤ C.M := Nat.pow_le_pow_right hL₀ (by omega)
  rcases j with _ | _ | j
  · -- `j = 0`: the site is within `(20 + 5R₁)M₁ + 5 ≤ M L` of `v ∈ W`
    refine g.siteNbhd_subset_enlargeSites 1 _ (mem_siteNbhd.2 ⟨v, (mem_inter.1 hv).2, ?_⟩)
    have h₁ := Blocks.dinf_triangle x y v
    have h₂ := Blocks.dinf_comm y v
    have : (20 + 5 * PN.R₁) * C.L ^ eM₁ + 5 ≤ g.side := by
      rw [hside]
      have : 1 ≤ C.L ^ eM₁ := Nat.one_le_pow _ _ hL₀
      nlinarith
    simp only [pow_zero, mul_one] at hx
    omega
  · -- `j = 1`: `y ∈ Ω^𝒴_1 ⊆ Ω₁ ⊆ W`, and the site is within `M_c ≤ M L` of it
    have hy₁ := ℓ.Ω_one_subset_support hn (h𝒳.chainOuterSeq_Ω_one_subset hL hM₁ heMc hy)
    refine g.siteNbhd_subset_enlargeSites 1 _ (mem_siteNbhd.2 ⟨y, hy₁, hx.trans ?_⟩)
    rw [hside, pow_one]
    nlinarith
  · -- `j ≥ 2`: `x ∈ Ω^𝒴_{j-1} ⊆ Ω₁ ⊆ W` by the separation of the outer part
    refine g.subset_enlargeSites 1 _ (ℓ.Ω_one_subset_support hn
      (h𝒳.chainOuterSeq_Ω_one_subset hL hM₁ heMc
        ((h𝒳.chainOuterSeq hL M₁ hM₁ heMc).Ω_anti (by omega : 1 ≤ j + 1) ?_)))
    by_contra hxΩ
    have hsep := (h𝒳.chainOuterSeq hL M₁ hM₁ heMc).sep (j + 1) (by omega) (by omega) x
      (mem_compl.2 hxΩ) y hy
    have : (20 + 5 * PN.R₁) * C.L ^ eM₁ * C.L ^ (j + 1 + 1) ≤ C.L ^ eMc * C.L ^ (j + 1) := by
      rw [pow_succ C.L (j + 1), ← mul_assoc, mul_right_comm]
      exact Nat.mul_le_mul_right _ hkey
    have := hx.trans this
    rw [mul_assoc] at hsep
    omega

end AreSmallOld

/-! ### The bounds and the minimality of the continuation -/

variable {G : GaugeGroup N} [CompactSpace G.carrier] {𝔟 : BoundaryParams C G} {hL : 28 ≤ C.L}

namespace RChoice

variable {ρ : ℓ.RChoice} {hρ : ρ.TreatsSmallOld P} {εStar : ℝ} {Kd : BackgroundFieldNumbers}
  {K : CriticalExpansionNumbers} {ε₁ α₀ α₁ : ℝ} {V W₀ : Data G C.toScales}
  {VΛ Vn : GField G (C.cellNum n)} {B₃ : ℝ}

namespace ChainHyp

variable [NeZero N]

/-- **A continuation of `U_{n,Λ}` has the bounds `eq:base-setting` on `W⁺` for the outer part**
(Core, the remark after `def:chain-members`): `U_{n,Λ}` lies in `𝔘_{W⁺ ∪ 𝒵}(a^v_0)` of the new
sequence (`isMinimal_chainBoxMember`), so its restriction to `W⁺` lies in `𝔘_{W⁺}(a^v_0)`
(`SupportField.restrict_extend_mem_regularFields`), also for the outer part, whose domains lie in
those of the new sequence (`regularFields_subset_of_Ω_subset`); these are upstream's bounds
(`retainedBaseFieldBounds_iff_restrict_mem_regularFields`). -/
theorem retainedBaseFieldBounds_chainOuterSeq_supportPlus
    (H : ρ.ChainHyp 𝔟 hL hρ εStar Kd K ε₁ α₀ α₁ V W₀ VΛ Vn)
    (HUn : (hρ.chainNewSeq hL).MinimiserUniquenessHyp 𝔟.hr (ℓ.chainNewSupport ρ.treated) 𝔟.hG
      𝔟.a₀v 𝔟.a₁v B₃) {U : GField G C.size}
    (hU : SupportField.restrict (ℓ.chainNewSupport ρ.treated) U = hρ.chainBoxMember 𝔟 hL V VΛ) :
    WalkLocal.RetainedBaseFieldBounds 𝔟.hG
      (Site.cast (hρ.chainOuterSeq hL 𝔟.M₁ 𝔟.M₁_le 𝔟.eMc_add_two_le).size_eq_N0 ''
        (ℓ.supportPlus : Set (Site C.size)))
      (U.toConfig.cast (hρ.chainOuterSeq hL 𝔟.M₁ 𝔟.M₁_le 𝔟.eMc_add_two_le).size_eq_N0) 𝔟.a₀v := by
  rw [retainedBaseFieldBounds_iff_restrict_mem_regularFields HUn.a₀v_nonneg]
  refine regularFields_subset_of_Ω_subset
    (hρ.chainOuterSeq_Ω_subset_chainNewSeq_Ω hL 𝔟.M₁_le 𝔟.eMc_add_two_le) ?_
  have h : SupportField.restrict (ℓ.chainNewSupport ρ.treated) U ∈ _ :=
    hU ▸ (H.isMinimal_chainBoxMember HUn).1.1
  exact restrict_mem_regularFields_of_subset subset_union_left h

/-- **The restriction of `U_{n,Λ}` to `𝒴 ∩ W` is a minimal configuration of the outer part for
`𝖵^Λ_𝒴`** (Core, the proof of `prop:chain-identities`(i): `prop:comparison` "applies with the new
sequence as the first, the outer part of the cut sequence as the second, with the support `𝒴`,
and `U ≔ U_{n,Λ}`", whose part (i) makes the restriction to `𝒴` minimal for its averages, and
`lem:support` for the supports `𝒴 ∩ W ⊂ 𝒴`).  The restriction does not read the continuation `U`
off `W⁺ ∪ 𝒵`.

`prop:comparison`(i) shows the restriction critical, with the averages `𝖵^Λ_𝒴` (continued off
`𝒴 ∩ W` by the datum) and in `𝔘_{𝒴∩W}(a^v_0)` (as in
`retainedBaseFieldBounds_chainOuterSeq_supportPlus`), and gets minimality from `thm:minimiser`(ii)
and `thm:support` for the outer part on `𝒴 ∩ W`: the hypothesis `HU`.  Its smallness `ε₁ ≤ ε_⋆`
is recorded in `ChainHyp` with a free `εStar` until `ε_⋆` is defined.  The proof in Lean is open. -/
theorem isMinimal_restrict_chainOuter (H : ρ.ChainHyp 𝔟 hL hρ εStar Kd K ε₁ α₀ α₁ V W₀ VΛ Vn)
    (HU : (hρ.chainOuterSeq hL 𝔟.M₁ 𝔟.M₁_le 𝔟.eMc_add_two_le).MinimiserUniquenessHyp 𝔟.hr
      (ℓ.chainOuterRegion P ρ.treated ∩ ℓ.support) 𝔟.hG 𝔟.a₀v 𝔟.a₁v B₃)
    (HUn : (hρ.chainNewSeq hL).MinimiserUniquenessHyp 𝔟.hr (ℓ.chainNewSupport ρ.treated) 𝔟.hG
      𝔟.a₀v 𝔟.a₁v B₃) {U : GField G C.size}
    (hU : SupportField.restrict (ℓ.chainNewSupport ρ.treated) U = hρ.chainBoxMember 𝔟 hL V VΛ) :
    IsMinimal 𝔟.hr (hρ.chainOuterSeq hL 𝔟.M₁ 𝔟.M₁_le 𝔟.eMc_add_two_le)
      (ℓ.chainOuterRegion P ρ.treated ∩ ℓ.support) 𝔟.hG 𝔟.a₀v (hρ.chainOuterAverages 𝔟 hL V VΛ)
      (SupportField.restrict (ℓ.chainOuterRegion P ρ.treated ∩ ℓ.support) U) := by
  sorry

/-- **A continuation of `U_{n,Λ}` is a base of the background field of the outer part on
`𝒴 ∩ W`** (Core, the remark after `def:chain-members` with `thm:support` and
`thm:background-field`): at the numbers `K'` of `thm:minimiser` from which the numbers of the
members come, with `M_c ≥ L R₂ M₁`, the range `R₁` of `thm:propagators` (`PN`) and the numbers `Kd`
of `thm:background-field`, under the theorem `HasSupportBackgroundField` at these numbers, every
continuation `U` of `U_{n,Λ}` off `W⁺ ∪ 𝒵` is a base of the background field of the outer part on
the support `𝒴 ∩ W` for the averages `𝖵^Λ_𝒴`, on the polydisc `‖B‖_∞ ≤ C_dε₁`.

The support `𝒴 ∩ W` is `chainOuterInterSupport` at a support `W` of the sequence of the label with
the sites `ℓ.support`; the outer part fits the numbers (`MinimiserConstants.fits_of_le`); the data
`𝖵^Λ_𝒴` are regular on `𝒴 ∩ W ⊂ 𝒴 ∩ W⁺` with `ε₁` (H1); the restriction of `U` is minimal
(`isMinimal_restrict_chainOuter`, from `thm:minimiser` for the outer part, `HU`); `W⁺` is a set
`𝒩` (`retainedBaseNeighbourhood_chainOuterSeq_supportPlus`) on which `U` has the bounds
`eq:base-setting` (`retainedBaseFieldBounds_chainOuterSeq_supportPlus`). -/
theorem isSupportBackgroundBase_chainOuter
    (H : ρ.ChainHyp 𝔟 hL hρ εStar Kd K ε₁ α₀ α₁ V W₀ VΛ Vn)
    {K' : MinimiserConstants G 𝔟.r C.L}
    (h𝔟 : 𝔟.toCubeTestParams = K'.cubeTestParams 𝔟.hr 𝔟.hG C 𝔟.eMc 𝔟.heMc)
    (hMc : C.L * K'.R₂ * K'.M₁ ≤ C.L ^ 𝔟.eMc) {PN : PropagatorNumbers C.L K'.R₂}
    (hS : HasSupportBackgroundField K' 𝔟.hr 𝔟.hG PN Kd) {heM₁ : K'.eM₁ ≤ C.mT + C.k}
    (W : ℓ.toDomainSeq.Support K'.eM₁ heM₁ K'.R₂) (hW : W.sites = ℓ.support)
    (HU : (hρ.chainOuterSeq hL 𝔟.M₁ 𝔟.M₁_le 𝔟.eMc_add_two_le).MinimiserUniquenessHyp 𝔟.hr
      (ℓ.chainOuterRegion P ρ.treated ∩ ℓ.support) 𝔟.hG 𝔟.a₀v 𝔟.a₁v B₃)
    (HUn : (hρ.chainNewSeq hL).MinimiserUniquenessHyp 𝔟.hr (ℓ.chainNewSupport ρ.treated) 𝔟.hG
      𝔟.a₀v 𝔟.a₁v B₃) {U : GField G C.size}
    (hU : SupportField.restrict (ℓ.chainNewSupport ρ.treated) U = hρ.chainBoxMember 𝔟 hL V VΛ) :
    (hρ.chainOuterSeq hL 𝔟.M₁ 𝔟.M₁_le 𝔟.eMc_add_two_le).IsSupportBackgroundBase 𝔟.hG
      (ℓ.chainOuterRegion P ρ.treated ∩ ℓ.support) 𝔟.a₀v (hρ.chainOuterAverages 𝔟 hL V VΛ) U
      (Kd.Cd * ε₁) Kd.B₆ := by
  obtain ⟨-, -, hM₁, ha₀, ha₁⟩ := (K'.eq_cubeTestParams_iff).1 h𝔟
  have hRM : K'.R₂ * K'.M₁ ≤ C.L ^ 𝔟.eMc :=
    (Nat.le_mul_of_pos_left _ C.L_pos).trans (by rw [← mul_assoc]; exact hMc)
  have he₁ : K'.eM₁ ≤ C.eM := by
    have := K'.eM₁_le_of_mul_le hRM
    have := 𝔟.eMc_add_two_le
    omega
  -- the support `𝒴 ∩ W` of the outer part
  set Y := hρ.chainOuterInterSupport hL 𝔟.M₁_le 𝔟.eMc_add_two_le (hM₁ ▸ K'.M₁_pos) he₁ hRM W
  have hYs : Y.sites = ℓ.chainOuterRegion P ρ.treated ∩ ℓ.support := by
    rw [← hW]
    rfl
  have hreg : IsRegularData 𝔟.hr (hρ.chainOuterSeq hL 𝔟.M₁ 𝔟.M₁_le 𝔟.eMc_add_two_le) Y.sites
      (hρ.chainOuterAverages 𝔟 hL V VΛ) ε₁ := by
    rw [hYs]
    exact H.isRegularData_outer.mono_set
      (inter_subset_inter subset_rfl ℓ.support_subset_supportPlus)
  have hmin : IsMinimal 𝔟.hr (hρ.chainOuterSeq hL 𝔟.M₁ 𝔟.M₁_le 𝔟.eMc_add_two_le) Y.sites 𝔟.hG
      K'.a₀v (hρ.chainOuterAverages 𝔟 hL V VΛ) (SupportField.restrict Y.sites U) := by
    rw [hYs, ← ha₀]
    exact H.isMinimal_restrict_chainOuter HU HUn hU
  have h𝒩 :=
    hρ.retainedBaseNeighbourhood_chainOuterSeq_supportPlus hL 𝔟.M₁_le 𝔟.eMc_add_two_le PN hMc
  rw [← hYs] at h𝒩
  have hb := H.retainedBaseFieldBounds_chainOuterSeq_supportPlus HUn hU
  rw [ha₀] at hb
  rw [← hYs, ha₀]
  exact hS.isSupportBackgroundBase (K'.fits_of_le rfl 𝔟.heMc hRM (by norm_num) le_rfl _) hMc
    le_rfl Y H.ε₁_pos.le (ha₁ ▸ H.Cd'_mul_le) hreg hmin h𝒩 hb

end ChainHyp

end RChoice

end Label

end WilsonLoop

end CoreLean
