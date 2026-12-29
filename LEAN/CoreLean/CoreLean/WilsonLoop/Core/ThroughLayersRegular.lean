module

public import CoreLean.WilsonLoop.Core.LayerConstantsBase
public import CoreLean.WilsonLoop.Core.LayerPairSpace
public import CoreLean.WilsonLoop.Core.RegularFieldsRestrict
public import CoreLean.WilsonLoop.Core.UnitRegularField

/-!
# Regularity after cutting a sequence of domains

Core `cor:through-layers`(i), (iii) uses the same cut for the initial field and for
the background before an earlier operation. The latter needs only the first two
smallness conditions of `lem:layer-base`. The bounds below distinguish the bonds
whose current is read on the support from those meeting its boundary.

## References

Core `eq:unit-regular`, `lem:layer-base`, `eq:nested-layers`, `cor:through-layers`.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks LatticeKappa RetainedVariational SequenceIndex SupportField Transports

variable {N : ℕ} {G : GaugeGroup N} {C : CubeSystem}

/-- **Core `cor:through-layers`(ii)**. The identity gauge and zero form work on every
cube, including the cubes at the top scale. -/
theorem HasLayerGauges.one {Br : ℝ} {Ω : ℕ → Finset (Site C.size)} {j : ℕ}
    {X : Finset (Site C.size)} {r : ℕ → ℝ} (hBr : 0 ≤ Br) (hr : ∀ i ≤ j, 0 ≤ r i) :
    HasLayerGauges C G Br Ω j X r 1 where
  box_class m hm B _ := HasGaugeOn.one (mul_nonneg (boxFactor_nonneg C B m hBr) (hr m hm.le))
  box_top B _ _ := HasGaugeOn.one (mul_nonneg (boxFactor_nonneg C B j hBr) (hr j le_rfl))

namespace DomainSeq

variable {S : Scales} {e R f T n : ℕ} {he : e ≤ S.mT} {hf : f ≤ S.mT}
  {D : DomainSeq S e he R} {E : DomainSeq S f hf T} {W Y : Finset (Site S.size)}
  {U : GField G S.size} {α : ℕ → ℝ}

/-- **The plaquette hypothesis at the cut** in `cor:through-layers`. Each
plaquette in the domain of index `i ≤ n` already has the bound with `α i`. -/
theorem hasSmallPlaquettesOn_cut (ha : 0 ≤ α n) (hm : MonotoneOn α (Set.Iic n))
    (hp : ∀ i ≤ n, ∀ p ∈ plaquettesIn (W ∩ D.Ω i),
      (plaqDev U p : ℝ) ≤ α i * (S.spacing 0 / S.spacing i) ^ 2) :
    (D.truncate n).HasSmallPlaquettesOn W U (α n) := by
  apply (hasSmallPlaquettesOn_iff_plaqDevLE ha).2
  intro i _ p h
  by_cases hi : i ≤ n
  · rw [truncate_Ω_of_le hi] at h
    exact (hp i hi p h).trans
      (mul_le_mul_of_nonneg_right (hm hi (Set.mem_Iic.2 le_rfl) hi) (sq_nonneg _))
  · have hx := (mem_inter.1 ((mem_plaquettesIn.1 h).2 (mem_plaqCorners_self ..))).2
    rw [truncate_Ω_of_lt (lt_of_not_ge hi)] at hx
    exact (notMem_empty _ hx).elim

/-- **Change of units in `cor:through-layers`**. The least index among the
corners (ends) gives a single domain containing the plaquette (bond). The current
at a bond needs its incident plaquettes in `W` by `def:support`(i). -/
theorem isUnitRegularOn_of_cut {hG : G.LieInput} {a : ℝ} (ha : 0 ≤ a)
    (h : restrict W U ∈ regularFields (D.truncate n) W hG a)
    (htop : E.Ω (n + 1) = ∅) (hΩ : ∀ i, E.Ω i ∩ Y ⊆ D.Ω i)
    (hY : Y ⊆ W) (hJ : bondsIn Y ⊆ innerBondsIn W) :
    IsUnitRegularOn S hG Y E.spacingAt a U.toConfig := by
  obtain ⟨hp, hc⟩ := (restrict_mem_regularFields_iff U).1 h
  have hmem {x : Site S.size} (hx : x ∈ Y) {i : ℕ} (hi : i ≤ E.toDomSeq.sc x) :
      x ∈ (D.truncate n).Ω i := by
    have hxE : x ∈ E.Ω i := (E.toDomSeq.mem_iff x i).2 hi
    have hin : i ≤ n := by
      by_contra! hn
      have := E.Ω_anti hn hxE
      simp [htop] at this
    rw [truncate_Ω_of_le hin]
    exact hΩ i (mem_inter.2 ⟨hxE, hx⟩)
  constructor
  · intro x μ ν _ hxy
    obtain ⟨z, hz, heq⟩ := exists_mem_eq_inf' ⟨x, mem_plaqCorners_self x μ ν⟩ E.toDomSeq.sc
    have hzmin (y) (hy : y ∈ plaqCorners x μ ν) : E.toDomSeq.sc z ≤ E.toDomSeq.sc y :=
      heq ▸ inf'_le E.toDomSeq.sc hy
    have hu : cornerUnit E.spacingAt x μ ν = S.spacing (E.toDomSeq.sc z) :=
      le_antisymm (cornerUnit_le hz)
        (le_cornerUnit_iff.2 fun y hy ↦ S.spacing_monotone (hzmin y hy))
    rw [hu]
    have hpl := hp.plaqDev_le ha (E.toDomSeq.sc_le z) (x := x) (μ := μ) (ν := ν)
      (fun y hy ↦ mem_inter.2 ⟨hY (hxy hy), hmem (hxy hy) (hzmin y hy)⟩)
    rwa [coe_plaqDev] at hpl
  · intro b hb
    obtain ⟨hx, hy⟩ := mem_bondsIn.1 hb
    have hj := hc _ ((min_le_left _ _).trans (E.toDomSeq.sc_le b.2)) b (hJ hb)
      (mem_bondsIn.2 ⟨hmem hx (min_le_left _ _), hmem hy (min_le_right _ _)⟩)
    rw [endUnit, spacingAt, spacingAt, ← S.spacing_monotone.map_min]
    exact (le_div_iff₀' (pow_pos (S.spacing_pos _) 3)).1 hj

end DomainSeq

namespace MinimiserConstants.IsMinimalOrbit

variable [NeZero N] [CompactSpace G.carrier] {𝔟 : BoundaryParams C G}
  {K : MinimiserConstants G 𝔟.r C.L} {Kd : BackgroundFieldNumbers}
  {e R n : ℕ} [NeZero R] {he : e ≤ C.mT} {D : DomainSeq C.toScales e he R}
  {hM₁ : K.eM₁ ≤ C.mT + C.k} {W : D.Support K.eM₁ hM₁ K.R₂}
  {U : GField G C.size} {α : ℕ → ℝ}

/-- **Core `cor:through-layers`(i), (iii)**. The proof of `lem:layer-base`(i)
on an arbitrary support gives the regularity constant at the cut, without using
any of the conditions on the numbers of the reference field. -/
theorem regularFields_cut (h : K.IsMinimalOrbit 𝔟.hr 𝔟.hG) (hO : 𝔟.IsOfMinimiser K)
    (hec : 𝔟.eMc ≤ e) (hsep : 27 ≤ R)
    (hreg : restrict W.sites U ∈ regularFields D W.sites 𝔟.hG K.a₀v)
    (hax : D.IsAxialGauge (TransportRule.mean C.toScales 𝔟.hr 𝔟.hG) 𝔟.hr U)
    (hcrit : IsStationary D W.sites 𝔟.hG (restrict W.sites U))
    (hp : (D.truncate n).HasSmallPlaquettesOn W.sites U (α n)) (ha : 0 ≤ α n)
    (hc : 2 * ((C.L : ℝ) ^ 2 * α n) ≤ 2 * regAvgSmallConst G 𝔟.r C.L)
    (hs : 2 * ((C.L : ℝ) ^ 2 * α n) ≤ K.εStar Kd 𝔟.eMc) :
    restrict W.sites U ∈ regularFields (D.truncate n) W.sites 𝔟.hG
      (2 * (C.L : ℝ) ^ 2 * K.B₃ * α n) := by
  have H := h.minimiserHyp (K.fits_of_le rfl 𝔟.heMc hO.R₂_mul_M₁_le (by omega) hec D) W
  have Hn := h.minimiserHyp
    (K.fits_of_le rfl 𝔟.heMc hO.R₂_mul_M₁_le (by omega) hec (D.truncate n)) (W.truncate n)
  rw [DomainSeq.Support.truncate_sites] at Hn
  have heps : 0 ≤ 2 * ((C.L : ℝ) ^ 2 * α n) := by positivity
  have hb := Kd.le_of_Cd'_mul_le heps ((hO.Cd'_mul_le_of_le_εStar hs).trans_eq hO.a₁v_eq)
  obtain ⟨hV, hU⟩ := DomainSeq.eq_axialMinimiser_truncate Hn hreg hax
    (H.isStationary_truncate Hn hreg hcrit) hp ha (le_of_mul_le_mul_left hc (by norm_num)) hb
  rw [hU, show 2 * (C.L : ℝ) ^ 2 * K.B₃ * α n = K.B₃ * (2 * ((C.L : ℝ) ^ 2 * α n)) by ring]
  exact Hn.axialMinimiser_mem_regularFields _ heps hb hV

end MinimiserConstants.IsMinimalOrbit

end CoreLean.WilsonLoop
