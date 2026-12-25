module

public import CoreLean.WilsonLoop.Core.FieldAverageLinear
public import CoreLean.WilsonLoop.Core.FreeHessianBase
public import CoreLean.WilsonLoop.Core.MinimiserLocality
public import CoreLean.WilsonLoop.Core.SupportComparisonCritical
public import CoreLean.WilsonLoop.Core.SupportContinuation
public import CoreLean.WilsonLoop.Core.TreatedBoxRegion

/-!
# The background of the box, continued beyond its region

`thm:background-field` of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`) on a support `X`
needs a continuation of the base beyond `X`, with the bounds `eq:base-setting` near `X`
(`thm:support`).  For the background `U^r_0` of the box at an outer field `V` the straight
extension `Q^{s*}_n V` provides it, by `lem:support-continuation`: near the boundary of `X` the
field `V^r_Λ` is `V`, and `U^r_0` is its straight extension on the bonds of the layer `0`.

## Main definitions

* `CoreLean.WilsonLoop.MinimiserConstants.IsContinuable`: the assumption on `V` beyond `X`, which
  the Core does not need.

## Main statements

* `CoreLean.WilsonLoop.HasSupportBackgroundField.isSupportBackgroundBase_boxMinimiser`: `U^r_0`,
  continued by the straight extension of `V^r_Λ`, is a base of the background field on `X`.

## References

* Core, `thm:support`, `lem:support-continuation`, `lem:base-setting`, `prop:box-general`,
  `def:box-pair`, `lem:support-moved-minimiser`.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks

variable {N : ℕ} {G : GaugeGroup N}

/-! ### The straight extension off a union of cells -/

namespace Scales

variable {S : Scales} {n : ℕ} {hn : n ≤ S.k} {Λ : Finset (Site S.size)}
  {V W : GField G (S.cellNum n)}

/-- **The straight extensions of a field and of its extension into `𝖻_Λ` agree off `Λ`**, for a
union `Λ` of cells. -/
theorem straightExt_apply_eq_of_mem_extensions (hΛ : (S.cells n hn).IsUnion Λ)
    (h : W ∈ GField.extensions (S.bondsMeeting n hn Λ) V) {μ : Fin 4} {x : Site S.size}
    (hx : x ∉ Λ) (hx' : x + unit _ μ ∉ Λ) :
    straightExt S n hn W μ x = straightExt S n hn V μ x := by
  refine EqOnBondsIn.straightExt (Z := Λᶜ) (fun b hb ↦ h b fun hb' ↦ ?_) hΛ.compl (μ, x)
    (mem_bondsIn.2 ⟨mem_compl.2 hx, mem_compl.2 hx'⟩)
  obtain ⟨h₁, h₂⟩ := mem_bondsIn.1 hb
  exact (mem_bondsMeeting.1 hb').elim (mem_compl.1 (CubeGrid.mem_pointsIn.1 h₁))
    (mem_compl.1 (CubeGrid.mem_pointsIn.1 h₂))

end Scales

/-- **The field of the layer `0` of a field with given data** (Core, `def:minimal`): on the bonds of
`W` with no end in `Ω₁` it is the datum of the layer `0`. -/
theorem apply_eq_background_of_mem_fieldsWithData [CompactSpace G.carrier] {S : Scales} {r : ℝ}
    {hr : G.IsLogRadius r} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} {D : DomainSeq S e he R}
    {W : Finset (Site S.size)} {V : Data G S} {U : SupportField G W}
    (hU : U ∈ fieldsWithData hr D W V) {b : Fin 4 × Site S.size} (hb : b ∈ bondsIn W)
    (h : b.2 ∉ D.Ω 1) (h' : b.2 + unit _ b.1 ∉ D.Ω 1) :
    U ⟨b, hb⟩ = V.background b.1 b.2 := by
  obtain ⟨μ, x⟩ := b
  obtain ⟨hx, hx'⟩ := mem_bondsIn.1 hb
  have e₁ (X : Finset (Site S.size)) := iff_of_eq (congrArg (· ∈ X) (S.centre_cells_zero_cast x))
  have e₂ (X : Finset (Site S.size)) :=
    iff_of_eq (congrArg (· ∈ X) (S.centre_cells_zero_cast_add_unit x μ))
  have key := hU 0 (Nat.zero_le _) (μ, x.cast S.cellNum_zero.symm)
    (D.mem_layerBonds.2 ⟨.inl (by rw [DomainSeq.Ω_zero]; exact mem_univ _), mt (e₁ _).1 h,
      mt (e₂ _).1 h'⟩) ((e₁ _).2 hx) ((e₂ _).2 hx')
  rw [Scales.fieldAverage_zero_apply _ _ _ S.cellNum_zero, Site.cast_symm_cast,
    SupportField.extend_of_mem _ U hb] at key
  rw [key, Data.background_apply]

variable [NeZero N]

/-! ### The assumption on the outer field beyond `X` -/

/-- **The assumption on an outer field `V` beyond the region `Z`** (ours, not in the Core): the
plaquettes of the straight extension `Q^{s*}_n V` with corners within `(20 + 5R₁)M₁ + 5` fine sites
of `Z` (`PropagatorNumbers.baseRadius`), not all in `Z`, are at most `a^v_0 / (6N)`.  Then the
background of the box at `V` has a continuation beyond `Z` with the bounds `eq:base-setting`
(`lem:support-continuation`).  These are exactly the plaquettes which the continuation reads.

*The Core needs no assumption.*  The statements which use the objects of `def:box-pair` on a
component `X` give `V` on the bonds in `X` only (`prop:wilson-terms`, `lem:label-data-real`,
`lem:label-data-complex`).  `U^r_0[𝐔]` is then the configuration of `lem:support-moved-minimiser`,
which needs no continuation, and for the operators at the base the inner domain `W°` serves (the
remark after that lemma).  Here the assumption comes from the form of `thm:support` in
`HasSupportBackgroundField`, which has a continuation.  It enters only through
`HasSupportBackgroundField.isSupportBackgroundBase_boxMinimiser`, and goes when `U^r_0[𝐔]` is formed
by `lem:support-moved-minimiser`. -/
def MinimiserConstants.IsContinuable [CompactSpace G.carrier] {r : ℝ} {L : ℕ}
    (K : MinimiserConstants G r L) (Pn : PropagatorNumbers L K.R₂) {S : Scales} (n : ℕ)
    (hn : n ≤ S.k) (Z : Finset (Site S.size)) (V : GField G (S.cellNum n)) : Prop :=
  ∀ p ∈ plaquettesIn (siteNbhd Z (Pn.baseRadius K.M₁)), p ∉ plaquettesIn Z →
    (plaqDev (straightExt S n hn V) p : ℝ) ≤ K.a₀v / (6 * N)

/-! ### The base of the background field on `X` -/

/-- **The background of the box is a base of the background field on `X`** (Core,
`def:box-pair`(ii): "`𝓗_X` the function `𝓗` of that sequence at the pair `(U^r_0, J(U^r_0))`"; `thm:support`): let the
conclusion of `prop:box-general`(i) hold at the outer field `V`, with the bounds
`ε_p ≤ a^v_1 / C'_d` and `6Nα ≤ a^v_0`, and let `V` be continuable beyond `Z`
(`MinimiserConstants.IsContinuable`).  Then `U^r_0`, continued by the straight extension of `V^r_Λ`,
is a base of the background field on `Z` for the data of `V^r_Λ`, on the polydisc of the radius
`C_d a^v_1 / C'_d`. -/
theorem HasSupportBackgroundField.isSupportBackgroundBase_boxMinimiser [CompactSpace G.carrier]
    {r : ℝ} {L : ℕ} {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput}
    {Pn : PropagatorNumbers L K.R₂} {Kd : BackgroundFieldNumbers}
    (h : HasSupportBackgroundField K hr hG Pn Kd) (hK : K.IsMinimalOrbit hr hG) {C : CubeSystem}
    (hL : C.L = L) {eMc : ℕ} {heMc : eMc ≤ C.mT} (hMc : L * K.R₂ * K.M₁ ≤ L ^ eMc)
    (hM₂ : eMc ≤ C.eM₂) {𝔱 : TransportRule G C.toScales} {n : ℕ} {hn : n ≤ C.k}
    {Z Λ : Finset (Site C.size)} (hR : C.IsFreeDataRegion n hn Z Λ) {s : ℝ}
    {V : GField G (C.cellNum n)} {εp εb α : ℝ}
    (H : (K.cubeTestParams hr hG C eMc heMc).BoxBackgroundProperty 𝔱 n hn Z Λ s V εp εb α)
    (hεp : Kd.Cd' * εp ≤ K.a₁v) (hα : 6 * N * α ≤ K.a₀v)
    (hV : K.IsContinuable Pn (S := C.toScales) n hn Z V) (σ : Equiv.Perm (Fin 4))
    (η : Fin 4 → Bool) :
    ((K.cubeTestParams hr hG C eMc heMc).freeSeq n hn Z).IsSupportBackgroundBase hG Z K.a₀v
      (cubeData C hr n hn ((K.cubeTestParams hr hG C eMc heMc).boxBackground 𝔱 n hn Z Λ s
        (LatticeSymm.signedPerm σ η) V))
      (((K.cubeTestParams hr hG C eMc heMc).boxMinimiser 𝔱 n hn Z Λ s
        (LatticeSymm.signedPerm σ η) V).extend (straightExt C.toScales n hn
          ((K.cubeTestParams hr hG C eMc heMc).boxBackground 𝔱 n hn Z Λ s
            (LatticeSymm.signedPerm σ η) V)))
      (Kd.Cd * (K.a₁v / Kd.Cd')) Kd.B₆ := by
  subst hL
  set P := K.cubeTestParams hr hG C eMc heMc with hP
  set VΛ := P.boxBackground 𝔱 n hn Z Λ s (LatticeSymm.signedPerm σ η) V with hVΛ
  have hMc' : K.R₂ * K.M₁ ≤ C.L ^ eMc :=
    le_trans (by nlinarith [C.L_pos, Nat.zero_le (K.R₂ * K.M₁)]) hMc
  have hCd' : 0 < Kd.Cd' := by linarith [Kd.one_add_four_mul_Cd_le, Kd.one_le_Cd]
  have hN : (0 : ℝ) < 6 * N := mul_pos (by norm_num) (Nat.cast_pos.2 (NeZero.pos N))
  have hfZ := K.fits_freeSeq (hr := hr) (hG := hG) (heMc := heMc) (hn := hn) (Z := Z) rfl hMc'
  have hunion := hR.isUnion.of_dvd (C.pi_side_dvd_r hn)
  let W := P.freeSeqSupport (heM₁ := DomainSeq.FitsBlock.eM₁_le_add hfZ) K.R₂_pos
    (pow_pos C.L_pos _) hMc' hM₂ hunion
  have hZ := hK.minimiserHyp hfZ W
  have hεp' : εp ≤ K.a₁v / Kd.Cd' := (le_div_iff₀' hCd').2 hεp
  have hreg : IsRegularData hr (P.freeSeq n hn Z) Z (cubeData C hr n hn VΛ) (K.a₁v / Kd.Cd') :=
    (hR.isRegularData_freeSeq P (H.plaqSmallOn σ η)).mono hεp'
  have hdef : P.IsFreeDefined 𝔱 n hn Z VΛ :=
    (CubeTestParams.isFreeDefined_iff_isRegularData hZ.toMinimiserUniquenessHyp).2
      (hreg.mono ((div_le_self K.a₁v_pos.le (by
        linarith [Kd.one_add_four_mul_Cd_le, Kd.one_le_Cd]))))
  have hmin := (CubeTestParams.freeMinimiser_spec hdef).1
  have hΛ : (C.cells n hn).IsUnion Λ := hR.isUnion_box.of_dvd (C.cells_side_dvd_pi hn)
  refine h.isSupportBackgroundBase_extend (α := K.a₀v / (6 * N)) hfZ hMc le_rfl W
    (𝒩 := siteNbhd Z (Pn.baseRadius K.M₁)) (div_nonneg K.a₁v_pos.le hCd'.le)
    (mul_div_cancel₀ _ hCd'.ne').le hreg hmin (div_pos K.a₀v_pos hN)
    (mul_div_cancel₀ _ hN.ne').le (regularFields_mono ((le_div_iff₀' hN).2 hα)
      (H.mem_regularFields σ η)) subset_rfl ?_ (fun b hb h₀ h₁ ↦ ?_) fun p hp hpZ ↦ ?_
  · -- the collar of `Ω₁` lies in `Z`
    have := C.eM₂_add_two_le
    have := C.eM_le_mT
    have hd := distGE_minimalSeq_Ω_one_of_isUnion (S := C.toScales) (heMc := heMc) (hn := hn)
      (hg := by omega) (fun h1 ↦ hunion.of_dvd (Scales.grid_side_dvd (by omega) (by
        omega : C.eM + n ≤ C.mT + C.k) (by omega))) (pow_pos C.L_pos K.eM₁)
    refine fun x hx ↦ subset_siteNbhd _ _ (by_contra fun hxZ ↦ ?_)
    obtain ⟨y, hy, hxy⟩ := mem_siteNbhd.1 hx
    have h₁ : C.L ^ (eMc + 1) ≤ Blocks.dinf x y - 1 := hd x (mem_compl.2 hxZ) y hy
    replace hxy : Blocks.dinf x y ≤ C.L ^ eMc := hxy
    have h₂ : C.L ^ eMc * 3 ≤ C.L ^ (eMc + 1) := Nat.mul_le_mul_left _ C.three_le_L
    have := pow_pos C.L_pos eMc
    omega
  · refine (apply_eq_background_of_mem_fieldsWithData hmin.1.2 hb h₀ h₁).trans ?_
    rw [cubeData_eq_averages, Data.background_averages]
  · -- a plaquette which leaves `Z` has no corner in `Λ`
    refine le_trans (le_of_eq ?_) (hV p hp hpZ)
    obtain ⟨hlt, -⟩ := mem_plaquettesIn.1 hp
    obtain ⟨z, hz, hzZ⟩ := not_subset.1 fun h' ↦ hpZ (mem_plaquettesIn.2 ⟨hlt, h'⟩)
    have hcorner : ∀ y ∈ plaqCorners p.1 p.2.1 p.2.2, y ∉ Λ := fun y hy hyΛ ↦ by
      have hyz : dinf y z ≤ 1 := dinf_le_iff.2 <| Cubes.near_iff.1 <|
        touch_of_corners hlt.ne (by simpa [plaqCorners] using hy) (by simpa [plaqCorners] using hz)
      have h₁ : C.M * C.L ^ n ≤ dinf y z - 1 := hR.distGE y hyΛ z (mem_compl.2 hzZ)
      have h₂ : 1 ≤ C.M * C.L ^ n := Nat.mul_pos (pow_pos C.L_pos _) (pow_pos C.L_pos _)
      omega
    refine congrArg _ (plaqDev_congr (eqOnBondsIn_toConfig_iff.2 fun b hb ↦ ?_))
    exact Scales.straightExt_apply_eq_of_mem_extensions hΛ (H.mem_criticalSet σ η).1.1
      (hcorner _ (mem_bondsIn.1 hb).1) (hcorner _ (mem_bondsIn.1 hb).2)

end CoreLean.WilsonLoop
