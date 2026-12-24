import CoreLean.WilsonLoop.Core.BackgroundBaseBridge
import CoreLean.WilsonLoop.Core.CubeDataExpField
import CoreLean.WilsonLoop.Core.FreeHessianBase
import CoreLean.WilsonLoop.Core.SupportedMinimiserFamily
import CoreLean.WilsonLoop.Lattice.ConfigCastMove

/-!
# The minimisers with free data as a holomorphic family

Core `prop:box-denominator`, "The exponent", reads the minimiser `U_{n,X}` with free data in the
chart `V ↦ e^{iA} V` of the data at the order `n`, through the fluctuation of
`lem:support-moved-minimiser`.  This file supplies the family for the minimal sequence of a union
`Z` of cubes and an arbitrary field `A` at the order `n`, before the choice of a box.

## Main statements

* `CubeTestParams.exists_freeMinimiser_expField_gauge`: at the rows of `A` the family
  is the free minimiser of the data `e^{iA} V`, up to gauge on the bonds of `Z`.
* `MinimiserConstants.freeSeq_supportGrid`: the grid hypotheses of `thm:support` hold for the
  minimal sequence of `Z`.
* `MinimiserConstants.IsMinimalOrbit.exists_freeMinimiser_family`: the family exists at every small
  regular `V`, with the estimates of `lem:data-action`.

## Implementation notes

The numbers of `thm:support` must fit the numbers `K` of the free minimiser.  This is a hypothesis
on `K` (`m ≤ K.eM₁`, `R₂ ≤ K.R₂`, `K.a₀v ≤ a₀` and the block size of the minimal sequences), as in
`MinimiserConstants.IsMinimalOrbit.exists_free_hessian_base`.

## References

* Core, `prop:box-denominator`, `lem:support-moved-minimiser`, `lem:data-action`, `thm:support`,
  `thm:minimiser`(i), `def:minimal-sequence`, `eq:layer-condition`.
-/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open RetainedVariational SequenceIndex BlockFormDirichlet PairConcrete

variable {N : ℕ} {G : GaugeGroup N} {hG : G.LieInput}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- Data which agree at the bonds of the layers with both ends in `W` have the same rows on the
retained bonds of the support (Core `def:regular-fields`(ii), `def:support`(ii)). -/
theorem Data.EqOnLayers.toLayer_eq {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R]
    {D : DomainSeq S e he R} {W : Finset (Site S.size)} {V V' : Data G S}
    (h : V.EqOnLayers D W V') {c : LBond D.toSeqDom}
    (hc : c ∈ retainedLayerBonds D.toSeqDom (D.toSeqDom.ef '' (D.toSeqDom.ef ⁻¹' S.toTorus W))) :
    V.toLayer D c = V'.toLayer D c := by
  obtain ⟨⟨j, b, hj⟩, rfl⟩ := D.layerBondEquiv.surjective c
  rw [D.ef_preimage_toTorus, DomainSeq.layerBondEquiv_apply,
    DomainSeq.toLBond_mem_retainedLayerBonds_iff] at hc
  rw [DomainSeq.layerBondEquiv_apply, Data.toLayer_toLBond, Data.toLayer_toLBond]
  exact congrArg _ (h.layer j _ b hj hc.1 hc.2)

variable [NeZero N] [CompactSpace G.carrier] {r : ℝ} {hr : G.IsLogRadius r}

omit [NeZero N] [CompactSpace G.carrier] in
/-- A field on a support which is the restriction of a gauge transform of `A` agrees on the bonds of
the support with a gauge transform of itself (Core `def:support`). -/
theorem SupportField.exists_eqOnBondsIn_gauge {n : ℕ} [NeZero n] {S' : Lattices.SeqDom}
    (h : n = SequenceAverages.N0 S') {D : Finset (Site n)} {U : SupportField G D}
    {A : Config N (SequenceAverages.N0 S')} {w : Site (SequenceAverages.N0 S') → Matˣ}
    (hw : ∀ x, w x ∈ G.carrier)
    (e : U.toSupported S' h = restrictSupport S' _ (A.gauge w)) :
    ∃ u : Site n → Matˣ, (∀ x, u x ∈ G.carrier) ∧
      EqOnBondsIn D (A.cast h.symm) ((U.extend 1).toConfig.gauge u) := by
  subst h
  refine ⟨fun x ↦ (w x)⁻¹, fun x ↦ G.carrier.inv_mem (hw x), fun b hb ↦ ?_⟩
  have hb' := congrFun e (bondsInEquiv S' rfl D ⟨b, hb⟩)
  rw [SupportField.toSupported_bondsInEquiv] at hb'
  rw [Config.gauge, GField.toConfig_apply, SupportField.extend_of_mem 1 U hb, hb']
  change A b.1 b.2 = (w b.2)⁻¹ * (w b.2 * A b.1 b.2 * (w (b.2 + unit _ b.1))⁻¹) *
    ((w (b.2 + unit _ b.1))⁻¹)⁻¹
  group

/-- **The minimiser with free data in the chart** (Core `prop:box-denominator`, "The exponent";
`thm:minimiser`(i), `lem:support-moved-minimiser`): a family of minimisers on `Z` at the free
minimiser of `V` gives, at the rows of a field `A` on the bonds of the last layer, the free
minimiser of the data `e^{iA} V` up to a gauge transformation on the bonds of `Z`. -/
theorem CubeTestParams.exists_freeMinimiser_expField_gauge
    {C : CubeSystem} (P : CubeTestParams C G) {𝔱 : TransportRule G C.toScales} {n : ℕ}
    {hn : n ≤ C.k} {Z : Finset (Site C.size)} {V : GField G (C.cellNum n)} {B₃ r' c c' δ₂ β : ℝ}
    {φ : (LBond (P.freeSeq n hn Z).toSeqDom → Mat) →
      Form1 N (SequenceAverages.N0 (P.freeSeq n hn Z).toSeqDom)}
    (H : (P.freeSeq n hn Z).MinimiserHyp P.hr Z P.hG P.a₀v P.a₁v B₃)
    (h : IsSupportedMinimiserFamily (P.freeSeq n hn Z).toSeqDom P.hG
      (Site.cast (P.freeSeq n hn Z).size_eq_N0 '' (Z : Set (Site C.size))) P.a₀v
      ((cubeData C P.hr n hn V).toLayer (P.freeSeq n hn Z))
      (((P.freeMinimiser 𝔱 n hn Z V).extend 1).toConfig.cast (P.freeSeq n hn Z).size_eq_N0)
      r' c c' δ₂ β φ)
    {A : Fin 4 × Site (C.cellNum n) → GaugeGroup.LieSpace P.hG}
    (hA : ∀ b ∉ C.bondsMeeting n hn ((P.freeSeq n hn Z).Ω n), A b = 0)
    (hr' : ‖(P.freeSeq n hn Z).layerRows P.hG n A‖ ≤ r')
    (hd : P.IsFreeDefined 𝔱 n hn Z (expField P.hG V A)) :
    ∃ u : Site C.size → Matˣ, (∀ x, u x ∈ G.carrier) ∧
      EqOnBondsIn Z
        (expMul (C.spacing 0) (Form1.cast (P.freeSeq n hn Z).size_eq_N0.symm
            (φ ((P.freeSeq n hn Z).layerRows P.hG n A)))
          ((P.freeMinimiser 𝔱 n hn Z V).extend 1).toConfig)
        (((P.freeMinimiser 𝔱 n hn Z (expField P.hG V A)).extend 1).toConfig.gauge u) := by
  obtain ⟨w₀, hw₀, hm⟩ := h.minimal ((P.freeSeq n hn Z).layerRows P.hG n A)
    ⟨DomainSeq.lieRows_mem_lie _, hr'⟩
  have hreg := (CubeTestParams.isFreeDefined_iff_isRegularData H.toMinimiserUniquenessHyp).1 hd
  have heq := (P.freeSeq n hn Z).eqOnLayers_cubeData_expField P.hr (P.freeSeq_Ω_succ n hn Z) hA V Z
  rw [← (P.freeSeq n hn Z).ef_preimage_toTorus] at hm
  obtain ⟨w, hw, -, he⟩ := H.minimalOrbit.exists_supported_minimiser_gauge H.two_mul_L_le
    H.supportCollar H.a₀v_nonneg H.a₀v_le H.a₁v_nonneg le_rfl hreg
    (CubeTestParams.freeMinimiser_spec hd).1 hw₀
    (fun c hc ↦ (heq.toLayer_eq hc).symm) hm
  obtain ⟨u, hu, he'⟩ := SupportField.exists_eqOnBondsIn_gauge _ hw he
  refine ⟨u, hu, ?_⟩
  have ha : aC (P.freeSeq n hn Z).toSeqDom = (C.spacing 0 : ℂ) := by
    change ((SequenceAverages.a0 (P.freeSeq n hn Z).toSeqDom : ℝ) : ℂ) = _
    exact congrArg _ (DomainSeq.a0_toSeqDom _)
  rwa [expMul_cast, Config.cast_cast, ha] at he'

/-- **The grid of the support theorem in the minimal sequence of a region** (Core
`eq:layer-condition`, `def:minimal-sequence`, `thm:support`): for `M_c ≥ L K.R₂ K.M₁`, with numbers
`K` above those of the support theorem, a union of cubes of `π_n` is a wide support of its minimal
sequence. -/
theorem MinimiserConstants.freeSeq_supportGrid {L m R₂ : ℕ} (hL : 4 ≤ L)
    {K : MinimiserConstants G r L} (hmK : m ≤ K.eM₁) (hR : R₂ ≤ K.R₂) {eMc : ℕ}
    (hMc : L * K.R₂ * K.M₁ ≤ L ^ eMc)
    {C : CubeSystem} (hCL : C.L = L) (heMc : eMc ≤ C.mT) (hM₂ : eMc ≤ C.eM₂) {n : ℕ} (hn : n ≤ C.k)
    {Z : Finset (Site C.size)} (hZ : (C.pi n hn).IsUnion Z) :
    m ≤ eMc ∧ C.L * R₂ * C.L ^ m ≤ C.L ^ eMc ∧ 10 * C.L ^ eMc < C.L ^ C.mT ∧
      RetainedSupportWideCollar ((K.cubeTestParams hr hG C eMc heMc).freeSeq n hn Z).toSeqDom m R₂
        (C.toTorus Z) := by
  subst L
  have hk' : K.R₂ * K.M₁ ≤ C.L ^ eMc :=
    (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ C.L_pos)).trans hMc
  have hm := hmK.trans (K.eM₁_le_of_mul_le hk')
  have hpow : C.L ^ m ≤ K.M₁ := Nat.pow_le_pow_right C.L_pos hmK
  have hcol : R₂ + 1 ≤ C.L * K.R₂ :=
    (show R₂ + 1 ≤ 3 * K.R₂ by have := K.R₂_pos; omega).trans
      (Nat.mul_le_mul_right _ C.three_le_L)
  let hS := (K.cubeTestParams hr hG C eMc heMc).freeSeqSupport (eM₁ := m) (heM₁ := by omega)
    (Nat.succ_pos R₂) K.M₁_pos ((Nat.mul_le_mul hcol hpow).trans hMc) hM₂ hZ
  have hW := hS.retainedSupportWideCollar (Nat.lt_succ_self R₂)
  unfold hS at hW
  erw [CubeTestParams.freeSeqSupport_sites] at hW
  refine ⟨hm, (Nat.mul_le_mul (Nat.mul_le_mul_left C.L hR) hpow).trans hMc, ?_, hW⟩
  calc
    _ < C.L ^ 2 * C.L ^ eMc := Nat.mul_lt_mul_of_pos_right (by nlinarith)
      (pow_pos C.L_pos _)
    _ = C.L ^ (eMc + 2) := by ring
    _ ≤ _ := Nat.pow_le_pow_right C.L_pos (by have := C.eM₂_add_two_le; have := C.eM_le_mT; omega)

/-- **The minimisers with free data in the chart of `lem:data-action`** (Core
`prop:box-denominator`, "The exponent"; `lem:data-action`(i)–(ii)).  There are numbers, chosen
before the sequence, such that at regular data `V` with `ε ≤ ε_s` on a union `Z` of cubes there is a
holomorphic family `φ` of the minimisers on `Z`, based at the free minimiser of `V`, with the
estimates of `lem:data-action`.  For a field `A` with `‖A‖_∞ ≤ r_s` which vanishes off the bonds
meeting the last domain, the free minimiser of `e^{iA} V` is defined and is `e^{ia₀φ(A)}` times
that of `V` up to gauge on the bonds of `Z`. -/
theorem MinimiserConstants.IsMinimalOrbit.exists_freeMinimiser_family [ConnectedSpace G.carrier]
    {L m R₁ R₂ : ℕ} {ρ c C' a₀ a₁ B₃ β : ℝ} (hL : 28 ≤ L)
    {K : MinimiserConstants G r L} (hk : K.IsMinimalOrbit hr hG)
    (hbg : RetainedVariationalProblemOnSupportAt hG L m R₁ R₂ ρ c C' a₀ a₁ B₃ β)
    (hmK : m ≤ K.eM₁) (hR₂ : 4 * L ≤ R₂) (hR : R₂ ≤ K.R₂) (ha : K.a₀v ≤ a₀) (ha₁ : 0 < a₁)
    (hB₃ : 0 < B₃) :
    ∃ εs rs B₆ B₆' δ₂ CG ϱ : ℝ, 0 < εs ∧ 0 < rs ∧ 0 < B₆ ∧ 0 ≤ B₆' ∧ 0 < δ₂ ∧ 1 ≤ CG ∧
    ∀ eMc : ℕ, L * K.R₂ * K.M₁ ≤ L ^ eMc → ϱ ≤ ((27 * L ^ eMc : ℕ) : ℝ) →
    ∀ C : CubeSystem, C.L = L → ∀ heMc : eMc ≤ C.mT, eMc ≤ C.eM₂ →
    ∀ (𝔱 : TransportRule G C.toScales) (n : ℕ) (hn : n ≤ C.k)
      (Z : Finset (Site C.size)), (C.pi n hn).IsUnion Z →
    ∀ (V : GField G (C.cellNum n)) (ε : ℝ), 0 ≤ ε → ε ≤ εs → C.PlaqSmallOn n hn Z ε V →
    let P := K.cubeTestParams hr hG C eMc heMc
    let D := P.freeSeq n hn Z
    let T := D.toSeqDom
    let W := Site.cast D.size_eq_N0 '' (Z : Set (Site C.size))
    let V₀ := (cubeData C hr n hn V).toLayer D
    let U₀ := ((P.freeMinimiser 𝔱 n hn Z V).extend 1).toConfig.cast D.size_eq_N0
    ∃ φ, IsDataAction (S := T) hG W U₀ V₀ a₀ (B₃ * ε) rs CG φ ∧
      IsSupportedMinimiserFamily T hG W K.a₀v V₀ U₀ rs B₆ B₆' δ₂ β φ ∧
      ∀ A : Fin 4 × Site (C.cellNum n) → GaugeGroup.LieSpace hG,
        (∀ b ∉ C.bondsMeeting n hn (D.Ω n), A b = 0) →
        (∀ b, ‖GaugeGroup.LieSpace.val (A b)‖ ≤ rs) →
        P.IsFreeDefined 𝔱 n hn Z (expField hG V A) ∧
        ∃ u : Site C.size → Matˣ, (∀ x, u x ∈ G.carrier) ∧
          EqOnBondsIn Z
            (expMul (C.spacing 0) (Form1.cast D.size_eq_N0.symm (φ (D.layerRows hG n A)))
              ((P.freeMinimiser 𝔱 n hn Z V).extend 1).toConfig)
            (((P.freeMinimiser 𝔱 n hn Z (expField hG V A)).extend 1).toConfig.gauge u) := by
  obtain ⟨εs, rs, B₆, B₆', δ₂, CG, ϱ, _, hεs, hrs, hB₆, hB₆', hδ₂, hCG, H⟩ :=
    hbg.exists_minimiserFamily (by omega) hR₂ hB₃ ha₁ K.a₀v_pos ha
  obtain ⟨c₀, C₀, hc₀, hC₀, Hreg⟩ := exists_isRegularData_expMul hr hG L
  -- The radius of the data which keeps the moved data regular with the constant of `K`.
  let ε₂ := min c₀ (K.a₁v / C₀)
  have hε₂ : 0 < ε₂ := lt_min hc₀ (div_pos K.a₁v_pos (by linarith))
  have hcut : C₀ * ε₂ ≤ K.a₁v := (le_div_iff₀' (by linarith)).1 (min_le_right _ _)
  refine ⟨min εs (min ε₂ (avgDomainConst N r L)), min rs ε₂, B₆, B₆', δ₂, CG, ϱ,
    lt_min hεs (lt_min hε₂ (avgDomainConst_pos hr.pos (by omega))), lt_min hrs hε₂,
    hB₆, hB₆', hδ₂, hCG, ?_⟩
  intro eMc hMc hϱ C hCL heMc hM₂ 𝔱 n hn Z hZ V ε hε hεs' hV P D T W V₀ U₀
  obtain ⟨hm, hM, hw, hW⟩ :=
    MinimiserConstants.freeSeq_supportGrid (K := K) (hr := hr) (hG := hG) (by omega) hmK hR
      hMc hCL heMc hM₂ hn hZ
  subst L
  have hk' : K.R₂ * K.M₁ ≤ C.L ^ eMc :=
    (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ C.L_pos)).trans hMc
  have hH := hk.minimiserHyp_freeSeq (C := C) rfl heMc hk' hM₂ hn hZ
  have hreg := P.isRegularData_cubeData_freeSeq hV hε (hZ.of_dvd (C.cells_side_dvd_pi hn))
  have hdef : P.IsFreeDefined 𝔱 n hn Z V :=
    (CubeTestParams.isFreeDefined_iff_isRegularData hH.toMinimiserUniquenessHyp).2
      (hreg.mono (hεs'.trans ((min_le_right _ _).trans (min_le_left _ _)) |>.trans
        ((le_mul_of_one_le_left hε₂.le (by linarith)).trans hcut)))
  have hM₁ : 2 * C.L ≤ K.M₁ :=
    C.toScales.two_mul_L_le_sq.trans (Nat.pow_le_pow_right C.L_pos K.two_le_eM₁)
  have hmin := (supportedMinimalField_toSupported_iff hr hH.two_mul_L_le hH.supportCollar hG
    K.a₀v_pos.le K.a₀v_le_regAvgSmallConst).2 (CubeTestParams.freeMinimiser_spec hdef).1
  let Y := P.freeSeqSupport (eM₁ := K.eM₁)
    (heM₁ := by have := K.eM₁_le_of_mul_le hk'; omega) K.R₂_pos (pow_pos C.L_pos _) hk' hM₂ hZ
  have heM₁ : 1 ≤ K.eM₁ := by have := K.two_le_eM₁; omega
  have hregS := (Y.isRegularData_iff hr heM₁ hH.two_mul_L_le
    (hεs'.trans ((min_le_right _ _).trans (min_le_right _ _)))).1 hreg
  change SupportedRegularData T W V₀ ε at hregS
  have H' := H D.toSeqDom rfl hm hM le_rfl hϱ hw (C.toTorus Z) hW
  have e : (WalkLocal.retainedBaseReblock D.toSeqDom m hm
      (WalkLocal.retained_base_cells hm)).ef ⁻¹' C.toTorus Z = W :=
    D.ef_preimage_toTorus Z
  dsimp only at H'
  rw [e] at H'
  obtain ⟨_, _, _, _, _, _, hda, hf⟩ := H' ε V₀
    ((P.freeMinimiser 𝔱 n hn Z V).toSupported T D.size_eq_N0) hε (hεs'.trans (min_le_left _ _))
    (Data.toLayer_mem _ _) hregS hmin
  have hU : supportedConfigValue (WalkLocal.retainedBaseReblock D.toSeqDom m hm
      (WalkLocal.retained_base_cells hm)) W
      ((P.freeMinimiser 𝔱 n hn Z V).toSupported T D.size_eq_N0) = U₀ :=
    SupportField.supportedConfigValue_toSupported ..
  rw [hU] at hda hf
  refine ⟨_, hda.mono (min_le_left _ _), hf.mono (min_le_left _ _), fun A hA hAr ↦ ?_⟩
  have hAs (j) (b : Fin 4 × Site (C.cellNum j)) : ‖GaugeGroup.LieSpace.val
      (Pi.single (M := fun i ↦ Fin 4 × Site (C.cellNum i) → GaugeGroup.LieSpace hG) n A j b)‖ ≤
        min rs ε₂ := by
    obtain rfl | hj := eq_or_ne j n
    · rw [Pi.single_eq_same]
      exact hAr b
    · rw [Pi.single_eq_of_ne hj, Pi.zero_apply, map_zero, norm_zero]
      exact (lt_min hrs hε₂).le
  have hdA : P.IsFreeDefined 𝔱 n hn Z (expField hG V A) := by
    refine (CubeTestParams.isFreeDefined_iff_isRegularData hH.toMinimiserUniquenessHyp).2 ?_
    refine ((D.eqOnLayers_cubeData_expField hr (P.freeSeq_Ω_succ n hn Z) hA V Z).isRegularData_iff
      hH.two_mul_L_le hH.mem_of_dinf_le_two_mul).2 ?_
    refine (Hreg rfl D hH.two_mul_L_le Y heM₁ (by omega) hε₂.le (min_le_left _ _)
      (hreg.mono (hεs'.trans ((min_le_right _ _).trans (min_le_left _ _)))) _ ?_).mono hcut
    exact fun j _ b _ _ _ ↦ (hAs j b).trans (min_le_right _ _)
  exact ⟨hdA, P.exists_freeMinimiser_expField_gauge hH (hf.mono (min_le_left _ _)) hA
    (D.norm_lieRows_le (lt_min hrs hε₂).le hAs) hdA⟩

end CoreLean.WilsonLoop
