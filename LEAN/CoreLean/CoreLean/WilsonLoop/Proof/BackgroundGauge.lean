module

public import CoreLean.RetainedSupportedMinimalOrbitUniform
public import CoreLean.WilsonLoop.Core.BoxFrameCover
public import CoreLean.WilsonLoop.Core.CubeComparison
public import CoreLean.WilsonLoop.Core.EnlargeSitesDistance
public import CoreLean.WilsonLoop.Core.MinimalSequenceBridge
public import CoreLean.WilsonLoop.Core.MinimalSequenceDepth
public import CoreLean.WilsonLoop.Core.StepWordExpansion
public import CoreLean.WilsonLoop.Core.SupportRestrictAverages

/-!
# A gauge bounded by the local curvature

## Main statement

* `exists_gauge_background_norm_le` proves [WL] `lem:background-gauge` for a critical field
  on a support, in units of the top scale. The field need only be critical for the original
  sequence. Its regularity constant on the whole support does not enter the conclusion.

## Implementation notes

* Use the minimal sequence of a union of top cubes around the given cube. Its top domain
  contains even the collar for the gauge estimate. On this support the fine plaquette test
  controls the averages at every scale with constant `2E`.
* Use the covering cube conclusion of Core `thm:minimiser`(iii) directly. The factor `1/2`
  there cancels the `2` in the regularity of the data. The cube lift reads the forward
  differences also on the last face.

## References

* [WL] `lem:background-gauge`, `eq:background-gauge-conditions`, `eq:background-gauge`.
* Core `def:minimal-sequence`, `prop:regular-averages`(ii), `prop:comparison`(i),
  `thm:support`, `thm:minimiser`(i)–(iii), `eq:minimiser-regularity`.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks Lattices LatticePaths RetainedGauge RetainedVariational

variable {N : ℕ} {G : GaugeGroup N} {S : Scales}

open Transports

/-! ### The cube and the support -/

/-- Offsets of the fine sites of an aligned cube with a margin, in the lift starting at
`x₀` ([WL] `lem:background-gauge`). -/
private theorem mem_background_cube {n w q : ℕ} {x₀ : Site n} {B : CoverGridBox}
    (hw : Odd w) (hcorner : ∀ i, B.firstFine w 0 i = ((x₀ i).val : ℤ))
    (hside : ∀ i, B.cells i * w = q) (d : ℕ) (z : CoverSite) :
    z ∈ B.fineSites w d ↔ ∀ i, ((x₀ i).val : ℤ) - d ≤ z i ∧ z i < (x₀ i).val + (q : ℤ) + d := by
  have hw' : 2 * ((w / 2 : ℕ) : ℤ) + 1 = w := by obtain ⟨l, hl⟩ := hw; omega
  refine forall_congr' fun i ↦ ?_
  have h₀ := hcorner i
  simp only [CoverGridBox.firstFine, Nat.cast_zero, sub_zero] at h₀
  have h₁ : (w : ℤ) * (B.firstCell i + B.cells i - 1) + (w / 2 : ℕ) =
      (x₀ i).val + (q : ℤ) - 1 := by
    rw [← hside i, Nat.cast_mul]
    linarith
  rw [h₀, h₁]
  omega

/-- The image of the enlarged grid cube lies in the closed cells of the corresponding
site neighbourhood ([WL] `lem:background-gauge`, Core `eq:minimiser-cube`). -/
private theorem mem_toTorus_of_mem_background_cube {w q d : ℕ} {x₀ : Site S.size}
    {B : CoverGridBox} (hw : Odd w) (hcorner : ∀ i, B.firstFine w 0 i = ((x₀ i).val : ℤ))
    (hside : ∀ i, B.cells i * w = q) {z : Fin 4 → ℝ}
    (hz : z ∈ minimalOrbitCoverBox (eta S.L S.k) B w d) :
    (fun i ↦ (z i : AddCircle (ellT S.L S.mT))) ∈
      S.toTorus (siteNbhd (Cubes.box x₀ fun _ ↦ q) d) := by
  obtain ⟨y, hy, hzy⟩ := B.exists_mem_fineSites_abs_sub_le (eta_pos S.L_pos) hw hz
  have hy' := (mem_background_cube hw hcorner hside d y).1 hy
  have hq : 0 < q := (hside 0) ▸ Nat.mul_pos (B.cells_pos 0) hw.pos
  let v : CoverSite := fun i ↦ max ((x₀ i).val : ℤ) (min (y i) ((x₀ i).val + (q : ℤ) - 1))
  refine S.coe_mem_toTorus_of_abs_sub_le (mem_siteNbhd.2 ⟨ofs 0 v, ofs_mem_box ?_, ?_⟩) hzy
  · intro i
    dsimp only [v]
    omega
  · apply dinf_ofs_le
    intro i
    have := hy' i
    rw [abs_le]
    dsimp only [v]
    omega

/-- Five layers of cubes suffice for the top domain of the minimal sequence to contain
the whole one-block neighbourhood of `Q` ([WL] `lem:background-gauge`). -/
private theorem siteNbhd_subset_background_top {e m : ℕ} (he : e ≤ S.mT) (hm : m ≤ e)
    (hL : 11 ≤ S.L) (Q : Finset (Site S.size)) :
    siteNbhd Q (S.L ^ e * S.L ^ S.k) ⊆
      (minimalSeq S e (S.L ^ m)
        ((S.grid (e + S.k) (Nat.add_le_add_right he _)).enlargeSites 5 Q)
        he S.k le_rfl).Ω S.k := by
  let g := S.grid (e + S.k) (Nat.add_le_add_right he _)
  have hg : g.side = S.L ^ e * S.L ^ S.k := pow_add _ _ _
  apply subset_minimalSeq_Ω_of_distGE le_rfl
  refine DistGE.mono (hD := minimalDepth_le_four_mul hL (Nat.pow_le_pow_right S.L_pos hm) S.k)
    ?_ Subset.rfl Subset.rfl
  intro x hx y hy
  obtain ⟨z, hz, hyz⟩ := mem_siteNbhd.1 hy
  have hxz := (g.distGE_enlargeSites_compl 5 Q).symm x hx z hz
  rw [hg] at hxz
  have h := dinf_triangle x y z
  rw [mul_assoc]
  omega

variable {e R : ℕ} {he : e ≤ S.mT} {D : DomainSeq S e he R}
  {W : Finset (Site S.size)} {U : GField G S.size} {B : CoverGridBox}
  {w : ℕ} {s E : ℝ}

/-- **The data on the support** in [WL] `lem:background-gauge`. On a union of top cells,
the fine plaquette test gives `2E` on every layer, including bonds read by averaging the
previous layer. -/
theorem isRegularData_averages_of_top_cells [NeZero N] [CompactSpace G.carrier] {r : ℝ}
    (hr : G.IsLogRadius r) (hW : (S.cells S.k le_rfl).IsUnion W)
    (hE : 0 ≤ E) (hc : E ≤ regAvgSmallConst G r S.L)
    (hU : ∀ x μ ν, plaqCorners x μ ν ⊆ W →
      (plaqDev U (x, μ, ν) : ℝ) ≤ E * S.spacing 0 ^ 2) :
    IsRegularData hr D W (Data.averages hr U) (2 * E) := by
  intro j hj p _ hp
  rw [dataPlaqField_averages]
  refine plaqDev_fieldAverage_le_two_mul_of_cells S hr le_rfl hW hj hE hc (fun x μ ν hx ↦
    (hU x μ ν hx).trans ?_) p hp
  have hj' : S.spacing j ≤ 1 := by
    simpa [Scales.spacing] using S.spacing_monotone hj
  have := S.spacing_pos 0
  gcongr
  exact le_div_iff₀ (S.spacing_pos j) |>.2 (mul_le_of_le_one_right this.le hj')

/-! ### The supported orbit -/

/-- Pull the gauge of the chosen minimiser back along its orbit ([WL] `lem:background-gauge`,
the product `u' g⁻¹`). Only the bonds of the support are used. -/
private theorem exists_isCoverGauge_of_orbit [NeZero R]
    {X : SupportedConfig D.toSeqDom (D.toSeqDom.ef ⁻¹' S.toTorus W) N}
    {g : Site (SequenceAverages.N0 D.toSeqDom) → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    (hg : ∀ x, g x ∈ G.carrier)
    (hX : restrictSupport D.toSeqDom (D.toSeqDom.ef ⁻¹' S.toTorus W)
      (U.toConfig.cast D.size_eq_N0) = gaugeSupportedConfig _ _ g X)
    (hW : ∀ z ∈ B.fineSites w 0, ofs 0 z ∈ W) {K : ℝ}
    (hcov : ∃ u A, MinimalOrbitCubeGauge (G := G) D.toSeqDom
      (supportedConfigValue _ _ X) B w S.k K A u) :
    ∃ u A, IsCoverGauge S G S.k K (B.fineSites w 0) U.toConfig u A := by
  obtain ⟨u, A, hu, hA, heq, hbd⟩ := hcov
  let π := reduceCover (SequenceAverages.N0 D.toSeqDom)
  have hπ (z : CoverSite) (hz : z ∈ B.fineSites w 0) : π z ∈ D.toSeqDom.ef ⁻¹' S.toTorus W := by
    unfold π
    rw [D.ef_preimage_toTorus, reduceCover_eq_cast_ofs D.size_eq_N0]
    exact Set.mem_image_of_mem _ (hW z hz)
  refine ⟨fun z ↦ u z * (g (π z))⁻¹, A, ?_, hA, ?_, ?_⟩
  · exact fun z hz ↦ G.carrier.mul_mem (hu z hz) (G.carrier.inv_mem (hg _))
  · intro i z hz hz'
    have hstep : π (z + coverUnit i) = π z + unit _ i := reduceCover_step _ _ _
    have hb : (i, π z) ∈ supportBondSet D.toSeqDom (D.toSeqDom.ef ⁻¹' S.toTorus W) :=
      ⟨hπ z hz, hstep ▸ hπ _ hz'⟩
    have hval : U.toConfig i (ofs 0 z) = g (π z) *
        supportedConfigValue _ _ X i (π z) * (g (π (z + coverUnit i)))⁻¹ := by
      rw [hstep, supportedConfigValue, dite_eq_left hb]
      have ht := congrFun hX ⟨(i, π z), hb⟩
      rw [gaugeSupportedConfig_apply] at ht
      change U.toConfig.cast D.size_eq_N0 i (reduceCover _ z) = _ at ht
      rw [reduceCover_eq_cast_ofs D.size_eq_N0, Config.cast_apply_cast] at ht
      exact ht
    have he := heq i z hz hz'
    rw [D.a0_toSeqDom] at he
    rw [hval, ← he]
    dsimp only [π]
    group
  · rw [D.a0_toSeqDom, D.sp_toSeqDom] at hbd
    exact hbd

/-- The current bound on a region of the top domain with one extra layer of sites in
the support ([WL] `lem:background-gauge`, Core `eq:plaquette-regular`). -/
private theorem norm_current_le_of_mem_regularFields {hG : G.LieInput} {α : ℝ}
    (h : SupportField.restrict W U ∈ regularFields D W hG α)
    {Q : Finset (Site S.size)} (hQ : Q ⊆ D.Ω S.k) (hW : siteNbhd Q 1 ⊆ W) :
    ∀ b ∈ bondsIn Q, ‖current (S.spacing 0 : ℂ) hG U.toConfig b.1 b.2‖ ≤ α := by
  intro b hb
  have hinner : b ∈ innerBondsIn W :=
    innerBondsIn_mono hW (mk_mem_innerBondsIn_siteNbhd (mem_bondsIn.1 hb).1 b.1)
  have hj := ((restrict_mem_regularFields_iff U).1 h).2 S.k le_rfl b hinner (bondsIn_mono hQ hb)
  simpa [Scales.spacing] using hj

/-- Read the supported covering gauge on the torus, extending the gauge by the identity
outside the cube ([WL] `eq:background-gauge`). -/
private theorem exists_gauge_of_background_cover {K J : ℝ} {x₀ : Site S.size} {q : ℕ}
    {u : CoverSite → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    {A : Fin 4 → CoverSite → Matrix (Fin N) (Fin N) ℂ} {P : Set CoverSite}
    {hG : G.LieInput} (hq : q < S.size)
    (hlift : ∀ x ∈ Cubes.box x₀ (fun _ ↦ q), cubeLift x₀ x ∈ P)
    (h : IsCoverGauge S G S.k K P U.toConfig u A)
    (hj : ∀ b ∈ bondsIn (Cubes.box x₀ fun _ ↦ q),
      ‖current (S.spacing 0 : ℂ) hG U.toConfig b.1 b.2‖ ≤ J) :
    ∃ (u : GaugeTransform G.carrier S.size) (A : Form1 N S.size),
      (∀ μ x, A μ x ∈ G.lie) ∧
      (∀ b ∈ bondsIn (Cubes.box x₀ fun _ ↦ q),
        (u • U).toConfig b.1 b.2 = expU (Complex.I • ((S.spacing 0 : ℂ) • A b.1 b.2)) ∧
        ‖A b.1 b.2‖ ≤ K ∧ ‖current (S.spacing 0 : ℂ) hG U.toConfig b.1 b.2‖ ≤ J) ∧
      ∀ x ∈ Cubes.box x₀ (fun _ ↦ q), ∀ i, ‖gradU (S.spacing 0 : ℂ) 1 A i x‖ ≤ K := by
  let Q := Cubes.box x₀ fun _ ↦ q
  let v : GaugeTransform G.carrier S.size := GaugeTransform.ofFun fun x ↦
    if hx : x ∈ Q then ⟨u (cubeLift x₀ x), h.gauge_mem _ (hlift x hx)⟩ else 1
  have hv (x) (hx : x ∈ Q) : (v x : (Matrix (Fin N) (Fin N) ℂ)ˣ) = u (cubeLift x₀ x) := by
    simp [v, GaugeTransform.ofFun, hx]
  have hsp : S.spacing S.k = 1 := by simp [Scales.spacing]
  refine ⟨v, fun μ x ↦ A μ (cubeLift x₀ x), fun μ x ↦ h.form_mem _ _, ?_, ?_⟩
  · intro b hb
    obtain ⟨hx, hx'⟩ := mem_bondsIn.1 hb
    have hz' := hlift _ hx'
    rw [cubeLift_add_unit hq hx] at hz'
    have heq := h.gauge_eq b.1 _ (hlift _ hx) hz'
    rw [ofs_cubeLift] at heq
    refine ⟨?_, ?_, hj b hb⟩
    · rw [GField.toConfig_smul_eq_gauge, Config.gauge, hv _ hx, hv _ hx', cubeLift_add_unit hq hx]
      exact heq
    · simpa only [hsp, one_mul] using (h.bounds b.1 _ (hlift _ hx)).1
  · intro x hx i
    rw [gradU_comp_cubeLift A _ hq hx]
    simpa only [hsp, one_pow, one_mul] using (h.bounds i.2 _ (hlift _ hx)).2.1 i.1

variable [NeZero N] [CompactSpace G.carrier] [ConnectedSpace G.carrier]
  {r : ℝ} {hr : G.IsLogRadius r} {hG : G.LieInput} {a₀ a₁ B₃ : ℝ}
  {m R₂ : ℕ} {V : Data G S}

/-- **Current and gauge on the second sequence** of [WL] `lem:background-gauge`. Apply Core
`thm:minimiser` on the support to the data of a critical field. The improved regularity is
invariant on the orbit, and the gauge is transported from its chosen representative. -/
private theorem exists_isCoverGauge_of_critical [NeZero R]
    (hK : RetainedSupportOrbitAtCutoffs hG S.L e R₂ a₀ a₁ B₃)
    (ha₀ : 0 ≤ a₀) (hc : a₀ ≤ regAvgSmallConst G r S.L) (hB : 0 ≤ B₃)
    (hR : R₂ ≤ R) (ht : 10 * S.L ^ e < S.L ^ S.mT) (hRM : 2 * S.L ≤ R * S.L ^ e)
    (hW : D.HasCollar W) (hW' : RetainedSupportWideCollar D.toSeqDom e R₂ (S.toTorus W))
    (hgrid : (S.grid 1 (S.one_le_mT.trans le_self_add)).IsUnion W)
    (hcrit : IsCritical hr D W hG a₀ V (SupportField.restrict W U))
    (hE : 0 ≤ E) (hε : 2 * E ≤ a₁) (havg : 2 * E ≤ avgDomainConst N r S.L)
    (hV : IsRegularData hr D W V (2 * E))
    (hw : w = S.L ^ e * S.L ^ S.k) (hB₀ : ∀ i, B.cells i = B.cells 0)
    (hs : s = (B.cells 0 : ℝ) * (S.L ^ e : ℕ))
    (hmin : 2 * (R₂ : ℝ) * (S.L ^ e : ℕ) ≤ s)
    (hmax : s * E ≤ a₁ * R₂ * (S.L ^ e : ℕ))
    (htouch : ∃ z, z ∈ B.fineSites w 0)
    (hsub : ∀ z ∈ B.fineSites w 0, ofs 0 z ∈ W)
    (hpad : ∀ z ∈ minimalOrbitCoverBox (eta S.L S.k) B w (2 * R₂ * w),
      (fun i ↦ (z i : AddCircle (ellT S.L S.mT))) ∈ S.toTorus (D.Ω S.k) ∩ S.toTorus W) :
    SupportField.restrict W U ∈ regularFields D W hG (B₃ * (2 * E)) ∧
      ∃ u A, IsCoverGauge S G S.k (s * B₃ * E) (B.fineSites w 0) U.toConfig u A := by
  have hdata := (isRegularData_iff_supportedRegularData_of_le_avgDomainConst hr hRM
    hW.Ω_one_subset hgrid havg).1 hV
  rw [← D.ef_preimage_toTorus] at hdata
  obtain ⟨X, hX, -, horbit, -, hcover⟩ := hK D.toSeqDom rfl rfl hR ht (S.toTorus W)
    hW' _ (Data.toLayer_mem D V) (2 * E) (by positivity) hε hdata
  have hcrit' := (isCritical_iff_supported hRM (DomainSeq.supportCollar_iff.2 hW)
    ha₀ hc).1 hcrit
  rw [isSupportedCritical_iff, SupportField.toSupported_restrict, ← D.ef_preimage_toTorus] at hcrit'
  obtain ⟨g, hg, -, heq⟩ := (horbit _).1 hcrit'
  constructor
  · have hr' := gauge_supported_regular _ hG _ G.carrier_le_complexified g hg X hX
    rw [← heq, D.ef_preimage_toTorus, ← SupportField.toSupported_restrict] at hr'
    exact (supportedRegularField_toSupported_iff hG _ _ (by positivity)).1 hr'
  apply exists_isCoverGauge_of_orbit hg heq hsub
  have hsp : sp D.toSeqDom.L D.toSeqDom.k S.k = 1 := by
    rw [D.sp_toSeqDom]
    simp [Scales.spacing]
  have hreg (z) (hz : z ∈ minimalOrbitCoverBox (SequenceAverages.a0 D.toSeqDom) B w
      (2 * R₂ * w)) :
      minimalOrbitCoverProjection D.toSeqDom z ∈
        (D.toSeqDom.Ω (S.k - 1) \ D.toSeqDom.Ω (S.k + 1)) ∩ S.toTorus W := by
    have h := hpad z hz
    rw [D.toSeqDom_Ω, D.toSeqDom_Ω, D.Ω_eq_empty _ (Nat.lt_succ_self _),
      Scales.toTorus_empty]
    exact ⟨⟨Scales.toTorus_mono (D.Ω_anti (Nat.sub_le _ _)) h.1, fun hn ↦ hn⟩, h.2⟩
  obtain ⟨y, hy⟩ := htouch
  have hy' := minimalOrbit_coverBox_mem_of_fine D.toSeqDom B hy
  have hy'' := minimalOrbit_coverBox_mem_of_fine D.toSeqDom B
    (B.fineSites_mono_margin w (Nat.zero_le (2 * R₂ * w)) hy)
  have ht' := (hpad _ hy'').1
  have hcov := hcover.minimiserCoverData _ _ _ _ _ _ _ _ _ S.k le_rfl B hB₀
  subst w
  simp only [hsp, mul_one, div_one] at hcov
  rw [show D.toSeqDom.L ^ e = S.L ^ e from rfl, ← hs] at hcov
  have h := hcov hmin (by linarith only [hmax]) ⟨_, hy', ht'⟩ hreg
  rw [show s * (B₃ * (2 * E) / 2) = s * B₃ * E by ring] at h
  exact h

/-! ### The gauge on the torus -/

/-- **[WL] `lem:background-gauge`**, `eq:background-gauge`. Use the Core numbers witnessing
`thm:minimiser` on supports. We allow any critical field on a collared support `W`, with
the enlarged cube in its top domain. Earlier domains need not be full. The cube of
side `s` need only align with the `M₁` grid and have side at least `2 R₂ M₁`. Its fine
side is `q`. Only the cube itself needs to fit strictly within a period. Of
`eq:background-gauge-conditions`, only the last condition is needed. It implies
`2E ≤ a₁ ≤ a₀ ≤ c₂`, and comparison uses the field's own averages without moving the data.
When `E = 0` the transformed bonds are the identity and the current vanishes. -/
theorem exists_gauge_background_norm_le [NeZero R]
    (hK : RetainedSupportOrbitAtCutoffs hG S.L m R₂ a₀ a₁ B₃)
    (hc : a₀ ≤ regAvgSmallConst G r S.L) (ha₁ : a₁ ≤ a₀) (hB : 0 ≤ B₃)
    (hL : 11 ≤ S.L) (hk : 1 ≤ S.k) (hm : 2 ≤ m) (hR : 1 ≤ R₂)
    (hM : S.L * R₂ * S.L ^ m ≤ S.L ^ e)
    (hW : D.HasCollar W) (hcrit : IsCritical hr D W hG a₀ V (SupportField.restrict W U))
    {x₀ : Site S.size} {q : ℕ} (hq : q < S.size)
    (hcorner : ∀ i, B.firstFine (S.L ^ m * S.L ^ S.k) 0 i = ((x₀ i).val : ℤ))
    (hB₀ : ∀ i, B.cells i = B.cells 0) (hqB : q = B.cells 0 * (S.L ^ m * S.L ^ S.k))
    (hs : s = (B.cells 0 : ℝ) * (S.L ^ m : ℕ))
    (hmin : 2 * (R₂ : ℝ) * (S.L ^ m : ℕ) ≤ s)
    (hQ : siteNbhd (Cubes.box x₀ fun _ ↦ q) (15 * (S.L ^ e * S.L ^ S.k)) ⊆ D.Ω S.k)
    (hE : 0 ≤ E)
    (hmax : s * E ≤ a₁ * R₂ * (S.L ^ m : ℕ))
    (hU : ∀ x μ ν, plaqCorners x μ ν ⊆
      siteNbhd (Cubes.box x₀ fun _ ↦ q) (15 * (S.L ^ e * S.L ^ S.k)) →
      (plaqDev U (x, μ, ν) : ℝ) ≤ E * S.spacing 0 ^ 2) :
    ∃ (u : GaugeTransform G.carrier S.size) (A : Form1 N S.size),
      (∀ μ x, A μ x ∈ G.lie) ∧
      (∀ b ∈ bondsIn (Cubes.box x₀ fun _ ↦ q),
        (u • U).toConfig b.1 b.2 = expU (Complex.I • ((S.spacing 0 : ℂ) • A b.1 b.2)) ∧
        ‖A b.1 b.2‖ ≤ s * B₃ * E ∧ ‖current (S.spacing 0 : ℂ) hG U.toConfig b.1 b.2‖ ≤ 2 * B₃ * E) ∧
      ∀ x ∈ Cubes.box x₀ (fun _ ↦ q), ∀ i, ‖gradU (S.spacing 0 : ℂ) 1 A i x‖ ≤ s * B₃ * E := by
  let Q := Cubes.box x₀ fun _ ↦ q
  let g := S.grid (e + S.k) (Nat.add_le_add_right he _)
  let X := g.enlargeSites 5 Q
  have hg : g.side = S.L ^ e * S.L ^ S.k := pow_add _ _ _
  have hX : X ⊆ siteNbhd Q (15 * (S.L ^ e * S.L ^ S.k)) :=
    (g.enlargeSites_subset_siteNbhd 5 Q).trans (siteNbhd_mono Subset.rfl (by rw [hg]; omega))
  have hΩ : X ⊆ D.Ω S.k := hX.trans hQ
  have hXW : X ⊆ W := (hΩ.trans (D.Ω_anti hk)).trans hW.Ω_one_subset
  have hme := le_of_mul_pow_le_pow S.one_lt_L (Nat.mul_pos S.L_pos hR) hM
  have hm' : 2 * S.L ≤ S.L ^ m := S.two_mul_L_le_sq.trans (Nat.pow_le_pow_right S.L_pos hm)
  have hR₂ : 2 * R₂ * S.L ^ m ≤ S.L ^ e :=
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right R₂ (by omega : 2 ≤ S.L))).trans hM
  -- The second sequence, reblocked to M₁.
  let D₀ := minimalSeq S e (S.L ^ m) X he S.k le_rfl
  have hfit : D₀.FitsBlock S.L m R₂ := by
    refine ⟨rfl, hme, ?_, ?_⟩
    · rw [mul_assoc] at hR₂
      omega
    · have := Nat.pow_le_pow_right S.L_pos he
      have h : 11 * S.L ^ m ≤ S.L ^ e :=
        (Nat.mul_le_mul_right _ (hL.trans (Nat.le_mul_of_pos_right _ hR))).trans hM
      have := pow_pos S.L_pos m
      omega
  let T := D₀.reblock m hme
  have hRM' : 2 * S.L ≤ 27 * S.L ^ (e - m) * S.L ^ m :=
    hm'.trans (Nat.le_mul_of_pos_left _ (Nat.mul_pos (by decide) (pow_pos S.L_pos _)))
  have hΩ' : ∀ j, T.Ω j ⊆ D.Ω j :=
    minimalSeq_Ω_subset_of_subset (heMc := he) (hn := le_rfl) hΩ
  have hcol : T.HasCollar X := by
    have h : D₀.HasCollar X := DomainSeq.supportCollar_iff.1 (minimalSeq_supportCollar hm')
    exact h
  have hRM : 2 * S.L ≤ R * S.L ^ e :=
    (hm'.trans (Nat.pow_le_pow_right S.L_pos hme)).trans (Nat.le_mul_of_pos_left _ (NeZero.pos R))
  have hcrit' := hcrit.restrict_averages_of_Ω_subset hΩ' hRM hRM' hW hcol hXW
  have hgrid := g.isUnion_enlargeSites 5 Q
  have hwide : RetainedSupportWideCollar T.toSeqDom m R₂ (S.toTorus X) :=
    retainedSupportWideCollar_minimalSeq e m X he S.k le_rfl hk (Nat.add_le_add_right he _) hgrid hM
  -- The local data constant comes from the side and the bound on sE.
  have hε : 2 * E ≤ a₁ := by
    have := S.L_pos
    apply le_of_mul_le_mul_right _ (show (0 : ℝ) < R₂ * (S.L ^ m : ℕ) by positivity)
    linarith only [mul_le_mul_of_nonneg_right hmin hE, hmax]
  have ha₀ : 0 ≤ a₀ := (by positivity : 0 ≤ 2 * E).trans (hε.trans ha₁)
  have h₂ : E ≤ regAvgSmallConst G r S.L := by linarith only [hE, hε, ha₁, hc]
  have hdata : IsRegularData hr T X (Data.averages hr U) (2 * E) :=
    isRegularData_averages_of_top_cells hr
      (hgrid.of_dvd (pow_dvd_pow S.L (by omega : S.k ≤ e + S.k))) hE h₂
      (fun x μ ν hx ↦ hU x μ ν (hx.trans hX))
  have hgrid1 : (S.grid 1 (S.one_le_mT.trans le_self_add)).IsUnion X :=
    hgrid.of_dvd (pow_dvd_pow S.L (by omega : 1 ≤ e + S.k))
  -- The whole cover cube with its margin projects into the top domain and the support.
  have htop : siteNbhd Q (S.L ^ e * S.L ^ S.k) ⊆ T.Ω S.k :=
    siteNbhd_subset_background_top he hme hL Q
  have hpadX : siteNbhd Q (S.L ^ e * S.L ^ S.k) ⊆ X :=
    (siteNbhd_mono Subset.rfl (show S.L ^ e * S.L ^ S.k ≤ g.side * 5 by rw [hg]; omega)).trans
      (g.siteNbhd_subset_enlargeSites 5 Q)
  let w := S.L ^ m * S.L ^ S.k
  have hw : Odd w := S.odd_L.pow.mul S.odd_L.pow
  have hside (i) : B.cells i * w = q := by rw [hB₀ i]; exact hqB.symm
  have hlift : ∀ x ∈ Q, cubeLift x₀ x ∈ B.fineSites w 0 := by
    intro x hx
    apply (mem_background_cube hw hcorner hside 0 _).2
    simpa using cubeLift_mem hx
  have hsub : ∀ z ∈ B.fineSites w 0, ofs 0 z ∈ X := by
    intro z hz
    apply g.subset_enlargeSites 5 Q
    apply ofs_mem_box
    simpa using (mem_background_cube hw hcorner hside 0 _).1 hz
  have htouch : ∃ z, z ∈ B.fineSites w 0 := by
    have hq' : 0 < q := (hside 0) ▸ Nat.mul_pos (B.cells_pos 0) hw.pos
    refine ⟨fun i ↦ (x₀ i).val, (mem_background_cube hw hcorner hside 0 _).2 ?_⟩
    simp [hq']
  have hpad : ∀ z ∈ minimalOrbitCoverBox (eta S.L S.k) B w (2 * R₂ * w),
      (fun i ↦ (z i : AddCircle (ellT S.L S.mT))) ∈ S.toTorus (T.Ω S.k) ∩ S.toTorus X := by
    intro z hz
    have h := mem_toTorus_of_mem_background_cube (S := S) hw hcorner hside hz
    have hle : 2 * R₂ * w ≤ S.L ^ e * S.L ^ S.k := by
      unfold w
      rw [← mul_assoc]
      exact Nat.mul_le_mul_right _ hR₂
    exact ⟨Scales.toTorus_mono ((siteNbhd_mono Subset.rfl hle).trans htop) h,
      Scales.toTorus_mono ((siteNbhd_mono Subset.rfl hle).trans hpadX) h⟩
  -- Apply the orbit estimate and descend to the original field on the torus.
  obtain ⟨hreg, u, A, h⟩ := exists_isCoverGauge_of_critical (D := T) (w := w) hK ha₀ hc hB
    hfit.le_reblock_R hfit.ten_mul_lt hRM' hcol hwide hgrid1 hcrit' hE hε
    (hε.trans (ha₁.trans (hc.trans (regAvgSmallConst_le_avgDomainConst G)))) hdata rfl hB₀
    hs hmin hmax htouch hsub hpad
  apply exists_gauge_of_background_cover hq hlift h
  intro b hb
  have h1 : siteNbhd Q 1 ⊆ X :=
    (siteNbhd_mono Subset.rfl (Nat.mul_pos (pow_pos S.L_pos e) (pow_pos S.L_pos S.k))).trans hpadX
  have hQ' := (subset_siteNbhd Q _).trans htop
  exact (norm_current_le_of_mem_regularFields hreg hQ' h1 b hb).trans_eq (by ring)

end CoreLean.WilsonLoop
