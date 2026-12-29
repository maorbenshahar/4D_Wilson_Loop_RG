module

public import CoreLean.WilsonLoop.Core.ChainFarSupportedCut
public import CoreLean.WilsonLoop.Core.MembershipMovesBoundary
public import CoreLean.WilsonLoop.Core.ThirdExistsMovesGauge

/-!
# Uniform tests for the outer bonds

## Main statements

* `BoundaryProfile.outer_disc` bounds the fields on whole determining blocks.
* `Comparison.Bounds.previousCentre` gives the plaquette and complex gauge tests.
* `Comparison.exists_uniform` chooses the constants before the scale or the domain.

## References

Core `lem:chain-far`, `eq:boundary-field-condition`, `prop:membership-moves`,
`lem:gauged-bound`, `eq:gauged-difference`, `eq:link-difference`.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open DomainSeq ChainFar RetainedVariational SequenceIndex SmallFieldBlocks

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

open Blocks Filter Topology

namespace DomainSeq

variable {S : Scales} {e R n d M₁ : ℕ} {he : e ≤ S.mT} {hd : d ≤ S.mT}
  {hde : d ≤ e} {hR : 27 ≤ R} [NeZero R] {D : DomainSeq S e he R}
  {Y : Finset (Site S.size)} {hn : n ≤ S.k}

/-- Core `lem:chain-far`. The determining blocks read on an outer bond
stay inside the seven-unit band of `eq:boundary-field-condition`. -/
theorem outerBlocks_subset_band (hL : 11 ≤ S.L) (hM : M₁ ≤ S.L ^ d)
    (hΩ : D.Ω (n + 1) = ∅) {i : ℕ} {hi : i ≤ S.k} {b : Fin 4 × Site (S.cellNum i)}
    (hb : b ∈ (D.localisedSeq d M₁ Y hd hde hR n hn).layerBonds i hi)
    (ho : b ∉ D.layerBonds i hi) :
    D.outerBlocks hi b ⊆ siteNbhd Yᶜ (7 * S.L ^ d * S.L ^ n) := by
  intro z hz
  obtain ⟨x, hx, hz⟩ := mem_biUnion.1 hz
  obtain ⟨y, hy, hxy⟩ := mem_siteNbhd.1
    (bondCells_subset_siteNbhd_of_notMem_layerBonds hL hM hΩ hb ho hx)
  have hp := D.mem_blockSites_blockPoint x
  have h := CubeGrid.dinf_le_side_sub_one_of_mem_sites hz hp
  change dinf z x ≤ S.L ^ (D.blockPoint x).val.1 - 1 at h
  rw [← sc_eq_of_mem_blockSites hp] at h
  have hs : D.toDomSeq.sc x ≤ n := sc_le_of_notMem (by rw [hΩ]; simp)
  have hxz := Nat.pow_le_pow_right S.L_pos hs
  refine mem_siteNbhd.2 ⟨y, hy, (dinf_triangle _ x _).trans
    ((add_le_add (show dinf z x ≤ S.L ^ n by omega) hxy).trans ?_)⟩
  simpa only [one_mul, add_mul] using
    Nat.mul_le_mul_right (S.L ^ n)
      (show 1 + (4 * S.L ^ d + 2) ≤ 7 * S.L ^ d by have := pow_pos S.L_pos d; omega)

end DomainSeq

namespace Label.AreSmallOld

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
  {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳}
  {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G} {ν : FlowNumbers} {ν₁ r : ℝ}
  {f : ℕ → ℝ} {Y : Finset (C.pi n ℓ.ord_le).Idx} {χ : Site C.size → ℝ}
  {𝔖 : LocalisedSetting C.eM_le_mT 27 𝔫.toBoundaryParams.heMc 27}
  {U : Config N C.size} {H : Form1 N C.size} {e : ℕ} {he : e ≤ C.mT}
  {hde : 𝔫.toBoundaryParams.eMc ≤ e} {D : DomainSeq C.toScales e he 27}

local notation "𝔟" => StageNumbers.toBoundaryParams 𝔫
local notation "X" => CubeGrid.unionSites (C.pi n ℓ.ord_le) Y

omit [NeZero N] [CompactSpace G.carrier] in
/-- Core `eq:boundary-field-condition`. At each tested bond the spacing of
the given sequence suffices. The bound uses only the final profile value. The determining blocks lie
near the domain, where the condition is given. -/
theorem BoundaryProfile.outer_disc (h : h𝒳.BoundaryProfile hL 𝔫 ν f ν₁ Y 𝔖 U χ H)
    (hp : HasMoveProfile C n ν.rate f) (hv : 0 ≤ ν₁) (hs : ν₁ / 1368 * f n ≤ r)
    (hH : ∀ b ∈ bondsIn 𝔖.X, H b.1 b.2 ∈ G.lieC)
    (hd : ∀ i, D.Ω i ⊆ 𝔖.D.Ω i) (hΩ : D.Ω (n + 1) = ∅)
    {i : ℕ} {hi : i ≤ C.k} {b : Fin 4 × Site (C.cellNum i)}
    (hb : b ∈ (D.localisedSeq (𝔟).eMc (𝔟).M₁ X (𝔟).heMc hde le_rfl n
      ℓ.ord_le).layerBonds i hi)
    (ho : b ∉ D.layerBonds i hi) (hx : D.outerBlocks hi b ⊆ 𝔖.X)
    (hx' : D.outerBlocks hi b ⊆ siteNbhd X (7 * C.L ^ (𝔟).eMc * C.L ^ n)) :
    D.InBlockDisc G (D.outerBlocks hi b) r H := by
  intro d hmem
  have hy := (mem_bondsIn.1 hmem).1
  have hnear := outerBlocks_subset_band ((by norm_num : 11 ≤ 28).trans hL) (𝔟).M₁_le hΩ hb ho hy
  have hval := h.2 d.2 (hx hy) (hx' hy) hnear
  have hsc := h𝒳.sc_le_of_Ω_subset hL (D := h𝒳.chainNewSeq hL) (fun _ ↦ subset_rfl) d.2
  have hle : D.toDomSeq.sc d.2 ≤ 𝔖.D.toDomSeq.sc d.2 :=
    (𝔖.D.toDomSeq.mem_iff _ _).1 (hd _ ((D.toDomSeq.mem_iff _ _).2 le_rfl))
  refine ⟨hH d (bondsIn_mono hx hmem), (mul_le_mul_of_nonneg_right (C.spacing_monotone hle)
    (norm_nonneg _)).trans ((mul_norm_le_unitNorm (C.spacing_pos _).le d.1).trans
      (le_trans (le_add_of_nonneg_right LocalisedSetting.unitHolder_nonneg)
        (hval.trans (le_trans ?_ hs))))⟩
  exact mul_le_mul_of_nonneg_left ((mul_le_of_le_one_left (hp.nonneg _)
    (pow_le_one₀ (by norm_num) (by norm_num))).trans (hp.mono _ _ hsc le_rfl)) (by positivity)

omit [NeZero N] [CompactSpace G.carrier] in
/-- Core `lem:chain-far`, links two and one. Whole determining blocks stay
away from the holes if the first end is outside the treated region. -/
theorem BoundaryProfile.outerField (h : h𝒳.BoundaryProfile hL 𝔫 ν f ν₁ Y 𝔖 U χ H)
    (hp : HasMoveProfile C n ν.rate f) (hv : 0 ≤ ν₁) (hs : ν₁ / 1368 * f n ≤ r / 2)
    (hH : ∀ b ∈ bondsIn 𝔖.X, H b.1 b.2 ∈ G.lieC)
    (hd : ∀ i, D.Ω i ⊆ 𝔖.D.Ω i) (hΩ : D.Ω (n + 1) = ∅)
    (hY : 𝔖.Y = X \ ℓ.chainNbhd P.toOperationParams 𝒳 2)
    {W : Finset (Site C.size)} (hw : W ⊆ X) :
    Comparison.OuterField G D (D.localisedSeq (𝔟).eMc (𝔟).M₁ X (𝔟).heMc hde le_rfl n
      ℓ.ord_le) W 𝔖.Y (ℓ.treatedRegion 𝒳) r H := by
  intro i hi b hb hz hx ho
  have hin := le_of_mem_layerBonds (localisedSeq_Ω_of_lt n.lt_succ_self) hb
  have hbU (T : Finset (Site C.size)) (hu : (C.cells n ℓ.ord_le).IsUnion T)
      (hc : C.bondCells hi b ⊆ T) : D.outerBlocks hi b ⊆ T :=
    outerBlocks_subset (isBlockUnion_of_isUnion (D := D) ℓ.ord_le hu
      (fun x _ ↦ sc_le_of_notMem (by rw [hΩ]; exact notMem_empty x))) hc (fun _ _ ↦ le_rfl)
  have hbox := hbU _ h𝒳.isUnion_treatedBoxRegion.compl (h𝒳.bondCells_subset_compl_boxes hin hz)
  obtain ⟨h₁, h₂⟩ := Scales.mem_bondsWithin.1 (Scales.bondsWithin_mono hw hx)
  have hu := isUnion_cells_unionSites ℓ Y
  have hsub := hbU _ hu (C.bondCells_subset hi
    (hu.of_dvd (C.cells_side_dvd_cells hi ℓ.ord_le hin)) h₁ h₂)
  have hy : D.outerBlocks hi b ⊆ 𝔖.Y := by
    rw [hY]
    exact fun _ hx ↦ mem_sdiff.2 ⟨hsub hx, fun hmem ↦ mem_compl.1 (hbox hx)
      (h𝒳.chainReducedRegion_subset_treatedBoxRegion (h𝒳.chainNbhd_three_subset_chainReducedRegion
        (ℓ.chainNbhd_mono (by decide) hmem)))⟩
  exact ⟨hy, h.outer_disc hp hv hs hH hd hΩ hb ho (hy.trans 𝔖.Y_subset_X)
    (hsub.trans (subset_siteNbhd _ _))⟩

end Label.AreSmallOld

namespace ChainFar.Comparison

variable {C : CubeSystem} {e : ℕ} {he : e ≤ C.mT} {D : DomainSeq C.toScales e he 27}
  {X : Finset (Site C.size)} {p : Comparison G C.toScales} {Q : Numbers}
  {hG : G.LieInput} {m r t : ℝ}

/-- Core `lem:chain-far`. The preceding real centre supplies the plaquettes.
Apply `lem:gauged-bound` with zero first displacement on each determining block. -/
theorem Bounds.previousCentre (h : p.Bounds D Q m) (hm : 2 * m ≤ r)
    (hc : D.HasCollar X) (ht : 0 ≤ t) (htr : t ≤ r)
    (hU : SupportField.restrict X p.base ∈ regularFields D X hG t)
    (hsmall : max m t ≤ (exists_moveGauge_mem_complexified G C.L).choose) :
    PreviousCentre p D X Q r := by
  have hg := (exists_moveGauge_mem_complexified G C.L).choose_spec
  obtain ⟨hm', ht'⟩ := max_le_iff.1 hsmall
  refine ⟨⟨_, h, hm⟩, hc.Ω_one_subset,
    (HasSmallPlaquettesOn.of_restrict_mem_regularFields ht hU).plaqDevLE.mono
      (fun _ ↦ Subset.rfl) Subset.rfl htr, ?_⟩
  intro x _
  have hx := D.mem_blockSites_blockPoint x
  have hu := hc.plaqDev_le_of_mem_regularFields (regularFields_mono ht' hU) _ hx
    (sc_eq_of_mem_blockSites hx)
  have ha := hg.2 rfl D (D.blockPoint x) p.base 0 p.K hu
    (fun _ _ ↦ ⟨(G.lieCSubmodule hG).zero_mem, by simpa using hg.1.le⟩)
    (((h.field _).mono hm').block Subset.rfl) x hx
  rwa [expMul_zero_left] at ha

/-- All scalar tests in Core `lem:chain-far` on a background radius `s`
and a regular field bound `t`. The final two are for the frame estimate. -/
structure Small (G : GaugeGroup N) [CompactSpace G.carrier]
    (L : ℕ) (Kd : BackgroundFieldNumbers) (Q : Numbers)
    (ρ r s t : ℝ) : Prop where
  regular : t ≤ ρ
  plaq : t ≤ r
  radius : s ≤ Q.radius
  exp_le : Real.exp s ≤ 3 / 2
  small : Kd.B₆ * s ≤ ρ / 4
  disc : 2 * (Kd.B₆ * s) ≤ r
  gauge : max (Kd.B₆ * s) t ≤ (exists_moveGauge_mem_complexified G L).choose
  unit : 2 * (Kd.B₆ * s) ≤ 1 / 1280
  holder : backgroundHolder L Kd (Q.rate / 8) s ≤ 1 / 1280

/-- Core `lem:chain-far`. Uniform choice for the response, the outer averages,
the recursion and both final estimates. The same positive threshold works for
all smaller centre radii and regular field bounds, independently of the order. -/
theorem exists_uniform (hG : G.LieInput) (L : ℕ) (Kd : BackgroundFieldNumbers)
    {δ₅ δstar KH : ℝ} (hd : 0 < δ₅) (hd' : 0 < δstar) (hk : 0 ≤ KH) :
    ∃ (Q : Numbers) (ρ M r ε : ℝ), 0 < ρ ∧ 0 < M ∧ 0 < r ∧ 0 < ε ∧
      GivesResponse hG L ρ M ∧ HasOuterAverageChart G L r ∧
      outerDataConst r * 1 ≤ Q.Cav ∧ 12 * (L : ℝ) ≤ Q.width ∧
      Q.δ₂ = Kd.δ₂ ∧ Q.δ₅ = δ₅ ∧ Q.δstar = δstar ∧ Q.KH = KH ∧
      (1 + 16 * M) * Kd.B₆ ≤ Q.response ∧
      ∀ s t, 0 ≤ s → s ≤ ε → 0 ≤ t → t ≤ ε → Small G L Kd Q ρ r s t := by
  obtain ⟨ρ, M, hρ, hM, hres⟩ := exists_response hG L
  obtain ⟨r, hr, hav⟩ := exists_outerAverageChart hG L
  let Q : Numbers := {
    δ₂ := Kd.δ₂
    δ₅ := δ₅
    δstar := δstar
    radius := 1
    KH := KH
    Cav := outerDataConst r
    width := 12 * L
    response := (1 + 16 * M) * Kd.B₆
    δ₂_pos := Kd.δ₂_pos
    δ₅_pos := hd
    star_pos := hd'
    radius_nonneg := zero_le_one
    KH_nonneg := hk
    Cav_nonneg := (outerDataConst_pos hr).le
    response_nonneg := mul_nonneg (by positivity) Kd.B₆_nonneg }
  let c := (exists_moveGauge_mem_complexified G L).choose
  have hc : 0 < c := (exists_moveGauge_mem_complexified G L).choose_spec.1
  have small (f : ℝ → ℝ) (hf : Continuous f) (a : ℝ) (ha : f 0 < a) :
      ∀ᶠ x in 𝓝 (0 : ℝ), f x ≤ a :=
    (hf.continuousAt.eventually (gt_mem_nhds ha)).mono fun _ h ↦ le_of_lt h
  have hbg : Continuous (backgroundHolder L Kd (Q.rate / 8)) := by
    unfold backgroundHolder
    fun_prop
  have he : ∀ᶠ s in 𝓝 (0 : ℝ), s ≤ ρ ∧ s ≤ r ∧ s ≤ Q.radius ∧ s ≤ c ∧
      Real.exp s ≤ 3 / 2 ∧ Kd.B₆ * s ≤ ρ / 4 ∧ 2 * (Kd.B₆ * s) ≤ r ∧
      Kd.B₆ * s ≤ c ∧ 2 * (Kd.B₆ * s) ≤ 1 / 1280 ∧
      backgroundHolder L Kd (Q.rate / 8) s ≤ 1 / 1280 := by
    simp only [eventually_and]
    exact ⟨small id continuous_id ρ hρ, small id continuous_id r hr,
      small id continuous_id Q.radius zero_lt_one, small id continuous_id c hc,
      small Real.exp Real.continuous_exp _ (by norm_num),
      small (fun s ↦ Kd.B₆ * s) (by fun_prop) _ (by rw [mul_zero]; positivity),
      small (fun s ↦ 2 * (Kd.B₆ * s)) (by fun_prop) r (by simpa),
      small (fun s ↦ Kd.B₆ * s) (by fun_prop) c (by simpa),
      small (fun s ↦ 2 * (Kd.B₆ * s)) (by fun_prop) _ (by norm_num),
      small _ hbg _ (by norm_num [backgroundHolder])⟩
  obtain ⟨ε, hε, he⟩ := Metric.eventually_nhds_iff.1 he
  refine ⟨Q, ρ, M, r, ε / 2, hρ, hM, hr, half_pos hε, hres, hav, ?_, le_rfl, rfl,
    rfl, rfl, rfl, le_rfl, ?_⟩
  · exact (mul_one _).le
  intro s t hs hs' ht ht'
  have hdist (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ ε / 2) : dist x 0 < ε := by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hx]
    linarith
  obtain ⟨-, -, hrad, -, hexp, hsm, hdisc, hg, hu, hh⟩ := he (hdist s hs hs')
  obtain ⟨htρ, htr, -, htc, -⟩ := he (hdist t ht ht')
  exact ⟨htρ, htr, hrad, hexp, hsm, hdisc, max_le hg htc, hu, hh⟩

/-- Core `lem:chain-far`. At a regular centre the minimiser estimate
supplies the field bound for both the response and the following outer test. -/
theorem Small.atCentre {Kd : BackgroundFieldNumbers} {ρ M β a₀ a₁ B ε rG : ℝ}
    {Z : MinimiserCentre G C.toScales} {hr : G.IsLogRadius rG}
    (hs : Small G C.L Kd Q ρ r Z.radius (B * ε))
    (h : D.MinimiserHyp hr X hG a₀ a₁ B) (hz : D.IsRegularCentre hr hG X a₀ a₁ Z)
    (he : 0 ≤ ε) (he' : ε ≤ a₁) (hB : 0 ≤ B) (hv : IsRegularData hr D X Z.data ε)
    (hb : Z.bound = Kd.B₆) (hd : Q.δ₂ = Kd.δ₂) (hm : (1 + 16 * M) * Kd.B₆ ≤ Q.response)
    {F F₀} {r₀ a₅ : ℝ}
    (hc : IsInnerLandauChart hG a₅ D.toSeqDom (C.toTorus X)
      (Z.field.toConfig.cast D.size_eq_N0) (Z.data.toLayer D) F F₀ r₀)
    (hi : RetainedSupportedInnerBackgroundAt (S := D.toSeqDom) hG (C.toTorus X)
      (Z.field.toConfig.cast D.size_eq_N0) (Z.data.toLayer D) F F₀ r₀ Kd.δ₂ β Kd.B₆ Kd.B₆')
    (hr₀ : Z.radius < r₀) (ha : Kd.B₆ * Z.radius ≤ a₅) :
    CentreChart D hG X Z Kd Q ρ M β ∧
      ∀ p : Comparison G C.toScales, p.Bounds D Q (Kd.B₆ * Z.radius) → p.base = Z.field →
        PreviousCentre p D X Q r := by
  have hreg := h.axialMinimiser_mem_regularFields (TransportRule.mean C.toScales hr hG) he he' hv
  rw [← hz.restrict_field] at hreg
  refine ⟨⟨h.hasCollar, regularFields_mono hs.regular hreg, hb, ⟨_, _, _, _, hc, hi, hr₀, ha⟩,
    hd, hm, hs.radius, hs.exp_le, hs.small⟩, ?_⟩
  intro p hp heq
  exact hp.previousCentre hs.disc h.hasCollar (mul_nonneg hB he) hs.plaq (heq.symm ▸ hreg) hs.gauge

end ChainFar.Comparison

end CoreLean.WilsonLoop
