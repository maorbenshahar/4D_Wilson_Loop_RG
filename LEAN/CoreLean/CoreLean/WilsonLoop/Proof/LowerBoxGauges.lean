module

public import CoreLean.RegMem5
public import CoreLean.RegularOn
public import CoreLean.RetainedLandauBox
public import CoreLean.StepActRepHolo
public import CoreLean.WilsonLoop.Core.BoxGaugeRegular
public import CoreLean.WilsonLoop.Core.LayerGaugeCondition
public import CoreLean.WilsonLoop.Core.PairSpaceUpstreamBridge
public import CoreLean.WilsonLoop.Core.RegularFieldsRestrict
public import CoreLean.WilsonLoop.Core.SequenceTruncate

/-!
# The gauges of the boxes of a pair space

Core `lem:sets-in-spaces`, part (a) of its proof: a gauge field which is regular in the unit `a_j`
on a margin of the width `M a_{j-1}` about a set `X` has, on every box of the covering space which
is a union of cubes of `π_j`, with sides of at most `20 L M a_j` and with its image in `X`, a gauge
with the bounds of `def:pair-space`(i).

## Main definitions

* `GField.IsRegularOn`: the bounds `eq:sets-in-spaces-regular` of a gauge field on a set.

## Main statements

* `GField.isRegularOn_of_mem_regularFields`: a field of `𝔘_W(α)` is regular with the constant
  `L³ α` on the margin about a subset of `Ω_j`.
* `exists_hasGaugeOn_box`: the gauges of the boxes.

## Implementation notes

* **The margin.**  The box theorem `prop:landau-variants` (upstream's `regular_box_gauge`) asks for
  the bounds of the field on a margin of the width `R₁ M₁ a_j` about the box only, which is at most
  `M a_{j-1}` since `M` is large against `R₁ M₁ L`.  The margin therefore lies in `Ω_{j-1}` when
  the box lies in `Ω_j`, for every layer of the cell.  A route through the cubes of `lem:box-gauge`
  would need the distance `M a_n` about a cube which contains the box, and does not serve near the
  boundary of `Ω_j`.
* **The torus.**  The box may wind around the torus: `prop:landau-variants` is a statement on the
  covering space.

## References

Core `lem:sets-in-spaces`, `eq:sets-in-spaces-regular`, `def:pair-space`(i), `prop:landau-variants`.
-/

@[expose] public section

noncomputable section

open Finset

namespace CoreLean.WilsonLoop

open Blocks Lattices LatticePaths RetainedSmallField RetainedGauge

open scoped Matrix.Norms.L2Operator

variable {N : ℕ} {G : GaugeGroup N}

/-! ### Regular fields on a set, in one unit -/

/-- **A gauge field which is regular on a set in the unit `a_j`** (Core
`eq:sets-in-spaces-regular`): `|U(∂p) - 1| ≤ t (a₀/a_j)²` for the plaquettes `p` of `Y`, and
`a_j³ ‖J(U)(b)‖ ≤ t` for the bonds `b` all of whose plaquettes are plaquettes of `Y`. -/
structure GField.IsRegularOn (S : Scales) (hG : G.LieInput) (j : ℕ) (Y : Finset (Site S.size))
    (t : ℝ) (U : GField G S.size) : Prop where
  plaqDev_le : ∀ p ∈ plaquettesIn Y, (plaqDev U p : ℝ) ≤ t * (S.spacing 0 / S.spacing j) ^ 2
  current_le : ∀ b ∈ innerBondsIn Y,
    S.spacing j ^ 3 * ‖current (S.spacing 0 : ℂ) hG U.toConfig b.1 b.2‖ ≤ t

namespace GField.IsRegularOn

variable {S : Scales} {hG : G.LieInput} {j : ℕ} {Y : Finset (Site S.size)} {t : ℝ}
  {U : GField G S.size}

/-- **A field which is regular on `Y` in the unit `a_j` is one of the class `𝔘_Y(t)`** of the
sequence with the domains `Ω_i = 𝕋` for `i ≤ j` and `Ω_i = ∅` for `i > j`. -/
theorem restrict_mem_regularFields {e R : ℕ} {he : e ≤ S.mT} (h : U.IsRegularOn S hG j Y t)
    (ht : 0 ≤ t) (hj : j ≤ S.k) :
    SupportField.restrict Y U ∈ regularFields (DomainSeq.torus S e he R j hj) Y hG t := by
  have hle {i : ℕ} (hi : i ≤ j) : S.spacing i ≤ S.spacing j := S.spacing_monotone hi
  refine (restrict_mem_regularFields_iff _).2 ⟨fun i _ p hp ↦ ?_, fun i _ b hb hb' ↦ ?_⟩
  · by_cases hi : i ≤ j
    · refine (h.plaqDev_le p (plaquettesIn_mono inter_subset_left hp)).trans ?_
      have hi₀ := S.spacing_pos i
      have h₀ := S.spacing_pos 0
      have hj₀ := S.spacing_pos j
      gcongr
      exact hle hi
    · rw [DomainSeq.torus_Ω_of_lt (not_le.1 hi), inter_empty] at hp
      simpa using (mem_plaquettesIn.1 hp).2 (mem_plaqCorners_self _ _ _)
  · by_cases hi : i ≤ j
    · rw [le_div_iff₀' (pow_pos (S.spacing_pos i) 3)]
      refine le_trans ?_ (h.current_le b hb)
      have := (S.spacing_pos i).le
      gcongr
      exact hle hi
    · rw [DomainSeq.torus_Ω_of_lt (not_le.1 hi)] at hb'
      simpa using (mem_bondsIn.1 hb').1

end GField.IsRegularOn

/-- **A field of `𝔘_W(α)` on the margin of a subset of `Ω_j`** (Core `lem:gauge-margin`, for the
sequence of the field): on the sites within the distance `r ≤ M a_{j-1}` of `X ⊆ Ω_j`, `M` the block
size of the sequence, which lie in `Ω_{j-1}` by the separation of the domains, the field is regular
in the unit `a_j` with the constant `L³ α`.  The margin has to lie in the set `W` of the field; for
`j ≥ 2` it does when `Ω₁ ⊆ W`. -/
theorem GField.isRegularOn_of_mem_regularFields {S : Scales} {e R : ℕ} {he : e ≤ S.mT}
    {D : DomainSeq S e he R} {hG : G.LieInput} (hR : 1 ≤ R) {j : ℕ} (hj : j ≤ S.k)
    {X W : Finset (Site S.size)} (hX : X ⊆ D.Ω j) {r : ℕ} (hr : r ≤ S.L ^ e * S.L ^ (j - 1))
    (hW : siteNbhd X r ⊆ W) {α : ℝ} (hα : 0 ≤ α) {U : SupportField G W}
    (hU : U ∈ regularFields D W hG α) (B : GField G S.size) :
    (U.extend B).IsRegularOn S hG j (siteNbhd X r) (S.L ^ 3 * α) := by
  have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast S.L_pos
  have hsub : siteNbhd X r ⊆ D.Ω (j - 1) := fun x hx ↦ by
    obtain ⟨y, hy, hxy⟩ := mem_siteNbhd.1 hx
    rcases Nat.lt_or_ge j 2 with h | h
    · rw [show j - 1 = 0 by omega, D.Ω_zero]
      exact mem_univ x
    · refine (D.sep (j - 1) (by omega) (by omega)).mem_of_dinf_le (Nat.succ_pos _)
        (show y ∈ D.Ω (j - 1 + 1) by rw [Nat.sub_add_cancel (by omega)]; exact hX hy)
        ((hxy.trans hr).trans ?_)
      rw [mul_assoc]
      exact (Nat.le_mul_of_pos_left _ hR).trans (Nat.le_succ _)
  have hs : S.spacing j ≤ S.L * S.spacing (j - 1) :=
    (S.spacing_monotone (by omega)).trans_eq (S.spacing_succ (j - 1))
  have h₀ := S.spacing_pos 0
  have hj₀ := S.spacing_pos j
  have hj₁ := S.spacing_pos (j - 1)
  obtain ⟨hp, hc⟩ := (mem_regularFields_iff_extend U B).1 hU
  refine ⟨fun p hp' ↦ (hp (j - 1) (by omega) p
    (plaquettesIn_mono (subset_inter hW hsub) hp')).trans ?_, fun b hb ↦ ?_⟩
  · have h₁ : S.spacing 0 / S.spacing (j - 1) ≤ S.L * (S.spacing 0 / S.spacing j) := by
      rw [← mul_div_assoc, div_le_div_iff₀ hj₁ hj₀]
      nlinarith
    calc α * (S.spacing 0 / S.spacing (j - 1)) ^ 2
        ≤ α * (S.L * (S.spacing 0 / S.spacing j)) ^ 2 := by gcongr
      _ = S.L ^ 2 * α * (S.spacing 0 / S.spacing j) ^ 2 := by ring
      _ ≤ S.L ^ 3 * α * (S.spacing 0 / S.spacing j) ^ 2 := by gcongr; norm_num
  · have h₁ := hc (j - 1) (by omega) b (innerBondsIn_mono hW hb)
      (bondsIn_mono hsub (innerBondsIn_subset_bondsIn _ hb))
    rw [le_div_iff₀' (pow_pos hj₁ 3)] at h₁
    refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hj₀.le hs 3) (norm_nonneg _)).trans ?_
    rw [mul_pow, mul_assoc]
    gcongr

/-! ### The gauges of the boxes -/

/-- A gauge on a box of upstream's grid is a gauge on the box of the covering space with the same
sites: upstream's `BoxGaugeG` against `HasGaugeOn`. -/
theorem HasGaugeOn.of_boxGaugeG {S : Scales} {e R : ℕ} {he : e ≤ S.mT} [NeZero R]
    (D : DomainSeq S e he R) {j : ℕ} {U : Config N S.size} {B : CoverGridBox} {K : ℝ}
    (h : WalkFamilies.BoxGaugeG G D.toSeqDom (U.cast D.size_eq_N0) j B K) :
    HasGaugeOn G (S.spacing 0) U (B.fineSites (S.L ^ (e + j)) 0) (S.spacing j) K := by
  classical
  obtain ⟨v, A, h₁, h₂, h₃, h₄, h₅⟩ := h
  simp only [D.boxWidth_toSeqDom, D.a0_toSeqDom, D.sp_toSeqDom,
    reduceCover_eq_cast_ofs D.size_eq_N0, Config.cast_apply_cast] at h₁ h₂ h₃ h₄ h₅
  refine ⟨fun z ↦ if hz : z ∈ B.fineSites (S.L ^ (e + j)) 0 then ⟨v z, h₁ z hz⟩ else 1, A,
    fun μ z hz hz' ↦ ⟨h₂ μ z hz hz', ?_, h₄ μ z hz hz'⟩,
    fun μ ν z k₀ k₁ k₂ k₃ ↦ h₅ μ ν z k₀ k₂ k₁ k₃⟩
  beta_reduce
  rw [dite_eq_left hz, dite_eq_left hz', mul_smul]
  exact h₃ μ z hz hz'

variable [NeZero N] [CompactSpace G.carrier] [ConnectedSpace G.carrier]

/-- **The gauges of the boxes of a pair space** (Core `lem:sets-in-spaces`, part (a) of the proof,
with `prop:landau-variants`): there are `m₀`, `c > 0` and `B ≥ 0`, which depend on `G` and `L` only,
with the following property.  Let `M = L^{e_M}`, `e_M ≥ m₀`, and let `U` be regular in the unit
`a_j` with the constant `t`, `M t ≤ c`, at the sites within the distance `M a_{j-1}` of `X`.  Then
`U` has, on every box of the covering space which is a union of cubes of `π_j` with sides of at most
`20 L M a_j` and with its image in `X`, a gauge `U^v = e^{ia₀A}` with
`a_j‖A‖, a_j²‖∇A‖ ≤ (s_□/a_j) B t`. -/
theorem exists_hasGaugeOn_box (hG : G.LieInput) {L : ℕ} (hL : 5 ≤ L) :
    ∃ (m₀ : ℕ) (c B : ℝ), 0 < c ∧ 0 ≤ B ∧ ∀ {C : CubeSystem}, C.L = L → m₀ ≤ C.eM →
      ∀ {j : ℕ}, j ≤ C.k → ∀ {X : Finset (Site C.size)} {U : GField G C.size} {t : ℝ}, 0 ≤ t →
      C.M * t ≤ c → U.IsRegularOn C.toScales hG j (siteNbhd X (C.M * C.L ^ (j - 1))) t →
      ∀ H : CoverBox, H.IsUnionOfCubes (C.L ^ (C.eM + j)) → H.side ≤ 20 * C.L * C.M * C.L ^ j →
      (∀ z ∈ H.sites, ofs 0 z ∈ X) →
        HasGaugeOn G (C.spacing 0) U.toConfig H.sites (C.spacing j)
          (H.side * C.spacing 0 / C.spacing j * (B * t)) := by
  by_cases hodd : Odd L
  swap
  · exact ⟨0, 1, 0, one_pos, le_rfl, fun hCL ↦ absurd (hCL ▸ Scales.odd_L _) hodd⟩
  obtain ⟨mMin, hBox⟩ := retained_landau_box_at_least (SeqDom.torus L hodd (by omega)) G hG
    G.isClosed_mats G.isConnected_carrier
  set m₁ := max mMin 1 with hm₁
  have hL₀ : 0 < L := by omega
  have hM₁ : 5 ≤ L ^ m₁ := hL.trans (Nat.le_self_pow (by omega) L)
  obtain ⟨c₅, B₂, hc₅, hB₂, hgauge⟩ := regular_box_gauge hG (by omega) hodd
    (by nlinarith : 2 ≤ 21 * L * L ^ m₁) (hBox m₁ (21 * L) (le_max_left _ _) le_rfl)
  obtain ⟨r, hr⟩ := G.exists_isLogRadius
  have hlog : 0 < Real.log (1 + r) := Real.log_pos (by linarith [hr.pos])
  have hLr : (0 : ℝ) < L := by exact_mod_cast hL₀
  refine ⟨m₁ + 4, min c₅ (Real.log (1 + r) / (B₂ + 1)) / (20 * L ^ 4), B₂ * L ^ 3,
    by positivity, by positivity, ?_⟩
  intro C hCL hCe j hj X U t ht hct hU H hH hside hHX
  subst hCL
  set σ := C.L ^ (C.eM + j) with hσ
  have hσ₀ : 0 < σ := pow_pos C.L_pos _
  have hσodd : Odd σ := C.odd_L.pow
  by_cases hpos : ∀ ν, 0 < H.len ν / σ
  swap
  · -- a side without cells: the box has no sites
    push Not at hpos
    obtain ⟨ν, hν⟩ := hpos
    have hlen : H.len ν = 0 := by
      rw [← Nat.mul_div_cancel' (hH ν).2, Nat.le_zero.1 hν, mul_zero]
    refine HasGaugeOn.of_empty (fun z hz ↦ ?_) _ _ _
    have := hz ν
    rw [hlen, Nat.cast_zero, add_zero] at this
    omega
  have hsites := CoverBox.fineSites_toGridBox hσodd hH hpos
  set Hg := H.toGridBox σ hpos
  set F := siteNbhd X (C.M * C.L ^ (j - 1)) with hF
  -- the sequence with the domains `𝕋` up to the order `j`
  set D := DomainSeq.torus C.toScales C.eM C.eM_le_mT 1 j hj with hD
  set V := (SupportField.restrict F U).extend 1 with hV
  have hVU : EqOnBondsIn X V.toConfig U.toConfig := fun b hb ↦ by
    simp only [hV, GField.toConfig, SupportField.restrict,
      SupportField.extend_of_mem 1 _ (bondsIn_mono (subset_siteNbhd X _) hb)]
  -- the margin `R₁ M₁ a_j` is at most `M a_{j-1}`
  have hRM : C.L * (21 * C.L * C.L ^ m₁) ≤ C.L ^ C.eM := by
    calc C.L * (21 * C.L * C.L ^ m₁) = 21 * C.L ^ (m₁ + 2) := by ring
      _ ≤ C.L ^ 2 * C.L ^ (m₁ + 2) := Nat.mul_le_mul_right _ (by nlinarith)
      _ = C.L ^ (m₁ + 4) := by ring
      _ ≤ C.L ^ C.eM := Nat.pow_le_pow_right C.L_pos hCe
  have hmargin : fineSet D.toSeqDom (extSet D.toSeqDom (C.toTorus X)
      ((21 * C.L * C.L ^ m₁ : ℕ) * sp D.toSeqDom.L D.toSeqDom.k j)) ⊆
        Site.cast D.size_eq_N0 '' (F : Set (Site C.size)) := by
    rintro x ⟨p, hp, hxp⟩
    obtain ⟨y, hy, hpy⟩ := Scales.mem_toTorus.1 hp
    obtain ⟨x, rfl⟩ := Site.cast_surjective D.size_eq_N0 x
    refine ⟨x, mem_coe.2 (mem_siteNbhd.2 ⟨y, hy, ?_⟩), rfl⟩
    rw [D.ef_eq_emb, Site.cast_cast_symm] at hxp
    refine (C.dinf_le_of_dist_le hpy (d := 21 * C.L * C.L ^ m₁ * C.L ^ j)
      (hxp.trans_eq ?_)).trans ?_
    · rw [D.sp_toSeqDom, ← C.sp_eq_spacing, sp]
      push_cast
      ring
    · rcases Nat.eq_zero_or_pos j with rfl | hj₀
      · exact Nat.mul_le_mul_right _ ((Nat.le_mul_of_pos_left _ C.L_pos).trans hRM)
      · obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
        rw [Nat.add_sub_cancel]
        calc _ = C.L * (21 * C.L * C.L ^ m₁) * C.L ^ i := by ring
          _ ≤ _ := Nat.mul_le_mul_right _ hRM
  have hfield := (((supportedRegularField_toSupported_iff (D := D) hG t _ ht).2
    (hU.restrict_mem_regularFields (e := C.eM) (R := 1) (he := C.eM_le_mT) ht hj)).2)
  rw [SupportField.supportedConfigValue_toSupported] at hfield
  have hVmem (μ : Fin 4) (x : Site (SequenceAverages.N0 D.toSeqDom)) :
      V.toConfig.cast D.size_eq_N0 μ x ∈ G.carrier := by
    rw [← Site.cast_cast_symm D.size_eq_N0 x, Config.cast_apply_cast]
    exact (V μ _).2
  -- the box in the grid
  have hbox : PairBox D.toSeqDom (C.toTorus X) j Hg := by
    refine ⟨fun μ ↦ Nat.le_of_mul_le_mul_left ?_ hσ₀, fun z hz ↦ ?_⟩
    · calc σ * Hg.cells μ = H.len μ := Nat.mul_div_cancel' (hH μ).2
        _ ≤ 20 * C.L * C.M * C.L ^ j := (H.len_le_side μ).trans hside
        _ = σ * (20 * C.L) := by rw [hσ, pow_add, CubeSystem.M]; ring
    · rw [D.boxWidth_toSeqDom] at hz
      exact C.coe_mem_toTorus_of_mem_coverBox hσodd (fun y hy ↦ hHX y (hsites ▸ hy)) hz
  -- the side in the unit `a_j`
  have hbs : boxSide D.toSeqDom j Hg / sp D.toSeqDom.L D.toSeqDom.k j =
      H.side * C.spacing 0 / C.spacing j := by
    rw [CoverBox.boxSide_toGridBox D.toSeqDom (D.boxWidth_toSeqDom j) hH hpos, D.a0_toSeqDom,
      D.sp_toSeqDom]
  set q : ℝ := H.side * C.spacing 0 / C.spacing j with hq
  have ha₀ := C.spacing_pos 0
  have haj := C.spacing_pos j
  have hq₀ : 0 ≤ q := by positivity
  have hq₁ : q ≤ 20 * C.L * C.M := by
    rw [hq, div_le_iff₀ haj, ← C.sp_eq_spacing j, ← C.eta_eq_spacing_zero, sp, ← mul_assoc]
    have : (H.side : ℝ) ≤ 20 * C.L * C.M * C.L ^ j := by exact_mod_cast hside
    exact mul_le_mul_of_nonneg_right this (eta_pos C.L_pos).le
  have hbudget : q * (C.L ^ 3 * t) ≤ min c₅ (Real.log (1 + r) / (B₂ + 1)) := by
    rw [le_div_iff₀ (by positivity)] at hct
    refine le_trans ?_ hct
    calc q * (C.L ^ 3 * t) ≤ 20 * C.L * C.M * (C.L ^ 3 * t) := by gcongr
      _ = C.M * t * (20 * C.L ^ 4) := by ring
  have hsmall : B₂ * q * (C.L ^ 3 * t) ≤ Real.log (1 + r) := by
    have h₁ := (le_div_iff₀ (by positivity)).1 (hbudget.trans (min_le_right _ _))
    have h₂ : 0 ≤ q * (C.L ^ 3 * t) := by positivity
    linarith
  have hB := hgauge D.toSeqDom rfl ((Nat.le_add_right m₁ 4).trans hCe) hRM (j := j) hj
    (X := C.toTorus X) (fun p _ ↦ ?_) (V.toConfig.cast D.size_eq_N0) ht (fun μ x _ _ ↦ hVmem μ x)
    (retainedBaseFieldBounds_subset hmargin hfield) Hg hbox
    (by rw [hbs]; exact hbudget.trans (min_le_left _ _))
  · rw [hbs] at hB
    have hexp : Real.exp (SequenceAverages.a0 D.toSeqDom * (B₂ * q * (C.L ^ 3 * t) /
        sp D.toSeqDom.L D.toSeqDom.k j)) - 1 ≤ r := by
      rw [D.a0_toSeqDom, D.sp_toSeqDom]
      have h₁ : C.spacing 0 * (B₂ * q * (C.L ^ 3 * t) / C.spacing j) ≤ B₂ * q * (C.L ^ 3 * t) := by
        rw [← mul_div_assoc, div_le_iff₀ haj, mul_comm]
        exact mul_le_mul_of_nonneg_left (C.spacing_monotone (Nat.zero_le j)) (by positivity)
      have h₂ := (Real.exp_le_exp.2 (h₁.trans hsmall)).trans_eq
        (Real.exp_log (by linarith [hr.pos]))
      linarith
    have h := HasGaugeOn.of_boxGaugeG D
      (WalkFamilies.StepGeometry.boxGaugeG_of_boxGauge hr hVmem hexp hB)
    rw [hsites] at h
    exact (h.mono_const (le_of_eq (by ring))).congr_of_subset hVU hHX
  · rw [D.toSeqDom_Ω, DomainSeq.torus_Ω_of_le le_rfl, Scales.toTorus_univ]
    exact Set.mem_univ p

end CoreLean.WilsonLoop

end
