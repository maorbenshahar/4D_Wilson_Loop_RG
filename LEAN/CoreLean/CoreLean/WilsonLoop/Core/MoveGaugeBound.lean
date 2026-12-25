module

public import CoreLean.RetainedBackgroundGauge
public import CoreLean.RetainedAdmissiblePrincipalSeries
public import CoreLean.RetainedTwoMovesGauge
public import CoreLean.WilsonLoop.Core.TrivialLandauBase

/-!
# The gauged move of a regular field by a small complex form — `def:gauged-move`, `lem:gauged-bound`

The gauged move `𝒢(A; U) = (e^{ia₀A}U)^g` (`DomainSeq.gaugedMove`, `DomainSeq.moveGauge`) is a total
function.  Its values have a meaning where the averages, the transports and the logarithms of the
site factors are in their open charts, upstream's `PrincipalAdmissibleTransformationAnalyticChart`.
Upstream has the charts for the transformation formed with the logarithm of the series
(`AdmissiblePairAt.open_charts`), for a regular field and a small form.  Here they are carried to
the principal logarithm and to the fields of the class `𝔘_W(α)`.  With the same hypotheses `g` is
near `1`: on a block of the scale `a_j` within a constant times `a_j sup |A|`, the supremum over the
block.

## Main statements

* `CoreLean.RetainedGauge.AdmissibleTransformationAnalyticChart.principal`: the charts of the series
  logarithm are charts of the principal logarithm.
* `CoreLean.RetainedVariational.exists_principalAdmissibleTransformation_chart`: the admissible
  transformation of a small complex move is defined, and has values in `G^c`.
* `CoreLean.WilsonLoop.DomainSeq.exists_moveGauge_chart`: the gauged move of a field of `𝔘_W(α)` by
  a small complex form is defined, and for a form with values in `𝔤^c` its gauge transformation has
  values in `G^c`.
* `CoreLean.WilsonLoop.DomainSeq.exists_norm_moveGauge_sub_one_le`: **`lem:gauged-bound`** for the
  fields of the class `𝔘_W(α)`.

## Implementation notes

Upstream has `lem:gauged-bound` for the transformation formed with the logarithm of the series
(`RetainedGaugedBound.retained_gauged_bound`), at a field in the axial gauge on the block.  Here it
is taken from upstream's bound for two moves (`retained_two_moves_principal_gauge_bound`), one of
them zero: that is for the transformation with the principal logarithm, of which `gaugedMove` is
made, and needs no gauge of `U`.

## References

* Core (`Continuum Limit Drafts/BALABAN_CORE.tex`), `def:gauged-move`, `lem:admissible-explicit`,
  `lem:gauged-bound`.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.RetainedGauge

open Lattices SeqDom SequenceAverages SequenceIndex MultiscaleAverages LatticePaths BlockPaths
  RelativeAverage PairConcrete RetainedInteriorParentChain SFBounds AxialReference
  Logarithm

variable {N : ℕ} [NeZero N] {S : SeqDom} {t : TransportRule}
  {U W : Config N (SequenceAverages.N0 S)} {p : BPt S}

/-- **The normalised averages with the principal logarithm are those with the logarithm of the
series** on the bonds of a determining block, if there the ratios of the transports are in the ball
of convergence. -/
theorem principalAdmissibleFactorData_agree
    (hSize : ∀ j < p.val.1, 4 * hS S + 2 ≤ nn (hS S) S.mT S.k j)
    (hratio : ∀ j < p.val.1, ∀ y : Site (nn (hS S) S.mT S.k (j + 1)),
      levelPoint S (j + 1) y ∈ S.Δy p.val → ∀ x : Pts (hS S),
      ‖((blockTransport t (admissibleFactorData S t U W j).1 (up (hS S) S.mT S.k j y) (hS S) x *
        (blockTransport t (averaged S U j) (up (hS S) S.mT S.k j y) (hS S) x)⁻¹ :
          (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - 1‖ < 1) :
    ∀ j ≤ p.val.1, AgreesOnDeterminingBlock S p j (principalAdmissibleFactorData S t U W j).1
      (admissibleFactorData S t U W j).1 := by
  -- each configuration is the average of `W`, transformed by the inverse of the site factors
  have hgauge (log : (Matrix (Fin N) (Fin N) ℂ)ˣ → Matrix (Fin N) (Fin N) ℂ) (j : ℕ)
      (hj : j ≤ S.k) :
      (admissibleFactorDataWith S t log U W j).1 =
        (averaged S W j).gauge (fun z ↦ ((admissibleFactorDataWith S t log U W j).2 z)⁻¹) := by
    rw [averaged_eq_gauge_factorDataWith S t log U W j hj]
    funext μ z
    simp only [Config.gauge, _root_.inv_inv]
    group
  have hfield (j : ℕ) (hj : j ≤ p.val.1)
      (h : ∀ y, levelPoint S j y ∈ S.Δy p.val →
        (principalAdmissibleFactorData S t U W j).2 y = (admissibleFactorData S t U W j).2 y) :
      AgreesOnDeterminingBlock S p j (principalAdmissibleFactorData S t U W j).1
        (admissibleFactorData S t U W j).1 := by
    intro μ z hz hz'
    have h₂ := hgauge (fun W ↦ LogM (W : Matrix (Fin N) (Fin N) ℂ)) j (hj.trans p.property.1)
    rw [admissibleFactorDataWith_series] at h₂
    rw [hgauge _ j (hj.trans p.property.1), h₂]
    simp only [Config.gauge, h z hz, h _ hz']
  suffices h : ∀ j ≤ p.val.1, ∀ y, levelPoint S j y ∈ S.Δy p.val →
      (principalAdmissibleFactorData S t U W j).2 y = (admissibleFactorData S t U W j).2 y from
    fun j hj ↦ hfield j hj (h j hj)
  intro j
  induction j with
  | zero => exact fun _ _ _ ↦ rfl
  | succ j ih =>
    intro hj y hy
    have hjp := Nat.lt_of_succ_le hj
    have hz : levelPoint S j (up (hS S) S.mT S.k j y) ∈ S.Δy p.val := by
      rwa [levelPoint_up S (hjp.trans_le p.property.1)]
    have hT := blockTransport_congr_on_block t (hSize j hjp) fun μ w hw hw' ↦
      hfield j hjp.le (ih hjp.le) μ w (bm_mem_determining_block S p hjp y hy w hw)
        (bm_mem_determining_block S p hjp y hy _ hw')
    change _ * principalAdmissibleStepFactor S t U j _ y = _ * admissibleStepFactor S t U j _ y
    rw [ih hjp.le _ hz, ← principalAdmissibleStepFactor_eq_series S t U j _ y (hratio j hjp y hy)]
    simp only [admissibleStepFactorWith, hT]

/-- **The charts of the series logarithm are charts of the principal logarithm**: where the
averages, the transports and the site factors of the admissible transformation are in their charts,
so are those of the transformation formed with the principal logarithm. -/
theorem AdmissibleTransformationAnalyticChart.principal
    (h : AdmissibleTransformationAnalyticChart S t U W p) :
    PrincipalAdmissibleTransformationAnalyticChart S t U W p := by
  have hSize (j : ℕ) (hj : j < p.val.1) : 4 * hS S + 2 ≤ nn (hS S) S.mT S.k j :=
    (by omega : 4 * hS S + 2 ≤ 4 * hS S + 4).trans
      (RetainedInteriorAveragesStep.level_size S (hj.trans_le p.property.1))
  intro j hj
  have hF := principalAdmissibleFactorData_agree hSize
    (fun i hi y hy x ↦ (h i hi).2.2.2.2.2.2 y hy x) j hj.le
  have hb (y) (hy : levelPoint S (j + 1) y ∈ S.Δy p.val) (μ) (z)
      (hz : Bm (up (hS S) S.mT S.k j y) (hS S) z)
      (hz' : Bm (up (hS S) S.mT S.k j y) (hS S) (z + unit _ μ)) :
      (principalAdmissibleFactorData S t U W j).1 μ z = (admissibleFactorData S t U W j).1 μ z :=
    hF μ z (bm_mem_determining_block S p hj y hy z hz) (bm_mem_determining_block S p hj y hy _ hz')
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ := h j hj
  refine ⟨h₁, h₂, fun μ y hy hy' ↦ ?_, h₄.toOpenChart, h₅.toOpenChart, ?_, fun y hy x ↦ ?_⟩
  · have hm (z) (hz : Bm (up (hS S) S.mT S.k j y) (hS S) z ∨
        Bp (up (hS S) S.mT S.k j y) (hS S) μ z) : levelPoint S j z ∈ S.Δy p.val :=
      hz.elim (bm_mem_determining_block S p hj y hy z) fun hz ↦
        bm_mem_determining_block S p hj (y + unit _ μ) hy' z
          (bp_is_next_bm S (hj.trans_le p.property.1) (hSize j hj) y μ z hz)
    exact (loopsGood_local (hSize j hj) fun ν z hz hz' ↦ hF ν z (hm z hz) (hm _ hz')).2
      (h₃ μ y hy hy')
  · refine BlockTransportChart.toOpenChart S t p j _ fun y hy ↦ ?_
    have h₆ := h₆ y hy
    cases t with
    | axial => trivial
    | mean => exact (goodAt_local (hSize j hj) (hb y hy)).2 h₆
  · have := h₇ y hy x
    rw [← blockTransport_congr_on_block t (hSize j hj) (hb y hy)] at this
    exact principalLog_domain_of_norm_lt_one this

end CoreLean.RetainedGauge

namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedAdmissiblePair WalkLocal
  PairConcrete RelativeAverage

variable {N : ℕ} [NeZero N]

/-- **The admissible transformation of a small complex move is defined**, on a sequence of domains:
there is a number `ρ > 0`, depending on `G` and the block size only, such that for a gauge field `U`
with small plaquettes on the determining blocks and a form `A` with `a_j |A| ≤ ρ` at the scale
`a_j`, the averages, the transports and the logarithms in the transformation of `e^{ia₀A}U` relative
to `U` are in their open charts, and it has values in `G^c` if `A` has values in `𝔤^c`.  The second
part is upstream's `retained_background_gauge_chart_on_blocks`, there with a bound of the
derivative of `A` too. -/
theorem exists_principalAdmissibleTransformation_chart (G : GaugeGroup N) (hGc : IsClosed G.mats)
    (h : ℕ) (hh : 1 ≤ h) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ S : SeqDom, hS S = h →
      ∀ (U : Config N (SequenceAverages.N0 S)) (α : ℝ), 0 ≤ α → (S.L : ℝ) ^ 2 * α ≤ ρ →
      LatticeKappa.IsGField G U →
      (∀ p : BPt S, 1 ≤ p.val.1 → DeterminingBlockPlaquetteChart S p U α) →
      ∀ A : Form1 N (SequenceAverages.N0 S), (∀ μ x, vectorBlockSpacing S x * ‖A μ x‖ ≤ ρ) →
      (∀ p, PrincipalAdmissibleTransformationAnalyticChart S .mean U
        (AverageHolo.moveC U (aC S • A)) p) ∧
      ((∀ μ x, A μ x ∈ G.lieC) → ∀ x, principalAdmissibleTransformation S .mean U
        (AverageHolo.moveC U (aC S • A)) x ∈ G.complexified) := by
  obtain ⟨r, hr, -, hComplex⟩ := pairTransformation_mem_complexified_of_real_chart G hGc
  obtain ⟨c₄, -, c, C₁, C₂, -, -, hc, -, -, -, -, -, hPair⟩ :=
    retained_admissible_pair_small_fields_of_block_charts G hGc h hh hr
  refine ⟨c / 4, by positivity, fun S hS U α hα hαc hGF hpl A hA ↦ ?_⟩
  obtain ⟨E, hOpen, hConvex, hZero, hMem⟩ :=
    exists_pair_weighted_open_chart (N := N) S (c / 2) (half_pos hc)
  have hE : ((0 : Form1 N _), A) ∈ E := (hMem _).2 fun μ x ↦
    ⟨by simp [half_pos hc], (hA μ x).trans_lt (by linarith)⟩
  have hAt (q) (hq : q ∈ E) := hPair S hS U q.1 q.2 α hα (hαc.trans (by linarith)) hGF hpl
    fun μ x ↦ ⟨((hMem q).1 hq μ x).1.le, ((hMem q).1 hq μ x).2.le⟩
  refine ⟨fun p ↦ ?_, fun hLie x ↦ ?_⟩
  · have h := ((hAt _ hE).1.open_charts p).principal
    simpa only [smul_zero, AverageHolo.moveC_zero] using h
  · have h := (hAt _ hE).1.principal x
    simp only [smul_zero, AverageHolo.moveC_zero] at h
    rw [h]
    exact hComplex S U E hOpen hConvex hZero x (fun q hq ↦ (hAt q hq).1.holomorphic x)
      (fun q hq ↦ (hAt q hq).2 x) (fun q hq h₀ h₁ ↦ (hAt q hq).1.real h₀ h₁ x) (0, A) hE
      (fun _ _ ↦ G.lie_subset_lieC G.zero_mem_lie) hLie

end CoreLean.RetainedVariational

namespace CoreLean.WilsonLoop.DomainSeq

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators RetainedGauge
  RetainedVariational RetainedAdmissiblePair PairConcrete WalkLocal LatticePaths

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

omit [NeZero N] in
/-- **The plaquettes of a regular field on the determining blocks** (Core, `lem:support`): if the
restriction of `U` to a set `W` with a collar lies in `𝔘_W(α)`, the plaquettes of `U` which the
averages on the determining blocks of a positive scale read are those of `𝔘(α)`. -/
theorem determiningBlockPlaquetteChart_of_mem_regularFields [CompactSpace G.carrier] {S : Scales}
    {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R] {D : DomainSeq S e he R} {hG : G.LieInput}
    (hRM : 2 * S.L ≤ R * S.L ^ e) {W : Finset (Site S.size)} (hW : D.HasCollar W)
    {U : GField G S.size} {α : ℝ} (hα : 0 ≤ α)
    (hU : SupportField.restrict W U ∈ regularFields D W hG α) (p : BPt D.toSeqDom)
    (hp : 1 ≤ p.val.1) :
    DeterminingBlockPlaquetteChart D.toSeqDom p (U.toConfig.cast D.size_eq_N0) α := by
  have hX := (supportedRegularField_toSupported_iff (D := D) (W := W) hG α _ hα).2 hU
  have hW' := supportCollar_iff.2 hW
  refine determiningBlock_chart_plaquettes_local D.toSeqDom p hp (by exact_mod_cast hRM) _ hα
    (Site.cast D.size_eq_N0 '' (W : Set (Site S.size))) (fun x hx hd ↦ ?_) fun μ ν x _ hx ↦ ?_
  · rcases hp.eq_or_lt with h1 | h2
    · exact hW' x p.val.2 (h1 ▸ p.property.2.1.1) (h1 ▸ hd)
    · exact hW' x _ (D.toSeqDom.Ω_anti (by omega) hx) (by
        rw [dist_self]; exact mul_nonneg (by norm_num) (Lattices.sp_pos D.toSeqDom.Lpos _).le)
  · have h := (hX.2 (p.val.1 - 1) (by have := p.property.1; omega)).1 μ ν x hx
    have hval (κ) (y) (hy : y ∈ Site.cast D.size_eq_N0 '' (W : Set (Site S.size)))
        (hy' : y + unit _ κ ∈ Site.cast D.size_eq_N0 '' (W : Set (Site S.size))) :
        supportedConfigValue D.toSeqDom _ ((SupportField.restrict W U).toSupported D.toSeqDom
          D.size_eq_N0) κ y = U.toConfig.cast D.size_eq_N0 κ y := by
      rw [SupportField.toSupported_restrict]
      exact dite_eq_left ⟨hy, hy'⟩
    obtain ⟨h₀, hμ, hν, hμν⟩ := hx
    rwa [SmallPlaquettes.plaq_congr _ _ μ ν x (hval μ x h₀.1 hμ.1) (hval ν _ hμ.1 hμν.1)
      (hval μ _ hν.1 (by rw [add_right_comm]; exact hμν.1)) (hval ν x h₀.1 hν.1)] at h

/-- **The gauged move of a regular field by a small complex form is defined** (Core,
`def:gauged-move`, `lem:admissible-explicit`): there is a number `ρ > 0`, depending on `G` and `L`
only, such that for a field `U` whose restriction to a set `W` with a collar lies in `𝔘_W(α)`,
`α ≤ ρ`, and a form `A` with complex values and `a_j |A(b)| ≤ ρ` at the sites of the scale `a_j`,
the averages, the transports and the logarithms in the gauge transformation `g` of
`𝒢(A; U) = (e^{ia₀A}U)^g` are in their open charts, and `g` has values in `G^c` if `A` has values in
`𝔤^c`. -/
theorem exists_moveGauge_chart [CompactSpace G.carrier] (hG : G.LieInput) (L : ℕ) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ {S : Scales}, S.L = L → ∀ {e : ℕ} {he : e ≤ S.mT} {R : ℕ}
      [NeZero R] (D : DomainSeq S e he R), 2 * S.L ≤ R * S.L ^ e →
      ∀ (W : Finset (Site S.size)), D.HasCollar W → ∀ (U : GField G S.size) (α : ℝ), 0 ≤ α →
      α ≤ ρ → SupportField.restrict W U ∈ regularFields D W hG α →
      ∀ A : Form1 N S.size,
      (∀ μ x, vectorBlockSpacing D.toSeqDom (x.cast D.size_eq_N0) * ‖A μ x‖ ≤ ρ) →
      (∀ p, PrincipalAdmissibleTransformationAnalyticChart D.toSeqDom .mean
        (U.toConfig.cast D.size_eq_N0) (AverageHolo.moveC (U.toConfig.cast D.size_eq_N0)
          (aC D.toSeqDom • Form1.cast D.size_eq_N0 A)) p) ∧
      ((∀ μ x, A μ x ∈ G.lieC) → ∀ x, D.moveGauge A U.toConfig x ∈ G.complexified) := by
  by_cases hL : 1 ≤ (L - 1) / 2
  · obtain ⟨c, hc, H⟩ :=
      exists_principalAdmissibleTransformation_chart G G.isClosed_mats ((L - 1) / 2) hL
    have hL₀ : (0 : ℝ) < L := by
      have : 0 < L := by omega
      exact_mod_cast this
    refine ⟨min c (c / L ^ 2), by positivity, ?_⟩
    intro S hS e he R _ D hRM W hW U α hα hαρ hU A hA
    have hα' : (S.L : ℝ) ^ 2 * α ≤ c := by
      rw [hS]
      exact (le_div_iff₀' (by positivity)).1 (hαρ.trans (min_le_right _ _))
    have hGF : LatticeKappa.IsGField G (U.toConfig.cast D.size_eq_N0) := by
      rw [← GField.toConfig_cast]
      exact GField.isGField_toConfig _
    obtain ⟨h₁, h₂⟩ := H D.toSeqDom (hS ▸ rfl) _ α hα hα' hGF
      (determiningBlockPlaquetteChart_of_mem_regularFields hRM hW hα hU) (Form1.cast D.size_eq_N0 A)
      fun μ x ↦ by
        obtain ⟨x, rfl⟩ := Site.cast_surjective D.size_eq_N0 x
        rw [Form1.cast_apply_cast]
        exact (hA μ x).trans (min_le_left _ _)
    refine ⟨h₁, fun hLie x ↦ h₂ (fun μ y ↦ ?_) _⟩
    obtain ⟨y, rfl⟩ := Site.cast_surjective D.size_eq_N0 y
    rw [Form1.cast_apply_cast]
    exact hLie μ y
  · exact ⟨1, one_pos, fun {S} hS ↦ absurd S.three_le_L (by omega)⟩

/-- **`lem:gauged-bound`** (Core): there are numbers `ρ > 0` and `C > 0`, depending on `G` and `L`
only, such that for a field `U` whose restriction to a set `W` with a collar lies in `𝔘_W(α)`,
`α ≤ ρ`, a form `A` with complex values, and a site `x` in the block `Δ` of the determining set, of
the scale `a_j`: if `a_j |A(b)| ≤ t ≤ ρ` at the sites of `Δ`, the gauge transformation `g`
of `𝒢(A; U) = (e^{ia₀A}U)^g` satisfies `‖g(x) - 1‖ ≤ C t`. -/
theorem exists_norm_moveGauge_sub_one_le [CompactSpace G.carrier] (hG : G.LieInput) (L : ℕ) :
    ∃ ρ C : ℝ, 0 < ρ ∧ 0 < C ∧ ∀ {S : Scales}, S.L = L → ∀ {e : ℕ} {he : e ≤ S.mT} {R : ℕ}
      [NeZero R] (D : DomainSeq S e he R), 2 * S.L ≤ R * S.L ^ e →
      ∀ (W : Finset (Site S.size)), D.HasCollar W → ∀ (U : GField G S.size) (α : ℝ), 0 ≤ α →
      α ≤ ρ → SupportField.restrict W U ∈ regularFields D W hG α →
      ∀ (A : Form1 N S.size) (x : Site S.size) (t : ℝ), 0 ≤ t → t ≤ ρ →
      (∀ μ y, D.toSeqDom.ef (y.cast D.size_eq_N0) ∈
          D.toSeqDom.Δy (determiningBlockOfFine D.toSeqDom (x.cast D.size_eq_N0)).val →
        vectorBlockSpacing D.toSeqDom (y.cast D.size_eq_N0) * ‖A μ y‖ ≤ t) →
      ‖(D.moveGauge A U.toConfig x : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ C * t := by
  by_cases hL : 1 ≤ (L - 1) / 2
  · obtain ⟨r, C, hr, hC, H⟩ :=
      retained_two_moves_principal_gauge_bound G G.isClosed_mats ((L - 1) / 2) hL
    have hL₀ : (0 : ℝ) < L := by
      have : 0 < L := by omega
      exact_mod_cast this
    refine ⟨min (r / 2) (2 * r / L ^ 2), C, by positivity, hC, ?_⟩
    intro S hS e he R _ D hRM W hW U α hα hαρ hU A x t ht htρ hA
    subst hS
    have hα' : (S.L : ℝ) ^ 2 * α ≤ 2 * r :=
      (le_div_iff₀' (by positivity)).1 (hαρ.trans (min_le_right _ _))
    have hGF : LatticeKappa.IsGField G (U.toConfig.cast D.size_eq_N0) := by
      rw [← GField.toConfig_cast]
      exact GField.isGField_toConfig _
    have key := (H D.toSeqDom rfl _ α hα hα' hGF
      (determiningBlockPlaquetteChart_of_mem_regularFields hRM hW hα hU)
      (determiningBlockOfFine D.toSeqDom (x.cast D.size_eq_N0)) 0 (Form1.cast D.size_eq_N0 A) t ht
      (fun i y hy _ ↦ ?_) (x.cast D.size_eq_N0) (mem_determiningBlockOfFine _ _)).1
    · rw [retainedTwoMovesGauge, smul_zero, AverageHolo.moveC_zero,
        principalAdmissibleTransformation_self] at key
      simpa [moveGauge] using key
    · obtain ⟨y, rfl⟩ : ∃ z : Site S.size, z.cast D.size_eq_N0 = y :=
        ⟨y.cast D.size_eq_N0.symm, by simp⟩
      have h := hA i y hy
      rw [determiningBlock_local_spacing _ _ _ hy] at h
      rw [sub_zero, Form1.cast_apply_cast]
      exact ⟨by simpa using (half_pos hr).le, h.trans (htρ.trans (min_le_left _ _)), h⟩
  · exact ⟨1, 1, one_pos, one_pos, fun {S} hS ↦ absurd S.three_le_L (by omega)⟩

end CoreLean.WilsonLoop.DomainSeq
