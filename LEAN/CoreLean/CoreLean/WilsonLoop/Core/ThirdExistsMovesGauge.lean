module

public import CoreLean.WilsonLoop.Core.ArgumentRotation
public import CoreLean.WilsonLoop.Core.MoveGaugeBlock
public import CoreLean.WilsonLoop.Core.UnitAverageLieC

/-!
# The gauge transformation of a move at a complex base

The gauge transformation of a gauged move `𝒢(H; V) = (e^{ia₀H}V)^g` (Core, `Continuum Limit
Drafts/BALABAN_CORE.tex`, `def:gauged-move`) at a complex configuration `V = e^{ia₀A}U` over a gauge
field `U`.  For small forms `A` and `H` with values in `𝔤^c` it has values in `G^c`.  Its distance
from the identity is estimated in `DomainSeq.exists_anchorBound_relativeGauge`.

## Main statements

* `CoreLean.RetainedVariational.exists_principalAdmissibleTransformation_move_mem_complexified`,
  `CoreLean.WilsonLoop.DomainSeq.exists_moveGauge_mem_complexified`: the values on one block, on
  upstream's lattice and on ours.

## Implementation notes

The statement for a gauge field as base and a form with values in `𝔤`
(`exists_principalAdmissibleTransformation_mem`) is continued along the curves
`A(s) = s ℑA - s² ℜA`, `H(s) = s ℑH - s² ℜH`.  They have values in `𝔤` for real `s` and pass
through `A` and `H` at `s = i`.  For small real `s` the configuration `e^{ia₀A(s)}U` is a gauge
field with small plaquettes, as there are finitely many plaquettes and their bound for `U` is
strict.  The logarithm of the transformation is holomorphic on `|s| < 2`, and so it is in `𝔤^c`.

## References

* Core, `def:gauged-move`, `lem:gauged-bound`, `lem:admissible-explicit`.
-/

@[expose] public section

open Filter Finset Topology

open scoped Matrix.Norms.L2Operator ComplexStarModule

noncomputable section

namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators RetainedGauge
  RetainedAdmissiblePair PairConcrete WalkLocal LatticePaths AverageHolo LatticeKappa
  MultiscaleAverages RelativeAverage WilsonLoop

variable {N : ℕ} [NeZero N]

omit [NeZero N] in
/-- The curve `s ↦ s ℑZ - s² ℜZ` through `0` and, at `s = i`, through `Z ∈ 𝔤^c`: its values are in
`𝔤^c`, those at real `s` in `𝔤`. -/
private theorem realCurve {G : GaugeGroup N} (hG : G.LieInput) {Z : Matrix (Fin N) (Fin N) ℂ}
    (hZ : Z ∈ G.lieC) :
    (∀ t : ℝ, (t : ℂ) • (ℑ Z : Matrix (Fin N) (Fin N) ℂ) -
      (t : ℂ) ^ 2 • (ℜ Z : Matrix (Fin N) (Fin N) ℂ) ∈ G.lie) ∧
    (∀ s : ℂ, s • (ℑ Z : Matrix (Fin N) (Fin N) ℂ) -
      s ^ 2 • (ℜ Z : Matrix (Fin N) (Fin N) ℂ) ∈ G.lieC) := by
  have hre := GaugeGroup.realPart_mem_lie hZ
  have him := GaugeGroup.imaginaryPart_mem_lie hZ
  refine ⟨fun t ↦ ?_, fun s ↦ ?_⟩
  · have h := (G.lieSubmodule hG).sub_mem ((G.lieSubmodule hG).smul_mem t him)
      ((G.lieSubmodule hG).smul_mem (t ^ 2) hre)
    rwa [← Complex.coe_smul, ← Complex.coe_smul, Complex.ofReal_pow] at h
  · exact (GaugeGroup.lieCSubmodule hG).sub_mem
      ((GaugeGroup.lieCSubmodule hG).smul_mem _ (G.lie_subset_lieC him))
      ((GaugeGroup.lieCSubmodule hG).smul_mem _ (G.lie_subset_lieC hre))

omit [NeZero N] in
/-- The bound of the curve for `|s| ≤ 2`. -/
private theorem norm_realCurve_le (Z : Matrix (Fin N) (Fin N) ℂ) {s : ℂ} (hs : ‖s‖ ≤ 2) :
    ‖s • (ℑ Z : Matrix (Fin N) (Fin N) ℂ) - s ^ 2 • (ℜ Z : Matrix (Fin N) (Fin N) ℂ)‖ ≤
      6 * ‖Z‖ := by
  have h₁ := imaginaryPart.norm_le Z
  have h₂ := realPart.norm_le Z
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul, norm_smul, norm_pow]
  have h₃ : ‖s‖ ^ 2 ≤ 4 := by nlinarith [norm_nonneg s]
  calc _ ≤ 2 * ‖Z‖ + 4 * ‖Z‖ := by gcongr <;> assumption
    _ = _ := by ring

omit [NeZero N] in
/-- The value of the curve at `s = i`. -/
private theorem realCurve_I (Z : Matrix (Fin N) (Fin N) ℂ) :
    Complex.I • (ℑ Z : Matrix (Fin N) (Fin N) ℂ) -
      Complex.I ^ 2 • (ℜ Z : Matrix (Fin N) (Fin N) ℂ) = Z := by
  rw [Complex.I_sq, neg_one_smul, sub_neg_eq_add, add_comm]
  exact realPart_add_I_smul_imaginaryPart Z

/-- **The transformation of a small complex move of a complex base has values in `G^c`** (Core,
`lem:gauged-bound`, `lem:admissible-explicit`), on a block of a sequence of domains: there is
`ρ > 0`, depending on `G` and the block size only, with the following property.  Let `Δ` be the
block of a point of the determining set, of the scale `a_j`, `U` a gauge field with
`|U(∂p) - 1| ≤ ρ (a₀/a_j)²` at the plaquettes with corners in `Δ`, and `A` and `H` forms with values
in `𝔤^c` and `a_j|A| ≤ ρ`, `a_j|H| ≤ ρ` on the bonds of `Δ`.  Then the transformation of `e^{ia₀H}V`
relative to `V = e^{ia₀A}U` has values in `G^c` on `Δ`. -/
theorem exists_principalAdmissibleTransformation_move_mem_complexified (G : GaugeGroup N)
    (hG : G.LieInput) (hGc : IsClosed G.mats) (h : ℕ) (hh : 1 ≤ h) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ S : SeqDom, hS S = h → ∀ (p : BPt S)
      (U : Config N (SequenceAverages.N0 S)) (A H : Form1 N (SequenceAverages.N0 S)),
      IsGField G U →
      (∀ μ ν x, μ ≠ ν → PlaqIn (S.ef ⁻¹' S.Δy p.val) μ ν x →
        hs ((plaq U μ ν x : Matrix (Fin N) (Fin N) ℂ) - 1) ≤
          ρ * (a0 S / sp S.L S.k p.val.1) ^ 2) →
      (∀ μ x, S.ef x ∈ S.Δy p.val → S.ef (x + unit _ μ) ∈ S.Δy p.val →
        A μ x ∈ G.lieC ∧ sp S.L S.k p.val.1 * ‖A μ x‖ ≤ ρ) →
      (∀ μ x, S.ef x ∈ S.Δy p.val → S.ef (x + unit _ μ) ∈ S.Δy p.val →
        H μ x ∈ G.lieC ∧ sp S.L S.k p.val.1 * ‖H μ x‖ ≤ ρ) →
      ∀ x, S.ef x ∈ S.Δy p.val →
        principalAdmissibleTransformation S .mean (moveC U (aC S • A))
          (moveC (moveC U (aC S • A)) (aC S • H)) x ∈ G.complexified := by
  classical
  obtain ⟨r, hr, hr₄, hlog⟩ := log_mem_lie G hGc
  obtain ⟨ρ₁, hρ₁, hmem⟩ := exists_principalAdmissibleTransformation_mem G hGc h hh
  obtain ⟨ρ₂, C, hρ₂, hC, hchart⟩ := exists_move_of_move_chart G hGc h hh
    (r₀ := 1 / 4096) (by norm_num)
  refine ⟨min (ρ₁ / 6 / 2) (min (ρ₂ / 6) (r / (6 * C))), by positivity, ?_⟩
  intro S hSh p U A H hU hP hA hH x hx
  set ρ := min (ρ₁ / 6 / 2) (min (ρ₂ / 6) (r / (6 * C))) with hρ_def
  have hρ : 0 < ρ := by positivity
  have h₁ : ρ ≤ ρ₁ / 6 / 2 := min_le_left _ _
  have h₂ : ρ ≤ ρ₂ / 6 := (min_le_right _ _).trans (min_le_left _ _)
  have h₃ : C * (6 * ρ) ≤ r := by
    have := (le_div_iff₀ (by positivity)).1
      ((min_le_right (ρ₁ / 6 / 2) _).trans (min_le_right (ρ₂ / 6) (r / (6 * C))))
    linarith
  have hsp : 0 < sp S.L S.k p.val.1 := Lattices.sp_pos S.Lpos _
  have ha₀ : 0 < a0 S := a0_pos S
  have hSize (j : ℕ) (hj : j < p.val.1) : 4 * hS S + 2 ≤ nn (hS S) S.mT S.k j :=
    (by omega : 4 * hS S + 2 ≤ 4 * hS S + 4).trans
      (RetainedInteriorAveragesStep.level_size S (hj.trans_le p.property.1))
  -- the curves through the forms, cut off outside the block
  let cut (B : Form1 N (SequenceAverages.N0 S)) (s : ℂ) : Form1 N (SequenceAverages.N0 S) :=
    fun μ z ↦ if S.ef z ∈ S.Δy p.val ∧ S.ef (z + unit _ μ) ∈ S.Δy p.val then
      s • (ℑ (B μ z) : Matrix (Fin N) (Fin N) ℂ) - s ^ 2 • (ℜ (B μ z) : Matrix (Fin N) (Fin N) ℂ)
    else 0
  have hcutI (B : Form1 N (SequenceAverages.N0 S)) (μ) (z) (hz : S.ef z ∈ S.Δy p.val)
      (hz' : S.ef (z + unit _ μ) ∈ S.Δy p.val) : B μ z = cut B Complex.I μ z := by
    simp only [cut, hz, hz', and_self, ite_true, realCurve_I]
  have hcutA (B : Form1 N (SequenceAverages.N0 S)) (μ) (z) (s : ℂ) :
      AnalyticAt ℂ (fun s ↦ cut B s μ z) s := by
    dsimp only [cut]
    split_ifs
    · exact (analyticAt_id.smul analyticAt_const).sub ((analyticAt_id.pow 2).smul analyticAt_const)
    · exact analyticAt_const
  have hcut {B : Form1 N (SequenceAverages.N0 S)}
      (hB : ∀ μ x, S.ef x ∈ S.Δy p.val → S.ef (x + unit _ μ) ∈ S.Δy p.val →
        B μ x ∈ G.lieC ∧ sp S.L S.k p.val.1 * ‖B μ x‖ ≤ ρ) (μ) (z) :
      (∀ t : ℝ, cut B t μ z ∈ G.lie) ∧ ∀ s : ℂ, ‖s‖ ≤ 2 → cut B s μ z ∈ G.lieC ∧
        sp S.L S.k p.val.1 * ‖cut B s μ z‖ ≤ 6 * ρ := by
    dsimp only [cut]
    split_ifs with hz
    · obtain ⟨hB, hn⟩ := hB μ z hz.1 hz.2
      refine ⟨(realCurve hG hB).1, fun s hs ↦ ⟨(realCurve hG hB).2 s, ?_⟩⟩
      calc _ ≤ sp S.L S.k p.val.1 * (6 * ‖B μ z‖) := by gcongr; exact norm_realCurve_le _ hs
        _ ≤ _ := by linarith
    · exact ⟨fun _ ↦ G.zero_mem_lie, fun s _ ↦ ⟨G.lie_subset_lieC G.zero_mem_lie, by
        rw [norm_zero, mul_zero]; positivity⟩⟩
  set V : ℂ → Config N (SequenceAverages.N0 S) := fun s ↦ moveC U (aC S • cut A s) with hV
  have hVA (μ) (z) (s : ℂ) : AnalyticAt ℂ (fun s ↦ (V s μ z : Matrix (Fin N) (Fin N) ℂ)) s := by
    simp only [hV, moveC, Units.val_mul, expU_val, Pi.smul_apply]
    exact ((NormedSpace.exp_analytic _).comp_of_eq
      (((hcutA A μ z s).fun_const_smul (c := aC S)).fun_const_smul (c := Complex.I)) rfl).fun_mul
        analyticAt_const
  set g : ℂ → (Matrix (Fin N) (Fin N) ℂ)ˣ := fun s ↦ principalAdmissibleTransformation S .mean
    (V s) (moveC (V s) (aC S • cut H s)) x with hg
  -- the charts and the bound along the curves
  have hch (s : ℂ) (hs : ‖s‖ ≤ 2) := hchart S hSh p U (cut A s) (cut H s) ρ (6 * ρ) (6 * ρ) hU
    hρ.le (by linarith) (by positivity) (by linarith) (by positivity) (by linarith) hP
      (fun μ z _ _ ↦ (hcut hA μ z).2 s hs) fun μ z _ _ ↦ ((hcut hH μ z).2 s hs).2
  have hgn (s : ℂ) (hs : ‖s‖ ≤ 2) : ‖(g s : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ r :=
    ((hch s hs).2 x hx).trans h₃
  have hD {s : ℂ} (hs : s ∈ Metric.ball (0 : ℂ) 2) : ‖s‖ ≤ 2 := (mem_ball_zero_iff.1 hs).le
  have hgA : AnalyticOnNhd ℂ
      (fun s ↦ (1 / Complex.I) • LogM (g s : Matrix (Fin N) (Fin N) ℂ)) (Metric.ball 0 2) := by
    intro s hs
    refine AnalyticAt.fun_const_smul (((analyticOnNhd_LogM _ ?_).comp_of_eq
      (principalAdmissibleTransformation_move_analyticAt_on_determining_block S .mean p hSize V
        (cut H) s (fun μ z _ _ ↦ hVA μ z s) (fun μ z _ _ ↦ hcutA H μ z s)
          ((admissiblePair_analyticChart_of_groupChart S p _ _ (by norm_num) le_rfl
            (hch s (hD hs)).1).principal) x hx) rfl))
    exact (hgn s (hD hs)).trans_lt (hr₄.trans_lt (by norm_num))
  -- near `0` the real points of the curve are moves of gauge fields with small plaquettes
  have hreal : ∀ᶠ t : ℝ in 𝓝 0, (1 / Complex.I) • LogM (g t : Matrix (Fin N) (Fin N) ℂ) ∈
      GaugeGroup.lieCSubmodule hG := by
    have hplaq : ∀ᶠ t : ℝ in 𝓝 0, ∀ μ ν z, μ ≠ ν → PlaqIn (S.ef ⁻¹' S.Δy p.val) μ ν z →
        hs ((plaq (V t) μ ν z : Matrix (Fin N) (Fin N) ℂ) - 1) ≤
          ρ₁ * (a0 S / sp S.L S.k p.val.1) ^ 2 := by
      refine eventually_all.2 fun μ ↦ eventually_all.2 fun ν ↦ eventually_all.2 fun z ↦
        eventually_imp_distrib_left.2 fun hμν ↦ eventually_imp_distrib_left.2 fun hz ↦ ?_
      have hcV : ContinuousAt (fun t : ℝ ↦ V t) 0 := by
        have hc : Continuous fun s : ℂ ↦ aC S • cut A s := (continuous_pi fun μ ↦
          continuous_pi fun z ↦ continuous_iff_continuousAt.2 fun s ↦
            (hcutA A μ z s).continuousAt).const_smul (aC S)
        exact (RetainedUnit.continuous_moveC.comp
          (continuous_const.prodMk (hc.comp Complex.continuous_ofReal))).continuousAt
      have hd : ContinuousAt (fun t : ℝ ↦
          (plaq (V t) μ ν z : Matrix (Fin N) (Fin N) ℂ) - 1) 0 :=
        ((Units.continuous_val.comp (RetainedUnit.continuous_hol _)).continuousAt.comp hcV).sub
          continuousAt_const
      have hhs : Continuous (hs : Matrix (Fin N) (Fin N) ℂ → ℝ) := by
        unfold hs hs2 ntr
        fun_prop
      refine (hhs.continuousAt.comp hd).eventually_le_const (lt_of_le_of_lt ?_
        (mul_lt_mul_of_pos_right (by linarith : ρ < ρ₁) (by positivity)))
      have hV0 : V ((0 : ℝ) : ℂ) = U := by
        have h0 : cut A 0 = 0 := by funext μ z; simp [cut]
        rw [Complex.ofReal_zero, hV]
        beta_reduce
        rw [h0, smul_zero, AverageHolo.moveC_zero]
      simpa only [Function.comp_apply, hV0] using hP μ ν z hμν hz
    filter_upwards [hplaq, Metric.ball_mem_nhds (0 : ℝ) two_pos] with t ht ht₂
    have ht₂' : ‖(t : ℂ)‖ ≤ 2 := by simpa using (mem_ball_zero_iff.1 ht₂).le
    refine G.lie_subset_lieC (hlog (g t) ?_ r (hgn t ht₂') le_rfl).1
    refine hmem S hSh p (V t) (cut H t) ρ₁ (fun μ z ↦ ?_) hρ₁.le le_rfl ht
      (fun μ z _ _ ↦ ⟨(hcut hH μ z).1 t, ((hcut hH μ z).2 t ht₂').2.trans (by linarith)⟩) x hx
    exact G.carrier.mul_mem (exp_mem_of_lie G (G.smul_mem_lie ((hcut hA μ z).1 t) (a0 S)))
      (hU μ z)
  have key := hgA.mapsTo_of_eventually_ofReal_mem (convex_ball _ _).isPreconnected (x₀ := 0)
    (by simp) hG.isClosed_lieC hreal (x := Complex.I) (by simp)
  have hI : ‖Complex.I‖ ≤ 2 := by simp
  have hVI : ∀ μ z, S.ef z ∈ S.Δy p.val → S.ef (z + unit _ μ) ∈ S.Δy p.val →
      moveC U (aC S • A) μ z = V Complex.I μ z := fun μ z hz hz' ↦ by
    simp only [hV, moveC, Pi.smul_apply, hcutI A μ z hz hz']
  rw [principalAdmissibleTransformation_move_congr_on_determining_block S .mean p hSize hVI
    (hcutI H) x hx]
  refine Subgroup.subset_closure ⟨_, key, Units.ext ?_⟩
  rw [smul_smul, mul_one_div_cancel Complex.I_ne_zero, one_smul, expU_val, exp_LogM]
  exact (hgn _ hI).trans_lt (hr₄.trans_lt (by norm_num))

end CoreLean.RetainedVariational

namespace CoreLean.WilsonLoop.DomainSeq

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators RetainedGauge
  RetainedVariational PairConcrete WalkLocal LatticePaths

variable {N : ℕ} [NeZero N]

/-- **The gauge transformation of a small complex move at a complex base has values in `G^c`**
(Core, `def:gauged-move`, `lem:gauged-bound`), on a block: there is `ρ > 0`, depending on `G` and
`L` only, with the following property.  Let `U` be a gauge field with
`|U(∂p) - 1| ≤ ρ (a₀/a_j)²` at the plaquettes in a block of the scale `a_j`, and let `A` and `H`
have on its bonds values in `𝔤^c` and `a_j|A| ≤ ρ`, `a_j|H| ≤ ρ`.  Then the gauge transformation of
`𝒢(H; V) = (e^{ia₀H}V)^g`, `V = e^{ia₀A}U`, has values in `G^c` on the block. -/
theorem exists_moveGauge_mem_complexified (G : GaugeGroup N) [CompactSpace G.carrier] (L : ℕ) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ {S : Scales}, S.L = L → ∀ {e : ℕ} {he : e ≤ S.mT} {R : ℕ}
      [NeZero R] (D : DomainSeq S e he R) (p : BPt D.toSeqDom) (U : GField G S.size)
      (A H : Form1 N S.size),
      (∀ q ∈ plaquettesIn (D.blockSites p),
        (plaqDev U q : ℝ) ≤ ρ * (S.spacing 0 / S.spacing p.val.1) ^ 2) →
      (∀ b ∈ bondsIn (D.blockSites p),
        A b.1 b.2 ∈ G.lieC ∧ S.spacing p.val.1 * ‖A b.1 b.2‖ ≤ ρ) →
      (∀ b ∈ bondsIn (D.blockSites p),
        H b.1 b.2 ∈ G.lieC ∧ S.spacing p.val.1 * ‖H b.1 b.2‖ ≤ ρ) →
      ∀ x ∈ D.blockSites p,
        D.moveGauge H (expMul (S.spacing 0 : ℂ) A U.toConfig) x ∈ G.complexified := by
  by_cases hL : 1 ≤ (L - 1) / 2
  swap
  · exact ⟨1, one_pos, fun {S} hS ↦ absurd S.three_le_L (by omega)⟩
  obtain ⟨ρ, hρ, h⟩ := exists_principalAdmissibleTransformation_move_mem_complexified G
    G.lieInput_of_compactSpace G.isClosed_mats ((L - 1) / 2) hL
  refine ⟨ρ, hρ, ?_⟩
  intro S hS e he R _ D p U A H hU hA hH x hx
  subst hS
  have key := h D.toSeqDom rfl p (U.toConfig.cast D.size_eq_N0) (Form1.cast D.size_eq_N0 A)
    (Form1.cast D.size_eq_N0 H) (by rw [← GField.toConfig_cast]; exact GField.isGField_toConfig _)
    (fun μ ν z _ ↦ hs_plaq_cast_le_of_forall_mem_plaquettesIn hρ.le hU μ ν z)
    (D.sp_toSeqDom p.val.1 ▸ forall_cast_of_forall_mem_bondsIn
      (P := fun X ↦ X ∈ G.lieC ∧ S.spacing p.val.1 * ‖X‖ ≤ ρ) hA)
    (D.sp_toSeqDom p.val.1 ▸ forall_cast_of_forall_mem_bondsIn
      (P := fun X ↦ X ∈ G.lieC ∧ S.spacing p.val.1 * ‖X‖ ≤ ρ) hH) _ (mem_blockSites_iff.1 hx)
  rwa [moveC_cast_aC_smul, ← RetainedSmallField.SignedPerm.expMul_eq_moveC] at key

end CoreLean.WilsonLoop.DomainSeq
