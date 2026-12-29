module

public import CoreLean.WilsonLoop.Core.ChainFarLink
public import CoreLean.WilsonLoop.Core.PlainChain
public import CoreLean.WilsonLoop.Core.ReferenceBases

/-!
# The two third configurations — Core `lem:chain-far`

## Main statements

* `ChainFar.configuration` applies the product logarithm on a set of bonds.
* `Label.AreSmallOld.chainFarConfiguration` combines this with the recursion for
  the chain at a pair and its plain chain, given the common base description.

## Implementation notes

The first difference at a site reads every outgoing bond of the plain
configuration. We keep the set of agreement for this configuration separate
from the set on which both configurations are compared.

## References

Core `def:chain-pair`, `def:plain-chain`, `eq:chain-far-configuration`,
`eq:chain-far-configuration-bound`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open ChainFar SequenceIndex RetainedVariational SupportField

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {S : Scales} {e R : ℕ} {he : e ≤ S.mT}
  [NeZero R] {D : DomainSeq S e he R}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

namespace ChainFar

/-- The maximum over the two signs in `eq:chain-far-configuration-bound`. -/
def gaugeError (w : GLN) : ℝ := max ‖(w : Mat) - 1‖ ‖(w⁻¹ : GLN).val - 1‖

/-- **The two third configurations** of Core `lem:chain-far`. The identity uses only
bonds of `Y`. For the bound, the plain move must also give the outgoing bonds. -/
theorem configuration {U : GField G S.size} {K P : Form1 N S.size}
    {Y X : Finset (Site S.size)} {c cp : Config N S.size} {s : Source S} {γ M : ℝ}
    (hc : EqOnBondsIn Y c (D.gaugedMove K U.toConfig))
    (hp : EqOnBondsIn X cp (D.gaugedMove P U.toConfig))
    (hy : Y ⊆ X) (hn : ∀ x ∈ Y, ∀ μ, x + unit S.size μ ∈ X)
    (hK : ∀ x, unitNorm U.toConfig K (D.spacingAt x) x ≤ 1 / 256)
    (hP : ∀ x, unitNorm U.toConfig P (D.spacingAt x) x ≤ 1 / 256)
    (hw : ∀ x ∈ Y, ‖(D.moveGauge K U.toConfig x : Mat) - 1‖ ≤ 1 / 4)
    (hv : ∀ x ∈ Y, ‖(D.moveGauge P U.toConfig x : Mat) - 1‖ ≤ 1 / 4)
    (hd : Decays s γ M (D.linkError U.toConfig K P)) :
    EqOnBondsIn Y c ((expMul (S.spacing 0 : ℂ) (D.linkDifferenceForm U.toConfig K P) cp).gauge
      (D.linkGauge U.toConfig K P)) ∧
    ∀ x ∈ Y, ∀ t, 0 ≤ t → s.Far x t →
      unitNorm cp (D.linkDifferenceForm U.toConfig K P) (D.spacingAt x) x +
        gaugeError (D.linkGauge U.toConfig K P x) ≤ 32 * M * Real.exp (-γ * t) := by
  have ha (x) : S.spacing 0 ≤ D.spacingAt x := S.spacing_monotone (Nat.zero_le _)
  have fine {A : Form1 N S.size} (h : ∀ x, unitNorm U.toConfig A (D.spacingAt x) x ≤ 1 / 256)
      (μ x) : S.spacing 0 * ‖A μ x‖ ≤ 1 / 256 :=
    (mul_norm_le_unitNorm (S.spacing_pos 0).le μ).trans
      ((unitNorm_mono_unit (S.spacing_pos 0).le (ha x)).trans (h x))
  constructor
  · apply hc.trans
    rw [D.gaugedMove_eq_gauge_linkDifferenceForm (fine hK) (fine hP)]
    intro b hb
    simp only [Config.gauge, expMul, hp.mono hy b hb, DomainSeq.linkGauge]
  · intro x hx t ht hz
    rw [unitNorm_congr hp (hy hx) (hn x hx), mul_assoc]
    exact D.unitNorm_linkDifferenceForm_add_le (G := G) (fun μ z ↦ (U μ z).property)
      (ha x) (hK x) (hP x) (hw x hx) (hv x hx) (hd x t ht hz)

/-- The sites of the comparison in `eq:chain-far-configuration`. -/
def Source.outside (s : Source S) (Y : Finset (Site S.size)) : Finset (Site S.size) := by
  classical
  exact Y.filter fun x ↦ x ∉ s.Z

end ChainFar

namespace Label.AreSmallOld

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : OperationParams}
  {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} [CompactSpace G.carrier]
  (h𝒳 : ℓ.AreSmallOld P 𝒳) (𝔟 : BoundaryParams C G) (hL : 28 ≤ C.L)
  (Wp Y₁ Y₂ Y₃ : Finset (Site C.size)) (Z : ℓ.ChainCentre G) (A : ℓ.ChainArguments N)
  (Zp : PlainCentre G C.toScales) (V : Config N C.size)

local notation "D₃" => h𝒳.newSeqOn 𝔟 hL Y₃
local notation "D₂" => h𝒳.outerSeqOn 𝔟 hL Y₂
local notation "c₁" => h𝒳.thirdConfig 𝔟 hL Wp Y₁ Y₂ Y₃ Z A
local notation "cp" => h𝒳.plainThird 𝔟 hL Wp Y₁ Y₂ Y₃ Zp V

/-- **Core `eq:chain-far-configuration` and `eq:chain-far-configuration-bound`** from
the common base descriptions. The last sequence `D₁` may be localised to a cut
domain. Its spacing is used throughout. All three link errors are taken at their
respective bases. -/
theorem chainFarConfiguration {D₁ : DomainSeq C.toScales 𝔟.eMc 𝔟.heMc 27}
    {s : Source C.toScales} {Q : Numbers} {X : Finset (Site C.size)}
    {U₁ U₂ U₃ : GField G C.size} {K₁ K₂ K₃ P₁ P₂ P₃ : Form1 N C.size}
    {b₃ : LBond (D₃).toSeqDom → Mat} {b₂ : LBond (D₂).toSeqDom → Mat}
    {b₁ : LBond D₁.toSeqDom → Mat} {H₁ H₂ H₃ : Site C.size → ℝ}
    (h₃ : IsStep Q s D₃ b₃ 0 ((D₃).linkError U₃.toConfig K₃ P₃) H₃)
    (h₂ : IsStep Q s D₂ b₂ ((D₃).linkError U₃.toConfig K₃ P₃) ((D₂).linkError U₂.toConfig K₂ P₂) H₂)
    (h₁ : IsStep Q s D₁ b₁ ((D₂).linkError U₂.toConfig K₂ P₂) (D₁.linkError U₁.toConfig K₁ P₁) H₁)
    (hc : EqOnBondsIn (s.outside Y₁) c₁ (D₁.gaugedMove K₁ U₁.toConfig))
    (hp : EqOnBondsIn X cp (D₁.gaugedMove P₁ U₁.toConfig))
    (hy : s.outside Y₁ ⊆ X) (hn : ∀ x ∈ s.outside Y₁, ∀ μ, x + unit C.size μ ∈ X)
    (hK : ∀ x, unitNorm U₁.toConfig K₁ (D₁.spacingAt x) x ≤ 1 / 256)
    (hP : ∀ x, unitNorm U₁.toConfig P₁ (D₁.spacingAt x) x ≤ 1 / 256)
    (hw : ∀ x ∈ s.outside Y₁, ‖(D₁.moveGauge K₁ U₁.toConfig x : Mat) - 1‖ ≤ 1 / 4)
    (hv : ∀ x ∈ s.outside Y₁, ‖(D₁.moveGauge P₁ U₁.toConfig x : Mat) - 1‖ ≤ 1 / 4) :
    EqOnBondsIn (s.outside Y₁) c₁
      ((expMul (C.spacing 0 : ℂ) (D₁.linkDifferenceForm U₁.toConfig K₁ P₁) cp).gauge
        (D₁.linkGauge U₁.toConfig K₁ P₁)) ∧
    ∀ x ∈ s.outside Y₁, ∀ t, 0 ≤ t → s.Far x t →
      unitNorm cp (D₁.linkDifferenceForm U₁.toConfig K₁ P₁) (D₁.spacingAt x) x +
        gaugeError (D₁.linkGauge U₁.toConfig K₁ P₁ x) ≤
      32 * Q.K₁ C.L * Real.exp (-(Q.rate / 16) * t) :=
  configuration hc hp hy hn hK hP hw hv (three_links h₃ h₂ h₁).2.2.1

end Label.AreSmallOld

namespace DomainSeq.IsSupportBackgroundBase

open PairConcrete WalkLocal

variable {W : Finset (Site S.size)} {hG : G.LieInput} {a₀v ρ B₆ : ℝ} {V : Data G S}
  {U : GField G S.size} {B F : LBond D.toSeqDom → Matrix (Fin N) (Fin N) ℂ}

private theorem fine_le (h : D.IsSupportBackgroundBase hG W a₀v V U ρ B₆)
    (hB : B ∈ rowPolydiscC G _ ρ) (μ : Fin 4) (x : Site S.size) :
    S.spacing 0 * ‖D.backgroundForm hG W V U ρ B₆ B μ x‖ ≤ B₆ * ‖B‖ :=
  (mul_le_mul_of_nonneg_right (S.spacing_monotone (Nat.zero_le _)) (norm_nonneg _)).trans
    (h.spacingAt_mul_norm_backgroundForm_le hB μ x)

/-- Both factors in `eq:chain-far-configuration` are real at real rows. -/
theorem linkDifferenceForm_real (h : D.IsSupportBackgroundBase hG W a₀v V U ρ B₆)
    (hB : B ∈ rowPolydisc G _ ρ) (hF : F ∈ rowPolydisc G _ ρ)
    (hs : B₆ * ‖B‖ + B₆ * ‖F‖ < 1 / 10) (μ : Fin 4) (x : Site S.size) :
    D.linkDifferenceForm U.toConfig (D.backgroundForm hG W V U ρ B₆ B)
      (D.backgroundForm hG W V U ρ B₆ F) μ x ∈ G.lie ∧
    D.linkGauge U.toConfig (D.backgroundForm hG W V U ρ B₆ B)
      (D.backgroundForm hG W V U ρ B₆ F) x ∈ G.carrier := by
  have real {J : LBond D.toSeqDom → Mat} (hJ : J ∈ rowPolydisc G _ ρ) :
      D.backgroundForm hG W V U ρ B₆ J μ x ∈ G.lie := by
    rw [← Form1.cast_apply_cast D.size_eq_N0 (D.backgroundForm hG W V U ρ B₆ J),
      cast_backgroundForm]
    exact (h.isLandauFamilyOn_supportBackgroundField.real _ hJ).mem_lie _ _
  exact D.linkDifferenceForm_mem_lie hG (real hB) (real hF)
    (h.moveGauge_backgroundForm_mem hB x) (h.moveGauge_backgroundForm_mem hF x)
    ((add_le_add (h.fine_le (rowPolydisc_subset_rowPolydiscC hB) μ x)
      (h.fine_le (rowPolydisc_subset_rowPolydiscC hF) μ x)).trans_lt hs)

omit [NeZero N] in
private theorem analytic_pair {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {c : Config N S.size} {A : E → Form1 N S.size} {u v : E} {μ : Fin 4} {x : Site S.size}
    (hu : AnalyticAt ℂ (fun t ↦ A t μ x) u) (hv : AnalyticAt ℂ (fun t ↦ A t μ x) v)
    (hw : AnalyticAt ℂ (fun t ↦ (D.moveGauge (A t) c x : Mat)) u)
    (hk : AnalyticAt ℂ (fun t ↦ (D.moveGauge (A t) c x : Mat)) v)
    (hs : S.spacing 0 * ‖A u μ x‖ + S.spacing 0 * ‖A v μ x‖ < Real.log 2) :
    AnalyticAt ℂ (fun p ↦ D.linkDifferenceForm c (A p.1) (A p.2) μ x) (u, v) ∧
      AnalyticAt ℂ (fun p ↦ (D.linkGauge c (A p.1) (A p.2) x : Mat)) (u, v) :=
  D.analyticAt_linkDifferenceForm (A := fun p : E × E ↦ A p.1) (B := fun p ↦ A p.2)
    (μ := μ) (x := x) (U := c) (z := (u, v))
    (hu.comp_of_eq (analyticAt_fst (p := (u, v))) rfl)
    (hv.comp_of_eq (analyticAt_snd (p := (u, v))) rfl)
    (hw.comp_of_eq (analyticAt_fst (p := (u, v))) rfl)
    (hk.comp_of_eq (analyticAt_snd (p := (u, v))) rfl) hs

/-- **Joint holomorphy in the rows** of the two minimisers in
`eq:chain-far-configuration`, with a chart uniform in the localisation. -/
theorem exists_analyticAt_linkDifferenceForm [CompactSpace G.carrier] (hG : G.LieInput) (L : ℕ) :
    ∃ c > (0 : ℝ), ∀ {S : Scales}, S.L = L → ∀ {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R]
      {D : DomainSeq S e he R}, 2 * S.L ≤ R * S.L ^ e → ∀ {W : Finset (Site S.size)},
      D.HasCollar W → ∀ {a₀v ρ B₆ α : ℝ} {V : Data G S} {U : GField G S.size},
      D.IsSupportBackgroundBase hG W a₀v V U ρ B₆ → 0 ≤ α → α ≤ c →
      restrict W U ∈ regularFields D W hG α →
      ∀ {B F : LBond D.toSeqDom → Mat}, B ∈ rowPolydiscC G _ ρ → F ∈ rowPolydiscC G _ ρ →
      B₆ * ‖B‖ ≤ c → B₆ * ‖F‖ ≤ c → ∀ μ x,
        AnalyticAt ℂ (fun p ↦ D.linkDifferenceForm U.toConfig
          (D.backgroundForm hG W V U ρ B₆ p.1) (D.backgroundForm hG W V U ρ B₆ p.2) μ x)
          (B, F) ∧
        AnalyticAt ℂ (fun p ↦ (D.linkGauge U.toConfig
          (D.backgroundForm hG W V U ρ B₆ p.1) (D.backgroundForm hG W V U ρ B₆ p.2) x : Mat))
          (B, F) := by
  obtain ⟨r, hr, hw⟩ := exists_analyticAt_moveGauge hG L
  refine ⟨min r (1 / 256), lt_min hr (by norm_num), ?_⟩
  intro S hS e he R _ D hRM W hW a₀v ρ B₆ α V U h hα hc hU B F hB hF h1 h2 μ x
  have hv {J : LBond D.toSeqDom → Mat} := hw hS hRM hW h hα (le_min_iff.1 hc).1 hU (B := J)
  refine analytic_pair (D := D) (A := D.backgroundForm hG W V U ρ B₆)
    (h.analyticAt_backgroundForm hB μ x) (h.analyticAt_backgroundForm hF μ x)
    (hv hB (le_min_iff.1 h1).1 x) (hv hF (le_min_iff.1 h2).1 x) ?_
  refine (add_le_add ((h.fine_le hB μ x).trans (le_min_iff.1 h1).2)
    ((h.fine_le hF μ x).trans (le_min_iff.1 h2).2)).trans_lt ?_
  linarith only [Real.log_two_gt_d9]

end DomainSeq.IsSupportBackgroundBase

end CoreLean.WilsonLoop
