module

public import CoreLean.StepDensity
public import CoreLean.WilsonLoop.Core.OrderZeroTerms

/-!
# The order-zero family at the background of a step

[WL] `lem:zero-coupling-family`, Supplement `S-lem:zero-order-family`.
`zero_order_step` combines the local clauses and agreement of `zero_terms` with a real
logarithmic identity. The thresholds may be included in the two minima of Core
`thm:small-field-step` before choosing the numbers of the step.

The free Gaussian contributes `log gauss - (N/2) log (2π/γr)`, with `N` the real dimension
of the free bonds. For each coarse bond the Jacobian contributes the negative log absolute
determinant less `3 dim(𝔤) log L`. Identifying the Gaussian times the inverse absolute
determinants with `levelNormalisation` requires the separate comparison of the two constrained
Gaussian integrals. No logarithm of a complex exponential is taken.
-/

@[expose] public section

open Set MeasureTheory Filter
open scoped Matrix Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal PartitionUnity
  MultiscaleAverages RetainedGauge RetainedUnit SequenceOperators CompressedInverse
  ConcretePairing RetainedSmallField LatticePaths ActStep Contracted Contracted.Grid
  RetainedVariational ComplexGauss ConjAlgebra JacReal JacZ ParamExp

variable {N : ℕ} [NeZero N]
variable {G : GaugeGroup N} {hG : G.LieInput} {R₀ : SeqDom} {P₀ : DerivedConstants hG R₀.L}
  {ν : SettingNumbers}
  {κ mm aV0 aV1 B₃ εBF cloc : ℝ} {k n mM : ℕ} {ρ : RefNumbers} {α₀ α₁ E₀ : ℝ} {𝔫 : FluctNums}
  {𝒢 : StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM}
  {𝒞 : StepCouplings ρ 𝒢 α₀ α₁ E₀}

namespace FluctStep

variable (X : FluctStep 𝔫 𝒢 𝒞)

/-- The terms of [WL] `lem:zero-coupling-family` ignore the old action, cut-off, background
data and fluctuation threshold. Of `FluctNums` it suffices to fix the action numbers, the
walk scale, `γ` and the parameters `rM`, `CD` of `ActStep`. The latter two are kept fixed
to compare the whole walk data by proof irrelevance. The pair setting uses only `F`, `mw`
and `γ` from `FluctNums`.
Take `D = 𝒢.D` and `h = 𝒢.small` for the original geometry. -/
theorem zeroE_congr {𝔫' : FluctNums} {ρ' : RefNumbers} {a₀ a₁ E : ℝ}
    {D : StepData hG 𝒢.S aV0 aV1 B₃ εBF} {h : B₃ * D.ε₁ ≤ cloc}
    {𝒞' : StepCouplings ρ' (𝒢.withD D h) a₀ a₁ E}
    (X' : FluctStep 𝔫' (𝒢.withD D h) 𝒞')
    (hrM : 𝔫'.rM = 𝔫.rM) (hCD : 𝔫'.CD = 𝔫.CD)
    (hF : 𝔫'.F = 𝔫.F) (hmw : 𝔫'.mw = 𝔫.mw) (hγ : 𝔫'.γ = 𝔫.γ) {Br : ℝ} (hBr : 1 ≤ Br) :
    X'.zeroE Br hBr = X.zeroE Br hBr := by
  cases 𝔫
  cases 𝔫'
  dsimp only at hrM hCD hF hmw hγ
  subst_vars
  rfl

open Classical in
/-- The sum in [WL] `eq:zero-coupling-family` over points is a sum over polymers. -/
theorem sum_zeroE {Br : ℝ} (hBr : 1 ≤ Br) (U : Config N (SequenceAverages.N0 𝒢.S)) :
    ∑ᶠ (z : 𝒢.Tr) (_ : z ∈ 𝒢.S.TL (n + 1)), regularSumAt hG (n + 1) (X.zeroE Br hBr) U z =
      ∑ W ∈ Finset.univ.filter fun W ↦ (scaleGrid 𝒢.S (n + 1)).Conn W,
        (X.Ed Br hBr (X.gs W) (currentPair 𝒢.S hG (X.gs W) U) +
          X.Zd Br hBr (X.gs W) (currentPair 𝒢.S hG (X.gs W) U)) := by
  have hj : n + 1 ≤ 𝒢.S.k := 𝒢.step.lt_k
  have hfin := 𝒢.S.finite_TL hj
  have h1 : ∀ z : 𝒢.Tr, regularSumAt hG (n + 1) (X.zeroE Br hBr) U z =
      ∑ W ∈ Finset.univ.filter fun W ↦ (scaleGrid 𝒢.S (n + 1)).Conn W,
        if z ∈ X.gs W then X.zeroE Br hBr (X.gs W) (currentPair 𝒢.S hG (X.gs W) U) z else 0 := by
    intro z
    refine (locDomain_sum 𝒢.S hj (fun Y ↦ X.zeroE Br hBr Y (currentPair 𝒢.S hG Y U) z) z).trans ?_
    rw [← Finset.filter_filter, Finset.sum_filter]
  rw [finsum_mem_eq_finite_toFinset_sum _ hfin, Finset.sum_congr rfl fun z _ ↦ h1 z,
    Finset.sum_comm]
  refine Finset.sum_congr rfl fun W hW ↦ ?_
  have hWc := (Finset.mem_filter.1 hW).2
  rw [← Finset.sum_filter]
  have e : ((hfin.toFinset.filter fun z ↦ z ∈ X.gs W : Finset 𝒢.Tr) : Set 𝒢.Tr) =
      𝒢.S.TL (n + 1) ∩ X.gs W := by
    ext z
    rw [Finset.mem_coe, Finset.mem_filter, hfin.mem_toFinset]
    exact Iff.rfl
  have h := X.sum_zeroE_domain hBr hWc (currentPair 𝒢.S hG (X.gs W) U)
  rw [← e, finsum_mem_coe_finset] at h
  exact h

/-- The real logarithm in the Jacobian term of [WL] `lem:zero-coupling-family`, at every
bond of the coarse torus. -/
def RealJacobian : Prop :=
  ∃ hq : ∀ c : Bd 𝒢.S (n + 1), ∀ B ∈ G.lie, qc X.avg (X.bot c) c.1 (hS 𝒢.S) B ∈ G.lie,
    ∀ c, (JacF.zJ hG X.avg (X.bot c) c.1 (hS 𝒢.S)).im = 0 ∧
      0 < LinearMap.det (restrR hG (JacF.Lq X.avg (X.bot c) c.1 (hS 𝒢.S))
        (JacF.Lq_mem_lie (hq c))) ∧
      -Real.log |LinearMap.det (restrR hG (JacF.Lq X.avg (X.bot c) c.1 (hS 𝒢.S))
        (JacF.Lq_mem_lie (hq c)))| =
        3 * Module.finrank ℝ (VR hG) * Real.log 𝒢.S.L +
          (JacF.zJ hG X.avg (X.bot c) c.1 (hS 𝒢.S)).re

private lemma realJacobian (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ))
    (hΛ : 𝒢.Λ = univ) : X.RealJacobian := by
  obtain ⟨hq, -⟩ := X.exp_zc hGc hconn hΛ
  have hj : n < 𝒢.S.k := 𝒢.step.lt_k
  obtain ⟨-, hrM, r, hr, -⟩ := X.real
  have hLog : ∀ W : (Matrix (Fin N) (Fin N) ℂ)ˣ, W ∈ G.carrier → ‖(W : Matrix (Fin N) (Fin N) ℂ) -
      1‖ ≤ r →
      (1 / Complex.I : ℂ) • LogM (W : Matrix (Fin N) (Fin N) ℂ) ∈ G.lie := fun W hW h ↦ by
    obtain ⟨A, hA, -, -, h1, -⟩ := hr.chart W hW h
    rw [h1, smul_smul, one_div_mul_cancel Complex.I_ne_zero, one_smul]
    exact hA
  obtain ⟨hV, hcs, -⟩ := X.bg.st
  have hcO : ∀ c : Bd 𝒢.S (n + 1), c ∈ X.σ.cset := fun c ↦
    (hcs c).2 (Or.inl (X.inner.sub (hΛ ▸ Set.mem_univ _)))
  have hU : X.qBg.U = 𝒢.D.U :=
    congrArg Quad.U (pt_bgW (T := walkSeq 𝒢.S n 𝔫.mw X.hmw X.hC) hG 𝒢.D.U_regular.1)
  have hV' : X.σ.Vref = X.avg :=
    hV.trans (congrArg (fun V ↦ RetainedUnit.Vq (hS 𝒢.S) 𝒢.S.mT 𝒢.S.k V n) hU)
  have hh : 1 ≤ hS 𝒢.S := by have := SequenceAverages.L_eq 𝒢.S; have := X.L49; omega
  have hm : 1 ≤ 𝒢.S.mT := le_trans (by norm_num) (X.pset 1 le_rfl).two_le_mT
  have hB := fun c ↦ coordBondHyp X.σ hh hm hj (hcO c)
  rw [hV'] at hB
  refine ⟨hq, fun c ↦ ?_⟩
  obtain ⟨h1, h2, h3⟩ := JacF.zJ_real hG hconn
    (fun Y hY ↦ qc_mem_lieC (hB c) hG hGc hr.pos hLog hrM hY) (hq c)
    ((hB c).u_G _ (Or.inl (zc_Bm (hB c).hn (X.bot c) c.1)))
    ((JacF.norm_Emap_bond hG (hB c) hGc hr.pos hLog hrM).trans (by norm_num))
  refine ⟨h1, h2, ?_⟩
  have hL : (2 * (hS 𝒢.S : ℝ) + 1) = (𝒢.S.L : ℝ) := by
    rw [SequenceAverages.L_eq 𝒢.S]
    push_cast
    ring
  simpa only [one_mul, Real.log_one, sub_zero, hL] using h3 1 one_pos

/-- [WL] `eq:zero-coupling-family` at a torus background in step coordinates.
The whole sum is the displayed real number, including its additive constant. -/
structure ZeroIdentity (E : TermFamily (N := N) 𝒢.S) : Prop where
  /-- The free Gaussian integral is positive. -/
  pos : 0 < X.gauss
  /-- Each Jacobian logarithm is real and has the stated determinant formula. -/
  jacobian : X.RealJacobian
  /-- The value of the sum as a real logarithm. -/
  total : ∑ᶠ (z : 𝒢.Tr) (_ : z ∈ 𝒢.S.TL (n + 1)),
      regularSumAt hG (n + 1) E 𝒢.D.U z =
    ((Real.log X.gauss -
      ((Module.finrank ℝ (VR hG) * X.nBonds : ℕ) : ℝ) / 2 * Real.log (2 * Real.pi / 𝔫.F.γr) +
      ∑ c : Bd 𝒢.S (n + 1), (JacF.zJ hG X.avg (X.bot c) c.1 (hS 𝒢.S)).re : ℝ) : ℂ)

/-- The order-zero counterpart of Core `thm:small-field-step`(i)–(iii), for the same step.
The identity uses this one family at every other choice of data on the torus. -/
structure ZeroOrderStep : Prop where
  /-- Core `def:regular-terms` except for covariance of the total. -/
  terms : ∃ T : WilsonLoop.LocalRegularTerms 𝒢.Q (n + 1) α₀ α₁
    (X.E₀new 𝒢.Q.Br 𝒢.Q.one_le_Br) κ, T.E = X.zeroE 𝒢.Q.Br 𝒢.Q.one_le_Br
  /-- Agreement in a region, independently of the old action. -/
  region : X.ZeroRegion
  /-- [WL] `eq:zero-coupling-family` for arbitrary data, with no matching of cut-offs. -/
  identity : ∀ (D : StepData hG 𝒢.S aV0 aV1 B₃ εBF) (h : B₃ * D.ε₁ ≤ cloc)
    {𝒞' : StepCouplings ρ (𝒢.withD D h) α₀ α₁ E₀} (X' : FluctStep 𝔫 (𝒢.withD D h) 𝒞'),
    X'.ZeroIdentity (X.zeroE 𝒢.Q.Br 𝒢.Q.one_le_Br)

end FluctStep

/-- Uniform thresholds for [WL] `lem:zero-coupling-family` in the coordinates of Core
`thm:small-field-step`. The potentials are used for admissibility of the background and in
upstream's `StepMap`.
Take the minimum with these thresholds before choosing `F` and `γ` for the step. -/
theorem zero_order_step {G : GaugeGroup N} (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ))
    (hsimple : SimpleLie hG) (hN : 1 ≤ N) (R₀ : SeqDom) (hR₀ : 28 ≤ R₀.L)
    (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) (hh : 1 ≤ hS R₀)
    (hPG : GridGood G hG hGc hconn (hS R₀) hh P₀) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ {ν : SettingNumbers}
      {κ mm aV0 aV1 B₃ εBF cloc : ℝ} {k n mM : ℕ} {ρ : RefNumbers}
      {α₀ α₁ E₀ : ℝ} {𝔫 : FluctNums} {𝒢 : StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM}
      {𝒞 : StepCouplings ρ 𝒢 α₀ α₁ E₀} (X : FluctStep 𝔫 𝒢 𝒞)
      (_𝒱 : LAPots 𝔫 hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM ρ α₀ α₁ E₀),
      0 ≤ ρ.Ct → 0 ≤ ρ.Cs → 𝔫.F.cGam ≤ c₀ → 𝔫.γ ≤ γ₀ → P₀.ϱ ≤ ν.layer.ϱb →
      2 * (27 + R₀.L) * R₀.L ^ ν.mc ≤ R₀.L ^ mM →
      𝒢.Λ = univ → X.SpaceRadii 𝒢.Q.Br α₀ α₁ → mm / 2 ≤ α₀ → X.ZeroOrderStep := by
  classical
  obtain ⟨c, hc, r, hr, H⟩ := det_terms hG hGc hconn hN R₀ hR₀
  obtain ⟨c', hc', γ, hγ, H'⟩ := zero_terms hG hGc hconn hsimple hN R₀ hR₀ P₀ hP₀ hh hPG
  have hl : 0 < Real.log (1 + r) / 3 :=
    div_pos (Real.log_pos (by linarith only [hr.pos])) (by norm_num)
  refine ⟨_, lt_min hc hc', _, lt_min hl hγ, ?_⟩
  intro ν κ mm aV0 aV1 B₃ εBF cloc k n mM ρ α₀ α₁ E₀ 𝔫 𝒢 𝒞 X 𝒱 hCt hCs hC hΓ hϱ hM hΛ hR hmm
  obtain ⟨hreg, ht⟩ := H' X 𝒱 hCt hCs (le_min_iff.mp hC).2 (le_min_iff.mp hΓ).2 hϱ hM hΛ hR
  refine ⟨ht, hreg, fun D h 𝒞' X' ↦ ?_⟩
  rw [← X.zeroE_congr X' rfl rfl rfl rfl rfl 𝒢.Q.one_le_Br]
  suffices ∀ {𝒢 : StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM}
      {𝒞 : StepCouplings ρ 𝒢 α₀ α₁ E₀} (X : FluctStep 𝔫 𝒢 𝒞),
      𝒢.Λ = univ → X.SpaceRadii 𝒢.Q.Br α₀ α₁ →
      X.ZeroIdentity (X.zeroE 𝒢.Q.Br 𝒢.Q.one_le_Br) from
    this X' hΛ ⟨hR.pos₀, hR.pos₁, hR.sum, hR.seven, hR.three, hR.five⟩
  intro 𝒢 𝒞 X hΛ hR
  have hj : n + 1 ≤ 𝒢.S.k := 𝒢.step.lt_k
  let Br := 𝒢.Q.Br
  have hBr : 1 ≤ Br := 𝒢.Q.one_le_Br
  have hγr := (le_min_iff.mp hΓ).1
  have hterm : ∀ W ∈ Finset.univ.filter fun W ↦ (scaleGrid 𝒢.S (n + 1)).Conn W,
      X.Ed Br hBr (X.gs W) (currentPair 𝒢.S hG (X.gs W) 𝒢.D.U) =
        WalkFamilies.Ed hG (X.pset Br hBr).hmn (X.det Br hBr).ω (X.det Br hBr).K
          (X.det Br hBr).Sset ((X.pset Br hBr).cen (X.gs W)) X.qBg := by
    intro W hW
    have hWc := (Finset.mem_filter.1 hW).2
    have hd : IsLocDomain 𝒢.S (n + 1) (X.gs W) := isLocDomain_gset hj hWc
    have hsub : X.gs W ⊆ 𝒢.Λ := hΛ ▸ subset_univ _
    have hne : (X.gs W).Nonempty := by
      obtain ⟨c, hc⟩ := hWc.nonempty
      exact ⟨_, mem_iUnion₂.2 ⟨c, hc, refSite_mem_cell 𝒢.S (n + 1) c⟩⟩
    have hrep := (𝒱.clauses 𝒢).2.2.2.2.2 (n + 1) (by omega) le_rfl (X.gs W) hd
      (hsub.trans X.inner.sub) Br hBr α₀ α₁ hmm hR.pos₁
    have hmem : 𝒢.bg (X.gs W) ∈ pairSpace₂ 𝒢.Q (n + 1) (X.gs W) α₀ α₁ := ⟨_, _, hrep⟩
    obtain ⟨-, -, d, -⟩ := H X (le_min_iff.mp hC).1 hγr hBr hR _ hsub hd hne
    exact (d _ hmem).trans (X.Ed_bg hGc hconn hBr hsub hd.isCubeUnion
      (X.space_sub hBr hR hr hγr _ hmem))
  obtain ⟨hpos, hdet⟩ := X.sum_Ed hBr
  have hJ := X.realJacobian hGc hconn hΛ
  refine ⟨hpos, hJ, ?_⟩
  obtain ⟨_, hJ⟩ := hJ
  rw [X.sum_zeroE hBr, Finset.sum_add_distrib, Finset.sum_congr rfl hterm]
  erw [X.sum_Zd hBr hΛ]
  rw [Complex.ofReal_add, Complex.ofReal_sub, hdet,
    add_sub_cancel_left, Complex.ofReal_sum]
  exact congrArg (_ + ·) (Finset.sum_congr rfl fun c _ ↦
    Complex.ext rfl ((hJ c).1.trans (Complex.ofReal_im _).symm))

end CoreLean.WalkFamilies
