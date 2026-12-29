module

public import CoreLean.WilsonLoop.Core.FinerSecondOrder
public import CoreLean.WilsonLoop.Lattice.CurrentAnalytic

/-!
# Keeping the forms fixed in the finer second order estimate

## Main statements

* `AnQuintPair` asks for analyticity of the first two fields and the
  resulting second entry, allowing arbitrary choices of the forms of (E4).
* `AnQuintPair.fixForms` is the local change of coordinates at one point.
* `TrivTerm.analyticAt_of_anQuintPair` applies holomorphy in the coordinate
  ball with no regularity assumption on the choices of K and ψ.

## References

Core `prop:finer-second-order`, the paragraph after the proof of constancy
on the fibres, and `prop:lower-scale-chain`, "The second family".
-/

@[expose] public section

noncomputable section

open Filter
open scoped Matrix.Norms.L2Operator Topology

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceOperators RetainedSmallField RetainedVariational
  PairConcrete LatticePaths GaugeGroup RelativeAverage

variable {N n : ℕ} [NeZero n] {G : GaugeGroup N} {hG : G.LieInput} {a : ℂ}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {e : E}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- The data which vary holomorphically in Core `prop:finer-second-order`.
The separate forms need not even be continuous. -/
structure AnQuintPair (a : ℂ) (hG : G.LieInput) (Q : E → Quint N n) (e : E) : Prop where
  A : ∀ ν x, AnalyticAt ℂ (fun y ↦ (Q y).A ν x) e
  B : ∀ ν x, AnalyticAt ℂ (fun y ↦ (Q y).B ν x) e
  second : ∀ ν x, AnalyticAt ℂ (fun y ↦ (Q y).second a hG ν x) e

/-- Keep K and ψ from P. Solve the equation of `def:trivial-coordinates`
for p at the pair of Q. -/
def Quint.fixForms (a : ℂ) (hG : G.LieInput) (P Q : Quint N n) : Quint N n where
  A := Q.A
  B := Q.B
  K := P.K
  ψ := P.ψ
  p μ x := Q.second a hG μ x - D0 a (Q.base a) P.ψ μ x + current a hG (Q.base a) μ x -
    current a hG (Q.cfg a) μ x - Ds2 a 1 P.K μ x

omit [NeZero n] in
/-- At the centre the original quintuple, hence its size, is unchanged. -/
theorem Quint.fixForms_self (P : Quint N n) : P.fixForms a hG P = P := by
  suffices (P.fixForms a hG P).p = P.p by
    change Quint.mk _ _ _ _ (P.fixForms a hG P).p = P
    rw [this]
  funext μ x
  simp only [fixForms, second]
  abel

omit [NeZero n] in
/-- The new coordinates represent the same second entry at every parameter. -/
theorem Quint.second_fixForms (P Q : Quint N n) :
    (P.fixForms a hG Q).second a hG = Q.second a hG := by
  funext μ x
  simp only [second, fixForms, cfg, base]
  abel

/-- The gauge field of the pair of a quintuple with entries in `𝔤^c` lies in `G^c`. -/
theorem Quint.InLie.cfg_mem {Q : Quint N n} (hQ : Q.InLie G) (a : ℂ) (hG : G.LieInput)
    (μ : Fin 4) (x : Site n) : Q.cfg a μ x ∈ G.complexified :=
  expMul_mem a hG (expMul_mem a hG (fun _ _ ↦ G.complexified.one_mem) hQ.B) hQ.A μ x

/-- The second entry of the pair of a quintuple with entries in `𝔤^c` lies in `𝔤^c`. -/
theorem Quint.InLie.second_mem {Q : Quint N n} (hQ : Q.InLie G) (a : ℂ) (hG : G.LieInput)
    (μ : Fin 4) (x : Site n) : Q.second a hG μ x ∈ G.lieC := by
  have h1 : ∀ μ x, (1 : Config N n) μ x ∈ G.complexified := fun _ _ ↦ G.complexified.one_mem
  have hb := expMul_mem a hG h1 hQ.B
  have add : ∀ {Y Z : Mat}, Y ∈ G.lieC → Z ∈ G.lieC → Y + Z ∈ G.lieC :=
    (G.lieCSubmodule hG).add_mem
  exact add ((G.lieCSubmodule hG).sub_mem (add (add (hQ.p μ x) (Ds2_mem a hG h1 hQ.K μ x))
    (current_mem_lieC a hG (hQ.cfg_mem a hG) μ x)) (current_mem_lieC a hG hb μ x))
    (D0_mem_lieC hG a hb hQ.ψ μ x)

/-- The replacement is still in the complex Lie algebra and preserves
antisymmetry of the two-form. -/
theorem Quint.InLie.fixForms {P Q : Quint N n} (hP : P.InLie G) (hQ : Q.InLie G) :
    (P.fixForms a hG Q).InLie G := by
  refine ⟨hQ.A, hQ.B, hP.K, hP.ψ, fun μ x ↦ ?_, hP.skew⟩
  have h1 : ∀ μ x, (1 : Config N n) μ x ∈ G.complexified := fun _ _ ↦ G.complexified.one_mem
  have hb := expMul_mem a hG h1 hQ.B
  have sub : ∀ {Y Z : Mat}, Y ∈ G.lieC → Z ∈ G.lieC → Y - Z ∈ G.lieC :=
    (G.lieCSubmodule hG).sub_mem
  exact sub (sub ((G.lieCSubmodule hG).add_mem (sub (hQ.second_mem a hG μ x)
    (D0_mem_lieC hG a hb hP.ψ μ x)) (current_mem_lieC a hG hb μ x))
    (current_mem_lieC a hG (hQ.cfg_mem a hG) μ x)) (Ds2_mem a hG h1 hP.K μ x)

variable {Q : E → Quint N n}

private theorem analytic_currents [NeZero N] (a : ℂ) (hG : G.LieInput)
    (hA : ∀ ν x, AnalyticAt ℂ (fun y ↦ (Q y).A ν x) e)
    (hB : ∀ ν x, AnalyticAt ℂ (fun y ↦ (Q y).B ν x) e) (μ : Fin 4) (x : Site n) :
    AnalyticAt ℂ (fun y ↦ current a hG ((Q y).cfg a) μ x) e ∧
    AnalyticAt ℂ (fun y ↦ current a hG ((Q y).base a) μ x) e := by
  have hb : ∀ ν z, AnalyticAt ℂ (fun y ↦ ((Q y).base a ν z : Mat)) e :=
    fun ν z ↦ analyticAt_expMul (hB ν z) analyticAt_const
  have hc : ∀ ν z, AnalyticAt ℂ (fun y ↦ ((Q y).cfg a ν z : Mat)) e :=
    fun ν z ↦ analyticAt_expMul (hA ν z) (hb ν z)
  exact ⟨analyticAt_pi_iff.1 (analyticAt_pi_iff.1 (analyticAt_current a hG hc) μ) x,
    analyticAt_pi_iff.1 (analyticAt_pi_iff.1 (analyticAt_current a hG hb) μ) x⟩

/-- All existing analytic quintuples supply the weaker local hypothesis. -/
theorem AnQuint.anQuintPair [NeZero N] (h : AnQuint Q e) : AnQuintPair a hG Q e := by
  refine ⟨h.A, h.B, fun μ x ↦ ?_⟩
  obtain ⟨hc, hb⟩ := analytic_currents a hG h.A h.B μ x
  have he : AnalyticAt ℂ (fun y ↦ ((Q y).base a μ x : Mat)) e :=
    analyticAt_expMul (h.B μ x) analyticAt_const
  have hd : AnalyticAt ℂ (fun y ↦ Ds2 a 1 (Q y).K μ x) e :=
    analyticAt_Ds2 (fun _ _ ↦ analyticAt_const) h.K μ x
  exact ((((h.p μ x).add hd).add hc).sub hb).add (analyticAt_D0 he h.ψ)

/-- Locally analytic coordinates with the same pair, through Q(e). -/
theorem AnQuintPair.fixForms [NeZero N] (h : AnQuintPair a hG Q e) :
    AnQuint (fun y ↦ (Q e).fixForms a hG (Q y)) e := by
  refine ⟨h.A, h.B, fun _ _ _ ↦ analyticAt_const, fun _ ↦ analyticAt_const, fun μ x ↦ ?_⟩
  obtain ⟨hc, hb⟩ := analytic_currents a hG h.A h.B μ x
  have he : AnalyticAt ℂ (fun y ↦ ((Q y).base a μ x : Mat)) e :=
    analyticAt_expMul (h.B μ x) analyticAt_const
  have hd : AnalyticAt ℂ (fun y ↦ D0 a ((Q y).base a) (Q e).ψ μ x) e :=
    analyticAt_D0 he (fun _ ↦ analyticAt_const)
  exact ((((h.second μ x).sub hd).add hb).sub hc).sub analyticAt_const

/-- Core `prop:finer-second-order`: holomorphy of F at the corrected
coordinates P₁. Only the centre has to be in the open unit ball. -/
theorem TrivTerm.analyticAt_of_anQuintPair [NeZero N] {S : SeqDom}
    {X : Set (Tor (ellT S.L S.mT))} {j : ℕ} {β ϱ : ℝ} {w : QWeights}
    {𝔇 : Set (Config N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S))}
    {f : Config N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S) → ℂ}
    (hf : TrivTerm hG X j β w 𝔇 f ϱ)
    {P : E → Quint N (SequenceAverages.N0 S)} (h : AnQuintPair (aC S) hG P e)
    (hl : ∀ᶠ y in 𝓝 e, (P y).InLie G) (hs : semZ hG S X j β w (QCoord.ofQuint (P e)) < 1) :
    AnalyticAt ℂ (fun y ↦ f ((P y).cfg (aC S), (P y).second (aC S) hG)) e := by
  let φ : E → QCoord hG S := fun y ↦ QCoord.ofQuint ((P e).fixForms (aC S) hG (P y))
  have ha : AnalyticAt ℂ φ e := h.fixForms.ofQuint
  have hb := hf.holo (φ e) (by simpa only [φ, Quint.fixForms_self] using hs)
  refine (hb.comp ha).congr ?_
  filter_upwards [hl] with y hy
  simp only [Function.comp_apply, φ,
    QCoord.toQuint_ofQuint (hl.self_of_nhds.fixForms (a := aC S) (hG := hG) hy),
    Quint.second_fixForms]
  rfl

/-- The continuation and quadratic bound of `prop:finer-second-order` after
the change to P₁. The equality on the real slice is the gauge step. Neither
the choice of the forms in P₁ nor the map q itself has to be analytic. -/
theorem TrivTerm.family_norm_sub_le_of_anQuintPair [NeZero N] (hsimple : G.IsSimple)
    {S : SeqDom} {X : Set (Tor (ellT S.L S.mT))} {j : ℕ} {β ϱ σ : ℝ} {w : QWeights}
    {𝔇 : Set (Config N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S))}
    {f : Config N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S) → ℂ}
    (hf : TrivTerm hG X j β w 𝔇 f ϱ) {ι : Type*} [Fintype ι] {Ω : Set (ι → ℂ)}
    (ho : IsOpen Ω) (hc : Convex ℝ Ω) (hst : ∀ z ∈ Ω, star z ∈ Ω)
    {P : (ι → ℂ) → Quint N (SequenceAverages.N0 S)}
    (ha : ∀ z ∈ Ω, AnQuintPair (aC S) hG P z) (hl : ∀ z ∈ Ω, (P z).InLie G)
    (hσ : 0 < σ) (hσ' : σ ≤ 1 / 4)
    (hs : ∀ z ∈ Ω, semZ hG S X j β w (QCoord.ofQuint (P z)) ≤ σ)
    {q : (ι → ℂ) → Config N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S)}
    (hq : AnalyticOnNhd ℂ (fun z ↦ f (q z)) Ω)
    (he : ∀ z ∈ Ω, star z = z → f ((P z).cfg (aC S), (P z).second (aC S) hG) = f (q z))
    {z : ι → ℂ} (hz : z ∈ Ω) : ‖f (q z) - f (1, 0)‖ ≤ 8 * ϱ * σ ^ 2 := by
  have hdiff : AnalyticOnNhd ℂ
      (fun y ↦ f ((P y).cfg (aC S), (P y).second (aC S) hG) - f (q y)) Ω := by
    intro y hy
    exact (hf.analyticAt_of_anQuintPair (ha y hy) ((ho.eventually_mem hy).mono hl)
      ((hs y hy).trans_lt (by linarith))).sub (hq y hy)
  have heq := eq_zero_of_real_points ho hc hst hdiff
    (fun y hy hr ↦ sub_eq_zero.mpr (he y hy hr)) hz
  have hb := hf.norm_sub_le hsimple hσ hσ' (hs z hz)
  rw [QCoord.toQuint_ofQuint (hl z hz), sub_eq_zero.mp heq] at hb
  exact hb

end CoreLean.WilsonLoop

end
