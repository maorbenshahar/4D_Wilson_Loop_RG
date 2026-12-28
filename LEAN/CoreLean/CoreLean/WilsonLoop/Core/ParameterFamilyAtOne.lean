module

public import CoreLean.ParamOneCritical
public import CoreLean.RemSmallRows
public import CoreLean.WilsonLoop.Core.ActionFluctuationMove
public import CoreLean.WilsonLoop.Core.CriticalBall
public import CoreLean.WilsonLoop.Core.LocalisationFamilies

/-!
# The function with parameters at the parameters one

On the torus the families of walk terms are expansions of the operators `H`, `H₀` and `G̃` (Core,
the last sentence of `prop:parameter-field`(i); `ParameterFamilies.ExpandsAt`).  So at the
parameters one, with all cubes off the centre in `σ`, the function `𝓗°(s; 𝔟)` is the function of
`thm:critical`, at every quadruple whose second entry is the current of its configuration.

## Main statements

* `ParameterFamilies.field_one_eq_critical`: `𝓗°((1, …, 1); 𝔟)` is the critical solution, for any
  centre and for all data `𝔟` with values in `𝔤ᶜ` at which both functions are holomorphic.

## Implementation notes

For data which are small in dependence on the step the two fixed points are compared directly
(`paramField_one_eq_critical`).  Along the line `z ↦ z𝔟` both functions are holomorphic near
`|z| ≤ 1`, and the identity theorem gives the statement at `z = 1`.

## References

* Core `prop:parameter-field`(i), (iii), `thm:critical`(iii), `lem:term-pieces`(i).
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator
open Filter Topology

noncomputable section

namespace CoreLean.WilsonLoop.ParameterFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal WalkFamilies
  PartitionUnity MultiscaleAverages RetainedUnit RetainedVariational PairConcrete

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {T : SeqDom} {m n : ℕ} {κ : ℝ}
  {E : ParameterFamilies T hG m n κ} {Yc : Set (Tor (ellT T.L T.mT))}
  {σ : Finset (Tor (ellT T.L T.mT))} {Φ : Quad T N} {a₀ a : ℝ}
  {𝔟 : LBond T → Matrix (Fin N) (Fin N) ℂ}

/-- With all cubes off the centre the set `Y(σ)` is the torus. -/
private theorem ySigma_eq_univ (E : ParameterFamilies T hG m n κ)
    (hσ : (σ : Set (Tor (ellT T.L T.mT))) = paramCubes (S := T) m n Yc) :
    YSigma (S := T) m n Yc σ = Set.univ := by
  refine Set.eq_univ_of_univ_subset ?_
  rw [← ef_preimage_ZSigma_all E.hD m n Yc, ← hσ, ySigma_eq]
  exact Set.preimage_mono zSigma_subset_region

/-- The size `γ` of the second entry is not negative, and the radii `a₃`, `a₅` of the families are
positive, by the admissibility on the smallest domains and Core `prop:parameter-field`(ix). -/
private theorem IsDefinedAt.radii_pos (h : E.IsDefinedAt Yc σ 1 Φ) (hκ : 0 < κ)
    (hσ : (σ : Set (Tor (ellT T.L T.mT))) = paramCubes (S := T) m n Yc) :
    0 ≤ E.γ ∧ 0 < E.a₃ ∧ 0 < E.a₅ := by
  have hc := E.pf Yc σ h.cells Φ.U (fun _ ↦ 1) _ h.lie h.skew
  rw [Quad.move_zero_eq] at hc
  obtain ⟨-, -, -, -, -, -, -, -, ⟨_, _, _, _, _, -, h5, h4, -⟩, -⟩ :=
    hc h.adm fun _ ↦ by rw [norm_one]; exact Real.one_lt_exp_iff.mpr hκ
  obtain ⟨q, hq, -⟩ := exists_inD_enl0 E.hD 0
  have hv := (h.adm q 0 hq (Nat.zero_le _)
    ((Set.subset_univ _).trans (ySigma_eq_univ E hσ).ge)).2
  rw [QvT, ite_eq_left rfl] at hv
  exact ⟨(mul_nonneg (sq_nonneg _) (supIn_nonneg _ _)).trans (vx_parts hv.2).1.le,
    lt_of_lt_of_le (by positivity) h4, h5⟩

/-- **The two functions agree for small multiples of the data**: there the fixed points can be
compared directly. -/
private theorem eventually_solution_one {U : Config N (SequenceAverages.N0 T)}
    {v : Form1 N (SequenceAverages.N0 T) × Form2 N (SequenceAverages.N0 T) ×
      Form0 N (SequenceAverages.N0 T) × Form1 N (SequenceAverages.N0 T)}
    (hΦ : Quad.move (S := T) U v = Φ) (hv : LieCQuad (S := T) G v)
    (hskew : ∀ μ ν x, v.2.1 μ ν x = -v.2.1 ν μ x) (hκ : 0 < κ)
    (hσ : (σ : Set (Tor (ellT T.L T.mT))) = paramCubes (S := T) m n Yc)
    (h : E.IsDefinedAt Yc σ 1 Φ) (hE : E.ExpandsAt Φ) (hJ : Φ.J = current (aC T) hG Φ.U)
    (hc : 0 < E.c₁₂) (A : CriticalBall T hG Φ.U a₀ a) (hmem : ∀ c, 𝔟 c ∈ G.lieC) :
    ∀ᶠ z : ℂ in 𝓝 0, (E.solution Yc σ 1 Φ (z • 𝔟)).val =
      retainedCriticalSolution A.d fun c ↦ (z • 𝔟) c.val := by
  obtain ⟨hγ, h3, h5⟩ := h.radii_pos hκ hσ
  subst hΦ
  have hRd : 0 < retainedLinearisingRadius T.L A.d.c₄ A.d.κ A.d.κ' A.d.B :=
    lt_trans (mul_pos (by norm_num) A.a₄_pos) A.d.argument_small
  obtain ⟨η, hη, hsmall⟩ := pf_small_eta (C := E.C₁₉) (E16 := Real.exp (16 * κ))
    (E112 := Real.exp (112 * κ)) (Γ := 5 * (T.L : ℝ) ^ 4 * (T.L : ℝ) ^ (2 * E.β) * E.γ)
    hc h3 A.a₄_pos h5 hRd
  have hev : ∀ᶠ z : ℂ in 𝓝 0,
      ‖z‖ * retainedTripleSetLayerNorm (ZSigma E.hD m n Yc σ) (fun _ ↦ 1) (rowsOf _ 𝔟) < η :=
    ContinuousAt.eventually_lt (by fun_prop) continuousAt_const (by simpa using hη)
  filter_upwards [hev] with z hz
  obtain ⟨-, hb₅, hb₄, hbr⟩ := hsmall _ (layerNorm_nonneg' (ZSigma E.hD m n Yc σ)
    (rowsOf _ (z • 𝔟))) (by rwa [show rowsOf (ZSigma E.hD m n Yc σ) (z • 𝔟) = z • rowsOf _ 𝔟 from
      rfl, retainedTripleSetLayerNorm_smul])
  obtain ⟨hH, hHid, ⟨I, h₀, hid⟩, hT, hTid⟩ := hE
  exact paramField_one_eq_critical hG (E.pf Yc) hκ E.le_top σ hσ U v hv hskew h.adm hH hHid I h₀ hid
    hT hTid hJ hJ A.projected A.d (rowsOf _ (z • 𝔟))
    (fun c ↦ (G.lieCSubmodule hG).smul_mem z (hmem c.val)) hb₅ hb₄ hbr hγ

/-- **At the parameters one the function `𝓗°(s; 𝔟)` is the critical solution** (Core
`prop:parameter-field`(i), "they are expansions of `H`, `H₀`, and `G̃`", with `thm:critical`), on
the torus and about any centre: let all cubes off the centre carry a parameter, let the families
expand the three operators at the quadruple, whose second entry is the current, and let the data be
in the balls of both functions. -/
theorem field_one_eq_critical (hκ : 0 < κ)
    (hσ : (σ : Set (Tor (ellT T.L T.mT))) = paramCubes (S := T) m n Yc)
    (h : E.IsDefinedAt Yc σ 1 Φ) (hE : E.ExpandsAt Φ) (hJ : Φ.J = current (aC T) hG Φ.U)
    (hc : 0 < E.c₁₂) (A : CriticalBall T hG Φ.U a₀ a) (hmem : ∀ c, 𝔟 c ∈ G.lieC)
    (h𝔟 : E.IsSmallData Yc σ 1 𝔟) (ha : nearbyCriticalLayerNorm T 𝔟 ≤ a) :
    E.field Yc σ 1 Φ 𝔟 = retainedCriticalSolution A.d fun c ↦ 𝔟 c.val := by
  have hmem' (z : ℂ) (c : LBond T) : (z • 𝔟) c ∈ G.lieC :=
    (G.lieCSubmodule hG).smul_mem z (hmem c)
  have he := eventually_solution_one (Quad.move_zero_eq Φ) h.lie h.skew hκ hσ h hE hJ hc A hmem
  -- both functions are holomorphic along the line through the data
  have hf : AnalyticOnNhd ℂ (fun z : ℂ ↦ (E.solution Yc σ 1 Φ (z • 𝔟)).val)
      (Metric.closedBall 0 1) := fun z hz ↦ by
    have hz' : ‖z‖ ≤ 1 := by simpa using hz
    have hP := E.pf Yc σ h.cells Φ.U (fun _ ↦ 1) _ h.lie h.skew
    rw [Quad.move_zero_eq] at hP
    have hP := (hP h.adm fun _ ↦ by rw [norm_one]; exact Real.one_lt_exp_iff.mpr hκ).2.2.1 ℂ 0 0
      (ContinuousLinearMap.toSpanSingleton ℂ (rowsOf (ZSigma E.hD m n Yc σ) 𝔟))
      (fun w ↦ by simpa using h.lie) (fun w ↦ by simpa using h.skew)
      (rowsOf _ (z • 𝔟)) (fun c ↦ hmem' z c.val) ?_
    · have hP₀ : AnalyticAt ℂ (fun w : ℂ ↦ E.solution Yc σ 1 Φ ((z + w) • 𝔟)) (z - z) := by
        rw [sub_self]
        refine hP.congr (.of_forall fun w ↦ ?_)
        simp only [zero_apply, add_zero, Quad.move_zero_eq, add_smul]
        rfl
      have hP₁ := hP₀.comp (f := fun w : ℂ ↦ w - z) (analyticAt_id.sub analyticAt_const)
      simp only [Function.comp_def, add_sub_cancel] at hP₁
      exact ((retainedTripleFineSpace hG _).subtypeL.analyticAt _).comp hP₁
    · change Real.exp (112 * κ) * retainedTripleSetLayerNorm (ZSigma E.hD m n Yc σ) (fun _ ↦ 1)
        (z • rowsOf _ 𝔟) ≤ _
      rw [retainedTripleSetLayerNorm_smul]
      refine le_trans ?_ h𝔟.le
      rw [one_mul]
      exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (layerNorm_nonneg' _ _) hz')
        (Real.exp_pos _).le
  have hg : AnalyticOnNhd ℂ (fun z : ℂ ↦ retainedCriticalSolution A.d fun c ↦ (z • 𝔟) c.val)
      (Metric.closedBall 0 1) := fun z hz ↦ by
    have hz' : ‖z‖ ≤ 1 := by simpa using hz
    refine (A.analytic (z • 𝔟) (hmem' z) ?_).comp (f := fun z : ℂ ↦
      fun c : BlockFormDirichlet.retainedLayerBonds T Set.univ ↦ (z • 𝔟) c.val)
      ((ContinuousLinearMap.toSpanSingleton ℂ fun c :
        BlockFormDirichlet.retainedLayerBonds T Set.univ ↦ 𝔟 c.val).analyticAt z)
    refine le_trans (Real.sSup_le ?_ (nearbyCriticalLayerNorm_nonneg T 𝔟)) ha
    rintro _ ⟨c, rfl⟩
    refine le_trans ?_ (nearbyCritical_layer_sample T 𝔟 c)
    change c.ac * ‖z • 𝔟 c‖ ≤ _
    rw [norm_smul, norm_smul, Complex.norm_real, Real.norm_of_nonneg (LBond.ac_pos c).le]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm_nonneg _) hz') (LBond.ac_pos c).le
  have h1 := hf.eqOn_of_preconnected_of_eventuallyEq hg
    (convex_closedBall (0 : ℂ) 1).isPreconnected (Metric.mem_closedBall_self zero_le_one) he
    (show (1 : ℂ) ∈ Metric.closedBall 0 1 by simp)
  have h0 := he.self_of_nhds
  simp only [one_smul, zero_smul] at h1 h0
  rw [field, h1, h0]
  exact sub_eq_self.2 A.zero

end CoreLean.WilsonLoop.ParameterFamilies
