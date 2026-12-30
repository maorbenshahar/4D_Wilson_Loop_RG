module

public import CoreLean.WilsonLoop.Core.PairSpaceNearTrivial
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Calculus.ContDiff.RestrictScalars
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Complex.CauchyEstimates
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Complex.HolomorphicAnalytic
public import CoreLean.WilsonLoop.GaugeGroup.LieSubspace

/-!
# Polarisation of the energy of an affine field

Core `lem:cell-smooth`, "The quadratic part". The real line derivative defining
`cellEnergy` is the diagonal of a complex bilinear form on the span of the real
and imaginary curvatures. Thus four real curvatures suffice in `lem:cell-energy`.
-/

@[expose] public section

open Filter
open scoped Topology Matrix.Norms.L2Operator ComplexStarModule

noncomputable section

namespace CoreLean.WilsonLoop.RegularFamily

open RetainedSmallField

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]
    [ConnectedSpace G.carrier] {C : CubeSystem} {P : PairSpaceParams N C G}
    {P₀ : DerivedConstants P.setting.hG C.L} {j : ℕ} {hj : j ≤ C.k}
    {E : RegularFamily N (C.pi j hj) (C.cells j hj)} {α₀ α₁ E₀ κ : ℝ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

private theorem analyticAt_cellSum_plane
    (hE : E.IsRegular G (fun X ↦ pairSpace P j ((C.pi j hj).unionSites X) α₀ α₁ α₀) E₀ κ)
    (hP₀ : P₀.Good) (hP : P.setting.consts.SameNumbers P₀) (hL : 28 ≤ C.L)
    (hα₀ : 0 < α₀) (hα₁ : 0 < α₁) (β : ℝ) (Q S : Finset (Site C.size))
    (T : (ℂ × ℂ) →ₗ[ℂ] Form1 N C.size) (hT : ∀ w μ x, T w μ x ∈ G.lieC) :
    AnalyticAt ℂ (fun w ↦ E.cellSum (C.spacing 0) P.setting.hG β Q S
      (expMul (C.spacing 0 : ℂ) (T w) 1)) 0 := by
  have ha : AnalyticAt ℂ T 0 := T.toContinuousLinearMap.analyticAt _
  refine Finset.analyticAt_fun_sum _ fun z _ ↦ AnalyticAt.sub
    (Finset.analyticAt_fun_sum _ fun X hX ↦ ?_) (analyticAt_const.mul <|
      Finset.analyticAt_fun_sum _ fun x _ ↦ Finset.analyticAt_fun_sum _ fun μ _ ↦
        Finset.analyticAt_fun_sum _ fun ν _ ↦ ?_)
  · obtain ⟨hX, hz, -⟩ := Finset.mem_filter.1 hX
    have ht : Tendsto T (𝓝 0) (𝓝 0) :=
      T.toContinuousLinearMap.continuous.tendsto' 0 0 (map_zero T)
    have hmem := (ht.eventually (eventually_ofCurrent_expMul_mem_pairSpace hP₀ hP hL hj
      ((C.pi j hj).unionSites X) hα₀ hα₁)).mono fun w hw ↦ hw (hT w)
    obtain ⟨V, hV, hVo, hV0⟩ := eventually_nhds_iff.mp hmem
    refine ((hE.holomorphicNear X hX z hz).holomorphicOn.differentiableOn_comp (U := V)
      (fun w _ ↦ ?_) fun w hw ↦ ⟨hV w hw, PairOn.memComplexified_ofCurrent _ _
        (expMul_mem_complexified P.setting.hG (fun _ _ ↦ G.complexified.one_mem) (hT w))⟩
      ).analyticAt_of_finiteDimensional (hVo.mem_nhds hV0)
    exact (PairOn.analyticAt_toAmbient_ofCurrent _ _ _ (expMul_family_analyticAt _ (fun _ ↦ 1)
      T (fun _ _ ↦ analyticAt_const) fun μ x ↦ by
        let D : (ℂ × ℂ) →ₗ[ℂ] Mat :=
          (LinearMap.proj x).comp ((LinearMap.proj μ).comp T)
        exact D.toContinuousLinearMap.analyticAt w)).differentiableAt.differentiableWithinAt
  · split_ifs
    · exact analyticAt_const.mul <| AnalyticAt.comp
        (g := fun A : Form1 N C.size ↦ actionTerm (expMul (C.spacing 0 : ℂ) A 1) μ ν x)
        (f := T) (analyticAt_actionTerm_expMul _ _ _ _ _ _) ha
    · exact analyticAt_const

/-- Core `lem:cell-smooth`, "The quadratic part". The energy on any complex
plane of curvatures is the diagonal of a complex bilinear form. -/
theorem IsRegular.cellEnergy_bilinear
    (hE : E.IsRegular G (fun X ↦ pairSpace P j ((C.pi j hj).unionSites X) α₀ α₁ α₀) E₀ κ)
    (hP₀ : P₀.Good) (hP : P.setting.consts.SameNumbers P₀) (hL : 28 ≤ C.L)
    (hα₀ : 0 < α₀) (hα₁ : 0 < α₁) (β : ℝ) (Q S : Finset (Site C.size)) (o : Site C.size)
    (W : (ℂ × ℂ) →ₗ[ℂ] (Fin 4 → Fin 4 → Mat)) (hW : ∀ w μ ν, W w μ ν ∈ G.lieC) :
    ∃ H : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ) →L[ℂ] ℂ,
      ∀ v, E.cellEnergy (C.spacing 0) P.setting.hG β Q S o (W v) = H v v := by
  let T := (constCurvatureForm (C.spacing 0) o).comp W
  have hT (w : ℂ × ℂ) (μ : Fin 4) (x : Site C.size) : T w μ x ∈ G.lieC := by
    simp only [T, LinearMap.comp_apply, constCurvatureForm_apply]
    exact (G.lieCSubmodule P.setting.hG).smul_mem _ ((G.lieCSubmodule P.setting.hG).sum_mem
      fun i _ ↦ (G.lieCSubmodule P.setting.hG).smul_mem _ (hW w i μ))
  let f := fun w ↦ E.cellSum (C.spacing 0) P.setting.hG β Q S (expMul (C.spacing 0 : ℂ) (T w) 1)
  have hf : ContDiffAt ℂ 2 f 0 :=
    (analyticAt_cellSum_plane hE hP₀ hP hL hα₀ hα₁ β Q S T hT).contDiffAt
  refine ⟨fderiv ℂ (fderiv ℂ f) 0, fun v ↦ ?_⟩
  have h := (hf.restrict_scalars ℝ).iteratedDeriv_comp_line (k := 2) v le_rfl
  rw [iteratedFDeriv_two_apply, hf.fderiv_fderiv_restrictScalars_apply] at h
  simpa only [zero_add, f, ← Complex.coe_smul, map_smul, T, LinearMap.comp_apply,
    cellEnergy] using h

private theorem norm_diagonal_add_I_smul_le
    (H : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ) →L[ℂ] ℂ) (a b : ℂ × ℂ) :
    ‖H (a + Complex.I • b) (a + Complex.I • b)‖ ≤
      ‖H a a‖ + ‖H b b‖ + ‖H (a + b) (a + b)‖ + ‖H (a - b) (a - b)‖ := by
  have he : H (a + Complex.I • b) (a + Complex.I • b) =
      H a a - H b b + Complex.I * (H (a + b) (a + b) - H (a - b) (a - b)) / 2 := by
    simp [smul_eq_mul]
    linear_combination H b b * Complex.I_mul_I
  rw [he, add_assoc]
  refine (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) ?_)
  rw [norm_div, norm_mul, Complex.norm_I, one_mul, show ‖(2 : ℂ)‖ = 2 by norm_num]
  exact (half_le_self (norm_nonneg _)).trans (norm_sub_le _ _)

/-- Core `lem:cell-smooth`, "The quadratic part". Use the four real curvatures
`A,B,A+B,A-B` for `F=A+iB`. The pointwise bound loses only a factor two, independent
of the torus and the scale. The same counterterm coefficient occurs throughout. -/
theorem IsRegular.exists_norm_cellEnergy_le_sum
    (hE : E.IsRegular G (fun X ↦ pairSpace P j ((C.pi j hj).unionSites X) α₀ α₁ α₀) E₀ κ)
    (hP₀ : P₀.Good) (hP : P.setting.consts.SameNumbers P₀) (hL : 28 ≤ C.L)
    (hα₀ : 0 < α₀) (hα₁ : 0 < α₁) (β : ℝ) (Q S : Finset (Site C.size)) (o : Site C.size)
    {F : Fin 4 → Fin 4 → Mat} (hF : ∀ μ ν, F μ ν ∈ G.lieC)
    (hsk : ∀ μ ν, F ν μ = -F μ ν) {f : ℝ} (hb : ∀ μ ν, ‖F μ ν‖ ≤ f) :
    ∃ W : Fin 4 → Fin 4 → Fin 4 → Mat, (∀ i μ ν, W i μ ν ∈ G.lie) ∧
      (∀ i μ ν, W i ν μ = -W i μ ν) ∧ (∀ i μ ν, ‖W i μ ν‖ ≤ 2 * f) ∧
      ‖E.cellEnergy (C.spacing 0) P.setting.hG β Q S o F‖ ≤
        ∑ i, ‖E.cellEnergy (C.spacing 0) P.setting.hG β Q S o (W i)‖ := by
  let A : Fin 4 → Fin 4 → Mat := fun μ ν ↦ ℜ (F μ ν)
  let B : Fin 4 → Fin 4 → Mat := fun μ ν ↦ ℑ (F μ ν)
  have hA (μ ν) : A μ ν ∈ G.lie := GaugeGroup.realPart_mem_lie (hF μ ν)
  have hB (μ ν) : B μ ν ∈ G.lie := GaugeGroup.imaginaryPart_mem_lie (hF μ ν)
  have ha (μ ν) : A ν μ = -A μ ν := by simp [A, hsk μ ν]
  have hb' (μ ν) : B ν μ = -B μ ν := by simp [B, hsk μ ν]
  have h₁ (μ ν) : ‖A μ ν‖ ≤ f := (realPart.norm_le _).trans (hb μ ν)
  have h₂ (μ ν) : ‖B μ ν‖ ≤ f := (imaginaryPart.norm_le _).trans (hb μ ν)
  refine ⟨![A, B, A + B, A - B], ?_, ?_, ?_, ?_⟩
  · intro i μ ν
    fin_cases i
    · exact hA μ ν
    · exact hB μ ν
    · exact (G.lieSubmodule P.setting.hG).add_mem (hA μ ν) (hB μ ν)
    · exact (G.lieSubmodule P.setting.hG).sub_mem (hA μ ν) (hB μ ν)
  · intro i μ ν
    fin_cases i <;> simp [ha μ ν, hb' μ ν] <;> abel
  · intro i μ ν
    rw [two_mul]
    have hf := (norm_nonneg _).trans (hb μ ν)
    fin_cases i
    · exact (h₁ μ ν).trans (le_add_of_nonneg_right hf)
    · exact (h₂ μ ν).trans (le_add_of_nonneg_right hf)
    · exact (norm_add_le _ _).trans (add_le_add (h₁ μ ν) (h₂ μ ν))
    · exact (norm_sub_le _ _).trans (add_le_add (h₁ μ ν) (h₂ μ ν))
  · let W : (ℂ × ℂ) →ₗ[ℂ] (Fin 4 → Fin 4 → Mat) :=
      (LinearMap.fst ℂ ℂ ℂ).smulRight A + (LinearMap.snd ℂ ℂ ℂ).smulRight B
    have hw (w : ℂ × ℂ) : W w = w.1 • A + w.2 • B := rfl
    have hm (w : ℂ × ℂ) (μ ν) : W w μ ν ∈ G.lieC :=
      (G.lieCSubmodule P.setting.hG).add_mem
        ((G.lieCSubmodule P.setting.hG).smul_mem w.1 (GaugeGroup.lie_subset_lieC (hA μ ν)))
        ((G.lieCSubmodule P.setting.hG).smul_mem w.2 (GaugeGroup.lie_subset_lieC (hB μ ν)))
    obtain ⟨H, hH⟩ := hE.cellEnergy_bilinear hP₀ hP hL hα₀ hα₁ β Q S o W hm
    let a : ℂ × ℂ := (1, 0)
    let b : ℂ × ℂ := (0, 1)
    have hua : W a = A := by simp [hw, a]
    have hub : W b = B := by simp [hw, b]
    have hs : A + Complex.I • B = F := funext fun μ ↦ funext fun ν ↦
      realPart_add_I_smul_imaginaryPart (F μ ν)
    have h := norm_diagonal_add_I_smul_le H a b
    simp only [← hH] at h
    simp only [map_add, map_smul, map_sub, hua, hub, hs] at h
    simpa [Fin.sum_univ_four, add_assoc] using h

end CoreLean.WilsonLoop.RegularFamily
