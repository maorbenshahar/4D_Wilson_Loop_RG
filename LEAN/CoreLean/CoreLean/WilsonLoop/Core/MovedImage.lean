module

public import CoreLean.WilsonLoop.Core.MovedImageCurvature
public import CoreLean.WilsonLoop.Core.TensorDivergenceDomain
import CoreLean.LAStepTop
import CoreLean.WilsonLoop.Core.CurrentRemainderOn
import CoreLean.WilsonLoop.Core.DivergenceFormsAffine
import CoreLean.WilsonLoop.Core.DivergenceFormsCongr
import CoreLean.WilsonLoop.Core.DivergenceFormsOfGrid
import CoreLean.WilsonLoop.Core.RegularAverageSecondValues
import CoreLean.WilsonLoop.Core.SourceMapLocality
import CoreLean.WilsonLoop.Core.TensorPatchGauge

/-!
# The image of a moved pair

Supplement `lem:moved-image`. Compare the pull-back of a real field and its current with
the current of the pulled field. The two errors are the divergence of the curvature
difference and the difference of the transport corrections. Subtraction gives the
comparison for `eq:moved-forms`.
-/

@[expose] public section

noncomputable section

open Set
open scoped Matrix.Norms.L2Operator

namespace CoreLean

open Lattices SeqDom SequenceAverages SequenceOperators MultiscaleAverages RetainedSmallField
  RetainedVariational PairConcrete LatticePaths WilsonLoop Blocks BlockPaths LatticeKappa
  PairTerms RegularAverages RelativeAverage RetainedUnit Transports AxialReference BlockHolonomies

namespace Lattices.SeqDom.IsLocalShift

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {A : SeqDom}

local notation "Fine" => SequenceAverages.N0
local notation "toA" => nn_succ_succ (hS A) A.mT A.k 0

/-- The size in Supplement `lem:moved-image`, retaining the quadratic dependence on the
combined smallness parameter and allowing every exponent between zero and one. -/
def imageSize (A : SeqDom) (j : ℕ) (β C r : ℝ) : ℝ :=
  C / (β * (1 - β)) * r ^ 2 * (a0 A / sp A.L A.k j) ^ (1 - β)

variable {s : A.IsLocalShift} {j : ℕ} {X : Set (Tor (ellT A.L A.mT))}
  {U : Config N (Fine s.fine)}

local notation "grid[" S "]" => ChangeOfBase.grid (hS S) (SeqDom.mT S) (SeqDom.k S)

omit [NeZero N] in
/-- Apply Supplement `lem:tensor-divergence`(iii) with real Lie algebra values to all
the cells of a domain, keeping the boundary values of the last form. -/
private theorem exists_image_forms [NeZero (hS A)] [NeZero A.mT] (hG : G.LieInput)
    (hL : 28 ≤ A.L) (hj₀ : 1 ≤ j) (hj : j ≤ A.k)
    (hd : (grid[A].cells j hj).IsUnion (finFine A X))
    {V : Config N (Fine A)} {g : Form1 N (Fine A)}
    (hV : ∀ b ∈ bondsIn (siteNbhd (finFine A X) 1), V b.1 b.2 ∈ G.carrier)
    {B β : ℝ} (hB : 0 ≤ B) (hβ : β ∈ Ioo (0 : ℝ) 1)
    (hf : ∀ q ∈ (grid[A].cells j hj).inner (finFine A X),
      HasTensorFrame (S := grid[A]) G G.lie j V g
        ((grid[A].cells j hj).tensorPatch (finFine A X) q) 1 B (a0 A / sp A.L A.k j)) :
    ∃ E : BaseForms N A,
      (∀ μ x, x ∈ fineSet A X → g μ x = E.second V μ x ∧ E.p μ x ∈ G.lie ∧
        sp A.L A.k j ^ 3 * ‖E.p μ x‖ ≤
          tensorDivergenceSize grid[A] j β 1 B (a0 A / sp A.L A.k j)) ∧
      DivergenceFormsOn A hG β X V j (tensorDivergenceSize grid[A] j β 1 B
        (a0 A / sp A.L A.k j)) (E.second V) E.K E.ψ E.p := by
  have ht := Lattices.sp_pos (k := A.k) A.Lpos j
  have h₀ := a0_pos A
  have hs : 6 ≤ (grid[A].cells j hj).side := by
    change 6 ≤ (2 * hS A + 1) ^ j
    rw [← L_eq A]
    exact (show 6 ≤ A.L by omega).trans (Nat.le_self_pow (by omega) _)
  obtain ⟨F, hF, hsize, hp, -⟩ := TensorDivergence.exists_forms_of_tensorFrames G
    (G.lieSubmodule hG) (fun _ hW _ ↦ GaugeGroup.Ad_mem_lie hW) grid[A] j hj (finFine A X)
    hd hs V g hV hβ.1 hβ.2 zero_le_one hB
    (by positivity : 0 ≤ a0 A / sp A.L A.k j) _ Finset.Subset.rfl hf
  have hγ : 0 ≤ tensorDivergenceSize grid[A] j β 1 B (a0 A / sp A.L A.k j) := by
    have := LocalLaplacian.CS_pos hβ.1 hβ.2
    rw [tensorDivergenceSize, ChangeOfBase.grid_spacing_seq, ChangeOfBase.grid_spacing_seq,
      A.sp_zero]
    positivity
  have hD := (hF.isFormOf (G := G) fun _ ↦ GaugeGroup.lie_subset_lieC).divergenceFormsOn_of_subset
    hsize hγ hG (X := X) (fun _ hx ↦ mem_finFine.2 hx)
  refine ⟨{ A := 0, K := F.K, ψ := F.ψ, p := F.p }, fun μ x hx ↦ ?_, hD⟩
  have hx' := mem_finFine.2 hx
  have he := hF.eq x hx' μ
  rw [CubeGrid.sum_tensorPartition hd hs (subset_siteNbhd _ 1 hx'), one_smul,
    ChangeOfBase.grid_spacing_zero_seq] at he
  rw [ChangeOfBase.grid_spacing_seq] at hp
  exact ⟨he, hF.p_mem x hx' μ, hp x hx' μ⟩

/-- The correction `p^δ` in Supplement `lem:moved-image`, before applying
`lem:tensor-divergence`(iii). -/
def transportDefect (s : A.IsLocalShift) (hG : G.LieInput) (U : Config N (Fine s.fine))
    (Z : Form1 N (Fine s.fine)) : Form1 N (Fine A) :=
  s.torusLiftT U (transportCorrection (aC s.fine) hG U Z) -
    transportCorrection (aC A) hG (s.twoRunAverage U) (s.realPull hG U Z).A

/-- The decomposition into `D* K^δ + p^δ` in the proof of Supplement `lem:moved-image`. -/
theorem second_realPull (s : A.IsLocalShift) (hG : G.LieInput) (U : Config N (Fine s.fine))
    (Z : Form1 N (Fine s.fine)) :
    (s.realPull hG U Z).second (s.twoRunAverage U) =
      current (aC A) hG ((s.realPull hG U Z).cfg (s.twoRunAverage U)) +
        Ds2 (aC A) (s.twoRunAverage U) ((s.realPull hG U Z).K -
          curv (aC A) hG ((s.realPull hG U Z).cfg (s.twoRunAverage U))) +
        s.transportDefect hG U Z := by
  have hψ : (s.realPull hG U Z).ψ = 0 := map_zero (firstQp U)
  unfold BaseForms.second
  rw [hψ, D0_zero, Ds2_sub]
  funext μ x
  simp only [transportDefect, current, transportCorrection, BaseForms.cfg, realPull, pullForms_A,
    pullForms_p, Pi.sub_apply, Pi.add_apply, Pi.zero_apply, add_zero, realForms]
  abel

/-- The patch gauges and local products for `p^δ` in Supplement `lem:moved-image`.
The grid and the one-site layer are those of `lem:tensor-divergence`(iii). -/
theorem exists_transportDefect_frames (hG : G.LieInput) (hGc : IsClosed G.mats)
    (L : ℕ) (hL : 28 ≤ L) :
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ {A : SeqDom} (s : A.IsLocalShift), A.L = L → 2 ≤ A.mT + A.k →
      ∀ {j : ℕ} {X : Set (Tor (ellT A.L A.mT))} {U : Config N (Fine s.fine)}
        {αr ρ : ℝ}, IsRegularAverageSetting G s j X U αr → 0 ≤ ρ → αr + ρ ≤ c →
      ∀ Z : Form1 N (Fine s.fine),
      (∀ μ, ∀ x ∈ bondsOf (fineSet s.fine (plusDomain A X)) μ, Z μ x ∈ G.lie) →
      sp s.fine.L s.fine.k (j + 1) * sup1On s.fine (plusDomain A X) Z ≤ ρ →
      sp s.fine.L s.fine.k (j + 1) ^ 2 * supGradOn s.fine (plusDomain A X) U Z ≤ ρ →
      ∀ [NeZero (hS A)] [NeZero A.mT],
      ∃ hj : j ≤ A.k,
        (grid[A].cells j hj).IsUnion (finFine A X) ∧
        ∀ q ∈ (grid[A].cells j hj).inner (finFine A X),
          HasTensorFrame (S := grid[A]) G G.lie j
            (s.twoRunAverage U) (s.transportDefect hG U Z)
            ((grid[A].cells j hj).tensorPatch (finFine A X) q)
            1 (C * (αr + ρ) ^ 2) (a0 A / sp A.L A.k j) := by
  -- The transpose reads bonds and plaquettes inside the six-block collar. The
  -- field and gradient bounds must be read on a smaller set so that their cells fit.
  have _ := @exists_tensor_sub_transportCorrection
  have _ := @exists_gauge_tensorPatch
  have _ := @transportCorrection_gauge
  sorry

/-- Absorb the Schauder constant and the mesh error in the bound of
Supplement `lem:moved-image`, uniformly in the exponent. -/
private theorem imageSize_bound [NeZero (hS A)] [NeZero A.mT] {β C D r : ℝ}
    (j : ℕ) (hC : 0 ≤ C) (hD : 0 ≤ D) (hβ : β ∈ Ioo (0 : ℝ) 1) :
    2 * (C * r ^ 2) * (a0 A / sp A.L A.k j) ^ (1 - β) +
      tensorDivergenceSize grid[A] j β 1 (D * r ^ 2) (a0 A / sp A.L A.k j) ≤
    imageSize A j β (2 * C + 2 ^ 24 * (1 + c0 * m1 * 20) * D) r := by
  have h₀ := hβ.1
  have h₁ := sub_pos.2 hβ.2
  have h₂ := c0_pos
  have h₃ : 0 < m1 := by unfold m1; positivity
  have h₄ := LocalLaplacian.CS_pos h₀ hβ.2
  have hx : 0 < a0 A / sp A.L A.k j := div_pos (a0_pos A) (Lattices.sp_pos A.Lpos j)
  set q := a0 A / sp A.L A.k j
  have hd : q ≤ q ^ (1 - β) := by
    rw [← A.a0_div_sp_mul_rpow]
    exact le_mul_of_one_le_right hx.le (Real.one_le_rpow
      (one_le_pow₀ (by exact_mod_cast A.Lpos)) h₀.le)
  have he : β * (1 - β) ≤ 1 := by nlinarith
  have hf : (1 + CS β) ≤ (1 + c0 * m1 * 20) / (β * (1 - β)) := by
    rw [le_div_iff₀ (by positivity), CS, add_mul, one_mul, mul_assoc]
    refine add_le_add he (mul_le_mul_of_nonneg_left ?_ (by positivity))
    field_simp
    linarith
  rw [tensorDivergenceSize, ChangeOfBase.grid_spacing_seq, ChangeOfBase.grid_spacing_seq,
    A.sp_zero, imageSize]
  calc
    _ ≤ 2 * (C / (β * (1 - β)) * r ^ 2) * q ^ (1 - β) +
        2 ^ 22 * ((1 + c0 * m1 * 20) / (β * (1 - β))) * (1 + 1) * (D * r ^ 2) *
          (q ^ (1 - β) + q ^ (1 - β)) := by
      have := le_div_self hC (by positivity : 0 < β * (1 - β)) he
      gcongr
    _ = _ := by ring

/-- The one-field estimate of Supplement `lem:moved-image`, quadratic in `αr + ρ` and
valid for each `0 < β < 1`. The equation and the bound on `p` include boundary bonds. -/
theorem exists_pullForms_second_sub_current (hG : G.LieInput) (hGc : IsClosed G.mats)
    (L : ℕ) (hL : 28 ≤ L) :
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ {A : SeqDom} (s : A.IsLocalShift), A.L = L → 2 ≤ A.mT + A.k →
      ∀ {j : ℕ} {X : Set (Tor (ellT A.L A.mT))} {U : Config N (Fine s.fine)}
        {αr ρ : ℝ}, IsRegularAverageSetting G s j X U αr → 0 ≤ ρ → αr + ρ ≤ c →
      ∀ Z : Form1 N (Fine s.fine),
      (∀ μ, ∀ x ∈ bondsOf (fineSet s.fine (plusDomain A X)) μ, Z μ x ∈ G.lie) →
      sp s.fine.L s.fine.k (j + 1) * sup1On s.fine (plusDomain A X) Z ≤ ρ →
      sp s.fine.L s.fine.k (j + 1) ^ 2 * supGradOn s.fine (plusDomain A X) U Z ≤ ρ →
      ∀ {β : ℝ}, β ∈ Ioo (0 : ℝ) 1 →
      (∃ E : BaseForms N A,
        (∀ μ x, x ∈ fineSet A X →
          (s.realPull hG U Z).second (s.twoRunAverage U) μ x =
            current (aC A) hG ((s.realPull hG U Z).cfg (s.twoRunAverage U)) μ x +
              E.second (s.twoRunAverage U) μ x ∧
          E.p μ x ∈ G.lie ∧ sp A.L A.k j ^ 3 * ‖E.p μ x‖ ≤ imageSize A j β C (αr + ρ)) ∧
        DivergenceFormsOn A hG β X (s.twoRunAverage U) j (imageSize A j β C (αr + ρ))
          (E.second (s.twoRunAverage U)) E.K E.ψ E.p) ∧
      ∀ μ ν x, μ ≠ ν → (∃ x' ∈ fineSet A X, dinf x x' ≤ 1) →
        sp A.L A.k j ^ 2 *
          ‖curv (aC A) hG ((s.realPull hG U Z).cfg (s.twoRunAverage U)) μ ν x‖ ≤
            C * (αr + ρ) := by
  obtain ⟨c, C, hc, hC, H⟩ := exists_realPull_curvature_le hG hGc L hL
  obtain ⟨d, D, hd, hD, T⟩ := exists_transportDefect_frames hG hGc L hL
  obtain ⟨e, he, HV⟩ := IsRegularAverageSetting.exists_twoRunAverage_mem hGc L
  have := c0_pos
  have : 0 < m1 := by unfold m1; positivity
  refine ⟨min c (min d e), 2 * C + 2 ^ 24 * (1 + c0 * m1 * 20) * D,
    by positivity, by positivity, ?_⟩
  rintro A s rfl hmk j X U αr ρ h hρ hr Z hZ h₁ h₂ β hβ
  let := ChangeOfBase.neZero_hS A
  let := ChangeOfBase.neZero_mT A
  have H' := H s rfl hmk h hρ (le_min_iff.1 hr).1 Z hZ h₁ h₂
  obtain ⟨hd', he'⟩ := le_min_iff.1 (le_min_iff.1 hr).2
  obtain ⟨hj, hu, hf⟩ := T s rfl hmk h hρ hd' Z hZ h₁ h₂
  have hV (b) (hb : b ∈ bondsIn (siteNbhd (finFine A X) 1)) :
      s.twoRunAverage U b.1 b.2 ∈ G.carrier := by
    obtain ⟨μ, x⟩ := b
    obtain ⟨y, rfl⟩ := Site.cast_surjective (nn_succ_succ (hS A) A.mT A.k 0) x
    obtain ⟨z, hz, hdist⟩ := mem_siteNbhd.1 (mem_bondsIn.1 hb).1
    exact HV rfl h ((le_add_of_nonneg_right hρ).trans he') y
      (mem_plusCollar_near (s := s) (y := y) ⟨z, mem_finFine.1 hz, hdist⟩) μ
  obtain ⟨F, hF, hsize⟩ := exists_image_forms hG hL h.one_le hj hu hV
    (by positivity : 0 ≤ D * (αr + ρ) ^ 2) hβ hf
  let V := s.twoRunAverage U
  let K := (s.realPull hG U Z).K - curv (aC A) hG ((s.realPull hG U Z).cfg V)
  have hK := divergence_curvature_error (X := X) (K := K) (V := V) hG hj
    (fun b hb ↦ hV b (bondsIn_mono (subset_siteNbhd _ 1) hb))
    (by positivity : 0 ≤ C * (αr + ρ) ^ 2) hβ.1.le
    (fun μ ν x hx ↦ (G.lieCSubmodule hG).sub_mem
      (h.firstQ2_mem_lieC hG (K := (s.realForms hG U Z).K)
        (fun _ _ ↦ (G.lieCSubmodule hG).smul_mem _ (proj_mem hG _)) hx)
      ((G.lieCSubmodule hG).smul_mem _ (proj_mem hG _)))
    (fun μ ν x hx ↦ by
      have e := h.firstQ2_swap (K := (s.realForms hG U Z).K) (μ := μ) (ν := ν)
        (fun z _ ↦ congrFun (curv_antisymm _ hG _ μ ν) z) hx
      let W := (s.realPull hG U Z).cfg V
      change firstQ2 U (s.realForms hG U Z).K ν μ x - curv (aC A) hG W ν μ x =
        -(firstQ2 U (s.realForms hG U Z).K μ ν x - curv (aC A) hG W μ ν x)
      rw [e, curv_antisymm _ hG W μ ν, neg_sub_neg, neg_sub])
    (fun μ ν x hne hx ↦ (H' μ ν x hne ⟨x, hx, by simp⟩).1)
  have hb := imageSize_bound (A := A) (r := αr + ρ) j hC hD hβ
  have he : Ds2 (aC A) V K + F.second V =
      (BaseForms.second (S := A) { A := 0, K := K + F.K, ψ := F.ψ, p := F.p } V) := by
    have e := map_add (Ds2LinearMap (aC A) V) K F.K
    simp only [Ds2LinearMap_apply] at e
    funext μ x
    simp only [BaseForms.second, e, Pi.add_apply, add_assoc]
  refine ⟨⟨{ A := 0, K := K + F.K, ψ := F.ψ, p := F.p }, fun μ x hx ↦ ?_, ?_⟩, ?_⟩
  · obtain ⟨eq, hm, hp⟩ := hF μ x hx
    refine ⟨?_, hm, hp.trans ((le_add_of_nonneg_left hK.nonneg).trans hb)⟩
    rw [← he, second_realPull, add_assoc]
    simp only [Pi.add_apply, eq]
    rfl
  · have hsum := (hK.add hsize).mono_size hb
    rw [zero_add, zero_add, he] at hsum
    exact hsum
  · intro μ ν x hne hx
    exact (H' μ ν x hne hx).2.trans (mul_le_mul_of_nonneg_right
      (le_add_of_le_of_nonneg (by linarith) (by positivity)) (add_nonneg h.nonneg hρ))

/-- The second increment of `eq:moved-forms` after pull-back is the difference of the
two real pull-backs. Only the equality on bonds of `X⁺` is needed, including for a
first end on the boundary of `X`. -/
private theorem pullForms_second_curvatureMove_sub (hG : G.LieInput) (F : BaseForms N s.fine)
    (B : Form1 N (Fine s.fine))
    (hW : EqOnBondsOf (fineSet s.fine (plusDomain A X)) ((F.curvatureMove hG U B).cfg U)
      (expMul (aC s.fine) B (F.cfg U))) (μ : Fin 4) (x : Site (Fine A)) (hx : x ∈ fineSet A X) :
    (s.pullForms U (s.torusLiftT U) (F.curvatureMove hG U B)).second (s.twoRunAverage U) μ x -
      (s.pullForms U (s.torusLiftT U) F).second (s.twoRunAverage U) μ x =
    (s.realPull hG U (F.curvatureMove hG U B).A).second (s.twoRunAverage U) μ x -
      (s.realPull hG U F.A).second (s.twoRunAverage U) μ x := by
  let M := F.curvatureMove hG U B
  let R := s.realForms hG U
  have hK (i l z) (hz : PlaqIn (fineSet s.fine (plusDomain A X)) i l z) :
      (M.K - F.K) i l z = ((R M.A).K - (R F.A).K) i l z := by
    rw [BaseForms.curvatureMove_K_sub]
    exact congrArg₂ (· - ·) (curv_congr_in _ hG hW.symm hz) rfl
  have hp (i z) (hz : IsInteriorBond s.fine (fineSet s.fine (plusDomain A X)) i z) :
      (M.p - F.p) i z = ((R M.A).p - (R F.A).p) i z := by
    have he := Ds2_congr_interior (U := U) (U' := U) (fun _ _ _ ↦ rfl)
      (fun κ ν w _ ↦ hK κ ν w) hz
    have hj := congrFun (congrFun (BaseForms.second_curvatureMove hG F U B) i) z
    have hj' : M.second U i z - F.second U i z =
        (R M.A).second U i z - (R F.A).second U i z := by
      rw [hj, second_realForms, second_realForms]
      simp only [Pi.add_apply, Pi.sub_apply, add_sub_cancel_left]
      rw [current_congr_interior hG hW.symm hz]
      rfl
    simp only [Ds2_sub, Pi.sub_apply] at he
    have hψ : M.ψ = F.ψ := rfl
    have hψ' : (R M.A).ψ = (R F.A).ψ := rfl
    simp only [BaseForms.second, hψ, hψ'] at hj'
    simp only [Pi.sub_apply]
    linear_combination (norm := abel) hj' - he
  obtain ⟨y, rfl⟩ := Site.cast_surjective toA x
  have hQ (i l w) (hw : dinf w (y.cast toA) ≤ 1) :
      firstQ2 U (M.K - F.K) i l w = firstQ2 U ((R M.A).K - (R F.A).K) i l w := by
    obtain ⟨v, rfl⟩ := Site.cast_surjective toA w
    exact firstQ2_apply_congr (y := v) U fun d hd ↦ hK _ _ _
      (plaqIn_mono s.fine plusCollar_subset
        (plaqIn_plusCollar_of_offset (y := v) ⟨_, hx, hw⟩ hd i l))
  unfold realPull
  have e (P Q : BaseForms N s.fine) := congrFun (congrFun
    (pullForms_second_sub (s := s) U (s.torusLiftT U) P Q (s.twoRunAverage U)) μ) (y.cast toA)
  simp only [Pi.sub_apply] at e
  rw [e, e]
  simp only [Pi.add_apply, torusLiftT_apply_cast]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
  · refine Finset.sum_congr rfl fun ν _ ↦ ?_
    split_ifs
    · unfold Dbw
      dsimp [M, R] at hQ
      rw [hQ ν μ _ (dinf_sub_unit _ ν), hQ ν μ _ (by simp)]
    · rfl
  · rw [BaseForms.curvatureMove_ψ_sub]
    simp only [realForms, sub_zero]
  · exact straightLiftT_congr_form (h := hS A) (m := A.mT) (k := A.k + 1)
      (Nat.succ_pos _) U y (fun i z hz ↦ hp i z
        (isInteriorBond_of_dinf_up_add_two_le (mem_coarseSites.2 hx) i
          ((Nat.add_le_add_right hz 2).trans (by omega)))) μ

/-- Supplement `lem:moved-image` for the forms of `lem:moved-families` at one real parameter.
We use just the two field bounds of each endpoint and the size of the move on `X⁺`.
The increment of currents is the one in `BaseForms.second_curvatureMove` for any coarse move
taking the first pulled configuration to the second. -/
theorem exists_pullForms_second_movedPair_sub (hG : G.LieInput) (hGc : IsClosed G.mats)
    (L : ℕ) (hL : 28 ≤ L) :
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ {A : SeqDom} (s : A.IsLocalShift), A.L = L → 2 ≤ A.mT + A.k →
      ∀ {j : ℕ} {X : Set (Tor (ellT A.L A.mT))} {U : Config N (Fine s.fine)}
        {αr ρ : ℝ}, IsRegularAverageSetting G s j X U αr → 0 ≤ ρ → αr + ρ ≤ c →
      ∀ (F : BaseForms N s.fine) (B : Form1 N (Fine s.fine)),
      sp s.fine.L s.fine.k (j + 1) * sup1On s.fine (plusDomain A X) B ≤ 1 / 8 →
      (∀ Z ∈ ({F.A, (F.curvatureMove hG U B).A} : Set (Form1 N (Fine s.fine))),
        (∀ μ, ∀ x ∈ bondsOf (fineSet s.fine (plusDomain A X)) μ, Z μ x ∈ G.lie) ∧
        sp s.fine.L s.fine.k (j + 1) * sup1On s.fine (plusDomain A X) Z ≤ ρ ∧
        sp s.fine.L s.fine.k (j + 1) ^ 2 * supGradOn s.fine (plusDomain A X) U Z ≤ ρ) →
      ∀ {β : ℝ}, β ∈ Ioo (0 : ℝ) 1 →
      (∃ E : BaseForms N A,
        (∀ μ x, x ∈ fineSet A X →
          (s.pullForms U (s.torusLiftT U) (F.curvatureMove hG U B)).second (s.twoRunAverage U) μ x =
            (s.pullForms U (s.torusLiftT U) F).second (s.twoRunAverage U) μ x +
            (current (aC A) hG
              ((s.realPull hG U (F.curvatureMove hG U B).A).cfg (s.twoRunAverage U)) μ x -
              current (aC A) hG ((s.realPull hG U F.A).cfg (s.twoRunAverage U)) μ x) +
            E.second (s.twoRunAverage U) μ x ∧
          E.p μ x ∈ G.lie ∧ sp A.L A.k j ^ 3 * ‖E.p μ x‖ ≤ imageSize A j β C (αr + ρ)) ∧
        DivergenceFormsOn A hG β X (s.twoRunAverage U) j (imageSize A j β C (αr + ρ))
          (E.second (s.twoRunAverage U)) E.K E.ψ E.p) ∧
      ∀ Z ∈ ({F.A, (F.curvatureMove hG U B).A} : Set (Form1 N (Fine s.fine))),
      ∀ μ ν x, μ ≠ ν → (∃ x' ∈ fineSet A X, dinf x x' ≤ 1) →
        sp A.L A.k j ^ 2 *
          ‖curv (aC A) hG ((s.realPull hG U Z).cfg (s.twoRunAverage U)) μ ν x‖ ≤
            C * (αr + ρ) := by
  obtain ⟨c, C, hc, hC, H⟩ := exists_pullForms_second_sub_current hG hGc L hL
  refine ⟨min c (1 / 8), C + C, by positivity, by positivity, ?_⟩
  intro A s hL' hmk j X U αr ρ h hρ hr F B hB hZ β hβ
  obtain ⟨hrc, hr₁⟩ := le_min_iff.1 hr
  have H' (Z) (hz : Z ∈ ({F.A, (F.curvatureMove hG U B).A} : Set (Form1 N (Fine s.fine)))) :=
    H s hL' hmk h hρ hrc Z (hZ Z hz).1 (hZ Z hz).2.1 (hZ Z hz).2.2 hβ
  obtain ⟨E, hE, he⟩ := (H' F.A (by simp)).1
  obtain ⟨D, hD, hd⟩ := (H' (F.curvatureMove hG U B).A (by simp)).1
  have hsum : imageSize A j β (C + C) (αr + ρ) =
      imageSize A j β C (αr + ρ) + imageSize A j β C (αr + ρ) := by
    simp only [imageSize, add_div, add_mul]
  rw [hsum]
  refine ⟨⟨D.comb (-1) E, fun μ x hx ↦ ?_, ?_⟩, ?_⟩
  · obtain ⟨h₁, hm, hn⟩ := hE μ x hx
    obtain ⟨h₂, hm', hn'⟩ := hD μ x hx
    have hp := F.pairOn_curvatureMove (U := U) hG hB
      ((hZ F.A (by simp)).2.1.trans (by linarith [h.nonneg]))
    have e := pullForms_second_curvatureMove_sub hG F B
      (fun i z hz ↦ congrArg (fun P ↦ P.1 ⟨(i, z), hz⟩) hp) μ x hx
    rw [h₁, h₂] at e
    rw [BaseForms.second_comb, neg_one_smul]
    simp only [BaseForms.comb, neg_one_smul, ← sub_eq_add_neg]
    refine ⟨?_, (G.lieSubmodule hG).sub_mem hm' hm, ?_⟩
    · rw [sub_eq_iff_eq_add'.mp e]
      abel
    · refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _)
        (pow_nonneg (Lattices.sp_pos A.Lpos j).le 3)).trans ?_
      rw [mul_add]
      exact add_le_add hn' hn
  · simpa only [norm_neg, norm_one, one_mul] using hd.comb (-1) he
  · intro Z hz μ ν x hμν hx
    exact ((H' Z hz).2 μ ν x hμν hx).trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right hC) (add_nonneg h.nonneg hρ))

end Lattices.SeqDom.IsLocalShift

end CoreLean
