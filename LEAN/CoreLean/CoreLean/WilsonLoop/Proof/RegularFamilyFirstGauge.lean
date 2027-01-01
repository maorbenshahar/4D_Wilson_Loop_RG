module

import CoreLean.WilsonLoop.Core.ChangeOfBaseLocalAverages
public import CoreLean.WilsonLoop.Proof.RegularFamilyLocalData

/-!
# The first entry of the pull-back at a real point of a regular family

## Main statements

* `exists_gauge_twoRunAverage_cfg_of_isRegularFamily` gives the gauge and its bound in
  Supplement `lem:regular-real-points`(iii) for the configuration of `eq:pull-back`.
* `exists_gauge_twoRunAverage_cfg_eq_siteFactor_of_isRegularFamily` also identifies the gauge
  on the sites of the domain, so the second entry can use the same factors.

## Implementation notes

Apply `lem:change-of-base`(i) to the data restricted to the neighbourhood of all sites of
the domain. The averages, the moved field and the site factors there read only the original
field and move on that neighbourhood. The uniform norm estimate uses the extended move
of the data. No bound on the original family outside the enlarged domain is needed.

## References

Supplement `def:regular-families`, `eq:regular-conditions`, `lem:regular-real-points`(iii),
`lem:change-of-base`(i), `eq:pull-back`. Core `eq:site-factor`.
-/

@[expose] public section

noncomputable section

open scoped Matrix.Norms.L2Operator

namespace CoreLean.Lattices.SeqDom.IsLocalShift

open SequenceAverages SequenceOperators MultiscaleAverages RetainedSmallField PairConcrete
  WilsonLoop WilsonLoop.ChangeOfBase

variable {N : ℕ} {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

section Local

variable {S : SeqDom} [NeZero (hS S)] [NeZero S.mT] (sh : S.IsLocalShift)
  {β c : ℝ} (D : ChangeOfBase.Data (h := hS S) (m := S.mT) (k := S.k) G β c)

/-- At a site of the change of base, the factor, the average of the moved configuration
and the configuration before gauging agree with those of the original field and forms
(Supplement `lem:change-of-base`(i), `eq:pull-back`). -/
private theorem firstGauge_local_eq (U : Config N (SequenceAverages.N0 sh.fine))
    (Lt : Form1 N (SequenceAverages.N0 sh.fine) →ₗ[ℂ] Form1 N (SequenceAverages.N0 S))
    (F : BaseForms N sh.fine) (hU : EqOnBondsIn D.X D.U U) (hA : EqOnBondsIn D.X D.A F.A)
    {z : Site (nn (hS S) S.mT (S.k + 1) 1)} (hz : z ∈ D.S) :
    D.v z = RelativeAverage.siteFactor U (aC sh.fine • F.A)
      (up (hS S) S.mT (S.k + 1) 0 z) (hS S) ∧
    ∀ μ, D.avgMoved μ z = sh.twoRunAverage (F.cfg U) μ z ∧
      D.V μ z = (sh.pullForms U Lt F).cfg (sh.twoRunAverage U) μ z := by
  have := neZero_hS sh.fine
  have ha : ((ChangeOfBase.grid (hS S) S.mT (S.k + 1)).spacing 0 : ℂ) = aC sh.fine :=
    grid_spacing_zero_seq sh.fine
  obtain ⟨hv, havg⟩ := (D.local_firstAverages_eq U F.A hU hA).2 z (D.mem_nbhd hz)
  rw [ha] at hv
  refine ⟨hv, fun μ ↦ ?_⟩
  obtain ⟨hbase, hmoved, hfield⟩ := havg μ
  rw [ha] at hmoved
  refine ⟨hmoved, ?_⟩
  rw [ChangeOfBase.Data.V, BaseForms.cfg, pullForms_A]
  unfold CoreLean.expMul
  rw [hfield, ha, grid_spacing_zero_seq S]
  exact congrArg (_ * ·) hbase

/-- The norm estimate of Supplement `lem:change-of-base`(i) in the units of
`lem:regular-real-points`(iii), keeping the fine spacing in the numerator. -/
private theorem firstGauge_bound {C₁ α₁ : ℝ} {j : ℕ}
    (hC₁ : 0 ≤ C₁) (hj : D.j = j) (hρ : D.ρ = α₁ / 2) :
    C₁ * (ChangeOfBase.grid (hS S) S.mT (S.k + 1)).spacing 0 * ‖D.A‖ ≤
      C₁ / 2 * (a0 sh.fine / sp S.L S.k j) * α₁ := by
  have := neZero_hS sh.fine
  have ha : (ChangeOfBase.grid (hS S) S.mT (S.k + 1)).spacing 0 = a0 sh.fine :=
    Complex.ofReal_injective (grid_spacing_zero_seq sh.fine)
  have hmove := D.move
  rw [← grid_spacing, hj, grid_spacing_seq, hρ] at hmove
  have hA := (le_div_iff₀' (Lattices.sp_pos S.Lpos j)).2 hmove
  rw [ha]
  refine (mul_le_mul_of_nonneg_left hA (mul_nonneg hC₁ (a0_pos sh.fine).le)).trans_eq ?_
  ring

end Local

variable [NeZero N]

/-- **The gauge of the first entry, with its site formula** (Supplement
`lem:regular-real-points`(iii), `lem:change-of-base`(i), Core `eq:site-factor`). On the sites of
`X` this is the factor of the original field and move of the family, extended by the identity
elsewhere. Only the first entry is asserted, so the relation `C_cb α₁ ≤ αr` of
`eq:regular-conditions` is unnecessary. The axial radius is uniform in the blocking factor. -/
theorem exists_gauge_twoRunAverage_cfg_eq_siteFactor_of_isRegularFamily
    (hGc : IsClosed G.mats) : ∃ r > (0 : ℝ),
    ∀ h : ℕ, 0 < h → ∃ d C₁ : ℝ, 0 < d ∧ 0 ≤ C₁ ∧
    ∀ {hG : G.LieInput} {S : SeqDom} [NeZero (hS S)] [NeZero S.mT]
      (sh : S.IsLocalShift) (QA : PairSetting hG S) (QB : PairSetting hG sh.fine)
      (Lt : Form1 N (SequenceAverages.N0 sh.fine) →ₗ[ℂ] Form1 N (SequenceAverages.N0 S))
      (j : ℕ) (X : Set (Tor (ellT S.L S.mT))) (α₀ α₁ αr c : ℝ)
      (U : Config N (SequenceAverages.N0 sh.fine)) (F : ℂ → BaseForms N sh.fine) (t : ℝ),
      hS S = h → sh.IsRegularFamily QA QB Lt j X α₀ α₁ αr U F →
      1 ≤ j → j ≤ S.k → 0 ≤ α₀ → 0 ≤ α₁ → 0 ≤ αr → 0 < c → c ≤ d →
      12 * Real.pi * Real.sqrt N * αr ≤ c → 24 * Real.sqrt N * S.L * αr ≤ r →
      α₁ ≤ 2 * c → αr ≤ 1 / 2 → t ∈ Set.Icc (-2 : ℝ) 2 →
      ∃ v : Site (SequenceAverages.N0 S) → GLN,
        (∀ y, v y ∈ G.carrier ∧
          ‖(v y : Mat) - 1‖ ≤ C₁ / 2 * (a0 sh.fine / sp S.L S.k j) * α₁) ∧
        (∀ y ∈ fineSet S X, v y = RelativeAverage.siteFactor U (aC sh.fine • (F t).A)
          (up (hS S) S.mT (S.k + 1) 0 (y.cast (nn_succ_succ (hS S) S.mT S.k 0).symm)) (hS S)) ∧
        (∀ y ∉ fineSet S X, v y = 1) ∧
        ∀ μ, ∀ y ∈ bondsOf (fineSet S X) μ,
          sh.twoRunAverage ((F t).cfg U) μ y =
            ((sh.pullForms U Lt (F t)).cfg (sh.twoRunAverage U)).gauge v μ y := by
  classical
  obtain ⟨r, hr, hdata⟩ := exists_changeOfBase_data_of_isRegularFamily hGc
  refine ⟨r, hr, fun h hh ↦ ?_⟩
  have : NeZero h := ⟨hh.ne'⟩
  obtain ⟨d, C₁, hd, hC₁, havg⟩ := ChangeOfBase.exists_average G hGc h
  refine ⟨d, C₁, hd, hC₁, ?_⟩
  intro hG S _ _ sh QA QB Lt j X α₀ α₁ αr c U F t he hF hj hjk h₀ h₁ hr₀ hc hcd
    hg hax hform hhalf ht
  subst h
  -- The current estimate does not enter the first entry.
  have hreg : RegularConditions N S.L r c 0 α₁ αr :=
    ⟨hg, hax, hform, by rwa [zero_mul], hhalf⟩
  let Y := (fineSet S X).toFinset
  have hY : ∀ y ∈ Y, y ∈ fineSet S X := fun _ hy ↦ Set.mem_toFinset.mp hy
  obtain ⟨D, hDj, hDS, hDX, hρ, -, -, -, hU, hA, -⟩ :=
    hdata sh Y t hF hj hjk h₀ h₁ hr₀ hreg ht hY QB.βd (.inl rfl)
  rw [← hDX] at hU hA
  let e := nn_succ_succ (hS S) S.mT S.k 0
  have hsite {y : Site (SequenceAverages.N0 S)} (hy : y ∈ fineSet S X) :
      y.cast e.symm ∈ D.S := by
    rw [hDS]
    exact Finset.mem_image_of_mem _ (Set.mem_toFinset.mpr hy)
  have hloc {z} (hz : z ∈ D.S) := firstGauge_local_eq sh D U Lt (F t) hU hA hz
  have hM := havg hc hcd D
  refine ⟨(fineSet S X).mulIndicator (fun y ↦ D.v (y.cast e.symm)), fun y ↦ ?_,
    fun y hy ↦ ?_, fun y hy ↦ Set.mulIndicator_of_notMem hy _, fun μ y hy ↦ ?_⟩
  · by_cases hy : y ∈ fineSet S X
    · rw [Set.mulIndicator_of_mem hy]
      obtain ⟨hmem, hnorm, -⟩ := hM _ (hsite hy)
      exact ⟨hmem, hnorm.trans (firstGauge_bound sh D hC₁ hDj hρ)⟩
    · rw [Set.mulIndicator_of_notMem hy, Units.val_one, sub_self, norm_zero]
      have := a0_pos sh.fine
      have := Lattices.sp_pos (k := S.k) S.Lpos j
      exact ⟨G.carrier.one_mem, by positivity⟩
  · rw [Set.mulIndicator_of_mem hy]
    exact (hloc (hsite hy)).1
  · obtain ⟨hm, hV⟩ := (hloc (hsite hy.1)).2 μ
    obtain ⟨-, -, hgauge⟩ := (hM _ (hsite hy.1)).2.2 μ
    -- Both endpoints lie in X, so extending the gauge leaves its action here unchanged.
    rw [Config.gauge, Set.mulIndicator_of_mem hy.1, Set.mulIndicator_of_mem hy.2,
      Site.cast_add_unit]
    rw [Config.gauge, hV] at hgauge
    exact hm.symm.trans hgauge

/-- **The configuration at a real point of a regular family** (Supplement
`lem:regular-real-points`(iii), `eq:pull-back`). On bonds in `X`, averaging the moved field gives
the configuration of the pull-back transformed by a gauge bounded by
`(C₁ / 2) (a_{-1} / a_j) α₁`. This first-entry assertion uses only the displayed clauses of
`eq:regular-conditions`, also allowing zero sizes. -/
theorem exists_gauge_twoRunAverage_cfg_of_isRegularFamily
    (hG : G.LieInput) (hGc : IsClosed G.mats) : ∃ r > (0 : ℝ),
    ∀ h : ℕ, 0 < h → ∃ d C₁ : ℝ, 0 < d ∧ 0 ≤ C₁ ∧
    ∀ {S : SeqDom} [NeZero (hS S)] [NeZero S.mT]
      (sh : S.IsLocalShift) (QA : PairSetting hG S) (QB : PairSetting hG sh.fine)
      (Lt : Form1 N (SequenceAverages.N0 sh.fine) →ₗ[ℂ] Form1 N (SequenceAverages.N0 S))
      (j : ℕ) (X : Set (Tor (ellT S.L S.mT))) (α₀ α₁ αr c : ℝ)
      (U : Config N (SequenceAverages.N0 sh.fine)) (F : ℂ → BaseForms N sh.fine) (t : ℝ),
      hS S = h → sh.IsRegularFamily QA QB Lt j X α₀ α₁ αr U F →
      1 ≤ j → j ≤ S.k → 0 ≤ α₀ → 0 ≤ α₁ → 0 ≤ αr → 0 < c → c ≤ d →
      12 * Real.pi * Real.sqrt N * αr ≤ c → 24 * Real.sqrt N * S.L * αr ≤ r →
      α₁ ≤ 2 * c → αr ≤ 1 / 2 → t ∈ Set.Icc (-2 : ℝ) 2 →
      ∃ v : Site (SequenceAverages.N0 S) → GLN,
        (∀ y, v y ∈ G.carrier ∧
          ‖(v y : Mat) - 1‖ ≤ C₁ / 2 * (a0 sh.fine / sp S.L S.k j) * α₁) ∧
        ∀ μ, ∀ y ∈ bondsOf (fineSet S X) μ,
          sh.twoRunAverage ((F t).cfg U) μ y =
            ((sh.pullForms U Lt (F t)).cfg (sh.twoRunAverage U)).gauge v μ y := by
  obtain ⟨r, hr, H⟩ := exists_gauge_twoRunAverage_cfg_eq_siteFactor_of_isRegularFamily hGc
  refine ⟨r, hr, fun h hh ↦ ?_⟩
  obtain ⟨d, C₁, hd, hC₁, H⟩ := H h hh
  refine ⟨d, C₁, hd, hC₁, ?_⟩
  intro S _ _ sh QA QB Lt j X α₀ α₁ αr c U F t he hF hj hjk h₀ h₁ hr₀ hc hcd
    hg hax hform hhalf ht
  obtain ⟨v, hv, -, -, heq⟩ :=
    H sh QA QB Lt j X α₀ α₁ αr c U F t he hF hj hjk h₀ h₁ hr₀ hc hcd hg hax hform hhalf ht
  exact ⟨v, hv, heq⟩

end CoreLean.Lattices.SeqDom.IsLocalShift
