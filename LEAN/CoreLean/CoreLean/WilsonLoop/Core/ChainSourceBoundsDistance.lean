module

public import CoreLean.WilsonLoop.Core.SequenceSiteDistanceLayers
public import CoreLean.WilsonLoop.Core.SequenceSpacingDistance

/-!
# The extra weighted distance across a refined region

In Core `prop:chain-excess` the comparison of units has to leave enough decay for
an envelope in an earlier metric. We compare the two lengths on the **same** path.
Before exiting the region the coarse weight is at most half the fine weight.
The remaining half pays for crossing the layers by `lem:distance`(ii).

The intermediate sequence gives the layers to cross. It need only dominate the
fine sequence, and need not be subordinate to the coarse one outside the region.
-/

@[expose] public section

noncomputable section

namespace CoreLean.WilsonLoop.DomainSeq

open MeasureTheory Set Lattices
open scoped ENNReal

variable {S : Scales} {e f g R F G : ℕ} {he : e ≤ S.mT} {hf : f ≤ S.mT} {hg : g ≤ S.mT}
  [NeZero R] [NeZero F] [NeZero G] {D : DomainSeq S e he R} {B : DomainSeq S f hf F}
  {A : DomainSeq S g hg G} {x y : Site S.size} {m j : ℕ}

local notation "point" => projT (ellT S.L S.mT)

/-- First exit as in `Scales.exists_mem_Δ_of_path`, retaining the interval on
which only the cells of the starting region are visited. -/
private theorem first_exit {U : Finset (Site S.size)} (hx : x ∈ U) (hy : y ∉ U)
    (P : TPath (ellT S.L S.mT) (S.emb x) (S.emb y)) :
    ∃ t ∈ Icc 0 P.T, (∀ u ∈ Ico 0 t, point (P.γ u) ∉ S.toTorus Uᶜ) ∧
      ∃ a ∈ U, ∃ b ∉ U, Blocks.dinf a b ≤ 1 ∧
        point (P.γ t) ∈ Δ S.L S.k S.mT 0 (S.emb b) := by
  have hc : Continuous fun t ↦ point (P.γ t) := continuous_projT.comp P.lip.continuous
  have hcl (V : Finset (Site S.size)) : IsClosed (S.toTorus V) :=
    isClosed_biUnion_finset fun _ _ ↦ Metric.isClosed_closedBall
  obtain ⟨t, ht, hmin⟩ := (isCompact_Icc.inter_right ((hcl Uᶜ).preimage hc)).exists_isLeast
    ⟨P.T, ⟨P.T_nonneg, le_rfl⟩, by
      rw [mem_preimage, P.stop]
      exact Scales.emb_mem_toTorus.2 (Finset.mem_compl.2 hy)⟩
  have hprev : ∀ u ∈ Ico 0 t, point (P.γ u) ∉ S.toTorus Uᶜ := fun u hu h ↦
    hu.2.not_ge (hmin ⟨⟨hu.1, hu.2.le.trans ht.1.2⟩, h⟩)
  have ht₀ : t ≠ 0 := by
    intro h
    have hh : point (P.γ t) ∈ S.toTorus Uᶜ := ht.2
    rw [h, P.start] at hh
    exact Finset.mem_compl.1 (Scales.emb_mem_toTorus.1 hh) hx
  have hsub : Ico 0 t ⊆ (fun u ↦ point (P.γ u)) ⁻¹' S.toTorus U := fun u hu ↦ by
    simpa using Scales.compl_toTorus_subset _ (hprev u hu)
  have h := closure_minimal hsub ((hcl U).preimage hc)
  rw [closure_Ico ht₀.symm] at h
  obtain ⟨a, ha, hat⟩ := Scales.mem_toTorus.1 (h ⟨ht.1.1, le_rfl⟩)
  obtain ⟨b, hb, hbt⟩ := Scales.mem_toTorus.1 ht.2
  refine ⟨t, ht.1, hprev, a, ha, b, Finset.mem_compl.1 hb,
    Scales.dinf_le_of_dist_le hbt ?_, hbt⟩
  have he := eta_pos (k := S.k) S.L_pos
  rw [Δ, mem_cell, sp_eq_natCast_mul_eta, pow_zero, Nat.cast_one, one_mul] at hat
  rw [dist_comm, dist_eq_norm, Nat.cast_one, one_mul]
  linarith

private theorem weight_le_of_subset (h : ∀ i, B.Ω i ⊆ A.Ω i) (z : Tor (ellT S.L S.mT)) :
    A.toSeqDom.toContSeq.D.weight z ≤ B.toSeqDom.toContSeq.D.weight z :=
  WalkLocal.weight_mono A.toSeqDom.toContSeq.D B.toSeqDom.toContSeq.D rfl
    (WalkLocal.scale_mono A.toSeqDom.toContSeq.D B.toSeqDom.toContSeq.D rfl fun i _ hz ↦ by
    rw [A.toSeqDom.D_Ω]
    rw [B.toSeqDom.D_Ω] at hz
    exact Scales.toTorus_mono (h i) hz) z

private theorem half_weight {z : Tor (ellT S.L S.mT)}
    (hz : z ∈ S.toTorus (A.Ω m)) (hz' : z ∉ S.toTorus (D.Ω m)) :
    A.toSeqDom.toContSeq.D.weight z + 1 / 2 * D.toSeqDom.toContSeq.D.weight z ≤
      D.toSeqDom.toContSeq.D.weight z := by
  let a := A.toSeqDom.toContSeq.D.scale z
  let d := D.toSeqDom.toContSeq.D.scale z
  have ha : m ≤ a := by
    by_contra! h
    apply (A.toSeqDom.toContSeq.D.mem_scale z).2
    apply A.toSeqDom.toContSeq.D.Ω_anti (show a + 1 ≤ m from h)
    rwa [A.toSeqDom.D_Ω]
  have hd : d < m := by
    by_contra! h
    apply hz'
    have hz₀ := D.toSeqDom.toContSeq.D.Ω_anti h (D.toSeqDom.toContSeq.D.mem_scale z).1
    rwa [D.toSeqDom.D_Ω] at hz₀
  have h₁ : 2 * sp S.L S.k d ≤ sp S.L S.k a := by
    refine le_trans ?_ (D.toSeqDom.toContSeq.D.a_mono (d + 1) a (hd.trans_le ha))
    rw [D.toSeqDom.D_a]
    unfold sp
    rw [pow_succ', mul_assoc]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast S.one_lt_L)
      (sp_pos S.L_pos _).le
  change (sp S.L S.k a)⁻¹ + 1 / 2 * (sp S.L S.k d)⁻¹ ≤ (sp S.L S.k d)⁻¹
  have := sp_pos (k := S.k) S.L_pos d
  have := sp_pos (k := S.k) S.L_pos a
  field_simp
  linarith

/-- In a region at coarse scale at least `m`, with every exterior neighbour
in the intermediate layer `Ω_m`, the fine distance pays both for the coarse
distance and for half the layer crossings (Core `prop:chain-excess`). -/
theorem siteDist_add_layers_le {U : Finset (Site S.size)}
    (hA : ∀ i, B.Ω i ⊆ A.Ω i) (hD : ∀ i, B.Ω i ⊆ D.Ω i)
    (hU : U ⊆ A.Ω m) (hdis : Disjoint U (D.Ω m))
    (hout : ∀ a ∈ U, ∀ b ∉ U, Blocks.dinf a b ≤ 1 → b ∈ D.Ω m)
    (hx : x ∈ U) (hy : y ∉ U) (hxj : x ∉ D.Ω (j + 1)) (hj : j < m) (hm : m ≤ S.k) :
    A.siteDist x y + 1 / 2 * (((R * S.L ^ e : ℕ) : ℝ) * ((m : ℝ) - j - 1)) ≤
      B.siteDist x y := by
  have hs : (0 : ℝ) ≤ (m : ℝ) - j - 1 := by
    have : (j : ℝ) + 1 ≤ m := by exact_mod_cast hj
    linarith
  have hp := A.siteDist_nonneg x y
  rw [siteDist_eq_toReal_wdist (D := B)]
  refine (ENNReal.ofReal_le_iff_le_toReal (wdist_ne_top _ _ _)).1 (le_iInf fun P ↦ ?_)
  obtain ⟨t, ht, hprev, a, ha, b, hb, hab, hbt⟩ := first_exit hx hy P
  let T := D.toSeqDom.toContSeq
  let W := A.toSeqDom.toContSeq.D
  have h₁ : ENNReal.ofReal (A.siteDist x y) ≤ wlen W P.γ 0 P.T := by
    rw [siteDist_eq_toReal_wdist]
    exact ENNReal.ofReal_toReal_le.trans (iInf_le _ P)
  have h₂ : ENNReal.ofReal (((R * S.L ^ e : ℕ) : ℝ) * ((m : ℝ) - j - 1)) ≤
      ∫⁻ u in Ico 0 t, wIntegrand T.D P.γ u := by
    rw [restrict_Ico_eq_restrict_Icc]
    have hstart : S.emb x ∉ T.D.Ω (j + 1) := by
      rw [D.toSeqDom.D_Ω]
      exact mt Scales.emb_mem_toTorus.1 hxj
    have hstop : point (P.γ t) ∈ T.D.Ω m := by
      rw [D.toSeqDom.D_Ω]
      exact Scales.mem_toTorus.2 ⟨b, hout a ha b hb hab, hbt⟩
    have hl := wlen_ge_layers T.D (R := T.RM) (M := 1) T.sep hj hm hstart hstop
      (P.restr t ht.1)
    rw [mul_one] at hl
    exact hl
  rw [ENNReal.ofReal_add hp (by positivity), ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  refine (add_le_add h₁ (mul_le_mul_right h₂ _)).trans ?_
  let c := ENNReal.ofReal (1 / 2)
  have heq : wlen W P.γ 0 P.T + c * (∫⁻ u in Ico 0 t, wIntegrand T.D P.γ u) =
      ∫⁻ u in Icc 0 P.T, (wIntegrand W P.γ u +
        (Ico 0 t).indicator (fun u ↦ c * wIntegrand T.D P.γ u) u) := by
    rw [lintegral_add_left (measurable_wIntegrand W P.lip.continuous),
      lintegral_indicator measurableSet_Ico, Measure.restrict_restrict_of_subset
        (Ico_subset_Icc_self.trans (Icc_subset_Icc_right ht.2)),
      lintegral_const_mul _ (measurable_wIntegrand T.D P.lip.continuous)]
    rfl
  refine heq.le.trans (lintegral_mono fun u ↦ ?_)
  by_cases hu : u ∈ Ico 0 t
  · rw [indicator_of_mem hu]
    have hz : point (P.γ u) ∈ S.toTorus U := by
      simpa using Scales.compl_toTorus_subset _ (hprev u hu)
    have hw := half_weight (D := D) (A := A) (Scales.toTorus_mono hU hz)
      (fun h ↦ hprev u hu (Scales.toTorus_mono
        (Finset.subset_compl_iff_disjoint_right.mpr hdis.symm) h))
    have h := ENNReal.ofReal_le_ofReal (hw.trans (weight_le_of_subset hD _))
    rw [ENNReal.ofReal_add (zero_le_one.trans (W.one_le_weight (point (P.γ u))))
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (zero_le_one.trans (T.D.one_le_weight (point (P.γ u))))),
      ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)] at h
    unfold wIntegrand
    rw [← mul_assoc, ← add_mul]
    exact mul_le_mul' h le_rfl
  · rw [indicator_of_notMem hu, add_zero]
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal (weight_le_of_subset hA _)) le_rfl

end CoreLean.WilsonLoop.DomainSeq
