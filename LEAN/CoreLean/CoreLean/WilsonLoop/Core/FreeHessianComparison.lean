import CoreLean.WilsonLoop.Core.FreeHessianDisc
import CoreLean.WilsonLoop.Core.LayerRowsTranslation
import CoreLean.WilsonLoop.Core.ReblockInvariance
import Mathlib.Analysis.Complex.Liouville

/-!
# Schwarz's lemma for the free Hessian

## Main statements

* `IsFreeHessianDisc.sub_le` compares the ends of the line, including the
  case in which the sum of the regularity constants vanishes.
* `exists_freeHessianComparison` gives the comparison on the layer of the
  variation with the constant `8 √N B₁ c₁(1/2, δ₁)`.

## Implementation notes

The wide class uses the smaller block size of the Landau theorem. Reblocking
preserves the inverse pairing, so that both ends are evaluated on the original
sequence. Restriction to layer bonds can only decrease the squared norm.

## References

Core, `lem:free-hessian` (the comparison), `eq:free-hessian-smallness`,
`eq:data-expansion`.
-/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SequenceAverages SequenceIndex WalkLocal PairConcrete RetainedVariational
  RelativeAverage GaugeGroup

/-- **Schwarz's lemma on the disc of Core `lem:free-hessian`**. If the scale
`σ` vanishes, the pairing is bounded on the whole plane and hence constant. -/
theorem IsFreeHessianDisc.sub_le {f : ℂ → ℂ} {σ a₂ M : ℝ}
    (h : IsFreeHessianDisc f σ a₂ M) (ha : 0 < a₂) (hσ : 0 ≤ σ) (h₁ : σ ≤ a₂) :
    ‖f 1 - f 0‖ ≤ 2 * M * σ / a₂ := by
  rcases hσ.eq_or_lt with hσ | hσ
  · subst σ
    have hall (z : ℂ) : ‖z‖ * 0 ≤ a₂ := by simpa using ha.le
    have hd : Differentiable ℂ f := fun z ↦ (h.analyticAt z (hall z)).differentiableAt
    have hb : Bornology.IsBounded (Set.range f) := by
      refine (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := M)).subset ?_
      rintro _ ⟨z, rfl⟩
      simpa using h.norm_le z (hall z)
    simp [hd.apply_eq_apply_of_bounded hb 1 0]
  rcases h₁.eq_or_lt with he | he
  · rw [he, mul_div_cancel_right₀ _ ha.ne', two_mul]
    exact (norm_sub_le _ _).trans (add_le_add (h.norm_le 1 (by simpa using h₁))
      (h.norm_le 0 (by simpa using ha.le)))
  have hT : 1 < a₂ / σ := (one_lt_div hσ).mpr he
  have hball (z : ℂ) (hz : z ∈ Metric.ball (0 : ℂ) (a₂ / σ)) : ‖z‖ * σ ≤ a₂ := by
    apply (le_div_iff₀ hσ).mp
    simpa using (Metric.mem_ball.mp hz).le
  exact (ComponentWeight.cauchy_difference hT
    (fun z hz ↦ (h.analyticAt z (hball z hz)).differentiableAt.differentiableWithinAt)
    (fun z hz ↦ h.norm_le z (hball z hz))).trans_eq (by field_simp)

/-- The error allowed in the comparison by the second inequality of
`eq:free-hessian-smallness`. It also puts `1` in the disc, as `K ≥ 1` and `ℓ ≥ 1`
for `K = C_K` (`B₁ ≥ 1`, `c₁ ≥ 1`) and `ℓ = 100 M`. -/
theorem IsFreeHessianDisc.sub_le_of_small {f : ℂ → ℂ} {σ a₂ K d ℓ : ℝ}
    (h : IsFreeHessianDisc f σ a₂ (K * d)) (ha : 0 < a₂) (hσ : 0 ≤ σ)
    (hK : 1 ≤ K) (hd : 0 ≤ d) (hℓ : 1 ≤ ℓ) (hsmall : 16 * K * σ * ℓ ^ 4 ≤ a₂) :
    ‖f 1 - f 0‖ ≤ (8 * ℓ ^ 4)⁻¹ * d := by
  have h₁ : σ ≤ a₂ := by
    refine le_trans ?_ hsmall
    calc σ = 1 * σ * 1 := by ring
      _ ≤ 16 * K * σ * ℓ ^ 4 := by
        gcongr
        · linarith
        · exact one_le_pow₀ hℓ
  refine (h.sub_le ha hσ h₁).trans ?_
  rw [div_le_iff₀ ha, mul_assoc _ d a₂, le_inv_mul_iff₀ (by positivity : 0 < 8 * ℓ ^ 4)]
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left hsmall hd)

variable {N : ℕ} {G : GaugeGroup N} {hG : G.LieInput}
  {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R] (D : DomainSeq S e he R)

/-- The layer rows sample each bond at most once (Core `lem:free-hessian`,
`eq:data-expansion`). The variation need not vanish off the layer. -/
theorem DomainSeq.sum_sq_hs_layerRows_le {j : ℕ} (hj : j ≤ S.k)
    (δ : Fin 4 × Site (S.cellNum j) → LieSpace hG) :
    ∑ c, hs (D.layerRows hG j δ c) ^ 2 ≤ ∑ b, ‖δ b‖ ^ 2 := by
  classical
  rw [← Equiv.sum_comp D.layerBondEquiv, Fintype.sum_sigma,
    Finset.sum_eq_single (⟨j, Nat.lt_succ_of_le hj⟩ : Fin (S.k + 1))]
  · refine Finset.sum_le_sum_of_injOn Subtype.val Subtype.val_injective.injOn
      (fun _ _ ↦ Finset.mem_univ _) (fun b _ ↦ ?_) (fun _ _ _ ↦ sq_nonneg _)
    change hs (D.layerRows hG j δ (D.toLBond hj b.val b.property)) ^ 2 ≤ ‖δ b.val‖ ^ 2
    rw [DomainSeq.layerRows_apply, DomainSeq.lieRows_toLBond, Pi.single_eq_same,
      LieSpace.norm_eq_hs]
  · intro k _ hne
    apply Finset.sum_eq_zero
    intro b _
    have hscale : (D.layerBondEquiv ⟨k, b⟩).scale ≠ j := fun h ↦ hne (Fin.ext h)
    rw [DomainSeq.layerRows_apply_of_scale_ne δ hscale, RegularAverages.hs_zero']
    norm_num
  · simp

/-- A union of cells of side `L^m a₀` is a Dirichlet grid domain for
the smaller block size (Core `def:support`, `thm:landau-operators`). -/
private theorem gridDirichlet_of_cells {m : ℕ} (hm : m ≤ e)
    (ΩD : Set (Tor (ellT S.L S.mT)))
    (hg : ∃ C ⊆ Lat (ellT S.L S.mT) (sp S.L S.k m),
      ΩD = ⋃ c ∈ C, cell (sp S.L S.k m) c) :
    let T := retainedBaseReblock D.toSeqDom m hm (retained_base_cells hm)
    ∀ (hM : 12 ≤ T.L ^ T.mM) (hR : 12 * T.L ≤ T.R),
      WalkBridge.GridDirichlet T hM hR ΩD := by
  intro T hM hR
  have hs : sM T 0 = sp S.L S.k m := by
    change ((S.L ^ m : ℕ) : ℝ) * sp S.L S.k 0 = _
    simp [sp]
  rw [← hs] at hg
  have h := retained_base_grid_dirichlet (S := T) le_rfl (retained_base_cells le_rfl)
    ΩD hg hM (by simpa [retainedBaseReblock] using hR)
  exact h

variable [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- Reblocking leaves the whole line of inverse pairings unchanged
(Core `thm:landau-operators`, `lem:free-hessian`). -/
theorem freeHessianPairing_retainedBaseReblock {T : SeqDom} {m : ℕ}
    (hm : m ≤ T.mM) (hG : G.LieInput) :
    freeHessianPairing (S := retainedBaseReblock T m hm (retained_base_cells hm)) hG =
      freeHessianPairing (S := T) hG := by
  funext ΩD U A J μ z
  unfold freeHessianPairing
  rw [retainedLayerInverseL_retainedBaseReblock, dirichletG1_retainedBaseReblock]
  rfl

/-- **The endpoint estimate in Core `lem:free-hessian`**. The contribution
of the inverse at the perturbed configuration differs from its contribution
at the pure gauge by at most `2 M σ / a₂`. -/
theorem IsFreeHessianDisc.pairing_sub_le {T : SeqDom} {ΩD : Set (Tor (ellT T.L T.mT))}
    {U : Config N (SequenceAverages.N0 T)} {A J : Form1 N (SequenceAverages.N0 T)}
    {μ : LBond T → Mat} {σ a₂ M : ℝ}
    (h : IsFreeHessianDisc (freeHessianPairing hG ΩD U A J μ) σ a₂ M)
    (ha : 0 < a₂) (hσ : 0 ≤ σ) (h₁ : σ ≤ a₂) :
    ‖pairLB T N μ (retainedLayerInverseL hG ΩD (AverageHolo.moveC U (aC T • A))
        (dirichletG1 hG ΩD (AverageHolo.moveC U (aC T • A)) J) μ) -
      pairLB T N μ (retainedLayerInverseL hG ΩD U (dirichletG1 hG ΩD U 0) μ)‖ ≤
      2 * M * σ / a₂ := by
  simpa only [freeHessianPairing, retainedPairDiscField, retainedPairDiscRelative,
    zero_smul, smul_zero, AverageHolo.moveC_zero, one_smul] using h.sub_le ha hσ h₁

/-- **The comparison of Core `lem:free-hessian` on a layer of the support.**
The constants are chosen before the block size, sequence and variation. Use
`IsFreeHessianDisc.pairing_sub_le` with `σ = α + β` to compare the inverse
term of `eq:data-expansion` at `1` and `0`. The field `δ` is measured on all
positive bonds of the lattice of the layer, with no spacing factor. The statement
of `lem:free-hessian` cites `def:norms`(iv), whose sum has the weights `a_n⁴`; its
proof (`|f(z)| ≤ C_K ‖δ‖₂²`, `lem:box-gauges`(iii)) and `prop:free-data` use the
sum without them, and so do we.

Here `m` is the exponent of the smaller block size and `R L^(e-m)` its
separation. In the free sequence `R = 27` and `e = eMc`. The support `Z`
determines the field. The inverse acts on the inner Dirichlet domain
`retainedSupportInner D.toSeqDom m R₁ (S.toTorus Z)`. Its two geometric
hypotheses are `retained_support_inner_wide` and `retained_support_inner_grid`.
The estimate holds for any wide union of the same grid cells. -/
theorem exists_freeHessianComparison [CompactSpace G.carrier]
    {L M₁ R₁ : ℕ} {ϱ ā₀ cPair c₄ cRS cDiv : ℝ} (hL : 28 ≤ L) (hR : 21 * L ≤ R₁)
    (hT : RetainedLandauOperatorsLargeTorusTheorem hG L M₁ R₁ ϱ ā₀ cPair c₄ cRS cDiv) :
    ∃ a₂ δ₁ B₁ : ℝ, 0 < a₂ ∧ 0 < δ₁ ∧ 1 ≤ B₁ ∧
    ∀ (m : ℕ), 2 ≤ m → M₁ ≤ L ^ m →
    ∀ (S : Scales), S.L = L → ∀ (e : ℕ) (he : e ≤ S.mT) (R : ℕ) [NeZero R],
    m ≤ e → R₁ ≤ R * L ^ (e - m) → ϱ ≤ ((R * L ^ e : ℕ) : ℝ) →
    10 * L ^ m < L ^ S.mT → summationR1 L (1 / 2) δ₁ ≤ ((R * L ^ e : ℕ) : ℝ) →
    ∀ (D : DomainSeq S e he R) (ΩD : Set (Tor (ellT S.L S.mT))), D.toSeqDom.IsWide ΩD →
    (∃ C ⊆ Lat (ellT S.L S.mT) (sp S.L S.k m), ΩD = ⋃ c ∈ C, cell (sp S.L S.k m) c) →
    ∀ (Z : Finset (Site S.size))
      (Ue : SupportedConfig D.toSeqDom (Site.cast D.size_eq_N0 '' (Z : Set _)) N)
      (α β : ℝ) (w : Site (SequenceAverages.N0 D.toSeqDom) → Matˣ)
      (A : Form1 N (SequenceAverages.N0 D.toSeqDom)),
    IsFreeHessianBase G D.toSeqDom _ Ue α w A →
    SupportedRegularField D.toSeqDom hG _ Ue β → 0 ≤ β →
    ∀ j ≤ S.k, ∀ δ : Fin 4 × Site (S.cellNum j) → LieSpace hG,
    IsFreeHessianDisc
      (freeHessianPairing (S := D.toSeqDom) hG ΩD (oneC.gauge w) A
        (freeHessianCurrent (S := D.toSeqDom) hG Ue)
        ((S.spacing j)⁻¹ • D.layerRows hG j δ))
      (α + β) a₂ (8 * Real.sqrt N * B₁ * summationC1 L (1 / 2) δ₁ * ∑ b, ‖δ b‖ ^ 2) := by
  obtain ⟨a₂, δ₁, B₁, ha, hδ, hB, H⟩ := exists_freeHessianDisc hL hR hT
  refine ⟨a₂, δ₁, B₁, ha, hδ, hB, ?_⟩
  intro m hm hM S hSL e he R _ hme hsep hϱ htor hsum D ΩD hw hg Z Ue α β w A
    hbase hreg hβ j hj δ
  subst L
  let T := retainedBaseReblock D.toSeqDom m hme (retained_base_cells hme)
  have hRM : T.R * T.L ^ T.mM = R * S.L ^ e := by
    change R * S.L ^ (e - m) * S.L ^ m = _
    rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hme]
  have ht : IsFreeHessianBase G T _ Ue α w A :=
    ⟨hbase.gauge_mem, hbase.gauge_one, hbase.real, hbase.supported, hbase.norm_le, hbase.eq_move⟩
  have hb (c) : D.layerRows hG j δ c ∈ G.lieC := by
    rw [DomainSeq.layerRows_apply]
    exact G.lie_subset_lieC (D.lieRows_mem_lie _ c)
  have hscale (c) (hc : D.layerRows hG j δ c ≠ 0) : c.ac = S.spacing j := by
    have hsj : c.scale = j := by
      by_contra hne
      exact hc (DomainSeq.layerRows_apply_of_scale_ne δ hne)
    exact (congrArg (sp S.L S.k) hsj).trans (S.sp_eq_spacing j)
  have h := H T rfl hm hM hsep (by rw [hRM]; exact hϱ) htor
    (by rw [hRM]; exact hsum) ΩD hw
    (gridDirichlet_of_cells D hme ΩD hg) _ Ue α β w A ht hreg hβ _ (S.spacing_pos j)
    (D.layerRows hG j δ) hb hscale
  rw [freeHessianPairing_retainedBaseReblock (T := D.toSeqDom) hme hG] at h
  refine ⟨h.analyticAt, fun z hz ↦ (h.norm_le z hz).trans ?_⟩
  have := summationC1_nonneg S.L (1 / 2) δ₁
  exact mul_le_mul_of_nonneg_left (D.sum_sq_hs_layerRows_le hj δ) (by positivity)

end CoreLean.WilsonLoop
