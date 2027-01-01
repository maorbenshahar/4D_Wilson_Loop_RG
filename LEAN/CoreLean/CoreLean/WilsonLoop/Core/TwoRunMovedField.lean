module

public import CoreLean.WilsonLoop.Core.TwoRunLinearisingNumbers
import CoreLean.WilsonLoop.Core.MovedPlaquetteCurl
import CoreLean.WilsonLoop.Core.ParameterLineariseLocal
import CoreLean.WilsonLoop.Core.ParameterLineariseReal
import CoreLean.WilsonLoop.Core.CurvatureIncrementLocal
import CoreLean.WilsonLoop.Core.TwoRunAveragePlaquettes
import CoreLean.WilsonLoop.Core.TwoRunGradientDataB
import CoreLean.WilsonLoop.Core.TwoRunCubeLipschitz
import CoreLean.WilsonLoop.Core.TwoRunFirstAverageRegion
import CoreLean.WilsonLoop.Core.TwoRunShiftedConditions

/-!
# The moved field of a small real form

For a small form `X` of run B with values in `𝔤` the moved field `Y(X)` of run A (Supplement
`eq:moved-average-field`) is small in `Y(σ)`, with its curl, and so are the plaquettes of `Ũ` and of
`e^{ia₀Y(X)}Ũ`.  For a small form `A'` the field `T^A(A'')` of the shifted argument `A''` is the
moved field of `T^B(A')`.

## Main definitions

* `TwoRunStep.IsSmallMovedField`: the values and the bounds of `Y(X)` and of the plaquettes.

## Main statements

* `TwoRunStep.exists_isSmallMovedField`: these bounds for a small form with values in `𝔤`.
* `TwoRunStep.exists_linearise_and_unshiftA_shiftedArgument_eq`: `T^A(A'') = Y(T^B(A'))` and the
  identity for the linearising maps.

## Implementation notes

The curl of `Y(X)` is bounded from the plaquettes of the two configurations
(`sq_mul_norm_D1_le_of_plaq_expMul`), by `C (α + ‖X‖^B)`.  This is enough for Supplement
`eq:two-run-gradients`, whose right side contains `α`, but it is not the bound `O(‖X‖^B)` of the
source, which follows from `lem:curl-average` and `lem:moved-average`(iii).  That route is local
too: it reads the box of the plaquette, which lies in `Y(σ)`
(`IsParameter.boxR_subset_sitesB_of_plaqIn`).

## References

* Supplement `prop:two-run-gradients`, `lem:moved-average`, `eq:moved-average-field`,
  `lem:moved-curvature`, `lem:two-run-linearising`, `eq:shifted-argument`.
* Core `prop:regular-averages`, `cor:moved-plaquette`.
-/

public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop.TwoRunStep

open Lattices SeqDom SequenceAverages MultiscaleAverages WalkLocal WalkFamilies PairConcrete
  LatticePaths BlockHolonomies RelativeAverage MovedCurvature
open SequenceOperators (bondsOf)

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {ν : TwoRunNumbers}

/-! ### The moved field of a small real form -/

/-- **The moved field is small in `Y(σ)`** (Supplement `prop:two-run-gradients`,
`lem:moved-average`) for a form `X` of run B, with the number `e`: on the bonds of `Y(σ)` the
average `Ũ` has values in `G` and `Y(X)` has values in `𝔤`, and in units of `a_n` the form `Y(X)`,
the plaquettes of `Ũ` and of `e^{ia₀Y(X)}Ũ`, and the curl of `Y(X)` are at most `e`. -/
structure IsSmallMovedField (T : TwoRunStep hG ν) (Yc : Set (Tor (ellT T.A.L T.A.mT)))
    (σ : Finset (Tor (ellT T.A.L T.A.mT))) (X : Form1 N (SequenceAverages.N0 T.shift.fine))
    (e : ℝ) : Prop where
  /-- `Ũ` has values in `G`. -/
  config_mem : ∀ μ, ∀ x ∈ bondsOf (T.sitesA Yc σ) μ, T.quadA.U μ x ∈ G.carrier
  /-- `Y(X)` has values in `𝔤`. -/
  field_mem : ∀ μ, ∀ x ∈ bondsOf (T.sitesA Yc σ) μ, firstMovedField (h := hS T.A) (m := T.A.mT)
    (k := T.A.k) T.quadB.U (a0 T.shift.fine) X μ x ∈ G.lie
  /-- `a_n‖Y(X)‖ ≤ e`. -/
  field_le : ∀ μ, ∀ x ∈ bondsOf (T.sitesA Yc σ) μ, T.spacing * ‖firstMovedField (h := hS T.A)
    (m := T.A.mT) (k := T.A.k) T.quadB.U (a0 T.shift.fine) X μ x‖ ≤ e
  /-- `|Ũ(∂p) - 1| ≤ e (a₀/a_n)²`. -/
  plaq_le : PlaqBoundHS T.quadA.U (T.sitesA Yc σ) (e * (a0 T.A / T.spacing) ^ 2)
  /-- `|(e^{ia₀Y(X)}Ũ)(∂p) - 1| ≤ e (a₀/a_n)²`. -/
  plaq_moved_le : PlaqBoundHS (expMul (aC T.A) (firstMovedField (h := hS T.A) (m := T.A.mT)
    (k := T.A.k) T.quadB.U (a0 T.shift.fine) X) T.quadA.U) (T.sitesA Yc σ)
      (e * (a0 T.A / T.spacing) ^ 2)
  /-- `a_n²‖D Y(X)‖ ≤ e`. -/
  curl_le : ∀ μ μ' x, PlaqIn (T.sitesA Yc σ) μ μ' x → T.spacing ^ 2 * ‖D1 (aC T.A) T.quadA.U
    (firstMovedField (h := hS T.A) (m := T.A.mT) (k := T.A.k) T.quadB.U (a0 T.shift.fine) X)
      μ μ' x‖ ≤ e

variable (hG ν) in
/-- **The plaquettes of the moved average in `Y(σ)`** (Supplement `lem:moved-average`(i),
`lem:moved-curvature`; Core `prop:regular-averages`): for a form `X` with values in `𝔤`,
`α + ‖X‖^B ≤ c`, the plaquettes of `Ũ` and of `e^{ia₀Y(X)}Ũ` in `Y(σ)` are within
`C (α + ‖X‖^B)(a₀/a_n)²` of `1`. -/
private theorem exists_plaqBoundHS_moved (hGc : IsClosed G.mats) :
    ∃ c > 0, ∃ C, 0 ≤ C ∧ ∀ (T : TwoRunStep hG ν) (Yc : Set (Tor (ellT T.A.L T.A.mT)))
      (σ : Finset (Tor (ellT T.A.L T.A.mT))) (s : Tor (ellT T.A.L T.A.mT) → ℂ),
      T.IsParameter Yc σ s → ∀ X : Form1 N (SequenceAverages.N0 T.shift.fine),
      (∀ μ x, X μ x ∈ G.lie) → T.α + T.normB X ≤ c →
        PlaqBoundHS T.quadA.U (T.sitesA Yc σ)
            (C * (T.α + T.normB X) * (a0 T.A / T.spacing) ^ 2) ∧
          PlaqBoundHS (expMul (aC T.A) (firstMovedField (h := hS T.A) (m := T.A.mT) (k := T.A.k)
            T.quadB.U (a0 T.shift.fine) X) T.quadA.U) (T.sitesA Yc σ)
              (C * (T.α + T.normB X) * (a0 T.A / T.spacing) ^ 2) := by
  obtain ⟨c₁, hc₁, H₁⟩ := exists_plaqBoundHS_averageMap hG ν hGc
  obtain ⟨c₂, hc₂, C₂, -, H₂⟩ := exists_movedAverageAt_of_landauValueNorm_le hG ν hGc
  have hI := incrementConstant_pos N
  have hθ := averageThreshold_pos G hGc ν.L
  refine ⟨min (min c₁ (min c₂ (averageThreshold G hGc ν.L))) (min 1 (c₁ / incrementConstant N)),
    by positivity, 2 * (1 + incrementConstant N), by positivity, fun T Yc σ s hs X hX hle ↦ ?_⟩
  obtain ⟨⟨hle₁, hle₂, hle₀⟩, hle₃, hle₄⟩ : (_ ∧ _ ∧ _) ∧ _ ∧ _ := by
    simpa only [le_min_iff] using hle
  rw [le_div_iff₀' hI] at hle₄
  have hα := T.α_nonneg
  have hr := T.normB_nonneg X
  have hmono {M : ℝ} (hM : M ≤ (1 + incrementConstant N) * (T.α + T.normB X)) :
      2 * (M * (a0 T.A / T.spacing) ^ 2) ≤
        2 * (1 + incrementConstant N) * (T.α + T.normB X) * (a0 T.A / T.spacing) ^ 2 := by
    rw [← mul_assoc, mul_assoc 2 (1 + _)]
    gcongr
  refine ⟨(H₁ T Yc σ s hs T.quadB.U T.gauge hα (by linarith)
    (T.curvature.mono (fun _ hx ↦ hs.region_subset hx) le_rfl)).mono subset_rfl
      (hmono (by nlinarith [mul_nonneg hI.le hα, mul_nonneg hI.le hr])), fun μ μ' x hx ↦ ?_⟩
  have hav := H₁ T Yc σ s hs (expMul (aC T.shift.fine) X T.quadB.U)
    (fun κ z ↦ expMul_apply_mem_carrier (a0 T.shift.fine) (hX κ z) (T.gauge κ z))
    (by positivity) hle₄ (hs.plaqBoundHS_expMul hX (by linarith)) μ μ' x hx
  obtain ⟨y, rfl⟩ := Site.cast_surjective (nn_succ_succ (hS T.A) T.A.mT T.A.k 0) x
  have hb (κ z) (hz : RetainedUnit.PlaqBond μ μ' y κ z) : MovedAverageAt (h := hS T.A)
      (m := T.A.mT) (k := T.A.k) G T.quadB.U (a0 T.shift.fine) T.spacing X κ z C₂ C₂ := by
    refine H₂ T (T.hasSmallPlaquettes_of_α_le (by linarith)) X
      ((T.landauValueNorm_le_normB X).trans (by linarith)) κ z
      (hs.boxR_subset_of_mem_bondsOf (hx.mem_bondsOf_of_plaqBond ?_))
    simp only [RetainedUnit.PlaqBond, ← Site.cast_add_unit, Site.cast_inj]
    exact hz
  have h := MovedAverageAt.hs_plaq_expMul_sub_one_eq hb
    ((hb _ _ (RetainedUnit.plaqBond_1 μ μ' y)).real hX).2.1
  have hLa : ((2 * hS T.A + 1 : ℕ) : ℝ) * a0 T.shift.fine = a0 T.A := by
    rw [← L_eq T.A]
    exact IsLocalShift.L_mul_a0_fine
  rw [hLa] at h
  exact (h.trans_le hav).trans (hmono (by nlinarith))

variable (hG ν) in
/-- **The moved field of a small real form** (Supplement `prop:two-run-gradients`): for a form `X`
of run B with values in `𝔤` and `α + ‖X‖^B ≤ c`, the moved field `Y(X)` is small in `Y(σ)` with the
number `C (α + ‖X‖^B)`.  The curl is bounded from the plaquettes of `Ũ` and `e^{ia₀Y(X)}Ũ`; its
bound contains `α`, while the source's route gives `O(‖X‖^B)` for it. -/
theorem exists_isSmallMovedField (hGc : IsClosed G.mats) :
    ∃ c > 0, ∃ C, 0 ≤ C ∧ ∀ (T : TwoRunStep hG ν) (Yc : Set (Tor (ellT T.A.L T.A.mT)))
      (σ : Finset (Tor (ellT T.A.L T.A.mT))) (s : Tor (ellT T.A.L T.A.mT) → ℂ),
      T.IsParameter Yc σ s → ∀ X : Form1 N (SequenceAverages.N0 T.shift.fine),
      (∀ μ x, X μ x ∈ G.lie) → T.α + T.normB X ≤ c →
        T.IsSmallMovedField Yc σ X (C * (T.α + T.normB X)) := by
  obtain ⟨c₁, hc₁, C₁, hC₁, H₁⟩ := exists_plaqBoundHS_moved hG ν hGc
  obtain ⟨c₂, hc₂, C₂, hC₂, H₂⟩ := exists_movedAverageAt_of_landauValueNorm_le hG ν hGc
  obtain ⟨c₃, hc₃, C₃, hC₃, H₃⟩ :=
    exists_firstMovedField_mem_lieC_and_norm_le_of_bondsOf hG ν hGc
  have hθ := averageThreshold_pos G hGc ν.L
  have hN := Real.sqrt_nonneg N
  refine ⟨min (min c₁ c₂) (min (min c₃ (averageThreshold G hGc ν.L)) (1 / (4 * C₃ + 1))),
    by positivity, C₁ + 3 * Real.sqrt N * C₁ + 4 * C₃, by positivity, fun T Yc σ s hs X hX hle ↦ ?_⟩
  obtain ⟨⟨hle₁, hle₂⟩, ⟨hle₃, hle₄⟩, hle₅⟩ : (_ ∧ _) ∧ (_ ∧ _) ∧ _ := by
    simpa only [le_min_iff] using hle
  rw [le_div_iff₀ (by positivity)] at hle₅
  have hα := T.α_nonneg
  have hr := T.normB_nonneg X
  have hu := T.landauValueNorm_le_normB X
  have hP₀ : T.HasSmallPlaquettes hGc := T.hasSmallPlaquettes_of_α_le (by linarith)
  obtain ⟨hP, hW⟩ := H₁ T Yc σ s hs X hX hle₁
  set δ := T.α + T.normB X
  have hδ : 0 ≤ δ := by positivity
  have hU (μ x) (hx : x ∈ bondsOf (T.sitesA Yc σ) μ) : T.quadA.U μ x ∈ G.carrier := by
    obtain ⟨y, rfl⟩ := Site.cast_surjective (nn_succ_succ (hS T.A) T.A.mT T.A.k 0) x
    exact hP₀.quadA_mem_carrier_of_boxR μ y (hs.boxR_subset_of_mem_bondsOf hx)
  have hY (μ x) (hx : x ∈ bondsOf (T.sitesA Yc σ) μ) : T.spacing * ‖firstMovedField
      (h := hS T.A) (m := T.A.mT) (k := T.A.k) T.quadB.U (a0 T.shift.fine) X μ x‖ ≤ C₃ * δ :=
    (H₃ T hP₀ Yc σ s hs X (hu.trans (by linarith)) μ x hx).2.trans
      (mul_le_mul_of_nonneg_left (hu.trans (by simp only [δ]; linarith)) hC₃)
  have h₁ : C₁ * δ ≤ (C₁ + 3 * Real.sqrt N * C₁ + 4 * C₃) * δ :=
    mul_le_mul_of_nonneg_right (by nlinarith [mul_nonneg hN hC₁]) hδ
  refine ⟨hU, fun μ x hx ↦ ?_, fun μ x hx ↦ (hY μ x hx).trans ?_, hP.mono subset_rfl ?_,
    hW.mono subset_rfl ?_, fun μ μ' x hx ↦ ?_⟩
  · obtain ⟨y, rfl⟩ := Site.cast_surjective (nn_succ_succ (hS T.A) T.A.mT T.A.k 0) x
    exact ((H₂ T hP₀ X (hu.trans (by linarith)) μ y
      (hs.boxR_subset_of_mem_bondsOf hx)).real hX).1
  · exact mul_le_mul_of_nonneg_right (by nlinarith [mul_nonneg hN hC₁]) hδ
  · exact mul_le_mul_of_nonneg_right h₁ (sq_nonneg _)
  · exact mul_le_mul_of_nonneg_right h₁ (sq_nonneg _)
  · obtain ⟨b₁, b₂, b₃, b₄⟩ := RetainedSmallField.bondsOf_of_plaqIn hx
    have h₂ : C₃ * δ ≤ 1 / 4 := by nlinarith
    refine (sq_mul_norm_D1_le_of_plaq_expMul (a0_pos T.A) T.a0_le_spacing (by positivity) h₂
      (hU _ _ b₁) (hU _ _ b₂) (hU _ _ b₃) (hU _ _ b₄) (hP μ μ' x hx) (hW μ μ' x hx)
      (hY _ _ b₁) (hY _ _ b₂) (hY _ _ b₃) (hY _ _ b₄)).trans ?_
    have h₃ := mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ C₃ * δ)
    have h₄ := mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ Real.sqrt N * (C₁ * δ))
    nlinarith

/-! ### The shifted argument -/

variable (hG) in
/-- **The identities of the linearising maps of two runs** (Supplement `lem:two-run-linearising`,
`eq:two-run-linearising`): for `α ≤ c` and a form `A'` of run B with values in `𝔤ᶜ` and
`‖A'‖_{∞,(-1)} ≤ c`, `𝖣^A(A'') = 𝖣^B(A') - Q^A r₁(T^B(A'))` and `T^A(A'') = Y(T^B(A'))`, with no
condition on the support of `A'`. -/
theorem exists_linearise_and_unshiftA_shiftedArgument_eq (hGc : IsClosed G.mats)
    (hν : ν.IsLinearising hG) :
    ∃ c > 0, ∀ (T : TwoRunStep hG ν), T.α ≤ c → ∀ (Yc : Set (Tor (ellT T.A.L T.A.mT)))
      (σ : Finset (Tor (ellT T.A.L T.A.mT))) (s : Tor (ellT T.A.L T.A.mT) → ℂ),
      T.IsParameter Yc σ s → ∀ A' : Form1 N (SequenceAverages.N0 T.shift.fine),
      (∀ μ x, A' μ x ∈ G.lieC) → landauValueNorm (S := T.shift.fine) (fun _ ↦ 1) (-1) A' ≤ c →
        T.famA.linearise Yc σ s T.quadA (T.shiftedArgument Yc σ s A') =
            T.shiftedLinearise Yc σ s A' ∧
          T.famA.unshift Yc σ s T.quadA (T.shiftedArgument Yc σ s A') =
            firstMovedField (h := hS T.A) (m := T.A.mT) (k := T.A.k) T.quadB.U (a0 T.shift.fine)
              (T.famB.unshift Yc σ s T.quadB A') := by
  rcases isEmpty_or_nonempty (TwoRunStep hG ν) with h | ⟨⟨T₀⟩⟩
  · exact ⟨1, one_pos, fun T ↦ (h.false T).elim⟩
  have ha₃ := T₀.a₃_pos
  obtain ⟨c₁, hc₁, C₁, hC₁, H₁⟩ := exists_hasShiftedBounds hG hGc hν
  obtain ⟨c, ε, C₂, C₃, C_Q, C_K, hε, hC₂, hC₃, -, -, hrow, hfor⟩ := hν.out
  have hθ := averageThreshold_pos G hGc ν.L
  refine ⟨min (min c₁ 1) (min (ν.a₃ / (C₁ + 1)) (averageThreshold G hGc ν.L)), by positivity,
    fun T hT Yc σ s hs A' hA' hle ↦ ?_⟩
  obtain ⟨-, -, hT₁⟩ : (_ ∧ _) ∧ _ ∧ _ := by simpa only [le_min_iff] using hT
  obtain ⟨⟨hle₁, hle₂⟩, hle₃, -⟩ : (_ ∧ _) ∧ _ ∧ _ := by simpa only [le_min_iff] using hle
  rw [le_div_iff₀ (by positivity)] at hle₃
  have h := H₁ T (T.hasSmallPlaquettes_of_α_le hT₁) Yc σ s hs A' hA' hle₁
  set r := landauValueNorm (S := T.shift.fine) (fun _ ↦ 1) (-1) A'
  have hr : 0 ≤ r := landauValueNorm_nonneg _ (fun _ ↦ zero_le_one) _ _
  obtain ⟨X₀, hX₀, heq, hle₀⟩ := T.exists_mem_lieC_eqOn_bondsOf Yc σ h.argument_mem
    (mul_nonneg hC₁ hr) h.norm_argument_le
  obtain ⟨hb, hlie⟩ := hrow T.famA Yc σ s T.quadA T.numA.L_eq T.termsA.three_le
    (T.numA.ccube_eq ▸ hfor.ccube_mem) hs.isDefinedAtA
  have hrad := hfor.a₃_lt
  have hsmall := hfor.two_mul_a₃_le
  rw [← T.numA.a₃_eq] at hrad hsmall hle₃
  rw [← T.numA.L_eq] at hrad hsmall
  have hlin : T.shiftedLinearise Yc σ s A' =
      T.famA.linearise Yc σ s T.quadA (T.shiftedArgument Yc σ s A') := by
    rw [ParameterFamilies.linearise_congr (Φ' := T.quadA) T.termsA T.twelve_le_L
      ⟨fun _ _ ↦ rfl, fun _ _ _ _ ↦ ⟨rfl, rfl⟩, fun _ _ _ _ _ _ _ ↦ rfl⟩ heq]
    refine ParameterFamilies.eq_linearise_of_row_bounds hε hC₂ hC₃ hfor.one_le_Bs ν.θ_pos.le hb
      (T.tripleA Yc σ s hs ν.β (Or.inl rfl)).bounds (fun A hA hsize ↦ (hlie A hA hsize).1) hrad
      hsmall hX₀ (hle₀.trans (by nlinarith)) h.linearise_mem
      (h.norm_linearise_le.trans (by nlinarith [mul_le_mul_of_nonneg_left hle₂ hr])) ?_
    rw [h.linearise_eq]
    refine ParameterFamilies.remainder_congr T.termsA.three_le T.twelve_le_L (fun _ _ _ ↦ rfl)
      fun μ x hx ↦ ?_
    rw [← h.linearise_eq, ← T.shiftedArgument_sub_H_eq, Pi.sub_apply, Pi.sub_apply, Pi.sub_apply,
      Pi.sub_apply, heq μ x hx]
  refine ⟨hlin.symm, ?_⟩
  rw [ParameterFamilies.unshift, ← hlin]
  exact T.shiftedArgument_sub_H_eq Yc σ s A'

variable (hG) in
/-- **The field `T^A(A'')` is the moved field**: the second identity of
`exists_linearise_and_unshiftA_shiftedArgument_eq`. -/
theorem exists_unshiftA_shiftedArgument_eq (hGc : IsClosed G.mats) (hν : ν.IsLinearising hG) :
    ∃ c > 0, ∀ (T : TwoRunStep hG ν), T.α ≤ c → ∀ (Yc : Set (Tor (ellT T.A.L T.A.mT)))
      (σ : Finset (Tor (ellT T.A.L T.A.mT))) (s : Tor (ellT T.A.L T.A.mT) → ℂ),
      T.IsParameter Yc σ s → ∀ A' : Form1 N (SequenceAverages.N0 T.shift.fine),
      (∀ μ x, A' μ x ∈ G.lieC) → landauValueNorm (S := T.shift.fine) (fun _ ↦ 1) (-1) A' ≤ c →
        T.famA.unshift Yc σ s T.quadA (T.shiftedArgument Yc σ s A') =
          firstMovedField (h := hS T.A) (m := T.A.mT) (k := T.A.k) T.quadB.U (a0 T.shift.fine)
            (T.famB.unshift Yc σ s T.quadB A') := by
  obtain ⟨c, hc, H⟩ := exists_linearise_and_unshiftA_shiftedArgument_eq hG hGc hν
  exact ⟨c, hc, fun T hT Yc σ s hs A' hA' hle ↦ (H T hT Yc σ s hs A' hA' hle).2⟩

end CoreLean.WilsonLoop.TwoRunStep
