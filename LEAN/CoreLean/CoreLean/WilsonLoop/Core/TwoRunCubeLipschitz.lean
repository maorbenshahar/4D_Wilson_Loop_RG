module

public import CoreLean.PhiBox
public import CoreLean.WilsonLoop.Core.TwoRunFieldA
import CoreLean.WilsonLoop.Core.ArtefactIncrementBound
import CoreLean.WilsonLoop.Core.TwoRunShiftedArgument

/-!
# The cube action of run A at two nearby fields

The cube function `Φ^A_□` of run A is compared at two fields which differ by `Δ`, in the norm
`‖·‖_{1,β}`.  In the torus setting all sites of run A have the scale `n`, so each site of the
support of `ζ_□` costs at most `C ‖Δ‖ (a₀/a_n)⁴`, and there are at most `(4L^{m+n})⁴` of them.  The
curvature of `Ũ` is controlled in `Y` only; at a plaquette which is not near `Z(σ)` the difference
of the two fields vanishes.

## Main statements

* `DirectAction.norm_phiBox_sub_le_card_mul`: the Lipschitz bound of `Φ_ζ` in one unit `a`, where
  the difference may vanish at a plaquette in the place of a bound of the configuration.
* `StepCubes.card_cubeZeta_support_le`: the number of the sites of the support of `ζ_□`, for a
  cube of the side `L^m a_n`.
* `TwoRunStep.exists_plaq_quadA_sub_one_le`: in `Y` the values of `Ũ` are isometries, and its
  plaquettes are within `C α (a₀/a_n)²` of `1`.
* `TwoRunStep.exists_norm_phiBox_sub_le`: for a field `A₀` and a form `Δ` supported on the
  bonds of `Z(σ)`, of the size at most `c`, `|Φ^A_□(A₀ + Δ) - Φ^A_□(A₀)| ≤ C M⁴ ‖Δ‖_{1,β}`.

## References

* Supplement `prop:two-run-remainder`(ii), `def:two-run-step`.
* Core, the proof of `lem:remainder-local`; `prop:regular-averages`(i), `def:step-cubes`.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

/-! ### The Lipschitz bound in one unit -/

namespace DirectAction

open MovedPlaquette

variable {N n : ℕ} [NeZero N] [NeZero n]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **The action of a weight is Lipschitz, in one unit `a`** (Core, the proof of
`lem:remainder-local`): let `a‖A₀‖ ≤ ρ/2`, `a²‖D A₀‖ ≤ ρ`, `a‖Δ‖ ≤ d` and `a²‖D Δ‖ ≤ 2d` at all
bonds, and let `ζ` have values in `[0, 1]`.  If at each plaquette of the support of `ζ` either `Δ`
vanishes on its bonds, or the transports have `‖Ad‖ ≤ 2` and the plaquette is within `α (η/a)²` of
`1`, then `|Φ_ζ(A₀ + Δ) - Φ_ζ(A₀)|` is at most the number of sites of the support of `ζ` times
`252 d (√N α + 10ρ)(η/a)⁴`. -/
theorem norm_phiBox_sub_le_card_mul (U : Config N n) (A₀ Δ : Form1 N n) (ζ : Site n → ℝ)
    (hζ : ∀ x, 0 ≤ ζ x ∧ ζ x ≤ 1) {η a ρ α d : ℝ} (hη : 0 < η) (ha : η ≤ a) (hρ : 0 < ρ)
    (hρs : ρ ≤ 1 / 512) (hα : 0 ≤ α) (hαs : Real.sqrt N * α ≤ 1 / 512) (hd : 0 < d)
    (hdρ : 4 * d ≤ ρ) (hA₀ : ∀ μ x, a * ‖A₀ μ x‖ ≤ ρ / 2)
    (hDA₀ : ∀ μ ν x, a ^ 2 * ‖Dcov U A₀ η μ ν x‖ ≤ ρ) (hΔ : ∀ μ x, a * ‖Δ μ x‖ ≤ d)
    (hDΔ : ∀ μ ν x, a ^ 2 * ‖Dcov U Δ η μ ν x‖ ≤ 2 * d)
    (hU : ∀ x, ζ x ≠ 0 → ∀ μ ν : Fin 4, μ < ν →
      (Δ μ x = 0 ∧ Δ ν (x + unit n μ) = 0 ∧ Δ μ (x + unit n ν) = 0 ∧ Δ ν x = 0) ∨
        (∀ Z : Mat, ‖Ad (U μ x) Z‖ ≤ 2 * ‖Z‖) ∧ (∀ Z : Mat, ‖Ad (U ν x) Z‖ ≤ 2 * ‖Z‖) ∧
        hs (((plaq U μ ν x : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Mat) - 1) ≤ α * (η / a) ^ 2) :
    ‖phiBox ζ U η (A₀ + Δ) - phiBox ζ U η A₀‖ ≤
      #{x | ζ x ≠ 0} * (252 * d * (Real.sqrt N * α + 10 * ρ) * (η / a) ^ 4) := by
  refine (phiBox_lipschitz (NeZero.one_le) U A₀ Δ ζ (fun x ↦ (hζ x).1) hη hρ hρs (fun _ ↦ a)
    (fun _ ↦ α) (fun _ ↦ d) fun x hx ↦ ⟨ha, hα, hd, hdρ, hαs, fun μ ν hμν ↦
      (hU x hx μ ν hμν).imp_right fun h ↦ ⟨h.1, h.2.1, h.2.2,
        ⟨hA₀ _ _, hA₀ _ _, hA₀ _ _, hA₀ _ _, hDA₀ _ _ _, hDA₀ _ _ _⟩,
        ⟨hΔ _ _, hΔ _ _, hΔ _ _, hΔ _ _, hDΔ _ _ _, hDΔ _ _ _⟩⟩⟩).trans ?_
  rw [← nsmul_eq_mul, ← sum_const, sum_filter]
  refine sum_le_sum fun x _ ↦ ?_
  have ha₀ : 0 < a := hη.trans_le ha
  split_ifs with hx
  · refine (mul_le_of_le_one_left (by positivity) (hζ x).2).trans_eq ?_
    ring
  · rw [not_not.1 hx, zero_mul]

end DirectAction

/-! ### The support of the weight of a cube -/

namespace StepCubes

open Lattices SeqDom SequenceAverages WalkLocal WalkFamilies

/-- **The support of `ζ_□` has at most `(4L^{m+n})⁴` sites**, for a cube of the side `L^m a_n` (Core
`def:step-cubes`): two of its sites are within `4/3` of the side.  Upstream's
`WalkFamilies.card_stepZeta_support` is the case `m = m_M`, with the number `2` for `4`. -/
theorem card_cubeZeta_support_le (S : SeqDom) (m n : ℕ) {q : ℕ} (k : Fin 4 → Fin q) :
    #{x : Site (SequenceAverages.N0 S) |
      cubeZeta (ellT S.L S.mT) (piSide (S := S) m n) k (S.ef x) ≠ 0} ≤ (4 * S.L ^ (m + n)) ^ 4 := by
  classical
  obtain h | ⟨x₀, hx₀⟩ := Finset.eq_empty_or_nonempty {x : Site (SequenceAverages.N0 S) |
      cubeZeta (ellT S.L S.mT) (piSide (S := S) m n) k (S.ef x) ≠ 0}
  · rw [h, card_empty]
    exact Nat.zero_le _
  have ha := a0_pos S
  have hP : (0 : ℝ) < (S.L : ℝ) ^ (m + n) := pow_pos (by exact_mod_cast S.Lpos) _
  have hs : piSide (S := S) m n = (S.L : ℝ) ^ (m + n) * a0 S := by
    change ((S.L ^ m : ℕ) : ℝ) * ((S.L : ℝ) ^ n * a0 S) = _
    push_cast
    ring
  have hs₀ : 0 < piSide (S := S) m n := hs ▸ mul_pos hP ha
  have hsub : ({x : Site (SequenceAverages.N0 S) |
      cubeZeta (ellT S.L S.mT) (piSide (S := S) m n) k (S.ef x) ≠ 0} : Finset _) ⊆
      Fintype.piFinset fun ν ↦ {t | Blocks.cd (t - x₀ ν) < 2 * S.L ^ (m + n)} := by
    intro x hx
    refine Fintype.mem_piFinset.2 fun ν ↦ mem_filter.2 ⟨mem_univ _, ?_⟩
    have hdist : dist (S.ef x) (S.ef x₀) < 2 * piSide (S := S) m n := by
      refine (dist_pi_lt_iff (by positivity)).2 fun κ ↦ ?_
      have h₁ := cubeZeta_support _ _ hs₀ k _ (mem_filter.1 hx).2 κ
      have h₂ := cubeZeta_support _ _ hs₀ k _ (mem_filter.1 hx₀).2 κ
      rw [← RetainedSmallField.norm_eq_abs_rep, ← dist_eq_norm] at h₁ h₂
      have := dist_triangle_right (S.ef x κ) (S.ef x₀ κ)
        ((piSide (S := S) m n * ((k κ : ℕ) + 1 / 2) : ℝ) : AddCircle (ellT S.L S.mT))
      linarith
    rw [dist_eq_norm, GridMaps.norm_ef_sub, hs, ← mul_assoc] at hdist
    have h := lt_of_mul_lt_mul_right hdist ha.le
    exact (Blocks.cd_le_dinf x x₀ ν).trans_lt (by exact_mod_cast h)
  refine (card_le_card hsub).trans ?_
  rw [Fintype.card_piFinset]
  refine (prod_le_prod fun ν _ ↦ card_cd_lt (x₀ ν) (2 * S.L ^ (m + n))).trans_eq ?_
  rw [prod_const, card_univ, Fintype.card_fin]
  ring

end StepCubes

namespace WilsonLoop.TwoRunStep

open Lattices SeqDom SequenceAverages SequenceIndex MultiscaleAverages WalkBridge WalkLocal
  WalkFamilies LatticePaths BlockHolonomies BlockPaths RegularAverages

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {ν : TwoRunNumbers}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- `a₀ ≤ a_n`. -/
theorem a0_le_spacing (T : TwoRunStep hG ν) : a0 T.A ≤ T.spacing :=
  T.A.sp_zero ▸ T.A.sp_mono (Nat.zero_le T.n)

/-! ### The averaged configuration in `Y` -/

variable (hG ν) in
/-- **The averaged configuration in `Y`** (Supplement `def:two-run-step`(ii); Core
`prop:regular-averages`(i)): if the sites of run B within `4a₀` of `x` lie in `Y`, the value of
`Ũ = M(U^B)` at a bond which begins at `x` lies in `G`, so that its adjoint action is an isometry,
and the plaquettes of `Ũ` at `x` are within `C α (a₀/a_n)²` of `1`. -/
theorem exists_plaq_quadA_sub_one_le (hGc : IsClosed G.mats) :
    ∃ c > 0, ∃ C, 0 ≤ C ∧ ∀ (T : TwoRunStep hG ν), T.α + T.γ ≤ c → ∀ μ μ' x, μ ≠ μ' →
      (∀ z, dist (T.shift.fine.ef z) (T.A.ef x) ≤ 4 * a0 T.A → T.shift.fine.ef z ∈ T.Y) →
      (∀ Z : Mat, ‖Ad (T.quadA.U μ x) Z‖ ≤ ‖Z‖) ∧
      hs (((plaq T.quadA.U μ μ' x : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Mat) - 1) ≤
        C * T.α * (a0 T.A / T.spacing) ^ 2 := by
  have := RetainedUnit.compactSpace_carrier G hGc
  obtain ⟨c, _, hc, -, H⟩ := exists_avgM_plaquette_bounds (h := (ν.L - 1) / 2) hG
  refine ⟨c, hc, 2, zero_le_two, fun T hT μ μ' x hμ hx ↦ ?_⟩
  rw [← show hS T.A = (ν.L - 1) / 2 by rw [hS, T.L_eq]] at H
  obtain ⟨y, rfl⟩ : ∃ y : Site (nn (hS T.A) T.A.mT (T.A.k + 1) 1),
      y.cast (nn_succ_succ (hS T.A) T.A.mT T.A.k 0) = x :=
    (Site.castEquiv (nn_succ_succ (hS T.A) T.A.mT T.A.k 0)).surjective x
  have hL : T.A.L = 2 * hS T.A + 1 := L_eq T.A
  have h12 := T.twelve_le_L
  have hn : 4 * hS T.A + 4 ≤ nn (hS T.A) T.A.mT (T.A.k + 1) 0 :=
    four_mul_add_four_le_nn (by omega) (by have := T.A.one_le_mT; omega) (Nat.succ_pos _)
  set D := T.α * (a0 T.A / T.spacing) ^ 2 with hD
  have hDc : D ≤ c := by
    have h : a0 T.A / T.spacing ≤ 1 := (div_le_one T.spacing_pos).2 T.a0_le_spacing
    have := mul_le_of_le_one_right T.α_nonneg
      (pow_le_one₀ (n := 2) (div_pos (a0_pos T.A) T.spacing_pos).le h)
    linarith [T.γ_nonneg]
  -- the plaquettes of `U^B` in the sets within `2L` steps of the centre of the block
  have hP {R : Set (Site (nn (hS T.A) T.A.mT (T.A.k + 1) 0))} (hR : ∀ z ∈ R, Blocks.dinf z
      (up (hS T.A) T.A.mT (T.A.k + 1) 0 y) ≤ 2 * (2 * hS T.A + 1)) :
      PlaqBoundHS T.quadB.U R (D / ((2 * hS T.A + 1 : ℕ) : ℝ) ^ 2) := by
    refine T.curvature.mono (fun z hz ↦ hx z ?_) (le_of_eq ?_)
    · have h : (Blocks.dinf z (up (hS T.A) T.A.mT (T.A.k + 1) 0 y) : ℝ) ≤ 2 * T.A.L := by
        rw [hL]
        exact_mod_cast hR z hz
      refine (T.shift.dist_fine_ef_ef_cast z y).trans_le ?_
      rw [T.shift.a0_eq_mul_a0_fine]
      nlinarith [a0_pos T.shift.fine, mul_le_mul_of_nonneg_right h (a0_pos T.shift.fine).le,
        mul_nonneg (Nat.cast_nonneg (α := ℝ) T.A.L) (a0_pos T.shift.fine).le]
    · have hL₀ : (T.A.L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 T.A.Lpos.ne'
      rw [hD, ← hL, T.shift.a0_eq_mul_a0_fine, spacing]
      field_simp
  obtain ⟨hmem, hplaq, -⟩ := H (nn_succ (hS T.A) T.A.mT (T.A.k + 1) 0 (Nat.succ_pos _)) (by omega)
    T.quadB.U T.gauge (Mcfg (hS T.A) T.A.mT (T.A.k + 1) (fun _ ↦ True)
      (fun W ↦ LogM (W : Mat)) 0 T.quadB.U) (up (hS T.A) T.A.mT (T.A.k + 1) 0) (fun _ _ ↦ rfl)
    (fun κ z ↦ Mcfg_LogM _ _ _ _ _ _ _) 1 y μ μ' (mul_nonneg T.α_nonneg (sq_nonneg _)) hDc
    (hP fun z hz ↦ dinf_le_of_mem_boxR_of_bounds hz fun κ ↦ by
      simp only [loD, hiD]; split <;> omega)
    fun κ z hz ↦ hP fun w hw ↦ dinf_le_of_plaqBond_boxR (Nat.succ_pos _) hμ hz hw
  rw [show T.quadA.U = (Mcfg (hS T.A) T.A.mT (T.A.k + 1) (fun _ ↦ True)
      (fun W ↦ LogM (W : Mat)) 0 T.quadB.U).cast (nn_succ_succ (hS T.A) T.A.mT T.A.k 0) from rfl,
    Config.cast_apply_cast, plaq_cast, mul_assoc]
  exact ⟨fun Z ↦ (G.opNorm_Ad (hmem μ y (RetainedUnit.plaqBond_1 μ μ' y)) Z).le, hplaq⟩

/-! ### The cube function near a field of run A -/

/-- **The norm `‖·‖_{1,β}` in the torus setting**: it bounds the field in the unit `a_n` and its
covariant differences in the unit `a_n²` at every site, because all sites have the scale `n`. -/
theorem spacing_mul_norm_le_normA (T : TwoRunStep hG ν) (A : Form1 N (SequenceAverages.N0 T.A))
    (μ : Fin 4) (x : Site (SequenceAverages.N0 T.A)) :
    T.spacing * ‖A μ x‖ ≤ T.normA A ∧
      ∀ μ', T.spacing ^ 2 * ‖MovedPlaquette.Dcov T.quadA.U A (a0 T.A) μ' μ x‖ ≤ T.normA A := by
  have hs : vectorBlockSpacing T.A x = T.spacing := by
    rw [vectorBlockSpacing_eq_sp, sc_eq_of_single_layer (T.Ω_eq _ le_rfl) T.Ω_succ_eq, spacing]
  have h := retainedTripleResponseNorm_field_le (S := T.A) T.quadA.U (fun _ ↦ 1)
    (fun _ ↦ one_pos) ν.β A
  rw [← hs]
  exact ⟨(vectorBlockSpacing_mul_norm_le_landauFieldNorm _ _ _ _).trans h,
    fun μ' ↦ (vectorBlockSpacing_sq_mul_norm_Dfw_le_landauFieldNorm _ _ μ' μ x).trans h⟩

/-- **The margin of `Y` around `Z(σ)`** (Core `def:parameter-operators`(i)): the sites of run B
within `4a₀` of a neighbour of a site of `Z(σ)` lie in `Y`. -/
theorem IsParameter.fine_mem_of_dist_zA {T : TwoRunStep hG ν} {Yc : Set (Tor (ellT T.A.L T.A.mT))}
    {σ : Finset (Tor (ellT T.A.L T.A.mT))} {s : Tor (ellT T.A.L T.A.mT) → ℂ}
    (hs : T.IsParameter Yc σ s) {x w : Site (SequenceAverages.N0 T.A)}
    (hw : T.A.ef w ∈ T.zA Yc σ) (hwx : dist (T.A.ef w) (T.A.ef x) ≤ a0 T.A)
    {z : Site (SequenceAverages.N0 T.shift.fine)}
    (hz : dist (T.shift.fine.ef z) (T.A.ef x) ≤ 4 * a0 T.A) : T.shift.fine.ef z ∈ T.Y := by
  have ha := a0_pos T.A
  have han := T.a0_le_spacing
  refine hs.region_subset (hs.fine_mem_region_of_dist
    (mem_enlargement_of_dist ⟨_, hw, by rw [dist_self]; positivity⟩) ?_)
  linarith [dist_triangle_right (T.shift.fine.ef z) (T.A.ef w) (T.A.ef x)]

variable (hG ν) in
/-- **The cube function `Φ^A_□` is Lipschitz in the norm `‖·‖_{1,β}`** (Supplement
`prop:two-run-remainder`(ii); Core, the proof of `lem:remainder-local`): for `α + γ ≤ c`, a field
`A₀` with `‖A₀‖_{1,β} ≤ c` and a form `Δ` which vanishes off the bonds of `Z(σ)`, with
`‖Δ‖_{1,β} ≤ c`, `|Φ^A_□(A₀ + Δ) - Φ^A_□(A₀)| ≤ C M⁴ ‖Δ‖_{1,β}`. -/
theorem exists_norm_phiBox_sub_le (hGc : IsClosed G.mats) :
    ∃ c > 0, ∃ C, 0 ≤ C ∧ ∀ (T : TwoRunStep hG ν), T.α + T.γ ≤ c →
      ∀ (Yc : Set (Tor (ellT T.A.L T.A.mT))) (σ : Finset (Tor (ellT T.A.L T.A.mT)))
        (s : Tor (ellT T.A.L T.A.mT) → ℂ), T.IsParameter Yc σ s →
      ∀ A₀ Δ : Form1 N (SequenceAverages.N0 T.A),
        (∀ μ, ∀ x ∉ SequenceOperators.bondsOf (T.A.ef ⁻¹' T.zA Yc σ) μ, Δ μ x = 0) →
        T.normA A₀ ≤ c → T.normA Δ ≤ c → ∀ {q : ℕ} (k : Fin 4 → Fin q),
        ‖DirectAction.phiBox
            (fun x ↦ StepCubes.cubeZeta (ellT T.A.L T.A.mT) (piSide (S := T.A) T.m T.n) k
              (T.A.ef x)) T.quadA.U (a0 T.A) (A₀ + Δ) -
          DirectAction.phiBox
            (fun x ↦ StepCubes.cubeZeta (ellT T.A.L T.A.mT) (piSide (S := T.A) T.m T.n) k
              (T.A.ef x)) T.quadA.U (a0 T.A) A₀‖ ≤
          C * ((T.A.L : ℝ) ^ T.m) ^ 4 * T.normA Δ := by
  obtain ⟨c₁, hc₁, C₁, hC₁, H⟩ := exists_plaq_quadA_sub_one_le hG ν hGc
  refine ⟨min c₁ (min (1 / 2048) (1 / (512 * (Real.sqrt N * C₁ + 1)))), by positivity,
    252 * 256, by norm_num, ?_⟩
  intro T hT Yc σ s hs A₀ Δ hΔ hA₀ hd q k
  obtain ⟨hT₁, -, hT₃⟩ : _ ∧ _ ∧ _ := by simpa only [le_min_iff] using hT
  obtain ⟨-, hA₀', -⟩ : _ ∧ _ ∧ _ := by simpa only [le_min_iff] using hA₀
  obtain ⟨-, hd', -⟩ : _ ∧ _ ∧ _ := by simpa only [le_min_iff] using hd
  have ha := a0_pos T.A
  have han := T.a0_le_spacing
  have hα := T.α_nonneg
  have hsmall : Real.sqrt N * (C₁ * T.α) ≤ 1 / 512 := by
    have h : T.α ≤ 1 / (512 * (Real.sqrt N * C₁ + 1)) := by linarith [T.γ_nonneg]
    rw [le_div_iff₀ (by positivity)] at h
    linarith
  have hbd (μ x) := T.spacing_mul_norm_le_normA Δ μ x
  have hbA (μ x) := T.spacing_mul_norm_le_normA A₀ μ x
  have hd₀ : 0 ≤ T.normA Δ := (mul_nonneg T.spacing_pos.le (norm_nonneg _)).trans (hbd 0 0).1
  obtain hd₀ | hd₀ := hd₀.eq_or_lt
  · have : Δ = 0 := funext fun μ ↦ funext fun x ↦ norm_le_zero_iff.1
      (nonpos_of_mul_nonpos_right ((hbd μ x).1.trans_eq hd₀.symm) T.spacing_pos)
    rw [this, add_zero, sub_self, norm_zero, ← this]
    positivity
  have key := DirectAction.norm_phiBox_sub_le_card_mul T.quadA.U A₀ Δ
    (fun x ↦ StepCubes.cubeZeta (ellT T.A.L T.A.mT) (piSide (S := T.A) T.m T.n) k (T.A.ef x))
    (fun x ↦ ⟨StepCubes.cubeZeta_nonneg _ _ _ _, StepCubes.cubeZeta_le_one _ _ _ _⟩) ha han
    (ρ := 1 / 512) (by norm_num) le_rfl (mul_nonneg hC₁ hα) hsmall hd₀ (by linarith)
    (fun μ x ↦ (hbA μ x).1.trans (by linarith)) (fun μ μ' x ↦ ((hbA μ' x).2 μ).trans (by linarith))
    (fun μ x ↦ (hbd μ x).1) (fun μ μ' x ↦ ((hbd μ' x).2 μ).trans (by linarith))
    fun x _ μ μ' hμ ↦ ?_
  · refine key.trans ?_
    have hLn : a0 T.A / T.spacing = ((T.A.L : ℝ) ^ T.n)⁻¹ := by
      rw [spacing, show sp T.A.L T.A.k T.n = (T.A.L : ℝ) ^ T.n * a0 T.A from rfl,
        div_mul_cancel_right₀ ha.ne']
    have hL₀ : (0 : ℝ) < T.A.L := by exact_mod_cast T.A.Lpos
    have hcard := StepCubes.card_cubeZeta_support_le T.A T.m T.n k
    calc _ ≤ ((4 * T.A.L ^ (T.m + T.n)) ^ 4 : ℕ) *
          (252 * T.normA Δ * 1 * (a0 T.A / T.spacing) ^ 4) := by
          gcongr
          linarith
      _ = _ := by
          rw [hLn]
          push_cast
          field_simp
          ring
  -- at a plaquette which is not near `Z(σ)` the form `Δ` vanishes
  by_cases hnear : ∃ w, T.A.ef w ∈ T.zA Yc σ ∧ dist (T.A.ef w) (T.A.ef x) ≤ a0 T.A
  · obtain ⟨w, hw, hwx⟩ := hnear
    have hY (z) (hz : dist (T.shift.fine.ef z) (T.A.ef x) ≤ 4 * a0 T.A) :=
      hs.fine_mem_of_dist_zA hw hwx hz
    obtain ⟨h₁, h₂⟩ := H T hT₁ μ μ' x hμ.ne hY
    exact Or.inr ⟨fun Z ↦ (h₁ Z).trans (by linarith [norm_nonneg Z]),
      fun Z ↦ ((H T hT₁ μ' μ x hμ.ne' hY).1 Z).trans (by linarith [norm_nonneg Z]), h₂⟩
  · have hz {w : Site (SequenceAverages.N0 T.A)} (hw : dist (T.A.ef w) (T.A.ef x) ≤ a0 T.A) (κ) :
        Δ κ w = 0 := hΔ κ w fun h ↦ hnear ⟨w, h.1, hw⟩
    have hx : dist (T.A.ef x) (T.A.ef x) ≤ a0 T.A := (dist_self _).trans_le ha.le
    exact Or.inl ⟨hz hx _, hz (dist_ef_add_unit x μ) _, hz (dist_ef_add_unit x μ') _,
      hz hx _⟩

/-- The field `𝓗^A` vanishes off the bonds of `Z(σ)` (Supplement
`prop:two-run-parameter-fields`). -/
theorem fieldA_apply_eq_zero (T : TwoRunStep hG ν) (Yc : Set (Tor (ellT T.A.L T.A.mT)))
    (σ : Finset (Tor (ellT T.A.L T.A.mT))) (s : Tor (ellT T.A.L T.A.mT) → ℂ)
    (𝔟 : LBond T.shift.fine → Mat) {μ : Fin 4} {x : Site (SequenceAverages.N0 T.A)}
    (hx : x ∉ SequenceOperators.bondsOf (T.A.ef ⁻¹' T.zA Yc σ) μ) : T.fieldA Yc σ s 𝔟 μ x = 0 :=
  ((mem_retainedTripleFineSpace_iff _).1
    (T.famA.solution Yc σ s T.quadA (T.shift.rowMap T.E_eq 𝔟)).2).2 μ x hx

end WilsonLoop.TwoRunStep

end CoreLean
