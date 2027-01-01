module

public import CoreLean.WilsonLoop.Core.GradientProductGauge
public import CoreLean.WilsonLoop.Core.GradientProductTensor
public import CoreLean.WilsonLoop.Core.TensorDivergenceNear
public import CoreLean.WilsonLoop.Core.TwoRunNeighbouringFields
import CoreLean.DA4
import CoreLean.DD1a
import CoreLean.LAGridExtend
import CoreLean.VW3e1
import CoreLean.WilsonLoop.Core.GradientCoefficientDifference
import CoreLean.WilsonLoop.Core.HessCoefficientDifference
import CoreLean.WilsonLoop.Core.MovedAverageCurvature
import CoreLean.WilsonLoop.Core.PairSpaceGauge
import CoreLean.WilsonLoop.Core.SourceMapBounds
import CoreLean.WilsonLoop.Core.SourceMapLocality
import CoreLean.WilsonLoop.Core.TransportCorrectionDifference
import CoreLean.WilsonLoop.Core.TwoLatticeLiftTranspose
import CoreLean.WilsonLoop.Core.TwoRunCubeLipschitz
import CoreLean.WilsonLoop.Core.TwoRunFirstRemainderLocal
import CoreLean.WilsonLoop.Core.TwoRunGradientDataB
import CoreLean.WilsonLoop.Core.TwoRunOperatorDefects
import CoreLean.WilsonLoop.Core.TwoRunResponseSamples

/-!
# The local products in the gradients of two runs

In Supplement `prop:two-run-gradients`, the coefficients have size `r` while the curvatures
have size `α + r`. We keep them separate when applying `lem:two-lattice-products`.

`TwoRunStep.exists_isTensorFormNear_productDefect` gives `eq:tensor-form` in one gauge
for both the first product defect and the difference of the two product defects.
-/

public section
noncomputable section

open scoped Matrix.Norms.L2Operator

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceIndex MultiscaleAverages WalkBridge WalkLocal
  WalkFamilies PairConcrete LatticePaths BlockHolonomies RelativeAverage RegularAverages Blocks

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {ν : TwoRunNumbers}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

namespace ParameterFamilies

variable {T : SeqDom} {m n : ℕ} {κ : ℝ}

/-- The local part `q - h` of the value entry in Supplement `prop:two-run-gradients`. -/
def gradientProducts (E : ParameterFamilies T hG m n κ) (Yc : Set (Tor (ellT T.L T.mT)))
    (σ : Finset (Tor (ellT T.L T.mT))) (s : Tor (ellT T.L T.mT) → ℂ) (Φ : Quad T N)
    (A' : Form1 N (SequenceAverages.N0 T)) : Form1 N (SequenceAverages.N0 T) :=
  bondProduct (gradientCoeff (aC T) Φ.U (E.unshift Yc σ s Φ A'))
      (curv (aC T) hG (E.movedConfig Yc σ s Φ A')) -
    bondProduct (hessCommCoeff Φ.U A') (curv (aC T) hG Φ.U)

end ParameterFamilies

namespace TwoRunStep

/-- `𝓛ᵀq^B - q^A`, the first products alone in Supplement `eq:gradient-products`. -/
def firstProductDefect (T : TwoRunStep hG ν) (Yc : Set (Tor (ellT T.A.L T.A.mT)))
    (σ : Finset (Tor (ellT T.A.L T.A.mT))) (s : Tor (ellT T.A.L T.A.mT) → ℂ)
    (A' : Form1 N (SequenceAverages.N0 T.shift.fine)) : Form1 N (SequenceAverages.N0 T.A) :=
  firstFormLiftT (h := hS T.A) (m := T.A.mT) (k := T.A.k) T.quadB.U
      (bondProduct (gradientCoeff (aC T.shift.fine) T.quadB.U (T.famB.unshift Yc σ s T.quadB A'))
        (curv (aC T.shift.fine) hG (T.famB.movedConfig Yc σ s T.quadB A'))) -
    bondProduct (gradientCoeff (aC T.A) T.quadA.U
        (T.famA.unshift Yc σ s T.quadA (T.shiftedArgument Yc σ s A')))
      (curv (aC T.A) hG (T.famA.movedConfig Yc σ s T.quadA (T.shiftedArgument Yc σ s A')))

/-- The difference of the local products, `g` in Supplement `prop:two-run-gradients`. -/
def productDefect (T : TwoRunStep hG ν) (Yc : Set (Tor (ellT T.A.L T.A.mT)))
    (σ : Finset (Tor (ellT T.A.L T.A.mT))) (s : Tor (ellT T.A.L T.A.mT) → ℂ)
    (A' : Form1 N (SequenceAverages.N0 T.shift.fine)) : Form1 N (SequenceAverages.N0 T.A) :=
  firstFormLiftT (h := hS T.A) (m := T.A.mT) (k := T.A.k) T.quadB.U
      (T.famB.gradientProducts Yc σ s T.quadB A') -
    T.famA.gradientProducts Yc σ s T.quadA (T.shiftedArgument Yc σ s A')

open DirectAction RetainedSmallField LatticeKappa

/-- One of the local products in Supplement `prop:two-run-gradients`. The two fields in
the coefficient have size `M` and discrepancy `M η` in the flat gauge. The curvature data
are controlled separately by `ρ`. The background case takes `X = 0`. -/
private theorem exists_tensor_product (hG : G.LieInput) (ν : TwoRunNumbers)
    (hGc : IsClosed G.mats) :
    ∃ c > 0, ∃ C, 0 ≤ C ∧ ∀ (T : TwoRunStep hG ν)
      {Yc : Set (Tor (ellT T.A.L T.A.mT))} {σ : Finset (Tor (ellT T.A.L T.A.mT))}
      {s : Tor (ellT T.A.L T.A.mT) → ℂ}, T.IsParameter Yc σ s →
      ∀ x₀, (∃ p ∈ T.zB Yc σ, dist (T.A.ef x₀) p ≤ T.spacing) →
      ∀ {δ ρ M η : ℝ} {u}, T.IsFlatGauge x₀ (3 * T.spacing) δ u → δ ≤ c →
      T.α ≤ ρ → ρ ≤ c → 0 ≤ M → M ≤ 1 → a0 T.A / T.spacing ≤ η →
      ∀ (first : Bool) (A W : Form1 N (SequenceAverages.N0 T.A))
        (B X : Form1 N (SequenceAverages.N0 T.shift.fine)),
      (∀ x, dist (T.A.ef x) (T.A.ef x₀) ≤ 2 * T.spacing →
        T.HasNearFields u A B x M (M * η) ∧ ∀ κ, W κ x ∈ G.lie) →
      W = firstMovedField (h := hS T.A) (m := T.A.mT) (k := T.A.k) T.quadB.U
        (aC T.shift.fine) X →
      (∀ κ z, X κ z ∈ G.lie) →
      (∀ κ l z, T.spacing * ‖X κ z‖ +
        T.spacing ^ 2 * ‖Dfw (aC T.shift.fine) T.quadB.U l (X κ) z‖ ≤ ρ) →
      ∃ Y p, T.IsTensorFormNear
        (firstFormLiftT (h := hS T.A) (m := T.A.mT) (k := T.A.k) T.quadB.U
          (bondProduct (localProductCoeff first (a0 T.shift.fine) T.quadB.U B)
            (curv (aC T.shift.fine) hG (expMul (aC T.shift.fine) X T.quadB.U))) -
         bondProduct (localProductCoeff first (a0 T.A) T.quadA.U A)
            (curv (aC T.A) hG (expMul (aC T.A) W T.quadA.U)))
        (u ∘ T.fineBase) Y p x₀ (7 / 4 * T.spacing) 1 (C * M * ρ) η := by
  rcases isEmpty_or_nonempty (TwoRunStep hG ν) with h | ⟨⟨T₀⟩⟩
  · exact ⟨1, one_pos, 0, le_rfl, fun T ↦ (h.false T).elim⟩
  have hh₀ : 1 ≤ (ν.L - 1) / 2 := by have := T₀.twelve_le_L; rw [T₀.L_eq] at this; omega
  obtain ⟨c₁, J, hc₁, hJ, HF⟩ :=
    exists_sq_mul_norm_curv_firstMovedField_sub_Q2step_le hG hGc _ hh₀
  obtain ⟨c₂, K, hc₂, hK, HT⟩ :=
    exists_isNearTranspose_straightLiftT_of_plaqBoundHS ((ν.L - 1) / 2) G hGc
  obtain ⟨c₃, hc₃, HG⟩ := exists_torusLiftT_gauge_of_isFlatGauge hG ν
  let D := 5 * Real.sqrt N + J
  have hD : 0 ≤ D := by unfold D; positivity
  let P := max (13 ^ 4 * (2 * (ν.L : ℝ) + 1)) (28 + K)
  have hP : 0 ≤ P := le_trans (by positivity) (le_max_right _ _)
  refine ⟨min (min c₁ c₂) (min c₃ 1), by positivity, 24 * P * (6 * D), by positivity, ?_⟩
  intro T Yc σ s hpar x₀ hx₀ δ ρ M η u hf hδ hαρ hc hM hM₁ hη first A W B X H hW hX hgrad
  obtain ⟨p₀, hp, hd⟩ := hx₀
  have ht := T.spacing_pos
  have ha := a0_pos T.A
  have hb := a0_pos T.shift.fine
  have hρ := T.α_nonneg.trans hαρ
  have hq := (div_pos ha ht).le
  have h13 := T.thirteen_mul_a0_le_spacing
  obtain ⟨⟨hr₁, hr₂⟩, -, hr⟩ := by simpa only [le_min_iff] using hc
  obtain ⟨-, hg, hδ₁⟩ := by simpa only [le_min_iff] using hδ
  have hh : 1 ≤ hS T.A := by simpa only [hS, T.L_eq] using hh₀
  have hL : 2 * hS T.A + 1 = T.A.L := (L_eq T.A).symm
  have hab : ((2 * hS T.A + 1 : ℕ) : ℝ) * a0 T.shift.fine = a0 T.A := by
    rw [hL, T.shift.a0_eq_mul_a0_fine]
  rw [← show hS T.A = (ν.L - 1) / 2 by rw [hS, T.L_eq]] at HF HT
  let e := nn_succ_succ (hS T.A) T.A.mT T.A.k 0
  let S := {y | dist (T.A.ef (Site.cast e y)) (T.A.ef x₀) ≤ 7 / 4 * T.spacing}
  let v := u ∘ T.fineBase
  -- Leave two coarse steps for the coefficients and eight for the fine sites.
  have nearA {y} (hy : y ∈ S) {x} (hx : dinf x (Site.cast e y) ≤ 2) :
      dist (T.A.ef x) (T.A.ef x₀) ≤ 2 * T.spacing := by
    refine (dist_triangle _ (T.A.ef (Site.cast e y)) _).trans ?_
    rw [dist_ef_eq]
    have h : (dinf x (Site.cast e y) : ℝ) ≤ 2 := by exact_mod_cast hx
    change dist _ _ ≤ 7 / 4 * T.spacing at hy
    linarith only [mul_le_mul_of_nonneg_right h ha.le, h13, ht, hy]
  have nearB {y} {z} (hz : dinf z (up (hS T.A) T.A.mT (T.A.k + 1) 0 y) ≤
      8 * (2 * hS T.A + 1)) :
      dist (T.shift.fine.ef z) (T.A.ef (Site.cast e y)) ≤ 8 * a0 T.A := by
    refine (T.shift.dist_fine_ef_ef_cast z y).trans_le ?_
    rw [← hab, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hz) hb.le
  have near {z} (hz : z ∈ liftWindow (h := hS T.A) (m := T.A.mT) (k := T.A.k) S) :
      dist (T.shift.fine.ef z) (T.A.ef x₀) ≤ 3 * T.spacing := by
    obtain ⟨y, hy, hz⟩ := hz
    refine (dist_triangle _ (T.A.ef (Site.cast e y)) _).trans ?_
    linarith only [h13, ht, nearB (hz.trans (by omega)), nearA hy (x := Site.cast e y) (by simp)]
  have hplaq (μ κ z) (hz : z ∈ liftWindow (h := hS T.A) (m := T.A.mT) (k := T.A.k) S) :
      hs ((plaq T.quadB.U μ κ z : Mat) - 1) ≤
        ρ * (a0 T.shift.fine / T.spacing) ^ 2 := by
    have hm {w} (hw : dinf w z ≤ 2) : T.shift.fine.ef w ∈ T.Y := by
      refine hpar.fine_mem_of_dist_zB hp ((dist_triangle _ (T.shift.fine.ef z) _).trans ?_)
      have eq := dist_ef_eq (S := T.shift.fine) w z
      have hw' : (dinf w z : ℝ) ≤ 2 := by exact_mod_cast hw
      refine (add_le_add (eq.trans_le (mul_le_mul_of_nonneg_right hw' hb.le))
        ((dist_triangle _ _ _).trans (add_le_add (near hz) hd))).trans ?_
      linarith only [T.a0_fine_le_spacing, ht]
    exact (T.curvature μ κ z ⟨hm (by simp), hm ((dinf_add_unit ..).trans (by decide)),
      hm ((dinf_add_unit ..).trans (by decide)), hm (dinf_add_succ (dinf_add_unit ..))⟩).trans
      (mul_le_mul_of_nonneg_right hαρ (sq_nonneg _))
  have hV : IsGField G (T.quadB.U.gauge u) := fun κ z ↦
    G.carrier.mul_mem (G.carrier.mul_mem (hf.mem _) (T.gauge _ _)) (G.carrier.inv_mem (hf.mem _))
  have hlink {z} (hz : dist (T.shift.fine.ef z) (T.A.ef x₀) ≤ 3 * T.spacing) (κ) :
      ‖(T.quadB.U.gauge u κ z : Mat) - 1‖ ≤
        a0 T.A / T.spacing / ((2 * hS T.A + 1 : ℕ) : ℝ) := by
    refine (hf.fine κ z hz).trans ((mul_le_of_le_one_left (by positivity) hδ₁).trans_eq ?_)
    rw [← hab]
    field_simp
  have htrans := HT (m := T.A.mT) (j := 0) (k := T.A.k + 1) (Nat.succ_pos _)
    (four_mul_add_four_le_nn hh T.A.one_le_mT (Nat.succ_pos _)) _ S hq
    (fun y hy κ z hz _ ↦ ⟨hV κ z, hlink (near ⟨y, hy, mem_siteBox.1 hz⟩) κ⟩)
    (fun y hy μ κ z hz ↦ by
      refine (hs_plaq_gauge_sub_one (hf.mem z) T.quadB.U μ κ).trans_le ?_
      exact (hplaq μ κ z ⟨y, hy, mem_siteBox.1 hz.1⟩).trans ((mul_le_of_le_one_right hρ
        (pow_le_one₀ (by positivity) ((div_le_one ht).2 T.a0_fine_le_spacing))).trans hr₂))
    (G.lieSubmodule hG) (Or.inl rfl)
  have haM : a0 T.A * (M / T.spacing) ≤ η := by
    rw [← mul_div_assoc]
    exact (div_le_div_of_nonneg_right (mul_le_of_le_one_right ha.le hM₁) ht.le).trans hη
  have hbM : a0 T.shift.fine * (M / T.spacing) ≤ η := by
    refine (mul_le_mul_of_nonneg_right ?_ (by positivity)).trans haM
    rw [← hab]
    exact le_mul_of_one_le_left hb.le (by exact_mod_cast Nat.le_add_left 1 (2 * hS T.A))
  refine Exists.elim (exists_bondProduct_sub_tensor hG hh e first S ha hb (by positivity)
    (D := D * ρ / T.spacing ^ 2) (by positivity) hq hη haM hbM (T.quadA.U.gauge v)
    (T.quadB.U.gauge u) (AdF1 v A) (AdF1 u B)
    (AdF2 v (curv (aC T.A) hG (expMul (aC T.A) W T.quadA.U)))
    (AdF2 u (curv (aC T.shift.fine) hG (expMul (aC T.shift.fine) X T.quadB.U)))
    hV ?_ ?_ ?_ ?_ ?_ htrans) ?_
  · intro y hy κ x hx
    have h := (H x (nearA hy hx)).1
    obtain ⟨hu, he⟩ := hf.coarse κ x (by linarith only [ht, nearA hy hx])
    refine ⟨hu, he.trans ((mul_le_of_le_one_left hq hδ₁).trans hη),
      G.Ad_mem_lie (hf.mem _) (h.memA κ), ?_⟩
    refine (SupportCont.opNorm_Ad_unitary (G.unitary _ (hf.mem (T.fineBase x))) _).trans_le ?_
    exact (le_div_iff₀' ht).2 (h.norm_formA_le κ)
  · intro y hy κ z hz
    have hx := nearA hy (x := Site.cast e y) (by simp)
    have h := (H _ hx).1
    have hd' := nearB hz
    refine ⟨hlink ((dist_triangle _ _ _).trans (by linarith only [ht, h13, add_le_add hd' hx])) κ,
      G.Ad_mem_lie (hf.mem z) (h.memB κ z (by linarith)), ?_⟩
    refine (SupportCont.opNorm_Ad_unitary (G.unitary _ (hf.mem z)) (B κ z)).trans_le ?_
    exact (le_div_iff₀' ht).2 (h.norm_formB_le κ z (by linarith))
  · intro y hy κ x z hx hz
    rw [norm_sub_rev, div_mul_eq_mul_div, le_div_iff₀' ht]
    apply (H x (nearA hy hx)).1.dist_le
    refine (dist_triangle _ (T.A.ef (Site.cast e y)) _).trans ?_
    rw [dist_comm (T.A.ef (Site.cast e y)), dist_ef_eq]
    have h : (dinf x (Site.cast e y) : ℝ) ≤ 2 := by exact_mod_cast hx
    linarith only [nearB hz, mul_le_mul_of_nonneg_right h ha.le]
  · -- The fine curvature is bounded on the lift window.
    intro μ κ z hz
    have hVX : IsGField G (expMul (aC T.shift.fine) X T.quadB.U) :=
      fun i w ↦ G.carrier.mul_mem ((hX i w).2 _) (T.gauge i w)
    have hR := curv_mem_lie hG (a0 T.shift.fine) hVX μ κ z
    refine ⟨G.Ad_mem_lie (hf.mem z) hR, ?_⟩
    refine (SupportCont.opNorm_Ad_unitary (G.unitary _ (hf.mem z)) _).trans_le
      ((norm_curv_le_hs (aC T.shift.fine) hG hVX.gauge μ κ z).trans ?_)
    have hx := plaqBoundHS_expMul T.gauge hX hb ht hr hplaq
      (fun κ l z _ ↦ hgrad κ l z) μ κ z hz
    rw [aC, Complex.norm_real, Real.norm_of_nonneg hb.le]
    apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hx
      (Real.sqrt_nonneg N)) (sq_nonneg _)).trans
    calc
      _ = 5 * Real.sqrt N * ρ / T.spacing ^ 2 := by field_simp
      _ ≤ _ := by gcongr; exact le_add_of_nonneg_right hJ
  · -- Compare the curvatures before changing gauge.
    intro y hy μ κ w hw
    have hw' := (dinf_cast e w y).trans_le hw
    constructor
    · change Ad (v _) _ ∈ G.lie
      rw [← curv_gauge_apply _ hG _ v μ κ (show v (Site.cast e w) ∈ G.carrier from hf.mem _),
        ← expMul_gauge']
      apply curv_mem_lie_of_plaqBond hG (a0 T.A)
      intro l x hx
      have hx' : dinf x (Site.cast e y) ≤ 2 := by
        rcases hx with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
          first | exact hw'.trans (by decide) | exact dinf_add_succ hw'
      have hd' := nearA hy hx'
      exact G.unitary _ (G.carrier.mul_mem
        ((G.Ad_mem_lie (hf.mem (T.fineBase x)) ((H x hd').2 l)).2 (a0 T.A))
        (hf.coarse l x (by linarith)).1)
    · have hu := (dinf_up_le (h := hS T.A) (m := T.A.mT) (Nat.succ_pos T.A.k) w y).trans
        (mul_le_of_le_one_right (by omega) hw)
      have h := HF (m := T.A.mT) (k := T.A.k) (by have := T.A.one_le_mT; omega)
        T.quadB.U T.gauge X hX hb (hab.trans_le T.a0_le_spacing) hρ hr₁ w μ κ
        (fun i j z hz ↦ hplaq i j z ⟨y, hy,
          (dinf_triangle _ _ _).trans ((add_le_add hz hu).trans (by omega))⟩)
        (fun i j z _ ↦ hgrad i j z)
      rw [hab] at h
      erw [Q2step_gauge_apply, AdF2, show v (Site.cast e w) = _ from congrArg u (T.fineBase_cast w),
        ← Ad_sub, SupportCont.opNorm_Ad_unitary (G.unitary _ (hf.mem _)), hW,
        ← mul_div_assoc]
      apply (le_div_iff₀' (by positivity : 0 < T.spacing ^ 2)).2
      refine h.trans ?_
      have hJ' : J ≤ D := le_add_of_nonneg_left (by positivity)
      have hη' : a0 T.A / T.spacing ≤ 10 * η := by linarith only [hq, hη]
      rw [mul_comm (10 * η), sq, ← mul_assoc J, mul_assoc (J * ρ)]
      exact mul_le_mul (mul_le_mul_of_nonneg_right hJ' hρ)
        ((mul_le_of_le_one_left hq hr).trans hη') (by positivity) (by positivity)
  · -- Convert back to the two runs and restore the powers of the spacing.
    rintro Y ⟨p, hY, he⟩
    erw [T.shift.firstFormLiftT_eq]
    have hp' (μ x) (hx : dist (T.A.ef x) (T.A.ef x₀) ≤ 7 / 4 * T.spacing) :
        p μ x ∈ G.lie ∧ ‖p μ x‖ ≤ 24 * (6 * (M / T.spacing) * (D * ρ / T.spacing ^ 2)) *
          (2 * (10 * η) + (K + 8) * (a0 T.A / T.spacing)) := by
      obtain ⟨y, rfl⟩ := Site.cast_surjective e x
      exact (he μ y hx).2
    refine ⟨Y, p, fun _ ↦ hf.mem _, fun κ x hx ↦ ?_,
      fun i μ x ↦ G.lie_subset_lieC (hY i μ x).1, ?_,
      fun μ x hx ↦ G.lie_subset_lieC (hp' μ x hx).1, ?_, ?_⟩
    · obtain ⟨hm, hn⟩ := hf.coarse κ x (by linarith)
      exact ⟨hm, hn.trans (mul_le_mul_of_nonneg_right hδ₁ hq)⟩
    · intro i μ x
      have h := (hY i μ x).2
      rw [hL, T.L_eq] at h
      apply (mul_le_mul_of_nonneg_left h (pow_nonneg ht.le 3)).trans
      have hle : 13 ^ 4 * (2 * (ν.L : ℝ) + 1) ≤ P := le_max_left _ _
      field_simp
      linarith only [mul_le_mul_of_nonneg_right hle (show 0 ≤ M * D * ρ by positivity)]
    · intro μ x hx
      have hη' := hq.trans hη
      have he' : 2 * (10 * η) + (K + 8) * (a0 T.A / T.spacing) ≤ P * η := by
        linarith only [mul_le_mul_of_nonneg_left hη (show 0 ≤ K + 8 by positivity),
          mul_le_mul_of_nonneg_right (show 28 + K ≤ P from le_max_right _ _) hη']
      apply (mul_le_mul_of_nonneg_left ((hp' μ x hx).2.trans
        (mul_le_mul_of_nonneg_left he' (by positivity))) (pow_nonneg ht.le 3)).trans_eq
      field_simp
    · intro μ x hx
      obtain ⟨y, rfl⟩ := Site.cast_surjective e x
      have h := (he μ y hx).1
      have hg' := HG T x₀ hf hg (Site.cast e y) (by linarith only [hx, h13, ht])
      rw [Pi.sub_apply, Pi.sub_apply, Ad_sub]
      refine (congrArg₂ (· - ·) ((hg' _ μ).symm.trans ?_) ?_).trans h
      · refine (congrArg (fun g ↦ T.shift.torusLiftT _ g μ (Site.cast e y))
          (bondProduct_localProductCoeff_gauge first (a0 T.shift.fine) T.quadB.U B _ u).symm).trans
          ?_
        exact T.shift.torusLiftT_apply_cast _ _ _ _
      · exact (congrFun (congrFun
          (bondProduct_localProductCoeff_gauge first (a0 T.A) T.quadA.U A _ v) μ) _).symm

variable (hG) in
/-- The local products of Supplement `prop:two-run-gradients` satisfy `eq:tensor-form` on
balls near `Z^B(σ)`. The first product alone has the smaller value error. Linearising numbers
and operator closeness are assumed here (expected from `def:two-run-step` and
`lem:two-run-parameter-operators`). -/
theorem exists_isTensorFormNear_productDefect (hGc : IsClosed G.mats)
    (hν : ν.IsLinearising hG) {D : ℝ} (hD : 0 ≤ D) :
    ∃ c > 0, ∃ C, 0 ≤ C ∧ ∀ (T : TwoRunStep hG ν), T.α ≤ c →
      ∀ (Yc : Set (Tor (ellT T.A.L T.A.mT))) (σ : Finset (Tor (ellT T.A.L T.A.mT)))
        (s : Tor (ellT T.A.L T.A.mT) → ℂ), T.IsParameter Yc σ s → (∀ c ∈ σ, (s c).im = 0) →
      T.HasCloseOperators Yc σ s (D * T.ε) →
      ∀ A' : Form1 N (SequenceAverages.N0 T.shift.fine), (∀ μ x, A' μ x ∈ G.lie) →
        T.normB A' ≤ c →
      ∀ x₀, (∃ p ∈ T.zB Yc σ, dist (T.A.ef x₀) p ≤ T.spacing) →
      ∃ v, (∃ Υ q, T.IsTensorFormNear (T.firstProductDefect Yc σ s A') v Υ q x₀
          (7 / 4 * T.spacing) 1 (C * T.normB A' * (T.α + T.normB A')) (a0 T.A / T.spacing)) ∧
        ∃ Υ q, T.IsTensorFormNear (T.productDefect Yc σ s A') v Υ q x₀
          (7 / 4 * T.spacing) 1 (C * T.normB A' * (T.α + T.normB A'))
          (a0 T.A / T.spacing + T.ε * T.normB A') := by
  obtain ⟨c₁, hc₁, F, hF, H₁⟩ := exists_isFlatGauge hG ν hGc
  obtain ⟨c₂, hc₂, M, hM, H₂⟩ := exists_hasNearFields hG hGc hν hD
  obtain ⟨c₃, hc₃, C, hC, H₃⟩ := exists_tensor_product hG ν hGc
  obtain ⟨c₄, hc₄, H₄⟩ := exists_unshiftB_mem_lie_and_normB_le hG ν hν
  obtain ⟨c₅, hc₅, H₅⟩ := exists_linearise_unshift_shiftedArgument hG hGc hν
  have hc₆ := averageThreshold_pos G hGc ν.L
  let c := min (min (min c₁ c₂) (min c₄ c₅)) (averageThreshold G hGc ν.L)
  have hc : 0 < c := by unfold c; positivity
  refine ⟨min c (min (min c₂ c₃ / (F + 1)) (min (c₃ / 4) (1 / (M + 1)))),
    by positivity, 4 * C * M, by positivity, ?_⟩
  intro T hα Yc σ s hs him hclose A' hA' hr x₀ hx
  have ha := T.α_nonneg
  have ht := T.spacing_pos
  have hr₀ := T.normB_nonneg A'
  obtain ⟨⟨⟨ha₁, ha₂⟩, ha₄, -⟩, ha₆⟩ := by simpa only [c, le_min_iff] using (le_min_iff.mp hα).1
  obtain ⟨hFα, ha₃, -⟩ := by simpa only [le_min_iff] using (le_min_iff.mp hα).2
  obtain ⟨⟨⟨-, hr₂⟩, hr₄, hr₅⟩, -⟩ := by simpa only [c, le_min_iff] using (le_min_iff.mp hr).1
  obtain ⟨-, hr₃, hMr⟩ := by simpa only [le_min_iff] using (le_min_iff.mp hr).2
  rw [le_div_iff₀' (by positivity)] at hFα hMr
  obtain ⟨hf₂, hf₃⟩ := le_min_iff.mp (show F * T.α ≤ min c₂ c₃ by linarith)
  obtain ⟨u, hf⟩ := H₁ T ha₁ Yc σ s hs x₀ (hx.imp fun _ h ↦ ⟨h.1, by linarith [h.2]⟩)
  have H := H₂ T ha₂ Yc σ s hs him hclose A' hA' hr₂ x₀ hx hf hf₂
  obtain ⟨hX, hXr⟩ := H₄ T ha₄ Yc σ s hs him A' hA' hr₄
  have hw := (H₅ T (T.hasSmallPlaquettes_of_α_le ha₆) Yc σ s hs A'
    (fun μ x ↦ G.lie_subset_lieC (hA' μ x)) ((T.landauValueNorm_le_normB _).trans hr₅)).2
  let ρ := 2 * (T.α + T.normB A')
  have hρ : T.α ≤ ρ := by unfold ρ; linarith
  have hρ₀ := ha.trans hρ
  have Hprod {η : ℝ} := H₃ T hs x₀ hx (η := η) hf hf₃ hρ (by unfold ρ; linarith)
    (mul_nonneg hM hr₀) (by linarith)
  obtain ⟨Y, p, hq⟩ := Hprod le_rfl true _ _ _ _
    (fun x hx ↦ ⟨(H x hx).1, (H x hx).1.memA⟩) hw hX
    (fun i j z ↦ (T.sample_le_normB _ i j z z).trans (by unfold ρ; linarith))
  have hle := le_add_of_nonneg_right (a := a0 T.A / T.spacing) (mul_nonneg T.ε_pos.le hr₀)
  obtain ⟨Y', p', hh⟩ := Hprod hle false _ 0 _ 0
    (fun x hx ↦ ⟨(H x hx).2, fun _ ↦ G.zero_mem_lie⟩)
    (firstMovedField_zero _ _).symm (fun _ _ ↦ G.zero_mem_lie) (by
      intros
      simpa [Dfw, Ad] using hρ₀)
  erw [expMul_zero', expMul_zero'] at hh
  obtain ⟨h, h'⟩ := hq.sub hh (by positivity) (div_nonneg (a0_pos _).le ht.le) hle
  rw [show 2 * (C * (M * T.normB A') * ρ) =
      4 * C * M * T.normB A' * (T.α + T.normB A') by unfold ρ; ring] at h h'
  refine ⟨_, ⟨Y, p, h⟩, Y - Y', p - p', ?_⟩
  unfold productDefect ParameterFamilies.gradientProducts
  erw [map_sub, sub_sub_sub_comm]
  exact h'

end TwoRunStep
end CoreLean.WilsonLoop
