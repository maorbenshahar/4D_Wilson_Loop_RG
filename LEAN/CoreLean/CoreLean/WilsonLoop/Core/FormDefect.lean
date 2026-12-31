module

public import CoreLean.WilsonLoop.Core.CurvatureDefectReal
public import CoreLean.WilsonLoop.Core.ScalarDefect
public import CoreLean.WilsonLoop.Core.ShellReduction
public import CoreLean.WilsonLoop.Lattice.Form1SupNorm
public import CoreLean.WilsonLoop.Lattice.PlaqIn
import CoreLean.GWB2c
import CoreLean.WilsonLoop.Core.CurvatureTerm
import CoreLean.WilsonLoop.Core.CutSource
import CoreLean.WilsonLoop.Core.GaugeFixingDefect

/-!
# The defect of the one-form operator

## Main definitions and statements

* `restrictQ` cuts the first average down to the bonds of the Dirichlet domain.
* `averagingPart_eq` leaves only the extra layer and cut bonds of the first shared layer.
* `curlPart_eq` separates the interior curl defect from the boundary plaquettes.
* `exists_formDefect_sources` collects the sources for the four terms of the operator.

## Implementation notes and references

Supplement `prop:form-defect`, `def:two-local-sequences`, [WL] `eq:defect-sources`.
The local norms use B's block indices, so the shell number is the block index minus one.
-/

@[expose] public section

noncomputable section

open scoped Matrix.Norms.L2Operator
open Finset

namespace CoreLean

open Lattices SequenceAverages SequenceIndex SequenceOperators MultiscaleAverages
  ConcretePairing PairConcrete SFBounds SmallFieldBlocks SmallFieldDecay RetainedSmallField
  Transports WilsonLoop LatticePaths WalkLocal

variable {N n : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "logM" => fun W : (Matrix (Fin N) (Fin N) ℂ)ˣ ↦ LogM (W : Mat)


namespace Lattices.SeqDom.IsLocalShift

variable {S : SeqDom} (s : S.IsLocalShift) (U : Config N (SequenceAverages.N0 s.fine))

local notation "V" => firstAverage (fun _ ↦ True) logM U

/-- The first relative average on the uncut bonds (Supplement `def:two-local-sequences`). -/
def restrictQ (A : Form1 N (SequenceAverages.N0 s.fine)) : Form1 N (SequenceAverages.N0 S) :=
  Form1.restrictOn (· ∈ s.dir) (firstQ U A)

theorem restrictQ_apply (A : Form1 N (SequenceAverages.N0 s.fine))
    {μ : Fin 4} {x : Site (SequenceAverages.N0 S)}
    (hx : x ∈ s.dir) (hx' : x + unit _ μ ∈ s.dir) :
    s.restrictQ U A μ x = firstQ U A μ x :=
  Form1.restrictOn_apply_of_mem _ ⟨hx, hx'⟩

theorem restrictQ_supportedOn (A : Form1 N (SequenceAverages.N0 s.fine)) :
    s.restrictQ U A ∈ Form1.supportedOn (· ∈ s.dir) :=
  Form1.restrictOn_mem_supportedOn _

/-- The shared rows of the constraint form (Supplement `prop:form-defect`). -/
def sharedRow (j : ℕ) (p : Tor (ellT S.L S.mT)) (μ : Fin 4) : Prop :=
  j = 0 → p ∈ s.E ∧ p + step S j μ ∈ s.E

private theorem step_succ (j : ℕ) (μ : Fin 4) : step s.fine (j + 1) μ = step S j μ := by
  funext ν
  simp only [SequenceIndex.step, fine_L, fine_mT, S.sp_shift]

/-- The layer test agrees for every shared row (`prop:form-defect`). -/
theorem layer_succ (j : ℕ) (p : Tor (ellT S.L S.mT)) (μ : Fin 4)
    (h : s.sharedRow j p μ) :
    SequenceIndex.IsLayerBond s.fine (j + 1, p, μ) ↔
      SequenceIndex.IsLayerBond S (j, p, μ) := by
  have he := s.step_succ j μ
  cases j with
  | zero => simp [SequenceIndex.IsLayerBond, he, S.Ω_zero, (h rfl).1]
  | succ j => simp [SequenceIndex.IsLayerBond, he]

/-- A shared row in run B's numbering (Supplement `lem:two-run-averages`). -/
def shiftBond (c : LBond S)
    (hc : s.sharedRow c.1.1 c.1.2.1 c.1.2.2) : LBond s.fine :=
  ⟨(c.1.1 + 1, c.1.2), (s.layer_succ _ _ _ hc).mpr c.2⟩

private theorem mem_dir_iff (c : LBond S) (hj : c.1.1 = 0) :
    (c.1.2.2, crd S 0 c.1.2.1) ∈ Form1.bondsIn (· ∈ s.dir) ↔
      s.sharedRow c.1.1 c.1.2.1 c.1.2.2 := by
  have ht : c.1.2.1 ∈ S.TL 0 := hj ▸ c.2.2.1
  change S.ef _ ∈ s.E ∧ S.ef (_ + _) ∈ s.E ↔ _
  rw [ef_add_unit, bend_eq_step, BlockFormDirichlet.LayerBump.ef_crd0 S (T_zero_of_mem S ht)]
  simp [sharedRow, hj]

/-- Cutting the first average does not change a shared row (Supplement
`lem:two-run-averages`(i), `prop:form-defect`). -/
theorem Qseq_shift [NeZero N] (hRM : 2 * S.L ≤ S.R * S.L ^ S.mM)
    (A : Form1 N (SequenceAverages.N0 s.fine)) (c : LBond S)
    (hc : s.sharedRow c.1.1 c.1.2.1 c.1.2.2) :
    Qseq s.fine (fun _ ↦ True) logM U A (s.shiftBond c hc) =
      Qseq S (fun _ ↦ True) logM V (s.restrictQ U A) c := by
  have ht : c.1.2.1 ∈ s.fine.TL (c.1.1 + 1) := by rw [s.fine_TL_succ]; exact c.2.2.1
  have hk : c.1.1 + 1 ≤ s.fine.k := Nat.succ_le_succ c.2.1
  have he : (crd s.fine (c.1.1 + 1) c.1.2.1).cast (nn_succ_succ (hS S) S.mT S.k c.1.1) =
      crd S c.1.1 c.1.2.1 := by
    apply RetainedGauge.levelPoint_injective S c.1.1
    rw [RetainedGauge.levelPoint_crd S c.2.1 c.2.2.1]
    refine Eq.trans ?_ (RetainedGauge.levelPoint_crd s.fine hk ht)
    funext ν
    rw [RetainedGauge.levelPoint_apply S c.2.1, RetainedGauge.levelPoint_apply s.fine hk]
    simp only [fine_L, fine_k, fine_mT, S.sp_shift]
    exact congrArg (fun m : ℕ ↦ ((m * sp S.L S.k c.1.1 : ℝ) : AddCircle (ellT S.L S.mT)))
      (Site.val_cast_apply (nn_succ_succ (hS S) S.mT S.k c.1.1) _ ν)
  have hq := congrFun (congrFun (castₗ_Qcomp_succ (h := hS S) (m := S.mT) (k := S.k)
    (fun _ ↦ True) logM U A c.1.1) c.1.2.2) (crd S c.1.1 c.1.2.1)
  refine Eq.trans ?_ (hq.trans ?_)
  · rw [← he]
    symm
    exact Form1.cast_apply_cast _ _ _ _
  change Qseq S (fun _ ↦ True) logM V (firstQ U A) c = _
  rcases Nat.eq_zero_or_pos c.1.1 with hj | hj
  · rw [Qseq_scale_zero S (fun _ ↦ True) logM V (firstQ U A) c hj,
      Qseq_scale_zero _ _ _ _ _ _ hj]
    exact (Form1.restrictOn_apply_of_mem _ ((s.mem_dir_iff c hj).mpr hc)).symm
  have hl : S.IsLayerBond c.1.1 c.1.2.1 c.1.2.2 := by
    rw [SeqDom.IsLayerBond, bend_eq_step]
    exact c.2.2
  have hE : S.blocks c.1.1 c.1.2.1 c.1.2.2 ⊆ s.E := by
    intro z hz
    obtain ⟨p, hp, hd⟩ := S.near_end hl hz
    have hp' : p ∈ s.fine.Ω (c.1.1 + 1) := by rwa [s.fine_Ω_succ hj]
    refine s.fine.Ω_anti (show 1 ≤ c.1.1 + 1 - 1 by omega)
      (s.fine.layer_bonds_i_two hRM hk hp' ?_)
    simpa only [fine_L, fine_k, S.sp_shift] using hd
  refine Qseq_congr_Bc c fun μ x hx ↦ (s.restrictQ_apply U A (hE hx.1) ?_).symm
  change S.ef (x + unit _ μ) ∈ s.E
  rw [ef_add_unit]
  exact hE hx.2

open Classical in
/-- Negative of the extra layer and the rows cut at shell zero, lifted by the transpose
in Core `eq:constraint-forms` (Supplement `prop:form-defect`). -/
def averagingSource (aa : ℝ) (A : Form1 N (SequenceAverages.N0 s.fine)) :
    Form1 N (SequenceAverages.N0 s.fine) :=
  QseqStar s.fine (fun _ ↦ True) logM U fun c ↦
    if c.1.1 ≠ 0 ∧ s.sharedRow (c.1.1 - 1) c.1.2.1 c.1.2.2 then 0
    else -(((aa : ℂ) * ((c.ac : ℂ) ^ 2)⁻¹) • Qseq s.fine (fun _ ↦ True) logM U A c)

/-- Supplement `prop:form-defect`: the averaging source vanishes on shells `n ≥ 1`. -/
theorem averagingSource_eq_zero [NeZero N] (hR : S.L ≤ S.R * S.L ^ S.mM)
    (aa : ℝ) (A : Form1 N (SequenceAverages.N0 s.fine)) (μ : Fin 4)
    {x : Site (SequenceAverages.N0 s.fine)} (hx : 2 ≤ s.fine.toDomSeq.sc x) :
    s.averagingSource U aa A μ x = 0 := by
  classical
  apply QseqStar_apply_eq_zero
  rintro ⟨⟨j, p, ν⟩, hc⟩ hn hb
  apply hn
  by_cases hj : j ≤ 1
  · have near z (hz : dist (s.fine.ef x) z ≤ 3 / 2 * sp s.fine.L s.fine.k j) : z ∈ s.E := by
      refine s.fine.layer_bonds_i (c := 1) (by rw [one_mul]; exact_mod_cast hR)
        (hx.trans (s.fine.toDomSeq.sc_le x)) (s.fine.Ω_anti hx (s.fine.ef_mem_sc x)) ?_
      rw [dist_comm, one_mul, SeqDom.sp_succ (j := 1)]
      have hl : (3 : ℝ) ≤ s.fine.L := by exact_mod_cast s.fine.three_le_L
      nlinarith [s.fine.sp_mono hj, SeqDom.sp_pos (k := s.fine.k) s.fine.Lpos 1]
    have h : p ∈ s.E ∧ s.fine.bend j p ν ∈ s.E := by
      have hdist := s.fine.dist_bend j p ν
      have hleft := dist_triangle (s.fine.ef x) p (s.fine.bend j p ν)
      have := dist_triangle (s.fine.ef x) (s.fine.bend j p ν) p
      rw [dist_comm (s.fine.bend j p ν) p] at this
      rcases hb.1 with h | h <;> have := s.fine.mem_Δ_dist h <;> constructor <;> apply near <;>
        linarith
    obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
    · exact (hc.2.2.2.1 h.1).elim
    · rw [bend_eq_step, s.step_succ 0] at h
      exact ite_eq_left ⟨one_ne_zero, fun _ ↦ h⟩
  exact ite_eq_left ⟨by change j ≠ 0; omega, fun h ↦ by change j - 1 = 0 at h; omega⟩

/-- The constraint contribution in Supplement `prop:form-defect`. -/
def averagingPart (aa : ℝ) (F A : Form1 N (SequenceAverages.N0 s.fine)) : ℂ :=
  pairForm1 (aC S) (s.restrictQ U F)
      (constraintOp S (fun _ ↦ True) logM V aa (s.restrictQ U A)) -
    pairForm1 (aC s.fine) F (constraintOp s.fine (fun _ ↦ True) logM U aa A)

/-- The averaging part of Supplement `prop:form-defect`, including both boundary layers. -/
theorem averagingPart_eq [NeZero N] (hRM : 2 * S.L ≤ S.R * S.L ^ S.mM)
    (aa : ℝ) (F A : Form1 N (SequenceAverages.N0 s.fine)) :
    s.averagingPart U aa F A = pairForm1 (aC s.fine) F (s.averagingSource U aa A) := by
  classical
  have hA (c : LBond S) (hc : ¬s.sharedRow c.1.1 c.1.2.1 c.1.2.2) :
      Qseq S (fun _ ↦ True) logM V (s.restrictQ U A) c = 0 := by
    have hj : c.1.1 = 0 := by by_contra h; exact hc fun he ↦ (h he).elim
    rw [Qseq_scale_zero _ _ _ _ _ _ hj]
    exact Form1.mem_supportedOn_iff_forall.mp (s.restrictQ_supportedOn U A) _ _
      (mt (s.mem_dir_iff c hj).mp hc)
  rw [averagingPart, sub_eq_iff_eq_add, ← map_add, constraintOp, constraintOp, averagingSource,
    LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply,
    ← map_add, pairForm1_symm, QseqStar_spec, pairForm1_symm, QseqStar_spec]
  simp only [pairLB, CriticalConcrete.pairF, wpair_apply, mulW, LinearMap.coe_mk,
    AddHom.coe_mk, Pi.add_apply]
  refine sum_bij_ne_zero (fun c _ hn ↦ s.shiftBond c (by
    by_contra hc
    simp [hA c hc, ntr] at hn)) (fun _ _ _ ↦ mem_univ _) ?_ ?_ ?_
  · intro c _ _ d _ _ he
    apply Subtype.ext
    simpa [shiftBond, Prod.ext_iff] using congrArg Subtype.val he
  · rintro ⟨⟨_ | j, p, μ⟩, hd⟩ _ hn
    · simp [ntr] at hn
    by_cases hc : s.sharedRow j p μ
    · let c : LBond S := ⟨(j, p, μ), (s.layer_succ j p μ hc).mp hd⟩
      refine ⟨c, mem_univ _, ?_, rfl⟩
      rw [← s.Qseq_shift U hRM A c hc, ← s.Qseq_shift U hRM F c hc]
      simpa [hc, shiftBond, c, LBond.ac, S.sp_shift] using hn
    simp [hc, ntr] at hn
  · intro c _ hn
    have hc : s.sharedRow c.1.1 c.1.2.1 c.1.2.2 := by by_contra h; simp [hA c h, ntr] at hn
    rw [s.Qseq_shift U hRM A c hc, s.Qseq_shift U hRM F c hc]
    simp [shiftBond, LBond.ac, S.sp_shift, hc]

end Lattices.SeqDom.IsLocalShift

namespace MultiscaleAverages

/-- The interior plaquettes in Supplement `prop:form-defect`. -/
def interiorPlaq (D : Set (Site n)) (Z : Form2 N n) : Form2 N n :=
  fun μ ν ↦ {x | PlaqIn D μ ν x}.indicator (Z μ ν)

private theorem interior_curl (b : ℂ) (W : Config N n) (D : Set (Site n)) (A : Form1 N n) :
    interiorPlaq D (D1 b W (Form1.restrictOn (· ∈ D) A)) =
      interiorPlaq D (D1 b W A) := by
  classical
  funext μ ν x
  by_cases hx : PlaqIn D μ ν x
  · have h₁ : (μ, x) ∈ Form1.bondsIn (· ∈ D) := ⟨hx.1, hx.2.1⟩
    have h₂ : (ν, x) ∈ Form1.bondsIn (· ∈ D) := ⟨hx.1, hx.2.2.1⟩
    have h₃ : (ν, x + unit n μ) ∈ Form1.bondsIn (· ∈ D) := ⟨hx.2.1, hx.2.2.2⟩
    have h₄ : (μ, x + unit n ν) ∈ Form1.bondsIn (· ∈ D) := ⟨hx.2.2.1, hx.swap.2.2.2⟩
    simp only [interiorPlaq, Set.indicator_apply, Set.mem_ofPred_eq, hx, ↓reduceIte, D1,
      Dfw, Form1.restrictOn_apply_of_mem _ h₁, Form1.restrictOn_apply_of_mem _ h₂,
      Form1.restrictOn_apply_of_mem _ h₃, Form1.restrictOn_apply_of_mem _ h₄]
  · simp [interiorPlaq, hx]

private theorem pair2_interior [NeZero n] (b : ℂ) (D : Set (Site n)) (X Y : Form2 N n) :
    pair2 b X (interiorPlaq D Y) = pair2 b (interiorPlaq D X) Y := by
  classical
  simp only [pair2, pair0, interiorPlaq, Set.indicator_apply, mul_ite, ite_mul,
    mul_zero, zero_mul]

private theorem pairForm1_restrict [NeZero n] (b : ℂ) (D : Set (Site n)) (X Y : Form1 N n) :
    pairForm1 b (Form1.restrictOn (· ∈ D) X) Y =
      pairForm1 b X (Form1.restrictOn (· ∈ D) Y) := by
  classical
  simp only [pairForm1_apply', wpair_apply, Form1.restrictOn_apply, Set.indicator_apply,
    mul_ite, ite_mul, mul_zero, zero_mul]

variable {h m k j : ℕ} (hj : j < k) (a : ℂ) (U : Config N (nn h m k j))
  (W : Config N (nn h m k (j + 1))) (D : Set (Site (nn h m k (j + 1))))
  (F A : Form1 N (nn h m k j))

local notation "b" => a * (2 * h + 1 : ℕ)
local notation "Q" => Qstep h m k j U
local notation "P" => Q2step h m k j U
local notation "Z" => interiorPlaq D (D1 b W (Q A))

/-- The boundary contribution in Supplement `prop:form-defect` as a coarse bond source.
The difference under `Ds2` vanishes on interior plaquettes. -/
def curlBoundary : Form1 N (nn h m k (j + 1)) :=
  Form1.restrictOn (· ∈ D)
    (Ds2 b W (D1 b W (Form1.restrictOn (· ∈ D) (Q A)) - Z))

/-- Supplement `prop:form-defect`, the four terms of the curl part at any step.
The last two terms are paired with the test field after transposition. -/
theorem curlPart_eq :
    pair2 b (D1 b W (Form1.restrictOn (· ∈ D) (Q F)))
        (D1 b W (Form1.restrictOn (· ∈ D) (Q A))) -
      pair2 a (D1 a U F) (D1 a U A) =
    pair2 a (D1 a U F) (Q2stepT hj U (interiorPlaq D (P (D1 a U A))) - D1 a U A) +
    pair2 a (D1 a U F) (Q2stepT hj U (interiorPlaq D (D1 b W (Q A) - P (D1 a U A)))) +
    pairForm1 a F (QstepT h m k j U (Ds2 b W Z) - Ds2 a U (Q2stepT hj U Z)) +
    pairForm1 a F (QstepT h m k j U (curlBoundary a U W D A)) := by
  classical
  have hZ (μ ν : Fin 4) : Z ν μ = fun x ↦ -Z μ ν x := by
    funext x
    simp only [interiorPlaq, Set.indicator_apply, Set.mem_ofPred_eq, plaqIn_comm (μ := ν)
      (ν := μ), D1_antisymm b W (Q A) μ ν]
    split <;> simp
  have hb (μ ν : Fin 4) (_ : μ ≠ ν) :
      (D1 b W (Form1.restrictOn (· ∈ D) (Q A)) - Z) ν μ =
        fun x ↦ -(D1 b W (Form1.restrictOn (· ∈ D) (Q A)) - Z) μ ν x := by
    funext x
    simp only [Pi.sub_apply, D1_antisymm b W _ μ ν, hZ μ ν, neg_sub_neg, neg_sub]
  have hcut : pair2 b (D1 b W (Form1.restrictOn (· ∈ D) (Q F))) Z =
      pair2 b (D1 b W (Q F)) Z := by
    rw [pair2_interior, interior_curl, ← pair2_interior]
  have hsub : interiorPlaq D (D1 b W (Q A) - P (D1 a U A)) =
      Z - interiorPlaq D (P (D1 a U A)) := by
    funext μ ν x
    simp only [interiorPlaq, Set.indicator_apply, Pi.sub_apply]
    split <;> simp
  rw [pair2_sub_right, pair2_comm a _ (Q2stepT _ _ _), pair2_Q2stepT,
    pair2_comm a _ (Q2stepT _ _ _), pair2_Q2stepT, hsub, pair2_sub_left,
    pairForm1_symm a F, pairForm1_curlRemainderT hj U W a (fun μ ν _ ↦ hZ μ ν),
    pairForm1_symm a F, pairForm1_QstepT, pairForm1_symm, curlBoundary,
    ← pairForm1_restrict, pairForm1_apply, ← pair2_D1 _ _ _ _ hb, pair2_sub_right, hcut,
    pair2_comm _ (D1 _ W (Q F))]
  have hr := pair2_sub_right b Z (D1 b W (Q F)) (P (D1 a U F))
  rw [show (fun μ ν y ↦ D1 b W (Q F) μ ν y - P (D1 a U F) μ ν y) =
    D1 b W (Q F) - P (D1 a U F) from rfl, hr]
  abel

/-- The spacing factor in the remainder estimate of Supplement `prop:form-defect`,
with the powers already divided by the reference spacing. -/
theorem curl_spacing_le {L : ℝ} (hL : 1 ≤ L) {i t : ℤ} (hi : i ≤ t + 1) :
    L ^ (-(t + 1)) * L ^ (i - t) ≤ L * L ^ (-i) := by
  have h₀ := (zero_lt_one.trans_le hL).ne'
  conv_rhs => lhs; rw [← zpow_one L]
  rw [← zpow_add₀ h₀, ← zpow_add₀ h₀]
  exact zpow_le_zpow_right₀ hL (by omega)

open BlockHolonomies AverageHolo RegularAverages RelativeAverage BlockPaths in
/-- Supplement `prop:form-defect`: the first source on the boundary shells and the
second source on all shells. Only the interior coarse plaquettes reading `x` enter. -/
theorem norm_curlSources_le (N h : ℕ) :
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ {m k j : ℕ} (hj : j < k), 4 * h + 4 ≤ nn h m k j →
      ∀ {U : Config N (nn h m k j)}, U.IsGaugeField → ∀ {W : Config N (nn h m k (j + 1))}
        (D : Set (Site (nn h m k (j + 1)))) {A : Form1 N (nn h m k j)} {μ ν : Fin 4}
        (x : Site (nn h m k j)) (a : ℂ) {ω M H : ℝ},
      μ ≠ ν → 0 ≤ ω → ω ≤ c → 0 ≤ M → 0 ≤ H → (∀ q, ‖gradU a U A q x‖ ≤ H) →
      (∀ y, PlaqIn (boxR (up h m k j y) (loD h) (hiD h μ ν)) μ ν x → PlaqIn D μ ν y →
        PlaqBoundHS U (boxR (up h m k j y) (loD h) (hiD h μ ν)) ω ∧
        W μ y = avgM U (up h m k j y) μ h ∧ W ν y = avgM U (up h m k j y) ν h ∧
        (∀ ρ z, z ∈ boxR (up h m k j y) (loD h) (hiD h μ ν) →
          z + unit _ ρ ∈ boxR (up h m k j y) (loD h) (hiD h μ ν) → ‖A ρ z‖ ≤ M) ∧
        ∀ z, PlaqIn (boxR (up h m k j y) (loD h) (hiD h μ ν)) μ ν z →
          ∀ q, ‖gradU a U A q z‖ ≤ H) →
      ‖(Q2stepT hj U (interiorPlaq D (Q2step h m k j U (D1 a U A))) - D1 a U A) μ ν x‖ ≤
        4 * H ∧
      ‖Q2stepT hj U (interiorPlaq D (D1 (a * (2 * h + 1 : ℕ)) W (Qstep h m k j U A) -
        Q2step h m k j U (D1 a U A))) μ ν x‖ ≤ C * ω * ‖a‖⁻¹ * M := by
  classical
  obtain ⟨c, C, hc, hC, hR⟩ := exists_norm_D1_Qstep_sub_Q2step_le N h
  refine ⟨c, C, hc, hC, ?_⟩
  intro m k j hj hn U hU W D A μ ν x a ω M H hne hω hωc hM hH hx hbox
  have hd z (hz : ∀ q, ‖gradU a U A q z‖ ≤ H) : ‖D1 a U A μ ν z‖ ≤ 2 * H := by
    rw [D1_eq_gradU_sub, two_mul]
    exact (norm_sub_le _ _).trans (add_le_add (hz _) (hz _))
  constructor
  · refine (norm_sub_le _ _).trans ((add_le_add (show _ ≤ 2 * H from ?_) (hd x hx)).trans_eq
      (by ring))
    refine norm_Q2stepT_apply_le hj hU hne fun y hy ↦ ?_
    by_cases hi : PlaqIn D μ ν y
    · simp only [interiorPlaq, Set.indicator_apply, Set.mem_ofPred_eq, hi, ↓reduceIte]
      obtain ⟨_, _, _, _, hg⟩ := hbox y hy hi
      exact norm_Q2step_apply_le hU hne (by positivity) fun z hz ↦ hd z (hg z hz)
    simp only [interiorPlaq, Set.indicator_apply, Set.mem_ofPred_eq, hi, ↓reduceIte, norm_zero]
    positivity
  · refine norm_Q2stepT_apply_le hj hU hne fun y hy ↦ ?_
    by_cases hi : PlaqIn D μ ν y
    · obtain ⟨hp, hμ, hν, hA, _⟩ := hbox y hy hi
      simp only [interiorPlaq, Set.indicator_apply, Set.mem_ofPred_eq, hi, ↓reduceIte, Pi.sub_apply]
      exact hR hj hn hU a hne hω hωc hM hp hμ hν hA
    simp only [interiorPlaq, Set.indicator_apply, Set.mem_ofPred_eq, hi, ↓reduceIte, norm_zero]
    positivity

end MultiscaleAverages

namespace SequenceOperators

variable (S : SeqDom) (U : Config N (SequenceAverages.N0 S)) (β : ℝ)
  (A : Form1 N (SequenceAverages.N0 S))

/-- [WL] `eq:shell-norm` for one-forms. The distance in `holderNormOn` is already scaled. -/
def shellNorm1 (j : ℕ) (X : Set (Site (SequenceAverages.N0 S))) : ℝ :=
  supOn (fun p : Fin 4 × (Fin 4 × Fin 4) × Site (SequenceAverages.N0 S) ↦ p.2.2 ∈ X)
    (fun p ↦ (sp S.L S.k j)⁻¹ * ‖A p.1 p.2.2‖ + ‖gradU (aC S) U A p.2.1 p.2.2‖) +
  holderNormOn S.L j U β (gradU (aC S) U A) (fun _ x z ↦ x ∈ X ∧ z ∈ X)

local notation "BlocksB" => (detB S.toDomSeq)

/-- The local majorant in Supplement `prop:form-defect`, before multiplication by ϖ. -/
def localFormNorm (y : BlocksB) : ℝ :=
  shellNorm1 S U β A (S.toDomSeq.sc y) (shellSites S y)

theorem localFormNorm_nonneg (y : BlocksB) : 0 ≤ localFormNorm S U β A y := by
  have := SeqDom.sp_pos (k := S.k) S.Lpos (S.toDomSeq.sc y)
  exact add_nonneg (supOn_nonneg fun _ ↦ by positivity) holderNormOn_nonneg

/-- The majorant in [WL] `eq:weighted-shell-norm` for the gauge-fixing term. -/
def gaugeFormNorm (δ₀ : ℝ) (y : BlocksB) : ℝ :=
  weightedShellNorm (fun z w : BlocksB ↦ S.dF z w)
    (fun z ↦ sp S.L S.k (S.toDomSeq.sc z)) (δ₀ / 81) (localFormNorm S U β A) y

/-- The gradient and value terms in Supplement `prop:form-defect`. -/
def actionPair (F : Form1 N (SequenceAverages.N0 S)) (t : Form2 N (SequenceAverages.N0 S))
    (v : Form1 N (SequenceAverages.N0 S)) : ℂ :=
  (∑ μ, ∑ ν, pair0 (aC S) (gradU (aC S) U F (μ, ν)) (t μ ν)) + pairForm1 (aC S) F v

/-- Pointwise version of the sum under the supremum in [WL] `eq:defect-sources`. -/
def SourceBound (C : ℝ) (M : BlocksB → ℝ) (w : Form0 N (SequenceAverages.N0 S))
    (t : Form2 N (SequenceAverages.N0 S)) (v : Form1 N (SequenceAverages.N0 S)) : Prop :=
  ∀ y : BlocksB, ∀ x ∈ Blk S.toDomSeq (S.toDomSeq.sc y) y, ∀ μ ν ρ,
    ‖w x‖ + ‖t μ ν x‖ + sp S.L S.k (S.toDomSeq.sc y) * ‖v ρ x‖ ≤
      C * shellWeight S.L β ((S.toDomSeq.sc y : ℤ) - 1) * M y

private theorem actionPair_add (F : Form1 N (SequenceAverages.N0 S))
    (t t' : Form2 N (SequenceAverages.N0 S)) (v v' : Form1 N (SequenceAverages.N0 S)) :
    actionPair S U F (t + t') (v + v') =
      actionPair S U F t v + actionPair S U F t' v' := by
  simp only [actionPair, Pi.add_apply, pair0, mul_add, ntr_add', sum_add_distrib, map_add]
  abel

private theorem SourceBound.mono {C C' : ℝ} {M : BlocksB → ℝ} {w t v}
    (h : SourceBound (N := N) S β C M w t v) (hC : C ≤ C') (hM : ∀ y, 0 ≤ M y) :
    SourceBound S β C' M w t v := by
  intro y x hx μ ν ρ
  exact (h y x hx μ ν ρ).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hC (shellWeight_nonneg (by positivity))) (hM y))

end SequenceOperators

namespace Lattices.SeqDom.IsLocalShift

variable {S : SeqDom} (s : S.IsLocalShift) (U : Config N (SequenceAverages.N0 s.fine))
  (D : Set (Site (SequenceAverages.N0 s.fine))) [NeZero N] {G : GaugeGroup N} (hG : G.LieInput)
  (aa β δ₀ C : ℝ)

local notation "B₁" => Form1 N (SequenceAverages.N0 s.fine)
local notation "V" => firstAverage (fun _ ↦ True) logM U
local notation "a" => aC s.fine

/-- The bilinear defect β of Supplement `prop:form-defect`. -/
def formDefect (F A : B₁) : ℂ :=
  pairForm1 (aC S) (s.restrictQ U F)
      (DeltaA S hG (fun _ ↦ True) logM V aa s.dir (aC_ne S) (s.restrictQ U A)) -
    pairForm1 a F (DeltaA s.fine hG (fun _ ↦ True) logM U aa D (aC_ne s.fine) A)

/-- The two source fields for an action or averaging term in Supplement `prop:form-defect`. -/
def HasActionSources (B : B₁ → B₁ → ℂ) : Prop :=
  ∀ A ∈ Form1.supportedOn (N := N) (· ∈ D),
    ∃ t v, (∀ F ∈ Form1.supportedOn (· ∈ D), B F A = actionPair s.fine U F t v) ∧
      SourceBound s.fine β C (localFormNorm s.fine U β A) 0 t v

omit [NeZero N] in
private theorem HasActionSources.add {C C' : ℝ} {B B' : B₁ → B₁ → ℂ}
    (h : s.HasActionSources U D β C B) (h' : s.HasActionSources U D β C' B') :
    s.HasActionSources U D β (C + C') (fun F A ↦ B F A + B' F A) := by
  intro A hA
  obtain ⟨t, v, he, hb⟩ := h A hA
  obtain ⟨t', v', he', hb'⟩ := h' A hA
  refine ⟨t + t', v + v', fun F hF ↦ ?_, ?_⟩
  · exact (congrArg₂ (· + ·) (he F hF) (he' F hF)).trans (actionPair_add ..).symm
  intro y x hx μ ν ρ
  have hsum := add_le_add (hb y x hx μ ν ρ) (hb' y x hx μ ν ρ)
  rw [add_mul, add_mul]
  refine le_trans ?_ hsum
  simp only [Pi.zero_apply, norm_zero, zero_add, Pi.add_apply]
  rw [add_add_add_comm, ← mul_add]
  exact add_le_add (norm_add_le _ _) (mul_le_mul_of_nonneg_left (norm_add_le _ _)
    (SeqDom.sp_pos s.fine.Lpos _).le)

/-- The two parts of the three sources of Supplement `prop:form-defect`. -/
def HasFormDefectSources : Prop :=
  ∀ A ∈ Form1.supportedOn (N := N) (· ∈ D),
    ∃ t v w t' v', (∀ F ∈ Form1.supportedOn (· ∈ D),
      s.formDefect U D hG aa F A = pairForm0 a (Ds1 a U F) w +
        actionPair s.fine U F (t + t') (v + v')) ∧
      SourceBound s.fine β C (localFormNorm s.fine U β A) 0 t v ∧
      SourceBound s.fine β C (gaugeFormNorm s.fine U β A δ₀) w t' v'

/-- The part coming from the covariant curl, Supplement `prop:form-defect`. -/
def curlPart (F A : B₁) : ℂ :=
  pair2 (aC S) (D1 (aC S) V (s.restrictQ U F)) (D1 (aC S) V (s.restrictQ U A)) -
    pair2 a (D1 a U F) (D1 a U A)

/-- The curvature part, using the projected operator of Core `lem:hessian`(ii). -/
def curvaturePart (F A : B₁) : ℂ :=
  pairForm1 (aC S) (s.restrictQ U F) (hessOp' (aC S) hG V (s.restrictQ U A)) -
    pairForm1 a F (hessOp' a hG U A)

/-- The gauge-fixing term of Supplement `eq:gauge-fixing-split-core`. -/
def gaugeFixingPart (F A : B₁) : ℂ :=
  pairForm0 (aC S) (Ds1 (aC S) V (s.restrictQ U F))
      (Rs S hG (fun _ ↦ True) logM V aa s.dir (Ds1 (aC S) V (s.restrictQ U A))) -
    pairForm0 a (Ds1 a U F) (Rs s.fine hG (fun _ ↦ True) logM U aa D (Ds1 a U A))

private theorem pair_DeltaA (T : SeqDom) (W : Config N (SequenceAverages.N0 T))
    (E : Set (Site (SequenceAverages.N0 T))) (F A : Form1 N (SequenceAverages.N0 T)) :
    pairForm1 (aC T) F (DeltaA T hG (fun _ ↦ True) logM W aa E (aC_ne T) A) =
      pair2 (aC T) (D1 (aC T) W F) (D1 (aC T) W A) +
      pairForm1 (aC T) F (hessOp' (aC T) hG W A) +
      pairForm0 (aC T) (Ds1 (aC T) W F)
        (Rs T hG (fun _ ↦ True) logM W aa E (Ds1 (aC T) W A)) +
      pairForm1 (aC T) F (constraintOp T (fun _ ↦ True) logM W aa A) := by
  rw [DeltaA, LinearMap.add_apply, LinearMap.add_apply, map_add, map_add,
    LinearMap.comp_apply, pairForm1_symm _ F (D0L _ _ _), D0L_transpose, wpair_symm]
  change pairForm1 (aC T) F (Ds2 _ W (D1 _ W A) + hessOp' _ hG W A) + _ + _ = _
  rw [map_add, pairForm1_apply, ← pair2_D1 _ _ _ _ (fun μ ν _ ↦ D1_antisymm _ _ _ μ ν)]
  rfl

/-- The four contributions to Supplement `prop:form-defect`. -/
theorem formDefect_eq (F A : B₁) :
    s.formDefect U D hG aa F A =
      s.averagingPart U aa F A + s.curlPart U F A + s.curvaturePart U hG F A +
        s.gaugeFixingPart U D hG aa F A := by
  rw [formDefect, pair_DeltaA, pair_DeltaA, averagingPart, curlPart, curvaturePart, gaugeFixingPart,
    add_sub_add_comm, add_sub_add_comm, add_sub_add_comm, add_comm]
  simp only [add_assoc]
  rfl

/-- The three gauge-fixing sources in Supplement `prop:form-defect`. -/
def HasGaugeFixingSources : Prop :=
  ∀ A ∈ Form1.supportedOn (N := N) (· ∈ D),
    ∃ w t v, (∀ F ∈ Form1.supportedOn (· ∈ D),
      s.gaugeFixingPart U D hG aa F A =
        pairForm0 a (Ds1 a U F) w + actionPair s.fine U F t v) ∧
      SourceBound s.fine β C (gaugeFormNorm s.fine U β A δ₀) w t v

end Lattices.SeqDom.IsLocalShift

open Lattices.SeqDom.IsLocalShift

variable [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (L : ℕ)

/-- Uniform quantification over the cubes of Supplement `def:two-local-sequences`,
including `eq:data-operator-conditions` with local separation product `L ^ e`. -/
def OnFormCubes (G : GaugeGroup N) (L : ℕ) (α δ₀ : ℝ)
    (P : ∀ {T : SeqDom} (t : T.IsLocalShift), Config N (SequenceAverages.N0 t.fine) →
      Set (Site (SequenceAverages.N0 t.fine)) → Prop) : Prop :=
  ∀ (S : SeqDom) (_ : S.L = L) (s : S.IsLocalShift)
    (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R) (e m' r : ℕ)
    (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM) (q : (WalkBridge.toScales S hM hR).Idx)
    (hq : (WalkBridge.toDomains S hM hR).InD q) (hj : 0 < q.1.val)
    (U : Config N (SequenceAverages.N0 s.fine)),
    max (L : ℝ) (S.toContSeq.r1 (1 / 3) (δ₀ / 81)) ≤ (L : ℝ) ^ e →
    2 ^ 10 * Real.log L ≤ δ₀ * (L : ℝ) ^ e → s.IsCubePair r hM hR G q U α →
    P (s.walkCubeShift r hme heM hM hR hq hj) U (s.walkCubeDomB r hme heM hM hR hq)

/-- Supplement `prop:form-defect`, sharp duality estimate for the two exceptional layers.
`M` is any local upper bound, in particular the local supremum. -/
theorem norm_averagingSource (G : GaugeGroup N) (L : ℕ) :
    ∃ α : ℝ, 0 < α ∧ ∀ aa δ₀ : ℝ, 0 < aa → 0 < δ₀ →
      OnFormCubes G L α δ₀ fun {T} t U D ↦
        ∀ A ∈ Form1.supportedOn (N := N) (· ∈ D),
        (∀ F, t.averagingPart U aa F A = pairForm1 (aC t.fine) F (t.averagingSource U aa A)) ∧
        ∀ y : detB t.fine.toDomSeq, ∀ M : ℝ, 0 ≤ M →
          (∀ μ z, z ∈ shellSites t.fine y → ‖A μ z‖ ≤ M) →
          ∀ x ∈ Blk t.fine.toDomSeq (t.fine.toDomSeq.sc y) y, ∀ μ,
          sp T.L t.fine.k (t.fine.toDomSeq.sc y) * ‖t.averagingSource U aa A μ x‖ ≤
            if t.fine.toDomSeq.sc y ≤ 1 then
              32 * N * (L : ℝ) ^ 4 * aa * ((sp T.L t.fine.k (t.fine.toDomSeq.sc y))⁻¹ * M)
            else 0 := by
  have _ := @averagingPart_eq
  have _ := @averagingSource_eq_zero
  have _ := @mem_shellSites_of_dinf
  have _ := @norm_QstepT_sub_QstepT_one_le
  sorry

/-- The averaging part of Supplement `prop:form-defect` in the local shell norm. -/
theorem exists_formDefect_averaging_sources (G : GaugeGroup N) (L : ℕ) :
    ∃ α : ℝ, 0 < α ∧ ∀ aa β : ℝ, 0 < aa → β ∈ Set.Ioo 0 1 →
      ∀ δ₀ : ℝ, 0 < δ₀ → OnFormCubes G L α δ₀ fun t U D ↦
        t.HasActionSources U D β (32 * N * (L : ℝ) ^ 4 * aa) (t.averagingPart U aa) := by
  obtain ⟨α, hα, H⟩ := norm_averagingSource G L
  refine ⟨α, hα, ?_⟩
  intro aa β ha _ δ hδ S hSL s hM hR e m' r hme heM q hq hj U hw hd hp A hA
  let t := s.walkCubeShift r hme heM hM hR hq hj
  obtain ⟨he, hb⟩ := H aa δ ha hδ S hSL s hM hR e m' r hme heM q hq hj U hw hd hp A hA
  refine ⟨0, t.averagingSource U aa A, fun F _ ↦ ?_, ?_⟩
  · exact (he F).trans (by simp [actionPair, pair0, ntr, t])
  intro y x hx μ ν ρ
  let l := sp t.fine.L t.fine.k (t.fine.toDomSeq.sc y)
  have hl : 0 < l := SeqDom.sp_pos t.fine.Lpos _
  have hn := localFormNorm_nonneg t.fine U β A y
  have hval (i z) (hz : z ∈ shellSites t.fine y) :
      ‖A i z‖ ≤ l * localFormNorm t.fine U β A y := by
    rw [← inv_mul_le_iff₀ hl]
    refine le_add_of_le_of_nonneg ?_ holderNormOn_nonneg
    refine le_trans ?_ (le_supOn (a := (i, (i, i), z)) hz)
    exact le_add_of_nonneg_right (norm_nonneg _)
  simp only [Pi.zero_apply, norm_zero, zero_add]
  refine (hb y _ (mul_nonneg hl.le hn) hval x hx ρ).trans ?_
  split
  · next h =>
      rw [shellWeight_of_nonpos (by omega), mul_one]
      exact le_of_eq (congrArg (_ * ·) (inv_mul_cancel_left₀ hl.ne' _))
  · exact mul_nonneg (mul_nonneg (by positivity) (shellWeight_nonneg (by positivity))) hn

/-- The curl sources on the shells of Supplement `prop:form-defect`. -/
theorem exists_formDefect_curl_sources (G : GaugeGroup N) (L : ℕ) :
    ∃ α : ℝ, 0 < α ∧ ∀ β : ℝ, β ∈ Set.Ioo 0 1 → ∃ C : ℝ, 0 < C ∧
      ∀ δ₀ : ℝ, 0 < δ₀ → OnFormCubes G L α δ₀ fun t U D ↦
        t.HasActionSources U D β C (t.curlPart U) := by
  have _ := @curlPart_eq
  have _ := @norm_curlSources_le
  have _ := @curl_spacing_le
  have _ := @pair2_eq_sum_gradU
  have _ := @exists_norm_QstepT_Ds2_sub_Ds2_Q2stepT_le
  sorry

/-- Supplement `lem:curvature-term` with the cut bonds of `prop:form-defect`. -/
theorem exists_formDefect_curvature_sources :
    ∃ α : ℝ, 0 < α ∧ ∀ β : ℝ, β ∈ Set.Ioo 0 1 → ∃ C : ℝ, 0 < C ∧
      ∀ δ₀ : ℝ, 0 < δ₀ → OnFormCubes G L α δ₀ fun t U D ↦
        t.HasActionSources U D β C (t.curvaturePart U hG) := by
  have _ := @pair1_hessOp'
  have _ := @hessBil_defect_on_eq
  have _ := @exists_curvatureTerm_sources
  sorry

/-- Supplement `prop:form-defect`, gauge fixing at the rate in [WL] `eq:weighted-shell-norm`. -/
theorem exists_formDefect_gaugeFixing_sources :
    ∃ α : ℝ, 0 < α ∧ ∀ aa β : ℝ, 0 < aa → β ∈ Set.Ioo 0 1 →
      ∃ δ₀ C : ℝ, δ₀ ∈ Set.Ioc 0 1 ∧ 0 < C ∧ OnFormCubes G L α δ₀ fun t U D ↦
        t.HasGaugeFixingSources U D hG aa β δ₀ C := by
  have _ := @GaugeFixing.pairing_sub_pairing_eq_add.{0, 0, 0, 0}
  have _ := @GaugeFixing.residual_sub_map_residual_eq.{0, 0, 0, 0, 0}
  sorry

/-- Supplement `prop:form-defect`. The source takes `aa = 1`. Both the decay rate and
the constant are uniform over the sequences and the walk cubes. -/
theorem exists_formDefect_sources :
    ∃ α : ℝ, 0 < α ∧ ∀ aa β : ℝ, 0 < aa → β ∈ Set.Ioo 0 1 →
      ∃ δ₀ C : ℝ, δ₀ ∈ Set.Ioc 0 1 ∧ 0 < C ∧ OnFormCubes G L α δ₀ fun t U D ↦
        t.HasFormDefectSources U D hG aa β δ₀ C := by
  obtain ⟨α₁, h₁, av⟩ := exists_formDefect_averaging_sources G L
  obtain ⟨α₂, h₂, cu⟩ := exists_formDefect_curl_sources G L
  obtain ⟨α₃, h₃, ct⟩ := exists_formDefect_curvature_sources hG L
  obtain ⟨α₄, h₄, gf⟩ := exists_formDefect_gaugeFixing_sources hG L
  let α := min (min α₁ α₂) (min α₃ α₄)
  refine ⟨α, by unfold α; positivity, ?_⟩
  intro aa β ha hβ
  obtain ⟨K, hK, hcu⟩ := cu β hβ
  obtain ⟨J, hJ, hct⟩ := ct β hβ
  obtain ⟨δ, H, hδ, hH, hgf⟩ := gf aa β ha hβ
  refine ⟨δ, 32 * N * (L : ℝ) ^ 4 * aa + K + J + H, hδ, by positivity, ?_⟩
  intro S hSL s hM hR e m' r hme heM q hq hj U hw hd hp
  have small {u : ℝ} (hu : α ≤ u) : s.IsCubePair r hM hR G q U u :=
    ⟨hp.1.le_params hu le_rfl, hp.2.le_params hu le_rfl⟩
  have hav := av aa β ha hβ δ hδ.1 S hSL s hM hR e m' r hme heM q hq hj U hw hd
    (small ((min_le_left _ _).trans (min_le_left _ _)))
  have hcu' := hcu δ hδ.1 S hSL s hM hR e m' r hme heM q hq hj U hw hd
    (small ((min_le_left _ _).trans (min_le_right _ _)))
  have hct' := hct δ hδ.1 S hSL s hM hR e m' r hme heM q hq hj U hw hd
    (small ((min_le_right _ _).trans (min_le_left _ _)))
  have hgf' := hgf S hSL s hM hR e m' r hme heM q hq hj U hw hd
    (small ((min_le_right _ _).trans (min_le_right _ _)))
  intro A hA
  obtain ⟨t, v, he, hb⟩ := (hav.add _ _ _ _ hcu').add _ _ _ _ hct' A hA
  obtain ⟨w, t', v', he', hb'⟩ := hgf' A hA
  refine ⟨t, v, w, t', v', fun F hF ↦ ?_, ?_, ?_⟩
  · refine (formDefect_eq (s.walkCubeShift r hme heM hM hR hq hj) U _ hG aa F A).trans ?_
    refine (congrArg₂ (· + ·) (he F hF) (he' F hF)).trans ?_
    rw [add_left_comm]
    exact congrArg (_ + ·) (actionPair_add (s.walkCubeShift r hme heM hM hR hq hj).fine
      U F t t' v v').symm
  · exact hb.mono _ _ (le_add_of_nonneg_right hH.le) (fun y ↦ localFormNorm_nonneg _ _ _ _ y)
  refine hb'.mono _ _ (le_add_of_nonneg_left (by positivity)) fun y ↦ ?_
  unfold gaugeFormNorm
  refine le_trans ?_ (le_weightedShellNorm _ _ _ _ _ y)
  exact mul_nonneg (by unfold sp eta; positivity) (localFormNorm_nonneg ..)

end CoreLean
