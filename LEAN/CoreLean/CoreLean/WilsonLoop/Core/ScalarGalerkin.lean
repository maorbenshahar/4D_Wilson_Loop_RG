module

public import CoreLean.WilsonLoop.Core.FormGalerkin
import all CoreLean.WilsonLoop.Core.FormGalerkin
import CoreLean.SequenceSymmetry
import CoreLean.WilsonLoop.Core.PullBackPairs

/-!
# The scalar Galerkin error of two local sequences

## Main definitions

* `scalarGalerkinError` compares the scalar propagators through the cut first average.
* `scalarSourceMap` recovers the source of the defect from the pair `(s₁, ℓ s₀)`.
* `HasScalarGalerkinEstimates` records the compressed inverse and one-run estimates
  assumed in the reduction.

## Main statements

* `scalarGalerkinError_eq` tests the scalar defect against the transported lift.
* `scalarGalerkin_of_scalarDefect_fullRate` gives the rate `δ₀ / 3` on retained output blocks.
* `scalarGalerkin_of_scalarDefect` gives the version with the one-form rate and thresholds.

## Implementation notes and references

Supplement `def:two-local-sequences`, `lem:two-run-averages`, `prop:scalar-defect`,
`prop:data-operators`(i), [WL] `lem:galerkin`, `lem:shell-reduction`.
The product norm takes the maximum over the directions and the scaled scalar source.
For the full rate, count the two intermediate blocks as a pair. The directed distance
to a pair is the length of the path through its lift block to its source block.
It satisfies the triangle and crossing inequalities needed for the shell reduction.
-/

@[expose] public section

noncomputable section

open scoped Matrix.Norms.L2Operator

namespace CoreLean

open Lattices SequenceAverages SequenceOperators MultiscaleAverages ConcretePairing
  PairConcrete SFBounds SmallFieldBlocks SmallFieldDecay RetainedSmallField WalkLocal
  WilsonLoop CompressedInverse Real

namespace Lattices.SeqDom.IsLocalShift

variable {S : SeqDom} (s : S.IsLocalShift) {N : ℕ} {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "logM" => fun W : (Matrix (Fin N) (Fin N) ℂ)ˣ ↦ LogM (W : Mat)
local notation "B" => s.fine
local notation "I" => (detB s.fine.toDomSeq)
local notation "A₀" => Form0 N (SequenceAverages.N0 S)
local notation "B₀" => Form0 N (SequenceAverages.N0 B)
local notation "Src" => Site (SequenceAverages.N0 B) → (Fin 4 → Mat) × Mat

variable (hG : G.LieInput) (U : Config N (SequenceAverages.N0 s.fine))

/-- The cut first average in Supplement `prop:scalar-defect`, as a linear map. -/
def restrictQpLinear : B₀ →ₗ[ℂ] A₀ :=
  piD s.dir ∘ₗ firstQp U

@[simp] theorem restrictQpLinear_apply (v : B₀) :
    s.restrictQpLinear U v = s.restrictQp U v := rfl

/-- The scalar source of Supplement `eq:scalar-defect-sources` in the product norm.
The spacing uses B's index, including index zero on its extra shell. -/
def scalarSource (s₁ : Form1 N (SequenceAverages.N0 B)) (s₀ : B₀) : Src :=
  fun x ↦ (fun μ ↦ s₁ μ x, (sp S.L s.fine.k (s.fine.toDomSeq.sc x) : ℂ) • s₀ x)

/-- The sharp of the source pairing in Supplement `prop:scalar-defect`. Undo the
spacing on the second component and transpose the covariant difference on the first. -/
def scalarSourceMap : (Src) →ₗ[ℂ] B₀ where
  toFun f := Ds1L (aC B) U (fun μ x ↦ (f x).1 μ) +
    fun x ↦ (sp S.L s.fine.k (s.fine.toDomSeq.sc x) : ℂ)⁻¹ • (f x).2
  map_add' f g := by
    change Ds1L _ _ ((fun μ x ↦ (f x).1 μ) + (fun μ x ↦ (g x).1 μ)) + _ = _
    rw [map_add, add_add_add_comm]
    congr 1
    funext x
    exact smul_add _ _ _
  map_smul' c f := by
    change Ds1L _ _ (c • (fun μ x ↦ (f x).1 μ)) + _ = _
    rw [map_smul, RingHom.id_apply, smul_add]
    congr 1
    funext x
    exact smul_comm _ _ _

/-- The two source pairings in Supplement `prop:scalar-defect` as a single scalar pairing. -/
theorem pairForm0_scalarSourceMap (v : B₀) (s₁ : Form1 N (SequenceAverages.N0 B)) (s₀ : B₀) :
    pairForm0 (aC B) v (s.scalarSourceMap U (s.scalarSource s₁ s₀)) =
      pairForm1 (aC B) (D0L (aC B) U v) s₁ + pairForm0 (aC B) v s₀ := by
  have hundo : (fun x ↦ (sp S.L s.fine.k (s.fine.toDomSeq.sc x) : ℂ)⁻¹ •
      (s.scalarSource s₁ s₀ x).2) = s₀ := by
    funext x
    exact inv_smul_smul₀ (Complex.ofReal_ne_zero.mpr (SeqDom.sp_pos S.Lpos _).ne') _
  rw [D0L_transpose, ← map_add]
  exact congrArg (pairForm0 (aC B) v) (congrArg (Ds1L (aC B) U s₁ + ·) hundo)

variable (D : Set (Site (SequenceAverages.N0 s.fine)))

local notation "V" => firstAverage (fun _ ↦ True) logM U
local notation "GA" => Gp S hG (fun _ ↦ True) logM V 1 s.dir
local notation "GB" => Gp B hG (fun _ ↦ True) logM U 1 D
local notation "OA" => DeltaP S (fun _ ↦ True) logM V 1
local notation "OB" => DeltaP B (fun _ ↦ True) logM U 1
local notation "PA" => piF0 hG s.dir
local notation "PB" => piF0 hG D
local notation "P" => s.restrictQp U

/-- The scalar commutator of Supplement `prop:data-operators`(i), at 𝖺 = 1. -/
def scalarGalerkinError : B₀ →ₗ[ℂ] A₀ :=
  s.restrictQpLinear U ∘ₗ GB - GA ∘ₗ s.restrictQpLinear U

@[simp] theorem scalarGalerkinError_apply (g : B₀) :
    s.scalarGalerkinError hG U D g = P (GB g) - GA (P g) := rfl

/-- Supplement `eq:scalar-galerkin-bound` in block-test form. All determining blocks
of B are allowed as inputs, including those of the extra shell. -/
def HasScalarGalerkinBound (β r C : ℝ) : Prop :=
  HasBlockKernelBound (fun y : BD S s.dir ↦ ↑(Blk S.toDomSeq (S.toDomSeq.sc y) y))
    s.fineSites (s.scalarGalerkinError hG U D)
    (fun y w ↦ C * (S.L : ℝ) ^ (-β * S.toDomSeq.sc y) * sp S.L S.k (S.toDomSeq.sc y) ^ 2 *
      exp (-(r / 3 * S.toContSeq.dd (S.ef y) (s.fine.ef w))))

/-- The one-run hypotheses for Supplement `prop:data-operators`(i). Invertibility
and the shell norm bound are assumed here (expected from Core `thm:propagators`
(i), (iv), (v)). The compression conditions and the lifted row bound are also
assumed here, as in the lift argument of `prop:data-operators`(i). The row uses
the exponential majorant of [WL] `eq:lift-tails` with lift rate `δ₀`. -/
structure HasScalarGalerkinEstimates (β δ₀ K : ℝ) : Prop where
  /-- Invertibility on A's compressed scalar fields. -/
  unitA : IsUnit (ckern PA OA)
  /-- Invertibility on B's compressed scalar fields. -/
  unitB : IsUnit (ckern PB OB)
  /-- The cut average preserves the support and Lie conditions. -/
  average (v) : PB v = v → PA (P v) = P v
  /-- The lifted test belongs to B's compressed space. -/
  lift (X) : PB (firstLift U (PA X)) = firstLift U (PA X)
  /-- Regularity of the fine solution at exponent `β` on B's blocks. -/
  local_bound (w : I) (g : B₀) : Function.support g ⊆ s.fineSites w → ∀ v : I,
    shellNorm B U β (GB g) (s.fine.toDomSeq.sc v) (shellSites B v) ≤
      K * ‖g‖ * s.formSpacing v * exp (-(δ₀ * s.fine.dF v w))
  /-- The lifted coarse row acting on the two components of the source. -/
  lift_bound : HasBlockKernelBound s.sharedSites s.fineSites
    (GA ∘ₗ s.restrictQpLinear U ∘ₗ s.scalarSourceMap U) (fun y w ↦
      K * ∑ v : I, exp (-(δ₀ * s.formDist v w)) *
        ((s.formSpacing y + s.formSpacing y ^ 2 / s.formSpacing w) *
          exp (-(δ₀ * s.formDist y v))))

variable [NeZero N]

/-- The cut transpose of Supplement `lem:two-run-averages`(iii) on compressed tests. -/
theorem pairForm0_restrictQp (X : A₀) (g : B₀) :
    pairForm0 (aC S) (PA X) (P g) = pairForm0 (aC B) (firstLift U (PA X)) g := by
  have hcut (v : A₀) : PA (s.dir.indicator v) = PA v := by
    funext x
    by_cases hx : x ∈ s.dir <;> simp [piF0, hx]
  have he (v : A₀) : pairForm0 (aC S) (PA X) (s.dir.indicator v) =
      pairForm0 (aC S) (PA X) v := by
    rw [SequenceSymmetry.piF0_symm, hcut, ← SequenceSymmetry.piF0_symm]
  have ht := pairForm0_firstLift U (aC B) (PA X) g
  rw [mul_comm (aC B)] at ht
  rw [s.aC_eq_mul_aC_fine] at he ⊢
  exact (he _).trans ht.symm

/-- The coarse scalar identity of [WL] `eq:galerkin-coarse`, assuming the two
compressed inverse and mapping properties of Supplement `prop:data-operators`(i).
Only the pairing on supported tests is needed to identify the source `b`. -/
theorem scalarGalerkinError_eq {β δ₀ K : ℝ} (h : s.HasScalarGalerkinEstimates hG U D β δ₀ K)
    (g b : B₀) (hb : ∀ f : B₀, Function.support f ⊆ D →
      pairForm0 (aC S) (P f) (OA (P (GB g))) - pairForm0 (aC B) f (OB (GB g)) =
        pairForm0 (aC B) f b) :
    s.scalarGalerkinError hG U D g = GA (P b) := by
  have hGB : PB (OB (GB g)) = PB g := P_T_cinv (piF0_idem hG D) h.unitB g
  have hpair : PA (OA (P (GB g)) - P g) = PA (P b) := by
    apply sub_eq_zero.mp
    refine (pairForm0_nondegenerate (a0_pos S)).2 _ fun X ↦ ?_
    rw [map_sub, ← SequenceSymmetry.piF0_symm, ← SequenceSymmetry.piF0_symm,
      map_sub, s.pairForm0_restrictQp, s.pairForm0_restrictQp]
    have hs : Function.support (firstLift U (PA X)) ⊆ D := by
      rw [← h.lift X]
      exact Set.support_indicator_subset
    have hi : P (firstLift U (PA X)) = PA X := by
      exact (congrArg s.dir.indicator (firstQp_firstLift U (PA X))).trans
        (Set.indicator_eq_self.mpr Set.support_indicator_subset)
    have ht : pairForm0 (aC B) (firstLift U (PA X)) (OB (GB g)) =
        pairForm0 (aC B) (firstLift U (PA X)) g := by
      rw [← h.lift X, SequenceSymmetry.piF0_symm, hGB, ← SequenceSymmetry.piF0_symm]
    have he := hb _ hs
    rw [hi, ht] at he
    exact sub_eq_zero.mpr he
  have hGA : GA (OA (PA (P (GB g)))) = PA (P (GB g)) :=
    cinv_T_P (piF0_idem hG s.dir) h.unitA _
  have hg : PB (GB g) = GB g := P_cinv (piF0_idem hG D) g
  rw [h.average _ hg] at hGA
  have hm (v : A₀) : GA (PA v) = GA v := cinv_P (piF0_idem hG s.dir) v
  have he := congrArg GA hpair
  rw [hm, hm, map_sub, hGA] at he
  exact he

/-- The product source estimate of Supplement `eq:scalar-defect-sources` with B's
indices shifted down by one, including shells `-1` and `0`. -/
theorem exists_scalarGalerkin_source {β δ₀ K C : ℝ}
    (h : s.HasScalarGalerkinEstimates hG U D β δ₀ K)
    (hdef : s.HasScalarDefectSources U D 1 β C) (g : B₀) :
    ∃ f : Src, s.scalarGalerkinError hG U D g = GA (P (s.scalarSourceMap U f)) ∧
      ∀ w x, x ∈ s.fineSites w →
        ‖f x‖ ≤ C * shellWeight S.L β (s.formShell w) *
          shellNorm B U β (GB g) (s.fine.toDomSeq.sc w) (shellSites B w) := by
  have hg : PB (GB g) = GB g := P_cinv (piF0_idem hG D) g
  obtain ⟨s₁, s₀, he, hs⟩ := hdef (GB g) (by rw [← hg]; exact Set.support_indicator_subset)
  refine ⟨s.scalarSource s₁ s₀, s.scalarGalerkinError_eq hG U D h g _ ?_, ?_⟩
  · intro v hv
    rw [s.pairForm0_scalarSourceMap, he v hv]
  intro w x hx
  have hsc := (sc_mem_blk _ w.2 hx).1
  have hidx (j : ℕ) : max (((j : ℤ) - 1 : ℤ) : ℝ) 0 = ((j - 1 : ℕ) : ℝ) := by
    cases j <;> simp
  have hℓ := SeqDom.sp_pos (k := s.fine.k) S.Lpos (s.fine.toDomSeq.sc w)
  have hbound := hs w w.2 x hx
  rw [shellWeight, formShell, hidx, scalarSource, Prod.norm_def]
  refine max_le ?_ ?_
  · have hnonneg := (add_nonneg (norm_nonneg _) (mul_nonneg hℓ.le (norm_nonneg _))).trans
      (hbound 0)
    exact (pi_norm_le_iff_of_nonneg hnonneg).mpr fun μ ↦
      (le_add_of_nonneg_right (mul_nonneg hℓ.le (norm_nonneg _))).trans (hbound μ)
  · rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, hsc, abs_of_pos hℓ]
    exact (le_add_of_nonneg_left (norm_nonneg _)).trans (hbound 0)

/-- The constant for the lifted row estimate of [WL] `lem:shell-reduction`.
The factor `|C| / K` replaces the defect coefficient by `|C|` while keeping
both propagator coefficients equal to `K`. -/
def scalarGalerkinConst (L : ℕ) (β r K C : ℝ) : ℝ :=
  formGalerkinConst L β r K * (|C| / K)

variable {s hG U D}

/-- Reduction to a source with the pointwise bound of [WL] `eq:leg-two`. Absorb
the scalar defect coefficient into the size of the input to the shell estimate. -/
private theorem scalarGalerkin_of_shell_bound {β δ₀ K C r : ℝ} (hK : 0 < K)
    (h : s.HasScalarGalerkinEstimates hG U D β δ₀ K)
    (hdef : s.HasScalarDefectSources U D 1 β C)
    (hbound : ∀ (y z : I) x, x ∈ s.sharedSites y → ∀ (M : ℝ), 0 ≤ M → ∀ f : Src,
      (∀ w i, i ∈ s.fineSites w → ‖f i‖ ≤ K * shellWeight S.L β (s.formShell w) *
        (K * M * s.formSpacing w * exp (-(δ₀ * s.fine.dF w z)))) →
      ‖GA (P (s.scalarSourceMap U f)) x‖ ≤ formGalerkinConst S.L β r K *
        (S.L : ℝ) ^ (-β * s.formShell y) * s.formSpacing y ^ 2 *
        exp (-(r / 3 * s.formDist y z)) * M) :
    s.HasScalarGalerkinBound hG U D β r (scalarGalerkinConst S.L β r K C) := by
  intro y z x hx g hg M hM hgM
  obtain ⟨w, hw, hm, hℓ⟩ := s.exists_fine_center y
  have hx' : x ∈ s.sharedSites w := ⟨y, y.2, hw.symm, hx⟩
  have hnorm : ‖g‖ ≤ M := by
    refine (pi_norm_le_iff_of_nonneg hM).mpr fun i ↦ ?_
    by_cases hi : i ∈ s.fineSites z
    · exact hgM i hi
    · rw [Function.notMem_support.mp (mt (@hg i) hi), norm_zero]
      exact hM
  obtain ⟨f, he, hf⟩ := s.exists_scalarGalerkin_source hG U D h hdef g
  have hc : 0 ≤ |C| / K := by positivity
  have hs (v i) (hi : i ∈ s.fineSites v) :
      ‖f i‖ ≤ K * shellWeight S.L β (s.formShell v) *
        (K * (|C| / K * M) * s.formSpacing v * exp (-(δ₀ * s.fine.dF v z))) := by
    have hpos : 0 < s.formSpacing v := SeqDom.sp_pos S.Lpos _
    have hwgt : 0 ≤ shellWeight S.L β (s.formShell v) := shellWeight_nonneg (by positivity)
    refine (hf v i hi).trans ?_
    calc
      _ ≤ |C| * shellWeight S.L β (s.formShell v) *
          (K * M * s.formSpacing v * exp (-(δ₀ * s.fine.dF v z))) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_right (le_abs_self C) hwgt)
          ((h.local_bound z g hg v).trans ?_) (shellNorm_nonneg ..) (by positivity)
        gcongr
      _ = _ := by field_simp
  have hb := hbound w z x hx' _ (mul_nonneg hc hM) f hs
  rw [hm, hℓ, formDist, hw, Int.cast_natCast] at hb
  rw [he]
  refine hb.trans_eq ?_
  unfold scalarGalerkinConst
  ring

/-- Count both intermediate blocks in [WL] `eq:lift-tails` and `eq:leg-two` in a
single application of Supplement `lem:shell-composition`. The shell of the pair
`(w, v)` is that of the source block `w`, reached through the lifted row at `v`. -/
private theorem sum_scalarLift_le {β δ K M : ℝ} (y z : I)
    (hβ : β ∈ Set.Ioo (0 : ℝ) 1) (hδ : δ ∈ Set.Ioc (0 : ℝ) 1) (hK : 0 < K) (hM : 0 ≤ M)
    (hW : summationR1 S.L (1 / 3) δ ≤ S.toContSeq.RM)
    (hlog : (2 + β) * log S.L ≤ 2 / 3 * δ * S.toContSeq.RM) :
    ∑ w : I, (K * ∑ v : I, exp (-(δ * s.formDist v w)) *
        ((s.formSpacing y + s.formSpacing y ^ 2 / s.formSpacing w) *
          exp (-(δ * s.formDist y v)))) *
      (K * shellWeight S.L β (s.formShell w) *
        (K * M * s.formSpacing w * exp (-(δ * s.formDist w z)))) ≤
      formGalerkinConst S.L β δ K * (S.L : ℝ) ^ (-β * s.formShell y) *
        s.formSpacing y ^ 2 * exp (-(δ / 3 * s.formDist y z)) * M := by
  let d (a b : ↥I × ↥I) := s.formDist a.1 b.2 + s.formDist b.2 b.1
  let m (a : ↥I × ↥I) := s.formShell a.1
  let ℓ (a : ↥I × ↥I) := s.formSpacing a.1
  have hd := s.isShellDist_form
  have hp : IsShellDist d m S.toContSeq.RM := by
    refine ⟨fun _ _ ↦ add_nonneg (hd.nonneg ..) (hd.nonneg ..), ?_, ?_⟩
    · intro a b c
      unfold d
      rw [← add_assoc]
      exact add_le_add_left ((hd.triangle a.1 b.1 c.2).trans
        (add_le_add_left (hd.triangle a.1 b.2 b.1) _)) _
    · intro a b
      exact (hd.crossing a.1 b.1).trans (hd.triangle a.1 b.2 b.1)
  let c := 2 * (S.L : ℝ) ^ 4 * summationC1 S.L (1 / 3) δ
  have hsum := s.sum_formDist_le hδ.1 hδ.2 hW
  have hcount : ∑ a, exp (-(1 / 3 * δ * d (y, y) a)) ≤ c * c := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    simp only [d, mul_add, neg_add, exp_add, ← Finset.mul_sum]
    refine (Finset.sum_le_sum fun v _ ↦ mul_le_mul_of_nonneg_left (hsum v)
      (exp_pos _).le).trans ?_
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (hsum y)
      ((Finset.sum_nonneg fun _ _ ↦ (exp_pos _).le).trans (hsum y))
  have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hw : max β (1 - β) * log S.L ≤ 1 / 3 * δ * S.toContSeq.RM := by
    have h₁ : max β (1 - β) ≤ 1 := max_le hβ.2.le (sub_le_self _ hβ.1.le)
    have h₀ := log_nonneg hL
    exact (mul_le_mul_of_nonneg_right h₁ h₀).trans (by
      linarith only [hlog, mul_nonneg hβ.1.le h₀])
  have hb := hp.sum_mul_defect_le .general hL hβ.1.le hβ.2.le
    (eta_pos S.Lpos) (ℓ := ℓ) (fun a ↦ s.formSpacing_eq a.1)
    hK.le (show 0 ≤ K * K * M by positivity) hδ.1 hw hcount (z, z)
  have hz : s.formDist z z = 0 := by
    rw [formDist, Summation.ContSeq.dd, wdist_self, ENNReal.toReal_zero]
  refine le_trans ?_ (hb.trans_eq ?_)
  · rw [Fintype.sum_prod_type]
    refine Finset.sum_le_sum fun w _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_le_sum fun v _ ↦ le_of_eq ?_
    simp only [d, m, ℓ, hz, add_zero, mul_add δ, neg_add, exp_add]
    ring
  · simp only [d, m, ℓ, hz, add_zero, formGalerkinConst, c]
    rw [show 1 / 3 * δ = δ / 3 by ring]
    ring

/-- Supplement `eq:scalar-galerkin-bound` from the scalar defect and the assumed
one-run estimates, at the full output rate `δ₀ / 3`. The local norm in
`eq:scalar-defect-sources` allows both sums to be counted together. -/
theorem scalarGalerkin_of_scalarDefect_fullRate {β δ₀ K C : ℝ}
    (hβ : β ∈ Set.Ioo (0 : ℝ) 1) (hδ : δ₀ ∈ Set.Ioc (0 : ℝ) 1) (hK : 0 < K)
    (hW : summationR1 S.L (1 / 3) δ₀ ≤ S.toContSeq.RM)
    (hlog : (2 + β) * log S.L ≤ 2 / 3 * δ₀ * S.toContSeq.RM)
    (h : s.HasScalarGalerkinEstimates hG U D β δ₀ K)
    (hdef : s.HasScalarDefectSources U D 1 β C) :
    s.HasScalarGalerkinBound hG U D β δ₀ (scalarGalerkinConst S.L β δ₀ K C) := by
  refine scalarGalerkin_of_shell_bound hK h hdef ?_
  intro y z x hx M hM f hf
  have hℓ (v) : 0 < s.formSpacing v := SeqDom.sp_pos S.Lpos _
  have hw (v) : 0 ≤ shellWeight S.L β (s.formShell v) := shellWeight_nonneg (by positivity)
  have hs (v i) (hi : i ∈ s.fineSites v) : ‖f i‖ ≤ K * shellWeight S.L β (s.formShell v) *
      (K * M * s.formSpacing v * exp (-(δ₀ * s.formDist v z))) := by
    refine (hf v i hi).trans ?_
    have hpos := hℓ v
    have hwgt := hw v
    have hδ₀ := hδ.1
    gcongr
    exact s.formDist_le v z
  refine le_trans ?_ (sum_scalarLift_le (s := s) y z hβ hδ hK hM hW hlog)
  exact h.lift_bound.norm_le_sum_of_cover
    (fun i ↦ ⟨⟨bc _ i, bc_mem_detB s.fine i⟩, mem_blk_bc s.fine i⟩)
    (fun v ↦ mul_nonneg (mul_nonneg hK.le (hw v)) (mul_nonneg
      (mul_nonneg (mul_nonneg hK.le hM) (hℓ v).le) (exp_pos _).le)) hs hx

/-- Supplement `eq:scalar-galerkin-bound` from the scalar defect and the assumed
one-run estimates. Using the weighted shell reduction of [WL] `lem:shell-reduction`
gives the rate `formGalerkinRate δ₀ / 3` in place of the finite-range rate `δ₀ / 3`. -/
theorem scalarGalerkin_of_scalarDefect {β δ₀ K C : ℝ}
    (hβ : β ∈ Set.Ioo (0 : ℝ) 1) (hδ : δ₀ ∈ Set.Ioc (0 : ℝ) 1) (hK : 0 < K)
    (hW : summationR1 S.L (1 / 3) (formGalerkinRate δ₀) ≤ S.toContSeq.RM)
    (hlog : (2 + β) * log S.L ≤ 2 / 3 * formGalerkinRate δ₀ * S.toContSeq.RM)
    (h : s.HasScalarGalerkinEstimates hG U D β δ₀ K)
    (hdef : s.HasScalarDefectSources U D 1 β C) :
    s.HasScalarGalerkinBound hG U D β (formGalerkinRate δ₀)
      (scalarGalerkinConst S.L β (formGalerkinRate δ₀) K C) := by
  refine scalarGalerkin_of_shell_bound hK h hdef ?_
  intro y z x hx M hM f hf
  let u (v : I) := K * M * s.formSpacing v * exp (-(δ₀ * s.fine.dF v z))
  refine norm_liftedSource_le (u := u) (z := z) (f := f) hβ hδ hK hM hW hlog
    h.lift_bound (fun _ ↦ le_rfl) ?_ hx
  intro v i hi
  have hpos : 0 < s.formSpacing v := SeqDom.sp_pos S.Lpos _
  have hwgt : 0 ≤ shellWeight S.L β (s.formShell v) := shellWeight_nonneg (by positivity)
  refine (hf v i hi).trans (mul_le_mul_of_nonneg_left ?_ (mul_nonneg hK.le hwgt))
  have hv := le_weightedShellNorm s.formDist s.formSpacing (δ₀ / 81) u v v
  have hd : s.formDist v v = 0 := by
    rw [formDist, Summation.ContSeq.dd, wdist_self, ENNReal.toReal_zero]
  rw [hd, mul_zero, neg_zero, exp_zero, div_self hpos.ne', one_mul, one_mul] at hv
  exact hv

end Lattices.SeqDom.IsLocalShift
end CoreLean
