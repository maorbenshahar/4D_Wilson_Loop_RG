module

public import CoreLean.WilsonLoop.Core.ThirdConfigInputsLink
public import CoreLean.WilsonLoop.Core.DomSeqNearScales

/-!
# Stage cut-offs for the third configuration

## Main results

`exists_third_stage_cutoffs` supplies the cut-offs of `prop:third-configuration`
with first and second differences controlled in the label units. We take
the complement of a product of complements, one per scale. On a stencil
of scale `i`, factors from scales below `i - 1` can be discarded.
`IsSecondOutput.third_configuration_cutoffs` uses this choice throughout the link.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks

variable {S : Scales} {i : ℕ} {f g : Site S.size → ℝ}

private theorem unit_zero (hf : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1) :
    IsUnitCutoff S 0 4 f := by
  have hd (x μ) : |f (x + unit _ μ) - f x| ≤ 1 :=
    abs_sub_le_iff.2 ⟨(sub_le_self _ (hf x).1).trans (hf _).2,
      (sub_le_self _ (hf _).1).trans (hf x).2⟩
  refine ⟨hf, fun x μ ↦ ?_, fun x μ ν ↦ ?_⟩
  · simpa using (hd x μ).trans (by norm_num : (1 : ℝ) ≤ 4)
  simp only [pow_zero, one_pow, one_mul]
  exact (abs_sub _ _).trans ((add_le_add (hd _ ν) (hd x ν)).trans (by norm_num))

private theorem scaled_product {a b p q r : ℝ} (hr : 0 ≤ r)
    (ha : r * |a| ≤ p) (hb : r * |b| ≤ q) : r ^ 2 * |a * b| ≤ p * q := by
  rw [abs_mul, sq, mul_mul_mul_comm]
  exact mul_le_mul ha hb (by positivity) ((by positivity : 0 ≤ r * |a|).trans ha)

private theorem cutoff_product (hf : IsUnitCutoff S i 2 f)
    (hg : IsUnitCutoff S i (1 / 4) g) : IsUnitCutoff S i 4 (fun x ↦ f x * g x) := by
  let r := (S.L : ℝ) ^ i
  have hr : 0 ≤ r := by unfold r; positivity
  have hf' (x) : |f x| ≤ 1 := (abs_of_nonneg (hf.mem_Icc x).1).trans_le (hf.mem_Icc x).2
  have hg' (x) : |g x| ≤ 1 := (abs_of_nonneg (hg.mem_Icc x).1).trans_le (hg.mem_Icc x).2
  have key {a b p s : ℝ} (hs : 0 ≤ s) (ha : s * |a| ≤ p) (hb : |b| ≤ 1) :
      s * |a * b| ≤ p := by
    rw [abs_mul, ← mul_assoc]
    exact (mul_le_of_le_one_right (by positivity) hb).trans ha
  refine ⟨fun x ↦ ⟨mul_nonneg (hf.mem_Icc x).1 (hg.mem_Icc x).1,
    (mul_le_of_le_one_left (hg.mem_Icc x).1 (hf.mem_Icc x).2).trans (hg.mem_Icc x).2⟩, ?_, ?_⟩
  · intro x μ
    let y := x + unit _ μ
    rw [show f y * g y - f x * g x = (f y - f x) * g y + (g y - g x) * f x by ring]
    refine (mul_le_mul_of_nonneg_left (abs_add_le _ _) hr).trans ?_
    rw [mul_add]
    exact (add_le_add (key hr (hf.diff_le x μ) (hg' y))
      (key hr (hg.diff_le x μ) (hf' x))).trans (by norm_num)
  intro x μ ν
  let y := x + unit _ μ
  let z := x + unit _ ν
  let w := y + unit _ ν
  have eq : f w * g w - f y * g y - (f z * g z - f x * g x) =
      ((f w - f y) - (f z - f x)) * g w + ((g w - g y) - (g z - g x)) * f x +
        ((f z - f x) * (g w - g z) + (g w - g y) * (f y - f x)) := by ring
  have hw : w = z + unit _ μ := add_right_comm _ _ _
  have h₁ := key (sq_nonneg r) (hf.second_diff_le x μ ν) (hg' w)
  have h₂ := key (sq_nonneg r) (hg.second_diff_le x μ ν) (hf' x)
  have h₃ := scaled_product hr (hf.diff_le x ν)
    (show r * |g w - g z| ≤ 1 / 4 by rw [hw]; exact hg.diff_le _ _)
  have h₄ := scaled_product hr (hg.diff_le y ν) (hf.diff_le x μ)
  rw [eq]
  refine (mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans
    (add_le_add (abs_add_le _ _) (abs_add_le _ _))) (sq_nonneg r)).trans ?_
  simp only [mul_add]
  exact (add_le_add (add_le_add h₁ h₂) (add_le_add h₃ h₄)).trans (by norm_num)

private theorem cutoff_pred (hL : 28 ≤ S.L) (hi : 0 < i)
    (hf : IsUnitCutoff S i 4 f) : IsUnitCutoff S (i - 1) (1 / 4) f := by
  have hL' : (28 : ℝ) ≤ S.L := by exact_mod_cast hL
  have heq : (S.L : ℝ) ^ i = S.L * (S.L : ℝ) ^ (i - 1) := by
    rw [← pow_succ']; congr 1; omega
  refine ⟨hf.mem_Icc, fun x μ ↦ ?_, fun x μ ν ↦ ?_⟩
  · have h := hf.diff_le x μ
    rw [heq, mul_assoc] at h
    exact le_of_mul_le_mul_left (h.trans (by linarith : (4 : ℝ) ≤ S.L * (1 / 4))) (by positivity)
  have h := hf.second_diff_le x μ ν
  rw [heq, mul_pow, mul_assoc] at h
  exact le_of_mul_le_mul_left (h.trans (by nlinarith : (4 : ℝ) ≤ (S.L : ℝ) ^ 2 * (1 / 4)))
    (by positivity)

private theorem cutoff_tail (hL : 28 ≤ S.L) {n : ℕ} {φ : ℕ → Site S.size → ℝ}
    (hr : ∀ j x, φ j x ∈ Set.Icc (0 : ℝ) 1)
    (hφ : ∀ j, 0 < j → IsUnitCutoff S (j - 1) 2 (φ j)) (i : ℕ) (hi : i ≤ n) :
    IsUnitCutoff S (i - 1) 4 (fun x ↦ ∏ j ∈ Ico i n, (1 - φ j x)) := by
  induction hi using Nat.decreasingInduction with
  | self =>
    simp only [Ico_self, prod_empty]
    exact ⟨fun _ ↦ ⟨zero_le_one, le_rfl⟩, by simp, by simp⟩
  | of_succ i hi ih =>
    by_cases h : 0 < i
    · simp only [prod_eq_prod_Ico_succ_bot hi]
      exact cutoff_product (hφ i h).one_sub (cutoff_pred hL h ih)
    have h0 : i - 1 = 0 := by omega
    rw [h0]
    refine unit_zero (fun x ↦ ⟨prod_nonneg ?_, prod_le_one₀ ?_ ?_⟩)
    · exact fun j _ ↦ sub_nonneg.2 (hr j x).2
    · exact fun j _ ↦ sub_nonneg.2 (hr j x).2
    · exact fun j _ ↦ sub_le_self _ (hr j x).1

private theorem cutoff_two_scales (hf : IsUnitCutoff S (i - 1 - 1) 4 f) :
    IsUnitCutoff S i (4 * (S.L : ℝ) ^ 4) f := by
  have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast S.L_pos
  have h₁ : (S.L : ℝ) ^ i ≤ (S.L : ℝ) ^ 2 * (S.L : ℝ) ^ (i - 1 - 1) := by
    rw [← pow_add]
    exact pow_le_pow_right₀ hL (by omega)
  have h₂ := pow_le_pow_left₀ (by positivity) h₁ 2
  rw [mul_pow, ← pow_mul _ 2 2] at h₂
  refine ⟨hf.mem_Icc, fun x μ ↦ ?_, fun x μ ν ↦ ?_⟩
  · refine (mul_le_mul_of_nonneg_right h₁ (abs_nonneg _)).trans ?_
    rw [mul_assoc, mul_comm 4]
    exact mul_le_mul (pow_le_pow_right₀ hL (by decide)) (hf.diff_le x μ)
      (by positivity) (by positivity)
  refine (mul_le_mul_of_nonneg_right h₂ (abs_nonneg _)).trans ?_
  rw [mul_assoc, mul_comm 4]
  exact mul_le_mul_of_nonneg_left (hf.second_diff_le x μ ν) (by positivity)

namespace Label.AreSmallOld

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
  {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {Y₁ : Finset (C.pi n ℓ.ord_le).Idx}

local notation "lab" => Label.toDomainSeq ℓ
local notation "sc" => DomSeq.sc (DomainSeq.toDomSeq lab)
local notation "κ" => 4 * (Scales.L (CubeSystem.toScales C) : ℝ) ^ 4

private theorem stage_cutoff_scale {x y z : Site C.size}
    (hx : dinf x y ≤ C.L ^ sc x + 1) (hy : dinf y z ≤ 2 * C.L ^ sc z) :
    sc x - 1 ≤ sc z := by
  by_contra! h
  have hp := Nat.pow_le_pow_right C.L_pos (show sc z ≤ sc x by omega)
  have hd : dinf z x ≤ 4 * C.L ^ sc x := by
    rw [dinf_comm]
    have := dinf_triangle x y z
    have := pow_pos C.L_pos (sc x)
    omega
  have he : 4 * C.L ^ sc x = 4 * C.L * C.L ^ (sc x - 1) := by
    rw [mul_assoc, ← pow_succ']; congr 2; omega
  rw [he] at hd
  have hRM : 4 * C.L ≤ 27 * C.L ^ C.eM :=
    C.mul_L_le_mul_pow (by decide) (by have := C.eM₂_add_two_le; omega)
  have hsc : sc x ≤ sc z + 1 := by
    refine (lab).toDomSeq.sc_le_succ_of_dinf_le_mul_pow_pred ?_
    rw [DomainSeq.toDomSeq_RM]
    exact_mod_cast hd.trans (Nat.mul_le_mul_right _ hRM)
  omega

private theorem stage_cutoff_one_scale (hL : 28 ≤ C.L) (W : Finset (Site C.size)) (j : ℕ) :
    ∃ φ : Site C.size → ℝ, (∀ x, φ x ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ x ∈ siteNbhd W (C.L ^ j), φ x = 1) ∧
      (∀ x, φ x ≠ 0 → x ∈ siteNbhd W (2 * C.L ^ j)) ∧
      (0 < j → IsUnitCutoff C.toScales (j - 1) 2 φ) := by
  cases j with
  | zero =>
    refine ⟨fun x ↦ if x ∈ siteNbhd W 1 then 1 else 0, ?_, ?_, ?_, by simp⟩
    · intro x
      dsimp only
      split <;> simp
    · simp
    · intro x hx
      have hm : x ∈ siteNbhd W 1 := by_contra fun h ↦ hx (ite_eq_right h)
      exact siteNbhd_mono Subset.rfl (by simp) hm
  | succ j =>
    obtain ⟨φ, hφ⟩ := exists_isSiteCutoff C.toScales j W (r₀ := C.L ^ (j + 1))
      (r₁ := 2 * C.L ^ (j + 1)) (by
        have h := Nat.mul_le_mul_right (C.L ^ j) (show 4 ≤ C.L by omega)
        rw [pow_succ']
        omega)
    exact ⟨φ, hφ.mem_Icc, hφ.eq_one, fun x hx ↦ by_contra fun h ↦ hx (hφ.eq_zero x h),
      fun _ ↦ hφ.isUnitCutoff⟩

private theorem stage_cutoff (hL : 28 ≤ C.L) (W : Finset (Site C.size)) :
    ∃ χ : Site C.size → ℝ, (∀ x, χ x ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ x, χ x ≠ 0 → ∃ z ∈ W, dinf x z ≤ 2 * C.L ^ sc z) ∧
      (∀ x, (∃ z ∈ W, dinf x z ≤ C.L ^ sc z) → χ x = 1) ∧
      (∀ x, ∃ φ, IsUnitCutoff C.toScales (sc x) κ φ ∧
        ∀ y, dinf x y ≤ C.L ^ sc x + 1 → χ y = φ y) ∧
      ∀ x μ, (lab).spacingAt x * |(C.spacing 0)⁻¹ * (χ (x + unit _ μ) - χ x)| ≤ κ := by
  classical
  let levels (j : ℕ) := W.filter (fun x ↦ sc x = j)
  choose φ hr ho hs hu using fun j ↦ stage_cutoff_one_scale hL (levels j) j
  let cut (i : ℕ) (x : Site C.size) := 1 - ∏ j ∈ Ico i (n + 1), (1 - φ j x)
  have ht := cutoff_tail (n := n + 1) hL hr hu
  have hlocal (x : Site C.size) : IsUnitCutoff C.toScales (sc x) κ (cut (sc x - 1)) ∧
      ∀ y, dinf x y ≤ C.L ^ sc x + 1 → cut 0 y = cut (sc x - 1) y := by
    have hxn := ℓ.sc_toDomainSeq_le x
    refine ⟨cutoff_two_scales (ht _ (by omega)).one_sub, ?_⟩
    intro y hxy
    unfold cut
    congr 1
    refine (prod_subset (Ico_subset_Ico_left (Nat.zero_le _)) ?_).symm
    intro j hj hj'
    have hlt : j < sc x - 1 := by
      simp only [mem_Ico] at hj hj'
      omega
    suffices φ j y = 0 by rw [this, sub_zero]
    by_contra h
    obtain ⟨z, hz, hd⟩ := mem_siteNbhd.1 (hs j y h)
    have hz' := (mem_filter.1 hz).2
    subst j
    exact hlt.not_ge (stage_cutoff_scale hxy hd)
  refine ⟨cut 0, (ht 0 (by omega)).one_sub.mem_Icc, ?_, ?_,
    fun x ↦ ⟨_, hlocal x⟩, ?_⟩
  · intro x hx
    by_contra! hn
    refine hx (sub_eq_zero.2 (prod_eq_one ?_).symm)
    intro j _
    suffices φ j x = 0 by rw [this, sub_zero]
    by_contra h
    obtain ⟨z, hz, hd⟩ := mem_siteNbhd.1 (hs j x h)
    obtain ⟨hzW, rfl⟩ := mem_filter.1 hz
    exact (hn z hzW).not_ge hd
  · rintro x ⟨z, hz, hd⟩
    have hm : sc z ∈ Ico 0 (n + 1) :=
      mem_Ico.2 ⟨Nat.zero_le _, Nat.lt_succ_of_le (ℓ.sc_toDomainSeq_le z)⟩
    have hone := ho (sc z) x (mem_siteNbhd.2 ⟨z, mem_filter.2 ⟨hz, rfl⟩, hd⟩)
    unfold cut
    rw [prod_eq_zero hm (by rw [hone, sub_self]), sub_zero]
  intro x μ
  obtain ⟨hc, heq⟩ := hlocal x
  rw [heq x (by simp), heq _ ((dinf_self_add_unit x μ).trans (by omega))]
  exact hc.mul_abs_inv_mul_sub_le le_rfl x μ

variable (ℓ P 𝒳 Y₁) in
/-- Stage cut-offs for all components in `prop:third-configuration`,
extended by zero off the first domain. The constant `4 L⁴` is independent
of the depth and of the lattice. The stencil assertion holds at every site,
including those where the cut-off vanishes. -/
theorem exists_third_stage_cutoffs (hL : 28 ≤ C.L) :
    ∃ χ : Finset (C.pi n ℓ.ord_le).Idx → Site C.size → ℝ,
      (∀ X, ¬ X ⊆ Y₁ → χ X = 0) ∧
      (∀ X ∈ 𝒳, ∀ y, χ X y ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ X ∈ 𝒳, ∀ y, χ X y ≠ 0 → X ⊆ Y₁ ∧
        ∃ z ∈ ℓ.stageCells P.toOperationParams X, dinf y z ≤ 2 * C.L ^ sc z) ∧
      (∀ X ∈ 𝒳, X ⊆ Y₁ → ∀ y, (∃ z ∈ ℓ.stageCells P.toOperationParams X,
        dinf y z ≤ C.L ^ sc z) → χ X y = 1) ∧
      (∀ X ∈ 𝒳, ∀ x, ∃ φ, IsUnitCutoff C.toScales (sc x) κ φ ∧
        ∀ y, dinf x y ≤ C.L ^ sc x + 1 → χ X y = φ y) ∧
      ∀ X ∈ 𝒳, ∀ x μ, ℓ.toDomainSeq.spacingAt x *
        |(C.spacing 0)⁻¹ * (χ X (x + unit _ μ) - χ X x)| ≤ κ := by
  classical
  choose φ hr hs ho hu hd using fun X ↦
    stage_cutoff (ℓ := ℓ) hL (ℓ.stageCells P.toOperationParams X)
  refine ⟨fun X ↦ if X ⊆ Y₁ then φ X else 0, fun _ h ↦ ite_eq_right h, ?_, ?_, ?_, ?_, ?_⟩
  · intro X _ y
    by_cases hx : X ⊆ Y₁
    · simpa only [ite_eq_left hx] using hr X y
    simp [hx]
  · intro X _ y
    by_cases hx : X ⊆ Y₁
    · simp only [ite_eq_left hx]
      exact fun h ↦ ⟨hx, hs X y h⟩
    simp [hx]
  · exact fun X _ hx y h ↦ by simpa only [ite_eq_left hx] using ho X y h
  · intro X _ x
    by_cases hx : X ⊆ Y₁
    · simpa only [ite_eq_left hx] using hu X x
    refine ⟨0, ⟨by simp, ?_, ?_⟩, by simp [hx]⟩ <;> intros <;> simp
  intro X _ x μ
  by_cases hx : X ⊆ Y₁
  · simpa only [ite_eq_left hx] using hd X x μ
  simp [hx]

variable (ℓ P 𝒳 Y₁) in
/-- Fix the cut-offs of `eq:third-objects` before choosing the parameters
of a pair. In particular the same functions are used at its centre. -/
def thirdStageCutoffs (hL : 28 ≤ C.L) :=
  (exists_third_stage_cutoffs ℓ P 𝒳 Y₁ hL).choose

end Label.AreSmallOld

end CoreLean.WilsonLoop

namespace CoreLean.WilsonLoop.Label.AreSmallOld

open Blocks CubeGrid LatticeKappa SmallFieldBlocks Transports
open AverageHolo SequenceIndex RetainedGauge

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]
  {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
  {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)}
  {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G}
  {Y₁ Y₂ Y₃ : Finset (C.pi n ℓ.ord_le).Idx} {ν : FlowNumbers} {Z : ℓ.ChainCentre G}
  {Cfl Cl cg e C₂₈ ϑcol ϑf ϑ t τ₀ ς β : ℝ} {Cβ : ℝ → ℝ}
  {Zr : MinimiserCentre G C.toScales} {Wp : Finset (Site C.size)}
  {B : FlowBase N C.toScales} {A : ℓ.ChainArguments N}
  {h₀ : Finset (C.pi n ℓ.ord_le).Idx → GaugeTransform G.carrier (C.cellNum n)}
  {θ χ₂ : Site C.size → ℝ} {𝔄 A₀ y₃ 𝒜 y₂ Hinner Hreal : Form1 N C.size}
  {u₀ v k₃ h υ g₂ k₂ : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
  {E : LayerValues (Matrix (Fin N) (Fin N) ℂ) C.toScales}
  {D : ThirdPairData N C.toScales} {cr : Config N C.size} {ε : ℝ}
  {aX : Finset (C.pi n ℓ.ord_le).Idx → Form1 N C.size}

local notation "χ" => thirdStageCutoffs ℓ P 𝒳 Y₁ hL
local notation "κχ" => 4 * (Scales.L (CubeSystem.toScales C) : ℝ) ^ 4
local notation "D₁" => CubeGrid.unionSites (C.pi n ℓ.ord_le) Y₁
local notation "D₂" => CubeGrid.unionSites (C.pi n ℓ.ord_le) Y₂
local notation "𝔖₁" => thirdSetting h𝒳 (StageNumbers.toBoundaryParams 𝔫) hL D₁
local notation "𝔖₂" => secondSetting h𝒳 (StageNumbers.toBoundaryParams 𝔫) hL D₂
local notation "U₂" => SupportField.restrict (LocalisedSetting.X 𝔖₂) (ChainCentre.base Z)
local notation "mc" => CubeTestParams.eMc
  (BoundaryParams.toCubeTestParams (StageNumbers.toBoundaryParams 𝔫))
local notation "hₛ" => OperationParams.oldOrder (ROperationParams.toOperationParams P) n
local notation "hole" => Label.chainNbhd ℓ (ROperationParams.toOperationParams P) 𝒳 2

variable {g₀ : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
  {R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)} {s : ℝ}
  {z : Finset (C.pi n ℓ.ord_le).Idx → BoxPairCentre C n G}

local notation "J₂" => secondPairArgument ℓ P 𝒳 𝔫 R s z Y₂ v A₀ θ B g₀ A y₃ k₃
local notation "output₂" => IsSecondOutput h𝒳 hL 𝔫 ν Y₃ Y₂ Zr Z Wp Cfl Cl e C₂₈ ϑcol ϑf
  ϑ cg Cβ t τ₀ ς B 𝔄 A h₀ v A₀ θ u₀ y₃ k₃ χ₂ J₂ h 𝒜 E υ y₂ g₂ k₂
local notation "D₃" => CubeGrid.unionSites (C.pi n ℓ.ord_le) Y₃
local notation "V₂" => GField.toConfig (SupportField.extend 1 U₂)

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "old" => chainOldSeq h𝒳 hL
local notation "near₉" => siteNbhd hole (9 * C.L ^ mc * C.L ^ hₛ)

local notation "lab" => Label.toDomainSeq ℓ
local notation "loc" => Label.labelSeqOn ℓ (StageNumbers.toBoundaryParams 𝔫) D₁
local notation "c₁" => thirdConfig h𝒳 (StageNumbers.toBoundaryParams 𝔫) hL Wp D₁ D₂ D₃ Z A
local notation "c₂" => secondConfig h𝒳 (StageNumbers.toBoundaryParams 𝔫) hL Wp D₂ D₃ Z A
local notation "Z₁" => Label.thirdLink (ROperationParams.toOperationParams P) 𝒳
  (StageNumbers.toBoundaryParams 𝔫) D₁ Z
local notation "V" => DomainSeq.linkData lab (ChainCentre.pairLabelData
  (ROperationParams.toOperationParams P) 𝒳 Z A D₁) (ChainArguments.form₁ A) c₂
local notation "supp" => D₁ ⊓ (Wp ⊔ Label.treatedRegion ℓ 𝒳)

variable {sh : ℝ}
  {kX : Finset (C.pi n ℓ.ord_le).Idx → Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}

local notation "K₂" => Label.thirdSurface ℓ P 𝒳 Y₁
local notation "d₂" => movedForm (C.spacing 0) y₂ (-𝒜)
local notation "a₂" => secondForm ℓ P 𝒳 Y₂ v y₃ (FlowBase.form B) A₀
local notation "F₁" => ThirdPairData.surfaceFields D Hinner Hreal a₂ θ v
local notation "inner₁" => thirdInner (ℓ := ℓ) (P := P) (𝒳 := 𝒳) 𝔫 F₁ K₂ d₂ χ aX
local notation "S₂" => LocalisedSetting.linkSource 𝔖₂ (FlowNumbers.rate ν) β V₂ 𝒜 E
local notation "W₂" => expMul (C.spacing 0 : ℂ) y₂ (FlowBase.config B)
local notation "W₁" => expMul (C.spacing 0 : ℂ) inner₁ W₂

local notation "sc" => DomSeq.sc (DomainSeq.toDomSeq (Label.toDomainSeq ℓ))

variable {KE ϑbox δn δmax qE ωh K : ℝ} {δ' : ℕ → ℝ}
  {ω : Finset (C.pi n ℓ.ord_le).Idx → ℝ}
  {DX : Finset (C.pi n ℓ.ord_le).Idx → Site C.size → ℝ}
  {dj : Finset (C.pi n ℓ.ord_le).Idx → Site C.size → ℕ → ℝ}
  {eX : Finset (C.pi n ℓ.ord_le).Idx → Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}

local notation "bounds" => IsThirdRowComparison.exists_stage_average
  (CubeTestParams.hr (BoundaryParams.toCubeTestParams (StageNumbers.toBoundaryParams 𝔫)))
  (CubeTestParams.hG (BoundaryParams.toCubeTestParams (StageNumbers.toBoundaryParams 𝔫))) C.L
local notation "radius" => Exists.choose bounds
local notation "coeff" => Exists.choose (And.right (Exists.choose_spec bounds))
local notation "U₁" => SupportField.restrict (LocalisedSetting.X 𝔖₁) (ChainCentre.base Z)
local notation "rows" => Scales.complexAverages (CubeSystem.toScales C) c₁
local notation "r'" => ς * (C.spacing hₛ / C.spacing n) + sh + ωh + δn

local notation "boxRadius" => IsSmallOld.exists_boxPairReferenceAt_mem_sup G C.L
local notation "avgBounds" => IsThirdRowComparison.exists_surface G C.L
local notation "avgCoeff" => Exists.choose (And.right (Exists.choose_spec avgBounds))
local notation "u₁" => thirdTransformOn ℓ P 𝒳 mc (ThirdSurfaceFields.gauge F₁) v
  (thirdCellSites ℓ χ) kX k₂

local notation "E₁" => thirdExponent h𝒳 hL χ u₁ rows W₁

local notation "fieldCost" X:arg y:arg => stageFieldBound C n KE (FlowNumbers.rate ν) ϑbox δn δ'
  (sc y) (DomainSeq.spacingAt old y) (DX X y) (dj X y) (ω X)

local notation "𝔪₂" => secondBound h𝒳 hL 𝔫 ν Y₂ Y₃ Z Cfl Cl e 𝔄 (ChainArguments.form₃ A) J₂
local notation "𝔖₃" => firstSetting h𝒳 (StageNumbers.toBoundaryParams 𝔫) hL D₃
local notation "U₃" => SupportField.restrict (LocalisedSetting.X 𝔖₃) (ChainCentre.base Z)
local notation "ref₂" => secondReference h𝒳 (StageNumbers.toBoundaryParams 𝔫) hL D₃ h₀ v

local notation "variation" => DomainSeq.exists_norm_gauge_mul_inv_sub_one_le G (Scales.L
  (CubeSystem.toScales C))

variable {M : LinkMaps N C.toScales G} {g₁ : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
  {Zc : MinimiserCentre G C.toScales} {K₀ κ e₃ tΛ ϑ₅ Hmax m₂ : ℝ}

local notation "V₁" => GField.toConfig (SupportField.extend 1 U₁)
local notation "ref₁" => thirdReference h𝒳 hL ref₂ v
local notation "r₀" => ς * (C.spacing hₛ / C.spacing n) + ωh + δn
local notation "B₁" => FlowBase.mk (FlowBase.config B) (FlowBase.form B) g₁
local notation "J₁" => thirdData h𝒳 hL 𝔫 F₁ K₂ d₂ χ aX u₁ rows B₁ y₂ (ChainArguments.form₁ A) k₂
local notation "H" => AdF1 (fun x ↦ (k₂ x)⁻¹) (ChainArguments.form₁ A)
local notation "size₁" => (1 + 3 * (68 * K)) * ϑ₅

local notation "stage" X:arg => IsStageFrameBounds h𝒳 hL 𝔫 aX k₂ kX eX KE
  (FlowNumbers.rate ν) ϑbox δn δmax δ' ω DX dj (GField.toConfig (ChainCentre.base Z)) X
local notation "disc" => DomainSeq.exists_moveChartAt G (Scales.L (CubeSystem.toScales C))
local notation "rad" => thirdAverageRadius
  (CubeTestParams.hr (BoundaryParams.toCubeTestParams (StageNumbers.toBoundaryParams 𝔫)))
  (CubeTestParams.hG (BoundaryParams.toCubeTestParams (StageNumbers.toBoundaryParams 𝔫))) C.L
local notation "strip" => Label.chainStrip ℓ (ROperationParams.toOperationParams P) 𝒳
  (6 * C.L ^ mc * C.L ^ hₛ)

/-- The conclusion of `IsSecondOutput.third_configuration_cells` for
`eq:third-objects` with the cut-offs constructed above. All the cut-off
conditions, including the local second differences in (i), are discharged. -/
theorem IsSecondOutput.third_configuration_cutoffs (H₂out : output₂)
    {𝒵 : ℓ.BodyCentre P.toOperationParams G 𝔫.cubeTest.hG}
    {f : Finset (C.pi n ℓ.ord_le).Idx → ComponentFields C n P.toOperationParams G}
    {U : Config N C.size} {H₁ H₂ H₃ : Form1 N C.size}
    (hA : A = h𝒳.pairArguments hL 𝔫 R s 𝒵 U f H₁ H₂ H₃)
    (hY : ℓ.IsConfigDomain 𝒳 Y₁) (hY₂ : ℓ.IsConfigDomain 𝒳 Y₂)
    (h1 : 1 ≤ hₛ) (hn : hₛ < n) (hM : 2 ≤ 𝔫.toBoundaryParams.M₁)
    (hsub : Y₁ ⊆ Y₂) (h₁₂ : (C.pi n ℓ.ord_le).enlargeSites 1 D₁ ⊆ D₂)
    (h₂₃ : (C.pi n ℓ.ord_le).enlargeSites 1 D₂ ⊆ D₃)
    (hδ : 0 ≤ ν.rate) (hC : Real.exp (8 * C.L * ν.rate) ≤ Cfl) (hCl : 0 ≤ Cl) (he : 0 ≤ e)
    (hχ₂ : (𝔖₂).IsBoundaryCutoff 𝔫.toBoundaryParams.M₁ n D₂ χ₂)
    (hI : ℓ.IsThirdPairInside P 𝒳 Y₁ G β ε cr Hinner Hreal D) (hD : D.third = c₁)
    (hsh : ∀ x ∈ (𝔖₁).Y, x ∈ siteNbhd hole (10 * C.L ^ mc * C.L ^ hₛ) → S₂ x ≤ sh)
    (h₂in : h𝒳.IsSecondArgument hL 𝔫 R s ν Y₃ Y₂ z Zr Z t τ₀ tΛ ϑbox e₃ ς B g₀ 𝔄 A k₃)
    (hsub' : Y₂ ⊆ Y₃)
    (hF : ℓ.IsSecondBoxes P 𝒳 Y₂ ((1 + ν.βd) / 2) tΛ Z.base.toConfig h₀ v A₀)
    (hbase : IsBaseRep 𝔖₃ 𝔫.cubeTest.hG ν.βd τ₀ ((U₃).extend 1).toConfig B.form B.config)
    (hβ₀ : 0 < β) (hβd : β ≤ ν.βd) (hd' : ν.βd ≤ 1)
    (ht₀ : 0 ≤ t) (he₃ : 0 ≤ e₃) (hτ₀ : 0 ≤ τ₀) (htΛ : 0 ≤ tΛ) (hϑ : 0 ≤ ϑbox)
    (hcβ : 0 ≤ Cβ β) (hc₂₈ : 0 ≤ C₂₈) (hω : 0 ≤ ωh) (hδn : 0 ≤ δn) (hsh₀ : 0 ≤ sh)
    (heps : ε ≤ κ * r₀) (hκ : 7 * κ ≤ K₀) (hcoeff : 1 + Cfl + Cβ β + 1200 * (C₂₈ + 1) ≤ K₀)
    (hsize : K₀ * ϑ₅ ≤ 1 / 3100000)
    (hstageB : ∀ X ∈ 𝒳, X ⊆ Y₁ → stage X)
    (hKE : 0 ≤ KE) (hdist : ∀ X ∈ 𝒳, ∀ x, 0 ≤ DX X x)
    (hdj : ∀ X ∈ 𝒳, ∀ x, ∀ j < n, 0 ≤ dj X x j)
    (hmax : 0 ≤ δmax) (hδ' : ∀ j < n, δ' j ≤ δmax)
    (hqE : ∀ X ∈ 𝒳, X ⊆ Y₁ → KE * (P.depth + 1) * (δn + δmax) + ω X ≤ qE)
    (hKK : 451800 * K₀ ≤ 68 * K) (hKK' : (1 + κχ) * (KE + 1) ≤ 68 * K)
    (hK : 2 ≤ K) (hς : 0 ≤ ς) (hm₂ : 0 ≤ m₂) (hq : 0 ≤ qE) (hH₀ : 0 ≤ Hmax)
    (hsmall : C.M * ς + m₂ + Hmax + r' + qE ≤ ϑ₅)
    (hlog : 68 * K * ϑ₅ ≤ (exists_bondRows_mem_lieC G).choose)
    (hs' : 68 * K * ϑ₅ ≤ 1 / 2048)
    (hHs : C.toScales.IsSmallForm ((𝔖₁).collarBonds n D₁) (1 / 2048) H)
    (ht : (2 + 4 * (68 * K)) * ϑ₅ ≤ ϑ) (hτ : τ₀ ≤ ϑ)
    (hcol : (𝔖₁).D'.HasCollar (𝔖₁).Y)
    (hB : (𝔖₁).IsFlowBase 𝔫.cubeTest.hG ν U₁ M.centre τ₀ B₁)
    (hkX : ∀ x ∈ (𝔖₁).X, k₂ x ∈ G.carrier ⊔ G.complexified)
    (hH : ∀ b ∈ bondsIn (𝔖₁).X, A.form₁ b.1 b.2 ∈ G.lieC)
    (hm : ∀ x ∈ (𝔖₁).plusSites, 𝔪₂ x ≤ m₂)
    (hboundary : ∀ x ∈ (𝔖₁).Y, (𝔖₁).unitNormOn ((𝔖₁).boundarySites n D₁) ν.rate
      V₁ H x ≤ Hmax)
    (hmaps : (𝔖₁).AreLinkMaps n D₁ 𝔫.cubeTest.hr 𝔫.cubeTest.hG ν ϑcol ϑf ϑ Cl Cfl cg Cβ U₁ M)
    (hc : (𝔖₁).IsLinkCentre 𝔫.cubeTest.hr 𝔫.cubeTest.hG ν ϑf U₁ ref₁ Zc)
    (hmT : 2 ≤ C.mT) (hU : IsReferenceField 𝔖₁ 𝔫.cubeTest.hG t U₁)
    (ht' : t ≤ radius)
    (hmove : (1 + Cfl * ϑcol) * τ₀ + Cfl * ϑcol ≤ radius)
    {Z₃ : MinimiserCentre G C.toScales} {K₁ ς₃ : ℝ} (hzbox : z = 𝒵.box)
    (hfirst : h𝒳.IsFirstOutput hL 𝔫 R s ν Y₃ Y₂ 𝒵.box Z₃ Z Wp Cfl Cl e K₁ ϑbox τ₀ ς₃ B 𝔄 A h₀ y₃ k₃)
    (hf : ∀ X, ∀ hX : X ∈ 𝒳, X ⊆ Y₁ → ∀ i hi, i < n → ∀ b ∈ (h𝒳 X hX).boxBonds hL i hi,
      (f X).box i b ∈ G.lie ∧ ‖(f X).box i b‖ ≤ δn)
    (hbox' : ϑbox ≤ (boxRadius).choose)
    (hloc : (loc).HasCollar supp) (ha₀ : 0 ≤ ν.a₀v) (hz : 0 ≤ Z.bound)
    (hp : Z.HasSmallPolydisc ν.a₀v (thirdAverageRadius 𝔫.cubeTest.hr 𝔫.cubeTest.hG C.L))
    (hdef : (loc).IsMinimiserAtDefined 𝔫.cubeTest.hG supp ν.a₀v Z₁ V)
    (hsupp₁ : (𝔖₁).Y ⊆ supp) (hWp : (𝔖₂).Y ⊆ Wp) (hc₂ : (𝔖₂).D'.HasCollar (𝔖₂).Y)
    (hh : h = ℓ.secondPairTransform P 𝒳 𝔫 R s z v A k₃)
    (hk : ∀ y, k₂ y = h (bc (𝔖₂).D'.toDomSeq y) * υ (bc (𝔖₂).D'.toDomSeq y) * (g₂ y)⁻¹)
    {r : ℝ} {L eMc : ℕ} {Km : MinimiserConstants G r L} {Kd : BackgroundFieldNumbers}
    {hr : G.IsLogRadius r} {hG : G.LieInput} {c₉ B₈ ε₀ : ℝ} {Wn : GField G (C.cellNum n)}
    (hZ : ∀ X, ∀ hX : X ∈ 𝒳, X ⊆ Y₁ → h𝒳.IsLabelCentreAt hL 𝔫 R hX 𝒵 f Km Kd c₉ B₈ ε₀ Wn)
    (h𝔫 : 𝔫.MinimiserSetting Km hr hG eMc)
    (hν : 0 ≤ 𝔫.cubeTest.a₀v) (hν' : 𝔫.cubeTest.a₀v ≤ rad)
    (hcd : Kd.Cd * (2 * P.aStar) ≤ rad) (hB₆ : Kd.B₆ * (Kd.Cd * (2 * P.aStar)) ≤ rad)
    (hx : ∀ X, ∀ hX : X ∈ 𝒳, X ⊆ Y₁ → (h𝒳 X hX).IsLabelDataDefined hL 𝔫 (𝒵.label X)
      ((h𝒳 X hX).lastStageData hL 𝔫 (C.complexAverages U n)
        (boxPairReferenceAt ℓ P X 𝔫 (R X) s (𝒵.box X) (C.complexAverages U n))
        (f X).box (f X).old.toComplex) ((f X).starForms ℓ X))
    {T : Type*} {Q Qℝ : Set T} {u : T} {W : T → Config N C.size}
    {c : Finset (C.pi n ℓ.ord_le).Idx → T → Config N C.size}
    {a : Finset (C.pi n ℓ.ord_le).Idx → T → Form1 N C.size}
    {k : Finset (C.pi n ℓ.ord_le).Idx → T → Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    (hu : u ∈ Q) (hw : W u = W₂) (hR : P.depth + 2 ≤ C.R n)
    (hval : ∀ X, ∀ hX : X ∈ 𝒳, X ⊆ Y₁ → IsStageFrameValues G ℓ P 𝒳 X Q Qℝ (c X) W (a X) (k X) ∧
      c X u = h𝒳.labelConfig hL 𝔫 R s hX 𝒵 U f ∧ a X u = aX X ∧ k X u = kX X)
    (hχK : 2 + 16 * κχ ≤ 68 * K)
    {σ₂ ϑ₂ : ℝ} (hσ : 0 ≤ σ₂) (hS : ∀ x ∈ (𝔖₂).Y, S₂ x ≤ σ₂)
    (hsource : t + τ₀ + σ₂ ≤ ϑ₂) (h₂ : ϑ₂ ≤ 1)
    (h₂' : (1 + 2 * Cfl) * ϑ₂ ≤ min (disc).choose (1 / 1024)) (h₅ : ϑ₅ ≤ (disc).choose)
    (ha : ∀ X ∈ 𝒳, ∀ c ∈ bondsIn ((C.pi n ℓ.ord_le).unionSites X), aX X c.1 c.2 ∈ G.lieC)
    (heX : ∀ X ∈ 𝒳, ∀ x ∈ detB ℓ.toDomainSeq.toDomSeq, eX X x ∈ G.complexified)
    (hc₃ : (𝔖₃).D'.HasCollar D₃)
    (hU₃ : IsReferenceField 𝔖₃ 𝔫.cubeTest.hG t U₃)
    (ht₃ : t ≤ regAvgSmallConst G 𝔫.cubeTest.r C.L)
    (hax : ∀ y ∈ (𝔖₃).X, ∀ m < (𝔖₃).D.toDomSeq.sc y,
      (TransportRule.mean C.toScales 𝔫.cubeTest.hr 𝔫.cubeTest.hG).chainStep 𝔫.cubeTest.hr
        ((U₃).extend 1) m y = 1)
    (hg₀ : ∀ y ∈ (𝔖₁).Y, ‖(g₀ y : Mat) - 1‖ ≤ ς)
    (hGc : G.carrier ≤ G.complexified)
    (hg : 0 ≤ cg) (hg' : cg ≤ K₀) (htcol : 0 ≤ ϑcol) (hgcol : cg * ϑcol ≤ 1 / 4)
    (hvar : tΛ ≤ (variation).choose) (hvar' : 4 * (variation).choose_spec.choose ≤ K)
    (hK' : coeff * (KE + 1) ≤ K) (hKp : avgCoeff * (10 * (512 * K₀)) ≤ K)
    (hst : K * ϑ₅ ≤ radius) (hsurf : K * ϑ₅ ≤ (avgBounds).choose)
    (hsize' : K * ϑ₅ ≤ 1 / 1024)
    (hres : EqOnBondsIn (𝔖₁).Y c₁ ((𝔖₁).D'.minimiserAt 𝔫.cubeTest.hG (𝔖₁).Y Zc rows)) :
    EqOnBondsIn (𝔖₁).Y c₁ ((expMul (C.spacing 0 : ℂ) (M.eval τ₀ size₁ J₁).field B.config).gauge
      (h𝒳.thirdGauge hL 𝔫 Y₁ M.move M.exponent M.factor M.gauge J₁ u₁)) ∧
    (∀ z ∈ (𝔖₁).Y,
      unitNorm V₁ (M.eval τ₀ size₁ J₁).field ((𝔖₁).D.spacingAt z) z ≤
        2 * Cfl * (𝔪₂ z + (𝔖₁).weightedUnitNorm ν.rate V₁ inner₁ z +
          Cl * (𝔖₁).unitNormOn ((𝔖₁).boundarySites n D₁) ν.rate V₁ H z +
            (𝔖₁).dataNorm ν.rate (J₁).exponent z)) ∧
    (∀ μ x, x ∉ siteNbhd hole (8 * C.L ^ mc * C.L ^ hₛ) → (∀ X ∈ 𝒳, χ X x = 0) →
      (inner₁) μ x = 0) ∧
    (∀ x ∈ (𝔖₁).Y, x ∈ near₉ → unitNorm Z.base.toConfig inner₁ ((𝔖₁).D.spacingAt x) x +
      (𝔖₁).unitHolder β Z.base.toConfig inner₁ x ≤ 68 * K * r') ∧
    (∀ X ∈ 𝒳, ∀ x ∈ (𝔖₁).Y, χ X x ≠ 0 →
      unitNorm Z.base.toConfig inner₁ ((𝔖₁).D.spacingAt x) x +
        (𝔖₁).unitHolder β Z.base.toConfig inner₁ x ≤ 68 * K *
          (fieldCost X x + (𝔖₁).unitHolder β Z.base.toConfig (aX X) x)) ∧
    (∀ i hi b, ¬ h𝒳.IsThirdExponentBond hL χ i hi b → (E₁) i b.1 b.2 = 0) ∧
    (∀ i hi, ∀ b ∈ (𝔖₁).D'.layerBonds i hi, b ∈ C.bondsWithin i hi (𝔖₁).Y →
      h𝒳.IsThirdExponentBond hL χ i hi b → (∀ X ∈ 𝒳, ∀ z ∈ C.bondCells hi b, χ X z = 0) →
      ‖(E₁) i b.1 b.2‖ ≤ 68 * K *
        (if b ∈ C.bondsMeeting i hi near₉ then r' else ς * C.spacing i / C.spacing n + δn)) ∧
    (∀ i hi, ∀ b ∈ (𝔖₁).D'.layerBonds i hi, b ∈ C.bondsWithin i hi (𝔖₁).Y →
      h𝒳.IsThirdExponentBond hL χ i hi b → ∀ X ∈ 𝒳, (∃ z ∈ C.bondCells hi b, χ X z ≠ 0) →
      ∀ r p : ℝ, 0 ≤ r → 0 ≤ p → (∀ x ∈ C.bondCells hi b, fieldCost X x ≤ r) →
      (∀ u ∈ ({b.2, b.2 + unit _ b.1} : Finset (Site (C.cellNum i))),
        (∀ z ∈ (C.cells i hi).sites u, χ X z = 0) →
        KE * (δn + (old).spacingAt ((C.cells i hi).centre u) / C.spacing n *
          Real.exp (-(1 / 2) * ν.rate * DX X ((C.cells i hi).centre u)) * ϑbox +
          P.depth * δmax) + ω X ≤ p) →
      ‖(E₁) i b.1 b.2‖ ≤ 68 * max (coeff * r) p) ∧
    (∀ x, (ref₁) x ∈ G.carrier) ∧
    (∀ x ∈ (𝔖₁).Y, (u₁ * (ref₁)⁻¹) (bc (𝔖₁).D'.toDomSeq x) ∈ G.complexified ∧
      ‖((u₁ * (ref₁)⁻¹) (bc (𝔖₁).D'.toDomSeq x) : Mat) - 1‖ ≤ 68 * K * (ς + m₂ + r') + qE) ∧
    (∀ b ∈ bondsIn K₂, (F₁).field b.1 b.2 ∈ G.lieC ∧
      (c₁) b.1 b.2 = ((expMul (C.spacing 0 : ℂ) (F₁).field 1).gauge (F₁).gauge) b.1 b.2) ∧
    (∀ x ∈ K₂, (F₁).gauge x ∈ G.complexified ∧
      unitNorm 1 (F₁).field (C.spacing hₛ) x + ‖((F₁).gauge x : Mat) - 1‖ ≤ 68 * K * r₀) ∧
    EqOnBondsIn (D₁ ∩ strip) ((W₁).gauge v) (expMul (C.spacing 0 : ℂ) (F₁).field 1) := by
  obtain ⟨-, hχ, hsupp, hone, hφ, hdiff⟩ :=
    (exists_third_stage_cutoffs ℓ P 𝒳 Y₁ hL).choose_spec
  exact H₂out.third_configuration_cells
    hA hY hY₂ h1 hn hM hsub h₁₂ h₂₃ hδ hC hCl he hχ₂ hI hD hsh h₂in hsub' hF hbase hβ₀ hβd hd'
    ht₀ he₃ hτ₀ htΛ hϑ hcβ hc₂₈ hω hδn hsh₀ heps hκ hcoeff hsize hstageB hdiff hKE hdist hdj
    hmax hδ' hqE (by positivity) hKK hKK' hsupp hone hK hς hm₂ hq hH₀ hsmall hlog hs' hHs ht hτ
    hcol hB hkX hH hm hboundary hmaps hc hmT hU ht' hmove hzbox hfirst hf hbox' hloc ha₀ hz hp hdef
    hsupp₁ hWp hc₂ hh hk hZ h𝔫 hν hν' hcd hB₆ hx hu hw hR hval
    (fun X hx x _ _ ↦ hφ X hx x) hχK hσ hS hsource h₂ h₂' h₅ hχ ha heX
    hc₃ hU₃ ht₃ hax hg₀ hGc hg hg' htcol hgcol hvar hvar' hK' hKp hst hsurf hsize' hres

end CoreLean.WilsonLoop.Label.AreSmallOld
