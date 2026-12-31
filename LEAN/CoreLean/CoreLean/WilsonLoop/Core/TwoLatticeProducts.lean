module

public import CoreLean.WilsonLoop.Core.MeanDivergence
public import CoreLean.WilsonLoop.Core.CurlAverageTranspose
public import CoreLean.WilsonLoop.Lattice.ConfigHol
public import CoreLean.WilsonLoop.Core.EnlargeCount

/-!
# Local products on two lattices

## Main definitions

`ProductShift` and `localFormProduct` describe the same list of terms on either lattice.
`IsUnitStencil` specifies the lift at the trivial field by its real weights.

## Main statements

`norm_Q2step_sub_one_le` bounds the error of dropping transports.
`exists_localFormProduct_tensor` compares the products for any lift with the
stated bounds at and near the identity.

## Implementation notes

Work with extensions by zero for the fine data and by one for the field. The domain
of comparison is the set of bonds where the coarse product is defined.
The submodule can be either the complexified algebra over the reals or its real form.

## References

Supplement `lem:two-lattice-products`, `eq:local-form-product`, `eq:two-form-average`,
`lem:form-lift` and `eq:tensor-form`.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open MultiscaleAverages LatticePaths BlockPaths RegularAverages Blocks

variable {N h m k j : ℕ} {ι : Type*} [Fintype ι]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "A" => nn h m k (j + 1)
local notation "B" => nn h m k j
local notation "L" => (2 * h + 1 : ℕ)
local notation "l" => ((2 * h + 1 : ℕ) : ℝ)

/-- One triple of Supplement `eq:local-form-product`, with the offset measured
in units of the lattice on which it is evaluated. -/
structure ProductShift where
  μ : Fin 4
  ν : Fin 4
  κ : Fin 4
  ne : ν ≠ κ
  d : Fin 4 → ℤ
  bound : ∀ i, |d i| ≤ 1

/-- Supplement `eq:local-form-product`. A finite family allows repeated triples. -/
def localFormProduct {n : ℕ} (s : ι → ProductShift) (c : ι → Site n → Mat →ₗ[ℝ] Mat)
    (R : Form2 N n) : Form1 N n := fun μ x ↦
  ∑ i with (s i).μ = μ, c i x (R (s i).ν (s i).κ (ofs x (s i).d))

/-- Unit-field weights of a direction-preserving lift (Supplement
`lem:two-lattice-products`, `eq:lift-defect`). Distances are in fine lattice units. -/
structure IsUnitStencil (w : Fin 4 → Site B → Site A → ℝ) : Prop where
  mass (μ b) : ∑ y, w μ b y = 1
  variation (μ b) : ∑ y, |w μ b y| ≤ 2 * l
  range (μ b y) : w μ b y ≠ 0 → dinf b (up h m k j y) ≤ 3 * L

/-- The lift which repeats values on each block is a unit stencil
(Supplement `lem:two-lattice-products`). -/
theorem isUnitStencil_blockIndex (hj : j < k) :
    IsUnitStencil (h := h) (m := m) (fun _ b y ↦ if blockIndex hj b = y then 1 else 0) := by
  constructor
  · intros
    simp
  · intros
    simp only [apply_ite abs, abs_one, abs_zero, sum_ite_eq, mem_univ, ↓reduceIte]
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) h]
  · intro μ b y hy
    obtain rfl : blockIndex hj b = y := by by_contra hn; simp [hn] at hy
    obtain ⟨x, hx⟩ := exists_eq_ofs_blockIndex hj b
    calc
      _ = dinf (ofs (up h m k j (blockIndex hj b)) (offP h x))
          (up h m k j (blockIndex hj b)) := congrArg (dinf · _) hx
      _ ≤ 4 * h + 1 := by
        have hn := four_mul_add_two_le_nn h m k j hj
        refine RelativeAverage.dinf_le_of_inBoxB (κ := μ)
          (Or.inl (AxialReference.bm_ofs hn (offP_inM h x))) (Or.inl ?_)
        simpa only [ofs_zero] using AxialReference.bm_ofs
          (y := up h m k j (blockIndex hj b)) hn (v := 0) (fun _ ↦ by simp)
      _ ≤ _ := by omega

/-- One component of the unit transpose, including the volume ratio
(Supplement `lem:two-lattice-products`). -/
def unitTranspose (w : Fin 4 → Site B → Site A → ℝ) (μ : Fin 4) (f : Site B → Mat)
    (y : Site A) : Mat := (l ^ 4)⁻¹ • ∑ b, w μ b y • f b

variable {C D η r ε : ℝ} {V : Submodule ℝ (Matrix (Fin N) (Fin N) ℂ)}
  {w : Fin 4 → Site (nn h m k j) → Site (nn h m k (j + 1)) → ℝ}

/-- A `2`-form average is compared term by term with the image of another one
(Supplement `eq:two-form-average`). -/
theorem norm_Q2step_sub_map_le (U U' : Config N B) (F F' : Form2 N B)
    (f : Mat →ₗ[ℝ] Mat) (μ ν : Fin 4) (y : Site A) (hD : 0 ≤ D)
    (hd : ∀ x : Pts h, ∀ a < L, ∀ b < L, ∀ z,
      z = ofs (up h m k j y) (offP h x) + a • unit B μ + b • unit B ν →
      ‖Ad (uG U (up h m k j y) h z) (F μ ν z) -
        f (Ad (uG U' (up h m k j y) h z) (F' μ ν z))‖ ≤ D) :
    ‖Q2step h m k j U F μ ν y - f (Q2step h m k j U' F' μ ν y)‖ ≤ D := by
  simp only [Q2step_apply, meanTransport, ← Nat.cast_pow, map_inv_natCast_smul f ℂ ℂ,
    map_sum, ← smul_sub, ← sum_sub_distrib]
  rw [norm_smul, norm_inv, Complex.norm_natCast, Nat.cast_pow,
    inv_mul_le_iff₀ (by positivity)]
  exact norm_card_inv_smul_sum_le hD fun x a ha b hb ↦ hd x a ha b hb _ rfl

/-- The axial paths of `Q2step` have at most `4L` bonds (Supplement `eq:two-form-average`). -/
theorem length_square_path_le (hj : j < k) (y : Site B) {μ ν : Fin 4}
    (hne : μ ≠ ν) (x : Pts h) {a b : ℕ} (ha : a < L) (hb : b < L) :
    (stair y (AxialReference.rep y h
      (ofs y (offP h x) + a • unit B μ + b • unit B ν)) [0, 1, 2, 3] 0).length ≤ 4 * L := by
  let v := offP h x + Pi.single μ (a : ℤ) + Pi.single ν (b : ℤ)
  have hbox : LatticePaths.InBox (loD h) (hiD h μ ν) v := by
    simpa [v] using sq_inD rfl hne (offP_inM h x) ha hb
      (a := 0) (b := 0) le_rfl zero_le_one le_rfl zero_le_one
  have hn := four_mul_add_two_le_nn h m k j hj
  have hv (i : Fin 4) : -(h : ℤ) ≤ v i ∧ v i ≤ (B : ℤ) - 1 - h := by
    obtain ⟨hl, hu⟩ := hbox i
    unfold loD at hl
    unfold hiD at hu
    split at hu <;> omega
  rw [← ofs_sq, AxialReference.rep_ofs y h hv, length_stair]
  have small (i : Fin 4) : (offP h x i).natAbs ≤ h := by
    have := offP_inM h x i
    omega
  have bound (i : Fin 4) : (v i).natAbs ≤
      h + (if i = μ then a else 0) + (if i = ν then b else 0) := by
    have := small i
    simp only [v, Pi.add_apply, Pi.single_apply]
    split_ifs <;> omega
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have cost (i : Fin 4) (t : ℕ) :
      (if 0 = i then t else 0) + (if 1 = i then t else 0) +
      (if 2 = i then t else 0) + (if 3 = i then t else 0) = t := by
    fin_cases i <;> simp
  have hc := cost μ a
  have hd := cost ν b
  have h₀ := bound 0
  have h₁ := bound 1
  have h₂ := bound 2
  have h₃ := bound 3
  omega

/-- Removing the transports costs at most `8r` times the size of the curvature,
where `r = α_f a₀/a_m` (Supplement `lem:two-lattice-products`, `eq:two-form-average`).
Uses the axial paths of `Q2step`, also of length at most `4L`. -/
theorem norm_Q2step_sub_one_le (hj : j < k) {U : Config N B} (hu : U.IsGaugeField)
    (hr : 0 ≤ r) (hU : ∀ μ x, ‖(U μ x : Mat) - 1‖ ≤ r / l)
    (F : Form2 N B) {μ ν : Fin 4} (hne : μ ≠ ν) (y : Site A)
    (hD : 0 ≤ D) (hf : ∀ z, ‖F μ ν z‖ ≤ D) :
    ‖Q2step h m k j U F μ ν y - Q2step h m k j 1 F μ ν y‖ ≤ 8 * r * D := by
  refine norm_Q2step_sub_map_le U 1 F F LinearMap.id μ ν y (by positivity) ?_
  rintro x a ha b hb _ rfl
  let z := ofs (up h m k j y) (offP h x) + a • unit B μ + b • unit B ν
  let γ := stair (up h m k j y) (AxialReference.rep (up h m k j y) h z) [0, 1, 2, 3] 0
  have len : (4 * l)⁻¹ * ((γ.map U.val).length : ℝ) ≤ 1 := by
    rw [List.length_map, inv_mul_le_iff₀ (by positivity), mul_one]
    exact_mod_cast length_square_path_le hj (up h m k j y) hne x ha hb
  have luv : ∀ W ∈ γ.map U.val, IsU W ∧ ‖(W : Mat) - 1‖ ≤ 4 * r * (4 * l)⁻¹ := by
    intro W hw
    obtain ⟨t, _, rfl⟩ := List.mem_map.mp hw
    refine ⟨val_isU hu t, ?_⟩
    rw [show 4 * r * (4 * l)⁻¹ = r / l by field_simp]
    unfold Config.val
    split
    · exact hU _ _
    · rw [norm_inv_sub_one' (hu _ _)]
      exact hU _ _
  have ht := TensorDivergence.norm_Ad_list_prod_sub_le luv (by positivity)
    (by positivity) (le_refl 1) len (F μ ν z) (F μ ν z)
  simp only [sub_self, norm_zero, zero_add, Real.rpow_one] at ht
  simp only [LinearMap.id_apply, uG, Config.hol_one, Ad_one]
  refine ht.trans ((mul_le_of_le_one_right (by positivity) len).trans ?_)
  rw [show (2 : ℝ) * (4 * r) = 8 * r by ring]
  exact mul_le_mul_of_nonneg_left (hf z) (by positivity)

/-- The scalar flow from the two equal-mass rows (Supplement `lem:two-lattice-products`).
The second row is the mean over the `L²` inverse shifts of `pair0_Q2stepT`.
Only fine corners within six coarse spacings of the edge can contribute. -/
theorem IsUnitStencil.exists_flow (hw : IsUnitStencil w) (hj : j < k) (s : ProductShift) :
    ∃ a : Site B → Fin 4 → Site A → ℝ,
      (∀ z ρ y, |a z ρ y| ≤ 2 * l + 1) ∧
      (∀ z ρ y, a z ρ y ≠ 0 → dinf z (up h m k j y) ≤ 6 * L) ∧
      ∀ (N : ℕ) (X : Site B → Matrix (Fin N) (Fin N) ℂ) y,
        unitTranspose w s.μ (fun b ↦ X (ofs b s.d)) y -
            Q2step h m k j 1 (fun _ _ ↦ X) s.ν s.κ (ofs y s.d) =
          (l ^ 4)⁻¹ • ∑ ρ, ∑ z, (a z ρ (y - unit A ρ) - a z ρ y) • X z := by
  -- Reindex the translates by their fine first corners, then project the paths
  -- in the radius-five box to the coarse torus.
  have _ := @pair0_Q2stepT
  have _ := @exists_sum_smul_sub_sum_smul_eq_sum_dfw.{0}
  have _ := @sum_mul_meanDifference_eq_sum_mul_dbw.{0}
  sorry

/-- The two means for a single plane after freezing the coefficient at the fine bond
(Supplement `lem:two-lattice-products`). The tensor constant is `(13L)⁴(2L+1)/L⁴`. -/
theorem IsUnitStencil.exists_tensor (hw : IsUnitStencil w) (hj : j < k) (s : ProductShift)
    (hε : 0 < ε) (X : Site B → Mat) (hD : 0 ≤ D) (hx : ∀ z, X z ∈ V ∧ ‖X z‖ ≤ D) :
    ∃ Y : Fin 4 → Site A → Mat,
      (∀ ρ z, Y ρ z ∈ V ∧ ‖Y ρ z‖ ≤ 13 ^ 4 * (2 * l + 1) * D * ε) ∧
      ∀ y, unitTranspose w s.μ (fun b ↦ X (ofs b s.d)) y -
          Q2step h m k j 1 (fun _ _ ↦ X) s.ν s.κ (ofs y s.d) =
        ∑ ρ, Dbw ε 1 ρ (Y ρ) y := by
  obtain ⟨a, ha, hn, he⟩ := hw.exists_flow hj s
  refine ⟨fun ρ y ↦ ε • (l ^ 4)⁻¹ • ∑ z, a z ρ y • X z, ?_, ?_⟩
  · intro ρ y
    refine ⟨V.smul_mem _ (V.smul_mem _ (V.sum_mem fun z _ ↦ V.smul_mem _ (hx z).1)), ?_⟩
    let cells := Cubes.enlargeIter (6 * L) {up h m k j y}
    have hcard : (#cells : ℝ) ≤ (13 * l) ^ 4 := by
      have hcount : #cells ≤ (13 * L) ^ 4 := by
        refine (Cubes.card_enlargeIter_le_two_mul_add_one _ _).trans ?_
        rw [card_singleton, mul_one]
        exact Nat.pow_le_pow_left (by omega) _
      exact_mod_cast hcount
    rw [norm_smul, norm_smul, Real.norm_of_nonneg hε.le, Real.norm_of_nonneg (by positivity)]
    calc
      _ ≤ ε * ((l ^ 4)⁻¹ * ((13 * l) ^ 4 * ((2 * l + 1) * D))) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (norm_sum_le_of_support_subset hcard (by positivity) ?_ ?_) (by positivity)) hε.le
        · intro z _
          rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_mul (ha z ρ y) (hx z).2 (norm_nonneg _) (by positivity)
        · intro z _ hz
          have hz' : a z ρ y = 0 := by
            by_contra hne
            exact hz (Cubes.mem_enlargeIter.mpr ⟨_, mem_singleton_self _,
              Cubes.near_iff'.mpr (dinf_le_iff.mp (hn z ρ y hne))⟩)
          rw [hz', zero_smul]
      _ = _ := by field_simp
  · intro y
    rw [he N X y, smul_sum]
    refine sum_congr rfl fun ρ _ ↦ ?_
    simp only [Dbw, Config.val_one, Ad_one, ← Complex.ofReal_inv, Complex.coe_smul,
      sub_smul, sum_sub_distrib, ← smul_sub, inv_smul_smul₀ hε.ne']

private theorem Q2step_one_mem (F : Form2 N B) (μ ν : Fin 4) (y : Site A)
    (hf : ∀ z, F μ ν z ∈ V) : Q2step h m k j 1 F μ ν y ∈ V := by
  simp only [Q2step_apply, meanTransport, uG, Config.hol_one, Ad_one,
    ← Complex.ofReal_natCast, ← Complex.ofReal_pow, ← Complex.ofReal_inv, Complex.coe_smul]
  exact V.smul_mem _ (V.smul_mem _ (V.sum_mem fun _ _ ↦ V.sum_mem fun _ _ ↦
    V.sum_mem fun _ _ ↦ hf _))

private theorem norm_sum_le_card_mul {E : Type*} [NormedAddCommGroup E] {f : ι → E}
    (t : Finset ι) (hD : 0 ≤ D) (hf : ∀ i ∈ t, ‖f i‖ ≤ D) :
    ‖∑ i ∈ t, f i‖ ≤ Fintype.card ι * D := by
  exact norm_sum_le_of_support_subset (t := univ) (by simp) hD hf fun i _ hi ↦
    (hi (mem_univ i)).elim

private theorem norm_frozen_sub_le (hj : j < k) {U : Config N B} (hu : U.IsGaugeField)
    (hr : 0 ≤ r) (hU : ∀ μ x, ‖(U μ x : Mat) - 1‖ ≤ r / l)
    (hC : 0 ≤ C) (hD : 0 ≤ D) (hη : 0 ≤ η) (R : Form2 N B) {μ ν : Fin 4} (hne : μ ≠ ν)
    (y : Site A) (X : Site B → Mat) (c : Mat →ₗ[ℝ] Mat) (Z : Mat)
    (hR : ∀ z, R μ ν z ∈ V ∧ ‖R μ ν z‖ ≤ D)
    (hc : ∀ W ∈ V, ‖c W‖ ≤ C * ‖W‖)
    (hZ : Z ∈ V ∧ ‖Z - Q2step h m k j U R μ ν y‖ ≤ η * D)
    (he : ∀ z, PlaqIn (boxR (up h m k j y) (loD h) (hiD h μ ν)) μ ν z →
      ‖X z - c (R μ ν z)‖ ≤ η * C * ‖R μ ν z‖) :
    ‖Q2step h m k j 1 (fun _ _ ↦ X) μ ν y - c Z‖ ≤ (2 * η + 8 * r) * (C * D) := by
  have h₁ : ‖Q2step h m k j 1 (fun _ _ ↦ X) μ ν y - c (Q2step h m k j 1 R μ ν y)‖ ≤
      η * C * D := by
    refine norm_Q2step_sub_map_le _ _ _ _ _ _ _ _ (by positivity) ?_
    rintro x a ha b hb z rfl
    simp only [uG, Config.hol_one, Ad_one]
    exact (he _ (plaqIn_translate hne (offP_inM h x) ha hb)).trans
      (mul_le_mul_of_nonneg_left (hR _).2 (by positivity))
  have h₂ := norm_add_le_of_le hZ.2
    (norm_Q2step_sub_one_le hj hu hr hU R hne y hD fun z ↦ (hR z).2)
  rw [sub_add_sub_cancel] at h₂
  have h₃ := (hc _ (V.sub_mem hZ.1 (Q2step_one_mem R μ ν y fun z ↦ (hR z).1))).trans
    (mul_le_mul_of_nonneg_left h₂ hC)
  rw [map_sub, norm_sub_rev] at h₃
  have bound := norm_add_le_of_le h₁ h₃
  rw [sub_add_sub_cancel] at bound
  exact bound.trans_eq (by ring)

/-- Supplement `lem:two-lattice-products` in unscaled norms, for any transpose `T`
preserving the value space with unit stencil `w` and perturbation constant `K`.
Take `C = B_c/a_m`, `D = B_R/a_m²`, `ε = a₀`, `r = α_f a₀/a_m`. The comparison
of coefficients is needed only for the translates read at the specified bonds.
The two bounds give the common constant `max (13⁴(2L+1)) (K+8)` for nonnegative `K`. -/
theorem exists_localFormProduct_tensor (hj : j < k) (hw : IsUnitStencil w)
    (hε : 0 < ε) (hr : 0 ≤ r) (hC : 0 ≤ C) (hD : 0 ≤ D) (hη : 0 ≤ η)
    (s : ι → ProductShift) (S : Fin 4 → Set (Site A))
    (c : ι → Site A → Mat →ₗ[ℝ] Mat) (d : ι → Site B → Mat →ₗ[ℝ] Mat)
    (F : Form2 N A) (R : Form2 N B) {U : Config N B} (hu : U.IsGaugeField)
    (hU : ∀ μ x, ‖(U μ x : Mat) - 1‖ ≤ r / l)
    (hR : ∀ i z, R (s i).ν (s i).κ z ∈ V ∧ ‖R (s i).ν (s i).κ z‖ ≤ D)
    (hF : ∀ i y, y ∈ S (s i).μ → F (s i).ν (s i).κ (ofs y (s i).d) ∈ V ∧
      ‖F (s i).ν (s i).κ (ofs y (s i).d) -
        Q2step h m k j U R (s i).ν (s i).κ (ofs y (s i).d)‖ ≤ η * D)
    (hc : ∀ i y, y ∈ S (s i).μ → ∀ Z ∈ V, c i y Z ∈ V ∧ ‖c i y Z‖ ≤ C * ‖Z‖)
    (hd : ∀ i b, ∀ Z ∈ V, d i b Z ∈ V ∧ ‖d i b Z‖ ≤ C * ‖Z‖)
    (he : ∀ i y, y ∈ S (s i).μ → ∀ z,
      PlaqIn (boxR (up h m k j (ofs y (s i).d)) (loD h) (hiD h (s i).ν (s i).κ))
        (s i).ν (s i).κ z → ∀ Z ∈ V, ‖d i (ofs z (-(s i).d)) Z - c i y Z‖ ≤ η * C * ‖Z‖)
    (T : Form1 N B → Form1 N A) (K : ℝ)
    (hT : ∀ μ y, y ∈ S μ → ∀ (g : Form1 N B) (M : ℝ), 0 ≤ M →
      (∀ ν b, g ν b ∈ V) → (∀ ν b, dinf b (up h m k j y) ≤ 2 * L → ‖g ν b‖ ≤ M) →
      T g μ y ∈ V ∧ ‖T g μ y - unitTranspose w μ (g μ) y‖ ≤ K * r * M) :
    ∃ (Y : Form2 N A) (p : Form1 N A),
      (∀ ρ μ z, Y ρ μ z ∈ V ∧
        ‖Y ρ μ z‖ ≤ Fintype.card ι * (13 ^ 4 * (2 * l + 1) * (C * D) * ε)) ∧
      ∀ μ y, y ∈ S μ →
        T (localFormProduct s d R) μ y - localFormProduct s c F μ y =
          (∑ ρ, Dbw ε 1 ρ (Y ρ μ) y) + p μ y ∧
        p μ y ∈ V ∧ ‖p μ y‖ ≤ Fintype.card ι * (C * D) * (2 * η + (K + 8) * r) := by
  let X (i : ι) (z : Site B) := d i (ofs z (-(s i).d)) (R (s i).ν (s i).κ z)
  have hx (i : ι) (z : Site B) : X i z ∈ V ∧ ‖X i z‖ ≤ C * D := by
    obtain ⟨hv, hn⟩ := hd i (ofs z (-(s i).d)) _ (hR i z).1
    exact ⟨hv, hn.trans (mul_le_mul_of_nonneg_left (hR i z).2 hC)⟩
  choose Y hY eq using fun i ↦ hw.exists_tensor hj (s i) hε (X i) (mul_nonneg hC hD) (hx i)
  let t (μ : Fin 4) := univ.filter fun i ↦ (s i).μ = μ
  let g := localFormProduct s d R
  let q (i : ι) (y : Site A) :=
    Q2step h m k j 1 (fun _ _ ↦ X i) (s i).ν (s i).κ (ofs y (s i).d)
  let Z : Form2 N A := fun ρ μ y ↦ ∑ i ∈ t μ, Y i ρ y
  refine ⟨Z, fun μ y ↦ (T g μ y - unitTranspose w μ (g μ) y) +
    ((∑ i ∈ t μ, q i y) - localFormProduct s c F μ y), ?_, ?_⟩
  · intro ρ μ z
    exact ⟨V.sum_mem fun i _ ↦ (hY i ρ z).1,
      norm_sum_le_card_mul _ (by positivity) fun i _ ↦ (hY i ρ z).2⟩
  intro μ y hy
  have gs (ν : Fin 4) (b : Site B) : g ν b = ∑ i ∈ t ν, X i (ofs b (s i).d) := by
    simp only [g, localFormProduct, X, LatticePaths.ofs_ofs, add_neg_cancel, ofs_zero, t]
  have gv (ν b) : g ν b ∈ V := by
    rw [gs]
    exact V.sum_mem fun i _ ↦ (hx i _).1
  obtain ⟨hv, ht⟩ := hT μ y hy g (Fintype.card ι * (C * D)) (by positivity) gv
    fun ν b _ ↦ by
      rw [gs]
      exact norm_sum_le_card_mul _ (by positivity) fun i _ ↦ (hx i _).2
  have hs (i) (hi : i ∈ t μ) : (s i).μ = μ := (mem_filter.mp hi).2
  have hym (i) (hi : i ∈ t μ) : y ∈ S (s i).μ := by rwa [hs i hi]
  refine ⟨?_, ?_, ?_⟩
  · have delta : unitTranspose w μ (g μ) y - (∑ i ∈ t μ, q i y) =
        ∑ ρ, Dbw ε 1 ρ (Z ρ μ) y := by
      have hsum := sum_congr (s₁ := t μ) rfl fun i _ ↦ eq i y
      simp only [unitTranspose, sum_sub_distrib] at hsum
      rw [sum_comm (s := t μ) (t := univ) (f := fun i ρ ↦ Dbw ε 1 ρ (Y i ρ) y)] at hsum
      unfold unitTranspose
      simp only [gs, smul_sum]
      rw [sum_comm (s := univ) (t := t μ)]
      refine Eq.trans ?_ (hsum.trans ?_)
      · unfold q
        congr 1
        exact sum_congr rfl fun i hi ↦ by rw [hs i hi, smul_sum]
      · simp only [Z, Dbw, Config.val_one, Ad_one, ← sum_sub_distrib, smul_sum]
    simp only [← delta]
    rw [← add_assoc, add_comm (_ - _), sub_add_sub_cancel, sub_add_sub_cancel]
  · refine V.add_mem (V.sub_mem hv (V.smul_mem _ (V.sum_mem fun b _ ↦
      V.smul_mem _ (gv μ b)))) (V.sub_mem ?_ ?_)
    · exact V.sum_mem fun i _ ↦ Q2step_one_mem _ _ _ _ fun z ↦ (hx i z).1
    · exact V.sum_mem fun i hi ↦ (hc i y (hym i hi) _ (hF i y (hym i hi)).1).1
  · simp only [localFormProduct, t, ← sum_sub_distrib]
    refine (norm_add_le_of_le ht (norm_sum_le_card_mul (t μ)
      (D := (2 * η + 8 * r) * (C * D)) (by positivity) ?_)).trans_eq (by ring)
    intro i hi
    have hy' := hym i hi
    exact norm_frozen_sub_le hj hu hr hU hC hD hη R (s i).ne _ (X i) (c i y) _ (hR i)
      (fun W hW ↦ (hc i y hy' W hW).2) (hF i y hy') fun z hz ↦ he i y hy' z hz _ (hR i z).1

end CoreLean.WilsonLoop
