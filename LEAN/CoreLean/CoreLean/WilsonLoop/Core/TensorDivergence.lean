module

public import CoreLean.LocalDerivative
public import CoreLean.WilsonLoop.Core.DivergenceForm
public import CoreLean.WilsonLoop.Core.FreeHodge
public import CoreLean.WilsonLoop.Core.TensorPartition
public import CoreLean.WilsonLoop.GaugeGroup.AdUnitary

/-!
# Divergences of small tensors on one cell and on a domain

## Main definitions

`CutoffPair` describes the two functions used on one cell. `CellBound` controls a
component and its transported Hölder differences. `SecondEntryForms.IsFormFrom`
records the equation and value spaces at all bonds starting in the domain.

## Main statements

* `exists_covariantForms_of_tensor` combines two product rules with the free Hodge estimate.
* `norm_pairing_le` uses finite sums, independently of the propagator.
* `exists_forms_of_tensorDivergence` asks for both the equation and the remainder
  bound even at bonds leaving the domain. The partition and summation reduce it to
  `exists_cellForms_of_tensorFrame`, where the descent to the torus remains open.

## Implementation notes

`covDfw` and `covDbw` use an arbitrary bond field on the cover.
The coarse spacing on the cover is one. The first cutoff need only have bounded
differences on the stencils being tested. The torus statement uses physical units.

## References

Supplement `lem:tensor-divergence`, `eq:tensor-form` and Core `def:local-divergence-form`.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open LatticePaths

local notation "Λ" => (Fin 4 → ℤ)

variable {ε κ B η α β : ℝ} {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

namespace TensorDivergence

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {χ : Λ → ℝ} {x : Λ} {M : ℝ}

private theorem norm_cutoff_le {t : ℝ} (ht : ‖t‖ ≤ 1) (y : V) : ‖t • y‖ ≤ ‖y‖ :=
  (norm_smul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) ht)

/-- The shifted product terms in the first cutoff (Supplement `lem:tensor-divergence`). -/
def tensorRemainder (ε : ℝ) (χ : Λ → ℝ) (s : Finset (Fin 4)) (T : Fin 4 → Λ → V)
    (p : V) (x : Λ) : V :=
  χ x • p - ∑ i ∈ s, dbw ε i χ x • T i (x - e4 i)

/-- Backward product rule with the shifted tensor value, including the error bound
(Supplement `lem:tensor-divergence`). -/
theorem cutoff_tensor (s : Finset (Fin 4)) (T : Fin 4 → Λ → V) (p : V)
    (hc : ‖χ x‖ ≤ 1) (hd : ∀ i ∈ s, ‖dbw ε i χ x‖ ≤ κ)
    (hT : ∀ i ∈ s, ‖T i (x - e4 i)‖ ≤ M) :
    χ x • ((∑ i ∈ s, dbw ε i (T i) x) + p) =
        (∑ i ∈ s, dbw ε i (χ • T i) x) + tensorRemainder ε χ s T p x ∧
      ‖tensorRemainder ε χ s T p x‖ ≤ ‖p‖ + s.card * (κ * M) := by
  unfold tensorRemainder
  constructor
  · have e (i : Fin 4) : dbw ε i (χ • T i) x =
        χ x • dbw ε i (T i) x + dbw ε i χ x • T i (x - e4 i) := by
      simp only [dbw, Pi.smul_apply', smul_eq_mul]
      module
    simp only [e, sum_add_distrib, smul_add, smul_sum]
    abel
  · refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · exact norm_cutoff_le hc _
    refine (norm_sum_le_of_le s (n := fun _ ↦ κ * M) ?_).trans_eq (by simp [nsmul_eq_mul])
    intro i hi
    exact (norm_smul_le _ _).trans (mul_le_mul (hd i hi) (hT i hi)
      (norm_nonneg _) ((norm_nonneg _).trans (hd i hi)))

/-- The second cutoff also contributes a forward difference of the cutoff times
the shifted zero-form (Supplement `lem:tensor-divergence`). -/
def formRemainder (ε : ℝ) (θ : Λ → ℝ) (μ : Fin 4) (K : Fin 4 → Fin 4 → Λ → V)
    (ψ : Λ → V) (p : V) (x : Λ) : V :=
  tensorRemainder ε θ (univ.erase μ) (fun i ↦ K i μ) p x - dfw ε μ θ x • ψ (x + e4 μ)

/-- Second cutoff of `D*K + Dψ + p = χg` (Supplement `lem:tensor-divergence`).
Here `θ` is one wherever `χ` is nonzero. There are three backward errors and one
forward error. With `K = freeCurl ε X`, `ψ = freeDiv ε X`, take `A = 2D`, `P = 4D`
for a bound `D` of the differences of `X`. -/
theorem cutoff_forms (μ : Fin 4) (K : Fin 4 → Fin 4 → Λ → V) (ψ : Λ → V) (p g : V)
    {θ : Λ → ℝ} {A P : ℝ} (hθ : χ x ≠ 0 → θ x = 1) (hc : ‖θ x‖ ≤ 1)
    (hd : ∀ i, ‖dbw ε i θ x‖ ≤ κ) (hf : ‖dfw ε μ θ x‖ ≤ κ)
    (hK : ∀ i ≠ μ, ‖K i μ (x - e4 i)‖ ≤ A) (hψ : ‖ψ (x + e4 μ)‖ ≤ P)
    (he : χ x • g = freeDs2 ε K μ x + dfw ε μ ψ x + p) :
    χ x • g = freeDs2 ε (fun i j ↦ θ • K i j) μ x + dfw ε μ (θ • ψ) x +
        formRemainder ε θ μ K ψ p x ∧
      ‖formRemainder ε θ μ K ψ p x‖ ≤ ‖p‖ + 3 * (κ * A) + κ * P := by
  obtain ⟨hr, hb⟩ := cutoff_tensor (univ.erase μ) (fun i ↦ K i μ) p hc (fun i _ ↦ hd i)
    (fun i hi ↦ hK i (mem_erase.mp hi).1)
  unfold formRemainder
  constructor
  · have e : dfw ε μ (θ • ψ) x = θ x • dfw ε μ ψ x + dfw ε μ θ x • ψ (x + e4 μ) := by
      simp only [dfw, Pi.smul_apply', smul_eq_mul]
      module
    have hfix : χ x • g = θ x • (χ x • g) := by
      by_cases h : χ x = 0
      · simp [h]
      simp [hθ h]
    rw [hfix, he, freeDs2_eq_sum_erase, freeDs2_eq_sum_erase, e,
      add_right_comm _ (dfw ε μ ψ x), smul_add, hr]
    abel
  · refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · simpa [card_erase_of_mem] using hb
    exact (norm_smul_le _ _).trans (mul_le_mul hf hψ (norm_nonneg _)
      ((norm_nonneg _).trans hf))

/-- Cost of replacing a flat difference by a transported one, in either orientation
(Supplement `lem:tensor-divergence`). -/
theorem norm_ad_error_le {W : GLN} (hu : IsU W) (hw : ‖(W : Mat) - 1‖ ≤ α * ε)
    (hε : 0 < ε) (Z : Mat) : ‖ε⁻¹ • (Ad W Z - Z)‖ ≤ 2 * α * ‖Z‖ := by
  have h := norm_Ad_sub_Ad_le hu IsU.one Z
  rw [Ad_one, Units.val_one] at h
  rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  calc
    _ ≤ ε⁻¹ * (2 * (α * ε) * ‖Z‖) := by
      refine mul_le_mul_of_nonneg_left (h.trans ?_) (by positivity)
      gcongr
    _ = _ := by field_simp

/-- Covariant forward difference for an arbitrary bond field on the cover
(Core `eq:forward-difference`, Supplement `lem:tensor-divergence`). -/
def covDfw (ε : ℝ) (U : Fin 4 → Λ → GLN) (μ : Fin 4) (f : Λ → Mat) (x : Λ) : Mat :=
  ε⁻¹ • (Ad (U μ x) (f (x + e4 μ)) - f x)

/-- Covariant backward difference on the cover (Core `eq:backward-difference`).
The positive bond starts one step before the evaluation site. -/
def covDbw (ε : ℝ) (U : Fin 4 → Λ → GLN) (μ : Fin 4) (f : Λ → Mat) (x : Λ) : Mat :=
  ε⁻¹ • (Ad (U μ (x - e4 μ))⁻¹ (f (x - e4 μ)) - f x)

/-- The backward transport correction in Supplement `lem:tensor-divergence`. -/
theorem covDbw_eq_dbw_add (ε : ℝ) (U : Fin 4 → Λ → GLN) (i : Fin 4) (f : Λ → Mat) (x : Λ) :
    covDbw ε U i f x = dbw ε i f x +
      ε⁻¹ • (Ad (U i (x - e4 i))⁻¹ (f (x - e4 i)) - f (x - e4 i)) := by
  rw [covDbw, dbw, ← smul_add]
  congr 1
  abel

/-- The forward transport correction in Supplement `lem:tensor-divergence` (ii). -/
theorem norm_covDfw_sub_dfw_le {U : Fin 4 → Λ → GLN} {i : Fin 4}
    (hu : IsU (U i x)) (hw : ‖(U i x : Mat) - 1‖ ≤ α * ε) (hε : 0 < ε) (f : Λ → Mat) :
    ‖covDfw ε U i f x - dfw ε i f x‖ ≤ 2 * α * ‖f (x + e4 i)‖ := by
  rw [covDfw, dfw, ← smul_sub, sub_sub_sub_cancel_right]
  exact norm_ad_error_le hu hw hε _

variable {n : ℕ} [NeZero n]

/-- Projection of a backward step in Supplement `lem:tensor-divergence`. -/
theorem ofs_sub_e4 (z : Λ) (i : Fin 4) :
    ofs (0 : Site n) (z - e4 i) = ofs 0 z - unit n i := by
  rw [eq_sub_iff_add_eq, ← ofs_add_single_one, sub_add_cancel]

omit [NeZero n] in
/-- Read Core `def:differences` (i) through a lift respecting the forward bond.
For `cubeLift`, the hypotheses are `ofs_cubeLift` and `cubeLift_add_unit`. -/
theorem D0_lift (ε : ℝ) (U : Config N n) (ψ : Λ → Mat) (l : Site n → Λ)
    (y : Site n) (μ : Fin 4) (hy : ofs 0 (l y) = y)
    (hl : l (y + unit n μ) = l y + e4 μ) :
    D0 ε U (ψ ∘ l) μ y = covDfw ε (fun i z ↦ U i (ofs 0 z)) μ ψ (l y) := by
  simp only [D0, Dfw, Function.comp_apply, covDfw, hy, hl, ← Complex.ofReal_inv,
    Complex.coe_smul]

/-- Read Core `def:differences` (ii) through a lift respecting the three backward bonds
in Supplement `lem:tensor-divergence`. -/
theorem Ds2_lift (ε : ℝ) (U : Config N n) (K : Fin 4 → Fin 4 → Λ → Mat)
    (l : Site n → Λ) (y : Site n) (μ : Fin 4) (hy : ofs 0 (l y) = y)
    (hl : ∀ i ≠ μ, l (y - unit n i) = l y - e4 i) :
    Ds2 ε U (fun i j ↦ K i j ∘ l) μ y =
      ∑ i, if i ≠ μ then covDbw ε (fun j z ↦ U j (ofs 0 z)) i (K i μ) (l y) else 0 := by
  refine sum_congr rfl fun i _ ↦ ?_
  split_ifs with hi
  · simp only [Dbw, Config.val, Bool.false_eq_true, ↓reduceIte, Function.comp_apply,
      hl i hi, covDbw, ofs_sub_e4, hy, ← Complex.ofReal_inv, Complex.coe_smul]
  · rfl

/-- Summation by parts on the cover for a finitely supported source column
(Supplement `lem:tensor-divergence` (ii)). -/
theorem sum_mul_dbw (s : Finset Λ) (φ T : Λ → Mat) (i : Fin 4) (ε : ℝ)
    (hs : ∀ x, T x ≠ 0 → x ∈ s ∧ x + e4 i ∈ s) :
    ∑ x ∈ s, φ x * dbw ε i T x = ∑ x ∈ s, dfw ε i φ x * T x := by
  simp only [dbw, dfw, mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul,
    ← smul_sum, sum_sub_distrib]
  congr 2
  refine sum_bij_ne_zero (fun x _ _ ↦ x - e4 i) ?_ ?_ ?_ ?_
  · exact fun x _ h ↦ (hs _ (right_ne_zero_of_mul h)).1
  · exact fun _ _ _ _ _ _ h ↦ sub_left_injective h
  · intro y _ hy
    refine ⟨y + e4 i, (hs _ (right_ne_zero_of_mul hy)).2, ?_, add_sub_cancel_right _ _⟩
    simpa using hy
  · intro x _ _
    rw [sub_add_cancel]

/-- Supplement `lem:tensor-divergence` (ii), one cell and one component, before
multiplication by the volume element. Only the support of the cutoff and its forward
neighbours need be summed. The covariant gradient is in the frame of this cell. -/
theorem norm_pairing_le [NeZero N] (s : Finset Λ) (φ g p : Λ → Mat)
    (T : Fin 4 → Λ → Mat) (U : Fin 4 → Λ → GLN) (hε : 0 < ε) (hB : 0 ≤ B)
    (hs : ∀ x, χ x ≠ 0 → x ∈ s ∧ ∀ i, x + e4 i ∈ s)
    (hc : ∀ x ∈ s, ‖χ x‖ ≤ 1) (hd : ∀ x ∈ s, ∀ i, ‖dbw ε i χ x‖ ≤ κ)
    (hu : ∀ x ∈ s, ∀ i, IsU (U i x) ∧ ‖(U i x : Mat) - 1‖ ≤ α * ε)
    (hT : ∀ i x, ‖T i x‖ ≤ B * ε) (hp : ∀ x ∈ s, ‖p x‖ ≤ B * η)
    (he : ∀ x, χ x ≠ 0 → g x = freeDiv ε T x + p x) :
    ‖∑ x ∈ s, ntr (φ x * (χ x • g x))‖ ≤
      ∑ x ∈ s, ((∑ i, (‖covDfw ε U i φ x‖ +
        2 * α * ‖φ (x + e4 i)‖) * (B * ε)) +
        ‖φ x‖ * (B * η + 4 * (κ * (B * ε)))) := by
  have hcut (x) (hx : x ∈ s) := cutoff_tensor univ T (p x) (hc x hx)
    (fun i _ ↦ hd x hx i) (fun i _ ↦ hT i (x - e4 i))
  let r := fun x ↦ tensorRemainder ε χ univ T (p x) x
  have eq : ∑ x ∈ s, φ x * (χ x • g x) =
      ∑ x ∈ s, ((∑ i, dfw ε i φ x * (χ • T i) x) + φ x * r x) := by
    have h (x) (hx : x ∈ s) : χ x • g x =
        (∑ i, dbw ε i (χ • T i) x) + r x := by
      rw [← (hcut x hx).1]
      by_cases hχ : χ x = 0
      · simp [hχ]
      rw [he x hχ, freeDiv]
    rw [sum_congr rfl (fun x hx ↦ congrArg (φ x * ·) (h x hx))]
    simp only [mul_add, Finset.mul_sum, sum_add_distrib]
    rw [sum_comm, sum_comm (s := s)]
    congr 1
    refine sum_congr rfl fun i _ ↦ sum_mul_dbw s φ (χ • T i) i ε fun x hx ↦ ?_
    have hχ : χ x ≠ 0 := fun hz ↦ hx (by simp [hz])
    exact ⟨(hs _ hχ).1, (hs _ hχ).2 i⟩
  rw [← ntr_sum, eq]
  refine (norm_ntr_le_opNorm _).trans (norm_sum_le_of_le _ fun x hx ↦ ?_)
  refine (norm_add_le _ _).trans (add_le_add (norm_sum_le_of_le _ fun i _ ↦ ?_) ?_)
  · refine (norm_mul_le _ _).trans (le_trans (b := ‖dfw ε i φ x‖ * (B * ε))
      (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)) ?_)
    · exact (norm_cutoff_le (hc x hx) _).trans (hT i x)
    · have h := norm_covDfw_sub_dfw_le (hu x hx i).1 (hu x hx i).2 hε φ
      exact mul_le_mul_of_nonneg_right ((norm_le_norm_add_norm_sub _ _).trans
        (add_le_add le_rfl h)) (by positivity)
  · refine (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    refine (hcut x hx).2.trans ?_
    simpa using add_le_add (hp x hx) (le_refl (4 * (κ * (B * ε))))

/-- Supplement `lem:tensor-divergence`, transport along a shortest path. The list is of
the oriented bond variables themselves. Only its length and the bond bounds matter. -/
theorem norm_Ad_list_prod_sub_le {γ : List GLN} (hγ : ∀ W ∈ γ, IsU W ∧ ‖(W : Mat) - 1‖ ≤ α * ε)
    (hα : 0 ≤ α) (hε : 0 ≤ ε) (hβ : β ≤ 1) (hd : ε * γ.length ≤ 1) (Z Y : Mat) :
    ‖Ad γ.prod Z - Y‖ ≤ ‖Z - Y‖ + 2 * α * ‖Z‖ * (ε * γ.length) ^ β := by
  have h : IsU γ.prod ∧ ‖(γ.prod : Mat) - 1‖ ≤ γ.length * (α * ε) := by
    clear hd
    induction γ with
    | nil => exact ⟨IsU.one, by simp⟩
    | cons W γ ih =>
      obtain ⟨hw, hw'⟩ := hγ W List.mem_cons_self
      obtain ⟨hu, hu'⟩ := ih fun V hV ↦ hγ V (List.mem_cons_of_mem _ hV)
      rw [List.prod_cons, List.length_cons, Nat.cast_succ, add_mul, one_mul, add_comm]
      exact ⟨hw.mul hu, (norm_mul_sub_one_le hw).trans (add_le_add hw' hu')⟩
  have hp := Real.self_le_rpow_of_le_one (by positivity) hd hβ
  have ha := norm_Ad_sub_Ad_le h.1 IsU.one Z
  rw [Ad_one, Units.val_one] at ha
  rw [add_comm]
  refine (norm_sub_le_norm_sub_add_norm_sub _ Z _).trans (add_le_add_left ?_ _)
  calc
    _ ≤ 2 * (γ.length * (α * ε)) * ‖Z‖ := ha.trans (by gcongr; exact h.2)
    _ = 2 * α * ‖Z‖ * (ε * γ.length) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hp (by positivity)

/-- Supplement `lem:tensor-divergence`, the four corrections to the remainder at a
single bond. The three backward bonds and the forward bond are read from `U`.
The subspace must be preserved by these transports, as are both Lie algebras. -/
theorem covariant_forms (S : Submodule ℝ Mat) (μ : Fin 4) (K : Fin 4 → Fin 4 → Λ → S) (ψ : Λ → S)
    (p : S) (g : Mat) (U : Fin 4 → Λ → GLN) {A P : ℝ}
    (hα : 0 ≤ α) (hε : 0 < ε)
    (hu : IsU (U μ x) ∧ ‖(U μ x : Mat) - 1‖ ≤ α * ε ∧ ∀ Z ∈ S, Ad (U μ x) Z ∈ S)
    (hw : ∀ i ≠ μ, IsU (U i (x - e4 i))⁻¹ ∧
      ‖(↑((U i (x - e4 i))⁻¹ : GLN) : Mat) - 1‖ ≤ α * ε ∧
      ∀ Z ∈ S, Ad (U i (x - e4 i))⁻¹ Z ∈ S)
    (hK : ∀ i ≠ μ, ‖K i μ (x - e4 i)‖ ≤ A) (hψ : ‖ψ (x + e4 μ)‖ ≤ P)
    (he : g = ↑(freeDs2 ε K μ x + dfw ε μ ψ x + p : S)) :
    ∃ r : S, g = (∑ i, if i ≠ μ then covDbw ε U i (fun z ↦ K i μ z) x else 0) +
      covDfw ε U μ (fun z ↦ ψ z) x + (r : Mat) ∧
      ‖r‖ ≤ ‖p‖ + 3 * (2 * α * A) + 2 * α * P := by
  let E := fun i ↦ ε⁻¹ • (Ad (U i (x - e4 i))⁻¹ (K i μ (x - e4 i)) - (K i μ (x - e4 i) : Mat))
  let F := ε⁻¹ • (Ad (U μ x) (ψ (x + e4 μ)) - (ψ (x + e4 μ) : Mat))
  let s := univ.erase μ
  have hE : ∑ i ∈ s, E i ∈ S := S.sum_mem fun i hi ↦ S.smul_mem _
    (S.sub_mem ((hw i (mem_erase.mp hi).1).2.2 _ (K i μ _).property) (K i μ _).property)
  have hF : F ∈ S := S.smul_mem _ (S.sub_mem (hu.2.2 _ (ψ _).property) (ψ _).property)
  refine ⟨p - ⟨_, hE⟩ - ⟨_, hF⟩, ?_, ?_⟩
  · rw [he, freeDs2_eq_sum_erase, ← sum_filter, filter_ne']
    simp only [covDbw_eq_dbw_add, sum_add_distrib, Submodule.coe_sub, Submodule.coe_add,
      Submodule.coe_sum, F, E, covDfw, dbw, dfw, Submodule.coe_smul, smul_sub, s]
    abel
  · have hsum : ‖∑ i ∈ s, E i‖ ≤ 3 * (2 * α * A) := by
      refine (norm_sum_le_of_le _ (n := fun _ ↦ 2 * α * A) ?_).trans_eq
        (by simp [s, card_erase_of_mem, nsmul_eq_mul])
      intro i hi
      have h := (mem_erase.mp hi).1
      exact (norm_ad_error_le (hw i h).1 (hw i h).2.1 hε _).trans
        (mul_le_mul_of_nonneg_left (hK i h) (by positivity))
    refine (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
      (add_le_add le_rfl hsum)) ?_)
    exact (norm_ad_error_le hu.1 hu.2.1 hε _).trans (mul_le_mul_of_nonneg_left hψ (by positivity))

/-- The two numbers for a component in Supplement `lem:tensor-divergence`, in the unit
`aⱼ`. The list may be any list of small transports of the length of a shortest path. -/
def CellBound (ε β α D : ℝ) (f : Λ → Mat) : Prop :=
  (∀ x, ‖f x‖ ≤ D) ∧ ∀ x z, ε * l1 z ≤ 1 → ∀ γ : List GLN, (γ.length : ℝ) = l1 z →
    (∀ W ∈ γ, IsU W ∧ ‖(W : Mat) - 1‖ ≤ α * ε) →
      ‖Ad γ.prod (f (x + z)) - f x‖ ≤ D * (ε * l1 z) ^ β

/-- The second cutoff and shortest-path transports cost `κ + 2α` times the supremum
in the Hölder bound (Supplement `lem:tensor-divergence`). -/
theorem cellBound_cutoff {S : Submodule ℝ Mat} {f : Λ → S} {D : ℝ}
    (hε : 0 < ε) (hβ : β ≤ 1) (hα : 0 ≤ α) (hκ : 0 ≤ κ)
    (hc : ∀ x, ‖χ x‖ ≤ 1) (hd : ∀ i x, ‖dfw ε i χ x‖ ≤ κ)
    (hs : ∀ x, ‖f x‖ ≤ M) (hh : ∀ x z, ‖f (x + z) - f x‖ ≤ M * (ε * l1 z) ^ β)
    (hD : (1 + κ + 2 * α) * M ≤ D) :
    CellBound (N := N) ε β α D (fun x ↦ (χ • f) x) := by
  have hM := (norm_nonneg _).trans (hs 0)
  have h (x) : ‖(χ • f) x‖ ≤ M := (norm_cutoff_le (hc x) _).trans (hs x)
  refine ⟨fun x ↦ (h x).trans ((le_mul_of_one_le_left hM (by linarith)).trans hD), ?_⟩
  intro x z hz γ hl hγ
  have ht := norm_Ad_list_prod_sub_le hγ hα hε.le hβ (by rwa [hl])
    ((χ • f) (x + z)) ((χ • f) x)
  rw [hl, ← Submodule.coe_sub] at ht
  have := l1_nonneg z
  have hd₀ := mul_nonneg hε.le (l1_nonneg z)
  have he : (χ • f) (x + z) - (χ • f) x =
      χ x • (f (x + z) - f x) + (χ (x + z) - χ x) • f (x + z) := by
    simp only [Pi.smul_apply', smul_sub, sub_smul]
    abel
  refine ht.trans (le_trans ?_ (mul_le_mul_of_nonneg_right hD (Real.rpow_nonneg hd₀ _)))
  rw [he]
  refine (add_le_add (norm_add_le _ _) le_rfl).trans ?_
  simp only [Submodule.norm_coe, norm_smul]
  have hlip := (norm_sub_le_l1 hε hd x z).trans
    (mul_le_mul_of_nonneg_right (Real.self_le_rpow_of_le_one hd₀ hz hβ) hκ)
  calc
    _ ≤ 1 * (M * (ε * l1 z) ^ β) + ((ε * l1 z) ^ β * κ) * M +
        2 * α * M * (ε * l1 z) ^ β := by
      gcongr
      · exact hc x
      · exact hh x z
      · exact hs _
      · exact h _
    _ = _ := by ring

/-- The two cutoffs of one cell (Supplement `lem:tensor-divergence`). The backward
differences of `χ` are tested only on `Ω`. The bounds for `θ` hold on the whole cover. -/
structure CutoffPair (ε : ℝ) (Ω : Set Λ) where
  /-- The weight applied to the tensor. -/
  χ : Λ → ℝ
  /-- The cutoff applied to the two forms. -/
  θ : Λ → ℝ
  /-- Bound for backward differences of the weight on the patch. -/
  κ : ℝ
  /-- Global bound for forward differences of the second cutoff. -/
  κ₁ : ℝ
  κ_nonneg : 0 ≤ κ
  κ₁_nonneg : 0 ≤ κ₁
  norm_χ_le : ∀ x, ‖χ x‖ ≤ 1
  norm_dbw_le : ∀ x ∈ Ω, ∀ i, ‖dbw ε i χ x‖ ≤ κ
  norm_θ_le : ∀ x, ‖θ x‖ ≤ 1
  θ_eq_one : ∀ x, χ x ≠ 0 → θ x = 1
  norm_dfw_le : ∀ i x, ‖dfw ε i θ x‖ ≤ κ₁

variable {Ω : Set Λ}

/-- Common bound for the five sizes of one cell in coarse units
(Supplement `lem:tensor-divergence`). -/
def tensorDivConst (c : CutoffPair ε Ω) (α β B η : ℝ) : ℝ :=
  (8 + 4 * c.κ + (80 * c.κ₁ + 160) * CS β) * (1 + α) * B * (ε ^ (1 - β) + η)

/-- The constant absorbs both the transported Hölder bound and the sum of the
errors of the two cutoffs and four transports (Supplement `lem:tensor-divergence`). -/
theorem le_tensorDivConst (c : CutoffPair ε Ω) (hε : 0 < ε) (hε' : ε ≤ 1)
    (hβ : 0 < β) (hβ' : β < 1) (hα : 0 ≤ α) (hB : 0 ≤ B) (hη : 0 ≤ η)
    {d : ℝ} (hd : d = 8 * CS β * B * ε ^ (1 - β)) :
    (1 + c.κ₁ + 2 * α) * (4 * d) ≤ tensorDivConst c α β B η ∧
      8 * B * ε + (B * η + 4 * (c.κ * (B * ε))) +
        3 * (c.κ₁ * (2 * d)) + c.κ₁ * (4 * d) +
        3 * (2 * α * (2 * d)) + 2 * α * (4 * d) ≤ tensorDivConst c α β B η := by
  have hC := (LocalLaplacian.CS_pos hβ hβ').le
  have hκ := c.κ_nonneg
  have hκ₁ := c.κ₁_nonneg
  have hmesh := Real.self_le_rpow_of_le_one hε.le hε' (sub_le_self 1 hβ.le)
  refine ⟨?_, le_trans (b := 8 * B * ε ^ (1 - β) + (B * η + 4 * (c.κ * (B * ε ^ (1 - β)))) +
    3 * (c.κ₁ * (2 * d)) + c.κ₁ * (4 * d) + 3 * (2 * α * (2 * d)) + 2 * α * (4 * d))
    (by gcongr) ?_⟩
  all_goals
    rw [hd, tensorDivConst, ← sub_nonneg]
    ring_nf
    positivity

omit [NormedSpace ℝ V] in
private theorem norm_cell_remainder_le {X p q v r : V} {κ₁ d : ℝ}
    (hX : ‖X‖ ≤ 8 * B * ε) (hp : ‖p‖ ≤ B * η)
    (hq : ‖q‖ ≤ ‖p‖ + 4 * (κ * (B * ε)))
    (hv : ‖v‖ ≤ ‖X + q‖ + 3 * (κ₁ * (2 * d)) + κ₁ * (4 * d))
    (hr : ‖r‖ ≤ ‖v‖ + 3 * (2 * α * (2 * d)) + 2 * α * (4 * d)) :
    ‖r‖ ≤ 8 * B * ε + (B * η + 4 * (κ * (B * ε))) +
      3 * (κ₁ * (2 * d)) + κ₁ * (4 * d) + 3 * (2 * α * (2 * d)) + 2 * α * (4 * d) := by
  have hq' := hq.trans (add_le_add_left hp _)
  have hxq := (norm_add_le X q).trans (add_le_add hX hq')
  refine hr.trans ?_
  gcongr
  exact hv.trans (by gcongr)

/-- Supplement `lem:tensor-divergence`, one function of the partition, through the
covariant forms. Work in any invariant real subspace of the matrices (automatically
closed). Only the first cutoff can jump outside the stencils based in `Ω`. -/
theorem exists_covariantForms_of_tensor (S : Submodule ℝ Mat) (Ω : Set Λ)
    (U : Fin 4 → Λ → GLN) (g : Fin 4 → Λ → Mat) (T : Fin 4 → Fin 4 → Λ → S)
    (p : Fin 4 → Λ → S) (c : CutoffPair ε Ω)
    (hε : 0 < ε) (hε' : ε ≤ 1) (hβ : 0 < β) (hβ' : β < 1)
    (hα : 0 ≤ α) (hB : 0 ≤ B) (hη : 0 ≤ η)
    (hU : ∀ x ∈ Ω, ∀ i, ∀ W ∈ ({U i x, (U i (x - e4 i))⁻¹} : Set GLN),
      IsU W ∧ ‖(W : Mat) - 1‖ ≤ α * ε ∧ ∀ Z ∈ S, Ad W Z ∈ S)
    (hT : ∀ i μ x, ‖T i μ x‖ ≤ B * ε) (hp : ∀ μ x, x ∈ Ω → ‖p μ x‖ ≤ B * η)
    (he : ∀ μ x, x ∈ Ω → c.χ x ≠ 0 → g μ x = ↑(freeDiv ε (fun i ↦ T i μ) x + p μ x : S)) :
    ∃ (K : Fin 4 → Fin 4 → Λ → S) (ψ : Λ → S) (r : Fin 4 → Λ → S),
      (∀ i μ, K i μ = -K μ i) ∧ (∀ x, c.θ x = 0 → ψ x = 0 ∧ ∀ i μ, K i μ x = 0) ∧
      (∀ i μ, CellBound (N := N) ε β α (tensorDivConst c α β B η) (fun x ↦ K i μ x)) ∧
      CellBound (N := N) ε β α (tensorDivConst c α β B η) (fun x ↦ ψ x) ∧
      ∀ μ x, x ∈ Ω → ‖r μ x‖ ≤ tensorDivConst c α β B η ∧ c.χ x • g μ x =
        (∑ i, if i ≠ μ then covDbw ε U i (fun z ↦ K i μ z) x else 0) +
          covDfw ε U μ (fun z ↦ ψ z) x + (r μ x : Mat) := by
  obtain ⟨X, hX, hsup, hdif, hhol⟩ :=
    exists_divergenceForms_of_bounded (T := fun i μ ↦ c.χ • T i μ) hε hβ hβ'
      (fun i μ x ↦ (norm_cutoff_le (c.norm_χ_le x) _).trans (hT i μ x))
  let d := 8 * CS β * B * ε ^ (1 - β)
  have hK (i μ x) : ‖freeCurl ε X i μ x‖ ≤ 2 * d :=
    (norm_sub_le _ _).trans ((add_le_add (hdif true i μ x) (hdif true μ i x)).trans_eq
      (two_mul d).symm)
  have hψ (x) : ‖freeDiv ε X x‖ ≤ 4 * d :=
    (norm_sum_le_of_le univ (fun i _ ↦ hdif false i i x)).trans_eq (by simp [d, nsmul_eq_mul])
  have ht (x) (y : S) := norm_cutoff_le (c.norm_θ_le x) y
  let q := fun μ x ↦ tensorRemainder ε c.χ univ (fun i ↦ T i μ) (p μ x) x
  have hq (μ x) (hx : x ∈ Ω) := cutoff_tensor univ (fun i ↦ T i μ) (p μ x)
    (c.norm_χ_le x) (fun i _ ↦ c.norm_dbw_le x hx i) (fun i _ ↦ hT i μ _)
  let v := fun μ x ↦ formRemainder ε c.θ μ (freeCurl ε X) (freeDiv ε X) (X μ x + q μ x) x
  have hv (μ x) (hx : x ∈ Ω) :=
    cutoff_forms μ (freeCurl ε X) (freeDiv ε X) (X μ x + q μ x)
      (freeDiv ε (fun i ↦ T i μ) x + p μ x) (c.θ_eq_one x) (c.norm_θ_le x)
      (fun i ↦ by rw [dbw_eq_neg_dfw, norm_neg]; exact c.norm_dfw_le i _) (c.norm_dfw_le μ x)
      (fun i _ ↦ hK i μ _) (hψ _) (by
        rw [← add_assoc, ← hX μ x]
        exact (hq μ x hx).1)
  choose! r hr using fun μ x (hx : x ∈ Ω) ↦
    covariant_forms S μ (fun i j ↦ c.θ • freeCurl ε X i j) (c.θ • freeDiv ε X) (v μ x)
      (c.χ x • g μ x) U hα hε
      (hU x hx μ _ (Set.mem_insert _ _)) (fun i _ ↦ hU x hx i _ (by simp))
      (fun i _ ↦ (ht _ _).trans (hK i μ _)) ((ht _ _).trans (hψ _)) (by
        rw [← (hv μ x hx).1, Submodule.coe_smul]
        by_cases h : c.χ x = 0
        · simp [h]
        rw [he μ x hx h])
  obtain ⟨hD, hR⟩ := le_tensorDivConst c hε hε' hβ hβ' hα hB hη (d := d) rfl
  refine ⟨fun i μ ↦ c.θ • freeCurl ε X i μ, c.θ • freeDiv ε X, r, ?_, ?_, ?_, ?_, ?_⟩
  · intro i μ
    simp only [freeCurl_swap ε X i μ, smul_neg]
  · intro x hx
    simp [Pi.smul_apply', hx]
  · intro i μ
    refine cellBound_cutoff hε hβ'.le hα c.κ₁_nonneg c.norm_θ_le c.norm_dfw_le
      (hK i μ) ?_ (le_trans ?_ hD)
    · intro x z
      rw [freeCurl, freeCurl, sub_sub_sub_comm, mul_assoc, two_mul]
      exact (norm_sub_le _ _).trans (add_le_add (hhol true i μ _ _) (hhol true μ i _ _))
    · have hd : 0 ≤ d := (norm_nonneg _).trans (hdif true i μ 0)
      have hκ₁ := c.κ₁_nonneg
      gcongr
      norm_num
  · refine cellBound_cutoff hε hβ'.le hα c.κ₁_nonneg c.norm_θ_le c.norm_dfw_le hψ ?_ hD
    intro x z
    rw [freeDiv, freeDiv, ← sum_sub_distrib, mul_assoc]
    exact (norm_sum_le_of_le univ (fun i _ ↦ hhol false i i x z)).trans_eq
      (by simp [d, nsmul_eq_mul])
  · intro μ x hx
    have hq' := (hq μ x hx).2
    simp only [card_univ, Fintype.card_fin, Nat.cast_ofNat] at hq'
    exact ⟨(norm_cell_remainder_le (hsup μ x) (hp μ x hx) hq' (hv μ x hx).2
      (hr μ x hx).2).trans hR, (hr μ x hx).1⟩

end TensorDivergence

/-- The sites of `N(q)` in Supplement `lem:tensor-divergence` (iii). Only cells of the
domain are retained among those touching `q`, including `q` itself. -/
def CubeGrid.tensorPatch {n : ℕ} [NeZero n] (d : CubeGrid n) (X : Finset (Site n))
    (q : d.Idx) : Finset (Site n) :=
  d.unionSites (d.inner X ∩ Cubes.enlarge {q})

/-- Supplement `eq:tensor-form` on one patch, with the full tensor (no symmetry).
The values in `E` will be either real or complex Lie algebra elements. The frame is
only read in the one-site neighbourhood and can be extended by the identity. -/
def HasTensorFrame (G : GaugeGroup N) (E : Set Mat) {S : Scales} (j : ℕ)
    (V : Config N S.size) (g : Form1 N S.size) (Y : Finset (Site S.size)) (α B η : ℝ) : Prop :=
  ∃ (u : Site S.size → G.carrier) (T : Form2 N S.size) (p : Form1 N S.size),
    (∀ b ∈ bondsIn (siteNbhd Y 1),
      ‖(V.gauge (fun x ↦ u x) b.1 b.2 : Mat) - 1‖ ≤ α * S.spacing 0 / S.spacing j) ∧
    (∀ ρ μ x, T ρ μ x ∈ E ∧ S.spacing j ^ 3 * ‖T ρ μ x‖ ≤ B * S.spacing 0) ∧
    ∀ x ∈ Y, ∀ μ, p μ x ∈ E ∧ S.spacing j ^ 3 * ‖p μ x‖ ≤ B * η ∧
      Ad (u x) (g μ x) = Ds1 (S.spacing 0) 1 (fun ρ ↦ T ρ μ) x + p μ x

/-- Equation and value spaces in Supplement `lem:tensor-divergence` (iii) for every bond
starting in `X`. Backward values of `K` and forward values of `ψ` may lie in the outer
layer. `exists_forms_of_tensorDivergence` separately bounds `p` at all these first ends. -/
structure SecondEntryForms.IsFormFrom {n : ℕ} [NeZero n] (F : SecondEntryForms N n)
    (E : Set Mat) (a : ℂ) (V : Config N n) (X : Finset (Site n)) (g : Form1 N n) : Prop where
  K_mem : ∀ x ∈ siteNbhd X 1, ∀ μ ν, F.K μ ν x ∈ E
  K_antisymm : ∀ x ∈ siteNbhd X 1, ∀ μ ν, F.K ν μ x = -F.K μ ν x
  ψ_mem : ∀ x ∈ siteNbhd X 1, F.ψ x ∈ E
  p_mem : ∀ x ∈ X, ∀ μ, F.p μ x ∈ E
  /-- The equation holds even when the second end lies outside `X`. -/
  eq : ∀ x ∈ X, ∀ μ, g μ x = Ds2 a V F.K μ x + D0 a V F.ψ μ x + F.p μ x

/-- Restrict the equation of Supplement `lem:tensor-divergence` (iii) to the interior
bonds of Core `def:local-divergence-form`. No size bound is needed. -/
theorem SecondEntryForms.IsFormFrom.isFormOf {G : GaugeGroup N} {E : Set Mat}
    {n : ℕ} [NeZero n] {a : ℂ} {V : Config N n} {X : Finset (Site n)}
    {F : SecondEntryForms N n} {g : Form1 N n}
    (h : F.IsFormFrom E a V X g) (hE : E ⊆ G.lieC) :
    F.IsFormOf G a V X (fun b ↦ g b.val.1 b.val.2) := by
  have hm {b} (hb : b ∈ innerBondsIn X) := (mem_bondsIn.1 (innerBondsIn_subset_bondsIn X hb)).1
  exact {
    K_mem := fun _ _ _ hp ↦ hE (h.K_mem _ (subset_siteNbhd _ 1
      (plaqCorners_subset_iff.mp hp).1) _ _)
    K_antisymm := fun _ _ _ hp ↦ h.K_antisymm _ (subset_siteNbhd _ 1
      (plaqCorners_subset_iff.mp hp).1) _ _
    ψ_mem := fun _ hx ↦ hE (h.ψ_mem _ (subset_siteNbhd _ 1 hx))
    p_mem := fun _ hb ↦ hE (h.p_mem _ (hm hb) _)
    eq := fun _ hb ↦ h.eq _ (hm hb) _ }

/-- The common bound in Supplement `lem:tensor-divergence` (iii), with
`C_dv = 2²² (1 + C_S(β))` as in the proof. -/
def tensorDivergenceSize (S : Scales) (j : ℕ) (β α B η : ℝ) : ℝ :=
  2 ^ 22 * (1 + CS β) * (1 + α) * B * ((S.spacing 0 / S.spacing j) ^ (1 - β) + η)

namespace TensorDivergence

open CubeGrid Blocks

variable {n : ℕ} [NeZero n] {d : CubeGrid n} {X : Finset (Site n)} {q : d.Idx}

/-- The patch keeps only cells inside the domain (Supplement `lem:tensor-divergence`). -/
theorem tensorPatch_subset : d.tensorPatch X q ⊆ X :=
  (unionSites_mono inter_subset_left).trans (unionSites_inner_subset X)

/-- A site of the domain at most a cell side from `q` belongs to its patch
(Supplement `lem:tensor-divergence`). -/
theorem mem_tensorPatch_iff (hX : d.IsUnion X) {x : Site n} (hx : x ∈ X) :
    x ∈ d.tensorPatch X q ↔ d.cellDist q x ≤ d.side := by
  have h : d.cubeOf x ∈ d.inner X := mem_unionSites.1 (by rwa [hX.unionSites_inner])
  rw [tensorPatch, mem_unionSites, mem_inter, and_iff_right h, ← Cubes.enlargeIter_one,
    Cubes.mem_enlargeIter]
  simp only [mem_singleton, exists_eq_left]
  rw [show Cubes.Near 1 q (d.cubeOf x) ↔ Cubes.Near 1 (d.cubeOf x) q from
    ⟨Cubes.Near.symm, Cubes.Near.symm⟩, near_cubeOf_iff_dinf_centre_le, cellDist]
  omega

/-- Pull the two domain cutoffs to the cover. The backward difference is read
only above the patch (Supplement `lem:tensor-divergence`). -/
def domainCutoffs (hX : d.IsUnion X) (hs : 6 ≤ d.side) (hq : q ∈ d.inner X) :
    CutoffPair (d.side : ℝ)⁻¹ {z | ofs 0 z ∈ d.tensorPatch X q} where
  χ z := d.tensorPartition X q (ofs 0 z)
  θ z := d.tensorCutoff q (ofs 0 z)
  κ := 2 ^ 10
  κ₁ := 3
  κ_nonneg := by positivity
  κ₁_nonneg := by norm_num
  norm_χ_le z := norm_tensorPartition_le hq _
  norm_dbw_le z hz i := by
    have hx : ofs 0 z ∈ X := tensorPatch_subset hz
    have hy := dinf_sub_unit (ofs 0 z : Site n) i
    rw [dbw, ofs_sub_e4, inv_inv, norm_smul, Real.norm_natCast, Real.norm_eq_abs]
    exact (le_div_iff₀' (by exact_mod_cast d.side_pos : 0 < (d.side : ℝ))).1
      (abs_tensorPartition_sub_le hX hs hq (mem_siteNbhd.2 ⟨_, hx, hy⟩)
        (subset_siteNbhd _ 1 hx) hy)
  norm_θ_le z := by
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨le_min (by norm_num) (le_max_of_le_right (by norm_num)), min_le_left _ _⟩
  θ_eq_one _ := tensorCutoff_eq_one
  norm_dfw_le i z := by
    rw [dfw, ofs_add_single_one, inv_inv, norm_smul, Real.norm_natCast, Real.norm_eq_abs]
    refine (le_div_iff₀' (by exact_mod_cast d.side_pos : 0 < (d.side : ℝ))).1 ?_
    exact (abs_min_sub_min_le_max _ _ _ _).trans (max_le
      (by rw [sub_self, abs_zero]; positivity) (abs_tensorRamp_sub_le 2 q (dinf_add_unit _ i)))

/-- The sum can afford a factor six for pairs of separation at least a third
of a side, using the supremum at both ends (Supplement `lem:tensor-divergence`). -/
theorem six_mul_tensorDivConst_le {S : Scales} {j : ℕ} {hj : j ≤ S.k}
    {X : Finset (Site S.size)} {q : (S.cells j hj).Idx}
    (hX : (S.cells j hj).IsUnion X) (hs : 6 ≤ (S.cells j hj).side)
    (hq : q ∈ (S.cells j hj).inner X)
    (hβ : 0 < β) (hβ' : β < 1) (hα : 0 ≤ α) (hB : 0 ≤ B) (hη : 0 ≤ η) :
    6 * tensorDivConst (domainCutoffs hX hs hq) α β B η ≤
      tensorDivergenceSize S j β α B η / 162 := by
  have hc := LocalLaplacian.CS_pos hβ hβ'
  simp only [tensorDivConst, domainCutoffs, tensorDivergenceSize, S.spacing_div_spacing,
    Nat.cast_zero, zero_sub, zpow_neg, zpow_natCast, Scales.cells_side, Nat.cast_pow]
  rw [← mul_assoc, ← mul_assoc, ← mul_assoc]
  simp only [div_eq_mul_inv, mul_right_comm _ _ (162 : ℝ)⁻¹]
  gcongr ?_ * _ * _ * _
  linarith

/-- Componentwise sum for Supplement `lem:tensor-divergence`. -/
def sumForms {ι : Type*} (s : Finset ι) (F : ι → SecondEntryForms N n) : SecondEntryForms N n :=
  ⟨fun μ ν x ↦ ∑ i ∈ s, (F i).K μ ν x, fun x ↦ ∑ i ∈ s, (F i).ψ x,
    fun μ x ↦ ∑ i ∈ s, (F i).p μ x⟩

/-- Sum the five estimates of Core `eq:local-divergence-size` and the remainder
bound at every first end (Supplement `lem:tensor-divergence`). -/
theorem isOfSizeOn_sum {S : Scales} {j : ℕ} {γ : ℝ} {d : CubeGrid S.size}
    {X : Finset (Site S.size)} {V : Config N S.size} {F : d.Idx → SecondEntryForms N S.size}
    (hγ : 0 ≤ γ) (hsize : ∀ q ∈ d.inner X, (F q).IsOfSizeOn V X X j β (γ / 162))
    (hp : ∀ q ∈ d.inner X, ∀ x ∈ X, ∀ μ, S.spacing j ^ 3 * ‖(F q).p μ x‖ ≤ γ / 162)
    (hzero : ∀ q ∈ d.inner X, ∀ x ∈ X, q ∉ Cubes.enlarge {d.cubeOf x} →
      (F q).ψ x = 0 ∧ (∀ i μ, (F q).K i μ x = 0) ∧ ∀ μ, (F q).p μ x = 0) :
    (sumForms (d.inner X) F).IsOfSizeOn V X X j β γ ∧
      ∀ x ∈ X, ∀ μ, S.spacing j ^ 3 * ‖(sumForms (d.inner X) F).p μ x‖ ≤ γ := by
  have ha := S.spacing_pos j
  unfold sumForms
  have hA (x) (hx : x ∈ X) (μ) : S.spacing j ^ 3 * ‖∑ q ∈ d.inner X, (F q).p μ x‖ ≤ γ :=
    CubeGrid.mul_norm_sum_le_of_cell_support (d := d) (X := X) x (by positivity) hγ
      (fun q hq ↦ hp q hq x hx μ) (fun q hq h ↦ (hzero q hq x hx h).2.2 μ)
  refine ⟨?_, hA⟩
  · have hγ' : 0 ≤ γ / S.spacing j ^ 2 := by positivity
    refine {
      K_le := fun x hx μ ν h ↦ CubeGrid.mul_norm_sum_le_of_cell_support (d := d) (X := X)
        x (by positivity) hγ (fun q hq ↦ (hsize q hq).K_le x hx μ ν h)
        (fun q hq h ↦ (hzero q hq x hx h).2.1 μ ν)
      ψ_le := fun x hx h ↦ CubeGrid.mul_norm_sum_le_of_cell_support (d := d) (X := X)
        x (by positivity) hγ (fun q hq ↦ (hsize q hq).ψ_le x hx h)
        (fun q hq h ↦ (hzero q hq x hx h).1)
      p_le := fun b _ hx ↦ hA b.2 hx b.1
      K_holder := HolderBoundOn.sum_of_cell_support (d := d)
        (f := fun q (i : Fin 4 × Fin 4) ↦ (F q).K i.1 i.2) hγ' ?_
        (fun q hq x hx h i ↦ (hzero q hq x hx h).2.1 i.1 i.2)
      ψ_holder := HolderBoundOn.sum_of_cell_support (d := d)
        (f := fun q (_ : Unit) ↦ (F q).ψ) hγ' ?_
        (fun q hq x hx h _ ↦ (hzero q hq x hx h).1) }
    · intro q hq
      rw [div_right_comm]
      exact (hsize q hq).K_holder
    · intro q hq
      rw [div_right_comm]
      exact (hsize q hq).ψ_holder

/-- Addition of the equations in Supplement `lem:tensor-divergence` on all bonds
starting in `X`. No restriction to interior bonds is needed. -/
theorem isFormFrom_sum {ι : Type*} {s : Finset ι} {a : ℂ} {V : Config N n}
    {g : ι → Form1 N n} {F : ι → SecondEntryForms N n} {S : Submodule ℝ Mat}
    (h : ∀ i ∈ s, (F i).IsFormFrom S a V X (g i)) :
    (sumForms s F).IsFormFrom S a V X (fun μ x ↦ ∑ i ∈ s, g i μ x) := by
  unfold sumForms
  refine {
    K_mem := fun x hx μ ν ↦ S.sum_mem fun i hi ↦ (h i hi).K_mem x hx μ ν
    K_antisymm := fun x hx μ ν ↦ ?_
    ψ_mem := fun x hx ↦ S.sum_mem fun i hi ↦ (h i hi).ψ_mem x hx
    p_mem := fun x hx μ ↦ S.sum_mem fun i hi ↦ (h i hi).p_mem x hx μ
    eq := fun x hx μ ↦ ?_ }
  · rw [← sum_neg_distrib]
    exact sum_congr rfl fun i hi ↦ (h i hi).K_antisymm x hx μ ν
  · rw [sum_congr rfl (fun i hi ↦ (h i hi).eq x hx μ), sum_add_distrib, sum_add_distrib]
    simp only [Ds2, D0, Dbw, Dfw, Ad_sum, ← sum_sub_distrib, smul_sum]
    rw [sum_comm (s := s)]
    simp only [sum_ite_irrel, sum_const_zero]

/-- Outside the neighbouring cells the equation forces the remainder to vanish.
No claim on its support at the boundary of the cutoff is needed
(Supplement `lem:tensor-divergence`). -/
theorem eq_zero_of_notMem {a : ℂ} {V : Config N n} {E : Set Mat} {g : Form1 N n}
    {F : SecondEntryForms N n}
    (hf : F.IsFormFrom E a V X (fun μ y ↦ d.tensorPartition X q y • g μ y))
    (hz : ∀ y ∈ siteNbhd X 1, d.tensorCutoff q y = 0 → F.ψ y = 0 ∧ ∀ i μ, F.K i μ y = 0)
    {x : Site n} (hx : x ∈ X) (hq : q ∉ Cubes.enlarge {d.cubeOf x}) :
    F.ψ x = 0 ∧ (∀ i μ, F.K i μ x = 0) ∧ ∀ μ, F.p μ x = 0 := by
  have h {y} (hy : dinf y x ≤ 1) := hz y (mem_siteNbhd.2 ⟨x, hx, hy⟩)
    (tensorCutoff_eq_zero_of_notMem hq hy)
  obtain ⟨hψ, hK⟩ := h (by simp : dinf x x ≤ 1)
  have hc : d.tensorPartition X q x = 0 := by
    by_contra hn
    have := tensorCutoff_eq_zero_of_notMem hq (by simp : dinf x x ≤ 1)
    rw [tensorCutoff_eq_one hn] at this
    exact one_ne_zero this
  have hb (i) := (h (dinf_sub_unit x i)).2 i
  refine ⟨hψ, hK, fun μ ↦ ?_⟩
  simpa [hc, Ds2, D0, Dbw, Dfw, hψ, hK, hb, (h (dinf_add_unit x μ)).1, Ad] using
    (hf.eq x hx μ).symm

/-- Supplement `lem:tensor-divergence` (iii), one summand after undoing the frame.
Only the two differentiated forms have cutoff support. Short pairs require the
transport estimate in the patch, longer ones cost at most six suprema. -/
theorem exists_cellForms_of_tensorFrame (G : GaugeGroup N) (E : Submodule ℝ Mat)
    (hE : ∀ W ∈ G.carrier, ∀ Z ∈ E, Ad W Z ∈ E) (C : Scales)
    (j : ℕ) (hj : j ≤ C.k) (X : Finset (Site C.size))
    (hX : (C.cells j hj).IsUnion X) (hs : 6 ≤ (C.cells j hj).side)
    (V : Config N C.size) (g : Form1 N C.size)
    (hV : ∀ b ∈ bondsIn (siteNbhd X 1), V b.1 b.2 ∈ G.carrier)
    (hg : ∀ x ∈ X, ∀ μ, g μ x ∈ E) (hβ : 0 < β) (hβ' : β < 1)
    (hα : 0 ≤ α) (hB : 0 ≤ B) (hη : 0 ≤ η)
    (q : (C.cells j hj).Idx) (hq : q ∈ (C.cells j hj).inner X)
    (hf : HasTensorFrame G E j V g ((C.cells j hj).tensorPatch X q) α B η) :
    ∃ F : SecondEntryForms N C.size,
      F.IsFormFrom E (C.spacing 0) V X (fun μ x ↦ (C.cells j hj).tensorPartition X q x • g μ x) ∧
      F.IsOfSizeOn V X X j β (6 * tensorDivConst (domainCutoffs hX hs hq) α β B η) ∧
      (∀ x ∈ X, ∀ μ, C.spacing j ^ 3 * ‖F.p μ x‖ ≤
        6 * tensorDivConst (domainCutoffs hX hs hq) α β B η) ∧
      ∀ x ∈ siteNbhd X 1, (C.cells j hj).tensorCutoff q x = 0 →
        F.ψ x = 0 ∧ ∀ i μ, F.K i μ x = 0 := by
  obtain ⟨u, T, p, hu, hT, hp⟩ := hf
  let Y := (C.cells j hj).tensorPatch X q
  let a := C.spacing j
  let ε := ((C.cells j hj).side : ℝ)⁻¹
  have ha : 0 < a := C.spacing_pos j
  have hε : C.spacing 0 / a = ε := by
    simp [a, ε, C.spacing_div_spacing]
  have he : 0 < ε := hε ▸ div_pos (C.spacing_pos 0) ha
  have he' : ε ≤ 1 := hε ▸ (div_le_one ha).2 (C.spacing_monotone (Nat.zero_le j))
  let U := V.gauge (fun x ↦ u x)
  -- In coarse units the tensor has weight two, the source and remainder weight three.
  let R (i μ z) : E := a ^ 2 • (⟨T i μ (ofs 0 z), (hT i μ _).1⟩ : E)
  let r (μ : Fin 4) (z : Λ) : E := if h : ofs 0 z ∈ Y then
    a ^ 3 • (⟨p μ (ofs 0 z), (hp _ h μ).1⟩ : E) else 0
  let f (μ : Fin 4) (z : Λ) := a ^ 3 • Ad (u (ofs 0 z)) (g μ (ofs 0 z))
  have hU (b) (hb : b ∈ bondsIn (siteNbhd Y 1)) :
      U b.1 b.2 ∈ G.carrier ∧ ‖(U b.1 b.2 : Mat) - 1‖ ≤ α * ε := by
    have hY : Y ⊆ X := tensorPatch_subset
    have hv := hV b (bondsIn_mono (siteNbhd_mono hY le_rfl) hb)
    refine ⟨G.carrier.mul_mem (G.carrier.mul_mem (u _).2 hv) (G.carrier.inv_mem (u _).2), ?_⟩
    rw [← hε, ← mul_div_assoc]
    exact hu b hb
  obtain ⟨K, ψ, P, hK, hz, hKβ, hψβ, hP⟩ := exists_covariantForms_of_tensor (ε := ε) E _
    (fun i z ↦ U i (ofs 0 z)) f R r (domainCutoffs hX hs hq) he he' hβ hβ' hα hB hη
    (by
      intro z hx i W hw
      have hm := subset_siteNbhd Y 1 hx
      rcases hw with rfl | hw
      · have h := hU (i, ofs 0 z) (mem_bondsIn.2
          ⟨hm, mem_siteNbhd.2 ⟨_, hx, dinf_add_unit _ _⟩⟩)
        exact ⟨G.unitary _ h.1, h.2, hE _ h.1⟩
      · rw [Set.mem_singleton_iff, ofs_sub_e4] at hw
        have h := hU (i, ofs 0 z - unit C.size i) (mem_bondsIn.2
          ⟨mem_siteNbhd.2 ⟨_, hx, dinf_sub_unit _ _⟩, by simpa using hm⟩)
        rw [hw, norm_inv_sub_one' (G.unitary _ h.1)]
        exact ⟨G.unitary _ (G.carrier.inv_mem h.1), h.2, hE _ (G.carrier.inv_mem h.1)⟩)
    (by
      intro i μ z
      rw [← hε, ← mul_div_assoc, le_div_iff₀ ha]
      dsimp only [R]
      rw [norm_smul, Real.norm_of_nonneg (sq_nonneg _), mul_comm, ← mul_assoc, ← pow_succ']
      exact (hT i μ _).2)
    (by
      intro μ z hz
      simp only [r, dite_eq_left (show ofs 0 z ∈ Y from hz), norm_smul,
        Real.norm_of_nonneg (pow_nonneg ha.le 3)]
      exact (hp _ hz μ).2.1)
    (by
      intro μ z hz _
      have hm : ofs 0 z ∈ Y := hz
      simp only [f, (hp _ hm μ).2.2, smul_add, r, dite_eq_left hm, Submodule.coe_add,
        Submodule.coe_smul, freeDiv, Submodule.coe_sum, Ds1, smul_sum]
      congr 1
      refine sum_congr rfl fun i _ ↦ ?_
      simp only [R, Dbw, Config.val, Bool.false_eq_true, ↓reduceIte, Pi.one_apply, inv_one,
        Ad_one, dbw, Submodule.coe_smul, Submodule.coe_sub, ofs_sub_e4, ← smul_sub,
        ← Complex.ofReal_inv, Complex.coe_smul, smul_smul]
      rw [← hε, inv_div]
      congr 1
      ring)
  -- Descend through a lift respecting the bonds, then undo the local frame.
  have _ := @D0_lift
  have _ := @Ds2_lift
  have _ := @mem_tensorPatch_iff
  sorry

end TensorDivergence

open TensorDivergence

/-- Supplement `lem:tensor-divergence` (iii) on an arbitrary union of scale-`j` cubes.
The proof bounds `p` at every bond starting in `X`, including those outside the
interior bonds tested by `IsOfSizeOn.p_le`. The same constant works for all five sizes. Choose
`E = G.lie` for the real conclusion. The field outside the one-site neighbourhood and
the source at other first ends are arbitrary extensions. -/
theorem exists_forms_of_tensorDivergence (G : GaugeGroup N) (hG : G.LieInput)
    (E : Set Mat) (hE : E = G.lie ∨ E = G.lieC) (C : CubeSystem) (hL : 28 ≤ C.L)
    (j : ℕ) (hj : j ≤ C.k) (hj₀ : 1 ≤ j) (X : Finset (Site C.size))
    (hX : (C.pi j hj).IsUnion X) (V : Config N C.size) (g : Form1 N C.size)
    (hV : ∀ b ∈ bondsIn (siteNbhd X 1), V b.1 b.2 ∈ G.carrier)
    (hg : ∀ x ∈ X, ∀ μ, g μ x ∈ E) (hβ : 0 < β) (hβ' : β < 1)
    (hα : 0 ≤ α) (hB : 0 ≤ B) (hη : 0 ≤ η)
    (hf : ∀ q ∈ (C.cells j hj).inner X,
      HasTensorFrame G E j V g ((C.cells j hj).tensorPatch X q) α B η) :
    ∃ F : SecondEntryForms N C.size, F.IsFormFrom E (C.spacing 0) V X g ∧
      F.IsOfSizeOn V X X j β (tensorDivergenceSize C.toScales j β α B η) ∧
      ∀ x ∈ X, ∀ μ, C.spacing j ^ 3 * ‖F.p μ x‖ ≤ tensorDivergenceSize C.toScales j β α B η := by
  let d := C.cells j hj
  have hd : d.IsUnion X := hX.of_dvd (C.cells_side_dvd_pi hj)
  have hs : 6 ≤ d.side := (show 6 ≤ C.L by omega).trans (Nat.le_self_pow (by omega) _)
  let γ := tensorDivergenceSize C.toScales j β α B η
  have ha := C.spacing_pos j
  have hγ : 0 ≤ γ := by
    have := C.spacing_pos 0
    have := LocalLaplacian.CS_pos hβ hβ'
    unfold γ tensorDivergenceSize
    positivity
  obtain ⟨S, rfl, hS⟩ : ∃ S : Submodule ℝ Mat, E = ↑S ∧
      ∀ W ∈ G.carrier, ∀ Z ∈ S, Ad W Z ∈ S := by
    rcases hE with e | e
    · exact ⟨G.lieSubmodule hG, e, fun _ hW _ ↦ GaugeGroup.Ad_mem_lie hW⟩
    · exact ⟨(G.lieCSubmodule hG).restrictScalars ℝ, e,
        fun _ hW _ ↦ GaugeGroup.Ad_mem_lieC_of_mem hW⟩
  choose! F hF hsize hp hz using fun q hq ↦ exists_cellForms_of_tensorFrame G S hS
    C.toScales j hj X hd hs V g hV hg hβ hβ' hα hB hη q hq (hf q hq)
  have hD (q) (hq : q ∈ d.inner X) :=
    six_mul_tensorDivConst_le hd hs hq hβ hβ' hα hB hη
  have hzero (q) (hq : q ∈ d.inner X) (x) (hx : x ∈ X) :=
    eq_zero_of_notMem (hF q hq) (hz q hq) hx
  refine ⟨sumForms (d.inner X) F, ?_, isOfSizeOn_sum hγ
    (fun q hq ↦ (hsize q hq).mono_const (hD q hq))
    (fun q hq x hx μ ↦ (hp q hq x hx μ).trans (hD q hq)) hzero⟩
  have h := isFormFrom_sum hF
  refine { h with eq := fun x hx μ ↦ ?_ }
  have he := h.eq x hx μ
  rw [← sum_smul, CubeGrid.sum_tensorPartition hd hs (subset_siteNbhd X 1 hx), one_smul] at he
  exact he

end CoreLean.WilsonLoop
