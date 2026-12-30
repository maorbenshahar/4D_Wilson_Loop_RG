module

public import CoreLean.WilsonLoop.ForMathlib.Analysis.Complex.ExpMulAddSub
public import CoreLean.WilsonLoop.ForMathlib.Analysis.SpecialFunctions.ExpSeriesTail
public import CoreLean.WilsonLoop.Proof.TermFactors
public import Mathlib.Data.Finset.Interval

/-!
# Selections of links and vacuum occurrences — [WL] `lem:group-weight`

## Main definitions

At a fixed carrier and cluster, `some T` denotes the link with set `T`, and
`none` the vacuum occurrence. `clusterSelections` omits the empty selection.

## Main statements

`TermConstituent.vacuumCount_le` bounds the number of incompatible marked polymers.
`sum_clusterSelections_le` charges all selections to one factor of `eq:vertex-constants`.

## Implementation notes

The possible link sets form a closed interval of finsets. We allow the vacuum
flag even for one incompatible polymer, when its factor vanishes.

## References

[WL] `eq:link-factor`, `eq:vacuum-occurrences`, `eq:group-product`, `lem:group-weight`.
-/

@[expose] public section

open Finset
open scoped ENNReal

noncomputable section

namespace CoreLean.WilsonLoop

open _root_.CoreLean.PolymerGrid in
/-- Distinct admissible marked polymers have distinct witnesses in the closed wall
neighbourhood of the cluster support ([WL] `lem:group-weight`). -/
theorem TermConstituent.vacuumCount_le {C : CubeSystem} {κ : Type*}
    {γ : κ → List (Bond C.size)} {k : ℕ} {hk : k ≤ C.k} {hk' : k + 1 ≤ C.k}
    {R : TermGroup C γ hk → TermGroup C γ hk → Prop}
    {s : Finset (TermConstituent γ hk hk')}
    (hs : (s : Set (TermConstituent γ hk hk')).Pairwise (Admissible R))
    (Γ : Multiset (Finset (C.pi (k + 1) hk').Idx)) :
    vacuumCount s Γ ≤ 9 * (Γ.map card).sum := by
  classical
  have hcard : #Γ.sup ≤ (Γ.map card).sum := by
    induction Γ using Multiset.induction_on with
    | empty => simp
    | cons Z Γ ih =>
      rw [Multiset.sup_cons, Multiset.map_cons, Multiset.sum_cons]
      exact (card_union_le _ _).trans (Nat.add_le_add_left ih _)
  refine le_trans ?_ ((card_nbhd Γ.sup).trans (Nat.mul_le_mul_left 9 hcard))
  let U := s.toRight.filter fun M ↦ Cubes.ClusterNotSim Γ M.polymer
  have witness (M : U) : ∃ c ∈ M.1.polymer, c ∈ nbhd Γ.sup := by
    obtain ⟨Z, hZ, hi⟩ := (mem_filter.1 M.2).2
    exact exists_mem_nbhd (notSim_comm.1 (hi.mono (Multiset.le_sup hZ) Subset.rfl))
  choose c hc hc' using witness
  refine card_le_card_of_injective (f := fun M : U ↦ ⟨c M, hc' M⟩) ?_
  intro M M' e
  have he : c M = c M' := congrArg Subtype.val e
  exact Subtype.ext (eq_of_not_disjoint_polymer hs
    (mem_toRight.1 (mem_filter.1 M.2).1) (mem_toRight.1 (mem_filter.1 M'.2).1)
    (not_disjoint_iff.2 ⟨_, hc M, he.symm ▸ hc M'⟩))

section Estimate

variable {β ι X : Type*} (D : Set X) (φ : X → ι → ℂ) (φ₀ : ι → ℂ)

/-- One factor in [WL] `eq:group-product`, with the link supremum over `D`. -/
def selectionFactor (s : ℕ) (Γ : ι) : Option (Finset β) → ℝ≥0∞
  | none => ‖vacuumOccurrenceFactor φ₀ s Γ‖ₑ
  | some T => ⨆ x ∈ D, ‖linkFactor (φ x) φ₀ (T, Γ)‖ₑ

/-- The nonempty selections for carrier `p` among the incompatible polymers `I`
([WL] `lem:group-weight`). -/
def clusterSelections [DecidableEq β] (I : Finset β) (p : β) :
    Finset (Finset (Option (Finset β))) :=
  (insertNone (Icc {p} I)).powerset.erase ∅

private theorem enorm_exp_sub_one_le {z : ℂ} {r : ℝ} (h : ‖z‖ ≤ r) :
    ‖Complex.exp z - 1‖ₑ ≤ ENNReal.ofReal (r * Real.exp r) := by
  rw [← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal ((Complex.norm_exp_sub_one_le_exp_norm_sub_one z).trans
    ((sub_le_sub (Real.exp_le_exp.mpr h) (le_refl 1)).trans (Real.exp_sub_one_le_mul_exp r)))

private theorem sum_nonempty_le {α : Type*} [DecidableEq α] (s : Finset α)
    (f : α → ℝ≥0∞) (w : α → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hf : ∀ i, f i ≤ ENNReal.ofReal (w i)) {x : ℝ} (hx : ∑ i ∈ s, w i ≤ x) :
    ∑ t ∈ s.powerset.erase ∅, ∏ i ∈ t, f i ≤ ENNReal.ofReal (x * Real.exp x) := by
  calc
    _ ≤ ENNReal.ofReal (∑ t ∈ s.powerset.erase ∅, ∏ i ∈ t, w i) := by
      rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ prod_nonneg fun i _ ↦ hw i]
      refine sum_le_sum fun t _ ↦ ?_
      rw [ENNReal.ofReal_prod_of_nonneg fun i _ ↦ hw i]
      exact prod_le_prod fun i _ ↦ hf i
    _ ≤ _ := by
      rw [sum_erase_eq_sub (empty_mem_powerset _), prod_empty, ← prod_one_add]
      refine ENNReal.ofReal_le_ofReal (le_trans ?_ (Real.exp_sub_one_le_mul_exp x))
      exact sub_le_sub ((Real.prod_one_add_le_exp_sum s hw).trans (Real.exp_le_exp.2 hx)) le_rfl

private theorem selection_cost_le {s n : ℕ} {b : ℝ} (hs : 1 ≤ s) (hn : s ≤ 9 * n)
    (hb : 0 ≤ b) (hsmall : 9 * (n : ℝ) * b ≤ 1 / 1000) :
    (s - 1 : ℕ) * b * Real.exp ((s - 1 : ℕ) * b) +
      (2 : ℝ) ^ (s - 1) * (2 * b * Real.exp (2 * b)) ≤
      2 * Real.exp (9 * Real.log 2 * n) * b := by
  have he {y : ℝ} (hy : y ≤ 9 * n) : Real.exp (y * b) ≤ 4 / 3 := by
    refine (Real.exp_le_exp.2 ((mul_le_mul_of_nonneg_right hy hb).trans hsmall)).trans ?_
    exact (Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans (by norm_num)
  have h₁ := he (y := ↑(s - 1 : ℕ)) (by exact_mod_cast (Nat.sub_le s 1).trans hn)
  have h₂ := he (y := 2) (by exact_mod_cast (show 2 ≤ 9 * n by omega))
  have hp : ((s - 1 : ℕ) : ℝ) ≤ 2 ^ (s - 1) := by
    exact_mod_cast (s - 1).lt_two_pow_self.le
  have hpow : (2 : ℝ) ^ s ≤ Real.exp (9 * Real.log 2 * n) := by
    rw [mul_right_comm, ← Nat.cast_ofNat (R := ℝ) (n := 9), ← Nat.cast_mul,
      Real.exp_nat_mul, Real.exp_log (by norm_num)]
    exact pow_le_pow_right₀ (by norm_num) hn
  calc
    _ ≤ 2 ^ (s - 1) * b * (4 / 3) + 2 ^ (s - 1) * (2 * b * (4 / 3)) := by gcongr
    _ = 2 * 2 ^ s * b := by
      conv_rhs => rw [← Nat.sub_add_cancel hs, pow_succ]
      ring
    _ ≤ _ := by gcongr

/-- One charge for a retained cluster at a fixed carrier ([WL] `lem:group-weight`,
"The clusters"). Only this cluster's bounds are needed. -/
theorem sum_clusterSelections_le [DecidableEq β] {I : Finset β} {p : β}
    (hp : p ∈ I) {Γ : ι} {n : ℕ} {b : ℝ} (hn : #I ≤ 9 * n)
    (h₀ : ‖φ₀ Γ‖ ≤ b) (hφ : ∀ x ∈ D, ‖φ x Γ‖ ≤ b)
    (hsmall : 9 * (n : ℝ) * b ≤ 1 / 1000) :
    ∑ t ∈ clusterSelections I p, ∏ i ∈ t, selectionFactor D φ φ₀ #I Γ i ≤
      ENNReal.ofReal (2 * Real.exp (9 * Real.log 2 * n) * b *
        Real.exp (2 * Real.exp (9 * Real.log 2 * n) * b)) := by
  have hs : 1 ≤ #I := card_pos.mpr ⟨_, hp⟩
  have hb := (norm_nonneg _).trans h₀
  let w (i : Option (Finset β)) : ℝ :=
    i.elim (↑(#I - 1) * b * Real.exp (↑(#I - 1) * b)) fun _ ↦ 2 * b * Real.exp (2 * b)
  refine sum_nonempty_le _ _ w ?_ ?_ ?_
  · rintro (_ | T) <;> simp only [w, Option.elim] <;> positivity
  · rintro (_ | T)
    · apply enorm_exp_sub_one_le
      rw [norm_mul, ← Nat.cast_one (R := ℂ), ← Nat.cast_sub hs, Complex.norm_natCast]
      exact mul_le_mul_of_nonneg_left h₀ (by positivity)
    · refine iSup₂_le fun x hx ↦ enorm_exp_sub_one_le ?_
      rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, two_mul]
      exact (norm_sub_le _ _).trans (add_le_add (hφ x hx) h₀)
  · simp only [sum_insertNone, w, Option.elim, sum_const, nsmul_eq_mul,
      card_Icc_finset (singleton_subset_iff.mpr hp), card_singleton, Nat.cast_pow, Nat.cast_ofNat]
    exact selection_cost_le hs hn hb hsmall

end Estimate

namespace MarkedConstituent

variable {n : ℕ} {g G : CubeGrid n} {Q : Type*} (M : MarkedConstituent g G Q)
  (Γ : Multiset (Finset G.Idx))

/-- The actual links at a cluster and its vacuum flag ([WL] `def:groups-of-step`). -/
def selection : Finset (Option (Finset (Finset G.Idx))) :=
  (M.links.filter (·.2 = Γ)).image (fun l ↦ some l.1) ∪
    if Γ ∈ M.vacuum then {none} else ∅

@[simp] theorem some_mem_selection (T) : some T ∈ M.selection Γ ↔ (T, Γ) ∈ M.links := by
  by_cases h : Γ ∈ M.vacuum <;> simp [selection, h]

@[simp] theorem none_mem_selection : none ∈ M.selection Γ ↔ Γ ∈ M.vacuum := by
  by_cases h : Γ ∈ M.vacuum <;> simp [selection, h]

/-- A cluster is retained exactly when its selection is nonempty ([WL] `lem:group-weight`). -/
theorem selection_nonempty_iff :
    (M.selection Γ).Nonempty ↔ Γ ∈ M.links.image Prod.snd ∪ M.vacuum := by
  simp [Finset.Nonempty, Option.exists, or_comm]

/-- Group the factors carried by a polymer by their cluster ([WL] `eq:group-product`). -/
theorem prod_selection {R : Type*} [CommMonoid R]
    (f : Multiset (Finset G.Idx) → Option (Finset (Finset G.Idx)) → R) :
    (∏ Γ ∈ M.links.image Prod.snd ∪ M.vacuum, ∏ i ∈ M.selection Γ, f Γ i) =
      (∏ l ∈ M.links, f l.2 (some l.1)) * ∏ Γ ∈ M.vacuum, f Γ none := by
  have h (Γ) : (∏ i ∈ M.selection Γ, f Γ i) =
      (∏ l ∈ M.links with l.2 = Γ, f l.2 (some l.1)) *
        if Γ ∈ M.vacuum then f Γ none else 1 := by
    rw [selection, prod_union (by split <;> simp), prod_image]
    · refine congrArg₂ (· * ·) (prod_congr rfl fun l hl ↦ ?_) ?_
      · rw [(mem_filter.mp hl).2]
      · split <;> simp
    intro l hl l' hl' e
    exact Prod.ext (Option.some.inj e) ((mem_filter.mp hl).2.trans (mem_filter.mp hl').2.symm)
  simp_rw [h, prod_mul_distrib]
  rw [prod_fiberwise_of_maps_to (g := Prod.snd) (fun l hl ↦
    mem_union_left _ (mem_image_of_mem _ hl)), ← prod_filter]
  simp

end MarkedConstituent

/-- Relax an injective encoding to independent finite choices at each index.
In [WL] `lem:group-weight` the indices are carrier and cluster pairs. -/
theorem tsum_prod_le_prod_sum {α β ι : Type*} (s : Finset ι) (t : ι → Finset β)
    (f : ι → β → ℝ≥0∞) (c : α → ι → β) (hc : ∀ a, ∀ i ∈ s, c a i ∈ t i)
    (hinj : ∀ a b, (∀ i ∈ s, c a i = c b i) → a = b) :
    ∑' a, ∏ i ∈ s, f i (c a i) ≤ ∏ i ∈ s, ∑ j ∈ t i, f i j := by
  classical
  let u : α → (i : s) → ↥(t i) := fun a i ↦ ⟨c a i, hc a _ i.2⟩
  have hu : Function.Injective u := by
    intro a b h
    exact hinj a b fun i hi ↦ congrArg Subtype.val (congrFun h ⟨i, hi⟩)
  have h := tsum_comp_le_tsum_of_injective hu
    (fun v ↦ ∏ i : s, f i (v i))
  rw [tsum_fintype (β := (i : s) → ↥(t i)),
    ← Fintype.prod_sum (fun (i : s) (j : t i) ↦ f i j)] at h
  simp_rw [← prod_coe_sort s]
  simpa only [sum_coe_sort] using h

end CoreLean.WilsonLoop
