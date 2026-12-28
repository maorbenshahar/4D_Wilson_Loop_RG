module

public import CoreLean.WilsonLoop.Core.FactorFieldProduct
public import CoreLean.WilsonLoop.Core.FinerNumbers

/-!
# Exponentials of several fields in the trivial gauge

## Main statements

* `Lip1.movedForm_sub_sub` bounds the nonlinear error in one product.
* `Lip1.flat1_of_div` converts the factor of the fine spacing into Hölder control.
* `several_fields` bounds the three numbers of the logarithm `factorField` of an ordered
  product. The first two keep the sharper factor two needed in `lem:moves-coordinates`.

## Implementation notes

The indices are in multiplication order, with the last move at the head. At each step
we estimate the error of that step alone. If the new bound is `r` and the preceding
bounds sum to `s`, the cost in the third number is at most `512 r s ≤ 2 r`.

## References

Core `lem:several-fields`, `eq:several-fields-hypothesis`, `eq:product-lipschitz`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceOperators RetainedSmallField RetainedVariational
  PairConcrete LatticePaths

variable {N : ℕ} {S : SeqDom} {X : Set (Tor (ellT S.L S.mT))} {n : ℕ} {β r s : ℝ}
  {A B : Form1 N (SequenceAverages.N0 S)}

/-- The fine-spacing gain in `lem:several-fields`. Distinct sites are at least one step
apart, so a bound `r/Lⁿ` on the first two numbers gives `2r` on all three. -/
theorem Lip1.flat1_of_div (h : Lip1 S X n (r / (S.L : ℝ) ^ n) A) (hr : 0 ≤ r)
    (hn : n ≤ S.k) (hβ : β ≤ 1) : Flat1 S X n β (2 * r) A := by
  have hL := zero_lt_one.trans_le (one_le_Lj (S := S) (j := n))
  have ha := Lattices.sp_pos (k := S.k) S.Lpos n
  have he : r / (S.L : ℝ) ^ n ≤ 2 * r := (div_Lj_le hr).trans (by linarith)
  refine ⟨fun ν x hx ↦ (h.sup ν x hx).trans he, fun μ ν x hx ↦ (h.grad μ ν x hx).trans he,
    fun μ ν x y hb hne hd ↦ ?_⟩
  obtain ⟨hx, hy⟩ := plaqIn_of_box hn hb hd
  have hd₁ : (1 : ℝ) ≤ Blocks.d1 x y := by exact_mod_cast Transports.d1_pos hne
  have hpow : 1 / (S.L : ℝ) ^ n ≤ ((Blocks.d1 x y : ℝ) / (S.L : ℝ) ^ n) ^ β := by
    have hpos := div_pos (zero_lt_one.trans_le hd₁) hL
    have hle := (div_le_one hL).2 (show (Blocks.d1 x y : ℝ) ≤ (S.L : ℝ) ^ n by
      exact_mod_cast hd)
    refine (div_le_div_of_nonneg_right hd₁ hL.le).trans ?_
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hpos hle hβ
  refine (norm_sub_le _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hpow (by positivity))
  rw [div_mul_div_comm, le_div_iff₀ (by positivity)]
  have h₁ := (le_div_iff₀ hL).1 (h.grad μ ν x hx)
  have h₂ := (le_div_iff₀ hL).1 (h.grad μ ν y hy)
  linarith only [h₁, h₂]

/-- The fine-scale size of a field in `eq:several-fields-hypothesis`. -/
theorem Lip1.a0_mul_norm_le (h : Lip1 S X n r A) {ν : Fin 4}
    {x : Site (SequenceAverages.N0 S)} (hx : x ∈ bondsOf (fineSet S X) ν) :
    a0 S * ‖A ν x‖ ≤ r :=
  (a0_mul_le (norm_nonneg _) (h.sup ν x hx)).trans
    (div_Lj_le ((mul_nonneg (Lattices.sp_pos S.Lpos n).le (norm_nonneg _)).trans (h.sup ν x hx)))

/-- The first difference of the nonlinear error in `eq:product-lipschitz`. The inverse
spacing in the difference cancels the spacing in the estimate for the product. -/
private theorem norm_dF_movedForm_sub_sub_le {μ ν : Fin 4} {x : Site (SequenceAverages.N0 S)}
    (hA : a0 S * ‖A ν x‖ ≤ 1 / 8) (hB : a0 S * ‖B ν x‖ ≤ 1 / 8)
    (hA' : a0 S * ‖A ν (x + unit _ μ)‖ ≤ 1 / 8)
    (hB' : a0 S * ‖B ν (x + unit _ μ)‖ ≤ 1 / 8) :
    ‖dF S (movedForm (a0 S) A B - B - A) μ ν x‖ ≤
      64 * (‖B ν (x + unit _ μ)‖ * ‖A ν (x + unit _ μ) - A ν x‖ +
        ‖A ν x‖ * ‖B ν (x + unit _ μ) - B ν x‖) := by
  have ha := a0_pos S
  rw [dF, norm_smul, norm_inv, aC, Complex.norm_real, Real.norm_of_nonneg ha.le,
    inv_mul_le_iff₀ ha]
  simp only [Pi.sub_apply]
  refine le_trans ?_ ((norm_inv_smul_psi_sub_sub_sub_le ha hA hB hA' hB').trans_eq (by ring))
  apply le_of_eq
  congr 1
  simp only [movedForm_apply]
  abel

/-- The product error from `eq:product-lipschitz`, in the first two numbers of
`lem:several-fields`. The bound retains both factors and the ratio `a₀/aₙ`. -/
theorem Lip1.movedForm_sub_sub (hA : Lip1 S X n r A) (hB : Lip1 S X n s B)
    (hr : r ≤ 1 / 8) (hs : s ≤ 1 / 8) :
    Lip1 S X n (128 * r * s / (S.L : ℝ) ^ n) (movedForm (a0 S) A B - B - A) := by
  have hL := zero_lt_one.trans_le (one_le_Lj (S := S) (j := n))
  have ha := Lattices.sp_pos (k := S.k) S.Lpos n
  have h₀ := a0_pos S
  have fine {F : Form1 N (SequenceAverages.N0 S)} {p : ℝ} (h : Lip1 S X n p F)
      {ν x} (hx : x ∈ bondsOf (fineSet S X) ν) : a0 S * ‖F ν x‖ * (S.L : ℝ) ^ n ≤ p :=
    (le_div_iff₀ hL).1 (a0_mul_le (norm_nonneg _) (h.sup ν x hx))
  constructor
  · intro ν x hx
    have h := norm_movedForm_sub_sub_le h₀ A B ((hA.a0_mul_norm_le hx).trans hr)
      ((hB.a0_mul_norm_le hx).trans hs)
    have hp := mul_le_mul (fine hB hx) (hA.sup ν x hx) (by positivity)
      ((by positivity : 0 ≤ a0 S * ‖B ν x‖).trans (hB.a0_mul_norm_le hx))
    rw [le_div_iff₀ hL]
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h ha.le) hL.le).trans ?_
    linarith only [hp, show 0 ≤ sp S.L S.k n * (64 * a0 S * ‖B ν x‖ * ‖A ν x‖) *
      (S.L : ℝ) ^ n by positivity]
  · intro μ ν x hx
    have hx₁ : x ∈ bondsOf (fineSet S X) ν := ⟨hx.1, hx.2.2.1⟩
    have hx₂ : x + unit _ μ ∈ bondsOf (fineSet S X) ν := ⟨hx.2.1, hx.2.2.2⟩
    have h := norm_dF_movedForm_sub_sub_le ((hA.a0_mul_norm_le hx₁).trans hr)
      ((hB.a0_mul_norm_le hx₁).trans hs) ((hA.a0_mul_norm_le hx₂).trans hr)
      ((hB.a0_mul_norm_le hx₂).trans hs)
    have hd (F : Form1 N (SequenceAverages.N0 S)) :
        ‖F ν (x + unit _ μ) - F ν x‖ = a0 S * ‖dF S F μ ν x‖ := by
      rw [← norm_aC_smul, dF, smul_inv_smul₀ (Complex.ofReal_ne_zero.mpr h₀.ne')]
    rw [hd A, hd B] at h
    have hp := mul_le_mul (fine hB hx₂) (hA.grad μ ν x hx) (by positivity)
      ((by positivity : 0 ≤ a0 S * ‖B ν (x + unit _ μ)‖).trans (hB.a0_mul_norm_le hx₂))
    have hq := mul_le_mul (fine hA hx₁) (hB.grad μ ν x hx) (by positivity)
      ((by positivity : 0 ≤ a0 S * ‖A ν x‖).trans (hA.a0_mul_norm_le hx₁))
    rw [le_div_iff₀ hL]
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h (sq_nonneg _)) hL.le).trans ?_
    linarith only [hp, hq]

/-- The induction step of `lem:several-fields`. The preceding factors have sum `s`,
with bounds `2s` for the first two numbers and `3s` for all three. -/
private theorem movedForm_step (hn : n ≤ S.k) (hβ : β ≤ 1)
    (hA : sem1 S X n β A ≤ r) (hB : semB S X n B ≤ 2 * s)
    (hB' : sem1 S X n β B ≤ 3 * s) (ht : r + s ≤ 1 / 256) :
    semB S X n (movedForm (a0 S) A B) ≤ 2 * (r + s) ∧
    sem1 S X n β (movedForm (a0 S) A B) ≤ 3 * (r + s) := by
  have hr := (apply_nonneg _ _).trans hA
  have hs : 0 ≤ s := by linarith only [(apply_nonneg _ _).trans hB]
  have ha : semB S X n A ≤ r := by
    rw [sem1, Seminorm.sup_apply, sup_le_iff] at hA
    exact hA.1
  have he := ((semB_le_iff hr).1 ha).movedForm_sub_sub
    ((semB_le_iff (by positivity)).1 hB) (by linarith) (by linarith)
  have hcost : 128 * r * (2 * s) ≤ r := by
    linarith only [mul_le_mul_of_nonneg_left (show s ≤ 1 / 256 by linarith) hr]
  have h₂ := ((semB_le_iff (by positivity)).2 he).trans
    ((div_Lj_le (by positivity)).trans hcost)
  have h₃ := (sem1_le_iff (by positivity)).2 (he.flat1_of_div (by positivity) hn hβ)
  set M := movedForm (a0 S) A B
  have triangle (p : Seminorm ℂ (Form1 N (SequenceAverages.N0 S))) :
      p M ≤ p (M - B - A) + p A + p B := by
    have h := map_add_le_add p (M - B - A) A
    have h' := map_add_le_add p (M - B) B
    rw [sub_add_cancel] at h h'
    exact h'.trans (add_le_add_left h _)
  constructor
  · linarith only [triangle (semB S X n), h₂, ha, hB]
  · linarith only [triangle (sem1 S X n β), h₃, hcost, hA, hB']

variable {ι : Type*} {G : GaugeGroup N} {l : List ι} {t : ι → ℝ}

/-- **Exponentials of several fields** (Core `lem:several-fields`). The witness is the
ordered product field `factorField`, with the last move at the head of `l`. By `sem1_le_iff`
the hypothesis and the second bound are precisely the three flat numbers. Lie membership
and the product identity are local to the bonds of `X`. -/
theorem several_fields [NeZero N] (hG : G.LieInput) (hn : n ≤ S.k) (hβ : β ≤ 1)
    {F : ι → Form1 N (SequenceAverages.N0 S)}
    (hF : ∀ i ∈ l, sem1 S X n β (F i) ≤ t i)
    (hC : ∀ i ∈ l, ∀ ν, ∀ x ∈ bondsOf (fineSet S X) ν, F i ν x ∈ G.lieC)
    (ht : (l.map t).sum ≤ 1 / 256) :
    semB S X n (factorField (a0 S) F l) ≤ 2 * (l.map t).sum ∧
    sem1 S X n β (factorField (a0 S) F l) ≤ 3 * (l.map t).sum ∧
    ∀ ν, ∀ x ∈ bondsOf (fineSet S X) ν,
      factorField (a0 S) F l ν x ∈ G.lieC ∧
      expU ((Complex.I * aC S) • factorField (a0 S) F l ν x) =
        (l.map fun i ↦ expU ((Complex.I * aC S) • F i ν x)).prod := by
  induction l with
  | nil =>
    refine ⟨by simp, by simp, fun ν x _ ↦ ⟨(G.lieCSubmodule hG).zero_mem, by simp⟩⟩
  | cons i l ih =>
    simp only [List.forall_mem_cons, List.map_cons, List.sum_cons] at hF hC ht
    have hi := (apply_nonneg _ _).trans hF.1
    have hl := (le_add_of_nonneg_left hi).trans ht
    obtain ⟨hB, hB', hprod⟩ := ih hF.2 hC.2 hl
    obtain ⟨h₂, h₃⟩ := movedForm_step hn hβ hF.1 hB hB' ht
    refine ⟨h₂, h₃, fun ν x hx ↦ ?_⟩
    have hs : 0 ≤ (l.map t).sum := by linarith only [(apply_nonneg _ _).trans hB]
    have hA := (sem1_le_iff hi).1 hF.1
    have hA' : Lip1 S X n (t i) (F i) := ⟨hA.sup, hA.grad⟩
    have hb := (semB_le_iff (by positivity)).1 hB
    obtain ⟨hm, he⟩ := hprod ν x hx
    obtain ⟨he', hm', -⟩ := psi_bond hG (a0_pos S)
      ((hA'.a0_mul_norm_le hx).trans (by linarith))
      ((hb.a0_mul_norm_le hx).trans (by linarith)) (hC.1 ν x hx) hm
    refine ⟨hm', he'.trans ?_⟩
    rw [List.map_cons, List.prod_cons, ← he]

end CoreLean.WilsonLoop

end
