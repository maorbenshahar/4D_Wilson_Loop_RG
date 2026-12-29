module

public import CoreLean.WilsonLoop.Core.CurrentMoveForms
public import CoreLean.WilsonLoop.Core.FactorFieldProduct
public import CoreLean.WilsonLoop.Core.LinkFieldModulus
public import CoreLean.WilsonLoop.Core.StageFrameSettings
public import CoreLean.WilsonLoop.Core.ThirdLinkDataComponents
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Normed.Ring.ListProdExp

/-!
# Products of the stage fields in the label unit

## Main statements

* `unitNorm_factorField_le` bounds an ordered product at a single site.
* `LocalisedSetting.unitNorm_add_unitHolder_factorField_le` includes the modulus
  used by Core `prop:third-configuration`.

## Implementation notes

The logarithm is `factorField` in multiplication order. The nonlinear remainder
of two factors gains the ratio of the fine spacing to the unit. For the modulus
this ratio is bounded by the normalised distance between distinct sites.
Only the nonlinear term incurs a constant at each multiplication.

## References

Core `lem:stage-frame` (ii), `lem:product`, `eq:product-lipschitz`, `eq:unit-norms`.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks LatticeKappa LatticePaths Transports

variable {N : ℕ} {S : Scales} {G : GaugeGroup N} {U : Config N S.size}
  {A B : Form1 N S.size} {x z : Site S.size} {a r s : ℝ}

/-- The part of the product beyond the two linear terms retains a factor `a₀/a`
in both components of the unit norm (Core `lem:product`, `lem:stage-frame`). -/
theorem unitNorm_movedForm_sub_sub_le (hU : IsGField G U) (ha : S.spacing 0 ≤ a)
    (hA : unitNorm U A a x ≤ r) (hB : unitNorm U B a x ≤ s)
    (hr : r ≤ 1 / 8) (hs : s ≤ 1 / 8) :
    unitNorm U (movedForm (S.spacing 0) A B - A - B) a x ≤
      192 * r * s * (S.spacing 0 / a) := by
  have h₀ := S.spacing_pos 0
  have ap := h₀.trans_le ha
  have rp := (unitNorm_nonneg ap.le).trans hA
  have sp := (unitNorm_nonneg ap.le).trans hB
  have va (ν : Fin 4) := (mul_norm_le_unitNorm ap.le ν).trans hA
  have vb (ν : Fin 4) := (mul_norm_le_unitNorm ap.le ν).trans hB
  have small {M : Matrix (Fin N) (Fin N) ℂ} (h : a * ‖M‖ ≤ 1 / 8) :=
    (mul_le_mul_of_nonneg_right ha (norm_nonneg _)).trans h
  refine (unitNorm_le_add ap.le (p := 64 * r * s * (S.spacing 0 / a))
    (q := 128 * r * s * (S.spacing 0 / a)) (by positivity) (by positivity)
    (fun ν ↦ ?_) fun ⟨μ, ν⟩ ↦ ?_).trans_eq (by ring)
  · simp only [Pi.sub_apply, sub_right_comm _ (A ν x) (B ν x)]
    refine (mul_le_mul_of_nonneg_left (norm_movedForm_sub_sub_le h₀ A B
      (small ((va ν).trans hr)) (small ((vb ν).trans hs))) ap.le).trans ?_
    calc
      _ = 64 * (a * ‖A ν x‖) * (a * ‖B ν x‖) * (S.spacing 0 / a) := by field_simp
      _ ≤ _ := by gcongr <;> [exact va ν; exact vb ν]
  · have va' := (mul_norm_add_unit_le hU ha μ ν).trans hA
    have vb' := (mul_norm_add_unit_le hU ha μ ν).trans hB
    have h := norm_inv_smul_psi_sub_sub_sub_le h₀ (small ((va ν).trans hr))
      (small ((vb ν).trans hs))
      (X' := Ad (U μ x) (A ν (x + unit _ μ))) (by
        rw [G.opNorm_Ad (hU μ x)]
        exact small (va'.trans hr))
      (Y' := Ad (U μ x) (B ν (x + unit _ μ))) (by
        rw [G.opNorm_Ad (hU μ x)]
        exact small (vb'.trans hs))
    rw [← Ad_smul, ← Ad_smul, ← Ad_psi, ← Ad_smul, ← movedForm_apply, ← movedForm_apply,
      ← spacing_smul_gradU, ← spacing_smul_gradU, ← spacing_smul_gradU,
      ← smul_sub, ← smul_sub, ← gradU_sub, ← gradU_sub, norm_smul, norm_smul, norm_smul,
      Complex.norm_real, Real.norm_of_nonneg h₀.le, G.opNorm_Ad (hU μ x)] at h
    have h₁ := mul_le_mul vb' ((sq_mul_norm_gradU_le_unitNorm ap.le (μ, ν)).trans hA)
      (by positivity) sp
    have h₂ := mul_le_mul (va ν) ((sq_mul_norm_gradU_le_unitNorm ap.le (μ, ν)).trans hB)
      (by positivity) rp
    rw [← mul_div_assoc, le_div_iff₀ ap]
    apply le_of_mul_le_mul_left _ h₀
    linarith only [mul_le_mul_of_nonneg_left h (pow_pos ap 3).le,
      mul_le_mul_of_nonneg_left h₁ (sq_nonneg (S.spacing 0)),
      mul_le_mul_of_nonneg_left h₂ (sq_nonneg (S.spacing 0))]

private theorem unitNorm_product_le (hU : IsGField G U) (ha : S.spacing 0 ≤ a)
    (hA : unitNorm U A a x ≤ r) (hB : unitNorm U B a x ≤ s)
    (hr : r ≤ 1 / 8) (hs : s ≤ 1 / 8) :
    unitNorm U (movedForm (S.spacing 0) A B) a x ≤ r + s + 192 * r * s := by
  have ap := (S.spacing_pos 0).trans_le ha
  have rp := (unitNorm_nonneg ap.le).trans hA
  have sp := (unitNorm_nonneg ap.le).trans hB
  have h := (unitNorm_movedForm_sub_sub_le hU ha hA hB hr hs).trans
    (mul_le_of_le_one_right (by positivity) (div_le_one_of_le₀ ha ap.le))
  set F := movedForm (S.spacing 0) A B
  have ht := unitNorm_sub_le (U := U) (x := x) (c := F - A - B) (c' := -B) ap.le
  have hu := unitNorm_sub_le (U := U) (x := x) (c := F - A) (c' := -A) ap.le
  rw [sub_neg_eq_add, sub_add_cancel, unitNorm_neg] at ht hu
  linarith

/-- The two-factor estimate of Core `lem:product` in the affine form used
for the incoming base in `lem:stage-frame` (a),(d). -/
theorem unitNorm_movedForm_le_affine (hU : IsGField G U) (ha : S.spacing 0 ≤ a)
    (hA : unitNorm U A a x ≤ r) (hB : unitNorm U B a x ≤ s)
    (hr : r ≤ 1 / 8) (hs : s ≤ 1 / 8) :
    unitNorm U (movedForm (S.spacing 0) A B) a x ≤ (1 + 192 * r) * s + r :=
  (unitNorm_product_le hU ha hA hB hr hs).trans_eq (by ring)

namespace LocalisedSetting

variable {e e' R R' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT}
  {𝔖 : LocalisedSetting he R he' R'} {β : ℝ}

local notation "u" => DomainSeq.spacingAt (LocalisedSetting.D 𝔖) x

/-- The loss from dividing by the Hölder modulus is at most `a/a₀`
(Core `lem:stage-frame` (ii), for the modulus in `prop:third-configuration`). -/
private theorem unitHolder_le_of_spacing_ratio (hU : IsGField G U)
    (hβ : 0 ≤ β) (hβ' : β ≤ 1) (hr : 0 ≤ r)
    (h : ∀ z, d1 x z ≤ S.L ^ 𝔖.D.toDomSeq.sc x →
      unitNorm U A u z ≤ r * (S.spacing 0 / u)) :
    𝔖.unitHolder β U A x ≤ 2 * r := by
  refine (unitHolder_le_iff (by positivity)).2 fun z _ γ hn hd _ ↦ ?_
  have ap := 𝔖.D.spacingAt_pos x
  have h₀ := S.spacing_pos 0
  have h₁ : S.spacing 0 / u ≤ ((d1 x z : ℝ) / S.L ^ 𝔖.D.toDomSeq.sc x) ^ β := by
    have hp : (1 : ℝ) ≤ d1 x z := by
      exact_mod_cast (dinf_pos.2 hn).trans_le (dinf_le_d1 x z)
    refine le_trans (b := ((d1 x z : ℝ) / S.L ^ 𝔖.D.toDomSeq.sc x) ^ (1 : ℝ)) ?_
      (Scales.div_L_pow_rpow_le le_rfl hβ hβ' hd)
    rw [Real.rpow_one, ← S.spacing_zero_mul_div_spacing]
    exact div_le_div_of_nonneg_right (le_mul_of_one_le_right h₀.le hp) ap.le
  refine le_trans (b := 2 * r * (S.spacing 0 / u)) ?_
    (mul_le_mul_of_nonneg_left h₁ (by positivity))
  rw [← le_div_iff₀' (by positivity)]
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i ↦ ?_
  rw [le_div_iff₀' (by positivity)]
  refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (sq_nonneg _)).trans ?_
  rw [G.opNorm_Ad (hU.hol_mem γ), mul_add]
  linarith only [((sq_mul_norm_gradU_le_unitNorm ap.le i).trans (h z hd)),
    ((sq_mul_norm_gradU_le_unitNorm ap.le i).trans (h x (by simp [d1_self])))]

private theorem unitHolder_le_sub_add (A B : Form1 N S.size) :
    𝔖.unitHolder β U A x ≤ 𝔖.unitHolder β U (A - B) x + 𝔖.unitHolder β U B x := by
  refine (unitHolder_le_iff (add_nonneg unitHolder_nonneg unitHolder_nonneg)).2
    fun z hz γ hn hd hγ ↦ ?_
  have h := gradIncrement_sub_le (U := U) (x := x) (z := z) (γ := γ) (c := A - B) (c' := -B)
  rw [sub_neg_eq_add, sub_add_cancel, gradIncrement_neg] at h
  rw [add_mul]
  refine (mul_le_mul_of_nonneg_left h (sq_nonneg _)).trans ?_
  rw [mul_add]
  exact add_le_add (gradIncrement_le_unitHolder hz hn hd hγ)
    (gradIncrement_le_unitHolder hz hn hd hγ)

/-- The combined norm has a quadratic error for two small factors, uniformly
in the unit and in `0 ≤ β ≤ 1` (Core `lem:stage-frame`, `prop:third-configuration`). -/
theorem unitNorm_add_unitHolder_movedForm_le (hU : IsGField G U) (hx : x ∈ 𝔖.Y)
    (hβ : 0 ≤ β) (hβ' : β ≤ 1)
    (hA : unitNorm U A u x + 𝔖.unitHolder β U A x ≤ r)
    (hB : unitNorm U B u x + 𝔖.unitHolder β U B x ≤ s)
    (hr : r ≤ 1 / 40) (hs : s ≤ 1 / 40) :
    unitNorm U (movedForm (S.spacing 0) A B) u x +
      𝔖.unitHolder β U (movedForm (S.spacing 0) A B) x ≤ r + s + 9792 * r * s := by
  have ap := 𝔖.D.spacingAt_pos x
  have h₁ := (le_add_of_nonneg_right unitHolder_nonneg).trans hA
  have h₂ := (le_add_of_nonneg_right unitHolder_nonneg).trans hB
  have rp := (unitNorm_nonneg ap.le).trans h₁
  have sp := (unitNorm_nonneg ap.le).trans h₂
  have ha : S.spacing 0 ≤ u := S.spacing_monotone (Nat.zero_le _)
  set F := movedForm (S.spacing 0) A B
  have hh : 𝔖.unitHolder β U (F - A - B) x ≤ 2 * (192 * (5 * r) * (5 * s)) := by
    refine unitHolder_le_of_spacing_ratio hU hβ hβ' (by positivity) fun z hz ↦ ?_
    exact unitNorm_movedForm_sub_sub_le hU ha
      (𝔖.unitNorm_le_of_unitHolder_le hU hβ hx h₁
        ((le_add_of_nonneg_left (unitNorm_nonneg ap.le)).trans hA) hz)
      (𝔖.unitNorm_le_of_unitHolder_le hU hβ hx h₂
        ((le_add_of_nonneg_left (unitNorm_nonneg ap.le)).trans hB) hz)
      (by linarith) (by linarith)
  have ht := unitNorm_product_le hU ha (A := A) (B := B) (x := x) le_rfl le_rfl
    (by linarith) (by linarith)
  have hg (P Q : Form1 N S.size) :=
    unitHolder_le_sub_add (𝔖 := 𝔖) (U := U) (β := β) (x := x) P Q
  linarith only [hA, hB, hh, ht, hg F A, hg (F - A) B,
    mul_le_mul h₁ h₂ (unitNorm_nonneg ap.le) rp]

end LocalisedSetting

section Product

variable {ι : Type*} {Y : ι → Form1 N S.size} {l : List ι} {p : ι → ℝ}

/-- Sum a quadratic product estimate in multiplication order. The factor two
is paid only once, as in Core `lem:stage-frame` (ii). -/
private theorem factorField_le_of_quadratic {q : Form1 N S.size → ℝ} (hq : q 0 = 0)
    (hstep : ∀ {A B r s}, q A ≤ r → q B ≤ s → r ≤ 1 / 40 → s ≤ 1 / 40 →
      q (movedForm (S.spacing 0) A B) ≤ r + s + 9792 * r * s)
    (hp : ∀ i ∈ l, 0 ≤ p i) (h : ∀ i ∈ l, q (Y i) ≤ p i)
    (hs : (l.map p).sum ≤ 1 / 20000) :
    q (factorField (S.spacing 0) Y l) ≤ 2 * (l.map p).sum := by
  induction l with
  | nil => simp [hq]
  | cons i l ih =>
    simp only [List.forall_mem_cons, List.map_cons, List.sum_cons] at hp h hs
    have ht := List.sum_nonneg (List.forall_mem_map.2 hp.2)
    have ht' := (le_add_of_nonneg_left hp.1).trans hs
    rw [factorField_cons, List.map_cons, List.sum_cons]
    refine (hstep h.1 (ih hp.2 h.2 ht') (by linarith) (by linarith)).trans ?_
    linarith only [hp.1, mul_le_mul_of_nonneg_left ht' hp.1]

/-- The product field in one unit, given bounds at just the site in question
(Core `lem:stage-frame` (ii)). The exponential identity is at all bonds starting there. -/
theorem unitNorm_factorField_le (hU : IsGField G U) (ha : S.spacing 0 ≤ a)
    (h : ∀ i ∈ l, unitNorm U (Y i) a x ≤ p i) (hs : (l.map p).sum ≤ 1 / 20000) :
    unitNorm U (factorField (S.spacing 0) Y l) a x ≤ 2 * (l.map p).sum ∧
    ∀ μ, expU ((Complex.I * S.spacing 0) • factorField (S.spacing 0) Y l μ x) =
      (l.map fun i ↦ expU ((Complex.I * S.spacing 0) • Y i μ x)).prod := by
  have ap := (S.spacing_pos 0).trans_le ha
  have hp (i) (hi : i ∈ l) := (unitNorm_nonneg ap.le).trans (h i hi)
  have bound {t : List ι} (ht : ∀ i ∈ t, unitNorm U (Y i) a x ≤ p i)
      (ht' : (t.map p).sum ≤ 1 / 20000) :
      unitNorm U (factorField (S.spacing 0) Y t) a x ≤ 2 * (t.map p).sum := by
    refine factorField_le_of_quadratic (q := fun A ↦ unitNorm U A a x) unitNorm_zero
      (fun {A B r s} hA hB hr hs ↦ ?_) (fun i hi ↦ (unitNorm_nonneg ap.le).trans (ht i hi)) ht ht'
    have rp := (unitNorm_nonneg ap.le).trans hA
    have sp := (unitNorm_nonneg ap.le).trans hB
    exact (unitNorm_product_le hU ha hA hB (by linarith) (by linarith)).trans
      (by linarith [mul_nonneg rp sp])
  refine ⟨bound h hs, fun μ ↦ ?_⟩
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.forall_mem_cons, List.map_cons, List.sum_cons] at hp h hs
    have ht := List.sum_nonneg (List.forall_mem_map.2 hp.2)
    have ht' := (le_add_of_nonneg_left hp.1).trans hs
    have small {A : Form1 N S.size} {t : ℝ} (hA : unitNorm U A a x ≤ t) (ht : t < 1 / 4) :
        S.spacing 0 * ‖A μ x‖ < 1 / 4 :=
      ((mul_le_mul_of_nonneg_right ha (norm_nonneg _)).trans
        ((mul_norm_le_unitNorm ap.le μ).trans hA)).trans_lt ht
    rw [factorField_cons, expU_movedForm (small h.1 (by linarith))
      (small (bound h.2 ht') (by linarith)), ih h.2 ht' hp.2, List.map_cons, List.prod_cons]

/-- The product field including its modulus, at a site of the setting, for the full
range of exponents of Core `prop:third-configuration` (proof of `lem:stage-frame` (ii)). -/
theorem LocalisedSetting.unitNorm_add_unitHolder_factorField_le [NeZero N]
    {e e' R R' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT} {𝔖 : LocalisedSetting he R he' R'}
    {β : ℝ} (hU : IsGField G U) (hx : x ∈ 𝔖.Y) (hβ : 0 ≤ β) (hβ' : β ≤ 1)
    (h : ∀ i ∈ l, unitNorm U (Y i) (𝔖.D.spacingAt x) x + 𝔖.unitHolder β U (Y i) x ≤ p i)
    (hs : (l.map p).sum ≤ 1 / 20000) :
    unitNorm U (factorField (S.spacing 0) Y l) (𝔖.D.spacingAt x) x +
      𝔖.unitHolder β U (factorField (S.spacing 0) Y l) x ≤ 2 * (l.map p).sum := by
  exact factorField_le_of_quadratic
    (q := fun B ↦ unitNorm U B (𝔖.D.spacingAt x) x + 𝔖.unitHolder β U B x)
    (by rw [unitNorm_zero, unitHolder_zero, add_zero])
    (unitNorm_add_unitHolder_movedForm_le hU hx hβ hβ')
    (fun i hi ↦ (add_nonneg (unitNorm_nonneg (𝔖.D.spacingAt_pos x).le)
      unitHolder_nonneg).trans (h i hi)) h hs

end Product

/-- Reducing the unit from `a` to `a'` saves at least `a'/a` on the modulus too.
Only the comparison of units at the site is needed (Core `lem:stage-frame` (ii)). -/
theorem LocalisedSetting.unitHolder_le_div_mul
    {e e' R R' f f' T T' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT}
    {hf : f ≤ S.mT} {hf' : f' ≤ S.mT} {𝔖 : LocalisedSetting he R he' R'}
    {𝔗 : LocalisedSetting hf T hf' T'} {β : ℝ} (hβ : 0 ≤ β)
    (hx : x ∈ 𝔖.Y) (hsc : 𝔗.D.toDomSeq.sc x ≤ 𝔖.D.toDomSeq.sc x) :
    𝔗.unitHolder β U A x ≤ 𝔗.D.spacingAt x / 𝔖.D.spacingAt x * 𝔖.unitHolder β U A x := by
  have ha := 𝔖.D.spacingAt_pos x
  have hb := 𝔗.D.spacingAt_pos x
  have hq := div_pos hb ha
  refine (unitHolder_le_iff (mul_nonneg hq.le unitHolder_nonneg)).2
    fun z _ γ hn hd hγ ↦ ?_
  have hd' := hd.trans (Nat.pow_le_pow_right S.L_pos hsc)
  have hab : 𝔗.D.spacingAt x ≤ 𝔖.D.spacingAt x := S.spacing_monotone hsc
  have hsq : 𝔗.D.spacingAt x ^ 2 ≤ 𝔗.D.spacingAt x / 𝔖.D.spacingAt x *
      𝔖.D.spacingAt x ^ 2 := by
    rw [sq, sq, ← mul_assoc, div_mul_cancel₀ _ ha.ne']
    gcongr
  refine (mul_le_mul_of_nonneg_right hsq gradIncrement_nonneg).trans ?_
  rw [mul_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_left
    ((gradIncrement_le_unitHolder (𝔖.mem_X_of_d1_le hx hd') hn hd' hγ).trans
      (mul_le_mul_of_nonneg_left (Scales.div_L_pow_rpow_le hsc hβ le_rfl hd) unitHolder_nonneg))
    hq.le

/-- Ordered gauge factors whose distances from one sum to at most one give
the factor two in Core `lem:stage-frame` (ii). -/
theorem norm_stageGauge_sub_one_le {ι R : Type*} [SeminormedRing R]
    {l : List ι} {g : ι → Rˣ} {p : ι → ℝ}
    (h : ∀ i ∈ l, ‖(g i : R) - 1‖ ≤ p i) (hs : (l.map p).sum ≤ 1) :
    ‖((l.map g).prod : R) - 1‖ ≤ 2 * (l.map p).sum := by
  have hp := List.sum_nonneg (List.forall_mem_map.2
    (fun i hi ↦ (norm_nonneg _).trans (h i hi)))
  have h₁ := List.norm_prod_sub_one_le (l.map fun i ↦ (g i : R))
  have h₂ := List.norm_prod_map_le_exp_sum (R := ℝ) (l := l)
    (f := fun i ↦ 1 + ‖(g i : R) - 1‖) (g := p) (by simp) fun i hi ↦ by
      rw [Real.norm_of_nonneg (by positivity), add_comm]
      exact (add_le_add_left (h i hi) 1).trans (Real.add_one_le_exp _)
  have h₃ := Real.abs_exp_sub_one_le (x := (l.map p).sum) (by rwa [abs_of_nonneg hp])
  rw [abs_of_nonneg hp] at h₃
  change ‖Units.coeHom R (l.map g).prod - 1‖ ≤ _
  rw [map_list_prod, List.map_map]
  rw [List.map_map] at h₁
  rw [Real.norm_eq_abs] at h₂
  exact h₁.trans ((sub_le_sub ((le_abs_self _).trans h₂) le_rfl).trans
    ((le_abs_self _).trans h₃))

namespace Label.AreSmallOld

open SmallFieldBlocks

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
  {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {X : Finset (C.pi n ℓ.ord_le).Idx}
  {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ
local notation "hole" => Label.chainNbhd ℓ (ROperationParams.toOperationParams P) 𝒳 2
local notation "ord" => OperationParams.oldOrder (ROperationParams.toOperationParams P) n
local notation "σ" => C.M * C.R (ord + 1) * C.L ^ (ord + 1)
local notation "r₉" => 9 * C.L ^ (CubeTestParams.eMc
  (BoundaryParams.toCubeTestParams (StageNumbers.toBoundaryParams 𝔫))) * C.L ^ ord
local notation "old" => chainOldSeq h𝒳 hL
local notation "stages" =>
  List.range (OperationParams.depth (ROperationParams.toOperationParams P) + 1)

variable {Y : Finset (C.pi n ℓ.ord_le).Idx → ℕ → Form1 N C.size}
  {k₂ : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
  {kX eX : Finset (C.pi n ℓ.ord_le).Idx → Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
  {KE δ ϑ δn δmax : ℝ} {δ' : ℕ → ℝ} {ω : Finset (C.pi n ℓ.ord_le).Idx → ℝ}
  {D : Finset (C.pi n ℓ.ord_le).Idx → Site C.size → ℝ}
  {d : Finset (C.pi n ℓ.ord_le).Idx → Site C.size → ℕ → ℝ}
  {V : Config N C.size}

variable (P Y) in
/-- The product in Core `lem:stage-frame` (ii), with stage zero on the left. -/
def stageFrameProduct (X : Finset (C.pi n ℓ.ord_le).Idx) : Form1 N C.size :=
  factorField (C.spacing 0) (Y X) stages

variable (h𝒳 hL) in
/-- The source of stage `m` measured in the unit of the label at `x`, as in
the sum in the proof of Core `lem:stage-frame` (ii). -/
def stageInLabelUnit (hX : X ∈ 𝒳) (x : Site C.size) (p : ℕ → ℝ) (m : ℕ) : ℝ :=
  ℓ.toDomainSeq.spacingAt x / ((h𝒳 X hX).stageSeq hL m).spacingAt x * p m

variable {hX : X ∈ 𝒳} {x : Site C.size} {p : ℕ → ℝ}

/-- The pointwise estimate of Core `lem:stage-frame` (ii), before estimating
the sum of the sources, and the product identity at the bonds starting at `x`. -/
theorem stageFrameProduct_le (hV : IsGField G V)
    (hy : ∀ m ≤ P.depth, unitNorm V (Y X m) (((h𝒳 X hX).stageSeq hL m).spacingAt x) x ≤ p m)
    (hp : ((stages).map (h𝒳.stageInLabelUnit hL hX x p)).sum ≤ 1 / 20000) :
    unitNorm V (stageFrameProduct (ℓ := ℓ) P Y X) (ℓ.toDomainSeq.spacingAt x) x ≤
        2 * ((stages).map (h𝒳.stageInLabelUnit hL hX x p)).sum ∧
      ∀ μ, expU ((Complex.I * C.spacing 0) • stageFrameProduct (ℓ := ℓ) P Y X μ x) =
        ((stages).map fun m ↦ expU ((Complex.I * C.spacing 0) • Y X m μ x)).prod := by
  refine unitNorm_factorField_le hV (C.spacing_monotone (Nat.zero_le _)) (fun m hm ↦ ?_) hp
  have ha := ℓ.toDomainSeq.spacingAt_pos x
  have hb := ((h𝒳 X hX).stageSeq hL m).spacingAt_pos x
  refine (unitNorm_le_div_mul ha.le hb (DomainSeq.spacingAt_le_of_Ω_subset
    ((h𝒳 X hX).Ω_subset_stageΩ m) x)).trans ?_
  exact mul_le_mul_of_nonneg_left (hy m (Nat.le_of_lt_succ (List.mem_range.1 hm)))
    (div_nonneg ha.le hb.le)

/-- The modulus of the product on the label, for the third setting in
`prop:third-configuration`. The sum here uses the modulus sources of (i).
No change to their rate is made. -/
theorem stageFrameProduct_holder_le [NeZero N] (hV : IsGField G V)
    {β : ℝ} (hβ : 0 ≤ β) (hβ' : β ≤ 1) (Y₁ : Finset (Site C.size))
    (hx : x ∈ ℓ.stageFrameSupport P.toOperationParams 𝒳 X 0)
    (hx₁ : x ∈ (h𝒳.thirdSetting 𝔫.toBoundaryParams hL Y₁).Y)
    (hy : ∀ m ≤ P.depth,
      unitNorm V (Y X m) (((h𝒳 X hX).stageSeq hL m).spacingAt x) x +
      (h𝒳.stageFrameSetting 𝔫.toBoundaryParams hL hX m).unitHolder β V (Y X m) x ≤ p m)
    (hp : ((stages).map (h𝒳.stageInLabelUnit hL hX x p)).sum ≤ 1 / 20000) :
    unitNorm V (stageFrameProduct (ℓ := ℓ) P Y X) (ℓ.toDomainSeq.spacingAt x) x +
      (h𝒳.thirdSetting 𝔫.toBoundaryParams hL Y₁).unitHolder β V
        (stageFrameProduct (ℓ := ℓ) P Y X) x ≤
        2 * ((stages).map (h𝒳.stageInLabelUnit hL hX x p)).sum := by
  refine LocalisedSetting.unitNorm_add_unitHolder_factorField_le (S := C.toScales)
    (𝔖 := h𝒳.thirdSetting 𝔫.toBoundaryParams hL Y₁) (Y := Y X) (l := stages)
    (p := h𝒳.stageInLabelUnit hL hX x p) hV hx₁ hβ hβ' (fun m hm ↦ ?_) hp
  have hsub : ∀ i, ℓ.toDomainSeq.Ω i ⊆ ((h𝒳 X hX).stageSeq hL m).Ω i :=
    (h𝒳 X hX).Ω_subset_stageΩ m
  have hsc := (((h𝒳 X hX).stageSeq hL m).toDomSeq.mem_iff x _).1
    (hsub _ (ℓ.toDomainSeq.toDomSeq.mem_sc x))
  have ha := ℓ.toDomainSeq.spacingAt_pos x
  have hb := ((h𝒳 X hX).stageSeq hL m).spacingAt_pos x
  have hx' : x ∈ (h𝒳.stageFrameSetting 𝔫.toBoundaryParams hL hX m).Y :=
    Label.stageFrameSupport_mono (Nat.zero_le _) hx
  refine (add_le_add (unitNorm_le_div_mul ha.le hb (C.spacing_monotone hsc))
    (LocalisedSetting.unitHolder_le_div_mul (𝔗 := h𝒳.thirdSetting 𝔫.toBoundaryParams hL Y₁)
      (𝔖 := h𝒳.stageFrameSetting 𝔫.toBoundaryParams hL hX m) hβ hx' hsc)).trans ?_
  have hm' := mul_le_mul_of_nonneg_left (hy m (Nat.le_of_lt_succ (List.mem_range.1 hm)))
    (div_nonneg ha.le hb.le)
  rw [mul_add] at hm'
  exact hm'

variable (h𝒳 hL 𝔫 Y V k₂ kX eX KE δ ϑ δn δmax δ' ω D d) in
/-- Remaining source and gauge input to the product argument in Core `lem:stage-frame`
(ii). The field sources are given in the individual units. The bounds on their
weighted sum and on the link factors are separate from (i), which bounds only
the fields. The factors are listed in multiplication order after removing `k̄₂`. -/
structure HasStageProductSources (hX : X ∈ 𝒳) : Prop where
  field : ∀ x ∈ siteNbhd (ℓ.componentInterior X 2) (3 * C.L ^ n),
    (∀ z ∈ hole, σ ≤ 2 * dinf x z) → ∃ p : ℕ → ℝ,
      (∀ m ≤ P.depth, unitNorm V (Y X m) (((h𝒳 X hX).stageSeq hL m).spacingAt x) x ≤ p m) ∧
      ((stages).map (h𝒳.stageInLabelUnit hL hX x p)).sum ≤ 1 / 20000 ∧
      2 * ((stages).map (h𝒳.stageInLabelUnit hL hX x p)).sum ≤
        stageFieldBound C n KE δ ϑ δn δ' (ℓ.toDomainSeq.toDomSeq.sc x)
          ((old).spacingAt x) (D X x) (d X x) (ω X)
  gauge : ∀ y ∈ detB ℓ.toDomainSeq.toDomSeq,
    y ∈ siteNbhd (ℓ.componentInterior X 2) (3 * C.L ^ n) → y ∉ siteNbhd hole r₉ →
      kX X y = k₂ (bc (old).toDomSeq y) * eX X y ∧
      ((∀ z ∈ hole, σ ≤ 2 * dinf y z) → ∃ (g : ℕ → GLN) (p : ℕ → ℝ),
        eX X y = ((stages).map g).prod ∧ (∀ m ≤ P.depth, ‖(g m : Mat) - 1‖ ≤ p m) ∧
        ((stages).map p).sum ≤ 1 ∧
        2 * ((stages).map p).sum ≤ KE * (δn + (old).spacingAt y / C.spacing n *
          Real.exp (-(1 / 2) * δ * D X y) * ϑ + P.depth * δmax) + ω X)

/-- The product step of Core `lem:stage-frame` (ii), at precisely the sites and
determining points used for the third link, given the summed source bounds. -/
theorem HasStageProductSources.isStageFrameBounds (hV : IsGField G V)
    (H : h𝒳.HasStageProductSources hL 𝔫 Y k₂ kX eX KE δ ϑ δn δmax δ' ω D d V hX) :
    h𝒳.IsStageFrameBounds hL 𝔫 (stageFrameProduct (ℓ := ℓ) P Y)
      k₂ kX eX KE δ ϑ δn δmax δ' ω D d V X where
  field_le x hx hd := by
    obtain ⟨_, hy, hp, hs⟩ := H.field x hx hd
    exact (stageFrameProduct_le hV hy hp).1.trans hs
  gauge_eq y hy hx hfar := (H.gauge y hy hx hfar).1
  error_le y hy hx hfar hd := by
    obtain ⟨g, p, he, hg, hp, hs⟩ := (H.gauge y hy hx hfar).2 hd
    rw [he]
    exact (norm_stageGauge_sub_one_le (g := g)
      (fun i hi ↦ hg i (Nat.le_of_lt_succ (List.mem_range.1 hi))) hp).trans hs

/-- The identity for the zeroth configuration on every bond of `Y'_0`, given
the moves on their respective supports (Core `lem:stage-frame` (i)–(ii)). -/
theorem stageFrameProduct_config (hV : IsGField G V) {W : ℕ → Config N C.size}
    {c : Config N C.size} {κ : Site C.size → GLN}
    (hW : ∀ m ≤ P.depth, EqOnBondsIn (ℓ.stageFrameSupport P.toOperationParams 𝒳 X m)
      (W m) (expMul (C.spacing 0 : ℂ) (Y X m) (W (m + 1))))
    (hc : EqOnBondsIn (ℓ.stageFrameSupport P.toOperationParams 𝒳 X 0) c ((W 0).gauge κ))
    (hs : ∀ x ∈ ℓ.stageFrameSupport P.toOperationParams 𝒳 X 0, ∃ p : ℕ → ℝ,
      (∀ m ≤ P.depth, unitNorm V (Y X m) (((h𝒳 X hX).stageSeq hL m).spacingAt x) x ≤ p m) ∧
      ((stages).map (h𝒳.stageInLabelUnit hL hX x p)).sum ≤ 1 / 20000) :
    EqOnBondsIn (ℓ.stageFrameSupport P.toOperationParams 𝒳 X 0) c
      ((expMul (C.spacing 0 : ℂ) (stageFrameProduct (ℓ := ℓ) P Y X)
        (W (P.depth + 1))).gauge κ) := by
  intro b hb
  obtain ⟨_, hy, hp⟩ := hs _ (mem_bondsIn.1 hb).1
  have ht (k : ℕ) (hk : k ≤ P.depth + 1) :
      W 0 b.1 b.2 = ((List.range k).map fun i ↦
        expU ((Complex.I * C.spacing 0) • Y X i b.1 b.2)).prod * W k b.1 b.2 := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hstep := hW k (by omega) b (bondsIn_mono
        (Label.stageFrameSupport_mono (Nat.zero_le k)) hb)
      rw [ih (by omega), hstep, expMul, List.range_succ, List.map_append, List.prod_append]
      simp [mul_assoc]
  rw [hc b hb, Config.gauge, Config.gauge, expMul, (stageFrameProduct_le hV hy hp).2,
    ← ht _ le_rfl]

/-- At vanishing stages all source, smallness and factor conditions hold
(Core `lem:stage-frame` (ii)). -/
theorem hasStageProductSources_zero (h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳)
    (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G) (hX : X ∈ 𝒳) (V : Config N C.size)
    (k₂ : Site C.size → GLN) (KE δ : ℝ)
    (D : Finset (C.pi n ℓ.ord_le).Idx → Site C.size → ℝ)
    (d : Finset (C.pi n ℓ.ord_le).Idx → Site C.size → ℕ → ℝ) :
    h𝒳.HasStageProductSources hL 𝔫 0 k₂
      (fun _ y ↦ k₂ (bc (h𝒳.chainOldSeq hL).toDomSeq y)) 1 KE δ 0 0 0 0 0 D d V hX where
  field x _ _ := by
    have he : h𝒳.stageInLabelUnit hL hX x 0 = fun _ ↦ 0 := by
      funext m
      simp [stageInLabelUnit]
    refine ⟨0, by simp [unitNorm_zero], ?_, ?_⟩ <;> norm_num [he, stageFieldBound]
  gauge y _ _ _ := by
    refine ⟨by simp, fun _ ↦ ⟨fun _ ↦ 1, fun _ ↦ 0, ?_⟩⟩
    simp

end Label.AreSmallOld

end CoreLean.WilsonLoop
