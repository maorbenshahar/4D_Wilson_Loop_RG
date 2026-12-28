module

public import CoreLean.WilsonLoop.Core.AverageOrderMoved
public import CoreLean.WilsonLoop.Core.FaceLift
public import CoreLean.WilsonLoop.Core.LinearGauge

/-!
# Slowly varying fields in the linear gauge

Let `V = e^{iA}` be a complex configuration on a box of the lattice, with a form `A` which is within
`η` of its values `a_ν = A_ν(y)` at the centre `y`, and `‖a_ν‖ ≤ δ`.  The links of `V` are only
within `O(δ)` of `1`, but its loops are within `O(η + δ²)` of `1`: a constant form is a pure
gauge up to the commutators.  This is seen in the linear gauge `u(z) = e^{i Σ_σ (z - y)_σ a_σ}` of
Core `lem:linear-gauge` (`Core/LinearGauge.lean`), where the links are within `O(η + δ²)` of `1`.

This is how the proof of Core `lem:cut-source-size` uses its bounds of the links, `Crt/R`, and of
the plaquettes and the translates, `Cr(t/R)²`: for `δ = Crt/R` and `η = Cr(t/R)²` a quantity which
is covariant under the gauge transformations near `1`, and known at `V = 1`, is computed at `V` with
an error `Cr(t/R)²`.  This is done here for the first estimate of that proof,
`‖Q^{pl}𝓛⁰ - 1‖ ≤ Cr(t/R)²`.  The Core expands the paths of the average: the transports in each
average have the same endpoints as those of `𝓛⁰`, interchanging two steps costs a plaquette, and the
logarithm has bounded derivatives.  The gauge transformation does the interchanges at once; the map
`Q^{pl}𝓛⁰` is covariant, is `1` at the trivial field, and is Lipschitz near it
(`norm_faceMean_UX_sub_le_mul`).  The power of `t/R` was checked numerically against a transcription
of the definitions, for `L = 3`.

The axial gauge of `RelativeAverageReduce.lean` serves for gauge fields with small plaquettes; here
the field is complex, and the gauge transformation is explicit.

## Main definitions

* `CoreLean.RelativeAverage.IsNearConstantOn y H A δ η`: on the box of radius `H` about `y` the form
  `A` is within `η` of its values at `y`, which are at most `δ`.

## Main statements

* `CoreLean.RelativeAverage.IsNearConstantOn.exists_gauge`: **in the linear gauge the field is
  `e^{iX}` on the box with `‖X‖ ≤ C_H(δ² + η)`**, and the transports of its blocks are covariant.
* `CoreLean.RelativeAverage.exists_norm_faceMean_sub_le_of_isNearConstantOn`: the first estimate of
  the lift on one scale, **`‖Q^{pl}𝓛⁰ - 1‖ ≤ C(δ² + η)`**, with `C` depending on `L` only.

## References

* Core `lem:linear-gauge`, `lem:cut-source-size` (the estimates of `Q^{pl}𝓛⁰` and `D_X𝓛`),
  `prop:relative-average`(ii).
-/

@[expose] public section

open Matrix NormedSpace

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace RelativeAverage

open LatticePaths BlockPaths AxialReference AverageHolo RegularAverages RetainedUnit

variable {N n : ℕ} [NeZero N] [NeZero n]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- **A form which is nearly constant on the box of radius `H` about `y`**: its values at `y` are
at most `δ`, and on the bonds of the box it is within `η` of them. -/
structure IsNearConstantOn (y : Site n) (H : ℕ) (A : Form1 N n) (δ η : ℝ) : Prop where
  /-- The values at the centre. -/
  norm_centre_le : ∀ ν, ‖A ν y‖ ≤ δ
  /-- The variation on the box. -/
  norm_sub_le : ∀ ν z, Bm y H z → Bm y H (z + unit n ν) → ‖A ν z - A ν y‖ ≤ η

/-- The coordinates of the centre are `0`. -/
theorem rep_self {H : ℕ} (hn : 2 * H + 2 ≤ n) (y : Site n) : rep y H y = 0 := by
  have h := rep_ofs y H (v := 0) fun σ ↦ by simp only [Pi.zero_apply]; omega
  rwa [show ofs y 0 = y by funext σ; simp [ofs]] at h

/-- The centre lies in its box. -/
theorem bm_self {H : ℕ} (hn : 2 * H + 2 ≤ n) (y : Site n) : Bm y H y := by
  rw [Bm, rep_self hn]
  exact inM_zero H

/-- A site given by an offset in the box lies in the box. -/
theorem bm_ofs_of_two_mul_le {H : ℕ} (hn : 2 * H + 1 ≤ n) (y : Site n) {v : Fin 4 → ℤ}
    (hv : InM H v) : Bm y H (ofs y v) := by
  rw [Bm, rep_ofs y H fun σ ↦ by have := hv σ; omega]
  exact hv

/-- The coordinates of the second end of a bond of the box, for `2H + 2 ≤ n` (upstream's `rep_succ`
and `rep_add_unit_R` are for `4H + 4 ≤ n`). -/
theorem rep_add_unit_of_bm {H : ℕ} (hn : 2 * H + 2 ≤ n) {y z : Site n} (hz : Bm y H z) (ν : Fin 4) :
    rep y H (z + unit n ν) = rep y H z + Pi.single ν 1 := by
  have h := rep_ofs y H (v := rep y H z + Pi.single ν 1) fun σ ↦ by
    have := hz σ
    rw [Pi.add_apply]
    by_cases hσ : σ = ν
    · subst hσ
      rw [Pi.single_eq_same]
      omega
    · rw [Pi.single_eq_of_ne hσ]
      omega
  rwa [ofs_add_single, StraightExtension.ofs_rep, one_zsmul] at h

/-- **The offsets from the centre are linear coordinates on the box** (`LinChart`, the coordinates
of Core `lem:linear-gauge`). -/
theorem linChart_rep {H : ℕ} (hn : 2 * H + 2 ≤ n) (y : Site n) :
    WilsonLoop.LinChart {z | Bm y H z} y (rep y H) (4 * H) where
  zero := rep_self hn y
  step κ _ hz := rep_add_unit_of_bm hn hz.1 κ
  bound z hz := by
    refine (Finset.sum_le_sum fun ν _ ↦ (?_ : _ ≤ (H : ℝ))).trans_eq (by simp)
    exact_mod_cast abs_le.2 (hz ν)

/-- The constant of the reduction to the linear gauge on a box of radius `H`. -/
def linearGaugeConst (H : ℕ) : ℝ := 2 ^ 36 * ((H : ℝ) + 1) ^ 2

theorem linearGaugeConst_pos (H : ℕ) : 0 < linearGaugeConst H := by
  unfold linearGaugeConst
  positivity

/-- **The linear gauge of a nearly constant field** (Core, the proof of `lem:cut-source-size`): let
`V = e^{iA}` on a box of radius `H ≥ h`, with a form `A` within `η` of its values at the centre `y`,
which are at most `δ`, and `δ² + η` small.  Then there is a complex gauge transformation `u` with
`u(y) = 1`, near `1` on the box, such that `V^u = e^{iX}` there with `‖X‖ ≤ C_H(δ² + η)`; and the
transports of the blocks in the box are covariant under it.  With `δ = Crt/R` and `η = Cr(t/R)²` the
bound is `Cr(t/R)²`. -/
theorem IsNearConstantOn.exists_gauge {h H : ℕ} (hhH : h ≤ H) (hn : 2 * H + 2 ≤ n)
    (hn' : 4 * h + 2 ≤ n) {y : Site n} {δ η : ℝ} {A : Form1 N n} (hA : IsNearConstantOn y H A δ η)
    (hη : 0 ≤ η) (hs : linearGaugeConst H * (δ ^ 2 + η) ≤ 1) {V : Config N n}
    (hV : ∀ ν z, Bm y H z → Bm y H (z + unit n ν) → V ν z = UX A ν z) :
    ∃ (u : Site n → GLN) (X : Form1 N n), ‖X‖ ≤ linearGaugeConst H * (δ ^ 2 + η) ∧ u y = 1 ∧
      (∀ z, Bm y H z → ‖(u z : Mat) - 1‖ ≤ 1 / 8) ∧
      (∀ ν z, Bm y H z → Bm y H (z + unit n ν) → V.gauge u ν z = UX X ν z) ∧
      ∀ w, (∀ z, Bm w h z → Bm y H z) → IsTransCovariantAt V u w h := by
  classical
  have hδ : 0 ≤ δ := (norm_nonneg _).trans (hA.norm_centre_le 0)
  unfold linearGaugeConst at hs ⊢
  set q : ℝ := (H : ℝ) + 1 with hq
  have hH0 : (0 : ℝ) ≤ H := Nat.cast_nonneg H
  have hq1 : 1 ≤ q := by linarith
  have hhq : (h : ℝ) ≤ q := by have : (h : ℝ) ≤ H := Nat.cast_le.2 hhH; linarith
  have hqδ : q * δ ≤ 1 / 2 ^ 18 := by
    refine le_of_sq_le_sq ?_ (by positivity)
    have : 2 ^ 36 * q ^ 2 * δ ^ 2 ≤ 1 := by nlinarith [mul_nonneg (sq_nonneg q) hη]
    nlinarith
  have hqη' : q ^ 2 * η ≤ 1 / 2 ^ 36 := by nlinarith [mul_nonneg (sq_nonneg q) (sq_nonneg δ)]
  have hqη : q * η ≤ 1 / 2 ^ 36 := by nlinarith [mul_nonneg (sub_nonneg.2 hq1) hη]
  set W : Set (Site n) := {z | Bm y H z}
  have hchart : WilsonLoop.LinChart W y (rep y H) (4 * H) := linChart_rep hn y
  set a : Fin 4 → Mat := fun ν ↦ A ν y
  set b : Form1 N n := fun ν z ↦ A ν z - A ν y
  set u := WilsonLoop.linGauge 1 a (rep y H) with hu
  have hHq : H * δ ≤ q * δ := mul_le_mul_of_nonneg_right (by linarith) hδ
  have hδq : δ ≤ q * δ := le_mul_of_one_le_left hδ hq1
  have hηq : η ≤ q ^ 2 * η := le_mul_of_one_le_left hη (one_le_pow₀ hq1)
  -- the exponent of the linear gauge
  have hexp {z} (hz : Bm y H z) : ‖WilsonLoop.linExp 1 a (rep y H) z‖ ≤ 4 * (q * δ) :=
    (WilsonLoop.norm_linExp_le zero_le_one hchart hA.norm_centre_le hz).trans (by linarith)
  have hu1 {z} (hz : Bm y H z) : ‖(u z : Mat) - 1‖ ≤ 1 / 8 := by
    have h1 := hexp hz
    exact (norm_expU_I_smul_sub_one_le_two_mul (h1.trans (by linarith))).trans (by linarith)
  -- the form in the linear gauge
  set X : Form1 N n := fun ν z ↦ if Bm y H z ∧ Bm y H (z + unit n ν) then
    WilsonLoop.gaugedForm 1 a (rep y H) b ν z else 0
  have hX : ‖X‖ ≤ 2 ^ 36 * q ^ 2 * (δ ^ 2 + η) := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun ν ↦
      (pi_norm_le_iff_of_nonneg (by positivity)).2 fun z ↦ ?_
    simp only [X]
    split_ifs with hz
    · have h1 := hexp hz.1
      have h2 := hA.norm_centre_le ν
      have h3 : ‖b ν z‖ ≤ η := hA.norm_sub_le ν z hz.1 hz.2
      have h4 := WilsonLoop.norm_upsilon_zero_le (h1.trans_lt (by linarith))
        (h2.trans_lt (by linarith))
      have h5 := WilsonLoop.norm_upsilon_sub_le (β := b ν z) (β' := 0)
        (h1.trans_lt (by linarith)) (h2.trans_lt (by linarith)) (h3.trans (by linarith))
        (by rw [norm_zero]; norm_num)
      rw [sub_zero] at h5
      simp only [WilsonLoop.gaugedForm, Complex.ofReal_one, _root_.inv_one, one_smul]
      refine (norm_le_norm_add_norm_sub' _ _).trans ((add_le_add h4 h5).trans ?_)
      have h6 : ‖WilsonLoop.linExp 1 a (rep y H) z‖ * ‖A ν y‖ ≤ 4 * (q * δ) * δ :=
        mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
      have h7 : q * δ * δ ≤ q ^ 2 * δ ^ 2 := by nlinarith [sq_nonneg δ]
      nlinarith [mul_nonneg (sq_nonneg q) (sq_nonneg δ)]
    · rw [norm_zero]
      positivity
  refine ⟨u, X, hX, ?_, fun z ↦ hu1, fun ν z hz hz' ↦ ?_, fun w hw ↦ ?_⟩
  · refine Units.ext ?_
    simp [hu, WilsonLoop.linGauge, WilsonLoop.linExp, rep_self hn]
  · have h1 := hexp hz
    have h2 := hA.norm_centre_le ν
    have h3 : ‖b ν z‖ ≤ η := hA.norm_sub_le ν z hz hz'
    have h4 := WilsonLoop.expU_gaugedForm (a := 1) (b' := b) (ρ := ν) one_pos hchart
      ⟨hz, hz'⟩ (C := a) (h1.trans (by linarith))
      (by rw [one_mul]; exact h2.trans (by linarith))
      (by rw [one_mul]; exact h3.trans (by linarith))
    simp only [Complex.ofReal_one, mul_one, a, b, add_sub_cancel] at h4
    rw [Config.gauge, hV ν z hz hz']
    simpa [UX, moveC, oneC, X, hz, hz'] using h4.symm
  -- the form cut off at the box
  set A₀ : Form1 N n := fun ν z ↦ if Bm y H z ∧ Bm y H (z + unit n ν) then A ν z else 0
  have hA₀ : ‖A₀‖ ≤ δ + η := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun ν ↦
      (pi_norm_le_iff_of_nonneg (by positivity)).2 fun z ↦ ?_
    simp only [A₀]
    split_ifs with hz
    · linarith [norm_le_norm_add_norm_sub' (A ν z) (A ν y), hA.norm_centre_le ν,
        hA.norm_sub_le ν z hz.1 hz.2]
    · rw [norm_zero]
      positivity
  have hcut {ν z} (hz : Bm w h z) (hz' : Bm w h (z + unit n ν)) : V ν z = UX A₀ ν z := by
    rw [hV ν z (hw _ hz) (hw _ hz')]
    simp only [UX, moveC, A₀, ite_eq_left (And.intro (hw _ hz) (hw _ hz'))]
  have hsmall : 4 * h * ‖A₀‖ ≤ 4 * (q * δ + q * η) := by
    have h1 := mul_le_mul hhq hA₀ (norm_nonneg _) (by positivity)
    linarith
  have hcov : IsTransCovariantAt (UX (N := N) A₀) u w h := by
    refine isTransCovariantAt_of_norm_Ad_le (fun Z ↦ ?_) fun x i ↦
      (norm_expsG_UX_le w x (by linarith) i).trans (by linarith)
    have hwu := hu1 (hw _ (bm_self (by omega) w))
    have hi := norm_inv_le (u w) (by linarith)
    have h1 : ‖(((u w)⁻¹ : GLN) : Mat)‖ ≤ 8 / 7 := by
      nlinarith [norm_nonneg (((u w)⁻¹ : GLN) : Mat)]
    have h2 : ‖(u w : Mat)‖ ≤ 9 / 8 := by
      have := (norm_add_le ((u w : Mat) - 1) 1).trans (add_le_add hwu opNorm_one_le)
      rw [sub_add_cancel] at this
      linarith
    refine (GroupMean.norm_Ad_le _ _).trans ?_
    calc _ ≤ 9 / 8 * ‖Z‖ * (8 / 7) := by gcongr
      _ ≤ 2 * ‖Z‖ := by linarith [norm_nonneg Z]
  intro x
  rw [trans_local hn' (fun ν z hz hz' ↦ hcut hz hz') x, ← hcov x]
  refine trans_local hn' (fun ν z hz hz' ↦ ?_) x
  rw [Config.gauge, Config.gauge, hcut hz hz']

/-! ### The first estimate of the lift -/

omit [NeZero N] in
/-- The two blocks of a bond lie in the box of radius `3h + 1` about its first end. -/
theorem bm_of_bm_or_bp {h : ℕ} (hn : 6 * h + 4 ≤ n) {y : Site n} {μ : Fin 4}
    {z : Site n} (hz : Bm y h z ∨ Bp y h μ z) : Bm y (3 * h + 1) z := by
  rw [← StraightExtension.ofs_rep y h z]
  refine bm_ofs_of_two_mul_le (by omega) y fun σ ↦ ?_
  rcases hz with hz | hz
  · have := hz σ
    push_cast
    omega
  · have := hz σ
    by_cases hσ : σ = μ
    · have := this.2 hσ
      push_cast
      omega
    · have := this.1 hσ
      push_cast
      omega

/-- **`‖Q^{pl}(V)𝓛⁰ - 1‖ ≤ C(δ² + η)`** (Core, the proof of `lem:cut-source-size`:
`‖Q^{pl}𝓛⁰ - I‖ ≤ Cr(t/R)²`), for a complex field `V` which is `e^{iA}` on the box of radius
`3h + 1` about the first end of the bond, with a form `A` within `η` of its values at `y`, which are
at most `δ`.  In the Core `δ = Crt/R` and `η = Cr(t/R)²`.  The constant depends on `h` only,
`L = 2h + 1`. -/
theorem exists_norm_faceMean_sub_le_of_isNearConstantOn (h : ℕ) :
    ∃ C > 0, ∀ {N n : ℕ} [NeZero N] [NeZero n], 6 * h + 4 ≤ n → ∀ {V : Config N n} {A : Form1 N n}
      {y : Site n} {δ η : ℝ}, IsNearConstantOn y (3 * h + 1) A δ η → 0 ≤ η → C * (δ ^ 2 + η) ≤ 1 →
      (∀ ν z, Bm y (3 * h + 1) z → Bm y (3 * h + 1) (z + unit n ν) → V ν z = UX A ν z) →
      ∀ μ Z, ‖faceMean V y μ h Z - Z‖ ≤ C * (δ ^ 2 + η) * ‖Z‖ := by
  have hL := Lr_pos h
  have hK := linearGaugeConst_pos (3 * h + 1)
  have hL1 : (1 : ℝ) ≤ Lr h := by exact_mod_cast (by omega : 1 ≤ 2 * h + 1)
  refine ⟨64 * (256 * Lr h) ^ 2 * linearGaugeConst (3 * h + 1), by positivity,
    fun {N n _ _} hn {V A y δ η} hA hη hs hV μ Z ↦ ?_⟩
  set K := linearGaugeConst (3 * h + 1)
  have hq : 0 ≤ K * (δ ^ 2 + η) := by positivity
  have hs1 : K * (δ ^ 2 + η) ≤ 1 / (64 * (256 * Lr h) ^ 2) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  obtain ⟨u, X, hX, huy, -, hVu, hcov⟩ := hA.exists_gauge (h := h) (by omega) (by omega) (by omega)
    hη (hs1.trans (div_le_one_of_le₀ (by nlinarith) (by positivity))) hV
  have e := faceMean_gauge (μ := μ) (hcov y fun z hz ↦ bm_of_bm_or_bp (μ := 0) hn (.inl hz))
    (by omega) Z
  rw [huy, Ad_one, Ad_one, faceMean_congr (by omega) fun ν z hz ↦
    hVu ν z (bm_of_bm_or_bp hn hz.1) (bm_of_bm_or_bp hn hz.2)] at e
  rw [← e]
  refine (norm_faceMean_UX_sub_le_mul (by omega) y μ (hX.trans hs1) Z).trans ?_
  have h1 := mul_le_mul_of_nonneg_left hX (by positivity : 0 ≤ 32 * (256 * Lr h) ^ 2)
  refine mul_le_mul_of_nonneg_right (h1.trans ?_) (norm_nonneg Z)
  nlinarith [mul_nonneg (sq_nonneg (256 * Lr h)) hq]

end RelativeAverage

end CoreLean
