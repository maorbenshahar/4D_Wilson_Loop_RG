module

public import CoreLean.WilsonLoop.Core.CurvatureDefectReal
public import CoreLean.WilsonLoop.Core.PlaquetteActionExpansion
public import CoreLean.WilsonLoop.Lattice.CurrentLie
public import CoreLean.WilsonLoop.GaugeGroup.LieComplexify

/-!
# The change of the action of one plaquette under a move by a regular form

Let `U` be a gauge field on a lattice of spacing `a` whose plaquette `p = p_{μν}(x)` is close to the
identity, `|U(∂p) - 1| ≤ ϱ (a/t)²`, and let `ξ` be a `𝔤`-valued form of the size `ϱ` in the unit
`t ≥ a` at `p`: `t‖ξ‖ ≤ ϱ` at the bonds of `p` and `t²‖∇_U ξ‖ ≤ ϱ` for the two differences which
form `(D_U ξ)(p)`.  The change of the term of `p` in the action, when `U` is moved to `e^{iaξ}U`, is

`a(e^{iaξ}U(∂p)) - a(U(∂p)) = ½ a⁴ |𝔎(p)|² + a⁴ tr (𝔎(p) F(U)(p)) + O(ϱ³ (a/t)⁵)`,

with the `2`-form `𝔎(p) = (D_U ξ)(p) + i [ξ_μ(x), ξ_ν(x)]` (Supplement, `eq:plaquette-increment`).

## Main definitions

* `CoreLean.WilsonLoop.incrementForm`: the `2`-form `𝔎` of Supplement, `eq:plaquette-increment`.
* `CoreLean.WilsonLoop.incrementFactor`: the product `E₂₁` of the four exponentials, with
  `tr (e^{iaξ}U)(∂p) = tr (U(∂p) E₂₁)`.

## Main statements

* `CoreLean.WilsonLoop.re_ntr_sub_re_ntr_mul_eq`: the exact identity
  `Re tr P - Re tr (P E) = ½ |E - 1|² - Re tr ((E - 1)(P - 1))` for unitary `P`, `E`.
* `CoreLean.WilsonLoop.norm_exp_four_sub_le`, `CoreLean.WilsonLoop.norm_incrementFactor_sub_le`:
  `E₂₁ - 1 = i a² 𝔎(p) + ρ` with `‖ρ‖ ≤ C ϱ² (a/t)³` (Core, `eq:four-exponentials`).
* `CoreLean.WilsonLoop.IsPlaquetteFormBound.sq_mul_norm_incrementForm_le`: `t² ‖𝔎(p)‖ ≤ 4ϱ`.
* `CoreLean.WilsonLoop.exists_norm_actionTerm_expMul_sub_le`: Supplement, `eq:plaquette-increment`.

## Implementation notes

The error is one power of `a/t` better than that of the second-order expansion
`norm_actionTerm_expMul_sub_le` of `Core/PlaquetteActionExpansion.lean`, because the second-order
terms are kept exactly: the term with the commutators is the commutator `i[ξ_μ(x), ξ_ν(x)]` of `𝔎`,
and the term linear in the plaquette is the pairing with the curvature, `tr (𝔎 Im U(∂p)) =
a² tr (𝔎 F(U)(p))` for `𝔎 ∈ 𝔤` (the proof of Core, `lem:hessian`(i)).  This is what the sum over the
`(s t/a)⁴` plaquettes of a cube in the proof of Supplement, `lem:artefact-increment`, needs.

## References

* Supplement (`BALABAN_SUPPLEMENT.tex`), the proof of `lem:artefact-increment`, "The change of one
  plaquette", `eq:plaquette-increment`.
* Core (`BALABAN_CORE.tex`), `lem:product-plaquette`, `eq:four-exponentials`, `lem:action`(i),
  `lem:hessian`(i), `lem:norms`.
-/

@[expose] public section

open Matrix NormedSpace Complex
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

variable {N n : ℕ} {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-! ### Two identities of matrices -/

/-- **The change of the action of a unitary matrix under a unitary factor** (Supplement, the proof
of `lem:artefact-increment`, by the cyclicity of the trace and Core, `lem:action`(i)): for unitary
`P` and `E`, `Re tr P - Re tr (P E) = ½ |E - 1|² - Re tr ((E - 1)(P - 1))`. -/
theorem re_ntr_sub_re_ntr_mul_eq [NeZero N] {P E : Mat} (hE : E ∈ unitaryGroup (Fin N) ℂ) :
    (ntr P).re - (ntr (P * E)).re = 1 / 2 * hs (E - 1) ^ 2 - (ntr ((E - 1) * (P - 1))).re := by
  have hE' := plaquette_norm (NeZero.pos N) E hE
  have h : ntr (P * E) = ntr P + (ntr E - 1) + ntr ((E - 1) * (P - 1)) := by
    rw [ntr_mul_comm, show E * P = P + (E - 1) + (E - 1) * (P - 1) by noncomm_ring, ntr_add',
      ntr_add', ntr_sub, ntr_one]
  rw [h, add_re, add_re, sub_re, one_re]
  linarith

/-- `W - 1 = i Im W + (Re W - 1)` (`eq:real-imaginary`). -/
theorem val_sub_one_eq (W : GLN) : (W : Mat) - 1 = I • imW W + (reW W - 1) := by
  rw [imW, reW, smul_smul, show I * (1 / (2 * I)) = 1 / 2 by field_simp]
  module

/-! ### The product of the four exponentials -/

/-- **The expansion of the product of the four exponentials** (Supplement, the proof of
`lem:artefact-increment`, by Core, `eq:four-exponentials`): for `t ‖h‖, t ‖h'‖ ≤ ϱ`,
`t² ‖d‖, t² ‖d'‖ ≤ ϱ`, `ϱ ≤ 1` and `0 < a ≤ t`, the product
`E = e^{-ia(h + ad')} e^{-iah'} e^{iah} e^{ia(h' + ad)}` is
`E = 1 + i a² ((d - d') + i[h, h']) + ρ` with `‖ρ‖ ≤ (216 e⁶ + 5) ϱ² (a/t)³`. -/
theorem norm_exp_four_sub_le {h h' d d' : Mat} {a t ρ : ℝ} (ha : 0 < a) (hat : a ≤ t)
    (hρ : ρ ≤ 1) (hh : t * ‖h‖ ≤ ρ) (hh' : t * ‖h'‖ ≤ ρ) (hd : t ^ 2 * ‖d‖ ≤ ρ)
    (hd' : t ^ 2 * ‖d'‖ ≤ ρ) :
    ‖exp (I • ((a : ℂ) • (-h - (a : ℂ) • d'))) * exp (I • ((a : ℂ) • -h')) *
        exp (I • ((a : ℂ) • h)) * exp (I • ((a : ℂ) • (h' + (a : ℂ) • d))) - 1 -
        I • ((a : ℂ) ^ 2 • ((d - d') + I • (h * h' - h' * h)))‖ ≤
      (216 * Real.exp 6 + 5) * ρ ^ 2 * (a / t) ^ 3 := by
  set Y₁ : Mat := (a : ℂ) • (-h - (a : ℂ) • d')
  set Y₂ : Mat := (a : ℂ) • -h'
  set Y₃ : Mat := (a : ℂ) • h
  set Y₄ : Mat := (a : ℂ) • (h' + (a : ℂ) • d)
  have hT := norm_four_exp_sub_le Y₁ Y₂ Y₃ Y₄
  -- the sum of the exponents and of their commutators
  have hS : Y₁ + Y₂ + Y₃ + Y₄ = (a : ℂ) ^ 2 • (d - d') := by
    simp only [Y₁, Y₂, Y₃, Y₄, smul_add, smul_sub, smul_neg, smul_smul]
    module
  have hC : (Y₁ * Y₂ - Y₂ * Y₁) + (Y₁ * Y₃ - Y₃ * Y₁) + (Y₁ * Y₄ - Y₄ * Y₁) +
      (Y₂ * Y₃ - Y₃ * Y₂) + (Y₂ * Y₄ - Y₄ * Y₂) + (Y₃ * Y₄ - Y₄ * Y₃) =
      (2 * (a : ℂ) ^ 2) • (h * h' - h' * h) -
        (a : ℂ) ^ 3 • ((d' * h - h * d') + (h' * d - d * h')) -
        (a : ℂ) ^ 4 • (d' * d - d * d') := by
    simp only [Y₁, Y₂, Y₃, Y₄, smul_add, smul_sub, smul_neg, mul_add, add_mul, mul_sub, sub_mul,
      mul_neg, neg_mul, smul_mul_assoc, mul_smul_comm, smul_smul]
    module
  rw [hS, hC] at hT
  set E := exp (I • Y₁) * exp (I • Y₂) * exp (I • Y₃) * exp (I • Y₄)
  set S : Mat := (a : ℂ) ^ 2 • (d - d')
  set X₃ : Mat := (d' * h - h * d') + (h' * d - d * h')
  set X₄ : Mat := d' * d - d * d'
  set R := E - (1 + I • S - (2 : ℂ)⁻¹ • S ^ 2 - (2 : ℂ)⁻¹ •
    ((2 * (a : ℂ) ^ 2) • (h * h' - h' * h) - (a : ℂ) ^ 3 • X₃ - (a : ℂ) ^ 4 • X₄))
  have key : E - 1 - I • ((a : ℂ) ^ 2 • ((d - d') + I • (h * h' - h' * h))) =
      R - (2 : ℂ)⁻¹ • S ^ 2 + ((a : ℂ) ^ 3 / 2) • X₃ + ((a : ℂ) ^ 4 / 2) • X₄ := by
    have hI : I * ((a : ℂ) ^ 2 * I) = -(a : ℂ) ^ 2 := by
      rw [mul_comm, mul_assoc, I_mul_I]
      ring
    simp only [R, smul_add, smul_sub, smul_smul, hI]
    module
  -- the sizes of the four exponents
  have ht : 0 < t := ha.trans_le hat
  set u := a / t with hu
  have hu0 : 0 < u := div_pos ha ht
  have hu1 : u ≤ 1 := (div_le_one ht).2 hat
  have hρ0 : 0 ≤ ρ := (mul_nonneg ht.le (norm_nonneg h)).trans hh
  have h1 {X : Mat} (hX : t * ‖X‖ ≤ ρ) : a * ‖X‖ ≤ ρ * u := by
    rw [hu, show a * ‖X‖ = a / t * (t * ‖X‖) by field_simp]
    nlinarith
  have h2 {X : Mat} (hX : t ^ 2 * ‖X‖ ≤ ρ) : a ^ 2 * ‖X‖ ≤ ρ * u ^ 2 := by
    rw [hu, show a ^ 2 * ‖X‖ = (a / t) ^ 2 * (t ^ 2 * ‖X‖) by field_simp]
    nlinarith [sq_nonneg (a / t)]
  have hα := h1 hh
  have hα' := h1 hh'
  have hδ := h2 hd
  have hδ' := h2 hd'
  have hna : ‖(a : ℂ)‖ = a := by rw [Complex.norm_real, Real.norm_of_nonneg ha.le]
  have hY : ‖Y₁‖ + ‖Y₂‖ + ‖Y₃‖ + ‖Y₄‖ ≤ 6 * (ρ * u) := by
    have e₁ : ‖Y₁‖ ≤ a * ‖h‖ + a ^ 2 * ‖d'‖ := by
      refine (norm_smul_le _ _).trans ?_
      rw [hna]
      refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _) ha.le).trans_eq ?_
      rw [norm_neg, norm_smul, hna]
      ring
    have e₄ : ‖Y₄‖ ≤ a * ‖h'‖ + a ^ 2 * ‖d‖ := by
      refine (norm_smul_le _ _).trans ?_
      rw [hna]
      refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) ha.le).trans_eq ?_
      rw [norm_smul, hna]
      ring
    have e₂ : ‖Y₂‖ = a * ‖h'‖ := by rw [norm_smul, hna, norm_neg]
    have e₃ : ‖Y₃‖ = a * ‖h‖ := by rw [norm_smul, hna]
    have : ρ * u ^ 2 ≤ ρ * u := mul_le_mul_of_nonneg_left (pow_le_of_le_one hu0.le hu1
      two_ne_zero) hρ0
    linarith
  -- the remainder of the four exponentials
  have hR : ‖R‖ ≤ 216 * Real.exp 6 * ρ ^ 2 * u ^ 3 := by
    have hs0 : 0 ≤ ‖Y₁‖ + ‖Y₂‖ + ‖Y₃‖ + ‖Y₄‖ := by positivity
    refine hT.trans <| (phi3_le hs0).trans ?_
    have hs6 : ‖Y₁‖ + ‖Y₂‖ + ‖Y₃‖ + ‖Y₄‖ ≤ 6 := hY.trans (by nlinarith)
    calc _ ≤ (6 * (ρ * u)) ^ 3 * Real.exp 6 := by gcongr
      _ = 216 * Real.exp 6 * ρ ^ 2 * u ^ 3 * ρ := by ring
      _ ≤ _ := mul_le_of_le_one_right (by positivity) hρ
  have hcomm (X Y : Mat) : ‖X * Y - Y * X‖ ≤ 2 * (‖X‖ * ‖Y‖) := by
    refine (norm_sub_le _ _).trans ?_
    linarith [norm_mul_le X Y, norm_mul_le Y X, mul_comm ‖X‖ ‖Y‖]
  have hS2 : ‖(2 : ℂ)⁻¹ • S ^ 2‖ ≤ 2 * ρ ^ 2 * u ^ 3 := by
    have hS' : ‖S‖ ≤ 2 * (ρ * u ^ 2) := by
      refine (norm_smul_le _ _).trans ?_
      rw [norm_pow, hna]
      nlinarith [norm_sub_le d d', norm_nonneg (d - d')]
    rw [norm_smul, norm_inv, Complex.norm_ofNat]
    have := (norm_pow_le' S two_pos).trans (pow_le_pow_left₀ (norm_nonneg _) hS' 2)
    nlinarith [pow_le_pow_of_le_one hu0.le hu1 (show 3 ≤ 4 by norm_num), sq_nonneg ρ]
  have hX₃ : ‖((a : ℂ) ^ 3 / 2) • X₃‖ ≤ 2 * ρ ^ 2 * u ^ 3 := by
    rw [norm_smul, norm_div, norm_pow, hna, Complex.norm_ofNat]
    have := (norm_add_le _ _).trans (add_le_add (hcomm d' h) (hcomm h' d))
    have e : a ^ 3 * (2 * (‖d'‖ * ‖h‖) + 2 * (‖h'‖ * ‖d‖)) / 2 =
        a ^ 2 * ‖d'‖ * (a * ‖h‖) + a * ‖h'‖ * (a ^ 2 * ‖d‖) := by ring
    calc _ ≤ a ^ 3 / 2 * (2 * (‖d'‖ * ‖h‖) + 2 * (‖h'‖ * ‖d‖)) :=
          mul_le_mul_of_nonneg_left this (by positivity)
      _ = a ^ 3 * (2 * (‖d'‖ * ‖h‖) + 2 * (‖h'‖ * ‖d‖)) / 2 := by ring
      _ ≤ ρ * u ^ 2 * (ρ * u) + ρ * u * (ρ * u ^ 2) := by
        rw [e]
        gcongr
      _ = _ := by ring
  have hX₄ : ‖((a : ℂ) ^ 4 / 2) • X₄‖ ≤ ρ ^ 2 * u ^ 3 := by
    rw [norm_smul, norm_div, norm_pow, hna, Complex.norm_ofNat]
    calc _ ≤ a ^ 4 / 2 * (2 * (‖d'‖ * ‖d‖)) :=
          mul_le_mul_of_nonneg_left (hcomm d' d) (by positivity)
      _ = a ^ 2 * ‖d'‖ * (a ^ 2 * ‖d‖) := by ring
      _ ≤ ρ * u ^ 2 * (ρ * u ^ 2) := by gcongr
      _ ≤ _ := by
        nlinarith [pow_le_pow_of_le_one hu0.le hu1 (show 3 ≤ 4 by norm_num), sq_nonneg ρ,
          pow_pos hu0 3]
  rw [key]
  calc _ ≤ ‖R‖ + ‖(2 : ℂ)⁻¹ • S ^ 2‖ + ‖((a : ℂ) ^ 3 / 2) • X₃‖ + ‖((a : ℂ) ^ 4 / 2) • X₄‖ :=
        (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
          (add_le_add (norm_sub_le _ _) le_rfl)) le_rfl)
    _ ≤ _ := by linarith

/-! ### The form `𝔎` and the factor `E₂₁` -/

/-- **The `2`-form `𝔎`** of Supplement, `eq:plaquette-increment`:
`𝔎(p_{μν}(x)) = (D_U ξ)(p) + i [ξ_μ(x), ξ_ν(x)]`, at the spacing `a`. -/
def incrementForm (a : ℂ) (U : Config N n) (ξ : Form1 N n) : Form2 N n :=
  fun μ ν x ↦ D1 a U ξ μ ν x + I • (ξ μ x * ξ ν x - ξ ν x * ξ μ x)

theorem incrementForm_apply (a : ℂ) (U : Config N n) (ξ : Form1 N n) (μ ν : Fin 4) (x : Site n) :
    incrementForm a U ξ μ ν x = D1 a U ξ μ ν x + I • (ξ μ x * ξ ν x - ξ ν x * ξ μ x) :=
  rfl

/-- `𝔎` has its values in `𝔤`, for a gauge field with values in `G`, a `𝔤`-valued form and a real
spacing. -/
theorem incrementForm_mem_lie (hG : G.LieInput) (a : ℝ) {U : Config N n}
    (hU : LatticeKappa.IsGField G U) {ξ : Form1 N n} (hξ : ∀ κ y, ξ κ y ∈ G.lie) (μ ν : Fin 4)
    (x : Site n) : incrementForm (a : ℂ) U ξ μ ν x ∈ G.lie := by
  have hD (κ κ' : Fin 4) : Dfw (a : ℂ) U κ (ξ κ') x ∈ G.lie := by
    rw [Dfw, show (a : ℂ)⁻¹ = ((a⁻¹ : ℝ) : ℂ) by push_cast; rfl]
    exact G.smul_mem_lie (hG.sub_mem (G.Ad_mem_lie (hU κ x) (hξ _ _)) (hξ _ _)) _
  exact hG.add_mem _ (hG.sub_mem (hD μ ν) (hD ν μ)) _ (hG.bracket_mem _ (hξ μ x) _ (hξ ν x))

/-- **The factor `E₂₁ = E₂ E₁`** of Supplement, the proof of `lem:artefact-increment`: the product
of the exponentials of `i a` times the four exponents `pexp` of Core, `eq:product-exponents`, in the
order `A₃, A₄, A₁, A₂`.  By `lem:product-plaquette`, `(e^{iaξ}U)(∂p) = E₁ U(∂p) E₂`
(`ntr_plaq_expMul_eq`). -/
def incrementFactor (a : ℂ) (U : Config N n) (ξ : Form1 N n) (μ ν : Fin 4) (x : Site n) : Mat :=
  exp (I • (a • pexp ξ U μ ν x 2)) * exp (I • (a • pexp ξ U μ ν x 3)) *
    exp (I • (a • pexp ξ U μ ν x 0)) * exp (I • (a • pexp ξ U μ ν x 1))

/-- **The plaquette of the moved field** (Core, `lem:product-plaquette`, and the cyclicity of the
trace): `tr (e^{iaξ}U)(∂p) = tr (U(∂p) E₂₁)`. -/
theorem ntr_plaq_expMul_eq [NeZero n] (a : ℂ) (U : Config N n) (ξ : Form1 N n) (μ ν : Fin 4)
    (x : Site n) :
    ntr ((plaq (expMul a ξ U) μ ν x : GLN) : Mat) =
      ntr ((plaq U μ ν x : Mat) * incrementFactor a U ξ μ ν x) := by
  have h := (plaq_expMul_smul a ξ U μ ν x 1).1
  simp only [one_smul] at h
  have e (B : Mat) : (I * a) • B = I • (a • B) := by rw [smul_smul]
  rw [h, e, e, e, e, show ∀ X₁ X₂ P X₃ X₄ : Mat,
    X₁ * X₂ * P * X₃ * X₄ = (X₁ * X₂) * (P * X₃ * X₄) from fun _ _ _ _ _ ↦ by noncomm_ring,
    ntr_mul_comm, incrementFactor]
  simp only [pexp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, Matrix.mul_assoc]

/-- The four exponents of a gauge field with values in `G` and a `𝔤`-valued form lie in `𝔤`. -/
theorem pexp_mem_lie {U : Config N n} (hU : LatticeKappa.IsGField G U) {ξ : Form1 N n}
    (hξ : ∀ κ y, ξ κ y ∈ G.lie) (μ ν : Fin 4) (x : Site n) (k : Fin 4) :
    pexp ξ U μ ν x k ∈ G.lie := by
  fin_cases k <;> simp only [pexp, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  exacts [hξ _ _, G.Ad_mem_lie (hU _ _) (hξ _ _), G.Ad_mem_lie (hU _ _) (G.neg_mem_lie (hξ _ _)),
    G.neg_mem_lie (hξ _ _)]

/-- `E₂₁` is unitary, for a gauge field with values in `G`, a `𝔤`-valued form and a real
spacing. -/
theorem incrementFactor_mem_unitaryGroup (a : ℝ) {U : Config N n}
    (hU : LatticeKappa.IsGField G U) {ξ : Form1 N n} (hξ : ∀ κ y, ξ κ y ∈ G.lie) (μ ν : Fin 4)
    (x : Site n) : incrementFactor (a : ℂ) U ξ μ ν x ∈ unitaryGroup (Fin N) ℂ := by
  have he (k : Fin 4) : exp (I • ((a : ℂ) • pexp ξ U μ ν x k)) ∈ unitaryGroup (Fin N) ℂ := by
    rw [smul_smul, ← expU_val]
    exact G.unitary _ ((pexp_mem_lie hU hξ μ ν x k).2 a)
  exact Submonoid.mul_mem _ (Submonoid.mul_mem _ (Submonoid.mul_mem _ (he 2) (he 3)) (he 0)) (he 1)

/-- **The expansion of `E₂₁`** (Supplement, the proof of `lem:artefact-increment`, by Core,
`eq:four-exponentials`): for a form of the size `ϱ ≤ 1` in the unit `t ≥ a` at the plaquette,
`E₂₁ = 1 + i a² 𝔎(p) + ρ` with `‖ρ‖ ≤ (216 e⁶ + 5) ϱ² (a/t)³`. -/
theorem norm_incrementFactor_sub_le [NeZero n] {U : Config N n} {ξ : Form1 N n} {a t ρ : ℝ}
    {μ ν : Fin 4} {x : Site n} (ha : 0 < a) (hat : a ≤ t) (hρ : ρ ≤ 1)
    (hξ : IsPlaquetteFormBound U ξ a t ρ μ ν x) :
    ‖incrementFactor (a : ℂ) U ξ μ ν x - 1 -
        I • ((a : ℂ) ^ 2 • incrementForm (a : ℂ) U ξ μ ν x)‖ ≤
      (216 * Real.exp 6 + 5) * ρ ^ 2 * (a / t) ^ 3 := by
  have ha' : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ha.ne'
  have h₂ := productExponent_two (a : ℂ) ha' ξ U μ ν x
  have h₃ := productExponent_three (a : ℂ) ha' ξ U μ ν x
  have e : incrementFactor (a : ℂ) U ξ μ ν x =
      exp (I • ((a : ℂ) • (-ξ μ x - (a : ℂ) • Dfw (a : ℂ) U ν (ξ μ) x))) *
        exp (I • ((a : ℂ) • -ξ ν x)) * exp (I • ((a : ℂ) • ξ μ x)) *
        exp (I • ((a : ℂ) • (ξ ν x + (a : ℂ) • Dfw (a : ℂ) U μ (ξ ν) x))) := by
    rw [incrementFactor, ← h₂, ← h₃]
    rfl
  rw [e, incrementForm_apply]
  exact norm_exp_four_sub_le ha hat hρ hξ.fst hξ.fth hξ.dfst hξ.dsnd

/-- **The size of `𝔎`** (Supplement, the proof of `lem:artefact-increment`): for a form of the size
`ϱ ≤ 1` in the unit `t` at the plaquette, `t² ‖𝔎(p)‖ ≤ 4 ϱ`. -/
theorem IsPlaquetteFormBound.sq_mul_norm_incrementForm_le [NeZero n] {U : Config N n}
    {ξ : Form1 N n} {a t ρ : ℝ} {μ ν : Fin 4} {x : Site n}
    (hξ : IsPlaquetteFormBound U ξ a t ρ μ ν x) (ht : 0 ≤ t) (hρ : ρ ≤ 1) :
    t ^ 2 * ‖incrementForm (a : ℂ) U ξ μ ν x‖ ≤ 4 * ρ := by
  have hρ0 : 0 ≤ ρ := (mul_nonneg ht (norm_nonneg _)).trans hξ.fst
  have hc : t ^ 2 * ‖I • (ξ μ x * ξ ν x - ξ ν x * ξ μ x)‖ ≤ 2 * ρ := by
    rw [norm_smul, norm_I, one_mul]
    have h₁ := (norm_sub_le _ _).trans (add_le_add (norm_mul_le (ξ μ x) (ξ ν x))
      (norm_mul_le (ξ ν x) (ξ μ x)))
    have h₂ := mul_le_mul hξ.fst hξ.fth (by positivity) hρ0
    calc _ ≤ t ^ 2 * (‖ξ μ x‖ * ‖ξ ν x‖ + ‖ξ ν x‖ * ‖ξ μ x‖) := by gcongr
      _ = 2 * ((t * ‖ξ μ x‖) * (t * ‖ξ ν x‖)) := by ring
      _ ≤ 2 * (ρ * ρ) := by gcongr
      _ ≤ 2 * ρ := by nlinarith
  rw [incrementForm_apply]
  nlinarith [hξ.sq_mul_norm_D1_le, norm_add_le (D1 (a : ℂ) U ξ μ ν x)
    (I • (ξ μ x * ξ ν x - ξ ν x * ξ μ x)), sq_nonneg t]

/-! ### The change of one plaquette -/

/-- `a⁴ tr (Z F(U)(p)) = a² tr (Z Im U(∂p))` for `Z ∈ 𝔤^c` (the proof of Core, `lem:hessian`(i)). -/
theorem pow_four_mul_ntr_mul_curv [NeZero N] (hG : G.LieInput) {a : ℂ} (ha : a ≠ 0)
    (U : Config N n) {Z : Mat} (hZ : Z ∈ G.lieC) (μ ν : Fin 4) (x : Site n) :
    a ^ 4 * ntr (Z * curv a hG U μ ν x) = a ^ 2 * ntr (Z * imW (plaq U μ ν x)) := by
  rw [curv, Matrix.mul_smul, ntr_smul, ntr_mul_proj hG hZ]
  field_simp

/-- **The change of one plaquette** (Supplement, `eq:plaquette-increment`): there is a constant `C`,
depending on `N` only, with the following property.  Let `U` be a gauge field with values in `G` on
a lattice of spacing `0 < a ≤ t`, let `ξ` be a `𝔤`-valued form, let `ϱ ≤ 1`, and at the plaquette
`p = p_{μν}(x)` let `|U(∂p) - 1| ≤ ϱ (a/t)²` and `ξ` be of the size `ϱ` in the unit `t`
(`IsPlaquetteFormBound`).  Then
`|a(e^{iaξ}U(∂p)) - a(U(∂p)) - ½ a⁴ |𝔎(p)|² - a⁴ tr (𝔎(p) F(U)(p))| ≤ C ϱ³ (a/t)⁵`.
The source's form is a `1`-form on a set of bonds; a `𝔤`-valued form on all the bonds is no loss,
since only its values at the bonds of `p` enter. -/
theorem exists_norm_actionTerm_expMul_sub_le [NeZero N] (hG : G.LieInput) :
    ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ} [NeZero n] {U : Config N n}, LatticeKappa.IsGField G U →
      ∀ {ξ : Form1 N n}, (∀ κ y, ξ κ y ∈ G.lie) → ∀ {a t ρ : ℝ}, 0 < a → a ≤ t → ρ ≤ 1 →
      ∀ {μ ν : Fin 4} {x : Site n}, hs (((plaq U μ ν x : GLN) : Mat) - 1) ≤ ρ * (a / t) ^ 2 →
      IsPlaquetteFormBound U ξ a t ρ μ ν x →
      ‖actionTerm (expMul (a : ℂ) ξ U) μ ν x - actionTerm U μ ν x -
          ((a ^ 4 / 2 * hs (incrementForm (a : ℂ) U ξ μ ν x) ^ 2 : ℝ) : ℂ) -
          (a : ℂ) ^ 4 * ntr (incrementForm (a : ℂ) U ξ μ ν x * curv (a : ℂ) hG U μ ν x)‖ ≤
        C * ρ ^ 3 * (a / t) ^ 5 := by
  set C₁ : ℝ := 216 * Real.exp 6 + 5
  have hC₁ : 0 < C₁ := by positivity
  refine ⟨C₁ / 2 * (8 + C₁) + C₁ + 2 * Real.sqrt N, by positivity, ?_⟩
  intro n _ U hU ξ hξ a t ρ ha hat hρ μ ν x hP hξs
  have hN := NeZero.pos N
  set P := plaq U μ ν x
  set K := incrementForm (a : ℂ) U ξ μ ν x
  set E := incrementFactor (a : ℂ) U ξ μ ν x
  set X : Mat := I • ((a : ℂ) ^ 2 • K)
  set R : Mat := E - 1 - X
  have hPu : (P : Mat) ∈ unitaryGroup (Fin N) ℂ := plaq_mem_unitary hU.gauge μ ν x
  have hEu : E ∈ unitaryGroup (Fin N) ℂ := incrementFactor_mem_unitaryGroup a hU hξ μ ν x
  have hW : LatticeKappa.IsGField G (expMul (a : ℂ) ξ U) := fun κ y ↦
    G.carrier.mul_mem ((hξ κ y).2 a) (hU κ y)
  have hWu := plaq_mem_unitary hW.gauge μ ν x
  have hK : K ∈ G.lie := incrementForm_mem_lie hG a hU hξ μ ν x
  -- the exact identity
  have hz : ntr (K * imW P) = ((ntr (K * imW P)).re : ℂ) :=
    Complex.ext rfl (by simp [im_ntr_mul_of_isHermitian hK.1 (imW_herm hPu)])
  have hEP : (ntr ((E - 1) * ((P : Mat) - 1))).re = (ntr (R * ((P : Mat) - 1))).re -
      a ^ 2 * (ntr (K * imW P)).re + ((I * (a : ℂ) ^ 2) * ntr (K * (reW P - 1))).re := by
    have e : ntr ((E - 1) * ((P : Mat) - 1)) = ntr (R * ((P : Mat) - 1)) -
        (a : ℂ) ^ 2 * ntr (K * imW P) + (I * (a : ℂ) ^ 2) * ntr (K * (reW P - 1)) := by
      have eX : ntr (X * ((P : Mat) - 1)) =
          -((a : ℂ) ^ 2 * ntr (K * imW P)) + (I * (a : ℂ) ^ 2) * ntr (K * (reW P - 1)) := by
        rw [val_sub_one_eq P]
        simp only [X, mul_add, smul_mul_assoc, mul_smul_comm, ntr_add', ntr_smul, smul_smul]
        ring_nf
        rw [I_sq]
        ring
      rw [show E - 1 = X + R by simp only [R]; abel, add_mul, ntr_add', eX]
      ring
    rw [e, add_re, sub_re, ← ofReal_pow, re_ofReal_mul]
  have hact : actionTerm (expMul (a : ℂ) ξ U) μ ν x - actionTerm U μ ν x -
      ((a ^ 4 / 2 * hs K ^ 2 : ℝ) : ℂ) - (a : ℂ) ^ 4 * ntr (K * curv (a : ℂ) hG U μ ν x) =
      ((1 / 2 * hs (E - 1) ^ 2 - a ^ 4 / 2 * hs K ^ 2 - (ntr (R * ((P : Mat) - 1))).re -
        ((I * (a : ℂ) ^ 2) * ntr (K * (reW P - 1))).re : ℝ) : ℂ) := by
    rw [pow_four_mul_ntr_mul_curv hG (ofReal_ne_zero.2 ha.ne') U (GaugeGroup.lie_subset_lieC hK),
      hz,
      actionTerm, actionTerm, ntr_reW_of_unitary _ hWu, ntr_reW_of_unitary _ hPu,
      ntr_plaq_expMul_eq]
    have := re_ntr_sub_re_ntr_mul_eq (P := (P : Mat)) hEu
    rw [hEP] at this
    rw [show plaq U μ ν x = P from rfl, show incrementFactor (a : ℂ) U ξ μ ν x = E from rfl,
      ← ofReal_pow, ← ofReal_mul, ← ofReal_one, ← ofReal_sub, ← ofReal_sub, ← ofReal_sub,
      ← ofReal_sub, ← ofReal_sub, ofReal_inj, ofReal_pow]
    linarith
  -- the sizes
  have ht : 0 < t := ha.trans_le hat
  set u := a / t with hu
  have hu0 : 0 < u := div_pos ha ht
  have hu1 : u ≤ 1 := (div_le_one ht).2 hat
  have hρ0 : 0 ≤ ρ := (mul_nonneg ht.le (norm_nonneg _)).trans hξs.fst
  have hR : hs R ≤ C₁ * ρ ^ 2 * u ^ 3 :=
    (hs_le_opNorm hN R).trans (norm_incrementFactor_sub_le ha hat hρ hξs)
  have hKt : t ^ 2 * ‖K‖ ≤ 4 * ρ := hξs.sq_mul_norm_incrementForm_le ht.le hρ
  have hX : hs X = a ^ 2 * hs K := by
    rw [RegularAverages.hs_smul, RegularAverages.hs_smul, norm_I, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg ha.le, one_mul]
  have hXb : hs X ≤ 4 * ρ * u ^ 2 := by
    rw [hX, show a ^ 2 = u ^ 2 * t ^ 2 by rw [hu]; field_simp]
    calc u ^ 2 * t ^ 2 * hs K ≤ u ^ 2 * (t ^ 2 * ‖K‖) := by
          rw [mul_assoc]; gcongr; exact hs_le_opNorm hN K
      _ ≤ u ^ 2 * (4 * ρ) := by gcongr
      _ = _ := by ring
  have hPb : hs ((P : Mat) - 1) ≤ ρ * u ^ 2 := hP
  -- the square
  have h₁ : |1 / 2 * hs (E - 1) ^ 2 - a ^ 4 / 2 * hs K ^ 2| ≤
      C₁ / 2 * (8 + C₁) * ρ ^ 3 * u ^ 5 := by
    have e : E - 1 = X + R := by simp only [R]; abel
    have hA : hs (E - 1) ≤ hs X + hs R := e ▸ hs_add_le X R
    have hB : hs X ≤ hs (E - 1) + hs R := by
      have := RegularAverages.hs_sub_le' (E - 1) R
      rw [e, add_sub_cancel_right] at this
      rwa [e]
    have hsq : a ^ 4 / 2 * hs K ^ 2 = 1 / 2 * hs X ^ 2 := by rw [hX]; ring
    rw [hsq, ← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have h0 := hs_nonneg R
    have h0' := hs_nonneg X
    have h0'' := hs_nonneg (E - 1)
    have hd : |hs (E - 1) ^ 2 - hs X ^ 2| ≤ hs R * (2 * hs X + hs R) := by
      rw [abs_le]
      constructor <;> nlinarith
    have hu5 : u ^ 6 ≤ u ^ 5 := pow_le_pow_of_le_one hu0.le hu1 (by norm_num)
    have hρ4 : ρ ^ 4 ≤ ρ ^ 3 := pow_le_pow_of_le_one hρ0 hρ (by norm_num)
    calc 1 / 2 * |hs (E - 1) ^ 2 - hs X ^ 2| ≤ 1 / 2 * (hs R * (2 * hs X + hs R)) := by gcongr
      _ ≤ 1 / 2 * (C₁ * ρ ^ 2 * u ^ 3 * (2 * (4 * ρ * u ^ 2) + C₁ * ρ ^ 2 * u ^ 3)) := by
        gcongr
      _ = C₁ / 2 * (8 * ρ ^ 3 * u ^ 5 + C₁ * (ρ ^ 4 * u ^ 6)) := by ring
      _ ≤ C₁ / 2 * (8 * ρ ^ 3 * u ^ 5 + C₁ * (ρ ^ 3 * u ^ 5)) := by gcongr
      _ = _ := by ring
  -- the remainder against the plaquette
  have h₂ : |(ntr (R * ((P : Mat) - 1))).re| ≤ C₁ * ρ ^ 3 * u ^ 5 :=
    (abs_re_le_norm _).trans <| (norm_ntr_mul_le _ _).trans <|
      (mul_le_mul hR hPb (hs_nonneg _) (by positivity)).trans_eq (by ring)
  -- the real part of the plaquette is of the second order
  have h₃ : |((I * (a : ℂ) ^ 2) * ntr (K * (reW P - 1))).re| ≤ 2 * Real.sqrt N * ρ ^ 3 * u ^ 5 := by
    have hre : hs (reW P - 1) ≤ 1 / 2 * Real.sqrt N * (ρ * u ^ 2) ^ 2 := by
      rw [← SupportCont.hs_neg, neg_sub, one_sub_reW_eq_half_smul hPu, RegularAverages.hs_smul]
      have h := hs_mul_le_opNorm_mul_hs (((P : Mat) - 1)ᴴ) ((P : Mat) - 1)
      rw [l2_opNorm_conjTranspose] at h
      have h' := (opNorm_le_sqrt_mul_hs ((P : Mat) - 1)).trans
        (mul_le_mul_of_nonneg_left hPb (Real.sqrt_nonneg N))
      have : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by simp
      rw [this]
      calc 1 / 2 * hs (((P : Mat) - 1)ᴴ * ((P : Mat) - 1)) ≤
          1 / 2 * (Real.sqrt N * (ρ * u ^ 2) * (ρ * u ^ 2)) := by
            gcongr
            exact h.trans (mul_le_mul h' hPb (hs_nonneg _) (by positivity))
        _ = _ := by ring
    have hKs : a ^ 2 * hs K ≤ 4 * ρ * u ^ 2 := hX ▸ hXb
    calc _ ≤ ‖(I * (a : ℂ) ^ 2) * ntr (K * (reW P - 1))‖ := abs_re_le_norm _
      _ ≤ a ^ 2 * (hs K * hs (reW P - 1)) := by
        rw [norm_mul, norm_mul, norm_I, one_mul, norm_pow, Complex.norm_real,
          Real.norm_of_nonneg ha.le]
        gcongr
        exact norm_ntr_mul_le _ _
      _ = a ^ 2 * hs K * hs (reW P - 1) := by ring
      _ ≤ 4 * ρ * u ^ 2 * (1 / 2 * Real.sqrt N * (ρ * u ^ 2) ^ 2) :=
        mul_le_mul hKs hre (hs_nonneg _) (by positivity)
      _ = 2 * Real.sqrt N * ρ ^ 3 * (u ^ 6) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one hu0.le hu1 (by norm_num : 5 ≤ 6)) (by positivity)
  rw [hact, norm_real, Real.norm_eq_abs]
  calc _ ≤ |1 / 2 * hs (E - 1) ^ 2 - a ^ 4 / 2 * hs K ^ 2| + |(ntr (R * ((P : Mat) - 1))).re| +
        |((I * (a : ℂ) ^ 2) * ntr (K * (reW P - 1))).re| :=
        (abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)
    _ ≤ _ := by linarith

end CoreLean.WilsonLoop
