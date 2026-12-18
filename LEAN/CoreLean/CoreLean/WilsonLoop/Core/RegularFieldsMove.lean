import CoreLean.CurrentRemainder
import CoreLean.WilsonLoop.Core.BondsInEmpty
import CoreLean.WilsonLoop.Core.MinimiserLatticeSymm
import CoreLean.WilsonLoop.Core.SequenceTruncate
import CoreLean.WilsonLoop.Lattice.ComplexTransport

/-!
# The regular fields under a small move — `lem:current-expansion`, `eq:background-bounds`

The Core (`Continuum Limit Drafts/BALABAN_CORE.tex`) moves a configuration `U` to `e^{ia₀A}U`
(`eq:moved-minimiser`, `thm:background-field`(iii)), with a form `A` bounded in the norm of
`eq:background-bounds`: `a|A| + a²|∇_U A| + a³|D_U^*D_U A| ≤ ρ` in the units of a spacing `a`.
This file shows that the plaquettes and the current of the moved configuration differ from those
of `U` by `O(ρ)` in the units of `def:regular-fields`, uniformly in the spacings: the regular
fields of a torus are stable under such moves, `𝔘(α) ∋ U ↦ e^{ia₀A}U ∈ 𝔘(α + Cρ)`, with a number
`C` depending on `N` only.

* The plaquettes: by `lem:product-plaquette`, `(e^{ia₀A}U)(∂p) = E U(∂p) E'` with
  `EE' = e^{iY₁}⋯e^{iY₄}`, `ΣY_k = a₀²(D_U A)(p)`; so `(e^{ia₀A}U)(∂p) - U(∂p)` is
  `a₀²(D_U A)(p)` up to `O((a₀|A|)²)` and `O(a₀|A| |U(∂p) - 1|)`
  (`norm_plaq_expMul_sub_plaq_le`).  With `a₀²|D_U A| ≤ 2(a₀/a)²ρ`, `a₀|A| ≤ (a₀/a)ρ` and
  `|U(∂p) - 1| ≤ α(a₀/a)²`, every term carries the factor `(a₀/a)²` of `def:regular-fields`.
* The current: `J(e^{iaA}U) = J(U) + D_U^*D_U A + 𝐅(U, A)` (`lem:current-expansion`(i)), the
  remainder `𝐅` of upstream's `CoreLean.current_remainder`; the linear term is the bound
  `a³|D_U^*D_U A| ≤ ρ`, and the remainder carries spare factors.

## Main definitions

* `CoreLean.WilsonLoop.MoveBound a₀ U A a ρ`: the form `A` has the size `ρ` at `U` in the units of
  the spacing `a` (the norm of `eq:background-bounds` at one spacing).

## Main statements

* `CoreLean.norm_plaq_expMul_sub_plaq_le`: the plaquette of `e^{iaA}U` is that of `U` up to
  `|a|²|D_U A| + 32(|a|m₀)² + 10|a|m₀ω`.
* `CoreLean.WilsonLoop.plaqDev_move_le`, `CoreLean.WilsonLoop.norm_current_move_le`: the plaquettes
  and the current of a moved gauge field.
* `CoreLean.WilsonLoop.restrict_move_mem_regularFields_torus`: **the regular fields of the torus
  sequence of an order `p` are stable under the moves of size `ρ` in the units of `a_p`**,
  `𝔘(α) ∋ U ↦ e^{ia₀A}U ∈ 𝔘(α + Cρ)`.

## References

* Core `lem:product-plaquette`, `eq:four-exponentials`, `lem:current-expansion`(i),
  `eq:current-remainder`, `eq:background-bounds`, `def:regular-fields`, `thm:background-field`.
-/

open NormedSpace
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

variable {N n : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- The commutator of two elements of a normed ring is at most twice the product of their
norms. -/
theorem norm_mul_sub_mul_le {R : Type*} [NonUnitalSeminormedRing R] (X Y : R) :
    ‖X * Y - Y * X‖ ≤ 2 * ‖X‖ * ‖Y‖ := by
  refine (norm_sub_le _ _).trans ?_
  have h1 := norm_mul_le X Y
  have h2 := norm_mul_le Y X
  linarith [mul_comm ‖X‖ ‖Y‖]

/-- `ewe' - w = (e - 1)(w - 1)e' + (w - 1)(e' - 1) + (ee' - 1)` in a ring. -/
theorem mul_mul_sub_eq {R : Type*} [Ring R] (e w e' : R) :
    e * w * e' - w = (e - 1) * (w - 1) * e' + (w - 1) * (e' - 1) + (e * e' - 1) := by
  noncomm_ring

/-! ### The plaquette of the product -/

section Plaquette

variable [NeZero n] (a : ℂ)

/-- **The plaquette of `e^{iaA}U`** (Core, `lem:product-plaquette`, `eq:four-exponentials`): at the
plaquette `p = p_{μν}(x)`, with the values of `A` on its four bonds, transported to `x`, of norms at
most `m₀`, `|a|m₀ ≤ 1/32` and `‖U(∂p) - 1‖ ≤ ω`,
`‖(e^{iaA}U)(∂p) - U(∂p)‖ ≤ |a|²‖(D_U A)_{μν}(x)‖ + 32(|a|m₀)² + 10|a|m₀ω`.

With `(e^{iaA}U)(∂p) = E W E'` (`plaq_expMul`), `W = U(∂p)`,
`EWE' - W = (E - 1)(W - 1)E' + (W - 1)(E' - 1) + (EE' - 1)`, and `EE' - 1` is the sum `a²(D_U A)`
of the exponents (`productExponent_sum`) up to `O(s²)`, `s` the sum of their norms
(`norm_four_exp_sub_le`). -/
theorem norm_plaq_expMul_sub_plaq_le (ha : a ≠ 0) (U : Config N n) (A : Form1 N n)
    (μ ν : Fin 4) (x : Site n) {m₀ ω : ℝ} (h1 : ‖A μ x‖ ≤ m₀)
    (h2 : ‖Ad (U μ x) (A ν (x + unit n μ))‖ ≤ m₀) (h3 : ‖Ad (U ν x) (-A μ (x + unit n ν))‖ ≤ m₀)
    (h4 : ‖A ν x‖ ≤ m₀) (hω : ‖((plaq U μ ν x : GLN) : Mat) - 1‖ ≤ ω)
    (hm : ‖a‖ * m₀ ≤ 1 / 32) :
    ‖((plaq (expMul a A U) μ ν x : GLN) : Mat) - plaq U μ ν x‖ ≤
      ‖a‖ ^ 2 * ‖D1 a U A μ ν x‖ + 32 * (‖a‖ * m₀) ^ 2 + 10 * (‖a‖ * m₀) * ω := by
  set Y₁ := a • A μ x
  set Y₂ := a • Ad (U μ x) (A ν (x + unit n μ))
  set Y₃ := a • Ad (U ν x) (-A μ (x + unit n ν))
  set Y₄ := a • -A ν x
  set W := plaq U μ ν x
  set E : GLN := expU (Complex.I • Y₁) * expU (Complex.I • Y₂)
  set E' : GLN := expU (Complex.I • Y₃) * expU (Complex.I • Y₄)
  set s := ‖Y₁‖ + ‖Y₂‖ + ‖Y₃‖ + ‖Y₄‖
  have hω0 : 0 ≤ ω := (norm_nonneg _).trans hω
  have hs : s ≤ 4 * (‖a‖ * m₀) := by
    simp only [s, Y₁, Y₂, Y₃, Y₄, norm_smul, norm_neg]
    have k1 := mul_le_mul_of_nonneg_left h1 (norm_nonneg a)
    have k2 := mul_le_mul_of_nonneg_left h2 (norm_nonneg a)
    have k3 := mul_le_mul_of_nonneg_left h3 (norm_nonneg a)
    have k4 := mul_le_mul_of_nonneg_left h4 (norm_nonneg a)
    linarith only [k1, k2, k3, k4]
  have hs0 : 0 ≤ s := by positivity
  have hs8 : s ≤ 1 / 8 := by linarith
  have hplaq : plaq (expMul a A U) μ ν x = E * W * E' := by
    rw [plaq_expMul]
    simp only [E, E', W, Y₁, Y₂, Y₃, Y₄, mul_smul, mul_assoc]
  obtain ⟨hE, hE1, -, -⟩ := exp_pair_bounds Y₁ Y₂ (s := s)
    (by simp only [s]; linarith [norm_nonneg Y₃, norm_nonneg Y₄]) hs8
  obtain ⟨hE', hE'1, -, -⟩ := exp_pair_bounds Y₃ Y₄ (s := s)
    (by simp only [s]; linarith [norm_nonneg Y₁, norm_nonneg Y₂]) hs8
  -- `EE' - 1` is the sum of the exponents up to `2s²`
  have hEE' : ((E * E' : GLN) : Mat) = exp (Complex.I • Y₁) * exp (Complex.I • Y₂) *
      exp (Complex.I • Y₃) * exp (Complex.I • Y₄) := by
    simp only [E, E', Units.val_mul, expU_val, mul_assoc]
  have hS : Y₁ + Y₂ + Y₃ + Y₄ = (a * a) • D1 a U A μ ν x := by
    simp only [Y₁, Y₂, Y₃, Y₄, ← smul_add, productExponent_sum a ha A U μ ν x, smul_smul]
  have hSn : ‖Y₁ + Y₂ + Y₃ + Y₄‖ ≤ s := norm_add₄_le
  have hC : ‖(Y₁ * Y₂ - Y₂ * Y₁) + (Y₁ * Y₃ - Y₃ * Y₁) + (Y₁ * Y₄ - Y₄ * Y₁) +
      (Y₂ * Y₃ - Y₃ * Y₂) + (Y₂ * Y₄ - Y₄ * Y₂) + (Y₃ * Y₄ - Y₄ * Y₃)‖ ≤ s ^ 2 := by
    set k₁ := Y₁ * Y₂ - Y₂ * Y₁
    set k₂ := Y₁ * Y₃ - Y₃ * Y₁
    set k₃ := Y₁ * Y₄ - Y₄ * Y₁
    set k₄ := Y₂ * Y₃ - Y₃ * Y₂
    set k₅ := Y₂ * Y₄ - Y₄ * Y₂
    set k₆ := Y₃ * Y₄ - Y₄ * Y₃
    have n₅ := norm_add_le (k₁ + k₂ + k₃ + k₄ + k₅) k₆
    have n₄ := norm_add_le (k₁ + k₂ + k₃ + k₄) k₅
    have n₃ : ‖k₁ + k₂ + k₃ + k₄‖ ≤ ‖k₁‖ + ‖k₂‖ + ‖k₃‖ + ‖k₄‖ := norm_add₄_le
    have c₁ := norm_mul_sub_mul_le Y₁ Y₂
    have c₂ := norm_mul_sub_mul_le Y₁ Y₃
    have c₃ := norm_mul_sub_mul_le Y₁ Y₄
    have c₄ := norm_mul_sub_mul_le Y₂ Y₃
    have c₅ := norm_mul_sub_mul_le Y₂ Y₄
    have c₆ := norm_mul_sub_mul_le Y₃ Y₄
    have hsq : s ^ 2 = ‖Y₁‖ ^ 2 + ‖Y₂‖ ^ 2 + ‖Y₃‖ ^ 2 + ‖Y₄‖ ^ 2 +
        2 * (‖Y₁‖ * ‖Y₂‖ + ‖Y₁‖ * ‖Y₃‖ + ‖Y₁‖ * ‖Y₄‖ + ‖Y₂‖ * ‖Y₃‖ + ‖Y₂‖ * ‖Y₄‖ +
          ‖Y₃‖ * ‖Y₄‖) := by
      simp only [s]; ring
    nlinarith [sq_nonneg ‖Y₁‖, sq_nonneg ‖Y₂‖, sq_nonneg ‖Y₃‖, sq_nonneg ‖Y₄‖]
  have hEE'1 : ‖((E * E' : GLN) : Mat) - 1‖ ≤ ‖a‖ ^ 2 * ‖D1 a U A μ ν x‖ + 2 * s ^ 2 := by
    have h4 := norm_four_exp_sub_le Y₁ Y₂ Y₃ Y₄
    have hφ := phi3_le_fifth hs0 hs8
    rw [hEE']
    set P := exp (Complex.I • Y₁) * exp (Complex.I • Y₂) * exp (Complex.I • Y₃) *
      exp (Complex.I • Y₄)
    set S := Y₁ + Y₂ + Y₃ + Y₄
    set C := (Y₁ * Y₂ - Y₂ * Y₁) + (Y₁ * Y₃ - Y₃ * Y₁) + (Y₁ * Y₄ - Y₄ * Y₁) +
      (Y₂ * Y₃ - Y₃ * Y₂) + (Y₂ * Y₄ - Y₄ * Y₂) + (Y₃ * Y₄ - Y₄ * Y₃)
    set T := 1 + Complex.I • S - (2 : ℂ)⁻¹ • S ^ 2 - (2 : ℂ)⁻¹ • C
    have e : P - 1 = (P - T) + (Complex.I • S - (2 : ℂ)⁻¹ • S ^ 2 - (2 : ℂ)⁻¹ • C) := by
      simp only [T]; abel
    have hS2 : ‖S ^ 2‖ ≤ s ^ 2 := by
      rw [sq, sq]
      exact (opNorm_mul_le _ _).trans (mul_le_mul hSn hSn (norm_nonneg _) hs0)
    have hSa : ‖S‖ = ‖a‖ ^ 2 * ‖D1 a U A μ ν x‖ := by
      rw [hS, norm_smul, norm_mul, sq]
    have hinv : ‖(2 : ℂ)⁻¹‖ = 1 / 2 := by norm_num
    have hrest : ‖Complex.I • S - (2 : ℂ)⁻¹ • S ^ 2 - (2 : ℂ)⁻¹ • C‖ ≤
        ‖S‖ + 1 / 2 * ‖S ^ 2‖ + 1 / 2 * ‖C‖ := by
      calc ‖Complex.I • S - (2 : ℂ)⁻¹ • S ^ 2 - (2 : ℂ)⁻¹ • C‖
          ≤ ‖Complex.I • S - (2 : ℂ)⁻¹ • S ^ 2‖ + ‖(2 : ℂ)⁻¹ • C‖ := norm_sub_le _ _
        _ ≤ ‖Complex.I • S‖ + ‖(2 : ℂ)⁻¹ • S ^ 2‖ + ‖(2 : ℂ)⁻¹ • C‖ := by
          gcongr; exact norm_sub_le _ _
        _ = ‖S‖ + 1 / 2 * ‖S ^ 2‖ + 1 / 2 * ‖C‖ := by
          rw [norm_I_smul, norm_smul, norm_smul, hinv]
    rw [e]
    refine (norm_add_le _ _).trans ?_
    have hs3 : s ^ 3 / 5 ≤ s ^ 2 / 40 := by nlinarith [sq_nonneg s]
    change ‖P - T‖ ≤ phi3 s at h4
    linarith [sq_nonneg s]
  -- the three factors
  rw [hplaq, Units.val_mul, Units.val_mul, mul_mul_sub_eq, ← Units.val_mul]
  have t1 : ‖((E : Mat) - 1) * ((W : Mat) - 1) * E'‖ ≤ 8 / 7 * s * ω * (8 / 7) :=
    (opNorm_mul_le _ _).trans (mul_le_mul ((opNorm_mul_le _ _).trans
      (mul_le_mul hE1 hω (norm_nonneg _) (by positivity))) hE' (norm_nonneg _) (by positivity))
  have t2 : ‖((W : Mat) - 1) * ((E' : Mat) - 1)‖ ≤ ω * (8 / 7 * s) :=
    (opNorm_mul_le _ _).trans (mul_le_mul hω hE'1 (norm_nonneg _) hω0)
  have t3 := norm_add₃_le (a := ((E : Mat) - 1) * ((W : Mat) - 1) * E')
    (b := ((W : Mat) - 1) * ((E' : Mat) - 1)) (c := ((E * E' : GLN) : Mat) - 1)
  have hsq : s ^ 2 ≤ 16 * (‖a‖ * m₀) ^ 2 := by nlinarith
  have hsω := mul_le_mul_of_nonneg_right hs hω0
  have hp : 0 ≤ ‖a‖ * m₀ * ω :=
    mul_nonneg (mul_nonneg (norm_nonneg a) ((norm_nonneg _).trans h1)) hω0
  linarith

end Plaquette

namespace WilsonLoop

open SupportField

/-! ### The size of a move -/

/-- **The size of a move** (Core, `eq:background-bounds` at one spacing): the form `A` has the size
`ρ` at the configuration `U` in the units of the spacing `a`, the differences being those of the
spacing `a₀` of the lattice: `a|A(b)| ≤ ρ`, `a²|(D_{U,μ}A_ν)(x)| ≤ ρ` and
`a³|(D_U^*D_U A)_μ(x)| ≤ ρ` at every bond and site.  On a sequence all of whose sites lie in a
layer of the spacing `a` (the torus sequence of an order `p`, `a = a_p`), a form with
`‖A‖_{∞,*} + ‖D^*DA‖_{∞,(-3)} ≤ ρ` (`eq:background-bounds`) has the size `ρ`, and a form of the
size `ρ` has that norm at most `3ρ`. -/
structure MoveBound (a₀ : ℂ) (U : Config N n) (A : Form1 N n) (a ρ : ℝ) : Prop where
  /-- The values, in the units of `a`. -/
  norm_le : ∀ μ x, a * ‖A μ x‖ ≤ ρ
  /-- The covariant first differences, in the units of `a²`. -/
  norm_Dfw_le : ∀ μ ν x, a ^ 2 * ‖Dfw a₀ U μ (A ν) x‖ ≤ ρ
  /-- The second differences `D_U^*D_U A`, in the units of `a³`. -/
  norm_Ds2_D1_le : ∀ μ x, a ^ 3 * ‖Ds2 a₀ U (D1 a₀ U A) μ x‖ ≤ ρ

/-! ### The plaquettes and the current of a moved gauge field -/

section Moved

variable [NeZero N] [NeZero n] {G : GaugeGroup N}

omit [NeZero N] [NeZero n] in
/-- The exponents of a real multiple `a A` of a form with values in `𝔤` lie in `𝔤`. -/
theorem smul_mem_lie_of_forall {A : Form1 N n} (hA : ∀ μ x, A μ x ∈ G.lie) (a : ℝ) :
    ∀ μ x, ((a : ℂ) • A) μ x ∈ G.lie :=
  fun μ x ↦ G.smul_mem_lie (hA μ x) a

omit [NeZero N] [NeZero n] in
/-- The gauge field `e^{iaA}V` moved by `aA` is upstream's configuration `e^{iaA}V`
(`CoreLean.expMul`). -/
theorem GField.toConfig_move_smul (V : GField G n) {A : Form1 N n} (hA : ∀ μ x, A μ x ∈ G.lie)
    (a : ℝ) : (V.move ((a : ℂ) • A) (smul_mem_lie_of_forall hA a)).toConfig =
      expMul (a : ℂ) A V.toConfig := by
  funext μ x
  change expU (Complex.I • ((a : ℂ) • A) μ x) * _ = _
  rw [Pi.smul_apply, Pi.smul_apply, smul_smul]
  rfl

/-- **The plaquettes of a moved gauge field** (Core, `lem:product-plaquette`): at the plaquette
`p = p_{μν}(x)`, if the values of `A` on the bonds are at most `m₀`, the two differences
`D_{V,μ}A_ν(x)`, `D_{V,ν}A_μ(x)` at most `m₁` and `am₀ ≤ 1/32`, then
`|(e^{iaA}V)(∂p) - 1| ≤ |V(∂p) - 1| + 2a²m₁ + 32(am₀)² + 10am₀√N|V(∂p) - 1|`. -/
theorem plaqDev_move_le (V : GField G n) {A : Form1 N n} (hA : ∀ μ x, A μ x ∈ G.lie) {a : ℝ}
    (ha : 0 < a) (x : Site n) (μ ν : Fin 4) {m₀ m₁ : ℝ} (hm₀ : ∀ μ x, ‖A μ x‖ ≤ m₀)
    (hm₁ : ‖Dfw (a : ℂ) V.toConfig μ (A ν) x‖ ≤ m₁)
    (hm₁' : ‖Dfw (a : ℂ) V.toConfig ν (A μ) x‖ ≤ m₁) (hm : a * m₀ ≤ 1 / 32) :
    (plaqDev (V.move ((a : ℂ) • A) (smul_mem_lie_of_forall hA a)) (x, μ, ν) : ℝ) ≤
      plaqDev V (x, μ, ν) + 2 * a ^ 2 * m₁ + 32 * (a * m₀) ^ 2 +
        10 * (a * m₀) * (Real.sqrt N * plaqDev V (x, μ, ν)) := by
  have hna : ‖(a : ℂ)‖ = a := by rw [Complex.norm_real, Real.norm_of_nonneg ha.le]
  have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have hAd : ∀ (W : G.carrier) (X : Mat), ‖Ad (W : GLN) X‖ = ‖X‖ := fun W X ↦ G.opNorm_Ad W.2 X
  have h := norm_plaq_expMul_sub_plaq_le (a : ℂ) (Complex.ofReal_ne_zero.2 ha.ne') V.toConfig A
    μ ν x (m₀ := m₀) (ω := Real.sqrt N * plaqDev V (x, μ, ν)) (hm₀ μ x)
    (by rw [GField.toConfig_apply, hAd]; exact hm₀ ν _)
    (by rw [GField.toConfig_apply, hAd, norm_neg]; exact hm₀ μ _) (hm₀ ν x)
    (opNorm_le_sqrt_mul_hs _) (by rwa [hna])
  rw [hna] at h
  have hD : ‖D1 (a : ℂ) V.toConfig A μ ν x‖ ≤ 2 * m₁ :=
    (norm_sub_le _ _).trans (by linarith)
  have ha2 : a ^ 2 * ‖D1 (a : ℂ) V.toConfig A μ ν x‖ ≤ a ^ 2 * (2 * m₁) :=
    mul_le_mul_of_nonneg_left hD (by positivity)
  have hmove : (plaqDev (V.move ((a : ℂ) • A) (smul_mem_lie_of_forall hA a)) (x, μ, ν) : ℝ) =
      hs (((plaq (expMul (a : ℂ) A V.toConfig) μ ν x : GLN) : Mat) - 1) := by
    rw [coe_plaqDev, GField.toConfig_move_smul V hA a]
  rw [hmove, coe_plaqDev] at *
  have e : ((plaq (expMul (a : ℂ) A V.toConfig) μ ν x : GLN) : Mat) - 1 =
      (((plaq V.toConfig μ ν x : GLN) : Mat) - 1) +
        (((plaq (expMul (a : ℂ) A V.toConfig) μ ν x : GLN) : Mat) - plaq V.toConfig μ ν x) := by
    abel
  have h' := (hs_le_opNorm hN _).trans h
  rw [e]
  refine (hs_add_le _ _).trans ?_
  linarith

/-- **The current of a moved gauge field** (Core, `lem:current-expansion`(i),
`eq:current-remainder`; upstream's `CoreLean.current_remainder`): for a group `G ⊆ G^c`, if the
values of `A` are at most `m₀`, its covariant first differences at most `m₁`, the plaquettes of `V`
at most `h ≤ c₆ = (48√N)⁻¹` and `am₀ ≤ c₆`, then at every bond
`|J(e^{iaA}V)| ≤ |J(V)| + |D_V^*D_V A| + C₈((m₀ + am₁)(m₁ + a⁻²h) + m₀³)`, `C₈ = 512N`. -/
theorem norm_current_move_le (hGc : G.carrier ≤ G.complexified) (hG : G.LieInput)
    (V : GField G n) {A : Form1 N n} (hA : ∀ μ x, A μ x ∈ G.lie) {a : ℝ} (ha : 0 < a)
    (μ : Fin 4) (x : Site n) {m₀ m₁ h : ℝ} (hm₀ : ∀ μ x, ‖A μ x‖ ≤ m₀)
    (hm₁ : ∀ μ ν x, ‖Dfw (a : ℂ) V.toConfig μ (A ν) x‖ ≤ m₁)
    (hP : ∀ p, (plaqDev V p : ℝ) ≤ h) (hh : h ≤ 1 / (48 * Real.sqrt N))
    (hm : a * m₀ ≤ 1 / (48 * Real.sqrt N)) :
    ‖current (a : ℂ) hG (V.move ((a : ℂ) • A) (smul_mem_lie_of_forall hA a)).toConfig μ x‖ ≤
      ‖current (a : ℂ) hG V.toConfig μ x‖ + ‖Ds2 (a : ℂ) V.toConfig (D1 (a : ℂ) V.toConfig A) μ x‖ +
        512 * N * ((m₀ + a * m₁) * (m₁ + a⁻¹ ^ 2 * h) + m₀ ^ 3) := by
  have hna : ‖(a : ℂ)‖ = a := by rw [Complex.norm_real, Real.norm_of_nonneg ha.le]
  have hm₀0 : 0 ≤ m₀ := (norm_nonneg _).trans (hm₀ μ x)
  have hm₁0 : 0 ≤ m₁ := (norm_nonneg _).trans (hm₁ μ μ x)
  have hAd : ∀ (W : G.carrier) (Z : Mat), ‖Ad (W : GLN) Z‖ ≤ 2 * ‖Z‖ := fun W Z ↦ by
    rw [G.opNorm_Ad W.2 Z]; linarith [norm_nonneg Z]
  have h := current_remainder (a : ℂ) hG (Complex.ofReal_ne_zero.2 ha.ne') V.toConfig
    (fun μ x ↦ hGc (V μ x).2) A (fun μ x ↦ GaugeGroup.lie_subset_lieC (hA μ x)) μ x hm₀0 hm₁0 hh
    (by rwa [hna]) (fun ν _ y _ ↦ by simpa only [coe_plaqDev] using hP (y, ν, μ))
    (fun ν _ y _ ↦ ⟨hm₀ ν y, hm₀ μ y, hm₀ μ _, hm₀ ν _⟩)
    (fun ν _ y _ Z ↦ ⟨hAd (V ν y) Z, hAd (V μ y) Z⟩)
    (fun ν _ Z ↦ hAd (V.val ⟨x, ν, false⟩) Z)
    (fun ν _ y _ ↦ ⟨hm₁ ν μ y, hm₁ μ ν y⟩) (fun ν _ ↦ hm₁ ν ν _)
  rw [hna] at h
  rw [GField.toConfig_move_smul V hA a]
  have e : current (a : ℂ) hG (expMul (a : ℂ) A V.toConfig) μ x =
      current (a : ℂ) hG V.toConfig μ x + Ds2 (a : ℂ) V.toConfig (D1 (a : ℂ) V.toConfig A) μ x +
        (current (a : ℂ) hG (expMul (a : ℂ) A V.toConfig) μ x - current (a : ℂ) hG V.toConfig μ x -
          Ds2 (a : ℂ) V.toConfig (D1 (a : ℂ) V.toConfig A) μ x) := by
    abel
  rw [e]
  exact norm_add₃_le.trans (add_le_add le_rfl h)

end Moved

/-! ### The regular fields of a torus under a move -/

section Torus

variable [NeZero N] {G : GaugeGroup N} {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ}

omit [NeZero N] in
/-- The values of a form of size `ρ` in the units of `a` are at most `ρ/a`. -/
theorem MoveBound.norm_le_div {a₀ : ℂ} {U : Config N n} {A : Form1 N n} {a ρ : ℝ}
    (h : MoveBound a₀ U A a ρ) (ha : 0 < a) (μ : Fin 4) (x : Site n) : ‖A μ x‖ ≤ ρ / a :=
  (le_div_iff₀' ha).2 (h.norm_le μ x)

omit [NeZero N] in
/-- The covariant first differences of a form of size `ρ` in the units of `a` are at most
`ρ/a²`. -/
theorem MoveBound.norm_Dfw_le_div {a₀ : ℂ} {U : Config N n} {A : Form1 N n} {a ρ : ℝ}
    (h : MoveBound a₀ U A a ρ) (ha : 0 < a) (μ ν : Fin 4) (x : Site n) :
    ‖Dfw a₀ U μ (A ν) x‖ ≤ ρ / a ^ 2 :=
  (le_div_iff₀' (pow_pos ha 2)).2 (h.norm_Dfw_le μ ν x)

omit [NeZero N] in
/-- The size of a move is nonnegative. -/
theorem MoveBound.nonneg [NeZero n] {a₀ : ℂ} {U : Config N n} {A : Form1 N n} {a ρ : ℝ}
    (h : MoveBound a₀ U A a ρ) (ha : 0 < a) : 0 ≤ ρ :=
  (mul_nonneg ha.le (norm_nonneg _)).trans (h.norm_le 0 0)

/-- **The regular fields of a torus are stable under the small moves** (Core, `def:regular-fields`,
`lem:product-plaquette`, `lem:current-expansion`(i); the step from `eq:background-bounds` to the
regularity of `U(B)` in the proof of `thm:background-field`): on the torus sequence of an order
`p`, if `V ∈ 𝔘(α)` and the form `A` with values in `𝔤` has the size `ρ` at `V` in the units of
`a_p` (`MoveBound`), with `α, ρ ≤ c₆ = (48√N)⁻¹`, then the moved field `e^{ia₀A}V` lies in
`𝔘(α + (4 + 512N)ρ)`.

The number `4 + 512N` does not depend on the scales: the plaquettes move by `O(ρ(a₀/a_p)²)`, and
the current by `|D_V^*D_V A| ≤ ρ a_p⁻³` and a remainder `O(Nρ a_p⁻³)`, both within the bounds of
`𝔘` at every `j ≤ p` since `a_j ≤ a_p`.  The group is assumed in its complexification, as
upstream's `CoreLean.current_remainder` asks (`GaugeGroup.carrier_le_complexified` for a compact
connected group). -/
theorem restrict_move_mem_regularFields_torus (hGc : G.carrier ≤ G.complexified)
    (hG : G.LieInput) {p : ℕ} {hp : p ≤ S.k} {V : GField G S.size} {α ρ : ℝ}
    (hV : restrict Finset.univ V ∈ regularFields (DomainSeq.torus S e he R p hp) Finset.univ hG α)
    {A : Form1 N S.size} (hA : ∀ μ x, A μ x ∈ G.lie)
    (hAρ : MoveBound (S.spacing 0 : ℂ) V.toConfig A (S.spacing p) ρ) (hα : 0 ≤ α)
    (hαc : α ≤ 1 / (48 * Real.sqrt N)) (hρc : ρ ≤ 1 / (48 * Real.sqrt N)) :
    restrict Finset.univ (V.move ((S.spacing 0 : ℂ) • A) (smul_mem_lie_of_forall hA _)) ∈
      regularFields (DomainSeq.torus S e he R p hp) Finset.univ hG (α + (4 + 512 * N) * ρ) := by
  set a₀ := S.spacing 0
  set a := S.spacing p
  have ha₀ : 0 < a₀ := S.spacing_pos 0
  have ha : 0 < a := S.spacing_pos p
  set t := a₀ / a with ht_def
  have ht0 : 0 ≤ t := by positivity
  have ht1 : t ≤ 1 := (div_le_one ha).2 (S.spacing_monotone (Nat.zero_le p))
  have hρ0 : 0 ≤ ρ := hAρ.nonneg ha
  have hsN : 1 ≤ Real.sqrt N :=
    Real.one_le_sqrt.2 (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne N))
  have hc48 : 1 / (48 * Real.sqrt N) ≤ 1 / 48 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hαN : Real.sqrt N * α ≤ 1 / 48 := by
    rw [le_div_iff₀ (by positivity)] at hαc
    nlinarith
  have hm₀ := hAρ.norm_le_div ha
  have hm₁ := hAρ.norm_Dfw_le_div ha
  have hat : a₀ * (ρ / a) = t * ρ := by rw [ht_def]; ring
  have htρ : t * ρ ≤ 1 / (48 * Real.sqrt N) := (mul_le_of_le_one_left hρ0 ht1).trans hρc
  simp only [regularFields, Set.mem_ofPred_eq, SupportField.extend_restrict_univ] at hV ⊢
  obtain ⟨hP, hJ⟩ := hV
  -- the plaquettes of `V` are at most `α (a₀/a_p)²`
  have hPV : ∀ q, (plaqDev V q : ℝ) ≤ α * t ^ 2 := fun ⟨x, μ, ν⟩ ↦
    plaqDev_le_of_forall_mem_plaquettesIn (D := Finset.univ) (by positivity)
      (fun q hq ↦ hP p hp q (by rwa [DomainSeq.torus_Ω_of_le le_rfl, Finset.inter_univ]))
      (Finset.subset_univ _)
  refine ⟨fun j hj q hq ↦ ?_, fun j hj b hb hbj ↦ ?_⟩
  · rcases le_or_gt j p with hjp | hjp
    swap
    · simp [DomainSeq.torus_Ω_of_lt hjp, plaquettesIn_empty] at hq
    set tj := a₀ / S.spacing j
    have htj : t ≤ tj := div_le_div_of_nonneg_left ha₀.le (S.spacing_pos j)
      (S.spacing_monotone hjp)
    have htj2 : t ^ 2 ≤ tj ^ 2 := pow_le_pow_left₀ ht0 htj 2
    obtain ⟨x, μ, ν⟩ := q
    have h := plaqDev_move_le V hA ha₀ x μ ν hm₀ (hm₁ μ ν x) (hm₁ ν μ x)
      (by rw [hat]; linarith)
    have hd := hP j hj _ hq
    have hd' := hPV (x, μ, ν)
    have hd0 : (0 : ℝ) ≤ plaqDev V (x, μ, ν) := NNReal.coe_nonneg _
    have T1 : 2 * a₀ ^ 2 * (ρ / a ^ 2) ≤ 2 * ρ * tj ^ 2 := by
      have : 2 * a₀ ^ 2 * (ρ / a ^ 2) = 2 * ρ * t ^ 2 := by rw [ht_def]; ring
      rw [this]
      exact mul_le_mul_of_nonneg_left htj2 (by positivity)
    have T2 : 32 * (a₀ * (ρ / a)) ^ 2 ≤ ρ * tj ^ 2 := by
      rw [hat]
      nlinarith [mul_le_mul_of_nonneg_left htj2 hρ0, mul_nonneg hρ0 (sq_nonneg t)]
    have T3 : 10 * (a₀ * (ρ / a)) * (Real.sqrt N * plaqDev V (x, μ, ν)) ≤ ρ * tj ^ 2 := by
      rw [hat]
      have k1 : Real.sqrt N * plaqDev V (x, μ, ν) ≤ Real.sqrt N * α * t ^ 2 := by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hd' (by positivity)
      have k2 : Real.sqrt N * α * t ^ 2 ≤ 1 / 48 * tj ^ 2 :=
        mul_le_mul hαN htj2 (sq_nonneg t) (by norm_num)
      have k3 : t * ρ ≤ ρ := mul_le_of_le_one_left hρ0 ht1
      nlinarith [mul_nonneg ht0 hρ0, mul_nonneg (Real.sqrt_nonneg N) hd0]
    have hN : (0 : ℝ) ≤ 512 * N := by positivity
    nlinarith [mul_nonneg hN (mul_nonneg hρ0 (sq_nonneg tj))]
  · rcases le_or_gt j p with hjp | hjp
    swap
    · simp [DomainSeq.torus_Ω_of_lt hjp, bondsIn_empty] at hbj
    have haj : 0 < S.spacing j := S.spacing_pos j
    have haj3 : S.spacing j ^ 3 ≤ a ^ 3 := pow_le_pow_left₀ haj.le (S.spacing_monotone hjp) 3
    have hρj : ρ / a ^ 3 ≤ ρ / S.spacing j ^ 3 :=
      div_le_div_of_nonneg_left hρ0 (pow_pos haj 3) haj3
    have h := norm_current_move_le hGc hG V hA ha₀ b.1 b.2 hm₀ hm₁ hPV
      ((mul_le_of_le_one_right hα (pow_le_one₀ ht0 ht1)).trans hαc) (by rw [hat]; exact htρ)
    have hJV := hJ j hj b hb hbj
    have hDs : ‖Ds2 (a₀ : ℂ) V.toConfig (D1 (a₀ : ℂ) V.toConfig A) b.1 b.2‖ ≤ ρ / a ^ 3 :=
      (le_div_iff₀' (pow_pos ha 3)).2 (hAρ.norm_Ds2_D1_le b.1 b.2)
    have hR : (ρ / a + a₀ * (ρ / a ^ 2)) * (ρ / a ^ 2 + a₀⁻¹ ^ 2 * (α * t ^ 2)) +
        (ρ / a) ^ 3 ≤ ρ / a ^ 3 := by
      have e : (ρ / a + a₀ * (ρ / a ^ 2)) * (ρ / a ^ 2 + a₀⁻¹ ^ 2 * (α * t ^ 2)) +
          (ρ / a) ^ 3 = ρ / a ^ 3 * ((1 + t) * (ρ + α) + ρ ^ 2) := by
        rw [ht_def]; field_simp
      rw [e]
      refine mul_le_of_le_one_right (by positivity) ?_
      have : ρ ≤ 1 / 48 := hρc.trans hc48
      have : α ≤ 1 / 48 := hαc.trans hc48
      nlinarith
    have hN : (0 : ℝ) ≤ 512 * N := by positivity
    have hR' := mul_le_mul_of_nonneg_left (hR.trans hρj) hN
    have e : (α + (4 + 512 * N) * ρ) / S.spacing j ^ 3 =
        α / S.spacing j ^ 3 + 4 * (ρ / S.spacing j ^ 3) + 512 * N * (ρ / S.spacing j ^ 3) := by
      ring
    rw [e]
    have : 0 ≤ ρ / S.spacing j ^ 3 := by positivity
    linarith

end Torus

end WilsonLoop

end CoreLean
