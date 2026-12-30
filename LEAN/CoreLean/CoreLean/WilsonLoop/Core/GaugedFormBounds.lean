module

public import CoreLean.WilsonLoop.Core.LinearGauge

/-!
# The bounds of the form in a linear gauge at a site — Core `eq:linear-gauge`

The form `𝐁^g` of Core `lem:linear-gauge`(ii) (`gaugedForm`) is, at a bond `b`,
`a⁻¹ Υ(μ(b₋), a C_ρ, a b'(b))`.  The bounds of `Υ` (`norm_upsilon_zero_le`, `norm_upsilon_sub_le`,
`norm_upsilon_add_sub_le`) give the two bounds of `eq:linear-gauge` at each bond and each plaquette,
in any unit `A` of length: the lattice spacing `a` is the spacing of the sites and `A` the unit of
the scale (the Core's `a_j`).

## Main statements

* `norm_smul_sub_eq_sq_mul_norm_Dfw`: `‖a (f(x + e_κ) - f(x))‖ = a² ‖∇_κ f(x)‖` at the trivial
  gauge field.
* `norm_upsilon_le_add`: `‖Υ(y, c, β)‖ ≤ 2¹² ‖y‖ ‖c‖ + 2⁵ ‖β‖`.
* `mul_norm_gaugedForm_le`: `A ‖𝐁^g(b)‖ ≤ 2¹² ‖μ(b₋)‖ A ‖C_ρ‖ + 2⁵ A ‖b'(b)‖`, the first line of
  `eq:linear-gauge` at one bond.
* `sq_mul_norm_Dfw_gaugedForm_le`: `A² ‖∇_κ 𝐁^g_ν(x)‖ ≤ 2⁵ A² ‖∇_κ b'_ν(x)‖
  + 2¹³ A ‖C_κ‖ max(A ‖C_ν‖, A ‖b'_ν(x + e_κ)‖)`, the second line at one plaquette.

## Implementation notes

The statements are pointwise, on the lattice `Site n` with any set `W` carrying a chart
(`LinChart`); the suprema of `eq:linear-gauge` follow by taking the bounds of the arguments.  The
bounds `norm_gaugedForm_le` of `Core/LinearGauge.lean`, on the sets `fineSet S X` of a sequence of
domains with `a = a₀` and `A = a_j`, are the case of these statements with the suprema inserted.

## References

Core `lem:linear-gauge`(ii), `eq:linear-gauge`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open SequenceOperators

variable {N n : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

omit [NeZero N] in
/-- At the trivial gauge field the first difference of a `0`-form is the difference quotient:
`‖a (f(x + e_κ) - f(x))‖ = a² ‖∇_κ f(x)‖`. -/
theorem norm_smul_sub_eq_sq_mul_norm_Dfw {a : ℝ} (ha : 0 < a) (f : Form0 N n) (κ : Fin 4)
    (x : Site n) :
    ‖(a : ℂ) • (f (x + unit n κ) - f x)‖ = a ^ 2 * ‖Dfw (a : ℂ) 1 κ f x‖ := by
  have hd : Dfw (a : ℂ) 1 κ f x = (a : ℂ)⁻¹ • (f (x + unit n κ) - f x) := by simp [Dfw]
  rw [hd, norm_smul, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg ha.le]
  field_simp

/-- `‖Υ(y, c, β)‖ ≤ 2¹² ‖y‖ ‖c‖ + 2⁵ ‖β‖` for small arguments: `Υ` vanishes to the second order
at `y = 0` or `c = 0` when `β = 0`, and is Lipschitz in `β`. -/
theorem norm_upsilon_le_add {y c β : Mat} (hy : ‖y‖ < 1 / 64) (hc : ‖c‖ < 1 / 64)
    (hβ : ‖β‖ ≤ 1 / 128) : ‖upsilon y c β‖ ≤ 2 ^ 12 * ‖y‖ * ‖c‖ + 2 ^ 5 * ‖β‖ := by
  have h₁ := norm_upsilon_zero_le hy hc
  have h₂ := norm_upsilon_sub_le hy hc hβ (β' := 0) (by rw [norm_zero]; norm_num)
  rw [sub_zero] at h₂
  calc ‖upsilon y c β‖ = ‖upsilon y c 0 + (upsilon y c β - upsilon y c 0)‖ := by
        rw [add_sub_cancel]
    _ ≤ _ := (norm_add_le _ _).trans (add_le_add h₁ h₂)

variable {a A : ℝ} {C : Fin 4 → Matrix (Fin N) (Fin N) ℂ} {crd : Site n → Fin 4 → ℤ}
  {b' : Form1 N n} {ν : Fin 4} {x : Site n}

omit [NeZero N] in
/-- `a ‖𝐁^g(b)‖ = ‖Υ(μ(b₋), a C_ν, a b'(b))‖`. -/
theorem mul_norm_gaugedForm (ha : 0 < a) :
    a * ‖gaugedForm a C crd b' ν x‖ =
      ‖upsilon (linExp a C crd x) ((a : ℂ) • C ν) ((a : ℂ) • b' ν x)‖ := by
  rw [gaugedForm, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg ha.le,
    ← mul_assoc, mul_inv_cancel₀ ha.ne', one_mul]

/-- **The form `𝐁^g` at a bond** (Core `eq:linear-gauge`, first line, at one bond, in the unit
`A`): `A ‖𝐁^g(b)‖ ≤ 2¹² ‖μ(b₋)‖ A ‖C_ν‖ + 2⁵ A ‖b'(b)‖` when `‖μ(b₋)‖`, `a ‖C_ν‖ < 1/64` and
`a ‖b'(b)‖ ≤ 1/128`. -/
theorem mul_norm_gaugedForm_le (ha : 0 < a) (hA : 0 ≤ A) (hμ : ‖linExp a C crd x‖ < 1 / 64)
    (hC : a * ‖C ν‖ < 1 / 64) (hb : a * ‖b' ν x‖ ≤ 1 / 128) :
    A * ‖gaugedForm a C crd b' ν x‖ ≤
      2 ^ 12 * ‖linExp a C crd x‖ * (A * ‖C ν‖) + 2 ^ 5 * (A * ‖b' ν x‖) := by
  have h := norm_upsilon_le_add hμ (by rwa [norm_real_smul ha.le])
    (by rwa [norm_real_smul ha.le] : ‖(a : ℂ) • b' ν x‖ ≤ 1 / 128)
  rw [← mul_norm_gaugedForm ha, norm_real_smul ha.le, norm_real_smul ha.le] at h
  have hk : 0 ≤ A / a := div_nonneg hA ha.le
  calc A * ‖gaugedForm a C crd b' ν x‖ = A / a * (a * ‖gaugedForm a C crd b' ν x‖) := by
        field_simp
    _ ≤ A / a * (2 ^ 12 * ‖linExp a C crd x‖ * (a * ‖C ν‖) + 2 ^ 5 * (a * ‖b' ν x‖)) := by
        gcongr
    _ = _ := by field_simp

/-- **The first differences of `𝐁^g` at a plaquette** (Core `eq:linear-gauge`, second line, at
one plaquette, in the unit `A`): at a site `x` whose bond of the direction `κ` lies in the chart,
`A² ‖∇_κ 𝐁^g_ν(x)‖ ≤ 2⁵ A² ‖∇_κ b'_ν(x)‖ + 2¹³ A ‖C_κ‖ max(A ‖C_ν‖, A ‖b'_ν(x + e_κ)‖)`, when
`‖μ(x)‖ ≤ 1/128`, `a ‖C_κ‖ < 1/128`, `a ‖C_ν‖ < 1/64` and `a ‖b'_ν‖ ≤ 1/128` at `x` and
`x + e_κ`. -/
theorem sq_mul_norm_Dfw_gaugedForm_le [NeZero n] {W : Set (Site n)} {x₀ : Site n} {D : ℝ}
    (hW : LinChart W x₀ crd D) {κ : Fin 4} (hx : x ∈ bondsOf W κ) (ha : 0 < a) (hA : 0 ≤ A)
    (hμ : ‖linExp a C crd x‖ ≤ 1 / 128) (hCκ : a * ‖C κ‖ < 1 / 128) (hCν : a * ‖C ν‖ < 1 / 64)
    (hb : a * ‖b' ν x‖ ≤ 1 / 128) (hbp : a * ‖b' ν (x + unit n κ)‖ ≤ 1 / 128) :
    A ^ 2 * ‖Dfw (a : ℂ) 1 κ (gaugedForm a C crd b' ν) x‖ ≤
      2 ^ 5 * (A ^ 2 * ‖Dfw (a : ℂ) 1 κ (b' ν) x‖) +
        2 ^ 13 * (A * ‖C κ‖) * max (A * ‖C ν‖) (A * ‖b' ν (x + unit n κ)‖) := by
  set y := linExp a C crd x
  set c := (a : ℂ) • C ν
  set β := (a : ℂ) • b' ν x
  set βp := (a : ℂ) • b' ν (x + unit n κ)
  have hn (Z : Mat) : ‖(a : ℂ) • Z‖ = a * ‖Z‖ := norm_real_smul ha.le Z
  -- the difference of `𝐁^g` along the bond, as a difference of values of `Υ`
  have he : (a : ℂ) • (gaugedForm a C crd b' ν (x + unit n κ) - gaugedForm a C crd b' ν x) =
      (upsilon (y + (a : ℂ) • C κ) c βp - upsilon y c βp) + (upsilon y c βp - upsilon y c β) := by
    have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
    rw [gaugedForm, gaugedForm, linExp_step hW C hx, ← smul_sub, smul_smul, mul_inv_cancel₀ ha',
      one_smul]
    abel
  have h₁ := norm_upsilon_add_sub_le (y := y) (w := (a : ℂ) • C κ) (c := c) (β := βp) hμ
    (by rwa [hn]) (by rwa [hn]) (by rw [hn]; linarith)
  have h₂ := norm_upsilon_sub_le (y := y) (c := c) (β := βp) (β' := β) (hμ.trans_lt (by norm_num))
    (by rwa [hn]) (by rwa [hn]) (by rwa [hn])
  have hd : a ^ 2 * ‖Dfw (a : ℂ) 1 κ (gaugedForm a C crd b' ν) x‖ ≤
      2 ^ 5 * (a ^ 2 * ‖Dfw (a : ℂ) 1 κ (b' ν) x‖) +
        2 ^ 13 * (a * ‖C κ‖) * max (a * ‖C ν‖) (a * ‖b' ν (x + unit n κ)‖) := by
    rw [← norm_smul_sub_eq_sq_mul_norm_Dfw ha, ← norm_smul_sub_eq_sq_mul_norm_Dfw ha, he, smul_sub]
    rw [hn, hn, hn] at h₁
    refine (norm_add_le _ _).trans ?_
    linarith
  have hk : 0 ≤ A / a := div_nonneg hA ha.le
  calc A ^ 2 * ‖Dfw (a : ℂ) 1 κ (gaugedForm a C crd b' ν) x‖ =
        (A / a) ^ 2 * (a ^ 2 * ‖Dfw (a : ℂ) 1 κ (gaugedForm a C crd b' ν) x‖) := by
        field_simp
    _ ≤ (A / a) ^ 2 * (2 ^ 5 * (a ^ 2 * ‖Dfw (a : ℂ) 1 κ (b' ν) x‖) +
        2 ^ 13 * (a * ‖C κ‖) * max (a * ‖C ν‖) (a * ‖b' ν (x + unit n κ)‖)) := by gcongr
    _ = _ := by
        have hmax : max (A * ‖C ν‖) (A * ‖b' ν (x + unit n κ)‖) =
            A / a * max (a * ‖C ν‖) (a * ‖b' ν (x + unit n κ)‖) := by
          rw [mul_max_of_nonneg _ _ hk]
          congr 1 <;> field_simp
        rw [hmax]
        field_simp

end CoreLean.WilsonLoop
