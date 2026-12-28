module

public import CoreLean.SS1
public import CoreLean.WilsonLoop.Core.CornerLift
public import CoreLean.WilsonLoop.Core.NearConstantGauge

/-!
# The estimate of the curl of a lifted form

The proof of Core `lem:cut-source-size` bounds the data `μ(c) = I_c^*J` of the source of the third
field from one scale to the next.  At the spacing `t ≤ R = a_h` the links of the averaged
configuration `X` differ from `1` by at most `Crt/R`, and its plaquettes and its translates by `t`
by `Cr(t/R)²`.  On subdividing, the Core has

`‖Q^{pl}𝓛⁰ - 1‖ ≤ Cr(t/R)²`,  `‖D_X𝓛 - 𝓛₂D_{M(X)}‖_{∞→∞} ≤ Crt/R²`.

The first is in `Core/NearConstantGauge.lean`.  This file proves the second.  The field is
`X = e^{iA}` near the blocks of a plaquette of the coarser lattice, with a form `A` which is within
`η = Cr(t/R)²` of its values at the centre, of the size `δ = Crt/R` (`IsNearConstantOn`), and the
bound is a multiple of `(δ² + η)/t`.

**The derivation.**  In the linear gauge (`IsNearConstantOn.exists_gauge`) the links are within
`C(δ² + η)` of `1`.  The defect `D_X𝓛 - 𝓛₂D_{M(X)}` is covariant (`liftCurlDefect_gauge_apply`),
is `0` at the trivial field, and is Lipschitz near it (`norm_liftCurlDefect_UX_le`).  The bound is
local: at a plaquette at a point of the block of `y` it has the four values of the form on the
plaquette of the coarser lattice at `y`.  The powers of `t/R` were checked numerically against a
transcription of the definitions, for `L = 3`.

## Main statements

* `CoreLean.MultiscaleAverages.exists_norm_liftCurlDefect_le_of_isNearConstantOn`:
  **`‖D_X𝓛 - 𝓛₂D_{M(X)}‖ ≤ C(δ² + η)/a`**, with `C` depending on `L` only.

## References

* Core `lem:cut-source-size`, `def:chain-fields`, `prop:relative-average`(ii).
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace MultiscaleAverages

open LatticePaths BlockPaths AxialReference RelativeAverage AverageHolo RetainedUnit

variable {N h m k j : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "logM" => fun W : (Matrix (Fin N) (Fin N) ℂ)ˣ ↦ LogM (W : Matrix (Fin N) (Fin N) ℂ)

/-! ### The curl of the lift near the trivial field -/

section Trivial

variable {X : Form1 N (nn h m k j)}

omit [NeZero N] in
/-- The values of the lift at `e^{iX}` are near those at the trivial field, `L C_ν(y)` in the last
layer. -/
theorem norm_stepLift_UX_sub_le (hj : j < k) (hX : ‖X‖ ≤ 1 / (64 * (256 * Lr h) ^ 2))
    (C : Form1 N (nn h m k (j + 1))) (ν : Fin 4) (y : Site (nn h m k (j + 1))) (p : Pts h) :
    ‖stepLift h m k j (UX X) C ν (ofs (up h m k j y) (offP h p)) -
      (if offP h p ν = h then ((2 * h + 1 : ℕ) : ℂ) • C ν y else 0)‖ ≤
      128 * (256 * Lr h) ^ 2 * Lr h * ‖X‖ * ‖C ν y‖ := by
  have hL1 : (1 : ℝ) ≤ Lr h := by exact_mod_cast (by omega : 1 ≤ 2 * h + 1)
  have hLh : 2 * (h : ℝ) ≤ Lr h := by
    have : Lr h = 2 * h + 1 := by simp [Lr]
    linarith
  have hX0 := norm_nonneg X
  have hZ := norm_nonneg (C ν y)
  have hXL : ‖X‖ * (64 * (256 * Lr h) ^ 2) ≤ 1 := (le_div_iff₀ (by positivity)).1 hX
  rw [stepLift_apply_ofs hj]
  split_ifs
  · have hn := four_mul_add_two_le_nn h m k j hj
    have hF := norm_faceMean_UX_sub_le (N := N) hn (up h m k j y) ν hX
    set F := faceMean (UX (N := N) X) (up h m k j y) ν h
    set W : Mat := Ring.inverse F (C ν y)
    have hW : ‖W‖ ≤ 2 * ‖C ν y‖ := norm_inverse_faceMean_le_of_norm_sub_le hF _
    have hFW : F W = C ν y := congrArg (fun T : Module.End ℂ Mat ↦ T (C ν y))
      (Ring.mul_inverse_cancel _ (isUnit_faceMean_of_norm_sub_le hF))
    have h1 : ‖W - C ν y‖ ≤ 32 * (256 * Lr h) ^ 2 * ‖X‖ * (2 * ‖C ν y‖) := by
      rw [norm_sub_rev]
      nth_rw 1 [← hFW]
      exact (norm_faceMean_UX_sub_le_mul hn _ ν hX W).trans (by gcongr)
    have h2 : ‖Ad (trans (UX (N := N) X) (up h m k j y) h p)⁻¹ W - W‖ ≤
        512 * Lr h * ‖X‖ * (2 * ‖C ν y‖) := by
      refine (norm_Ad_inv_trans_UX_sub_le _ p (by nlinarith) W).trans ?_
      exact mul_le_mul (mul_le_mul_of_nonneg_right (by linarith) hX0) hW (norm_nonneg _)
        (by positivity)
    rw [← smul_sub, norm_smul, Complex.norm_natCast]
    have h3 := (norm_add_le _ _).trans (add_le_add h2 h1)
    rw [sub_add_sub_cancel] at h3
    refine (mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg _)).trans ?_
    have h4 : 512 * Lr h ≤ 32 * (256 * Lr h) ^ 2 := by nlinarith
    have h5 := mul_le_mul_of_nonneg_right h4 (mul_nonneg hX0 hZ)
    have h6 := mul_le_mul_of_nonneg_left h5 (Lr_pos h).le
    change Lr h * _ ≤ _
    linarith
  · rw [sub_zero, norm_zero]
    positivity

/-- The links of `e^{iX}` act nearly trivially. -/
theorem norm_Ad_UX_sub_le (hX : ‖X‖ ≤ 1 / 4) (μ : Fin 4) (x : Site (nn h m k j)) (Z : Mat) :
    ‖Ad (UX (N := N) X μ x) Z - Z‖ ≤ 8 * ‖X‖ * ‖Z‖ := by
  have h1 : ‖X μ x‖ ≤ ‖X‖ := (norm_le_pi_norm (X μ) x).trans (norm_le_pi_norm X μ)
  have h2 : ‖((UX (N := N) X μ x : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Mat) - 1‖ ≤ 2 * ‖X‖ := by
    simp only [UX, moveC, oneC, mul_one]
    exact (norm_expU_I_smul_sub_one_le_two_mul (h1.trans (by linarith))).trans (by linarith)
  refine (MovedPlaquette.norm_Ad_P_sub_le _ Z (by linarith)).trans ?_
  have := mul_le_mul_of_nonneg_right h2 (norm_nonneg Z)
  linarith

/-- One transport of the curl of the lift at `e^{iX}`, against its value on the corner plaquettes:
both are near `[p_μ = p_ν = h] La⁻¹(C_ν(y + e_μ) - C_ν(y))`. -/
theorem norm_Dfw_stepLift_UX_sub_le (hj : j < k) (hX : ‖X‖ ≤ 1 / (64 * (256 * Lr h) ^ 2)) (a : ℂ)
    (C : Form1 N (nn h m k (j + 1))) {μ ν : Fin 4} (hμν : μ ≠ ν) (y : Site (nn h m k (j + 1)))
    (p : Pts h) :
    ‖Dfw a (UX X) μ (stepLift h m k j (UX X) C ν) (ofs (up h m k j y) (offP h p)) -
      (if offP h p μ = h ∧ offP h p ν = h then ((2 * h + 1 : ℕ) : ℂ) ^ 2 •
        Ad (trans (UX (N := N) X) (up h m k j y) h p)⁻¹
          (Dfw (((2 * h + 1 : ℕ) : ℂ) * a) (Mcfg h m k (fun _ ↦ True) logM j (UX X)) μ (C ν) y)
        else 0)‖ ≤
      512 * (256 * Lr h) ^ 2 * Lr h * ‖X‖ * ‖a⁻¹‖ * (‖C ν y‖ + ‖C ν (y + unit _ μ)‖) := by
  have hL1 : (1 : ℝ) ≤ Lr h := by exact_mod_cast (by omega : 1 ≤ 2 * h + 1)
  have hLh : 2 * (h : ℝ) ≤ Lr h := by
    have : Lr h = 2 * h + 1 := by simp [Lr]
    linarith
  have hL0 : ((2 * h + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hX0 := norm_nonneg X
  have hXL : ‖X‖ * (64 * (256 * Lr h) ^ 2) ≤ 1 := (le_div_iff₀ (by positivity)).1 hX
  have hXL' : Lr h * ‖X‖ ≤ 1 / 8192 := by nlinarith [mul_nonneg (sub_nonneg.2 hL1) hX0]
  have hX4 : ‖X‖ ≤ 1 / 8192 := by nlinarith
  set K := 128 * (256 * Lr h) ^ 2 * Lr h with hK
  have hK1 : 8388608 * Lr h ^ 2 ≤ K := by
    nlinarith [mul_nonneg (sub_nonneg.2 hL1) (sq_nonneg (Lr h))]
  have hKX : K * ‖X‖ ≤ 2 * Lr h := by
    have := mul_le_mul_of_nonneg_left hXL (Lr_pos h).le
    linarith
  have hL2 : Lr h ≤ Lr h ^ 2 := by nlinarith
  set x := ofs (up h m k j y) (offP h p)
  set S := stepLift h m k j (UX X) C ν with hS
  -- the two values of the lift
  have h1 := norm_stepLift_UX_sub_le hj hX C ν y p
  obtain ⟨p', hp', hx'⟩ := exists_ofs_up_offP_add_unit hj y p μ
  have h2 := norm_stepLift_UX_sub_le hj hX C ν (if offP h p μ = h then y + unit _ μ else y) p'
  rw [← hx', hp' ν hμν.symm] at h2
  set y' := if offP h p μ = h then y + unit _ μ else y with hy'
  set L : ℂ := ((2 * h + 1 : ℕ) : ℂ) with hL
  have hLn : ‖L‖ = Lr h := Complex.norm_natCast _
  have hCy' : ‖C ν y'‖ ≤ ‖C ν y‖ + ‖C ν (y + unit _ μ)‖ := by
    simp only [hy']
    split_ifs <;> linarith [norm_nonneg (C ν y), norm_nonneg (C ν (y + unit _ μ))]
  set c := ‖C ν y‖ + ‖C ν (y + unit _ μ)‖ with hc
  have hCy : ‖C ν y‖ ≤ c := le_add_of_nonneg_right (norm_nonneg _)
  have hCμ : ‖C ν (y + unit _ μ)‖ ≤ c := le_add_of_nonneg_left (norm_nonneg _)
  have hc0 : 0 ≤ c := (norm_nonneg _).trans hCy
  have h1' := h1.trans (mul_le_mul_of_nonneg_left hCy (by positivity : 0 ≤ K * ‖X‖))
  have h2' := h2.trans (mul_le_mul_of_nonneg_left hCy' (by positivity : 0 ≤ K * ‖X‖))
  -- the transport of the second one
  have hSn : ‖S (x + unit _ μ)‖ ≤ 3 * Lr h * c := by
    have h3 : ‖if offP h p ν = h then L • C ν y' else 0‖ ≤ Lr h * c := by
      split_ifs
      · rw [norm_smul, hLn]
        exact mul_le_mul_of_nonneg_left hCy' (Lr_pos h).le
      · rw [norm_zero]
        positivity
    have h4 := norm_le_norm_add_norm_sub' (S (x + unit _ μ))
      (if offP h p ν = h then L • C ν y' else 0)
    have h5 := mul_le_mul_of_nonneg_right hKX hc0
    linarith
  have h3 : ‖Ad (UX (N := N) X μ x) (S (x + unit _ μ)) - S (x + unit _ μ)‖ ≤
      24 * Lr h * ‖X‖ * c := by
    refine (norm_Ad_UX_sub_le (hX4.trans (by norm_num)) μ x _).trans ?_
    have := mul_le_mul_of_nonneg_left hSn (by positivity : 0 ≤ 8 * ‖X‖)
    linarith
  -- the coarse transports
  have h4 : ‖Ad (Mcfg h m k (fun _ ↦ True) logM j (UX (N := N) X) μ y) (C ν (y + unit _ μ)) -
      C ν (y + unit _ μ)‖ ≤ 48 * Lr h * ‖X‖ * c := by
    have h5 : ‖((avgM (UX (N := N) X) (up h m k j y) μ h : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Mat) - 1‖
        ≤ 12 * (Lr h * ‖X‖) := by
      have := (avgM_W2_lin (N := N) (h := h) (up h m k j y) μ X 0
        (by rw [norm_zero, add_zero]; exact hXL'.trans (by norm_num))).2
      rwa [norm_zero, add_zero, W2, moveC_zero] at this
    rw [Mcfg_LogM]
    refine (MovedPlaquette.norm_Ad_P_sub_le _ _ (h5.trans (by linarith))).trans ?_
    refine (mul_le_mul (mul_le_mul_of_nonneg_left h5 (by norm_num)) hCμ (norm_nonneg _)
      (by positivity)).trans_eq (by ring)
  set M := Mcfg h m k (fun _ ↦ True) logM j (UX (N := N) X) μ y
  set W := Ad M (C ν (y + unit _ μ)) - C ν y with hW
  have hWn : ‖W‖ ≤ 2 * c := by
    have h5 := norm_le_norm_add_norm_sub' W (C ν (y + unit _ μ) - C ν y)
    have h6 := norm_sub_le (C ν (y + unit _ μ)) (C ν y)
    rw [hW, sub_sub_sub_cancel_right] at h5
    have h7 : 48 * Lr h * ‖X‖ * c ≤ 1 * c := mul_le_mul_of_nonneg_right (by linarith) hc0
    linarith
  have h5 : ‖Ad (trans (UX (N := N) X) (up h m k j y) h p)⁻¹ W - W‖ ≤ 1024 * Lr h * ‖X‖ * c := by
    refine (norm_Ad_inv_trans_UX_sub_le _ p (by nlinarith) W).trans ?_
    have h6 : 1024 * h * ‖X‖ ≤ 512 * Lr h * ‖X‖ := mul_le_mul_of_nonneg_right (by linarith) hX0
    refine (mul_le_mul h6 hWn (norm_nonneg _) (by positivity)).trans_eq (by ring)
  -- the sum
  have e : Dfw a (UX X) μ S x - (if offP h p μ = h ∧ offP h p ν = h then L ^ 2 •
        Ad (trans (UX (N := N) X) (up h m k j y) h p)⁻¹
          (Dfw (L * a) (Mcfg h m k (fun _ ↦ True) logM j (UX X)) μ (C ν) y) else 0) =
      a⁻¹ • ((Ad (UX (N := N) X μ x) (S (x + unit _ μ)) - S (x + unit _ μ)) +
        (S (x + unit _ μ) - (if offP h p ν = h then L • C ν y' else 0)) -
        (S x - (if offP h p ν = h then L • C ν y else 0)) -
        (if offP h p μ = h ∧ offP h p ν = h then
          L • ((Ad (trans (UX (N := N) X) (up h m k j y) h p)⁻¹ W - W) +
            (Ad M (C ν (y + unit _ μ)) - C ν (y + unit _ μ))) else 0)) := by
    have hLa : L ^ 2 * (L * a)⁻¹ = a⁻¹ * L := by
      rw [_root_.mul_inv_rev, sq]
      field_simp
    simp only [Dfw]
    change a⁻¹ • _ - (if _ then L ^ 2 • Ad _ ((L * a)⁻¹ • W) else 0) = _
    by_cases hν : offP h p ν = h <;> by_cases hμ : offP h p μ = h
    · simp only [hν, hμ, hy', and_self, ite_true, Ad_smul, smul_smul, hLa]
      rw [hW]
      module
    · simp only [hν, hμ, hy', false_and, ite_true, ite_false]
      module
    · simp only [hν, hμ, and_false, ite_false]
      module
    · simp only [hν, hμ, and_false, ite_false]
      module
  rw [e, norm_smul]
  have h6 : ‖if offP h p μ = h ∧ offP h p ν = h then
          L • ((Ad (trans (UX (N := N) X) (up h m k j y) h p)⁻¹ W - W) +
            (Ad M (C ν (y + unit _ μ)) - C ν (y + unit _ μ))) else 0‖ ≤
      1072 * Lr h ^ 2 * ‖X‖ * c := by
    split_ifs
    · rw [norm_smul, hLn]
      have := mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add h5 h4)) (Lr_pos h).le
      linarith
    · rw [norm_zero]
      positivity
  have h7 := (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
    (add_le_add ((norm_add_le _ _).trans (add_le_add h3 h2')) h1')) h6)
  have hXc : 0 ≤ ‖X‖ * c := by positivity
  have h8 := mul_le_mul_of_nonneg_right hK1 hXc
  have h9 := mul_le_mul_of_nonneg_right hL2 hXc
  have h10 : 0 ≤ Lr h ^ 2 * (‖X‖ * c) := by positivity
  refine (mul_le_mul_of_nonneg_left (h7.trans (?_ : _ ≤ 4 * K * (‖X‖ * c)))
    (norm_nonneg _)).trans_eq (by rw [hK]; ring)
  linarith

/-- **The defect `𝒫 = D_X𝓛 - 𝓛₂D_{M(X)}` near the trivial field** is Lipschitz: it vanishes at
`X = 0`. -/
theorem norm_liftCurlDefect_UX_le (hj : j < k) (hX : ‖X‖ ≤ 1 / (64 * (256 * Lr h) ^ 2)) (a : ℂ)
    (C : Form1 N (nn h m k (j + 1))) {μ ν : Fin 4} (hμν : μ ≠ ν) (y : Site (nn h m k (j + 1)))
    (p : Pts h) :
    ‖liftCurlDefect h m k a j (UX X) C μ ν (ofs (up h m k j y) (offP h p))‖ ≤
      512 * (256 * Lr h) ^ 2 * Lr h * ‖X‖ * ‖a⁻¹‖ * ((‖C ν y‖ + ‖C ν (y + unit _ μ)‖) +
        (‖C μ y‖ + ‖C μ (y + unit _ ν)‖)) := by
  have h1 := norm_Dfw_stepLift_UX_sub_le hj hX a C hμν y p
  have h2 := norm_Dfw_stepLift_UX_sub_le hj hX a C hμν.symm y p
  rw [mul_add]
  refine le_trans (le_of_eq ?_) ((norm_sub_le _ _).trans (add_le_add h1 h2))
  congr 1
  simp only [liftCurlDefect, Pi.sub_apply, cornerLift_apply_ofs hj, D1, Ad_sub, smul_sub,
    and_comm (a := offP h p ν = h)]
  split_ifs <;> abel

end Trivial

/-! ### The curl of the lift of a slowly varying field -/

omit [NeZero N] in
/-- The two blocks of a bond at the second end of a bond in another direction lie in the box of
radius `3h + 1` about the first end. -/
theorem bm_up_of_bm_or_bp_add_unit (hj : j < k) (hn : 6 * h + 4 ≤ nn h m k j) {κ ρ : Fin 4}
    (hκρ : κ ≠ ρ) {y : Site (nn h m k (j + 1))} {z : Site (nn h m k j)}
    (hz : Bm (up h m k j (y + unit _ κ)) h z ∨ Bp (up h m k j (y + unit _ κ)) h ρ z) :
    Bm (up h m k j y) (3 * h + 1) z := by
  rw [← StraightExtension.ofs_rep (up h m k j (y + unit _ κ)) h z, ← SFCov.ofs_up_single h m k j hj,
    ofs_ofs]
  refine bm_ofs_of_two_mul_le (by omega) _ fun σ ↦ ?_
  rw [SFCov.ofs_up_single h m k j hj, Pi.add_apply]
  have h1 : (Pi.single κ ((2 * h + 1 : ℕ) : ℤ) : Fin 4 → ℤ) σ = if σ = κ then 2 * h + 1 else 0 := by
    simp [Pi.single_apply]
  rw [h1]
  rcases hz with hz | hz
  · have := hz σ
    split_ifs <;> push_cast <;> omega
  · have h2 := (hz σ).1
    have h3 := (hz σ).2
    by_cases hσ : σ = ρ
    · have := h3 hσ
      rw [ite_eq_right fun e ↦ hκρ (e.symm.trans hσ)]
      push_cast
      omega
    · have := h2 hσ
      split_ifs <;> push_cast <;> omega

omit [NeZero N] in
/-- The lift at the points of a block reads the field on the two blocks of the bond only. -/
theorem stepLift_congr_apply (hj : j < k) {V V' : Config N (nn h m k j)}
    {y : Site (nn h m k (j + 1))} {ν : Fin 4}
    (hVV : ∀ ρ z, BoxBond (up h m k j y) h ν ρ z → V ρ z = V' ρ z)
    (C : Form1 N (nn h m k (j + 1))) (p : Pts h) :
    stepLift h m k j V C ν (ofs (up h m k j y) (offP h p)) =
      stepLift h m k j V' C ν (ofs (up h m k j y) (offP h p)) := by
  have hn := four_mul_add_two_le_nn h m k j hj
  rw [stepLift_apply_ofs hj, stepLift_apply_ofs hj, faceMean_congr hn hVV,
    trans_local hn (fun ρ z hz hz' ↦ hVV ρ z ⟨.inl hz, .inl hz'⟩) p]

omit [NeZero N] in
/-- **The defect `𝒫` at the points of the block of `y` reads the field on the bonds of the box of
radius `3h + 1` about `Ly` only.** -/
theorem liftCurlDefect_congr_apply (hj : j < k) (hn : 6 * h + 4 ≤ nn h m k j)
    {V V' : Config N (nn h m k j)} {y : Site (nn h m k (j + 1))}
    (hVV : ∀ ρ z, Bm (up h m k j y) (3 * h + 1) z →
      Bm (up h m k j y) (3 * h + 1) (z + unit _ ρ) → V ρ z = V' ρ z)
    (a : ℂ) (C : Form1 N (nn h m k (j + 1))) {μ ν : Fin 4} (hμν : μ ≠ ν) (p : Pts h) :
    liftCurlDefect h m k a j V C μ ν (ofs (up h m k j y) (offP h p)) =
      liftCurlDefect h m k a j V' C μ ν (ofs (up h m k j y) (offP h p)) := by
  have hn' : 4 * h + 2 ≤ nn h m k j := by omega
  have hbox {κ : Fin 4} {z : Site (nn h m k j)}
      (hz : Bm (up h m k j y) h z ∨ Bp (up h m k j y) h κ z) := bm_of_bm_or_bp hn hz
  have h0 (κ : Fin 4) : ∀ ρ z, BoxBond (up h m k j y) h κ ρ z → V ρ z = V' ρ z :=
    fun ρ z hz ↦ hVV ρ z (hbox hz.1) (hbox hz.2)
  have h1 {κ κ' : Fin 4} (hκ : κ ≠ κ') : ∀ ρ z,
      BoxBond (up h m k j (y + unit _ κ)) h κ' ρ z → V ρ z = V' ρ z := fun ρ z hz ↦
    hVV ρ z (bm_up_of_bm_or_bp_add_unit hj hn hκ hz.1) (bm_up_of_bm_or_bp_add_unit hj hn hκ hz.2)
  have hx : Bm (up h m k j y) h (ofs (up h m k j y) (offP h p)) :=
    bm_ofs_of_two_mul_le (by omega) _ (offP_inM h p)
  have hD {κ κ' : Fin 4} (hκ : κ ≠ κ') :
      Dfw a V κ (stepLift h m k j V C κ') (ofs (up h m k j y) (offP h p)) =
        Dfw a V' κ (stepLift h m k j V' C κ') (ofs (up h m k j y) (offP h p)) := by
    obtain ⟨p', -, e⟩ := exists_ofs_up_offP_add_unit hj y p κ
    have hx' : Bm (up h m k j y) h (ofs (up h m k j y) (offP h p) + unit _ κ) ∨
        Bp (up h m k j y) h κ (ofs (up h m k j y) (offP h p) + unit _ κ) := by
      rw [e, bp_up_iff hj]
      split_ifs
      · exact .inr (bm_ofs_of_two_mul_le (by omega) _ (offP_inM h p'))
      · exact .inl (bm_ofs_of_two_mul_le (by omega) _ (offP_inM h p'))
    simp only [Dfw]
    rw [h0 κ κ _ ⟨.inl hx, hx'⟩, stepLift_congr_apply hj (h0 κ') C p, e,
      stepLift_congr_apply hj (y := if offP h p κ = h then y + unit _ κ else y) (V' := V') ?_ C p']
    split_ifs
    exacts [h1 hκ, h0 κ']
  have hM (κ : Fin 4) : Mcfg h m k (fun _ ↦ True) logM j V κ y =
      Mcfg h m k (fun _ ↦ True) logM j V' κ y := by
    rw [Mcfg_LogM, Mcfg_LogM]
    exact avgM_local hn' fun ρ z hz hz' ↦ h0 κ ρ z ⟨hz, hz'⟩
  simp only [liftCurlDefect, Pi.sub_apply, cornerLift_apply_ofs hj]
  rw [trans_local hn' (fun ρ z hz hz' ↦ h0 0 ρ z ⟨.inl hz, .inl hz'⟩) p]
  simp only [D1, hD hμν, hD hμν.symm]
  simp only [Dfw, hM]

/-- The adjoint action of a matrix near `1`, and of its inverse, is bounded. -/
theorem norm_Ad_le_four_mul {g : (Matrix (Fin N) (Fin N) ℂ)ˣ} (hg : ‖(g : Mat) - 1‖ ≤ 1 / 8)
    (Z : Mat) : ‖Ad g Z‖ ≤ 4 * ‖Z‖ ∧ ‖Ad g⁻¹ Z‖ ≤ 4 * ‖Z‖ := by
  have h1 : ‖((g⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Mat)‖ ≤ 2 :=
    (norm_inv_le_of_near_one (by norm_num) hg).trans (by norm_num)
  have h2 : ‖(g : Mat)‖ ≤ 2 := by
    have h3 := norm_le_norm_add_norm_sub' (g : Mat) 1
    have h4 : ‖(1 : Mat)‖ = 1 := norm_one
    linarith
  refine ⟨(GroupMean.norm_Ad_le _ _).trans ?_, (GroupMean.norm_Ad_le _ _).trans ?_⟩
  · have := mul_le_mul (mul_le_mul_of_nonneg_right h2 (norm_nonneg Z)) h1 (norm_nonneg _)
      (by positivity)
    linarith
  · rw [inv_inv]
    have := mul_le_mul (mul_le_mul_of_nonneg_right h1 (norm_nonneg Z)) h2 (norm_nonneg _)
      (by positivity)
    linarith

variable (h) in
/-- **`‖D_X𝓛 - 𝓛₂D_{M(X)}‖ ≤ C(δ² + η)/a`** (Core, the proof of `lem:cut-source-size`:
`Crt/R²`, with the spacing `a ∼ t`, `δ = Crt/R` and `η = Cr(t/R)²`), for a complex field `V` which
is `e^{iA}` on the box of radius `3h + 1` about `Ly`, with a form `A` within `η` of its values at
`Ly`, which are at most `δ`.  At a plaquette at a point of the block of `y` the defect is bounded
by the values of the form at the four bonds of the plaquette of `T^{(j+1)}` at `y`.  The constant
depends on `h` only, `L = 2h + 1`. -/
theorem exists_norm_liftCurlDefect_le_of_isNearConstantOn :
    ∃ K > 0, ∀ {N m k j : ℕ} [NeZero N], j < k → 6 * h + 4 ≤ nn h m k j →
      ∀ {V : Config N (nn h m k j)} {A : Form1 N (nn h m k j)} {y : Site (nn h m k (j + 1))}
        {δ η : ℝ}, IsNearConstantOn (up h m k j y) (3 * h + 1) A δ η → 0 ≤ η →
      K * (δ ^ 2 + η) ≤ 1 →
      (∀ ρ z, Bm (up h m k j y) (3 * h + 1) z → Bm (up h m k j y) (3 * h + 1) (z + unit _ ρ) →
        V ρ z = UX A ρ z) →
      ∀ (a : ℂ) (C : Form1 N (nn h m k (j + 1))) (μ ν : Fin 4) (p : Pts h),
        ‖liftCurlDefect h m k a j V C μ ν (ofs (up h m k j y) (offP h p))‖ ≤
          K * (δ ^ 2 + η) * ‖a⁻¹‖ * ((‖C ν y‖ + ‖C ν (y + unit _ μ)‖) +
            (‖C μ y‖ + ‖C μ (y + unit _ ν)‖)) := by
  have hL := Lr_pos h
  have hK := linearGaugeConst_pos (3 * h + 1)
  have hL1 : (1 : ℝ) ≤ Lr h := by exact_mod_cast (by omega : 1 ≤ 2 * h + 1)
  refine ⟨8192 * (256 * Lr h) ^ 2 * Lr h * linearGaugeConst (3 * h + 1), by positivity,
    fun {N m k j _} hj hn {V A y δ η} hA hη hs hV a C μ ν p ↦ ?_⟩
  set K := linearGaugeConst (3 * h + 1)
  have hq : 0 ≤ K * (δ ^ 2 + η) := by positivity
  by_cases hμν : μ = ν
  · subst hμν
    have h1 : liftCurlDefect h m k a j V C μ μ (ofs (up h m k j y) (offP h p)) = 0 := by
      have h0 : Ad (trans V (up h m k j y) h p)⁻¹ 0 = 0 := map_zero (AdL _)
      simp [liftCurlDefect, cornerLift_apply_ofs hj, D1, h0]
    rw [h1, norm_zero]
    positivity
  have hs1 : K * (δ ^ 2 + η) ≤ 1 / (64 * (256 * Lr h) ^ 2) := by
    rw [le_div_iff₀ (by positivity)]
    refine le_trans ?_ hs
    have h1 : 64 * (256 * Lr h) ^ 2 ≤ 8192 * (256 * Lr h) ^ 2 * Lr h := by
      nlinarith [mul_nonneg (sub_nonneg.2 hL1) (sq_nonneg (256 * Lr h)), sq_nonneg (256 * Lr h)]
    linarith [mul_le_mul_of_nonneg_right h1 hq]
  obtain ⟨u, X, hX, -, hu, hVu, hcov⟩ := hA.exists_gauge (h := h) (by omega) (by omega) (by omega)
    hη (hs1.trans (div_le_one_of_le₀ (by nlinarith) (by positivity))) hV
  -- the covariance
  have hbox {κ : Fin 4} {z : Site (nn h m k j)}
      (hz : Bm (up h m k j y) h z ∨ Bp (up h m k j y) h κ z) := bm_of_bm_or_bp hn hz
  have hself (y' : Site (nn h m k (j + 1))) : Bm (up h m k j y') h (up h m k j y') :=
    bm_self (by omega) _
  have hnext {κ : Fin 4} {z : Site (nn h m k j)} (hz : Bm (up h m k j (y + unit _ κ)) h z) :
      Bm (up h m k j y) (3 * h + 1) z := hbox (.inr ((bp_up_iff hj).2 hz))
  have e := liftCurlDefect_gauge_apply hj (μ := μ) (ν := ν)
    (hcov _ fun z hz ↦ hbox (κ := 0) (.inl hz)) (hcov _ fun z ↦ hnext) (hcov _ fun z ↦ hnext) a C p
  rw [liftCurlDefect_congr_apply hj hn hVu a _ hμν p] at e
  set x := ofs (up h m k j y) (offP h p)
  have hx : Bm (up h m k j y) (3 * h + 1) x :=
    hbox (κ := 0) (.inl (bm_ofs_of_two_mul_le (by omega) _ (offP_inM h p)))
  have e' : liftCurlDefect h m k a j V C μ ν x =
      Ad (u x)⁻¹ (liftCurlDefect h m k a j (UX X) (AdF1 (u ∘ up h m k j) C) μ ν x) := by
    rw [e, ← Ad_mul, inv_mul_cancel, Ad_one]
  have h1 := norm_liftCurlDefect_UX_le hj (hX.trans hs1) a (AdF1 (u ∘ up h m k j) C) hμν y p
  have hy := hbox (κ := 0) (.inl (hself y))
  have h2 (κ : Fin 4) := (norm_Ad_le_four_mul (hu _ hy) (C κ y)).1
  have h3 (κ κ' : Fin 4) := (norm_Ad_le_four_mul (hu _ (hnext (hself (y + unit _ κ))))
    (C κ' (y + unit _ κ))).1
  set c := (‖C ν y‖ + ‖C ν (y + unit _ μ)‖) + (‖C μ y‖ + ‖C μ (y + unit _ ν)‖) with hc
  have h4 : (‖AdF1 (u ∘ up h m k j) C ν y‖ + ‖AdF1 (u ∘ up h m k j) C ν (y + unit _ μ)‖) +
      (‖AdF1 (u ∘ up h m k j) C μ y‖ + ‖AdF1 (u ∘ up h m k j) C μ (y + unit _ ν)‖) ≤ 4 * c := by
    have a1 := h2 ν
    have a2 := h2 μ
    have a3 := h3 μ ν
    have a4 := h3 ν μ
    simp only [AdF1, Function.comp_apply]
    linarith
  rw [e']
  refine (norm_Ad_le_four_mul (hu _ hx) _).2.trans ?_
  refine (mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hX (by positivity)) (norm_nonneg _)) h4 (by positivity)
    (by positivity))) (by norm_num)).trans_eq (by ring)

end MultiscaleAverages

end CoreLean
