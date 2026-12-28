module

public import CoreLean.WilsonLoop.Core.ThirdPairForm
public import CoreLean.WilsonLoop.Core.TwoMoves

/-!
# The forms of the third pair inside the hole

Core (`Continuum Limit Drafts/BALABAN_CORE.tex`), `prop:third-pair`(v), (vi), near one site.  Inside
the hole the third configuration is given by two moves and gauge transformations over the
configuration `U_{h,1/2}` of the fields of the term (`eq:third-inside`),
`c₁ = (e^{ia₀ℋ'}c₁ʳ)^{w'}` and `c₁ʳ = (e^{ia₀ℋ''}U_{h,1/2})^{w''}`.  So `R = e^{ia₀A''}U_R` with
`A'' = Ad_{w̃}^{-1}𝔗`, `e^{ia₀𝔗} = e^{ia₀Ad_{w''}^{-1}ℋ'}e^{ia₀ℋ''}`, and `J(R) - J(U_R)` is the sum
of the second differences and the remainders of the two moves.

## Main definitions

* `twiceMovedForm`: the field `𝔗` of two moves with a gauge transformation between them.
* `ThirdPairData.insideForm`: `Ad_{w̃}^{-1}𝔗`.

## Main statements

* `isUnitBoundAt_twiceMovedForm`: the bounds of `𝔗`.
* `expMul_gauge_eq_twiceMovedForm`: `(e^{ia₀ℋ'}(e^{ia₀ℋ''}V)^w)^{w⁻¹} = e^{ia₀𝔗}V`.
* `pow_mul_norm_current_twice_moved_sub_le`: the currents of `(e^{ia₀ℋ'}(e^{ia₀ℋ''}V)^w)^{(uw)⁻¹}`
  and of `V^{u⁻¹}`.
* `ThirdPairData.config_eq_gauge`, `ThirdPairData.config_eq_expMul_insideForm`: `R` at a bond of the
  hole or next to it.

## References

* Core, `prop:third-pair`(v), (vi), `eq:third-inside`, `eq:current-expansion`,
  `eq:current-remainder`, `lem:product`.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks LatticeKappa Transports

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

variable {G : GaugeGroup N} {S : Scales} {j r : ℕ} {β q : ℝ} {x : Site S.size}

/-! ### Two moves with a gauge transformation between them -/

/-- **The field `𝔗` of two moves** (Core, the proof of `prop:third-pair`(v)),
`e^{ia₀𝔗} = e^{ia₀Ad_w^{-1}B}e^{ia₀A}`, for the configuration `e^{ia₀B}(e^{ia₀A}V)^w`. -/
def twiceMovedForm (S : Scales) (w : Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ)
    (B A : Form1 N S.size) : Form1 N S.size :=
  movedForm (S.spacing 0) (AdF1 (fun z ↦ (w z)⁻¹) B) A

variable {V U : Config N S.size} {w : Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
  {A B : Form1 N S.size}

/-- `U^{ww⁻¹} = U`. -/
private theorem gauge_gauge_inv (U : Config N S.size)
    (w : Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ) :
    (U.gauge w).gauge (fun z ↦ (w z)⁻¹) = U := by
  rw [RetainedSmallField.gauge_gauge]
  funext μ x
  simp [Config.gauge]

/-- **`(e^{ia₀B}(e^{ia₀A}V)^w)^{w⁻¹} = e^{ia₀𝔗}V`** at a bond where the two fields are small (Core,
the proof of `prop:third-pair`(v)), for `w` with values in `G`. -/
theorem expMul_gauge_eq_twiceMovedForm (hw : ∀ z, w z ∈ G.carrier) {μ : Fin 4}
    (hB : S.spacing 0 * ‖B μ x‖ < 1 / 4) (hA : S.spacing 0 * ‖A μ x‖ < 1 / 4) :
    (expMul (S.spacing 0 : ℂ) B ((expMul (S.spacing 0 : ℂ) A V).gauge w)).gauge
        (fun z ↦ (w z)⁻¹) μ x =
      expMul (S.spacing 0 : ℂ) (twiceMovedForm S w B A) V μ x := by
  rw [← DirectAction.expMul_gauge', gauge_gauge_inv, expMul, expMul, expMul, twiceMovedForm,
    expU_movedForm (by rwa [AdF1, G.opNorm_Ad (inv_mem (hw x))]) hA, mul_assoc]

/-- **The bounds of `𝔗`** (Core, the proof of `prop:third-pair`(v)) in the unit `a_j` and with the
background field `V`, if those of `B` at `(e^{ia₀A}V)^w` and of `A` at `V` have the constant `q`. -/
theorem isUnitBoundAt_twiceMovedForm [NeZero N] (hV : IsGField G V)
    (hw : ∀ z, w z ∈ G.carrier) (hAg : ∀ μ z, A μ z ∈ G.lie) (hr : r ≤ S.L ^ j) (hβ₁ : β ≤ 1)
    (hB : IsUnitBoundAt S ((expMul (S.spacing 0 : ℂ) A V).gauge w) B j r β x q q)
    (hA : IsUnitBoundAt S V A j r β x q q) (hq : q ≤ 1 / 1536) :
    IsUnitBoundAt S V (twiceMovedForm S w B A) j r β x (125 * q) (125 * q) := by
  have hq₀ := hA.nonneg
  have hw' (z) : (w z)⁻¹ ∈ G.carrier := inv_mem (hw z)
  have hM : IsGField G (expMul (S.spacing 0 : ℂ) A V) := fun μ z ↦
    expMul_apply_mem_carrier _ (hAg μ z) (hV μ z)
  -- `Ad_w^{-1}B` at `e^{ia₀A}V`, and then at `V`
  have h₁ : IsUnitBoundAt S (expMul (S.spacing 0 : ℂ) A V) (AdF1 (fun z ↦ (w z)⁻¹) B) j r β x
      q q := by
    have := (IsUnitBoundAt.gauge_iff hw').2 hB
    rwa [gauge_gauge_inv] at this
  have h₂ := h₁.expMul (A := -A) (τ := 2 * q) hM hr hβ₁ (by linarith) fun p hp ↦
    unitNorm_neg.trans_le ((hA.expMul hV hr hβ₁ (by linarith) hA.unitNorm_le).unitNorm_le p hp)
  have e : expMul (S.spacing 0 : ℂ) (-A) (expMul (S.spacing 0 : ℂ) A V) = V := by
    funext μ z
    rw [expMul, expMul, Pi.neg_apply, Pi.neg_apply, smul_neg, RetainedSmallField.expU_neg,
      inv_mul_cancel_left]
  rw [e] at h₂
  exact (h₂.movedForm hV hr hβ₁ hA (by linarith)).mono (by linarith) (by linarith)

/-- `𝔗` has its values in `𝔤^c`. -/
theorem twiceMovedForm_mem_lieC (hG : G.LieInput) (hw : ∀ z, w z ∈ G.carrier) {μ : Fin 4}
    (hB : B μ x ∈ G.lieC) (hA : A μ x ∈ G.lieC) (hB' : S.spacing 0 * ‖B μ x‖ < 1 / 4)
    (hA' : S.spacing 0 * ‖A μ x‖ < 1 / 4) : twiceMovedForm S w B A μ x ∈ G.lieC := by
  have hn (Z : Mat) : ‖(S.spacing 0 : ℂ) • Z‖ = S.spacing 0 * ‖Z‖ := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (S.spacing_pos 0).le]
  have smul (c : ℂ) {Z : Mat} (hZ : Z ∈ G.lieC) : c • Z ∈ G.lieC :=
    (G.lieCSubmodule hG).smul_mem c hZ
  have hAd : AdF1 (fun z ↦ (w z)⁻¹) B μ x ∈ G.lieC :=
    GaugeGroup.Ad_mem_lieC_of_mem_lieCStabilizer
      (GaugeGroup.carrier_le_lieCStabilizer (inv_mem (hw x))) hB
  rw [twiceMovedForm, movedForm_apply]
  refine smul _ (psi_mem_lieC hG (smul _ hAd) (smul _ hA) ?_ (by rwa [hn]))
  rwa [hn, AdF1, G.opNorm_Ad (inv_mem (hw x))]

/-! ### The currents of two moves -/

/-- **The remainder of the current of a move of a gauge field** (Core, `eq:current-remainder`), in a
unit `a`: `a³‖𝐅(U, c)(x)‖ ≤ 512N m`, for `N(c; ·) ≤ m` at the sites `x` and `x - e_ν` and
plaquettes of `U` there of at most `t (a₀/a)²`, if `t` and `m` are small. -/
theorem pow_mul_norm_currentRemainder_le [NeZero N] (hG : G.LieInput)
    (hGc : G.carrier ≤ G.complexified) (hU : IsGField G U) {c : Form1 N S.size} {a t m : ℝ}
    (ha : S.spacing 0 ≤ a) {D : Finset (Site S.size)} {μ : Fin 4}
    (hc : ∀ b ∈ bondsIn D, c b.1 b.2 ∈ G.lieC) (hb : (μ, x) ∈ innerBondsIn D)
    (hcm : ∀ ν, ν ≠ μ → ∀ y ∈ ({x, x - unit _ ν} : Finset (Site S.size)), unitNorm U c a y ≤ m)
    (hP : ∀ ν, ν ≠ μ → ∀ y ∈ ({x, x - unit _ ν} : Finset (Site S.size)),
      hs (((plaq U ν μ y : GLN) : Mat) - 1) ≤ t * (S.spacing 0 / a) ^ 2)
    (ht : t ≤ 1 / (512 * √N)) (hm : m ≤ 1 / (48 * √N)) :
    a ^ 3 * ‖currentRemainder (S.spacing 0 : ℂ) hG U c μ x‖ ≤ 512 * N * m := by
  have hN : 0 < √(N : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N))
  have ht' : √N * t ≤ 1 / 512 := by
    calc √N * t ≤ √N * (1 / (512 * √N)) := by gcongr
      _ = 1 / 512 := by field_simp
  have key := pow_mul_norm_currentRemainder_expMul_le (A := 0) (τ := 0) (c := c) hG hGc hU ha
    (fun _ _ ↦ (G.lieCSubmodule hG).zero_mem) hc hb
    (fun _ _ _ _ ↦ by simp [unitNorm, gradU, Dfw, Ad])
    hcm hP ht' (by norm_num) (by
      rw [mul_zero, add_zero]
      exact ht.trans (one_div_le_one_div_of_le (by positivity) (by gcongr; norm_num))) hm
  rwa [expMul_zero_left] at key

/-- **The current of two moves with a gauge transformation between them** (Core, the proof of
`prop:third-pair`(vi)): `J((e^{ia₀B}U)^{w⁻¹}) - J(V)`, `U = (e^{ia₀A}V)^w`, is
`D^*_V D_V A + 𝐅(V, A) + Ad_w^{-1}(D^*_U D_U B + 𝐅(U, B))`. -/
theorem current_twice_moved_sub (hG : G.LieInput) (hw : ∀ z, w z ∈ G.carrier) (μ : Fin 4)
    (x : Site S.size) :
    current (S.spacing 0 : ℂ) hG ((expMul (S.spacing 0 : ℂ) B
        ((expMul (S.spacing 0 : ℂ) A V).gauge w)).gauge fun z ↦ (w z)⁻¹) μ x -
      current (S.spacing 0 : ℂ) hG V μ x =
    Ds2 (S.spacing 0 : ℂ) V (D1 (S.spacing 0 : ℂ) V A) μ x +
        currentRemainder (S.spacing 0 : ℂ) hG V A μ x +
      Ad (w x)⁻¹ (Ds2 (S.spacing 0 : ℂ) ((expMul (S.spacing 0 : ℂ) A V).gauge w)
          (D1 (S.spacing 0 : ℂ) ((expMul (S.spacing 0 : ℂ) A V).gauge w) B) μ x +
        currentRemainder (S.spacing 0 : ℂ) hG ((expMul (S.spacing 0 : ℂ) A V).gauge w) B μ x) := by
  rw [dStarD_add_currentRemainder, dStarD_add_currentRemainder, Ad_sub,
    current_gauge_of_mem_carrier _ hG _ fun z ↦ inv_mem (hw z),
    current_gauge_of_mem_carrier _ hG (expMul (S.spacing 0 : ℂ) A V) hw, AdF1, AdF1, ← Ad_mul,
    inv_mul_cancel, Ad_one]
  abel

/-- **The change of the current under two moves** (Core, the proof of `prop:third-pair`(vi)), in a
unit `a`, at an inner bond of `D`: if `a³‖D^*D A‖` at `V` and `a³‖D^*D B‖` at `U = (e^{ia₀A}V)^w`
are at most `q` there, if `N(A; ·) ≤ q` at `V` and `N(B; ·) ≤ q` at `U` at the sites of the star,
and if the plaquettes of `V` of the star are at most `t (a₀/a)²`, the change is at most
`(2 + 1024N) q a⁻³`. -/
theorem pow_mul_norm_current_twice_moved_sub_le [NeZero N] (hG : G.LieInput)
    (hGc : G.carrier ≤ G.complexified) (hV : IsGField G V) (hw : ∀ z, w z ∈ G.carrier)
    (hAg : ∀ μ z, A μ z ∈ G.lie) {a t : ℝ} (ha : S.spacing 0 ≤ a) {D : Finset (Site S.size)}
    {μ : Fin 4} (hBc : ∀ b ∈ bondsIn D, B b.1 b.2 ∈ G.lieC) (hb : (μ, x) ∈ innerBondsIn D)
    (hAm : ∀ ν, ν ≠ μ → ∀ y ∈ ({x, x - unit _ ν} : Finset (Site S.size)), unitNorm V A a y ≤ q)
    (hBm : ∀ ν, ν ≠ μ → ∀ y ∈ ({x, x - unit _ ν} : Finset (Site S.size)),
      unitNorm ((expMul (S.spacing 0 : ℂ) A V).gauge w) B a y ≤ q)
    (hP : ∀ ν, ν ≠ μ → ∀ y ∈ ({x, x - unit _ ν} : Finset (Site S.size)),
      hs (((plaq V ν μ y : GLN) : Mat) - 1) ≤ t * (S.spacing 0 / a) ^ 2)
    (hA₂ : a ^ 3 * ‖Ds2 (S.spacing 0 : ℂ) V (D1 (S.spacing 0 : ℂ) V A) μ x‖ ≤ q)
    (hB₂ : a ^ 3 * ‖Ds2 (S.spacing 0 : ℂ) ((expMul (S.spacing 0 : ℂ) A V).gauge w)
      (D1 (S.spacing 0 : ℂ) ((expMul (S.spacing 0 : ℂ) A V).gauge w) B) μ x‖ ≤ q)
    (ht₀ : 0 ≤ t) (ht : t ≤ 1 / (1024 * √N)) (hq : q ≤ 1 / (10240 * √N)) :
    a ^ 3 * ‖current (S.spacing 0 : ℂ) hG ((expMul (S.spacing 0 : ℂ) B
        ((expMul (S.spacing 0 : ℂ) A V).gauge w)).gauge fun z ↦ (w z)⁻¹) μ x -
      current (S.spacing 0 : ℂ) hG V μ x‖ ≤ (2 + 1024 * N) * q := by
  have hN : 1 ≤ √(N : ℝ) := by
    rw [Real.one_le_sqrt]; exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne N)
  have hU : IsGField G ((expMul (S.spacing 0 : ℂ) A V).gauge w) :=
    Config.gauge_mem (fun μ z ↦ expMul_apply_mem_carrier _ (hAg μ z) (hV μ z)) hw
  have ha' := (S.spacing_pos 0).trans_le ha
  have e₁ : 1 / (1024 * √(N : ℝ)) + 10 * (1 / (10240 * √N)) = 1 / (512 * √N) := by
    field_simp; norm_num
  have h48 : 1 / (10240 * √(N : ℝ)) ≤ 1 / (48 * √N) :=
    one_div_le_one_div_of_le (by positivity) (by gcongr; norm_num)
  have h512 : 1 / (10240 * √(N : ℝ)) ≤ 1 / 512 :=
    one_div_le_one_div_of_le (by positivity) (by nlinarith)
  have htN : √N * t ≤ 1 / 512 := by
    calc √N * t ≤ √N * (1 / (1024 * √N)) := by gcongr
      _ ≤ 1 / 512 := by rw [mul_one_div, div_mul_cancel_right₀ (by positivity)]; norm_num
  have hq₀ : 0 ≤ q := (by positivity : (0 : ℝ) ≤ _).trans hA₂
  have r₁ := pow_mul_norm_currentRemainder_le (t := t) hG hGc hV ha
    (fun b _ ↦ GaugeGroup.lie_subset_lieC (hAg b.1 b.2)) hb hAm hP
    (by have : 0 ≤ 10 * (1 / (10240 * √(N : ℝ))) := by positivity
        linarith) (hq.trans h48)
  have r₂ := pow_mul_norm_currentRemainder_le (t := t + 10 * q) hG hGc hU ha hBc hb hBm
    (fun ν hν y hy ↦ by
      rw [hs_plaq_gauge_sub_one (hw y)]
      exact hs_plaq_expMul_sub_one_le hV ha ht₀ htN (hq.trans h512) (hP ν hν y hy) (hAm ν hν y hy))
    (by linarith) (hq.trans h48)
  rw [current_twice_moved_sub hG hw]
  refine (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _)
    ((G.opNorm_Ad (inv_mem (hw x)) _).trans_le (norm_add_le _ _)))) (by positivity)).trans ?_
  linarith

/-! ### The pair `(R, U_R)` at a bond of the hole or next to it -/

namespace ThirdPairData

variable (D : ThirdPairData N S)

/-- **The form `Ad_{w̃}^{-1}𝔗`** (Core, `prop:third-pair`(v)), which is `A''` in the hole and next
to it, for the fields `B = ℋ'` and `A = ℋ''` of `eq:third-inside`. -/
def insideForm (B A : Form1 N S.size) : Form1 N S.size :=
  AdF1 (fun z ↦ (D.coreGauge z)⁻¹) (twiceMovedForm S D.realGauge B A)

variable {D}

/-- `w̃` has its values in `G`. -/
theorem coreGauge_mem (hw : ∀ z, D.surfaceGauge z ∈ G.carrier) (z : Site S.size) :
    D.coreGauge z ∈ G.carrier := by
  unfold coreGauge
  split_ifs
  exacts [one_mem _, hw z]

/-- **`R` over `U_{h,1/2}`** (Core, the proof of `prop:third-pair`(v)): `R` is the transform by
`(w''w̃)⁻¹` of `e^{ia₀ℋ'}(e^{ia₀ℋ''}U_{h,1/2})^{w''}` at the bonds with `t = (w'w''w̃)⁻¹` at the
ends and `c₁ = (e^{ia₀ℋ'}(e^{ia₀ℋ''}U_{h,1/2})^{w''})^{w'}` (`eq:third-inside`). -/
theorem config_eq_gauge {μ : Fin 4}
    (h₁ : D.gauge x = (D.innerGauge x * D.realGauge x * D.coreGauge x)⁻¹)
    (h₂ : D.gauge (x + unit _ μ) = (D.innerGauge (x + unit _ μ) * D.realGauge (x + unit _ μ) *
      D.coreGauge (x + unit _ μ))⁻¹)
    (hc : D.third μ x = ((expMul (S.spacing 0 : ℂ) B ((expMul (S.spacing 0 : ℂ) A
      D.half).gauge D.realGauge)).gauge D.innerGauge) μ x) :
    D.config μ x = (((expMul (S.spacing 0 : ℂ) B ((expMul (S.spacing 0 : ℂ) A
      D.half).gauge D.realGauge)).gauge fun z ↦ (D.realGauge z)⁻¹).gauge
        fun z ↦ (D.coreGauge z)⁻¹) μ x := by
  rw [config, Config.gauge, hc, h₁, h₂]
  simp only [Config.gauge]
  group

/-- **`R = e^{ia₀A''}U_R` with `A'' = Ad_{w̃}^{-1}𝔗`** (Core, `prop:third-pair`(v)), at a bond as in
`config_eq_gauge` where `U_R = U_{h,1/2}^{w̃⁻¹}` and the two fields are small. -/
theorem config_eq_expMul_insideForm (hw : ∀ z, D.realGauge z ∈ G.carrier) {μ : Fin 4}
    (hR : D.config μ x = (((expMul (S.spacing 0 : ℂ) B ((expMul (S.spacing 0 : ℂ) A
      D.half).gauge D.realGauge)).gauge fun z ↦ (D.realGauge z)⁻¹).gauge
        fun z ↦ (D.coreGauge z)⁻¹) μ x)
    (hU : D.gaugeField μ x = D.half.gauge (fun z ↦ (D.coreGauge z)⁻¹) μ x)
    (hB : S.spacing 0 * ‖B μ x‖ < 1 / 4) (hA : S.spacing 0 * ‖A μ x‖ < 1 / 4) :
    D.config μ x = expU ((Complex.I * (S.spacing 0 : ℂ)) • D.insideForm B A μ x) *
      D.gaugeField μ x := by
  have e := congrFun₂ (DirectAction.expMul_gauge' (S.spacing 0 : ℂ) D.half
    (twiceMovedForm S D.realGauge B A) fun z ↦ (D.coreGauge z)⁻¹).symm μ x
  rw [hR, Config.gauge, expMul_gauge_eq_twiceMovedForm hw hB hA, hU]
  exact e

end ThirdPairData

end CoreLean.WilsonLoop

end
