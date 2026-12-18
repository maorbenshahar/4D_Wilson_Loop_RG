import CoreLean.WilsonLoop.Core.CurrentLocality
import CoreLean.WilsonLoop.Core.PairSpace

/-!
# The moved pairs and the pairs with a free field

A step of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`) reads the older terms at pairs moved
by a field: the *moved pair* `(e^{ia₀𝐀}𝐔, 𝐉')` of a pair `(𝐔, 𝐉)` on the bonds of a domain `X`,
for a `1`-form `𝐀` and a `0`-form `ψ'` with values in `𝔤^c`, has the second entry
`𝐉' = 𝐉 + D^*_𝐔(D_𝐔𝐀) + D_𝐔ψ' + 𝐅(𝐔, 𝐀)` at the interior bonds (`eq:moved-pair`, with the
remainder `𝐅` of `eq:current-expansion`), and its field and function are bounded by the five
numbers of `eq:shift-domain` (`prop:space-stability`).  These are the pairs of the kind (iii) of
the sets of the constructions (`def:evaluation-pairs`(iii)); a pair of the kind (iv) has a free
field `𝐀` on its first entry and an arbitrary second entry of a given size in divergence form
(`def:evaluation-pairs`(iv)).  At the trivial pair and `ψ' = 0` the moved pair is the pair of the
configuration `e^{ia₀𝐀}` with its current at the interior bonds; with `eq:current-covariance` the
pairs of the minimisers of the kind (i), `U(B) = (e^{ia₀ℋ(𝔟_B)}U₀)^{w_B}`, are gauge transforms of
moved pairs (the proofs of Core `prop:polarisation`(i) and of `prop:near-derivatives`;
`Core/MinimiserPairs.lean`).

## Main definitions

* `CoreLean.WilsonLoop.PairOn.move a hG q 𝐀 ψ'`: the moved pair `(e^{ia𝐀}𝐔, 𝐉')` of
  `eq:moved-pair`, at the spacing `a`.
* `CoreLean.WilsonLoop.IsShiftOfSize S U X j β ρ 𝐀 ψ'`: the five numbers of `eq:shift-domain` of
  the field `𝐀` and the function `ψ'`, at the scale `j` on `X` with the transports of the gauge
  field `U`, are at most `ρ`.
* `CoreLean.WilsonLoop.PairOn.IsMovedPair`: a pair is a moved pair over another, at the scale `i`
  with the bound `ρ` (`def:evaluation-pairs`(iii), `ρ = ρ_{2,i}`).
* `CoreLean.WilsonLoop.PairOn.IsFreeFieldPair`: a pair has a free field over another, at the
  scale `i`, with the bound `ρ` of the field and the size `γ` of its second entry
  (`def:evaluation-pairs`(iv), `ρ = ρ_{2,i}`, `γ = ρ_{0,i}/C_J`).

## Main statements

* `CoreLean.WilsonLoop.PairOn.move_J_eq_current`: the second entry of the moved pair is
  `𝐉 + (J(e^{ia𝐀}𝐔) - J(𝐔)) + D_𝐔ψ'`, by `eq:current-expansion`.
* `CoreLean.WilsonLoop.PairOn.move_zero`: the move by `𝐀 = 0`, `ψ' = 0` is the identity.
* `CoreLean.WilsonLoop.PairOn.move_ofCurrent_J`: for `𝐉 = J(𝐔)` and `ψ' = 0` the second entry of
  the moved pair is the current `J(e^{ia𝐀}𝐔)` at the interior bonds (the remark after
  `prop:far-terms`); `PairOn.trivial_move_J`: at the trivial pair it is `J(e^{ia𝐀})`.
* `CoreLean.WilsonLoop.PairOn.ofCurrent_gauge_expMul_U`, `PairOn.ofCurrent_gauge_expMul_J`: the
  pair of `(e^{ia𝐀}𝐔)^u`, for `u` with values in `G^c`, is the gauge transform by `u` of the moved
  pair of the pair of `𝐔` with `ψ' = 0`, at the interior bonds for the second entry.
* `CoreLean.WilsonLoop.PairOn.restrict_move_J`: the moved pair on a smaller set is the restriction
  of the moved pair, at the interior bonds of the smaller set.
* `CoreLean.WilsonLoop.PairOn.isMovedPair_self`, `PairOn.IsFreeFieldPair.mono`, …: the formations
  with the zero field, and monotonicity in the bounds.

## Implementation notes

* **The second entry at the bonds which are not interior.**  The Core defines `𝐉'` at the
  interior bonds of `X` only, and the conditions of the spaces read the second entry there only
  (`def:local-divergence-form`).  `PairOn.move` uses the formula `eq:moved-pair` at every bond of
  `X`, as upstream's `CoreLean.RetainedSmallField.movedPair` does; at a bond which is not interior
  it reads the configuration continued by `1` (`PairOn.toConfig`).
* **The function `ψ'` is free**, as in the Core: for `ψ' = R D^*_𝐔 𝐀` the moved pair is the pair
  with the formal current (`def:formal-current`), and for a field in the Landau gauge `ψ' = 0`.
* The bounds are those of `def:evaluation-pairs` with general numbers `ρ`, `γ`; the sets of the
  constructions take `ρ = ρ_{2,i}` and `γ = ρ_{0,i}/C_J` (`EvaluationRadii`).

## References

* Core `prop:space-stability`, `eq:shift-domain`, `eq:moved-pair`, `lem:current-expansion`,
  `def:formal-current`, `def:evaluation-pairs`(i), (iii), (iv), `def:local-divergence-form`,
  `eq:current-covariance`.
-/

open Finset Complex

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

variable {N n : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

namespace WilsonLoop

open LatticePaths

variable [NeZero n] {G : GaugeGroup N} {X Y : Finset (Site n)}

/-! ### The moved pair -/

namespace PairOn

variable (a : ℂ) (hG : G.LieInput)

/-- **The moved pair** `(e^{ia𝐀}𝐔, 𝐉')` of a pair `(𝐔, 𝐉)` on the bonds of `X` (Core
`eq:moved-pair`, `prop:space-stability`): `𝐉' = 𝐉 + D^*_𝐔(D_𝐔𝐀) + D_𝐔ψ' + 𝐅(𝐔, 𝐀)`, the
differences and the remainder `𝐅` (`currentRemainder`) formed with the configuration `𝐔` continued
by `1` (`PairOn.toConfig`), at the spacing `a`.  The Core asks the formula at the interior bonds
only; it is used at every bond of `X` here (see the module docstring). -/
def move (q : PairOn N X) (A : Form1 N n) (ψ : Form0 N n) : PairOn N X where
  U b := expU ((I * a) • A b.1.1 b.1.2) * q.U b
  J b := q.J b + (Ds2 a q.toConfig (D1 a q.toConfig A) + D0 a q.toConfig ψ +
    currentRemainder a hG q.toConfig A) b.1.1 b.1.2

variable {a hG} (q : PairOn N X) (A : Form1 N n) (ψ : Form0 N n)

@[simp]
theorem move_U (b : bondsIn X) : (q.move a hG A ψ).U b = expU ((I * a) • A b.1.1 b.1.2) * q.U b :=
  rfl

theorem move_J (b : bondsIn X) :
    (q.move a hG A ψ).J b = q.J b + (Ds2 a q.toConfig (D1 a q.toConfig A) + D0 a q.toConfig ψ +
      currentRemainder a hG q.toConfig A) b.1.1 b.1.2 :=
  rfl

/-- **The second entry of the moved pair is the second entry changed by the change of the
current** (Core `eq:moved-pair` with `eq:current-expansion`):
`𝐉' = 𝐉 + (J(e^{ia𝐀}𝐔) - J(𝐔)) + D_𝐔ψ'`. -/
theorem move_J_eq_current (b : bondsIn X) :
    (q.move a hG A ψ).J b = q.J b + (current a hG (expMul a A q.toConfig) b.1.1 b.1.2 -
      current a hG q.toConfig b.1.1 b.1.2) + D0 a q.toConfig ψ b.1.1 b.1.2 := by
  rw [move_J, ← dStarD_add_currentRemainder]
  simp only [Pi.add_apply]
  abel

/-- **The configuration of the moved pair is the moved configuration** on the bonds of `X`. -/
theorem toConfig_move : EqOnBondsIn X (q.move a hG A ψ).toConfig (expMul a A q.toConfig) :=
  fun b hb ↦ by
    rw [toConfig_of_mem _ hb, move_U, CoreLean.expMul, toConfig_of_mem _ hb]

/-- **The move by the zero field and the zero function is the identity.** -/
@[simp]
theorem move_zero : q.move a hG 0 0 = q := by
  ext b : 2
  · simp
  · simp [move_J, D0, Dfw, Ad, Ds2, D1, Dbw]

/-- **The moved pair of the pair of a configuration with its current** (Core, the remark after
`prop:far-terms`: "for `ψ' = 0` and `𝐉 = J(𝐔)` it is the current of `e^{ia₀𝐀}𝐔` at the interior
bonds of `X`, by `eq:current-expansion`"): at an interior bond of `X` the second entry of the moved
pair of `(𝐔|_X, J(𝐔)|_X)` by `𝐀` with `ψ' = 0` is `J(e^{ia𝐀}𝐔)`. -/
theorem move_ofCurrent_J (U : Config N n) (b : bondsIn X) (hb : b.1 ∈ innerBondsIn X) :
    ((ofCurrent a hG X U).move a hG A 0).J b = current a hG (expMul a A U) b.1.1 b.1.2 := by
  have hU : EqOnBondsIn X (ofCurrent a hG X U).toConfig U := toConfig_ofConfig U _
  rw [move_J_eq_current, current_congr_of_eqOnBondsIn a hG (hU.expMul a A) hb,
    current_congr_of_eqOnBondsIn a hG hU hb]
  simp [ofCurrent, ofConfig, D0, Dfw, Ad]

/-- **The moved pair of the pair of a configuration**: its first entry is the moved configuration
on the bonds of `X`. -/
theorem move_ofCurrent_U (U : Config N n) (b : bondsIn X) :
    ((ofCurrent a hG X U).move a hG A 0).U b = (ofCurrent a hG X (expMul a A U)).U b :=
  rfl

/-- **The moved pairs over the trivial pair** (Core, the proofs of `prop:polarisation`(i) and of
`prop:near-derivatives`(v): "the moved pair over the trivial pair is `(e^{ia₀𝐀}, J(e^{ia₀𝐀}))`"):
at an interior bond of `X` the second entry of the move of the trivial pair by `𝐀` with `ψ' = 0`
is the current of `e^{ia𝐀}`, since `J(1) = 0`.  The minimisers of the kind (i) of
`def:evaluation-pairs` over the trivial gauge field, `U(B) = e^{ia₀ℋ(B)}`, are such pairs. -/
theorem trivial_move_J (b : bondsIn X) (hb : b.1 ∈ innerBondsIn X) :
    ((trivial : PairOn N X).move a hG A 0).J b = current a hG (expMul a A 1) b.1.1 b.1.2 := by
  rw [← ofCurrent_one a hG, move_ofCurrent_J A 1 b hb]

/-- **The pair of a gauge transform of a moved configuration**, first entry: the pair of
`(e^{ia𝐀}𝐔)^u` on `X` has the first entry of the gauge transform by `u` of the moved pair of
`(𝐔|_X, J(𝐔)|_X)` by `𝐀` with `ψ' = 0`. -/
theorem ofCurrent_gauge_expMul_U (U : Config N n) (u : Site n → GLN) (b : bondsIn X) :
    (ofCurrent a hG X ((expMul a A U).gauge u)).U b =
      (((ofCurrent a hG X U).move a hG A 0).gauge u).U b :=
  rfl

/-- **The pair of a gauge transform of a moved configuration**, second entry (Core
`thm:background-field`(iii), `eq:moved-minimiser`, with `eq:current-covariance`): for a complex
gauge transformation `u` with values in `G^c`, at an interior bond of `X` the second entry of the
pair of `(e^{ia𝐀}𝐔)^u` is that of the gauge transform by `u` of the moved pair of
`(𝐔|_X, J(𝐔)|_X)` by `𝐀` with `ψ' = 0`.  The minimisers `U(B) = (e^{ia₀ℋ(𝔟_B)}U₀)^{w_B}` of
the kind (i) of `def:evaluation-pairs`, at complex `B`, are such pairs. -/
theorem ofCurrent_gauge_expMul_J (U : Config N n) {u : Site n → GLN}
    (hu : ∀ x, u x ∈ G.complexified) (b : bondsIn X) (hb : b.1 ∈ innerBondsIn X) :
    (ofCurrent a hG X ((expMul a A U).gauge u)).J b =
      (((ofCurrent a hG X U).move a hG A 0).gauge u).J b := by
  rw [ofCurrent_gauge a hG _ hu, gauge_J, gauge_J, move_ofCurrent_J A U b hb]
  rfl

/-- **The moved pair on a smaller set** (Core: "on a domain `X` the three changes are formed at the
interior bonds from the configuration and the field on the bonds of `X`"): at an interior bond of
`Y ⊆ X` the second entry of the restriction of the moved pair is that of the moved pair of the
restriction. -/
theorem restrict_move_J (h : Y ⊆ X) (b : bondsIn Y) (hb : b.1 ∈ innerBondsIn Y) :
    ((q.move a hG A ψ).restrict h).J b = ((q.restrict h).move a hG A ψ).J b := by
  have hU := toConfig_restrict h q
  obtain ⟨hx, hxμ⟩ := mem_bondsIn.1 b.2
  rw [restrict_J, move_J_eq_current, move_J_eq_current,
    current_congr_of_eqOnBondsIn a hG (hU.expMul a A) hb, current_congr_of_eqOnBondsIn a hG hU hb]
  simp only [D0, restrict_J, Dfw_congr a hU b.1.1 ψ hx hxμ]

/-- The first entry of the moved pair on a smaller set is the restriction of that of the moved
pair. -/
theorem restrict_move_U (h : Y ⊆ X) (b : bondsIn Y) :
    ((q.move a hG A ψ).restrict h).U b = ((q.restrict h).move a hG A ψ).U b :=
  rfl

end PairOn

/-! ### The numbers of `eq:shift-domain` -/

/-- **The five numbers of `eq:shift-domain` are at most `ρ`** (Core `prop:space-stability`), for a
field `𝐀` and a function `ψ'`, at the scale `j` on `X`, with the transports of the gauge field `U`:
`a_j ‖𝐀‖_∞`, `a_j² ‖∇_U 𝐀‖_∞`, `a_j² ‖∇_U 𝐀‖^{(j)}_{β,X}`, `a_j² ‖ψ'‖_∞`,
`a_j² ‖ψ'‖^{(j)}_{β,X}`.  The first differences `(∇_U 𝐀)_{μν}(x) = (D_{U,μ} 𝐀_ν)(x)` have the
cells of the plaquettes `p_{μν}(x)`, as the components of the forms `K` of
`def:local-divergence-form`. -/
structure IsShiftOfSize (S : Scales) (U : Config N S.size) (X : Finset (Site S.size)) (j : ℕ)
    (β ρ : ℝ) (A : Form1 N S.size) (ψ : Form0 N S.size) : Prop where
  /-- `a_j ‖𝐀‖_∞ ≤ ρ` on the bonds of `X`. -/
  A_le : ∀ b ∈ bondsIn X, S.spacing j * ‖A b.1 b.2‖ ≤ ρ
  /-- `a_j² ‖∇_U 𝐀‖_∞ ≤ ρ` on the plaquettes of `X`. -/
  grad_le : ∀ x μ ν, plaqCorners x μ ν ⊆ X →
    S.spacing j ^ 2 * ‖Dfw (S.spacing 0 : ℂ) U μ (A ν) x‖ ≤ ρ
  /-- `a_j² ‖∇_U 𝐀‖^{(j)}_{β,X} ≤ ρ`. -/
  grad_holder : HolderBoundOn U X X (S.L ^ j) (fun i : Fin 4 × Fin 4 ↦ plaqCell i.1 i.2)
    (fun i ↦ Dfw (S.spacing 0 : ℂ) U i.1 (A i.2)) (ρ / S.spacing j ^ 2) β
  /-- `a_j² ‖ψ'‖_∞ ≤ ρ` on the sites of `X`. -/
  ψ_le : ∀ x ∈ X, S.spacing j ^ 2 * ‖ψ x‖ ≤ ρ
  /-- `a_j² ‖ψ'‖^{(j)}_{β,X} ≤ ρ`. -/
  ψ_holder : HolderBoundOn U X X (S.L ^ j) (fun _ : Unit ↦ siteCell) (fun _ ↦ ψ)
    (ρ / S.spacing j ^ 2) β

namespace IsShiftOfSize

variable {S : Scales} {U : Config N S.size} {X X' : Finset (Site S.size)} {j : ℕ} {β ρ ρ' : ℝ}
  {A A' : Form1 N S.size} {ψ ψ'' : Form0 N S.size}

omit [NeZero n] in
/-- The numbers stay bounded by a larger bound. -/
theorem mono_const (h : IsShiftOfSize S U X j β ρ A ψ) (hρ : ρ ≤ ρ') :
    IsShiftOfSize S U X j β ρ' A ψ where
  A_le b hb := (h.A_le b hb).trans hρ
  grad_le x μ ν hp := (h.grad_le x μ ν hp).trans hρ
  grad_holder := h.grad_holder.mono_const (div_le_div_of_nonneg_right hρ (by positivity))
  ψ_le x hx := (h.ψ_le x hx).trans hρ
  ψ_holder := h.ψ_holder.mono_const (div_le_div_of_nonneg_right hρ (by positivity))

omit [NeZero n] in
/-- The numbers on `X` bound those on a smaller set. -/
theorem mono (h : IsShiftOfSize S U X j β ρ A ψ) (hX : X' ⊆ X) :
    IsShiftOfSize S U X' j β ρ A ψ where
  A_le b hb := h.A_le b (bondsIn_mono hX hb)
  grad_le x μ ν hp := h.grad_le x μ ν (hp.trans hX)
  grad_holder := h.grad_holder.mono hX hX
  ψ_le x hx := h.ψ_le x (hX hx)
  ψ_holder := h.ψ_holder.mono hX hX

omit [NeZero n] in
/-- **The zero field and the zero function** have all five numbers `0 ≤ ρ`. -/
theorem zero (hρ : 0 ≤ ρ) : IsShiftOfSize S U X j β ρ 0 0 where
  A_le _ _ := by simpa using hρ
  grad_le _ _ _ _ := by simpa [Dfw, Ad] using hρ
  grad_holder := by
    have : (fun i : Fin 4 × Fin 4 ↦ Dfw (S.spacing 0 : ℂ) U i.1 ((0 : Form1 N S.size) i.2)) =
        0 := by
      ext i x : 2
      simp [Dfw, Ad]
    rw [this]
    exact HolderBoundOn.zero (div_nonneg hρ (by positivity))
  ψ_le _ _ := by simpa using hρ
  ψ_holder := HolderBoundOn.zero (div_nonneg hρ (by positivity))

omit [NeZero n] in
/-- **The numbers add**: the five quantities are seminorms. -/
theorem add (h : IsShiftOfSize S U X j β ρ A ψ) (h' : IsShiftOfSize S U X j β ρ' A' ψ'') :
    IsShiftOfSize S U X j β (ρ + ρ') (A + A') (ψ + ψ'') where
  A_le b hb := by
    rw [Pi.add_apply, Pi.add_apply]
    exact (mul_le_mul_of_nonneg_left (norm_add_le _ _) (S.spacing_pos j).le).trans
      (by rw [mul_add]; exact add_le_add (h.A_le b hb) (h'.A_le b hb))
  grad_le x μ ν hp := by
    rw [Pi.add_apply, show Dfw (S.spacing 0 : ℂ) U μ (A ν + A' ν) =
      Dfw (S.spacing 0 : ℂ) U μ (A ν) + Dfw (S.spacing 0 : ℂ) U μ (A' ν) from
      congrFun ((SequenceOperators.D0L _ U).map_add _ _) μ, Pi.add_apply]
    exact (mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)).trans
      (by rw [mul_add]; exact add_le_add (h.grad_le x μ ν hp) (h'.grad_le x μ ν hp))
  grad_holder := by
    have e : (fun i : Fin 4 × Fin 4 ↦ Dfw (S.spacing 0 : ℂ) U i.1 ((A + A') i.2)) =
        (fun i ↦ Dfw (S.spacing 0 : ℂ) U i.1 (A i.2)) +
          fun i ↦ Dfw (S.spacing 0 : ℂ) U i.1 (A' i.2) := by
      ext1 i
      exact congrFun ((SequenceOperators.D0L _ U).map_add _ _) i.1
    rw [e, add_div]
    exact h.grad_holder.add h'.grad_holder
  ψ_le x hx := by
    rw [Pi.add_apply]
    exact (mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)).trans
      (by rw [mul_add]; exact add_le_add (h.ψ_le x hx) (h'.ψ_le x hx))
  ψ_holder := by
    rw [add_div]
    exact h.ψ_holder.add h'.ψ_holder

end IsShiftOfSize

/-! ### The formations of the kinds (iii) and (iv) -/

namespace PairOn

/-- **A moved pair over a pair** (Core `def:evaluation-pairs`(iii), `eq:moved-pair`): `q'` is the
move of `q` by a field `𝐀` and a function `ψ'` with values in `𝔤^c` whose five numbers of
`eq:shift-domain` at the scale `i` on `X`, with the transports of the gauge field `U` of the base,
are at most `ρ` (`ρ = ρ_{2,i}` in the sets of the constructions). -/
def IsMovedPair (C : CubeSystem) (hG : G.LieInput) (βd ρ : ℝ) (i : ℕ) {X : Finset (Site C.size)}
    (U : SupportField G X)
    (q q' : PairOn N X) : Prop :=
  ∃ (A : Form1 N C.size) (ψ : Form0 N C.size), (∀ b ∈ bondsIn X, A b.1 b.2 ∈ G.lieC) ∧
    (∀ x ∈ X, ψ x ∈ G.lieC) ∧ IsShiftOfSize C.toScales (U.extend 1).toConfig X i βd ρ A ψ ∧
    q' = q.move (C.spacing 0) hG A ψ

/-- **A pair with a free field over a pair** (Core `def:evaluation-pairs`(iv)): the first entry of
`q''` is `e^{ia₀𝐀}` times that of `q`, for a field `𝐀` with values in `𝔤^c` with
`a_i ‖𝐀‖_∞ ≤ ρ` and `a_i² ‖∇_U 𝐀‖_∞ ≤ ρ` on `X` (`ρ = ρ_{2,i}`), and the second entry of `q''`, with
values in `𝔤^c`, is of the size `γ` at the scale `i` on `X` with respect to the gauge field `U`
(`def:local-divergence-form`, `γ = ρ_{0,i}/C_J`). -/
structure IsFreeFieldPair (C : CubeSystem) (G : GaugeGroup N) (βd ρ γ : ℝ) (i : ℕ)
    {X : Finset (Site C.size)} (U : SupportField G X) (q q'' : PairOn N X) (A : Form1 N C.size) :
    Prop where
  /-- `𝐔'' = e^{ia₀𝐀} 𝐔` on the bonds of `X`. -/
  eq : ∀ b, q''.U b = expU ((I * C.spacing 0) • A b.1.1 b.1.2) * q.U b
  /-- The field has its values in `𝔤^c`. -/
  A_mem : ∀ b ∈ bondsIn X, A b.1 b.2 ∈ G.lieC
  /-- `a_i ‖𝐀‖_∞ ≤ ρ`. -/
  A_le : ∀ b ∈ bondsIn X, C.spacing i * ‖A b.1 b.2‖ ≤ ρ
  /-- `a_i² ‖∇_U 𝐀‖_∞ ≤ ρ`. -/
  grad_le : ∀ x μ ν, plaqCorners x μ ν ⊆ X →
    C.spacing i ^ 2 * ‖Dfw (C.spacing 0 : ℂ) (U.extend 1).toConfig μ (A ν) x‖ ≤ ρ
  /-- The second entry has its values in `𝔤^c`. -/
  J_mem : ∀ b, q''.J b ∈ G.lieC
  /-- The second entry is of the size `γ` at the scale `i` on `X`. -/
  size : HasDivergenceSize G C.toScales (U.extend 1).toConfig X i βd γ q''.J

variable {C : CubeSystem} {X : Finset (Site C.size)} {hG : G.LieInput} {βd ρ ρ' γ γ' : ℝ} {i : ℕ}
  {U : SupportField G X}
  {q q' q'' : PairOn N X}

/-- **A pair is a moved pair over itself**, by the zero field and the zero function. -/
theorem isMovedPair_self [NeZero N] (hρ : 0 ≤ ρ) : q.IsMovedPair C hG βd ρ i U q :=
  ⟨0, 0, fun _ _ ↦ GaugeGroup.lie_subset_lieC G.zero_mem_lie,
    fun _ _ ↦ GaugeGroup.lie_subset_lieC G.zero_mem_lie, IsShiftOfSize.zero hρ,
    (move_zero q).symm⟩

/-- A moved pair with the bound `ρ` is one with every larger bound. -/
theorem IsMovedPair.mono (h : q.IsMovedPair C hG βd ρ i U q') (hρ : ρ ≤ ρ') :
    q.IsMovedPair C hG βd ρ' i U q' :=
  let ⟨A, ψ, hA, hψ, hs, he⟩ := h
  ⟨A, ψ, hA, hψ, hs.mono_const hρ, he⟩

/-- A pair with a free field with the bounds `ρ`, `γ` is one with all larger bounds. -/
theorem IsFreeFieldPair.mono {A : Form1 N C.size} (h : q.IsFreeFieldPair C G βd ρ γ i U q'' A)
    (hρ : ρ ≤ ρ') (hγ : γ ≤ γ') : q.IsFreeFieldPair C G βd ρ' γ' i U q'' A where
  eq := h.eq
  A_mem := h.A_mem
  A_le b hb := (h.A_le b hb).trans hρ
  grad_le x μ ν hp := (h.grad_le x μ ν hp).trans hρ
  J_mem := h.J_mem
  size := h.size.mono_const hγ

end PairOn

end WilsonLoop

end CoreLean
