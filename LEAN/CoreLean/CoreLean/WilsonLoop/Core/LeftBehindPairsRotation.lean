module

public import CoreLean.WilsonLoop.Core.ArgumentRotation
public import CoreLean.WilsonLoop.Core.BoundaryMove
public import CoreLean.WilsonLoop.Core.LeftBehindPairs
public import CoreLean.WilsonLoop.GaugeGroup.LogarithmDistance

/-!
# The rotation and the boundary field at the third pairs — Core `cor:left-behind-pairs`

A boundary term or a relic term of the scale `j` is read at the third configuration of a chain at
the rotation `tκg` and the boundary field `Ad_t h^c` (Core `def:term-pieces`(iii)).  This file shows
that these are a rotation and a boundary field for the term, from the bounds of the rotation `tκ`
and of the shift of the boundary field.  The operation forms terms of the scale `n` at the margin
`7/8`; the terms which it reads have a scale `j < n`, or `j = n` and the margin `1`, and this
difference is the room for `tκ` and the shift.

## Main definitions

* `BoundaryRadii.withMargin`: the radii with another margin.
* `IsRotationOff`: **a rotation for a term**, with `eq:rotation-bound` at every site outside a set
  `W`, the sites outside `Ω₁` included, as in the Core with `W = Λ_j^{∼-1}`.
* `IsThirdRotation`: the bounds of `lem:argument-gauge`(ii) and `lem:component-rotation` for `tκ`.
* `IsThirdBoundaryField`: the boundary field `h^c` of `eq:read-boundary-field`, with the bounds of
  `eq:boundary-field-shift` and `lem:chain-boundary-fields`(i).
* `TermAction.IsAdmissibleArgument`: the rotation and the boundary field of an argument are such for
  a term.

## Main statements

* `IsThirdRotation.isRotationOff`: **`tκg` is a rotation for the term**.
* `AnchorBound.mul_le_two_pow`: the bound `eq:anchor-rotation` of `tκg` at the anchors outside the
  components, from `lem:anchor-reaction`.
* `IsThirdBoundaryField.isBoundaryField`: **`Ad_t h^c` is a boundary field for the term**.
* `isAdmissibleArgument_thirdArgument`: both, for the argument of a term at the third pair.

## Implementation notes

* **`IsRotation`.**  `CoreLean.WilsonLoop.IsRotation` asks for the bound of the layer `Ω_j \
  Ω_{j+1}` on `Λ_j^{∼-1}` as well.  It is `IsRotationOff` for `W = ∅`
  (`IsRotationOff.isRotation`).  At a site of `Λ_j^{∼-1}` the chain gives no bound for `tκg` against
  `θ_j`, and the terms do not read the rotation there.
* **Hypotheses.**  The bounds of `eq:boundary-field-shift` and of `lem:chain-boundary-fields`(i) are
  fields of `IsThirdBoundaryField`, and the rotation `g` is taken with the sets `Ω_i` of the label
  whose terms are read, with which those of the new label agree outside the components.  The bounds
  of `tκ` follow from `adBound_thirdRotation` and `adBound_list_prod_of_room`.

## References

* Core `cor:left-behind-pairs`, `def:term-pieces`(iii), `def:other-terms`(ii), (iii),
  `eq:rotation-bound`, `eq:anchor-rotation`, `eq:boundary-field-bound`, `eq:read-boundary-field`,
  `eq:boundary-field-shift`, `lem:argument-gauge`(ii), `lem:anchor-reaction`,
  `lem:component-rotation`, `lem:chain-boundary-fields`(i).
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Finset

variable {N m : ℕ} {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-! ### The margins -/

/-- The radii of a family of boundary terms with another margin. -/
@[simps]
def BoundaryRadii.withMargin (ρ : BoundaryRadii) (lam : ℝ) : BoundaryRadii where
  rotation := ρ.rotation
  margin := lam
  field := ρ.field

/-- **The room of the terms which an operation reads** (Core, the proof of `cor:left-behind-pairs`):
`2^{-(n-i)} ≤ λ2^{-(j-i)}` for `j < n`, and for `j = n` and the margin `λ = 1`. -/
theorem BoundaryRadii.two_pow_le {ρ : BoundaryRadii} {i j n : ℕ} (hρ : ρ.IsValid j) (hij : i ≤ j)
    (hj : j < n ∨ j = n ∧ ρ.margin = 1) :
    (2⁻¹ : ℝ) ^ (n - i) ≤ ρ.margin * 2⁻¹ ^ (j - i) := by
  obtain hj | ⟨rfl, h⟩ := hj
  · have h₁ : (2⁻¹ : ℝ) ^ (n - i) ≤ 2⁻¹ ^ (j - i + 1) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    have h₂ : (0 : ℝ) < 2⁻¹ ^ (j - i) := by positivity
    rw [pow_succ] at h₁
    obtain h | h := hρ.margin_eq <;> rw [h] <;> linarith
  · rw [h, one_mul]

/-! ### The rotation -/

variable (G) in
/-- **A rotation for a term of the scale `j` with the support `S`** (Core `def:other-terms`(ii),
`eq:rotation-bound`): values in `G^c`, and `‖Ad_{r(x)}^{±1}‖ ≤ 1 + λθ_i2^{-(j-i)}` at every site `x`
of `S` outside `W`, with `i = 1` outside `Ω₁` and `x ∈ Ω_i \ Ω_{i+1}` otherwise.  In the Core
`W = Λ_j^{∼-1}`, where the terms do not read the rotation. -/
def IsRotationOff (Ω : ℕ → Finset (Site m)) (ρ : BoundaryRadii) (j : ℕ) (W S : Finset (Site m))
    (r : Site m → GLN) : Prop :=
  ∀ x ∈ S, r x ∈ G.complexified ∧ (x ∉ W → ∀ i, 1 ≤ i → i ≤ j → i = 1 ∨ x ∈ Ω i → x ∉ Ω (i + 1) →
    AdBound (r x) (1 + ρ.margin * ρ.rotation i * 2⁻¹ ^ (j - i)))

variable {Ω : ℕ → Finset (Site m)} {ρ : BoundaryRadii} {j n : ℕ} {W Z S : Finset (Site m)}
  {k g r : Site m → (Matrix (Fin N) (Fin N) ℂ)ˣ}

theorem IsRotationOff.mono {W' S' : Finset (Site m)} (h : IsRotationOff G Ω ρ j W S r)
    (hW : W ⊆ W') (hS : S' ⊆ S) : IsRotationOff G Ω ρ j W' S' r := fun x hx ↦
  ⟨(h x (hS hx)).1, fun hxW ↦ (h x (hS hx)).2 fun hx ↦ hxW (hW hx)⟩

/-- Without an exceptional set it is a rotation in the sense of the boundary terms. -/
theorem IsRotationOff.isRotation (h : IsRotationOff G Ω ρ j ∅ S r) : IsRotation G Ω ρ j S r :=
  fun x hx ↦ ⟨(h x hx).1, fun i h₁ hij hxi hxi' ↦
    (h x hx).2 (notMem_empty x) i h₁ hij hxi.symm hxi'⟩

/-- The trivial rotation. -/
theorem isRotationOff_one [NeZero N] (hρ : ρ.IsValid j) : IsRotationOff G Ω ρ j W S 1 := fun x _ ↦
  ⟨one_mem _, fun _ i h₁ hij _ _ ↦ adBound_of_mem G.carrier.one_mem (by
    have := (hρ.rotation_mem i h₁ hij).1
    have : 0 < ρ.margin := by obtain h | h := hρ.margin_eq <;> rw [h] <;> norm_num
    have : 0 ≤ ρ.margin * ρ.rotation i * 2⁻¹ ^ (j - i) := by positivity
    linarith)⟩

variable (G Ω ρ j n W Z S) in
/-- **The rotation `k = tκ` of the third configuration** for a term of the scale `j`: outside the
components, `Z`, it is `ṽr̂⁻¹` with the bound of `lem:argument-gauge`(ii), and in them it is `t`
with the bound of `lem:component-rotation`. -/
structure IsThirdRotation (k : Site m → GLN) : Prop where
  /-- The values lie in `G^c`. -/
  mem : ∀ x ∈ S, k x ∈ G.complexified
  /-- Outside the components (Core `lem:argument-gauge`(ii)). -/
  outside : ∀ x ∈ S, x ∉ Z → x ∉ W → ∀ i, 1 ≤ i → i ≤ j → i = 1 ∨ x ∈ Ω i → x ∉ Ω (i + 1) →
    AdBound (k x) (1 + 1 / 16 * (ρ.rotation i * 2⁻¹ ^ (n - i)))
  /-- In the components (Core `lem:component-rotation`). -/
  inside : ∀ x ∈ S, x ∈ Z → x ∉ W → ∀ i, 1 ≤ i → i ≤ j → i = 1 ∨ x ∈ Ω i → x ∉ Ω (i + 1) →
    AdBound (k x) (1 + ρ.margin * ρ.rotation i * 2⁻¹ ^ (j - i))

/-- `Ad_{ṽr̂⁻¹}` with `ṽ ∈ G` has the bound of `Ad_{r̂}` (Core `def:term-pieces`(iii),
`lem:argument-gauge`(ii)). -/
theorem adBound_thirdRotation [NeZero N] {v r' : GLN} {a : ℝ} (hv : v ∈ G.carrier)
    (hr : AnchorBound r' a) (ha : a ≤ 1) : AdBound (v * r'⁻¹) (1 + 3 * a) := by
  have h : AnchorBound r'⁻¹ a := ⟨hr.2, by simpa using hr.1⟩
  have ha₀ := h.nonneg
  simpa using (adBound_of_mem hv le_rfl).mul zero_le_one (by positivity) (h.adBound_three_mul ha)

/-- **`tκg` is a rotation for the term** (Core, the proof of `cor:left-behind-pairs`), for a
rotation `g` of the term which the operation forms, of the scale `n` and the margin `7/8`, which is
`1` in the components. -/
theorem IsThirdRotation.isRotationOff (hρ : ρ.IsValid j) (hj : j < n ∨ j = n ∧ ρ.margin = 1)
    (hk : IsThirdRotation G Ω ρ j n W Z S k)
    (hg : IsRotationOff G Ω (ρ.withMargin (7 / 8)) n (W ∪ Z) S g) (hg₁ : ∀ x ∈ Z, g x = 1) :
    IsRotationOff G Ω ρ j W S (k * g) := fun x hx ↦ by
  refine ⟨mul_mem (hk.mem x hx) (hg x hx).1, fun hxW i h₁ hij hxi hxi' ↦ ?_⟩
  by_cases hxZ : x ∈ Z
  · simpa [Pi.mul_apply, hg₁ x hxZ] using hk.inside x hx hxZ hxW i h₁ hij hxi hxi'
  have hjn : j ≤ n := hj.elim le_of_lt fun h ↦ h.1.le
  have hθ := hρ.rotation_mem i h₁ hij
  have hx₁ : (2⁻¹ : ℝ) ^ (n - i) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hx₀ : (0 : ℝ) < 2⁻¹ ^ (n - i) := by positivity
  have h := (hk.outside x hx hxZ hxW i h₁ hij hxi hxi').mul (by have := hθ.1; positivity)
    (by have := hθ.1; simp only [BoundaryRadii.withMargin]; positivity)
    ((hg x hx).2 (by simp [hxW, hxZ]) i h₁ (hij.trans hjn) hxi hxi')
  refine h.mono ?_
  have hroom := mul_le_mul_of_nonneg_left (BoundaryRadii.two_pow_le hρ hij hj) hθ.1.le
  set a := ρ.rotation i * 2⁻¹ ^ (n - i) with ha
  have ha₀ : 0 < a := mul_pos hθ.1 hx₀
  have ha₁ : a ≤ 1 := (mul_le_of_le_one_right hθ.1.le hx₁).trans hθ.2
  simp only [BoundaryRadii.withMargin_margin, BoundaryRadii.withMargin_rotation, mul_assoc,
    ← ha]
  nlinarith

/-! ### The anchors -/

/-- Products of matrices near `1`, with the exact bound. -/
theorem AnchorBound.mul_add {V W : GLN} {a b : ℝ} (hV : AnchorBound V a) (hW : AnchorBound W b) :
    AnchorBound (V * W) (a + b + a * b) := by
  have key {X Y : Mat} {c d : ℝ} (hX : ‖X - 1‖ ≤ c) (hY : ‖Y - 1‖ ≤ d) :
      ‖X * Y - 1‖ ≤ c + d + c * d := by
    have hc := (norm_nonneg _).trans hX
    have h := List.norm_prod_sub_one_le [X, Y]
    simp only [List.prod_cons, List.prod_nil, List.map_cons, List.map_nil, mul_one] at h
    exact h.trans (le_trans (b := (1 + c) * (1 + d) - 1) (by gcongr) (by linarith))
  refine ⟨key hV.1 hW.1, ?_⟩
  rw [mul_inv_rev, Units.val_mul, add_comm a, mul_comm a]
  exact key hW.2 hV.2

/-- **`eq:anchor-rotation` for `tκg` at an anchor outside the components** (Core, the proof of
`cor:left-behind-pairs`): there `tκ = k₁(y)⁻¹` has the bound of `lem:anchor-reaction`, and `g` has
the bound of the term which is formed. -/
theorem AnchorBound.mul_le_two_pow {V W : GLN} {i : ℕ} {θa : ℝ} (hρ : ρ.IsValid j) (hij : i ≤ j)
    (hj : j < n ∨ j = n ∧ ρ.margin = 1) (hθ : θa ∈ Set.Icc 0 1)
    (hV : AnchorBound V (1 / 16 * θa * 2⁻¹ ^ (n - i)))
    (hW : AnchorBound W (7 / 8 * θa * 2⁻¹ ^ (n - i))) :
    AnchorBound (V * W) (ρ.margin * θa * 2⁻¹ ^ (j - i)) := by
  refine (hV.mul_add hW).mono ?_
  have hroom := mul_le_mul_of_nonneg_left (BoundaryRadii.two_pow_le hρ hij hj) hθ.1
  have hx₁ : (2⁻¹ : ℝ) ^ (n - i) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hx₀ : (0 : ℝ) ≤ 2⁻¹ ^ (n - i) := by positivity
  have ha₀ : 0 ≤ θa * (2⁻¹ : ℝ) ^ (n - i) := mul_nonneg hθ.1 hx₀
  have ha₁ : θa * (2⁻¹ : ℝ) ^ (n - i) ≤ 1 := (mul_le_of_le_one_right hθ.1 hx₁).trans hθ.2
  calc 1 / 16 * θa * 2⁻¹ ^ (n - i) + 7 / 8 * θa * 2⁻¹ ^ (n - i) +
        1 / 16 * θa * 2⁻¹ ^ (n - i) * (7 / 8 * θa * 2⁻¹ ^ (n - i))
      = 15 / 16 * (θa * 2⁻¹ ^ (n - i)) +
        7 / 128 * (θa * 2⁻¹ ^ (n - i) * (θa * 2⁻¹ ^ (n - i))) := by ring
    _ ≤ θa * 2⁻¹ ^ (n - i) := by linarith [mul_le_of_le_one_right ha₀ ha₁]
    _ ≤ ρ.margin * θa * 2⁻¹ ^ (j - i) := by linarith

/-! ### The boundary field -/

variable (G ρ j n) in
/-- **The boundary field `h^c` at which a term of the scale `j` is read** (Core
`def:term-pieces`(iii)), for the bonds `Sb` of its support, the bonds `K` of them in the components,
the transformations `t` and `κ`, and the boundary field `h` of the term which is formed.  A bond is
`b = (μ, x)` with `b₋ = x`. -/
structure IsThirdBoundaryField (Sb : ℕ → Set (Fin 4 × Site m)) (K : Set (Fin 4 × Site m))
    (t κ : Site m → GLN) (h hc : Fin j → Form1 N m) : Prop where
  /-- The values lie in `𝔤^c`. -/
  mem_lieC : ∀ (i : Fin j) μ x, (μ, x) ∈ Sb (i + 1) → hc i μ x ∈ G.lieC
  /-- The transformation has its values in `G^c`. -/
  mem : ∀ (i : Fin j) μ x, (μ, x) ∈ Sb (i + 1) → t x ∈ G.complexified
  /-- `‖Ad_{t(b₋)}^{±1}‖ ≤ 2` (Core `lem:argument-gauge`(ii), `lem:chain-boundary-fields`(i)). -/
  adBound_two : ∀ (i : Fin j) μ x, (μ, x) ∈ Sb (i + 1) → AdBound (t x) 2
  /-- `‖Ad_{tκ}^{±1}‖ ≤ 1 + 2^{-(n-i)}/64` outside the components (`lem:argument-gauge`(ii)). -/
  adBound_mul : ∀ (i : Fin j) μ x, (μ, x) ∈ Sb (i + 1) → (μ, x) ∉ K →
    AdBound (t x * κ x) (1 + 1 / 64 * 2⁻¹ ^ (n - (i + 1)))
  /-- `eq:read-boundary-field` outside the components, with the bound of `eq:boundary-field-shift`
  for the quotient `M^{i-1}(c₁)(b)M^{i-1}(c₁^p)(b)⁻¹` of the averages. -/
  shift : ∀ (i : Fin j) μ x, (μ, x) ∈ Sb (i + 1) → (μ, x) ∉ K → ∃ Q : Mat,
    ‖Q - 1‖ ≤ 1 / 128 * ρ.field (i + 1) * 2⁻¹ ^ (n - (i + 1)) ∧
      hc i μ x = (-Complex.I) •
        LogM (Q * ((expU (Complex.I • Ad (κ x) (h i μ x)) : GLN) : Mat))
  /-- In the components `h^c` is the boundary field of `c₁`, with `‖𝐇^{(i-1)}(c₁)(b)‖ ≤ 𝔡_i/8` (Core
  `lem:chain-boundary-fields`(i)). -/
  inside : ∀ (i : Fin j) μ x, (μ, x) ∈ Sb (i + 1) → (μ, x) ∈ K →
    ‖hc i μ x‖ ≤ 1 / 8 * ρ.field (i + 1)

/-- **`Ad_t h^c` is a boundary field for the term** (Core, the proof of `cor:left-behind-pairs`),
for a boundary field `h` of the term which the operation forms, of the scale `n` and the margin
`7/8`, and radii `𝔡_i ≤ 1/64`. -/
theorem IsThirdBoundaryField.isBoundaryField [NeZero N] (hG : G.LieInput) (hρ : ρ.IsValid j)
    (hj : j < n ∨ j = n ∧ ρ.margin = 1) (h𝔡 : ∀ i, 1 ≤ i → i ≤ j → ρ.field i ≤ 1 / 64)
    {Sb : ℕ → Set (Fin 4 × Site m)} {K : Set (Fin 4 × Site m)} {t κ : Site m → GLN}
    {h hc : Fin j → Form1 N m} (H : IsThirdBoundaryField G ρ j n Sb K t κ h hc)
    (hh : ∀ (i : Fin j) μ x, (μ, x) ∈ Sb (i + 1) → (μ, x) ∉ K →
      ‖h i μ x‖ < ρ.field (i + 1) * (1 + 7 / 8 * 2⁻¹ ^ (n - (i + 1))) / 2) :
    IsBoundaryField G ρ j Sb (adForms t hc) := fun i μ x hb ↦ by
  have hi : (i : ℕ) + 1 ≤ j := i.2
  refine ⟨GaugeGroup.Ad_mem_lieC hG (H.mem i μ x hb) (H.mem_lieC i μ x hb), ?_⟩
  have h𝔡₀ := (hρ.field_mem _ i.1.succ_pos hi).1
  have h𝔡₁ := h𝔡 _ i.1.succ_pos hi
  have ht := H.adBound_two i μ x hb
  have hroom := BoundaryRadii.two_pow_le hρ hi hj
  have hx₁ : (2⁻¹ : ℝ) ^ (n - (i + 1)) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hx₀ : (0 : ℝ) < 2⁻¹ ^ (n - (i + 1)) := by positivity
  set d := ρ.field (i + 1)
  set y := (2⁻¹ : ℝ) ^ (n - (i + 1))
  have hmain : ‖Ad (t x) (hc i μ x)‖ < d * (1 + y) / 2 := by
    by_cases hbK : (μ, x) ∈ K
    · have := (ht (hc i μ x)).1.trans
        (mul_le_mul_of_nonneg_left (H.inside i μ x hb hbK) zero_le_two)
      nlinarith
    obtain ⟨Q, hQ, hcQ⟩ := H.shift i μ x hb hbK
    have hhb := hh i μ x hb hbK
    have hAd := (H.adBound_mul i μ x hb hbK (h i μ x)).1
    set X := Ad (κ x) (h i μ x) with hX
    have hXt : Ad (t x) X = Ad (t x * κ x) (h i μ x) := (Ad_mul _ _ _).symm
    have hXle : ‖Ad (t x) X‖ < d * (1 + 7 / 8 * y) / 2 * (1 + 1 / 64 * y) := by
      rw [hXt, mul_comm]
      exact hAd.trans_lt (mul_lt_mul_of_pos_left hhb (by positivity))
    have hXn : ‖X‖ ≤ 1 / 32 := by
      have h₁ := (ht (Ad (t x) X)).2
      rw [← Ad_mul, inv_mul_cancel, Ad_one] at h₁
      have h₂ : d * (1 + 7 / 8 * y) / 2 * (1 + 1 / 64 * y) ≤ d * (15 / 8) / 2 * (65 / 64) := by
        gcongr <;> linarith
      nlinarith
    have hdy : d * y ≤ 1 / 64 := by nlinarith
    replace hQ : ‖Q - 1‖ ≤ 1 / 128 * d * y := hQ
    have hlog := norm_neg_I_smul_logM_mul_expU_sub_le hXn (hQ.trans (by nlinarith))
    rw [← hcQ] at hlog
    have h₃ : ‖Ad (t x) (hc i μ x)‖ ≤ ‖Ad (t x) (hc i μ x - X)‖ + ‖Ad (t x) X‖ := by
      rw [Ad_sub]
      simpa using norm_add_le (Ad (t x) (hc i μ x) - Ad (t x) X) (Ad (t x) X)
    have h₄ := (ht (hc i μ x - X)).1
    have h₅ : 0 < d * y := mul_pos h𝔡₀ hx₀
    have h₆ : d * y * y ≤ d * y := mul_le_of_le_one_right h₅.le hx₁
    nlinarith
  refine hmain.trans_le ?_
  have := mul_le_mul_of_nonneg_left hroom h𝔡₀.le
  linarith

/-- Without a move and without components the boundary field is that of the term which is formed:
the conditions hold at the trivial chain. -/
theorem isThirdBoundaryField_self [NeZero N] (hρ : ρ.IsValid j) {Sb : ℕ → Set (Fin 4 × Site m)}
    {h : Fin j → Form1 N m} (hh : ∀ (i : Fin j) μ x, (μ, x) ∈ Sb (i + 1) →
      h i μ x ∈ G.lieC ∧ ‖h i μ x‖ ≤ 1 / 32) :
    IsThirdBoundaryField G ρ j n Sb ∅ 1 1 h h where
  mem_lieC i μ x hb := (hh i μ x hb).1
  mem _ _ _ _ := one_mem _
  adBound_two _ _ _ _ := adBound_of_mem G.carrier.one_mem one_le_two
  adBound_mul _ _ _ _ _ := by
    simpa using adBound_of_mem G.carrier.one_mem (le_add_of_nonneg_right (by positivity))
  shift i μ x hb _ := by
    have hd := (hρ.field_mem _ i.1.succ_pos i.2).1
    refine ⟨1, by rw [sub_self, norm_zero]; positivity, ?_⟩
    have h₁ := norm_neg_I_smul_logM_mul_expU_sub_le (Q := 1) (hh i μ x hb).2 (by simp)
    rw [sub_self, norm_zero, mul_zero] at h₁
    simpa [Ad_one] using (sub_eq_zero.1 (norm_le_zero_iff.1 h₁)).symm
  inside _ _ _ _ h := h.elim

/-! ### The arguments of the terms -/

section Terms

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {Q : Type*} (T : TermAction N C Q)

variable (G ℓ) in
/-- **The rotation and the boundary field of an argument are such for the term `i`** (Core
`def:other-terms`(ii)), with its radii `ρ`, the exceptional set `W` of the rotation
(`Λ_j^{∼-1}`) and the bonds `Sb` of the boundary fields. -/
def TermAction.IsAdmissibleArgument (ρ : TermIndex C → BoundaryRadii)
    (W : TermIndex C → Finset (Site C.size)) (Sb : TermIndex C → ℕ → Set (Fin 4 × Site C.size))
    (i : TermIndex C) (A : TermArgument N C.size Q) : Prop :=
  IsRotationOff G ℓ.Ω (ρ i) i.order (W i) (T.termSites ℓ i) A.rotation ∧
    IsBoundaryField G (ρ i) i.order (Sb i) fun k ↦ A.boundary (k + 1)

variable {T} {P : ROperationParams} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)}
  [CompactSpace G.carrier] [NeZero N] {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G} {κ₀ : ℝ} {K V : Type*}
  {e : V → Label.LeftBehindEntries N ℓ K} {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳}
  {R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)} {s : ℝ}
  {𝒵 : ℓ.BodyCentre P.toOperationParams G 𝔫.cubeTest.hG}
  {𝒟 : Label.FieldDomains C} {E : Label.ChainFamilies h𝒳 hL 𝔫.toBoundaryParams κ₀ 𝒟}
  {p : V → ℓ.LeftBehindPoint P.toOperationParams 𝔫.cubeTest.hG Q} {𝒴 : ℓ.ChainRegions}
  {t : V → (Fin 3 → (C.pi n ℓ.ord_le).Idx → ℂ) → Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}

/-- **The argument at the third pair is one for a boundary term or a relic term** (Core
`cor:left-behind-pairs`: "a rotation and a boundary field for these terms"): the entries are read at
the rotation `κg` with the gauge `κ` of the argument, and at the boundary field `h^c`. -/
theorem isAdmissibleArgument_thirdArgument {i : TermIndex C} {ρ : TermIndex C → BoundaryRadii}
    {W : TermIndex C → Finset (Site C.size)} {Sb : TermIndex C → ℕ → Set (Fin 4 × Site C.size)}
    {Z : Finset (Site C.size)} {Kb : Set (Fin 4 × Site C.size)}
    {κ g : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ} {h : Fin i.order → Form1 N C.size}
    (hρ : (ρ i).IsValid i.order) (hi : i.order < n ∨ i.order = n ∧ (ρ i).margin = 1)
    (h𝔡 : ∀ k, 1 ≤ k → k ≤ i.order → (ρ i).field k ≤ 1 / 64)
    {x : V × (Fin 3 → (C.pi n ℓ.ord_le).Idx → ℂ)} (he : (e x.1).rotation 𝒴 = κ * g)
    (hrot : IsThirdRotation G ℓ.Ω (ρ i) i.order n (W i) Z (T.termSites ℓ i) (t x.1 x.2 * κ))
    (hg : IsRotationOff G ℓ.Ω ((ρ i).withMargin (7 / 8)) n (W i ∪ Z) (T.termSites ℓ i) g)
    (hg₁ : ∀ y ∈ Z, g y = 1)
    (hbdry : IsThirdBoundaryField G (ρ i) i.order n (Sb i) Kb (t x.1 x.2) κ h
      fun k ↦ (e x.1).boundary 𝒴 (𝒴.parameters x.2) (k + 1))
    (hh : ∀ (k : Fin i.order) μ y, (μ, y) ∈ Sb i (k + 1) → (μ, y) ∉ Kb →
      ‖h k μ y‖ < (ρ i).field (k + 1) * (1 + 7 / 8 * 2⁻¹ ^ (n - (k + 1))) / 2) :
    T.IsAdmissibleArgument G ℓ ρ W Sb i
      (Label.LeftBehindEntries.thirdArgument e h𝒳 R s 𝒵 E p 𝒴 t x) := by
  refine ⟨?_, hbdry.isBoundaryField 𝔫.cubeTest.hG hρ hi h𝔡 hh⟩
  have h := hrot.isRotationOff hρ hi hg hg₁
  rwa [mul_assoc, ← he] at h

end Terms

end CoreLean.WilsonLoop
