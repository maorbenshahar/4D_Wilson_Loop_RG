module

public import CoreLean.WilsonLoop.Core.MembershipChainFactors
public import CoreLean.WilsonLoop.Core.LastTestBackground
public import CoreLean.WilsonLoop.Core.LayerBoundsOn
public import CoreLean.WilsonLoop.Core.BoxFrameField

/-!
# The third configuration away from the surface

## Main definitions and statements

* `ChainEstimates` collects the input data of Core `prop:chain-excess` and
  `prop:third-pair` on the parts of the domain where their conclusions are read.
* `EvaluationRadii.excessRoom` is the number ν₁ in `eq:excess-room`.
* `ChainEstimates.exterior` transfers (E1), (E3) and the five bounds of (E4)
  at a site of (a) in `prop:membership-chain`.

## Implementation notes

The bounds on a set of first sites keep the domain of the cells separate.
In particular the second site of a Hölder pair can lie in another layer.
All gauge transformations are real. The exterior field uses the local logarithm
of the product as in `lem:product`. Its smallness conditions are explicit.

## References

Core `def:evaluation-pairs`, `eq:entry-bounds`, `eq:chain-entry`,
`eq:excess-hypothesis`, `prop:membership-chain`.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks LatticePaths LatticeKappa Transports

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {C : CubeSystem}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- Data used from Core `prop:chain-excess` and `prop:third-pair` on a domain `X`.
`D ⊆ O` are the exterior sites beyond `(8M_c + 1)a_h` and `8M_c a_h`.
`B, W, Z, K` are the parts in `K'₂, 𝒲₂, X'', K₂`. The profiles `e, eh, ew`
stand for the minimum of the three excesses, the box error and the old-layer
error. We read (iv) with its base-current hypothesis discharged. Only the
conclusions needed on these cells are recorded. -/
structure ChainEstimates (P : PairSpaceParams N C G) (X D O B W Z K : Finset (Site C.size)) where
  R : Config N C.size
  J : Form1 N C.size
  V : Config N C.size
  A : Form1 N C.size
  F : SecondEntryForms N C.size
  real : IsGField G V
  rep : EqOnBondsIn X R (expMul (C.spacing 0) A V)
  complex : ∀ b ∈ bondsIn X, A b.1 b.2 ∈ G.lieC
  entry : ∀ b ∈ bondsIn X, J b.1 b.2 ∈ G.lieC
  h : ℕ
  old : Site C.size → ℕ
  C₂₉ : ℝ
  C₃₂ : ℝ
  e : Site C.size → ℝ
  eh : ℝ
  ew : ℕ → ℝ
  U : Config N C.size
  arg : Config N C.size
  field : Form1 N C.size
  base : SecondEntryForms N C.size
  W₁ : Config N C.size
  δ : Form1 N C.size
  inc : SecondEntryForms N C.size
  v : Site C.size → G.carrier
  /-- `eq:chain-excess` at the old unit. -/
  delta : ∀ x ∈ D, unitNorm U δ (C.spacing (old x)) x ≤ C₂₉ * e x
  deviation : ∀ x ∈ D, ∀ μ ν, μ ≠ ν → plaqCorners x μ ν ⊆ O →
    hs ((plaq W₁ μ ν x : Mat) - (plaq arg μ ν x : Mat)) ≤
      C₂₉ * e x * (C.spacing 0 / C.spacing (old x)) ^ 2
  /-- `eq:entry-bounds` for the increment `(K₁, 0, p₁)`. -/
  increment : ∀ x ∈ D, inc.IsOfSizeOn U O {x} (old x) P.βd (C₂₉ * e x)
  /-- `prop:third-pair`(i), with the logarithm of `exp(i a₀ δ) exp(i a₀ A')`. -/
  outer_real : EqOnBondsIn O V (U.gauge fun z ↦ v z)
  outer_pair : EqOnBondsIn O R (W₁.gauge fun z ↦ v z)
  outer_field : EqOnBondsIn O A (AdF1 (fun z ↦ v z) (movedForm (C.spacing 0) δ field))
  outer_K : ∀ x ∈ O, ∀ μ ν, F.K μ ν x = ((base + inc).gauge fun z ↦ v z).K μ ν x
  outer_ψ : ∀ x ∈ O, F.ψ x = ((base + inc).gauge fun z ↦ v z).ψ x
  outer_p : ∀ x ∈ D, ∀ μ, F.p μ x = ((base + inc).gauge fun z ↦ v z).p μ x
  /-- `prop:third-pair`(iii), in the trivial background. -/
  boxField : Form1 N C.size
  box_real : ∀ b ∈ bondsIn K, boxField b.1 b.2 ∈ G.lie
  box_eq : EqOnBondsIn K V (expMul (C.spacing 0) boxField 1)
  box_bound : ∀ x ∈ K, unitNorm 1 boxField (C.spacing h) x ≤ C₃₂ * eh
  box_form : ∀ x ∈ B, unitNorm 1 A (C.spacing h) x ≤ C₃₂ * eh
  box_plaq : ∀ x ∈ B, ∀ μ ν, μ ≠ ν → plaqCorners x μ ν ⊆ X →
    hs ((plaq V μ ν x : Mat) - 1) ≤ C₃₂ * eh * (C.spacing 0 / C.spacing h) ^ 2
  box_pair : ∀ x ∈ B, ∀ μ ν, μ ≠ ν → plaqCorners x μ ν ⊆ X →
    hs ((plaq R μ ν x : Mat) - 1) ≤ C₃₂ * eh * (C.spacing 0 / C.spacing h) ^ 2
  /-- `prop:third-pair`(iv). -/
  forms : F.IsFormOf G (C.spacing 0) V Z fun b ↦ J b.1.1 b.1.2
  box_size : F.IsOfSizeOn V Z B h P.βd (C₃₂ * eh)
  /-- `prop:third-pair`(v). The modulus is read at exponent βd on distances
  at most one unit, where the bound at βb implies it. -/
  last : Config N C.size
  w : Site C.size → G.carrier
  inside : EqOnBondsIn W (last.gauge fun z ↦ w z) V
  inner_plaq : ∀ x ∈ W, ∀ μ ν, μ ≠ ν → plaqCorners x μ ν ⊆ W →
    hs ((plaq R μ ν x : Mat) - (plaq V μ ν x : Mat)) ≤
      C₃₂ * ew (old x) * (C.spacing 0 / C.spacing (old x)) ^ 2
  inner_bound : ∀ x ∈ W, unitNorm V A (C.spacing (old x)) x ≤ C₃₂ * ew (old x)
  modulus : ∀ x ∈ W, ∀ z ∈ W, ∀ π, IsShortest x z π → d1 x z ≤ C.L ^ old x →
    C.spacing (old x) ^ 2 * gradIncrement V A x z π ≤
      C₃₂ * ew (old x) * ((d1 x z : ℝ) / (C.L ^ old x : ℕ)) ^ P.βd
  current_eq : ∀ b ∈ innerBondsIn W, J b.1 b.2 =
    current (C.spacing 0) P.setting.hG R b.1 b.2
  remainder : ∀ b ∈ innerBondsIn W, C.spacing (old b.2) ^ 3 *
    ‖(SecondEntryForms.ofMove (C.spacing 0) P.setting.hG V V A).p b.1 b.2‖ ≤
      C₃₂ * ew (old b.2)

variable {P : PairSpaceParams N C G} {ρ : EvaluationRadii}
  {X D O B W Z K Y : Finset (Site C.size)} {x : Site C.size}
  {i j n m l : ℕ} {Cα : ℝ}

/-- Core `eq:excess-room`, including the common maximum of the two constants. -/
def EvaluationRadii.excessRoom (ρ : EvaluationRadii) (β c d Cα : ℝ) : ℝ :=
  layerMargin β ρ.θ / (6 * max c d * ρ.CJ * Cα)

/-- The three comparisons used in (a), (b) and (c) of Core `prop:membership-chain`.
The weight is respectively `chainWeight`, one, or `θ - θb`. -/
theorem EvaluationRadii.excessRoom_bounds {β c d t w y : ℝ} (hα : 1 ≤ Cα)
    (hρ : ρ.ρ₀ i ≤ Cα * ρ.ρ₁ i) (ht : t ≤ max c d) (hy : 0 ≤ y)
    (hty : 0 ≤ t * y) (hw : 0 ≤ layerMargin β ρ.θ * w)
    (he : y ≤ ρ.excessRoom β c d Cα * w * ρ.ρ₀ i) :
    6 * (t * y) ≤ layerMargin β ρ.θ * w * ρ.ρ₀ i ∧
    6 * (t * y) ≤ layerMargin β ρ.θ * w * ρ.ρ₁ i ∧
    6 * (t * y) ≤ layerMargin β ρ.θ * w * (ρ.ρ₀ i / ρ.CJ) := by
  have hJ := zero_lt_one.trans_le ρ.one_le_CJ
  have ha := zero_lt_one.trans_le hα
  by_cases h : 0 < max c d
  · have h' := mul_le_mul_of_nonneg_left he
      (show 0 ≤ 6 * max c d * ρ.CJ * Cα by positivity)
    rw [excessRoom, ← mul_assoc, ← mul_assoc, mul_div_cancel₀ _ (by positivity)] at h'
    have hb : 6 * (t * y) * ρ.CJ * Cα ≤ layerMargin β ρ.θ * w * ρ.ρ₀ i := by
      linarith only [h', mul_le_mul_of_nonneg_right ht
        (show 0 ≤ y * ρ.CJ * Cα by positivity)]
    have h₁ := le_mul_of_one_le_right (by positivity : 0 ≤ 6 * (t * y)) ρ.one_le_CJ
    have h₂ := le_mul_of_one_le_right (by positivity : 0 ≤ 6 * (t * y) * ρ.CJ) hα
    refine ⟨h₁.trans (h₂.trans hb), ?_, ?_⟩
    · apply le_of_mul_le_mul_right _ ha
      linarith only [mul_le_mul_of_nonneg_right h₁ ha.le, hb,
        mul_le_mul_of_nonneg_left hρ hw]
    · rw [← mul_div_assoc, le_div_iff₀ hJ]
      exact h₂.trans hb
  · have ht' := ht.trans (le_of_not_gt h)
    have hz := le_antisymm (mul_nonpos_of_nonpos_of_nonneg ht' hy) hty
    rw [hz, mul_zero]
    exact ⟨mul_nonneg hw (ρ.ρ₀_pos i).le, mul_nonneg hw (ρ.ρ₁_pos i).le,
      mul_nonneg hw (div_nonneg (ρ.ρ₀_pos i).le hJ.le)⟩

/-- One power of the spacing suffices in the plaquette comparison in Core
`prop:membership-chain`, since the other ratio is at most one. -/
theorem chain_plaq_scale {S : Scales} {r : ℝ} (hi : i ≤ m) (hr : 0 ≤ r) :
    r * (S.spacing 0 / S.spacing m) ^ 2 ≤
      S.spacing i / S.spacing m * r * (S.spacing 0 / S.spacing i) ^ 2 := by
  have hi' := S.spacing_pos i
  have hm := S.spacing_pos m
  have h := pow_le_of_le_one (div_nonneg hi'.le hm.le)
    ((div_le_one hm).2 (S.spacing_monotone hi)) two_ne_zero
  calc
    _ = (S.spacing i / S.spacing m) ^ 2 * r * (S.spacing 0 / S.spacing i) ^ 2 := by
      field_simp
    _ ≤ _ := by gcongr

omit [NeZero N] in
/-- The third property of Core `def:local-divergence-form`, with one power
retained as in `prop:membership-chain`. -/
theorem SecondEntryForms.IsOfSizeOn.of_scale_le_linear {S : Scales}
    {F : SecondEntryForms N S.size} {U : Config N S.size} {Y T : Finset (Site S.size)}
    {β r : ℝ} (h : F.IsOfSizeOn U Y T m β r) (hi : i ≤ m) (hr : 0 ≤ r) (hβ : 0 ≤ β) :
    F.IsOfSizeOn U Y T i β (S.spacing i / S.spacing m * r) :=
  (h.of_scale_le hi hr hβ).mono_const (mul_le_mul_of_nonneg_right
    (pow_le_of_le_one (div_nonneg (S.spacing_pos i).le (S.spacing_pos m).le)
      ((div_le_one (S.spacing_pos m)).2 (S.spacing_monotone hi)) two_ne_zero) hr)

omit [NeZero N] in
/-- Change of unit for both parts of (E3) in Core `prop:membership-chain`. -/
theorem IsFieldOfSizeOn.of_scale_le {S : Scales} {U : Config N S.size}
    {Y T : Finset (Site S.size)} {A : Form1 N S.size} {r : ℝ}
    (h : IsFieldOfSizeOn S U Y T m r A) (hi : i ≤ m) :
    IsFieldOfSizeOn S U Y T i (S.spacing i / S.spacing m * r) A where
  A_le b hb hx := by
    have hq := div_nonneg (S.spacing_pos i).le (S.spacing_pos m).le
    simpa only [← mul_assoc, div_mul_cancel₀ _ (S.spacing_pos m).ne'] using
      mul_le_mul_of_nonneg_left (h.A_le b hb hx) hq
  grad_le x hx μ ν hp := by
    have hq := div_nonneg (S.spacing_pos i).le (S.spacing_pos m).le
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (h.grad_le x hx μ ν hp) hq)
    rw [← mul_assoc, sq, sq, ← mul_assoc, div_mul_cancel₀ _ (S.spacing_pos m).ne']
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (S.spacing_monotone hi) (S.spacing_pos i).le) (norm_nonneg _)

/-- The product estimate needed in (a) of Core `prop:membership-chain`.
Use the quadratic error of `lem:product` separately at the bond and on its
translate. The two smallness bounds concern the local logarithm chart. -/
theorem IsFieldOfSizeOn.chain_product {U : Config N C.size} {A δ : Form1 N C.size}
    {r e : ℝ} (h : IsFieldOfSizeOn C.toScales U O {x} i r A) (hU : IsGField G U)
    (hA : unitNorm U A (C.spacing i) x ≤ 1 / 512)
    (hδ : unitNorm U δ (C.spacing i) x ≤ 1 / 32)
    (he : unitNorm U δ (C.spacing i) x ≤ e) :
    IsFieldOfSizeOn C.toScales U O {x} i (r + 2 * e) (movedForm (C.spacing 0) δ A) := by
  have ha := C.spacing_pos i
  have h₀ := C.spacing_pos 0
  have hai := C.spacing_monotone i.zero_le
  have he₀ := (unitNorm_nonneg ha.le).trans he
  have sm {t u : ℝ} (ht : 0 ≤ t) (hu : C.spacing i * t ≤ u) :
      C.spacing 0 * t ≤ u := (mul_le_mul_of_nonneg_right hai ht).trans hu
  have val (ν) := (mul_norm_le_unitNorm ha.le ν).trans he
  have sδ (ν) := sm (norm_nonneg _) ((mul_norm_le_unitNorm ha.le ν).trans hδ)
  have sA (ν) := sm (norm_nonneg _) ((mul_norm_le_unitNorm ha.le ν).trans hA)
  constructor
  · rintro ⟨ν, y⟩ hb hy
    obtain rfl : y = x := mem_singleton.mp hy
    have h₁ := norm_movedForm_sub_sub_le h₀ δ A ((sδ ν).trans (by norm_num))
      ((sA ν).trans (by norm_num))
    have h₂ := (norm_le_insert' _ (A ν y)).trans
      (add_le_add_right ((norm_le_insert' _ (δ ν y)).trans (add_le_add_right h₁ _)) _)
    refine (mul_le_mul_of_nonneg_left h₂ ha.le).trans ?_
    have hv := h.A_le (ν, y) hb hy
    dsimp only at hv
    linarith only [hv, val ν, he₀, mul_le_mul_of_nonneg_right (sA ν)
      (mul_nonneg ha.le (norm_nonneg (δ ν y))), mul_nonneg ha.le (norm_nonneg (δ ν y))]
  · intro y hy μ ν hp
    obtain rfl : y = x := mem_singleton.mp hy
    have sa := sm (norm_nonneg _) ((mul_norm_add_unit_le hU hai μ ν).trans hA)
    have sd := sm (norm_nonneg _) ((mul_norm_add_unit_le hU hai μ ν).trans hδ)
    have h₁ := norm_Dfw_movedForm_sub_sub_le h₀ (hU μ y) (sδ ν) sd
      ((sA ν).trans (by norm_num)) (sa.trans (by norm_num))
    let g (B : Form1 N C.size) := ‖Dfw (C.spacing 0) U μ (B ν) y‖
    have h₂ := (norm_le_insert' _ (Dfw (C.spacing 0) U μ (A ν) y)).trans
      (add_le_add_right ((norm_le_insert' _ (Dfw (C.spacing 0) U μ (δ ν) y)).trans
        (add_le_add_right h₁ _)) _)
    refine (mul_le_mul_of_nonneg_left h₂ (sq_nonneg _)).trans ?_
    have hd : C.spacing i ^ 2 * g δ ≤ e :=
      (sq_mul_norm_gradU_le_unitNorm ha.le (μ, ν)).trans he
    have hg : C.spacing i ^ 2 * g A ≤ 1 / 512 :=
      (sq_mul_norm_gradU_le_unitNorm ha.le (μ, ν)).trans hA
    have h₃ := mul_le_mul_of_nonneg_right sa
      (mul_nonneg (sq_nonneg (C.spacing i)) (norm_nonneg (Dfw (C.spacing 0) U μ (δ ν) y)))
    have h₄ := mul_le_mul_of_nonneg_right hg
      (mul_nonneg h₀.le (norm_nonneg (δ ν y)))
    have h₅ := sm (norm_nonneg _) (val ν)
    unfold g at hd h₄
    linarith only [h.grad_le y hy μ ν hp, hd, h₃, h₄, h₅]

namespace ChainEstimates

variable (E : ChainEstimates P X D O B W Z K)

/-- (E4) on the exterior, after gauge transformation. Only the first site
needs the stronger distance condition for the identity of `p_R` in
`prop:third-pair`(iv). -/
theorem exterior_size (hx : x ∈ D) (hxo : x ∈ O) (hi : i ≤ C.k) {r : ℝ}
    (hs : (E.base + E.inc).IsOfSizeOn E.U O {x} i P.βd r) :
    E.F.IsOfSizeOn E.V O {x} i P.βd r := by
  have hg := hs.gauge (u := fun z ↦ E.v z) fun z _ ↦ G.unitary _ (E.v z).2
  have h := hg.congr E.outer_real.symm hi
  constructor
  · intro y hy μ ν hp
    obtain rfl := mem_singleton.mp hy
    rw [E.outer_K y hxo]
    exact h.K_le y hy μ ν hp
  · intro k y z π hy hz hπ h₀ hd hcell
    obtain rfl := mem_singleton.mp hy
    dsimp only
    rw [E.outer_K y hxo, E.outer_K z hz]
    exact h.K_holder k y z π hy hz hπ h₀ hd hcell
  · intro y hy hY
    rw [E.outer_ψ y hY]
    exact h.ψ_le y hy hY
  · intro k y z π hy hz hπ h₀ hd hcell
    obtain rfl := mem_singleton.mp hy
    dsimp only
    rw [E.outer_ψ y hxo, E.outer_ψ z hz]
    exact h.ψ_holder k y z π hy hz hπ h₀ hd hcell
  · rintro ⟨μ, y⟩ hb hy
    obtain rfl : y = x := mem_singleton.mp hy
    change _ * ‖E.F.p μ y‖ ≤ _
    rw [E.outer_p y hx]
    exact h.p_le (μ, y) hb hy

private theorem exterior_field {r : ℝ}
    (hf : IsFieldOfSizeOn C.toScales E.U O {x} i r
      (movedForm (C.spacing 0) E.δ E.field)) :
    IsFieldOfSizeOn C.toScales E.V O {x} i r E.A := by
  constructor
  · intro b hb hx
    rw [E.outer_field b hb, AdF1, G.opNorm_Ad (E.v _).2]
    exact hf.A_le b hb hx
  · intro y hy μ ν hp
    obtain ⟨h₁, h₂, h₃, h₄⟩ := plaqCorners_subset_iff.mp hp
    have eq (z) (hz : z ∈ O) (hz' : z + unit _ ν ∈ O) :
        E.A ν z = Ad (E.v z) (movedForm (C.spacing 0) E.δ E.field ν z) :=
      E.outer_field (ν, z) (mem_bondsIn.mpr ⟨hz, hz'⟩)
    rw [Dfw_congr _ E.outer_real _ _ h₁ h₂]
    have hg := Dfw_gauge (C.spacing 0 : ℂ) E.U (fun z ↦ E.v z) μ
      (movedForm (C.spacing 0) E.δ E.field ν)
    have hg' := congrFun hg y
    simp only [Dfw, AdF0] at hg'
    rw [Dfw, eq y h₁ h₃, eq _ h₂ h₄, hg', G.opNorm_Ad (E.v _).2]
    exact hf.grad_le y hy μ ν hp

/-- **The exterior sites (a)** of Core `prop:membership-chain`. The input conditions
are those of the argument and its base on layer `m` of `Y`, restricted to the
first site `x`. The two smallness inequalities specify the chart of `lem:product`.
All bonds, plaquettes and pair boxes in the conclusion are in `O`, including
pairs whose second site belongs to a different layer. -/
theorem exterior (hx : x ∈ D) (hxo : x ∈ O) (hOY : O ⊆ Y)
    (hβ : P.β ≤ 1 / 4) (hL : 4 ≤ C.L) (hi : i ≤ j) (hj : j ≤ n) (hk : i ≤ C.k)
    (hil : i ≤ E.old x) (hlm : E.old x ≤ m) (hm : m ≤ n)
    (hg₀ : i < m → ρ.ρ₀ m ≤ 3 / 4 * 2 ^ (m - i) * ρ.ρ₀ i)
    (hg₁ : i < m → ρ.ρ₁ m ≤ 3 / 4 * 2 ^ (m - i) * ρ.ρ₁ i)
    (hα : 1 ≤ Cα) (hρ : ρ.ρ₀ i ≤ Cα * ρ.ρ₁ i)
    (he : 0 ≤ E.e x)
    (hroom : C.spacing i / C.spacing (E.old x) * E.e x ≤
      ρ.excessRoom P.β E.C₂₉ E.C₃₂ Cα * chainWeight n m i * ρ.ρ₀ i)
    (hU : IsGField G E.U)
    (hA : unitNorm E.U E.field (C.spacing i) x ≤ 1 / 512)
    (hd : unitNorm E.U E.δ (C.spacing i) x ≤ 1 / 32)
    (hp : ∀ μ ν, μ ≠ ν → plaqCorners x μ ν ⊆ Y →
      hs ((plaq E.U μ ν x : Mat) - 1) ≤
        (ρ.scaledBounds P.β n).plaq m * (C.spacing 0 / C.spacing m) ^ 2 ∧
      hs ((plaq E.arg μ ν x : Mat) - 1) ≤
        (ρ.scaledBounds P.β n).plaq m * (C.spacing 0 / C.spacing m) ^ 2)
    (hf : IsFieldOfSizeOn C.toScales E.U Y {x} m ((ρ.scaledBounds P.β n).form m) E.field)
    (hsz : E.base.IsOfSizeOn E.U Y {x} m P.βd ((ρ.scaledBounds P.β n).size m)) :
    (∀ μ ν, μ ≠ ν → plaqCorners x μ ν ⊆ O →
      hs ((plaq E.V μ ν x : Mat) - 1) ≤
        (ρ.chainBounds P.β n j).plaq i * (C.spacing 0 / C.spacing i) ^ 2 ∧
      hs ((plaq E.R μ ν x : Mat) - 1) ≤
        (ρ.chainBounds P.β n j).plaq i * (C.spacing 0 / C.spacing i) ^ 2) ∧
    IsFieldOfSizeOn C.toScales E.V O {x} i ((ρ.chainBounds P.β n j).form i) E.A ∧
    E.F.IsOfSizeOn E.V O {x} i P.βd ((ρ.chainBounds P.β n j).size i) := by
  have him := hil.trans hlm
  have hr := ρ.nonnegUpTo_scaledBounds (j := n) P.β_lt_one.le m
  have hδ := E.delta x hx
  have hl := C.spacing_pos (E.old x)
  have hi' := C.spacing_pos i
  have hq := div_nonneg hi'.le hl.le
  have hc := (unitNorm_nonneg hl.le).trans hδ
  have hc' := mul_nonneg hq hc
  have hw := mul_nonneg (layerMargin_nonneg P.β_pos.le P.β_lt_one.le
    ρ.θ_pos.le ρ.θ_lt_one.le) (chainWeight_nonneg n m i)
  obtain ⟨p, f, s⟩ := EvaluationRadii.excessRoom_bounds hα hρ (le_max_left E.C₂₉ E.C₃₂)
    (mul_nonneg hq he) (by rw [mul_left_comm]; exact hc') hw hroom
  set t := C.spacing i / C.spacing (E.old x) * (E.C₂₉ * E.e x)
  obtain ⟨bp, bf, bs⟩ := EvaluationRadii.chain_bounds_le (p := t) (f := 2 * t) (s := t)
    P.β_pos.le hβ hL hi hj him hg₀ hg₁ (by unfold t; linarith only [p, hc'])
    (by unfold t; linarith only [f, hc']) (by unfold t; linarith only [s, hc'])
  refine ⟨?_, ?_, ?_⟩
  · intro μ ν hne hcell
    obtain ⟨p₀, p₁⟩ := hp μ ν hne (hcell.trans hOY)
    have hb := chain_plaq_scale (S := C.toScales) him (hr hm).1
    have he' := (E.deviation x hx μ ν hne hcell).trans (chain_plaq_scale hil hc)
    rw [plaq_congr_of_bondsIn E.outer_real hcell, plaq_congr_of_bondsIn E.outer_pair hcell,
      hs_plaq_gauge_sub_one (E.v x).2, hs_plaq_gauge_sub_one (E.v x).2]
    constructor
    · exact (p₀.trans hb).trans (mul_le_mul_of_nonneg_right
        ((le_add_of_nonneg_right hc').trans bp) (sq_nonneg _))
    · refine (le_of_eq_of_le (congrArg hs (sub_add_sub_cancel _ _ _).symm)
        (hs_add_le _ _)).trans ((add_le_add he' (p₁.trans hb)).trans ?_)
      rw [← add_mul, add_comm]
      exact mul_le_mul_of_nonneg_right bp (sq_nonneg _)
  · have hfi := hf.of_scale_le him
    have hfo : IsFieldOfSizeOn C.toScales E.U O {x} i
        (C.spacing i / C.spacing m * (ρ.scaledBounds P.β n).form m) E.field :=
      ⟨fun b hb ↦ hfi.A_le b (bondsIn_mono hOY hb),
        fun y hy μ ν hp ↦ hfi.grad_le y hy μ ν (hp.trans hOY)⟩
    have ht := (unitNorm_le_div_mul hi'.le hl (C.spacing_monotone hil)).trans
      (mul_le_mul_of_nonneg_left hδ hq)
    exact E.exterior_field ((hfo.chain_product hU hA hd ht).mono_const bf)
  · have hb := (hsz.mono hOY subset_rfl).of_scale_le_linear him (hr hm).2.1 P.βd_pos.le
    have hinc := (E.increment x hx).of_scale_le_linear hil hc P.βd_pos.le
    exact E.exterior_size hx hxo hk ((hb.add hinc).mono_const bs)

end ChainEstimates

end CoreLean.WilsonLoop
