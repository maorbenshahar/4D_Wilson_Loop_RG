module

public import CoreLean.WilsonLoop.Core.DeepMembership
public import CoreLean.WilsonLoop.Core.ExplicitLayerBounds
public import CoreLean.WilsonLoop.Core.LastTestCurrent
public import CoreLean.WilsonLoop.Core.LastTestGauge

/-!
# The last test and the background of the term

## Main definitions and statements

* `LastTestMove` records the real move from the field of the last test to a transform
  of the background, its bounds and the room at the two possible cube scales.
* `LastTestMove.plaquettes`, `LastTestMove.gauges` and `LastTestMove.currentForms`
  give (E1), (E2) and the current part of (E4).
* `last_test_background` combines them for the hypothesis of `prop:membership-chain`(c).

## Implementation notes

`X` is the arbitrary set of sites `X' ∩ 𝒲₂`. We use the finite-site version of
`def:evaluation-pairs`, with exactly the tests of `IsLayerPairRep` for a gauge field
and its current. A cube gauge is required only on the intersection with the lift of
`X`. The move itself is estimated in the old unit on a larger set, so the modulus
at a site of `X` controls backward neighbours even at a change of layer.

## References

Core `lem:last-test-background`(ii), `eq:last-test-background`, `eq:last-test-room`,
`def:evaluation-pairs`, `prop:membership-chain`(c).
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks LatticePaths LatticeKappa Transports

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {C : CubeSystem}
  {e e' R R' : ℕ} {he : e ≤ C.mT} {he' : e' ≤ C.mT}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **Hypotheses of Core `lem:last-test-background`(ii)** apart from the tests on the
background `V`. The setting gives the old layer `j'` and the neighbourhood where the
modulus is read. The bound `ε j'` may be any profile, in particular `𝔢ᵇ_{j'}`.
The small plaquette bound used from regularity of `U` is stated at a corner, as needed
on the star of a bond. The radius condition is needed only up to `j`. -/
structure LastTestMove (P : PairSpaceParams N C G) (ρ : EvaluationRadii)
    (𝔖 : LocalisedSetting (S := C.toScales) he R he' R') (Ω : ℕ → Finset (Site C.size))
    (j : ℕ) (X : Finset (Site C.size)) (θc θb : ℝ) (ε : ℕ → ℝ)
    (U V : Config N C.size) (w : Site C.size → G.carrier) (H : Form1 N C.size) : Prop where
  scale : j ≤ C.k
  subset : X ⊆ 𝔖.Y
  layer : ∀ i ≤ j, ∀ x ∈ layerOf Ω j X i, i ≤ 𝔖.D.toDomSeq.sc x
  nonneg : 0 ≤ θc
  le : θc ≤ θb
  le_one : θb ≤ 1
  small : ∀ i ≤ j, 2 ^ 13 * (C.M : ℝ) * P.Br * ρ.ρ₀ i ≤ 1
  field : IsGField G U
  real : ∀ b ∈ bondsIn X, H b.1 b.2 ∈ G.lie
  eq : EqOnBondsIn X (V.gauge fun x ↦ w x) (expMul (C.spacing 0) H U)
  bound : ∀ x ∈ X, unitNorm U H (𝔖.D.spacingAt x) x + 𝔖.D.spacingAt x ^ 3 *
    ‖fun μ ↦ Ds2 (C.spacing 0) U (D1 (C.spacing 0) U H) μ x‖ ≤ ε (𝔖.D.toDomSeq.sc x)
  holder : ∀ x ∈ X, 𝔖.unitHolder P.βd U H x ≤ ε (𝔖.D.toDomSeq.sc x)
  smallPlaquette : ∀ x ∈ X, ∀ y ν μ, ν ≠ μ → plaqCorners y ν μ ⊆ X → x ∈ plaqCorners y ν μ →
    hs ((plaq U ν μ y : Mat) - 1) ≤
      1 / (512 * Real.sqrt N) * (C.spacing 0 / 𝔖.D.spacingAt x) ^ 2
  /-- `eq:last-test-room` at `i` and, for `i ≥ 1`, at `i - 1`. -/
  room : ∀ i ≤ j, ∀ x ∈ layerOf Ω j X i, ∀ m ≤ i, i ≤ m + 1 →
    (50 + 1024 * (N : ℝ)) * ρ.CJ * (C.spacing m / 𝔖.D.spacingAt x) * ε (𝔖.D.toDomSeq.sc x) ≤
      (θb - θc) * (1 - P.β) * ρ.ρ₀ m

variable {P : PairSpaceParams N C G} {ρ : EvaluationRadii}
  {𝔖 : LocalisedSetting (S := C.toScales) he R he' R'} {Ω : ℕ → Finset (Site C.size)}
  {j i m : ℕ} {X : Finset (Site C.size)} {θc θb : ℝ} {ε : ℕ → ℝ} {U V : Config N C.size}
  {w : Site C.size → G.carrier} {H : Form1 N C.size} {x : Site C.size}
  {F : SecondEntryForms N C.size}

/-- (E1) for the gauge field on the whole plaquettes based in each layer
(Core `def:evaluation-pairs`). -/
def HasLayerPlaquettes (C : CubeSystem) (Ω : ℕ → Finset (Site C.size)) (j : ℕ)
    (X : Finset (Site C.size)) (b : LayerBounds) (U : Config N C.size) : Prop :=
  ∀ i ≤ j, ∀ x μ ν, μ ≠ ν → plaqCorners x μ ν ⊆ X → x ∈ layerOf Ω j X i →
    hs ((plaq U μ ν x : Mat) - 1) ≤ b.plaq i * (C.spacing 0 / C.spacing i) ^ 2

/-- The current part of `prop:membership-chain`(c). One triple represents the current at
the interior bonds of `X`. The first site of a Hölder pair determines its layer. -/
def HasLayerCurrent (P : PairSpaceParams N C G) (Ω : ℕ → Finset (Site C.size)) (j : ℕ)
    (X : Finset (Site C.size)) (b : LayerBounds) (U : Config N C.size)
    (F : SecondEntryForms N C.size) : Prop :=
  (F.IsFormOf G (C.spacing 0) U X fun a ↦ current (C.spacing 0) P.setting.hG U a.1.1 a.1.2) ∧
    ∀ i ≤ j, F.IsOfSizeOn U X (layerOf Ω j X i) i P.βd (b.size i)

/-- Gauge covariance of the forms of the current on `X` (Core `eq:current-covariance`).
Agreement of the transformed configuration on the bonds of `X` suffices. -/
theorem HasLayerCurrent.gauge {b : LayerBounds} (hv : HasLayerCurrent P Ω j X b V F)
    (hj : j ≤ C.k) (heq : EqOnBondsIn X (V.gauge fun z ↦ w z) U) :
    HasLayerCurrent P Ω j X b U (F.gauge fun z ↦ w z) := by
  obtain ⟨hf, hs⟩ := hv
  have hF := hf.gauge (u := fun z ↦ w z) (fun z _ ↦ (w z).2)
  have hg := SecondEntryForms.IsFormOf.congr heq hF
  constructor
  · refine { hg with eq := fun a ha ↦ ?_ }
    rw [← current_congr_of_eqOnBondsIn _ P.setting.hG heq ha,
      current_gauge_of_mem_carrier _ _ V (u := fun z ↦ w z) (fun z ↦ (w z).2)]
    exact hg.eq a ha
  · intro i hi
    exact SecondEntryForms.IsOfSizeOn.congr heq (hi.trans hj)
      ((hs i hi).gauge (u := fun z ↦ w z) fun z _ ↦ G.unitary _ (w z).2)

namespace LastTestMove

/-- **The trivial comparison satisfies the hypotheses of the last test** on every such region, also
across the layers. -/
theorem of_one (hj : j ≤ C.k) (hx : X ⊆ 𝔖.Y)
    (hl : ∀ i ≤ j, ∀ x ∈ layerOf Ω j X i, i ≤ 𝔖.D.toDomSeq.sc x)
    (hc : 0 ≤ θc) (hcb : θc ≤ θb) (hb : θb ≤ 1)
    (hr : ∀ i ≤ j, 2 ^ 13 * (C.M : ℝ) * P.Br * ρ.ρ₀ i ≤ 1) :
    LastTestMove P ρ 𝔖 Ω j X θc θb 0 1 1 1 0 where
  scale := hj
  subset := hx
  layer := hl
  nonneg := hc
  le := hcb
  le_one := hb
  small := hr
  field _ _ := one_mem _
  real _ _ := G.zero_mem_lie
  eq b _ := by simp [Config.gauge, expMul_zero_left]
  bound x _ := by simp [unitNorm_zero, Ds2, D1, Dfw, Dbw, Ad]
  holder x _ := 𝔖.unitHolder_zero.le
  smallPlaquette x _ y ν μ _ _ _ := by
    rw [plaq_one, Units.val_one, sub_self, show hs (0 : Mat) = 0 by simp [hs, hs2, ntr]]
    positivity
  room _ _ _ _ m _ _ := by
    rw [Pi.zero_apply, mul_zero]
    exact mul_nonneg (mul_nonneg (sub_nonneg.2 hcb) (sub_nonneg.2 P.β_lt_one.le)) (ρ.ρ₀_pos m).le

private def allowance (P : PairSpaceParams N C G) (ρ : EvaluationRadii) (θc θb : ℝ) (i : ℕ) :=
  (θb - θc) * (1 - P.β) * ρ.ρ₀ i / ((50 + 1024 * (N : ℝ)) * ρ.CJ)

variable (h : LastTestMove P ρ 𝔖 Ω j X θc θb ε U V w H)
include h

private theorem radius_le (hi : i ≤ j) : ρ.ρ₀ i ≤ 1 / 8192 := by
  have hM : (1 : ℝ) ≤ C.M := by exact_mod_cast Nat.one_le_pow _ _ C.L_pos
  have ht := mul_le_mul hM P.one_le_Br zero_le_one (zero_le_one.trans hM)
  linarith [mul_le_mul_of_nonneg_right ht (ρ.ρ₀_pos i).le, h.small i hi]

private theorem allowance_nonneg (i : ℕ) : 0 ≤ allowance P ρ θc θb i :=
  div_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.2 h.le) (sub_nonneg.2 P.β_lt_one.le))
    (ρ.ρ₀_pos i).le) (mul_nonneg (by positivity) (zero_le_one.trans ρ.one_le_CJ))

private theorem allowance_le (i : ℕ) :
    (50 + 1024 * (N : ℝ)) * ρ.CJ * allowance P ρ θc θb i ≤
      (θb - θc) * layerFactor P.β j i * ρ.ρ₀ i := by
  have := zero_lt_one.trans_le ρ.one_le_CJ
  rw [allowance, mul_div_cancel₀ _ (by positivity)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (one_sub_le_layerFactor P.β_pos.le j i) (sub_nonneg.2 h.le)) (ρ.ρ₀_pos i).le

private theorem cost_le (i : ℕ) :
    10 * allowance P ρ θc θb i ≤ (θb - θc) * layerFactor P.β j i * ρ.ρ₀ i :=
  le_trans (mul_le_mul_of_nonneg_right (by
    have := mul_le_mul_of_nonneg_left ρ.one_le_CJ
      (by positivity : 0 ≤ 50 + 1024 * (N : ℝ))
    linarith [Nat.cast_nonneg (α := ℝ) N]) (h.allowance_nonneg i)) (h.allowance_le i)

private theorem allowance_small (hi : i ≤ j) :
    allowance P ρ θc θb i ≤ 1 / 512 ∧
    5 * allowance P ρ θc θb i ≤ 1 / (48 * Real.sqrt N) := by
  have hN : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne N)
  have h₁ : Real.sqrt N ≤ N := Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩
  have h₂ := h.allowance_nonneg i
  have h₃ := (h.allowance_le i).trans ((mul_le_of_le_one_left (ρ.ρ₀_pos i).le
    ((mul_le_of_le_one_right (sub_nonneg.2 h.le) (layerFactor_le_one P.β_pos.le j i)).trans
      (by linarith [h.nonneg, h.le_one]))).trans (h.radius_le hi))
  have h₄ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ρ.one_le_CJ
    (by positivity : 0 ≤ 50 + 1024 * (N : ℝ))) h₂
  have h₅ := mul_le_mul_of_nonneg_right hN h₂
  have : 0 < Real.sqrt N := zero_lt_one.trans_le (Real.one_le_sqrt.mpr hN)
  exact ⟨by linarith, (le_div_iff₀ (by positivity)).2 (by
    linarith [mul_le_mul_of_nonneg_right h₁ h₂])⟩

private theorem unit_le (hi : i ≤ j) (hx : x ∈ layerOf Ω j X i) (hm : m ≤ i) (hi' : i ≤ m + 1) :
    unitNorm U H (C.spacing m) x ≤ allowance P ρ θc θb m ∧
    IsUnitBoundAt C.toScales U H m (C.L ^ m) P.βd x (5 * allowance P ρ θc θb m)
      (allowance P ρ θc θb m) := by
  have hx' := layerOf_subset Ω j X i hx
  have hd := 𝔖.D.spacingAt_pos x
  have ha := C.spacing_pos m
  have hj := hm.trans (h.layer i hi x hx)
  have hle : C.spacing m ≤ 𝔖.D.spacingAt x := C.spacing_monotone hj
  have he := (le_add_of_nonneg_right (mul_nonneg (pow_pos hd 3).le (norm_nonneg _))).trans
    (h.bound x hx')
  have hh := LocalisedSetting.isUnitBoundAt_of_unitHolder_le h.field P.βd_pos.le
    (h.subset hx') he (h.holder x hx')
  have hc : C.spacing m / 𝔖.D.spacingAt x * ε (𝔖.D.toDomSeq.sc x) ≤ allowance P ρ θc θb m := by
    have := zero_lt_one.trans_le ρ.one_le_CJ
    rw [allowance, le_div_iff₀' (by positivity), ← mul_assoc]
    exact h.room i hi x hx m hm hi'
  have hq := div_nonneg ha.le hd.le
  refine ⟨(unitNorm_le_div_mul ha.le hd hle).trans
    ((mul_le_mul_of_nonneg_left he hq).trans hc), ?_⟩
  have hnear : C.L ^ m ≤ C.L ^ 𝔖.D.toDomSeq.sc x := Nat.pow_le_pow_right C.L_pos hj
  refine ⟨fun p hp ↦ (unitNorm_le_div_mul ha.le hd hle).trans
    ((mul_le_mul_of_nonneg_left (hh.unitNorm_le p (hp.trans hnear)) hq).trans
      (by linarith)), fun z π hπ hz ↦ ?_⟩
  have hs : C.spacing m ^ 2 ≤ C.spacing m / 𝔖.D.spacingAt x * 𝔖.D.spacingAt x ^ 2 := by
    rw [sq, sq, ← mul_assoc, div_mul_cancel₀ _ hd.ne']
    gcongr
  refine (mul_le_mul_of_nonneg_right hs gradIncrement_nonneg).trans ?_
  rw [mul_assoc]
  refine (mul_le_mul_of_nonneg_left (hh.gradIncrement_le z π hπ (hz.trans hnear)) hq).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul hc (Scales.div_L_pow_rpow_le hj P.βd_pos.le le_rfl hz)
    (by positivity) (h.allowance_nonneg _)

private theorem corner (hi : i ≤ j) (hx : x ∈ layerOf Ω j X i)
    (y : Site C.size) (μ ν : Fin 4) (hne : μ ≠ ν) (hp : plaqCorners y μ ν ⊆ X)
    (hy : x ∈ plaqCorners y μ ν) :
    hs ((plaq U μ ν y : Mat) - 1) ≤
      1 / (512 * Real.sqrt N) * (C.spacing 0 / C.spacing i) ^ 2 := by
  have h₀ := C.spacing_pos 0
  have ha := C.spacing_pos i
  have hle : C.spacing i ≤ 𝔖.D.spacingAt x := C.spacing_monotone (h.layer i hi x hx)
  refine (h.smallPlaquette x (layerOf_subset _ _ _ _ hx) y μ ν hne hp hy).trans ?_
  have := 𝔖.D.spacingAt_pos x
  gcongr

/-- **(E1)** of Core `lem:last-test-background`(ii) on the plaquettes contained in
`X' ∩ 𝒲₂`, including those with corners on its boundary. -/
theorem plaquettes (hv : HasLayerPlaquettes C Ω j X (ρ.scaledBy P.β j θc) V) :
    HasLayerPlaquettes C Ω j X (ρ.scaledBy P.β j θb) U := by
  intro i hi x μ ν hne hp hx
  have ha := C.spacing_pos i
  have h₀ := C.spacing_pos 0
  have ha₀ := C.spacing_monotone i.zero_le
  have hN : 0 < Real.sqrt N := Real.sqrt_pos.2 (by
    exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N))
  have hA := (h.unit_le hi hx le_rfl (by omega)).1
  have hv₁ (κ) := (mul_norm_le_unitNorm ha.le κ).trans hA
  have hv₂ (κ κ') := (mul_norm_add_unit_le h.field ha₀ κ κ').trans hA
  have hg (l) := (sq_mul_norm_gradU_le_unitNorm ha.le l).trans hA
  have hd := MovedPlaquette.moved_plaquette G (Nat.one_le_iff_ne_zero.2 (NeZero.ne N))
    U h.field H μ ν x h₀ ha₀ (by positivity) (h.allowance_nonneg i)
    (h.corner hi hx x μ ν hne hp (mem_plaqCorners_self _ _ _))
    (hv₁ μ) (hv₂ μ ν) (hv₂ ν μ) (hv₁ ν) (hg (μ, ν)) (hg (ν, μ))
    (by field_simp; norm_num) (h.allowance_small hi).1
  rw [← expMul_ofReal, ← plaq_congr_of_bondsIn h.eq hp] at hd
  have e := hs_plaq_gauge_sub_one (u := fun z ↦ w z) (w x).2 V μ ν
  have hv' := e.trans_le (hv i hi x μ ν hne hp hx)
  have hd' := (SupportCont.hs_sub_comm _ _).trans_le (hd.1.trans hd.2)
  refine (le_of_eq_of_le (congrArg hs (sub_add_sub_cancel _ _ _).symm)
    (hs_add_le _ _)).trans ((add_le_add hd' hv').trans ?_)
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (by
    simp only [EvaluationRadii.scaledBy, LayerBounds.explicit_plaq]
    linarith [h.cost_le i]) (sq_nonneg _)

private theorem gaugeOn (hm : m ≤ j) (B : CoverBox) (hb : B.IsSizedCube (C.L ^ (C.eM + m)))
    (hl : ∀ z ∈ B.sites, ofs 0 z ∈ X → ∃ i ≤ j, ofs 0 z ∈ layerOf Ω j X i ∧ m ≤ i ∧ i ≤ m + 1)
    (hv : HasGaugeOn G (C.spacing 0) V {z | z ∈ B.sites ∧ ofs 0 z ∈ X}
      (C.spacing m) (B.side * C.spacing 0 / C.spacing m * P.Br * (θc * ρ.ρ₀ m))) :
    HasGaugeOn G (C.spacing 0) U {z | z ∈ B.sites ∧ ofs 0 z ∈ X}
      (C.spacing m) (B.side * C.spacing 0 / C.spacing m * P.Br * (θb * ρ.ρ₀ m)) := by
  set d := B.side * C.spacing 0 / C.spacing m * P.Br
  have hM : (1 : ℝ) ≤ C.M := by exact_mod_cast Nat.one_le_pow _ _ C.L_pos
  have hB := P.Br_nonneg
  have h₀ := C.spacing_pos 0
  have ha := C.spacing_pos m
  have he (k : ℝ) : k * (C.L : ℝ) ^ (C.eM + m) * C.spacing 0 / C.spacing m =
      k * C.M := by
    rw [mul_div_assoc, mul_assoc, C.cast_pow_mul_spacing_div, CubeSystem.M, Nat.cast_pow]
  have h₁ : 10 * C.M * P.Br ≤ d := by
    rw [← he]
    unfold d
    gcongr
    exact_mod_cast hb.2.2.1
  have h₂ : d ≤ 20 * C.M * P.Br := by
    rw [← he]
    unfold d
    gcongr
    exact_mod_cast hb.2.2.2
  have hd : 1 ≤ d := le_trans (one_le_mul_of_one_le_of_one_le (by linarith) P.one_le_Br) h₁
  have hρ := ρ.ρ₀_pos m
  have hs : d * (θc * ρ.ρ₀ m) ≤ 1 / 256 := by
    have hθ := h.le.trans h.le_one
    refine (mul_le_mul h₂ (mul_le_of_le_one_left hρ.le hθ)
      (mul_nonneg h.nonneg hρ.le) (by positivity)).trans ?_
    linarith [h.small m hm]
  have hg := HasGaugeOn.congr_of_subset (D := {z | z ∈ B.sites ∧ ofs 0 z ∈ X})
    h.eq (fun _ hz ↦ hz.2) (hv.gauge (fun z _ ↦ (w _).2))
  refine (HasGaugeOn.of_expMul (D := {z | z ∈ B.sites ∧ ofs 0 z ∈ X})
    P.setting.hG (C.spacing_monotone m.zero_le)
    ((h.allowance_small hm).1.trans (by norm_num)) hs
    (fun μ z hz hz' ↦ h.real _ (mem_bondsIn_ofs hz.2 hz'.2)) ?_ hg).mono_const ?_
  · intro z hz
    obtain ⟨i, hi, hx, hmi, hi'⟩ := hl z hz.1 hz.2
    exact (h.unit_le hi hx hmi hi').1
  · have ht := (h.cost_le m).trans (mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right (sub_nonneg.2 h.le) (layerFactor_le_one P.β_pos.le j m)) hρ.le)
    have h₃ := le_mul_of_one_le_left (mul_nonneg (sub_nonneg.2 h.le) hρ.le) hd
    linarith [h.allowance_nonneg m]

/-- **(E2)** of Core `lem:last-test-background`(ii), on the bonds and cells of each
lifted cube intersected with the lift of `X' ∩ 𝒲₂`. On a cube of class `m < j` the
site can be in layer `m + 1`, where the second room inequality applies. -/
theorem gauges (hv : HasLayerGauges C G P.Br Ω j X (ρ.scaledBy P.β j θc).box V) :
    HasLayerGauges C G P.Br Ω j X (ρ.scaledBy P.β j θb).box U where
  box_class m hm B hb := by
    refine h.gaugeOn hm.le B hb.1 ?_ (hv.box_class m hm B hb)
    intro z hz hx
    obtain ⟨h₁, h₂⟩ := mem_sdiff.1 (hb.2.1 z hz)
    by_cases hy : ofs 0 z ∈ Ω (m + 1)
    · refine ⟨m + 1, hm, ?_, by omega, le_rfl⟩
      rcases Nat.eq_or_lt_of_le hm with he | he
      · rw [← he, layerOf_self]
        exact mem_inter.2 ⟨hx, hy⟩
      · rw [layerOf_of_lt Ω X he]
        exact mem_inter.2 ⟨hx, mem_sdiff.2 ⟨hy, h₂⟩⟩
    · refine ⟨m, hm.le, ?_, le_rfl, by omega⟩
      rw [layerOf_of_lt Ω X hm]
      exact mem_inter.2 ⟨hx, mem_sdiff.2 ⟨h₁, hy⟩⟩
  box_top B hb hΩ := by
    refine h.gaugeOn le_rfl B hb ?_ (hv.box_top B hb hΩ)
    intro z hz hx
    refine ⟨j, le_rfl, ?_, le_rfl, by omega⟩
    rw [layerOf_self]
    exact mem_inter.2 ⟨hx, hΩ z hz⟩

/-- **The current part of (E4)** of Core `lem:last-test-background`(ii), with the
explicit triple of forms from the proof. Only the interior bonds require the current
identity. Neither endpoint of a Hölder pair is required to be interior. -/
theorem currentForms (hGc : G.carrier ≤ G.complexified)
    (hv : HasLayerCurrent P Ω j X (ρ.scaledBy P.β j θc) V F) :
    HasLayerCurrent P Ω j X (ρ.scaledBy P.β j θb) U
      ((F.gauge fun z ↦ w z).undoMove P.setting.hG X U H) := by
  have hH := fun b hb ↦ G.lie_subset_lieC (h.real b hb)
  obtain ⟨he, hsize⟩ := hv.gauge h.scale h.eq
  refine ⟨SecondEntryForms.isFormOf_undoMove (fun b _ ↦ hGc (h.field _ _)) hH he, fun i hi ↦ ?_⟩
  have hk := hi.trans h.scale
  have hCJ := zero_lt_one.trans_le ρ.one_le_CJ
  have hp := ρ.ρ₀_pos i
  have hf := layerFactor_nonneg P.β_lt_one.le j i
  have hc := h.nonneg
  have hγ : (ρ.scaledBy P.β j θc).size i ≤ 1 / 2 := by
    have hl := (mul_le_of_le_one_left hf (h.le.trans h.le_one)).trans
      (layerFactor_le_one P.β_pos.le j i)
    rw [EvaluationRadii.scaledBy, LayerBounds.explicit_size]
    exact (div_le_self (by positivity) ρ.one_le_CJ).trans
      ((mul_le_of_le_one_left hp.le hl).trans ((h.radius_le hi).trans (by norm_num)))
  refine (SecondEntryForms.isOfSizeOn_undoMove hGc h.field hH he (hsize i hi) hk P.βd_pos.le
    P.βd_lt_one.le (by rw [EvaluationRadii.scaledBy, LayerBounds.explicit_size]; positivity)
    hγ (h.allowance_nonneg i) (h.allowance_small hi).2
    (t := 1 / (512 * Real.sqrt N)) (by positivity) ?_ (fun _ hx ↦ h.corner hi hx)
    (fun _ hx ↦ (h.unit_le hi hx le_rfl (by omega)).2)).mono_const ?_
  · have : 0 < Real.sqrt N := Real.sqrt_pos.2 (by
      exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N))
    gcongr
    norm_num
  · simp only [EvaluationRadii.scaledBy, LayerBounds.explicit_size]
    rw [le_div_iff₀ hCJ, add_mul, div_mul_cancel₀ _ hCJ.ne']
    linarith [h.allowance_le i]

end LastTestMove

/-- **Core `lem:last-test-background`(ii)**. Transfer (E1), (E2) and a single triple
for the current from the background `V` at radii `θc ρ` to the field `U` of the last
test at `θb ρ`, as required in `prop:membership-chain`(c). -/
theorem last_test_background (h : LastTestMove P ρ 𝔖 Ω j X θc θb ε U V w H)
    (hGc : G.carrier ≤ G.complexified)
    (hp : HasLayerPlaquettes C Ω j X (ρ.scaledBy P.β j θc) V)
    (hg : HasLayerGauges C G P.Br Ω j X (ρ.scaledBy P.β j θc).box V)
    (hf : HasLayerCurrent P Ω j X (ρ.scaledBy P.β j θc) V F) :
    HasLayerPlaquettes C Ω j X (ρ.scaledBy P.β j θb) U ∧
      HasLayerGauges C G P.Br Ω j X (ρ.scaledBy P.β j θb).box U ∧
      ∃ Fh, HasLayerCurrent P Ω j X (ρ.scaledBy P.β j θb) U Fh :=
  ⟨h.plaquettes hp, h.gauges hg, _, h.currentForms hGc hf⟩

end CoreLean.WilsonLoop
