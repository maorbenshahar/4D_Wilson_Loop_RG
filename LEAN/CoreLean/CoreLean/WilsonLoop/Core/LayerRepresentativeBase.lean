module

public import CoreLean.WilsonLoop.Core.FrameBaseGauge
public import CoreLean.WilsonLoop.Core.LayerWeightedData
public import CoreLean.WilsonLoop.Core.SupportFieldDecay

/-!
# The first representative of the chain in one setting

Let `U` be a minimal configuration on a large support, and `W_B = e^{ia₀𝓗(𝔟_B)}U` its background
field at rows `B` which are small only in the weighted sense of `eq:layer-weighted-data`, layer by
layer.  This file proves the condition (iii) of Core `def:chain-base` for `W_B` over `U` in one
setting (`lem:layer-representative`).

## Main definitions

* `DomainSeq.layerPolydiscC`, `DomainSeq.layerPolydisc`: the rows in `𝔤^c`, and in `𝔤`, of a
  polydisc which satisfy `eq:layer-weighted-data`.
* `MinimiserConstants.HasLayerBases`: the conditions of `def:chain-base` in one setting, with the
  constant `K(t + β_n)`.

## Main statements

* `eq_zero_of_forall_real_of_solid`: a holomorphic function on a set of rows given by conditions on
  the norms of the single rows vanishes if it vanishes at the real rows of the set.
* `DomainSeq.HasBackgroundDecay.hasFormBounds_of_layerWeightedLE`: the bounds of the background
  field in the units of a coarser sequence of domains ("The field in the layers").
* **`MinimiserConstants.exists_hasLayerBases`**: `HasLayerBases` holds, with a constant which is
  chosen before the scales, the sequences, the data and the rows.

## Implementation notes

* **The identity `W_B = U_{Y'}(𝖵_{W_B})^{g₀}`.**  At real rows it is that of
  `lem:reference-field`(ii).  It extends to the complex rows of the set, on which both sides are
  holomorphic.  The Core uses the complex case of `lem:minimiser-function` instead.
* **Two kinds of smallness.**  The rows are bounded by `C_d ε_B` on all bonds, and this enters the
  transformation `w_B`, a global object.  The Core makes `a^v_1` smaller if necessary; here `C'_d`
  is large, as in `MinimiserConstants.eventually_hasSupportMovedMinimiser`.  The conditions which
  involve the polydisc of the setting use the numbers `β_i` only.
* **The size of `g₀`** is that of the form on the block
  (`LocalisedSetting.exists_norm_gauge_sub_one_le_of_block`), at a centre with a smaller polydisc:
  the transformation does not depend on the centre.

## References

* Core `lem:layer-representative`, `def:chain-base`, `eq:layer-weighted-data`, `eq:base`,
  `lem:reference-field`(ii), `lem:minimiser-function`, `thm:background-field`(iv).
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open SmallFieldBlocks SupportField RetainedVariational SequenceIndex PairConcrete WalkLocal

variable {N : ℕ} {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-! ### Holomorphic functions on a set of rows -/

/-- **A holomorphic function on a set of rows is determined by its values at the real rows** (the
argument of `eqOn_zero_rowPolydiscC`, Core `lem:reference-field`(ii)), for a set `P` of rows in
`𝔤^c` which contains with `B` all rows `B'` with `‖B'(c)‖ ≤ ‖B(c)‖` at every `c`: it contains the
polydisc of the radii `‖B(c)‖`, which is the image of a polydisc with one radius under a linear
map. -/
theorem eq_zero_of_forall_real_of_solid [NeZero N] (hG : G.LieInput) {ι F : Type*} [Fintype ι]
    [NormedAddCommGroup F] [NormedSpace ℂ F] {P : Set (ι → Mat)}
    (hPC : ∀ B ∈ P, ∀ c, B c ∈ G.lieC)
    (hP : ∀ B ∈ P, ∀ B' : ι → Mat, (∀ c, B' c ∈ G.lieC) → (∀ c, ‖B' c‖ ≤ ‖B c‖) → B' ∈ P)
    {f : (ι → Mat) → F} (hf : AnalyticOnNhd ℂ f P)
    (h : ∀ B ∈ P, (∀ c, B c ∈ G.lie) → f B = 0) {B : ι → Mat} (hB : B ∈ P) : f B = 0 := by
  set Φ : (ι → Mat) →L[ℂ] (ι → Mat) :=
    ContinuousLinearMap.pi fun c ↦ ((‖B c‖ : ℝ) : ℂ) • ContinuousLinearMap.proj c with hΦ
  have hΦa (B' : ι → Mat) (c : ι) : Φ B' c = ((‖B c‖ : ℝ) : ℂ) • B' c := rfl
  have hmem (B' : ι → Mat) (hB' : B' ∈ rowPolydiscC G ι 1) : Φ B' ∈ P := by
    refine hP B hB _ (fun c ↦ (G.lieCSubmodule hG).smul_mem _ (hB'.1 c)) fun c ↦ ?_
    rw [hΦa, norm_smul, Complex.norm_real, norm_norm]
    exact mul_le_of_le_one_right (norm_nonneg _) ((norm_le_pi_norm B' c).trans hB'.2)
  have key := eqOn_zero_rowPolydiscC (r := 1) hG (f := f ∘ Φ)
    (fun B' hB' ↦ (hf _ (hmem B' hB')).comp (Φ.analyticAt B')) fun B' hB' ↦
      h _ (hmem B' (rowPolydisc_subset_rowPolydiscC hB')) fun c ↦ by
        rw [hΦa, Complex.coe_smul]
        exact G.smul_mem_lie (hB'.1 c) _
  have hB₁ : (fun c ↦ ((‖B c‖ : ℝ) : ℂ)⁻¹ • B c) ∈ rowPolydiscC G ι 1 := by
    refine ⟨fun c ↦ (G.lieCSubmodule hG).smul_mem _ (hPC B hB c),
      (pi_norm_le_iff_of_nonneg zero_le_one).2 fun c ↦ ?_⟩
    rw [norm_smul, norm_inv, Complex.norm_real, norm_norm]
    exact inv_mul_le_one
  have hB₂ : Φ (fun c ↦ ((‖B c‖ : ℝ) : ℂ)⁻¹ • B c) = B := by
    funext c
    rcases eq_or_ne (B c) 0 with h0 | h0
    · simp [hΦa, h0]
    · rw [hΦa, smul_smul, mul_inv_cancel₀ (by simpa using h0), one_smul]
  simpa [hB₂] using key hB₁

/-! ### Rows which are small layer by layer -/

namespace DomainSeq

variable {S : Scales} {e R : ℕ} {he : e ≤ S.mT} [NeZero R]

/-- **The rows in `𝔤^c` of `lem:layer-representative`** (Core): `‖B(c)‖ ≤ ρ` for all bonds `c`, and
`eq:layer-weighted-data` with the numbers `σ` and `β_0, …, β_n` at the points whose blocks contain a
site of `Y`. -/
def layerPolydiscC (G : GaugeGroup N) (D : DomainSeq S e he R) (Y : Finset (Site S.size)) (δ : ℝ)
    (n : ℕ) (σ : ℝ) (β : ℕ → ℝ) (ρ : ℝ) : Set (LBond D.toSeqDom → Mat) :=
  {B ∈ rowPolydiscC G _ ρ | D.LayerWeightedLE Y δ B n σ β}

/-- The rows in `𝔤` of `layerPolydiscC`. -/
def layerPolydisc (G : GaugeGroup N) (D : DomainSeq S e he R) (Y : Finset (Site S.size)) (δ : ℝ)
    (n : ℕ) (σ : ℝ) (β : ℕ → ℝ) (ρ : ℝ) : Set (LBond D.toSeqDom → Mat) :=
  {B ∈ rowPolydisc G _ ρ | D.LayerWeightedLE Y δ B n σ β}

variable {D : DomainSeq S e he R} {Y : Finset (Site S.size)} {δ σ ρ : ℝ} {n : ℕ} {β : ℕ → ℝ}

theorem layerPolydisc_subset_layerPolydiscC :
    layerPolydisc G D Y δ n σ β ρ ⊆ layerPolydiscC G D Y δ n σ β ρ :=
  fun _ hB ↦ ⟨rowPolydisc_subset_rowPolydiscC hB.1, hB.2⟩

/-- `eq:layer-weighted-data` passes to rows with smaller norms. -/
theorem LayerWeightedLE.of_norm_le {b b' : LBond D.toSeqDom → Mat}
    (h : D.LayerWeightedLE Y δ b n σ β) (hb : ∀ c, ‖b' c‖ ≤ ‖b c‖) :
    D.LayerWeightedLE Y δ b' n σ β := by
  have key (y) : weightedSup D.toSeqDom δ b' y ≤ weightedSup D.toSeqDom δ b y :=
    Real.iSup_le (fun c ↦ (mul_le_mul_of_nonneg_left (hb c) (Real.exp_pos _).le).trans
      (exp_mul_norm_le_weightedSup c)) (Real.iSup_nonneg fun c ↦ by positivity)
  exact fun x hx ↦ ⟨(key _).trans (h x hx).1, fun i hi ↦
    (mul_le_mul_of_nonneg_left (key _) (by positivity)).trans ((h x hx).2 i hi)⟩

/-- The holomorphic functions on `layerPolydiscC` are determined by their values at the rows in
`𝔤`. -/
theorem eq_zero_of_mem_layerPolydiscC [NeZero N] (hG : G.LieInput) {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℂ F] {f : (LBond D.toSeqDom → Mat) → F}
    (hf : AnalyticOnNhd ℂ f (layerPolydiscC G D Y δ n σ β ρ))
    (h : ∀ B ∈ layerPolydisc G D Y δ n σ β ρ, f B = 0) {B : LBond D.toSeqDom → Mat}
    (hB : B ∈ layerPolydiscC G D Y δ n σ β ρ) : f B = 0 := by
  refine eq_zero_of_forall_real_of_solid (P := layerPolydiscC G D Y δ n σ β ρ) hG
    (fun B hB ↦ hB.1.1) (fun B hB B' hB' hn ↦ ?_) hf
    (fun B hB hr ↦ h B ⟨⟨hr, hB.1.2⟩, hB.2⟩) hB
  exact ⟨⟨hB', (pi_norm_le_iff_of_nonneg ((norm_nonneg B).trans hB.1.2)).2 fun c ↦
    (hn c).trans ((norm_le_pi_norm B c).trans hB.1.2)⟩, hB.2.of_norm_le hn⟩

/-- **The field in the layers, in the units of a coarser sequence** (Core,
`lem:layer-representative`, "The field in the layers" and "The three conditions of a base"): at a
site `z` whose layer in `D₁` has an index `i ≤ min {n, j}`, `j` the index of its layer in `D`, the
form `𝓗(𝔟_B)` has the four bounds in the unit `a_i` with the constant `8 C c₁(½, δ/2) β_n`.  In the
unit `a_j` they are at most `8 C c₁(½, δ/2) Σ_B(y)`, and each carries at least one power of its
unit. -/
theorem HasBackgroundDecay.hasFormBounds_of_layerWeightedLE [NeZero N] {hG : G.LieInput}
    {W : Finset (Site S.size)} {V : Data G S} {U : GField G S.size} {B₆ C a₀v : ℝ}
    (h : D.HasBackgroundDecay hG W V U ρ B₆ δ C)
    (hb : D.IsSupportBackgroundBase hG W a₀v V U ρ B₆) (hδ : 0 < δ) (hC : 0 ≤ C)
    (hRM : S.L ≤ R * S.L ^ e) (hr1 : summationR1 S.L (1 / 2) (δ / 2) ≤ ((R * S.L ^ e : ℕ) : ℝ))
    {B : LBond D.toSeqDom → Mat} (hB : B ∈ layerPolydiscC G D Y δ n σ β ρ)
    (hβ₀ : 0 ≤ β n) (hβ : ∀ i ≤ n, β i ≤ β n) {z : Site S.size} (hz : z ∈ Y) {i : ℕ} (hi : i ≤ n)
    (hij : i ≤ D.toDomSeq.sc z) :
    HasFormBounds U.toConfig (D.backgroundForm hG W V U ρ B₆ B) (S.spacing i)
      (8 * C * summationC1 S.L (1 / 2) (δ / 2) * β n) z := by
  have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast S.L_pos
  set t : ℝ := (S.L : ℝ) ^ (D.toDomSeq.sc z - i)
  have ht : 1 ≤ t := one_le_pow₀ hL
  have hsum := ((hB.2 z hz).2 i (le_min hi hij)).trans (hβ i hi)
  rw [inv_mul_le_iff₀ (by positivity)] at hsum
  have hf := h.comparisonFieldSize_backgroundForm_le hb hδ hC hRM hr1 hB.1 (by positivity)
    ((rowGrowthLE_iff_weightedSup_le (by positivity)).2 hsum)
  have hs : S.spacing (D.toDomSeq.sc z) = t * S.spacing i := by
    rw [S.spacing_eq_pow_mul (D.toDomSeq.sc z), S.spacing_eq_pow_mul i, ← mul_assoc, ← pow_add,
      Nat.sub_add_cancel hij]
  rw [hs, mul_left_comm] at hf
  have := S.spacing_pos i
  exact (hasFormBounds_of_comparisonFieldSize_le (by positivity) hf).div_unit this.le ht

/-! ### The representation by the localised minimiser -/

/-- **The moved minimiser is a transform of the localised minimiser, from bounds in the setting**
(Core `lem:layer-representative`, "The transformation"; `lem:reference-field`(ii),
`lem:minimiser-function`(iii)): there are `c > 0` and `K ≥ 1`, depending on `G`, `r_G` and `L` only,
with the following property.  Let `U` be the minimal configuration of `D` in the axial gauge for
data regular with a small constant `ε`, and a reference field with a small constant `t` of a setting
whose localised sequence has smaller domains, with a centre `Z`.  Let `P` be a set of rows `B` in
the polydisc of the background field with `2‖B‖ ≤ ε` and `K B₆‖B‖ ≤ c`, on which holomorphic
functions are determined by their values on a set `sℝ` of rows in `𝔤`.  If `W_B = e^{ia₀𝓗(𝔟_B)}U`
satisfies `eq:base` in the setting with the constant `τ₀`, and `b(x)‖𝓗(𝔟_B)(x)‖ ≤ m` on `Y'` with
a small number `m`, then `W_B = U_{Y'}(𝖵_{W_B})^{g₀}` with the transformation
`g₀(x) = w_B(x)⁻¹w_B(x')`, which is holomorphic in `B`.  The smallness of `m`, and not that of the
rows, is compared with the polydisc of the centre. -/
theorem IsSupportBackgroundBase.exists_isFlowBase [NeZero N] [CompactSpace G.carrier] {r : ℝ}
    (hr : G.IsLogRadius r) (hG : G.LieInput) (L : ℕ) :
    ∃ c K : ℝ, 0 < c ∧ 1 ≤ K ∧ ∀ {S : Scales}, S.L = L → 2 ≤ S.mT → ∀ {e : ℕ} {he : e ≤ S.mT}
      {R : ℕ} [NeZero R] {D : DomainSeq S e he R} {eM₁ : ℕ} {heM₁ : eM₁ ≤ S.mT + S.k} {R₂ : ℕ}
      (W : D.Support eM₁ heM₁ R₂), 1 ≤ eM₁ → 5 < R₂ → ∀ {ν : FlowNumbers} {B₃ : ℝ}, 0 ≤ B₃ →
      D.MinimiserUniquenessHyp hr W.sites hG ν.a₀v ν.a₁v B₃ → D.HasCollar W.sites →
      ∀ {e₁ e' R₁ R' : ℕ} [NeZero R'] {he₁ : e₁ ≤ S.mT} {he' : e' ≤ S.mT}
      {𝔖 : LocalisedSetting he₁ R₁ he' R'},
      𝔖.D'.MinimiserUniquenessHyp hr 𝔖.Y hG ν.a₀v ν.a₁v B₃ → 𝔖.D'.HasCollar 𝔖.Y →
      𝔖.Y ⊆ W.sites → (∀ j, 𝔖.D'.Ω j ⊆ D.Ω j) →
      ∀ {V : Data G S} {U : GField G S.size} {ρ B₆ ε : ℝ}, 0 ≤ ε → ε ≤ c → B₃ * ε ≤ c →
      K * ε ≤ ν.a₁v → K * (B₃ * ε) ≤ ν.a₁v → IsRegularData hr D W.sites V ε →
      restrict W.sites U =
        axialMinimiser hr D W.sites hG (TransportRule.mean S hr hG) ν.a₀v ν.a₁v V →
      D.IsSupportBackgroundBase hG W.sites ν.a₀v V U ρ B₆ → ∀ {t : ℝ},
      IsReferenceField 𝔖 hG t (restrict 𝔖.X U) → 0 ≤ t → t ≤ c →
      B₃ * (2 * ((L : ℝ) ^ 2 * t)) ≤ c → 2 * ((L : ℝ) ^ 2 * t) ≤ ν.a₁v →
      ∀ {Z : MinimiserCentre G S}, 𝔖.IsReferenceCentre hr hG ν (restrict 𝔖.X U) Z →
      0 ≤ Z.bound → ∀ {P sℝ : Set (LBond D.toSeqDom → Matrix (Fin N) (Fin N) ℂ)},
      P ⊆ rowPolydiscC G _ ρ → sℝ ⊆ P → sℝ ⊆ rowPolydisc G _ ρ →
      (∀ f : (LBond D.toSeqDom → Matrix (Fin N) (Fin N) ℂ) → Matrix (Fin N) (Fin N) ℂ,
        AnalyticOnNhd ℂ f P → (∀ B ∈ sℝ, f B = 0) → ∀ B ∈ P, f B = 0) →
      (∀ B ∈ P, 2 * ‖B‖ ≤ ε) → (∀ B ∈ P, K * (B₆ * ‖B‖) ≤ c) → ∀ {τ₀ m : ℝ},
      (∀ B ∈ P, IsBaseRep 𝔖 hG ν.βd τ₀ ((restrict 𝔖.X U).extend 1).toConfig
        (D.backgroundForm hG W.sites V U ρ B₆ B)
        (expMul (S.spacing 0 : ℂ) (D.backgroundForm hG W.sites V U ρ B₆ B) U.toConfig)) →
      (∀ B ∈ P, ∀ x ∈ 𝔖.Y, ∀ μ,
        𝔖.D'.spacingAt x * ‖D.backgroundForm hG W.sites V U ρ B₆ B μ x‖ ≤ m) →
      0 ≤ m → m ≤ c → K * m ≤ Z.radius → Z.bound * (K * m) ≤ c →
      (∀ x, AnalyticOnNhd ℂ (fun B ↦ ((𝔖.D'.centreGauge (D.moveGauge
        (D.backgroundForm hG W.sites V U ρ B₆ B) U.toConfig) x : (Matrix (Fin N) (Fin N) ℂ)ˣ) :
          Matrix (Fin N) (Fin N) ℂ)) P) ∧
      ∀ B ∈ P, 𝔖.IsFlowBase hG ν (restrict 𝔖.X U) Z τ₀
        ⟨expMul (S.spacing 0 : ℂ) (D.backgroundForm hG W.sites V U ρ B₆ B) U.toConfig,
          D.backgroundForm hG W.sites V U ρ B₆ B,
          𝔖.D'.centreGauge (D.moveGauge (D.backgroundForm hG W.sites V U ρ B₆ B) U.toConfig)⟩ := by
  obtain ⟨c₁, C₁, hc₁, hC₁, h₁⟩ := exists_eqOnBondsIn_gauge_minimiserAt (G := G) hr hG L
  obtain ⟨c₂, C₂, hc₂, hC₂, h₂⟩ := exists_centreGauge_near (G := G) hG L
  obtain ⟨c₃, K₃, hc₃, hK₃, h₃⟩ :=
    LocalisedSetting.exists_isMinimiserAtDefined_of_isBaseRep (G := G) hr hG L
  obtain ⟨c₄, hc₄, h₄⟩ := exists_analyticAt_moveGauge (G := G) hG L
  refine ⟨min (min c₁ (1 / 4)) (min c₂ (min c₃ c₄)), max C₁ (max C₂ K₃), by positivity,
    hC₁.trans (le_max_left _ _), ?_⟩
  intro S hSL hmT e he R _ D eM₁ heM₁ R₂ W heM hR₂ ν B₃ hB₃ H hW e₁ e' R₁ R' _ he₁ he' 𝔖 H' hY hYW
    hsub V U ρ B₆ ε hε hεc hBε hKε hKBε hV hU hbase t href ht htc hBt hta Z hZ hB₆ P sℝ hP hsP hsℝ
    hdet hPε hPK τ₀ m hrep hsize hm hmc hKm hBKm
  simp only [le_min_iff] at hεc hBε htc hBt hmc hBKm hPK
  subst hSL
  have hK₁ : C₁ ≤ max C₁ (max C₂ K₃) := le_max_left _ _
  have hK₂ : C₂ ≤ max C₁ (max C₂ K₃) := (le_max_left _ _).trans (le_max_right _ _)
  have hK₄ : K₃ ≤ max C₁ (max C₂ K₃) := (le_max_right _ _).trans (le_max_right _ _)
  have hα := mul_nonneg hB₃ hε
  have hεa : ε ≤ ν.a₁v := (le_mul_of_one_le_left hε (hC₁.trans hK₁)).trans hKε
  have hreg : restrict W.sites U ∈ regularFields D W.sites hG (B₃ * ε) := by
    rw [hU]
    exact H.axialMinimiser_mem_regularFields _ hε hεa hV
  set F := D.backgroundForm hG W.sites V U ρ B₆ with hFdef
  have hn₀ {B : LBond D.toSeqDom → Mat} (hB : B ∈ P) : 0 ≤ B₆ * ‖B‖ :=
    (mul_nonneg (D.spacingAt_pos 0).le (norm_nonneg _)).trans
      (hbase.spacingAt_mul_norm_backgroundForm_le (hP hB) 0 0)
  have hone : 1 ≤ max C₁ (max C₂ K₃) := hC₁.trans hK₁
  have hrow {B : LBond D.toSeqDom → Mat} (hB : B ∈ P) :=
    (le_mul_of_one_le_left (hn₀ hB) hone)
  have hw {B : LBond D.toSeqDom → Mat} (hB : B ∈ P) := h₄ rfl H.two_mul_L_le hW hbase hα
    hBε.2.2.2 hreg (hP hB) ((hrow hB).trans (hPK B hB).2.2.2)
  have hnear {B : LBond D.toSeqDom → Mat} (hB : B ∈ P) := h₂ rfl hmT H.two_mul_L_le hW hbase hα
    hBε.2.1 hreg (hP hB) ((hrow hB).trans (hPK B hB).2.1) 𝔖.D'
  have hg {B : LBond D.toSeqDom → Mat} (hB : B ∈ P) (y : Site S.size) :
      ‖((𝔖.D'.centreGauge (D.moveGauge (F B) U.toConfig) y : GLN) : Mat) - 1‖ ≤ 1 / 4 :=
    (hnear hB y).2.trans ((mul_le_mul_of_nonneg_right hK₂ (hn₀ hB)).trans (hPK B hB).1.2)
  have hdef {B : LBond D.toSeqDom → Mat} (hB : B ∈ P) := h₃ rfl hmT H' hY href ht htc.2.2.1
    hBt.2.2.1 hta hZ hB₆ ((hrep B hB).eq.mono 𝔖.Y_subset_X)
    (fun b hb ↦ (hrep B hB).form_mem b (bondsIn_mono 𝔖.Y_subset_X hb))
    (fun b hb ↦ hsize B hB b.2 (mem_bondsIn.1 hb).1 b.1) hm hmc.2.2.1
    ((mul_le_mul_of_nonneg_right hK₄ hm).trans hKm)
    ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hK₄ hm) hB₆).trans hBKm.2.2.1)
  have hgan (x : Site S.size) : AnalyticOnNhd ℂ (fun B ↦
      ((𝔖.D'.centreGauge (D.moveGauge (F B) U.toConfig) x : GLN) : Mat)) P :=
    fun B hB ↦ analyticAt_centreGauge (hw hB) x
  refine ⟨hgan, fun B hB ↦ ⟨hrep B hB, (hdef hB).2, ?_, fun y _ ↦ (hnear hB y).1,
    fun y _ ↦ by simp, fun y _ X ↦ by
      simpa using norm_Ad_mul_le_two (hg hB y) (one_mem G.carrier) X⟩⟩
  have hMan (b : Fin 4 × Site S.size) : AnalyticOnNhd ℂ (fun B ↦
      (expMul (S.spacing 0 : ℂ) (F B) U.toConfig b.1 b.2 : Mat)) P :=
    fun B hB ↦ hbase.analyticAt_expMul_backgroundForm (hP hB) b.1 b.2
  exact eqOnBondsIn_gauge_minimiserAt_of_analyticOnNhd hdet hY.Ω_one_subset (fun b _ ↦ hMan b)
    (fun _ _ _ _ _ d _ ↦ hMan d) (fun y _ ↦ hgan y) (fun B hB ↦ (hdef hB).1)
    (fun B hB ↦ (hdef hB).2) (fun B hB ↦ h₁ rfl W heM hR₂ H hW H' hY hYW hsub hB₃ hε hεc.1.1
      hBε.1.1 ((mul_le_mul_of_nonneg_right hK₁ hε).trans hKε)
      ((mul_le_mul_of_nonneg_right hK₁ hα).trans hKBε) hV hU hbase hZ.toIsRegularCentre (hsℝ hB)
      (hPε B (hsP hB)) (hdef (hsP hB)).2) hB

end DomainSeq

/-! ### The conditions of a base in one setting -/

namespace MinimiserConstants

variable [NeZero N] [CompactSpace G.carrier] {r : ℝ} {L : ℕ}

/-- **The conditions of a base in one setting, from bounds of the form** (Core
`lem:layer-representative`, "The three conditions of a base" and "The transformation"): there are
`c > 0` and `K_c ≥ 1`, depending on `G`, `r_G` and `L` only, with the following property.  Let `U`
be the minimal configuration in the axial gauge of a sequence `D` on a support, for data regular
with a constant `ε_B`, and a reference field with the constant `t` of a setting whose domains lie in
those of `D` on its set `X`.  Let `P` be a set of rows in `𝔤^c`, small against `c`, on which
holomorphic functions are determined by their values on a set `sℝ` of rows in `𝔤`.  If the form
`𝓗(𝔟_B)` has the four bounds with the constant `m` at the sites of `X`, in the units of the setting,
then `U` and `e^{ia₀𝓗(𝔟_B)}U` satisfy the conditions of `def:chain-base` in the setting with `t` and
a multiple of `t + m`.  The numbers `t` and `m` are small against `c` and against a polydisc of
radius `C_d ε₁`, which may be smaller than that of the centre. -/
theorem exists_isChainBaseAt [ConnectedSpace G.carrier] (hr : G.IsLogRadius r) (hG : G.LieInput)
    (L : ℕ) :
    ∃ c Kc : ℝ, 0 < c ∧ 1 ≤ Kc ∧ ∀ {K : MinimiserConstants G r L}, K.IsMinimalOrbit hr hG →
      K.a₀v ≤ c → ∀ {Kd : BackgroundFieldNumbers}, HasSupportMovedMinimiser K hr hG Kd →
      ∀ {S : Scales}, S.L = L → 2 ≤ S.mT → ∀ {e₁ eMc : ℕ} {he₁ : e₁ ≤ S.mT} {hc : eMc ≤ S.mT}
      {𝔖 : LocalisedSetting he₁ 27 hc 27}, 1 ≤ e₁ → L * K.R₂ * K.M₁ ≤ L ^ eMc →
      (∃ h, 𝔖.IsSupport K.eM₁ h K.R₂) → ∀ {e R : ℕ} [NeZero R] {he : e ≤ S.mT}
      {D : DomainSeq S e he R}, eMc ≤ e → 27 ≤ R → ∀ {h} (W : D.Support K.eM₁ h K.R₂),
      𝔖.X ⊆ W.sites → (∀ i, 𝔖.D.Ω i ∩ 𝔖.X ⊆ D.Ω i) → ∀ {V : Data G S} {U : GField G S.size}
      {εB ε : ℝ}, 0 ≤ εB → Kd.Cd' * εB ≤ K.a₁v → IsRegularData hr D W.sites V εB →
      restrict W.sites U =
        axialMinimiser hr D W.sites hG (TransportRule.mean S hr hG) K.a₀v K.a₁v V →
      εB ≤ ε → ε ≤ c → K.B₃ * ε ≤ c → Kc * ε ≤ K.a₁v → Kc * (K.B₃ * ε) ≤ K.a₁v →
      ∀ {ν : FlowNumbers}, ν.a₀v = K.a₀v → ν.a₁v = K.a₁v → ν.bound = Kd.B₆ →
      0 < (1 + ν.βd) / 2 → (1 + ν.βd) / 2 < 1 → ∀ {εc ε₁ : ℝ}, Kd.Cd' * εc ≤ K.a₁v →
      ν.radius ≤ Kd.Cd * εc → 0 ≤ ε₁ → ε₁ ≤ εc → Kd.B₆ * (Kd.Cd * ε₁) ≤ c → ∀ {t m : ℝ}, 0 ≤ t →
      IsReferenceField 𝔖 hG t (restrict 𝔖.X U) →
      (∀ x ∈ 𝔖.X, ∀ m < 𝔖.D.toDomSeq.sc x, (TransportRule.mean S hr hG).chainStep hr
        ((restrict 𝔖.X U).extend 1) m x = 1) →
      t ≤ c → K.B₃ * (2 * ((L : ℝ) ^ 2 * t)) ≤ c → 2 * ((L : ℝ) ^ 2 * t) ≤ ε₁ →
      0 ≤ m → m ≤ c → Kc * m ≤ Kd.Cd * ε₁ →
      ∀ {P sℝ : Set (LBond D.toSeqDom → Matrix (Fin N) (Fin N) ℂ)},
      P ⊆ rowPolydiscC G _ (Kd.Cd * εB) → sℝ ⊆ P → sℝ ⊆ rowPolydisc G _ (Kd.Cd * εB) →
      (∀ f : (LBond D.toSeqDom → Matrix (Fin N) (Fin N) ℂ) → Matrix (Fin N) (Fin N) ℂ,
        AnalyticOnNhd ℂ f P → (∀ B ∈ sℝ, f B = 0) → ∀ B ∈ P, f B = 0) →
      (∀ B ∈ P, 2 * ‖B‖ ≤ ε) → (∀ B ∈ P, Kc * (Kd.B₆ * ‖B‖) ≤ c) →
      (∀ B ∈ P, ∀ z ∈ 𝔖.X, HasFormBounds U.toConfig
        (D.backgroundForm hG W.sites V U (Kd.Cd * εB) Kd.B₆ B) (𝔖.D.spacingAt z) m z) →
      ∀ {τ : ℝ}, referenceBaseConst N L ((1 + ν.βd) / 2) * (t + m) ≤ τ → Kc * m ≤ τ →
      𝔖.IsChainBaseAt hr hG ν P sℝ U
        (D.backgroundForm hG W.sites V U (Kd.Cd * εB) Kd.B₆) t τ := by
  obtain ⟨c₁, K₁, hc₁, hK₁, h₁⟩ :=
    DomainSeq.IsSupportBackgroundBase.exists_isFlowBase (G := G) hr hG L
  obtain ⟨c₅, K₅, hc₅, hK₅, h₅⟩ :=
    LocalisedSetting.exists_norm_gauge_sub_one_le_of_block (G := G) hr hG L
  rcases Nat.eq_zero_or_pos L with hL | hL
  · exact ⟨1, 1, one_pos, le_rfl, fun {K} ↦ absurd K.L_pos (by omega)⟩
  have hL0 : (0 : ℝ) < L := Nat.cast_pos.2 hL
  have hN : (0 : ℝ) < N := Nat.cast_pos.2 (NeZero.pos N)
  have hcut : 0 < retainedVectorSchauderGaugeCutoff N := by
    rw [retainedVectorSchauderGaugeCutoff]
    positivity
  have hc₆ : 0 < regAvgSmallConst G r L := regAvgSmallConst_pos G hr.pos hL
  refine ⟨min (min c₁ c₅) (min (min (retainedVectorSchauderGaugeCutoff N)
    (regAvgSmallConst G r L / (L : ℝ) ^ 2)) (1 / (3 * (512 * (L : ℝ) ^ 3 * Real.sqrt N)))),
    max K₁ (max K₅ 2), by positivity, hK₁.trans (le_max_left _ _), ?_⟩
  intro K hK ha₀ Kd hS S hSL hmT e₁ eMc he₁ hc 𝔖 he₁' hMc hsupp e R _ he D hle hR heM₁ W hXW hΩ V U
    εB ε hεB hεBa hV hU hεBε hεc hBε hKε hKBε ν hν₀ hν₁ hνb hβ₀ hβ₁ εc ε₁ hεca hνr hε₁ hε₁εc hBr t m
    ht href hax htc hBt htL hm hmc hKm P sℝ hP hsP hsℝ hdet hPε hPK hF τ hτ hτm
  subst hSL
  simp only [le_min_iff] at ha₀ hεc hBε hBr htc hBt hmc hPK
  have hk₁ : K₁ ≤ max K₁ (max K₅ 2) := le_max_left _ _
  have hk₅ : K₅ ≤ max K₁ (max K₅ 2) := (le_max_left _ _).trans (le_max_right _ _)
  have hk₂ : 2 ≤ max K₁ (max K₅ 2) := (le_max_right _ _).trans (le_max_right _ _)
  have hB₃ := K.B₃_nonneg
  have hB₀ := Kd.B₆_nonneg
  have hε : 0 ≤ ε := hεB.trans hεBε
  -- the hypotheses of `thm:minimiser` for the two sequences
  have hMc' : K.R₂ * K.M₁ ≤ S.L ^ eMc :=
    (Nat.le_mul_of_pos_left _ S.L_pos).trans (by rwa [← mul_assoc])
  have hMe := Nat.pow_le_pow_right S.L_pos hle
  have hfit := K.fits_of_mul_le_pow rfl hMc' hle (NeZero.pos R) D
  have H := hK.minimiserHyp hfit W
  have H' := hK.minimiserHyp_setting rfl hMc' hsupp
  have hYW : 𝔖.Y ⊆ W.sites := 𝔖.Y_subset_X.trans hXW
  have hsub (i : ℕ) : 𝔖.D'.Ω i ⊆ D.Ω i := by
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · rw [D.Ω_zero]
      exact subset_univ _
    · exact fun x hx ↦ hΩ i (mem_inter.2 ⟨𝔖.Ω_subset i hx,
        𝔖.Y_subset_X (H'.hasCollar.Ω_one_subset (𝔖.D'.Ω_anti hi hx))⟩)
  have hε' := Kd.le_of_Cd'_mul_le hεB hεBa
  have hbase := hS D hfit heM₁ W (hMc.trans hMe) hR V _ εB hεB hεBa hV (by
    rw [hU]
    exact H.isMinimal_axialMinimiser _ (hV.mono hε')) U rfl
  -- `U` is the minimal configuration of the setting for its averages
  have hdata : IsRegularData hr 𝔖.D' 𝔖.Y (Data.averages hr U) (2 * ((S.L : ℝ) ^ 2 * t)) :=
    href.isRegularData_averages ht ((le_div_iff₀' (by positivity)).1 htc.2.1.2) H'.two_mul_L_le
      (fun _ ↦ subset_rfl) 𝔖.Y_subset_X H'.hasCollar
  have hε₁a : Kd.Cd' * ε₁ ≤ K.a₁v :=
    (mul_le_mul_of_nonneg_left hε₁εc Kd.Cd'_pos.le).trans hεca
  have hta := htL.trans (Kd.le_of_Cd'_mul_le hε₁ hε₁a)
  have hUmin := H.restrict_eq_axialMinimiser_averages H.hasCollar H'.toMinimiserUniquenessHyp
    H'.hasCollar hYW hsub (hV.mono hε') hU (hdata.mono hta)
  have hrep (B : LBond D.toSeqDom → Mat) (hB : B ∈ P) :=
    href.isBaseRep_expMul G.carrier_le_complexified hmT
      (Nat.mul_le_mul (by norm_num) (Nat.le_self_pow (by omega) _)) hβ₀ hβ₁ htc.2.1.1
      (fun b _ ↦ hbase.backgroundForm_mem_lieC (hP hB) _ _) (hF B hB) hm (by
        have h := (le_div_iff₀ (by positivity)).1 htc.2.2
        have h' := (le_div_iff₀ (by positivity)).1 hmc.2.2
        nlinarith)
  have hsize (B : LBond D.toSeqDom → Mat) (hB : B ∈ P) (y : Site S.size) (hy : y ∈ 𝔖.Y)
      (μ : Fin 4) : 𝔖.D'.spacingAt y *
        ‖D.backgroundForm hG W.sites V U (Kd.Cd * εB) Kd.B₆ B μ y‖ ≤ m :=
    (mul_le_mul_of_nonneg_right (𝔖.spacingAt_le y) (norm_nonneg _)).trans
      ((hF B hB y (𝔖.Y_subset_X hy)).norm_le μ)
  -- the representation, about a centre with any polydisc
  have flow {ν' : FlowNumbers} (h₀ : ν'.a₀v = K.a₀v) (h₁' : ν'.a₁v = K.a₁v)
      (hb : ν'.bound = Kd.B₆) (hd : ν'.βd = ν.βd) {ε' : ℝ} (hε₁' : ε₁ ≤ ε')
      (hεa' : Kd.Cd' * ε' ≤ K.a₁v) (hr' : ν'.radius ≤ Kd.Cd * ε') :=
    have hZ := hK.isReferenceCentre_averages hS rfl hMc le_rfl hsupp (hε₁.trans hε₁') hεa' h₀
      h₁' hr' hb (hdata.mono (htL.trans hε₁')) hUmin
    And.intro hZ (h₁ rfl hmT W ((by norm_num : 1 ≤ 2).trans K.two_le_eM₁)
      (by have := K.twentyOne_mul_le_R₂; have := S.L_pos; omega) hB₃
      (by rw [h₀, h₁']; exact H.toMinimiserUniquenessHyp) H.hasCollar
      (by rw [h₀, h₁']; exact H'.toMinimiserUniquenessHyp) H'.hasCollar hYW hsub hε hεc.1.1
      hBε.1.1 (h₁' ▸ (mul_le_mul_of_nonneg_right hk₁ hε).trans hKε)
      (h₁' ▸ (mul_le_mul_of_nonneg_right hk₁ (mul_nonneg hB₃ hε)).trans hKBε) (hV.mono hεBε)
      (by rw [h₀, h₁']; exact hU) (h₀ ▸ hbase) href ht htc.1.1 hBt.1.1 (h₁' ▸ hta) hZ hB₀ hP hsP
      hsℝ hdet hPε (fun B hB ↦ (mul_le_mul_of_nonneg_right hk₁
        (mul_nonneg hB₀ (norm_nonneg B))).trans (hPK B hB).1.1)
      (hd ▸ hrep) hsize hm hmc.1.1
      ((mul_le_mul_of_nonneg_right hk₁ hm).trans
        (hKm.trans (mul_le_mul_of_nonneg_left hε₁' Kd.Cd_nonneg)))
      ((mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right hk₁ hm).trans hKm) hB₀).trans
        hBr.1.1))
  obtain ⟨hZ, hgan, hflow⟩ := flow (ε' := εc) hν₀ hν₁ hνb rfl hε₁εc hεca hνr
  obtain ⟨hZ₁, -, hflow₁⟩ := flow (ν' := { ν with radius := Kd.Cd * ε₁ }) hν₀ hν₁ hνb rfl le_rfl
    hε₁a le_rfl
  refine ⟨href, ⟨_, _, hZ, fun y _ ↦ hgan y, fun B hB y _ ↦ ?_, fun B hB ↦
    ⟨fun y hy ↦ ?_, { hflow B hB with isBaseRep := (hflow B hB).isBaseRep.mono hτ }⟩⟩,
    fun B hB y hy ↦ ?_⟩
  · exact mul_mem (inv_mem (hbase.moveGauge_backgroundForm_mem (hsℝ hB) y))
      (hbase.moveGauge_backgroundForm_mem (hsℝ hB) _)
  · refine (h₅ rfl 𝔖 { ν with radius := Kd.Cd * ε₁ } K.B₃ ?_ H'.hasCollar ?_ ?_ _ _ t _ _ href ht
      htc.1.2 hax hZ₁ hB₀ hBr.1.2 (hflow₁ B hB) y hy m hmc.1.2 fun z hz _ ↦ ?_).1.trans
        ((mul_le_mul_of_nonneg_right hk₅ hm).trans hτm)
    · simpa only [hν₀, hν₁] using H'.toMinimiserUniquenessHyp
    · exact hν₀ ▸ K.a₀v_pos.le
    · exact hν₀ ▸ ha₀.1.2
    · rw [← le_div_iff₀' (𝔖.D'.spacingAt_pos z)]
      exact (pi_norm_le_iff_of_nonneg (div_nonneg hm (𝔖.D'.spacingAt_pos z).le)).2 fun μ ↦
        (le_div_iff₀' (𝔖.D'.spacingAt_pos z)).2 (hsize B hB z hz μ)
  · exact ((hF B hB y hy).unitNorm_le (𝔖.D.spacingAt_pos y)).trans
      ((mul_le_mul_of_nonneg_right hk₂ hm).trans hτm)

/-- **`lem:layer-representative` in one setting of the chain** (Core), with the constant `K_lr`.
Let `U` be the minimal configuration in the axial gauge of a sequence `D` on a support, for data
regular with a constant `ε_B`, `C'_d ε_B ≤ a^v_1`, and let the domains of the given sequence of a
setting, which has no domain of an index above `n`, lie in those of `D` on the set `X` of the
setting.  If `U` is there a reference field with the constant `t` in the axial gauge, and
`K_lr(t + β_n + σ) ≤ 1`, then the restrictions of `U` and `e^{ia₀𝓗(𝔟_B)}U` satisfy the conditions of
`def:chain-base` in the setting with the constants `t` and `K_lr(t + β_n)`, for the rows `B` with
`‖B‖_∞ ≤ C_d ε_B` and `eq:layer-weighted-data` on `Y ⊇ X`. -/
def HasLayerBases (K : MinimiserConstants G r L) (hr : G.IsLogRadius r) (hG : G.LieInput)
    (Kd : BackgroundFieldNumbers) (ν : FlowNumbers) (eMc : ℕ) (Klr : ℝ) : Prop :=
  ∀ {S : Scales}, S.L = L → 2 ≤ S.mT → ∀ {e₁ : ℕ} {he₁ : e₁ ≤ S.mT} {hc : eMc ≤ S.mT}
    {𝔖 : LocalisedSetting he₁ 27 hc 27}, 1 ≤ e₁ → (∃ h, 𝔖.IsSupport K.eM₁ h K.R₂) →
    ∀ {n : ℕ}, 𝔖.D.Ω (n + 1) = ∅ →
    ∀ {e R : ℕ} [NeZero R] {he : e ≤ S.mT} {D : DomainSeq S e he R}, eMc ≤ e → 27 ≤ R →
    ∀ {h} (W : D.Support K.eM₁ h K.R₂) {Y : Finset (Site S.size)}, 𝔖.X ⊆ Y → Y ⊆ W.sites →
    (∀ i, 𝔖.D.Ω i ∩ 𝔖.X ⊆ D.Ω i) → ∀ {V : Data G S} {U : GField G S.size} {εB : ℝ}, 0 ≤ εB →
    Kd.Cd' * εB ≤ K.a₁v → IsRegularData hr D W.sites V εB →
    restrict W.sites U =
      axialMinimiser hr D W.sites hG (TransportRule.mean S hr hG) K.a₀v K.a₁v V →
    ∀ {t : ℝ}, 0 ≤ t → IsReferenceField 𝔖 hG t (restrict 𝔖.X U) →
    (∀ x ∈ 𝔖.X, ∀ m < 𝔖.D.toDomSeq.sc x, (TransportRule.mean S hr hG).chainStep hr
      ((restrict 𝔖.X U).extend 1) m x = 1) →
    ∀ {σ : ℝ} {β : ℕ → ℝ}, 0 ≤ σ → 0 ≤ β n → (∀ i ≤ n, β i ≤ β n) → Klr * (t + β n + σ) ≤ 1 →
    𝔖.IsChainBaseAt hr hG ν (D.layerPolydiscC G Y Kd.δ₂ n σ β (Kd.Cd * εB))
      (D.layerPolydisc G Y Kd.δ₂ n σ β (Kd.Cd * εB)) U
      (D.backgroundForm hG W.sites V U (Kd.Cd * εB) Kd.B₆) t (Klr * (t + β n))

/-- A large constant `c` turns `c x ≤ s` into `A x ≤ b`: the choice of the constants. -/
private theorem eventually_forall_mul_le {A b s : ℝ} (hA : 0 ≤ A) (hb : 0 < b) :
    ∀ᶠ c in Filter.atTop, ∀ x, c * x ≤ s → A * x ≤ b := by
  filter_upwards [Filter.eventually_ge_atTop (A * s / b), Filter.eventually_gt_atTop 0]
    with c hc hc₀ x hx
  refine le_of_mul_le_mul_left ?_ hc₀
  calc c * (A * x) = A * (c * x) := by ring
    _ ≤ A * s := by gcongr
    _ ≤ c * b := (div_le_iff₀ hb).1 hc

/-- **`lem:layer-representative` in one setting** (Core): the conditions (iii) of `def:chain-base`
for the background field over a minimal configuration, at rows which are small layer by layer.  The
number `a^v_0` is small, depending on `G`, `r_G` and `L`; `C'_d` is large, depending on the numbers
`K` and on bounds of `C_d` and `B₆`; and every large `K_lr` will do, depending on the numbers.  All
are chosen before the scales, the sequences, the data and the rows. -/
theorem exists_hasLayerBases [ConnectedSpace G.carrier] (hr : G.IsLogRadius r) (hG : G.LieInput)
    (L : ℕ) :
    ∃ c₀ > (0 : ℝ), ∀ {K : MinimiserConstants G r L}, K.IsMinimalOrbit hr hG → K.a₀v ≤ c₀ →
      ∀ Cd B₆ : ℝ, ∃ c' : ℝ, ∀ {Kd : BackgroundFieldNumbers}, Kd.Cd ≤ Cd → Kd.B₆ ≤ B₆ →
      c' ≤ Kd.Cd' → HasSupportMovedMinimiser K hr hG Kd → ∀ {C₀ : ℝ}, 0 ≤ C₀ →
      HasSupportFieldDecay K hr hG Kd C₀ → ∀ {eMc : ℕ}, L * K.R₂ * K.M₁ ≤ L ^ eMc →
      summationR1 L (1 / 2) (Kd.δ₂ / 2) ≤ ((L ^ eMc : ℕ) : ℝ) → ∀ {ν : FlowNumbers},
      ν.a₀v = K.a₀v → ν.a₁v = K.a₁v → ν.bound = Kd.B₆ → ∀ {εc : ℝ}, 0 < εc →
      Kd.Cd' * εc ≤ K.a₁v → ν.radius ≤ Kd.Cd * εc → 0 < (1 + ν.βd) / 2 → (1 + ν.βd) / 2 < 1 →
      ∃ K₀ : ℝ, ∀ Klr, K₀ ≤ Klr → K.HasLayerBases hr hG Kd ν eMc Klr := by
  obtain ⟨c, Kc, hc, hKc, h₁⟩ := exists_isChainBaseAt (G := G) hr hG L
  refine ⟨c, hc, fun {K} hK ha₀ Cd B₆ ↦ ?_⟩
  have hB₃ := K.B₃_nonneg
  have hKc₀ : 0 ≤ Kc := zero_le_one.trans hKc
  -- the conditions on `ε_B`
  obtain ⟨c', hc'⟩ := Filter.eventually_atTop.1
    (((eventually_forall_mul_le (s := K.a₁v) (A := 2 * |Cd|) (by positivity) hc).and
      (eventually_forall_mul_le (s := K.a₁v) (A := K.B₃ * (2 * |Cd|)) (by positivity) hc)).and
    (((eventually_forall_mul_le (s := K.a₁v) (A := Kc * (2 * |Cd|)) (by positivity)
        K.a₁v_pos).and
      (eventually_forall_mul_le (s := K.a₁v) (A := Kc * (K.B₃ * (2 * |Cd|))) (by positivity)
        K.a₁v_pos)).and
      (eventually_forall_mul_le (s := K.a₁v) (A := Kc * (|B₆| * |Cd|)) (by positivity) hc)))
  refine ⟨c', fun {Kd} hCd hB hCd' hS C₀ hC₀ hdec eMc hMc hr1 ν hν₀ hν₁ hνb εc hεc hεca hνr hβ₀ hβ₁
    ↦ ?_⟩
  obtain ⟨⟨hg₁, hg₂⟩, ⟨hg₃, hg₄⟩, hg₅⟩ := hc' _ hCd'
  replace hCd := hCd.trans (le_abs_self Cd)
  replace hB := hB.trans (le_abs_self B₆)
  have hCd₀ := Kd.Cd_pos
  have hB₀ := Kd.B₆_nonneg
  -- the smaller polydisc, and the constant of the four bounds
  obtain ⟨ε₁, hε₁, hε₁c, hε₁εc⟩ : ∃ ε₁ > 0, Kd.B₆ * (Kd.Cd * ε₁) ≤ c ∧ ε₁ ≤ εc := by
    refine ⟨min εc (c / (Kd.B₆ * Kd.Cd + 1)), by positivity, ?_, min_le_left _ _⟩
    have h := (le_div_iff₀ (by positivity)).1 (min_le_right εc (c / (Kd.B₆ * Kd.Cd + 1)))
    have : 0 ≤ min εc (c / (Kd.B₆ * Kd.Cd + 1)) := by positivity
    nlinarith
  obtain ⟨A, hAdef⟩ : ∃ A, A = 8 * C₀ * summationC1 L (1 / 2) (Kd.δ₂ / 2) := ⟨_, rfl⟩
  have hA : 0 ≤ A := by
    have := summationC1_nonneg L (1 / 2) (Kd.δ₂ / 2)
    rw [hAdef]
    positivity
  have hC₅ : 0 ≤ referenceBaseConst N L ((1 + ν.βd) / 2) := by
    have := InteriorSchauder.CI_nonneg hβ₀ hβ₁
    rw [referenceBaseConst]
    positivity
  -- the conditions on `t + β_n + σ`
  obtain ⟨K₀, hK₀⟩ := Filter.eventually_atTop.1
    (((eventually_forall_mul_le (s := 1) (A := 1) zero_le_one hc).and
      (eventually_forall_mul_le (s := 1) (A := K.B₃ * (2 * (L : ℝ) ^ 2)) (by positivity) hc)).and
      ((eventually_forall_mul_le (s := 1) (A := 2 * (L : ℝ) ^ 2) (by positivity) hε₁).and
      ((eventually_forall_mul_le (s := 1) hA hc).and
      (eventually_forall_mul_le (s := 1) (A := Kc * A) (by positivity) (mul_pos hCd₀ hε₁)))))
  refine ⟨max K₀ (max (referenceBaseConst N L ((1 + ν.βd) / 2) * (1 + A)) (Kc * A)),
    fun Klr hKlr ↦ ?_⟩
  simp only [max_le_iff] at hKlr
  obtain ⟨hKlr₀, hKlr₁, hKlr₂⟩ := hKlr
  obtain ⟨⟨hk₁, hk₂⟩, hk₃, hk₄, hk₅⟩ := hK₀ _ hKlr₀
  intro S hSL hmT e₁ he₁ hc₀ 𝔖 he₁' hsupp n hn e R _ he D hle hR heM₁ W Y hXY hYW hΩ V U εB hεB
    hεBa hV hU t ht href hax σ β hσ hβn hβ hsmall
  subst hSL
  have hx₁ : t ≤ t + β n + σ := by linarith
  have hx₂ : β n ≤ t + β n + σ := by linarith
  have hm₀ : 0 ≤ A * β n := mul_nonneg hA hβn
  have hrow (B : LBond D.toSeqDom → Mat)
      (hB : B ∈ D.layerPolydiscC G Y Kd.δ₂ n σ β (Kd.Cd * εB)) : ‖B‖ ≤ |Cd| * εB :=
    hB.1.2.trans (by gcongr)
  have hRMe : S.L ^ eMc ≤ R * S.L ^ e :=
    (Nat.pow_le_pow_right S.L_pos hle).trans (Nat.le_mul_of_pos_left _ (NeZero.pos R))
  have hMc' : K.R₂ * K.M₁ ≤ S.L ^ eMc :=
    (Nat.le_mul_of_pos_left _ S.L_pos).trans (by rwa [← mul_assoc])
  have hfit := K.fits_of_mul_le_pow rfl hMc' hle (NeZero.pos R) D
  have H := hK.minimiserHyp hfit W
  have hε' := Kd.le_of_Cd'_mul_le hεB hεBa
  have hmin : IsMinimal hr D W.sites hG K.a₀v V (restrict W.sites U) := by
    rw [hU]
    exact H.isMinimal_axialMinimiser _ (hV.mono hε')
  have hMe := hMc.trans (Nat.pow_le_pow_right S.L_pos hle)
  refine h₁ hK ha₀ hS rfl hmT he₁' hMc hsupp hle hR W (hXY.trans hYW) hΩ (ε := 2 * |Cd| * εB) hεB
    hεBa hV hU (by nlinarith [Kd.one_le_Cd]) (hg₁ _ hεBa) ((mul_assoc ..).symm.trans_le
      (hg₂ _ hεBa)) ((mul_assoc ..).symm.trans_le (hg₃ _ hεBa)) (le_trans (le_of_eq (by ring))
      (hg₄ _ hεBa)) hν₀ hν₁ hνb hβ₀ hβ₁ hεca hνr hε₁.le hε₁εc hε₁c ht href hax
    (hx₁.trans (by simpa using hk₁ _ hsmall))
    (le_trans ?_ (hk₂ _ hsmall)) (le_trans ?_ (hk₃ _ hsmall)) (m := A * β n) hm₀
    ((mul_le_mul_of_nonneg_left hx₂ hA).trans (hk₄ _ hsmall)) (le_trans ?_ (hk₅ _ hsmall))
    (P := D.layerPolydiscC G Y Kd.δ₂ n σ β (Kd.Cd * εB))
    (sℝ := D.layerPolydisc G Y Kd.δ₂ n σ β (Kd.Cd * εB)) (fun B hB ↦ hB.1)
    DomainSeq.layerPolydisc_subset_layerPolydiscC (fun B hB ↦ hB.1)
    (fun f hf h0 _ hp ↦ DomainSeq.eq_zero_of_mem_layerPolydiscC hG hf h0 hp)
    (fun B hB ↦ by linarith [hrow B hB]) (fun B hB ↦ le_trans ?_ (hg₅ _ hεBa)) (fun B hB z hz ↦ ?_)
    ?_ ?_
  · rw [← mul_assoc 2, ← mul_assoc]
    gcongr
  · rw [← mul_assoc]
    gcongr
  · rw [← mul_assoc]
    gcongr
  · rw [mul_assoc, mul_assoc |B₆|]
    gcongr
    exact hrow B hB
  · have hzn : 𝔖.D.toDomSeq.sc z ≤ n := by
      by_contra! hzn
      have := 𝔖.D.Ω_anti hzn (𝔖.D.mem_toDomSeq_Ω.1 (𝔖.D.toDomSeq.mem_sc z))
      simp [hn] at this
    rw [hAdef]
    exact (hdec D hfit heM₁ W hMe hR V _ εB hεB hεBa hV hmin U rfl).hasFormBounds_of_layerWeightedLE
      (hS D hfit heM₁ W hMe hR V _ εB hεB hεBa hV hmin U rfl) Kd.δ₂_pos hC₀
      (by have := H.two_mul_L_le; omega) (hr1.trans (by exact_mod_cast hRMe)) hB hβn hβ (hXY hz)
      hzn ((D.toDomSeq.mem_iff z _).1 (hΩ _ (mem_inter.2 ⟨𝔖.D.toDomSeq.mem_sc z, hz⟩)))
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right hKlr₁ (add_nonneg ht hβn))
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hC₅
    nlinarith [mul_nonneg hA ht]
  · rw [← mul_assoc]
    refine (mul_le_mul_of_nonneg_right hKlr₂ hβn).trans ?_
    have : 0 ≤ Klr := (mul_nonneg hKc₀ hA).trans hKlr₂
    gcongr
    linarith

end MinimiserConstants

end CoreLean.WilsonLoop
