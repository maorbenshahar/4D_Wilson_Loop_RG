module

public import CoreLean.WilsonLoop.Core.CentredMinimiserReal
public import CoreLean.WilsonLoop.Core.CollarFlow
public import CoreLean.WilsonLoop.Core.ComplexMinimiserDefined
public import CoreLean.WilsonLoop.Core.DomainComplexAverages
public import CoreLean.WilsonLoop.Core.ReferenceGauge

/-!
# The moved minimiser as a transform of the localised minimiser

Let `W_B = e^{ia₀𝓗(𝔟_B)}U` be the moved minimiser of Core `thm:background-field` at the rows `B`,
`D'` a sequence with smaller domains on `Y'`, and `g₀(x) = w_B(x)⁻¹w_B(x')`, `x'` the block centre
of `x` in `D'`.  Core `lem:reference-field`(ii) states that `W_B = U_{Y'}(𝖵_{W_B})^{g₀}`, where
`U_{Y'}(𝖵_{W_B})` is the localised minimiser at the averages of `W_B`, and that `g₀` is small.

## Main statements

* `DomainSeq.IsSupportBackgroundBase.exists_eq_gauge_axialMinimiser_averages`: at real rows
  `W_B = F^{g₀}`, with a gauge field `F` which is on `Y'` minimal for its own averages.
* `DomainSeq.IsRegularCentre.eqOnBondsIn_gauge_minimiserAt`: hence the identity at real rows.
* `DomainSeq.IsSupportBackgroundBase.exists_centreGauge_near`: `‖g₀(x) - 1‖ ≤ C B₆‖B‖`, also at
  complex rows.

## Implementation notes

The Core takes the transformation `g₀` from `lem:complex-minimisers`(iii).  Here only the real case
of that lemma is needed: it follows from the uniqueness of the minimal configuration in the axial
gauge.

## References

* Core `lem:reference-field`(ii), `thm:background-field`, `prop:comparison`(i),
  `lem:two-minimisers`(i), `lem:average-domain`(ii), `lem:gauged-bound`.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open SmallFieldBlocks SupportField RetainedVariational SequenceIndex PairConcrete WalkLocal

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

namespace DomainSeq

/-! ### The background field at a site -/

section Site

variable {S : Scales} {e R : ℕ} {he : e ≤ S.mT} [NeZero R] {D : DomainSeq S e he R}
  {W : Finset (Site S.size)} {hG : G.LieInput} {a₀v ρ B₆ : ℝ} {V : Data G S} {U : GField G S.size}
  {B : LBond D.toSeqDom → Matrix (Fin N) (Fin N) ℂ}

/-- **The bound of `eq:background-bounds` at a site**, in the unit of the layer of the site. -/
theorem IsSupportBackgroundBase.spacingAt_mul_norm_backgroundForm_le
    (h : D.IsSupportBackgroundBase hG W a₀v V U ρ B₆) (hB : B ∈ rowPolydiscC G _ ρ) (μ : Fin 4)
    (x : Site S.size) :
    D.spacingAt x * ‖D.backgroundForm hG W V U ρ B₆ B μ x‖ ≤ B₆ * ‖B‖ := by
  have hx := (D.spacingAt_eq_vectorBlockSpacing x).le
  rw [← Form1.cast_apply_cast D.size_eq_N0 (D.backgroundForm hG W V U ρ B₆ B),
    cast_backgroundForm]
  exact (mul_norm_le_backgroundFieldNorm (V := U.toConfig.cast D.size_eq_N0) hx μ).trans
    (h.isLandauFamilyOn_supportBackgroundField.complex _ hB).backgroundFieldNorm_le

end Site

variable [CompactSpace G.carrier]

/-! ### Real rows -/

/-- **The moved minimiser at real rows on a smaller support** (Core `lem:reference-field`(ii), the
part of the proof with `B` in `𝔤`; `prop:comparison`(i), `lem:two-minimisers`(i),
`lem:average`(iii)): there are numbers `c > 0` and `C ≥ 1`, depending on `G`, `r_G` and `L` only,
with the following property.  Let `U` be the minimal configuration of `D` on a support `W` in the
axial gauge for data regular with a small constant `ε₁`, and `D'` a sequence with smaller domains
on `Y ⊆ W`.  For real rows `B` with `2‖B‖ ≤ ε₁`, let `W_B = e^{ia₀𝓗(𝔟_B)}U` and
`g₀(x) = w_B(x)⁻¹w_B(x')`, `x'` the block centre of `x` in `D'`.  Then `W_B = F^{g₀}` with a gauge
field `F` which is on `Y` the minimal configuration of `D'` in the axial gauge for its own
averages.  These are regular, and on the layers of `D'` they are the holomorphic averages of
`W_B`. -/
theorem IsSupportBackgroundBase.exists_eq_gauge_axialMinimiser_averages {r : ℝ}
    (hr : G.IsLogRadius r) (hG : G.LieInput) (L : ℕ) :
    ∃ c C : ℝ, 0 < c ∧ 1 ≤ C ∧ ∀ {S : Scales}, S.L = L → ∀ {e : ℕ} {he : e ≤ S.mT} {R : ℕ}
      [NeZero R] {D : DomainSeq S e he R} {eM₁ : ℕ} {heM₁ : eM₁ ≤ S.mT + S.k} {R₂ : ℕ}
      (W : D.Support eM₁ heM₁ R₂), 1 ≤ eM₁ → 5 < R₂ → ∀ {a₀v a₁v B₃ : ℝ},
      D.MinimiserUniquenessHyp hr W.sites hG a₀v a₁v B₃ → D.HasCollar W.sites →
      ∀ {e' : ℕ} {he' : e' ≤ S.mT} {R' : ℕ} [NeZero R'] {D' : DomainSeq S e' he' R'}
      {Y : Finset (Site S.size)}, D'.MinimiserUniquenessHyp hr Y hG a₀v a₁v B₃ →
      D'.HasCollar Y → Y ⊆ W.sites → (∀ j, D'.Ω j ⊆ D.Ω j) →
      ∀ {V : Data G S} {U : GField G S.size} {ρ B₆ ε₁ : ℝ}, 0 ≤ B₃ → 0 ≤ ε₁ → ε₁ ≤ c →
      B₃ * ε₁ ≤ c → C * ε₁ ≤ a₁v → C * (B₃ * ε₁) ≤ a₁v → IsRegularData hr D W.sites V ε₁ →
      restrict W.sites U =
        axialMinimiser hr D W.sites hG (TransportRule.mean S hr hG) a₀v a₁v V →
      D.IsSupportBackgroundBase hG W.sites a₀v V U ρ B₆ →
      ∀ {B : LBond D.toSeqDom → Matrix (Fin N) (Fin N) ℂ}, B ∈ rowPolydisc G _ ρ →
      2 * ‖B‖ ≤ ε₁ → ∃ (F : GField G S.size) (g : Site S.size → G.carrier),
        (F.gauge g).toConfig =
          expMul (S.spacing 0 : ℂ) (D.backgroundForm hG W.sites V U ρ B₆ B) U.toConfig ∧
        (∀ x, (g x : (Matrix (Fin N) (Fin N) ℂ)ˣ) =
          D'.centreGauge (D.moveGauge (D.backgroundForm hG W.sites V U ρ B₆ B) U.toConfig) x) ∧
        IsRegularData hr D' Y (Data.averages hr F) a₁v ∧
        restrict Y F = axialMinimiser hr D' Y hG (TransportRule.mean S hr hG) a₀v a₁v
          (Data.averages hr F) ∧
        ∀ i hi, ∀ b ∈ D'.layerBonds i hi, b ∈ S.bondsWithin i hi Y →
          S.complexAverages (expMul (S.spacing 0 : ℂ) (D.backgroundForm hG W.sites V U ρ B₆ B)
            U.toConfig) i b.1 b.2 = Data.averages hr F i b.1 b.2 := by
  obtain ⟨c₁, C₁, hc₁, hC₁, h₁⟩ :=
    IsSupportBackgroundBase.exists_gauge_moveGauge_eq_axialMinimiser hr hG L
  obtain ⟨c₂, hc₂, h₂⟩ := DomainSeq.HasSmallPlaquettesOn.exists_complexAverages_eq_averages hr L
  rcases Nat.eq_zero_or_pos L with hL | hL
  · exact ⟨1, 1, one_pos, le_rfl, fun {S} hS ↦ absurd S.L_pos (by omega)⟩
  have hc₃ : 0 < regAvgSmallConst G r L := regAvgSmallConst_pos G hr.pos hL
  have hL1 : (1 : ℝ) ≤ L := Nat.one_le_cast.2 hL
  set K : ℝ := 2 * ((L : ℝ) ^ 2 * C₁) with hK
  have hL2 : 1 ≤ (L : ℝ) ^ 2 := one_le_pow₀ hL1
  have hKC : C₁ ≤ K := by nlinarith
  have hK0 : 0 < K := by linarith
  refine ⟨min c₁ (min (c₂ / K) (regAvgSmallConst G r L / K)), K, by positivity, hC₁.trans hKC, ?_⟩
  intro S hS e he R _ D eM₁ heM₁ R₂ W heM hR₂ a₀v a₁v B₃ H hW e' he' R' _ D' Y H' hY hYW hΩ V U ρ
    B₆ ε₁ hB₃ hε hεc hBc hCε hCB hV hU h B hB hBε
  obtain ⟨V', M, u, hV', hM, hu, hMu⟩ := h₁ hS W heM hR₂ H hW hε (hεc.trans (min_le_left _ _))
    ((mul_le_mul_of_nonneg_right hKC hε).trans hCε) hV hU h hB hBε
  subst hS
  have hC₁ε : C₁ * ε₁ ≤ a₁v := (mul_le_mul_of_nonneg_right hKC hε).trans hCε
  have hα : 0 ≤ B₃ * (C₁ * ε₁) := by positivity
  have hαK : 2 * ((S.L : ℝ) ^ 2 * (B₃ * (C₁ * ε₁))) = K * (B₃ * ε₁) := by rw [hK]; ring
  have hBc₂ : K * (B₃ * ε₁) ≤ c₂ := by
    rw [← le_div_iff₀' hK0]
    exact hBc.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hBc₃ : K * (B₃ * ε₁) ≤ regAvgSmallConst G r S.L := by
    rw [← le_div_iff₀' hK0]
    exact hBc.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hα0 : 0 ≤ (S.L : ℝ) ^ 2 * (B₃ * (C₁ * ε₁)) := by positivity
  have hsmall : D.HasSmallPlaquettesOn W.sites (M.gauge u) (B₃ * (C₁ * ε₁)) := by
    refine DomainSeq.HasSmallPlaquettesOn.of_restrict_mem_regularFields (hG := hG) hα ?_
    rw [hMu]
    exact H.axialMinimiser_mem_regularFields _ (by positivity) hC₁ε hV'
  have hreg : IsRegularData hr D' Y (Data.averages hr (M.gauge u)) a₁v :=
    (hsmall.isRegularData_averages hr H'.two_mul_L_le hΩ hYW hY hα (by linarith)).mono
      (hαK.le.trans hCB)
  obtain ⟨hF, hFmin⟩ :=
    H.restrict_gauge_centreGauge hW H' hY hYW hΩ (hV'.mono hC₁ε) hMu hreg
  refine ⟨M.gauge (D'.centreGauge u)⁻¹, D'.centreGauge u, ?_, fun x ↦ ?_, hF, hFmin,
    fun i hi b hb hbY ↦ ?_⟩
  · rw [GField.gauge_gauge, mul_inv_cancel, GField.gauge_one, hM]
  · simp [centreGauge, hu]
  · have hbY' := Scales.mem_bondsWithin.1 hbY
    rw [averages_gauge_apply_of_mem_layerBonds M (fun x ↦ by simp) hb, ← hM]
    refine h₂ rfl H'.two_mul_L_le (X := Y) hα (by linarith) (fun j hj x μ ν hx ↦ ?_) i hi b hb
      (H'.containsLayerBlocks i hi b hb hbY'.1 hbY'.2)
    rw [← plaqDev_gauge M u]
    exact hsmall.mono hΩ hYW j hj x μ ν hx

/-- **The moved minimiser is a transform of the localised minimiser at its averages, at real rows**
(Core `lem:reference-field`(ii); the case of real data of `lem:complex-minimisers`(iii)): for a
field `F` as in `exists_eq_gauge_axialMinimiser_averages`, `F^g` is on `Y` the transform by `g` of
the minimiser about a regular centre at the averages of `F^g`, where this is defined. -/
theorem IsRegularCentre.eqOnBondsIn_gauge_minimiserAt {S : Scales} {e R : ℕ} {he : e ≤ S.mT}
    [NeZero R] {D : DomainSeq S e he R} {r : ℝ} {hr : G.IsLogRadius r} {hG : G.LieInput}
    {Y : Finset (Site S.size)} {a₀v a₁v B₃ : ℝ} {Z : MinimiserCentre G S}
    (hZ : D.IsRegularCentre hr hG Y a₀v a₁v Z) (H : D.MinimiserUniquenessHyp hr Y hG a₀v a₁v B₃)
    (hY : D.HasCollar Y) {F : GField G S.size} {g : Site S.size → G.carrier}
    (hF : IsRegularData hr D Y (Data.averages hr F) a₁v)
    (hFmin : restrict Y F =
      axialMinimiser hr D Y hG (TransportRule.mean S hr hG) a₀v a₁v (Data.averages hr F))
    (hav : ∀ i hi, ∀ b ∈ D.layerBonds i hi, b ∈ S.bondsWithin i hi Y →
      S.complexAverages (F.gauge g).toConfig i b.1 b.2 = Data.averages hr F i b.1 b.2)
    (hdef : D.IsMinimiserAtDefined hG Y a₀v Z (S.complexAverages (F.gauge g).toConfig)) :
    EqOnBondsIn Y (F.gauge g).toConfig
      ((D.minimiserAt hG Y Z (S.complexAverages (F.gauge g).toConfig)).gauge
        fun x ↦ (g x : GLN)) := by
  obtain ⟨c, hc, hcF⟩ := hZ.exists_centredMinimiser_eq H hY hav hF hdef
  change D.minimiserAt hG Y Z _ = _ at hc
  rw [hc]
  intro b hb
  have := congrFun (hcF.trans hFmin.symm) ⟨b, hb⟩
  have h' : c b.1 b.2 = F b.1 b.2 := this
  change ((g b.2 * F b.1 b.2 * (g (b.2 + unit _ b.1))⁻¹ : G.carrier) : GLN) =
    (g b.2 : GLN) * (c b.1 b.2 : GLN) * (g (b.2 + unit _ b.1) : GLN)⁻¹
  rw [h']
  rfl

/-! ### The size of the gauge transformation -/

/-- **The transformation `g₀(x) = w_B(x)⁻¹w_B(x')` is within a multiple of `‖B‖` of `1`** (Core
`lem:reference-field`(ii), `lem:gauged-bound`): there are `c > 0` and `C ≥ 1`, depending on `G` and
`L` only, such that at a base `U` regular with a constant at most `c`, and rows `B` in `𝔤^c` with
`B₆‖B‖ ≤ c`, `g₀` has its values in `G^c` and `‖g₀(x) - 1‖ ≤ C B₆‖B‖`, for the block centres `x'` of
any sequence `D'`. -/
theorem IsSupportBackgroundBase.exists_centreGauge_near (hG : G.LieInput) (L : ℕ) :
    ∃ c C : ℝ, 0 < c ∧ 1 ≤ C ∧ ∀ {S : Scales}, S.L = L → 2 ≤ S.mT → ∀ {e : ℕ} {he : e ≤ S.mT}
      {R : ℕ} [NeZero R] {D : DomainSeq S e he R}, 2 * S.L ≤ R * S.L ^ e →
      ∀ {W : Finset (Site S.size)}, D.HasCollar W → ∀ {a₀v ρ B₆ α : ℝ} {V : Data G S}
      {U : GField G S.size}, D.IsSupportBackgroundBase hG W a₀v V U ρ B₆ → 0 ≤ α → α ≤ c →
      restrict W U ∈ regularFields D W hG α →
      ∀ {B : LBond D.toSeqDom → Matrix (Fin N) (Fin N) ℂ}, B ∈ rowPolydiscC G _ ρ →
      B₆ * ‖B‖ ≤ c → ∀ {e' : ℕ} {he' : e' ≤ S.mT} {R' : ℕ} (D' : DomainSeq S e' he' R') (x),
        D'.centreGauge (D.moveGauge (D.backgroundForm hG W V U ρ B₆ B) U.toConfig) x ∈
            G.complexified ∧
          ‖((D'.centreGauge (D.moveGauge (D.backgroundForm hG W V U ρ B₆ B) U.toConfig) x : GLN) :
            Mat) - 1‖ ≤ C * (B₆ * ‖B‖) := by
  obtain ⟨c, C, hc, hC, H⟩ := exists_gaugedMove_near hG L
  refine ⟨min c (1 / (4 * C)), 4 * C, by positivity, by linarith, ?_⟩
  intro S hS hmT e he R _ D hRM W hW a₀v ρ B₆ α V U h hα hαc hU B hB hBc e' he' R' D' x
  have ht : 0 ≤ B₆ * ‖B‖ := (mul_nonneg (D.spacingAt_pos x).le (norm_nonneg _)).trans
    (h.spacingAt_mul_norm_backgroundForm_le hB 0 x)
  have hg := (H hS hmT D hRM W hW U α hα (hαc.trans (min_le_left _ _)) hU
    (D.backgroundForm hG W V U ρ B₆ B) _ ht (hBc.trans (min_le_left _ _))
    (h.backgroundForm_mem_lieC hB) fun μ y ↦ by
      rw [← D.spacingAt_eq_vectorBlockSpacing]
      exact h.spacingAt_mul_norm_backgroundForm_le hB μ y).1
  set w := D.moveGauge (D.backgroundForm hG W V U ρ B₆ B) U.toConfig
  have hsmall : C * (B₆ * ‖B‖) ≤ 1 / 4 := by
    have := (le_div_iff₀ (by positivity : (0 : ℝ) < 4 * C)).1 (hBc.trans (min_le_right _ _))
    linarith
  have h₁ := (w x).norm_inv_sub_one_le_two_mul (hg x).2 (by linarith)
  have h₂ := (hg (bc D'.toDomSeq x)).2
  have hn := norm_le_one_add_of_norm_sub_one_le norm_one_mat_le h₂
  refine ⟨mul_mem (inv_mem (hg x).1) (hg _).1, ?_⟩
  have e : ((D'.centreGauge w x : GLN) : Mat) - 1 =
      ((((w x)⁻¹ : GLN) : Mat) - 1) * (w (bc D'.toDomSeq x) : Mat) +
        ((w (bc D'.toDomSeq x) : Mat) - 1) := by
    rw [centreGauge, Units.val_mul]
    noncomm_ring
  have h₀ : 0 ≤ C * (B₆ * ‖B‖) := by positivity
  rw [e]
  refine (norm_add_le _ _).trans ((add_le_add ((norm_mul_le _ _).trans
    (mul_le_mul h₁ hn (norm_nonneg _) (by linarith))) h₂).trans ?_)
  nlinarith

end DomainSeq

end CoreLean.WilsonLoop
