module

public import CoreLean.WilsonLoop.Core.AxialMinimiserCovariance
public import CoreLean.WilsonLoop.Core.BackgroundGauge
public import CoreLean.WilsonLoop.Core.ComplexAxialMinimiserReal
public import CoreLean.WilsonLoop.Core.DataDeviation
public import CoreLean.WilsonLoop.Core.DeterminingSet
public import CoreLean.WilsonLoop.Core.LinkExtension
public import CoreLean.WilsonLoop.Core.RegularDataPerturbation
public import CoreLean.WilsonLoop.Core.RootBaseField

/-!
# The moved minimiser at real rows on a smaller support

Let `W_B = e^{ia₀𝓗(𝔟_B)}U` be the moved minimiser at real rows `B` (Core `thm:background-field`),
and `w_B` its gauge transformation, so that `U(B) = W_B^{w_B}` is the minimal configuration in the
axial gauge for the data `e^{iB}V`.  Core `lem:reference-field`(ii) reads `W_B` in a localised
sequence `D'` on a set `Y'`: with `g(x) = w_B(x)⁻¹ w_B(x')`, where `x'` is the block centre of `x`,
the configuration `W_B^{g⁻¹}` is on `Y'` the minimal configuration of `D'` in the axial gauge, for
its own averages, which on the layers are those of `W_B`.

## Main definitions

* `DomainSeq.centreGauge`: the gauge transformation `u(x)⁻¹ u(x')`, which is `1` on `𝐁'`.

## Main statements

* `DomainSeq.IsAxialGauge.gauge_bc`: the axial gauge is preserved by the transformations which are
  constant on the blocks of the layers.
* `DomainSeq.averages_gauge_apply_of_mem_layerBonds`: a transformation which is `1` on `𝐁` does not
  change the averages on the layers.
* `DomainSeq.MinimiserUniquenessHyp.restrict_gauge_centreGauge`: the statement above, for every
  configuration which a gauge transformation takes to a minimal configuration in the axial gauge.
* `DomainSeq.IsSupportBackgroundBase.exists_gauge_moveGauge_eq_axialMinimiser`: at real rows
  `W_B^{w_B}` is the minimal configuration in the axial gauge for `e^{iB}V`.

## References

* Core `lem:reference-field`(ii), `thm:background-field`(iii), `prop:comparison`(i),
  `lem:two-minimisers`(i), `lem:average`(iii), `lem:axial-representative`.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open SmallFieldBlocks SupportField RetainedVariational SequenceIndex

variable {N : ℕ} {G : GaugeGroup N} {S : Scales}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

namespace DomainSeq

variable {e e' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT} {R R' : ℕ} {D : DomainSeq S e he R}
  {D' : DomainSeq S e' he' R'} {W Y : Finset (Site S.size)}

/-! ### Gauge transformations and the block centres -/

/-- **The centre of a cell of a scale at least that of its layer is a block centre.** -/
theorem bc_centre_of_sc_le {n : ℕ} (hn : n ≤ S.k) (y : (S.cells n hn).Idx)
    (hy : D.toDomSeq.sc ((S.cells n hn).centre y) ≤ n) :
    bc D.toDomSeq ((S.cells n hn).centre y) = (S.cells n hn).centre y := by
  refine bc_eq_self_of_inLat _ fun μ ↦ ?_
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hy
  refine Blocks.IsMul.of_mul (l := S.L ^ m) ?_
  change Blocks.IsMul (S.L ^ D.toDomSeq.sc ((S.cells n hn).centre y) * S.L ^ m) _
  rw [← pow_add, ← hm]
  exact (S.cells n hn).isMul_centre y μ

/-- **The ends of a bond of the layers are block centres** (Core, `def:averaging-domain`: they lie
in `𝐁`). -/
theorem bc_centre_of_mem_layerBonds {i : ℕ} {hi : i ≤ S.k} {b : Fin 4 × Site (S.cellNum i)}
    (hb : b ∈ D.layerBonds i hi) :
    bc D.toDomSeq ((S.cells i hi).centre b.2) = (S.cells i hi).centre b.2 ∧
      bc D.toDomSeq ((S.cells i hi).centre (b.2 + unit _ b.1)) =
        (S.cells i hi).centre (b.2 + unit _ b.1) := by
  obtain ⟨-, h₁, h₂⟩ := D.mem_layerBonds.1 hb
  exact ⟨D.bc_centre_of_sc_le hi _ (not_lt.1 (mt (D.toDomSeq.mem_iff _ _).2 h₁)),
    D.bc_centre_of_sc_le hi _ (not_lt.1 (mt (D.toDomSeq.mem_iff _ _).2 h₂))⟩

variable [CompactSpace G.carrier] {r : ℝ} {hr : G.IsLogRadius r}

/-- **The axial gauge is preserved by the transformations which are constant on the blocks of the
layers** (Core, `lem:axial-representative`). -/
theorem IsAxialGauge.gauge_bc {𝔱 : TransportRule G S} {F : GField G S.size}
    (hF : D.IsAxialGauge 𝔱 hr F) (u : Site S.size → G.carrier) :
    D.IsAxialGauge 𝔱 hr (F.gauge fun x ↦ u (bc D.toDomSeq x)) :=
  hF.gauge fun _ _ hn ↦ congrArg u ((bc_centre_cubeOf D (Nat.succ_le_of_lt hn)).trans
    (bc_centre_cubeOf D hn.le).symm)

/-- **A gauge transformation which is `1` on `𝐁` does not change the averages on the layers** (Core,
`lem:average`(iii)). -/
theorem averages_gauge_apply_of_mem_layerBonds (M : GField G S.size) {g : Site S.size → G.carrier}
    (hg : ∀ x, g (bc D.toDomSeq x) = 1) {i : ℕ} {hi : i ≤ S.k} {b : Fin 4 × Site (S.cellNum i)}
    (hb : b ∈ D.layerBonds i hi) :
    Data.averages hr (M.gauge g) i b.1 b.2 = Data.averages hr M i b.1 b.2 := by
  obtain ⟨h₁, h₂⟩ := D.bc_centre_of_mem_layerBonds hb
  rw [Data.averages_gauge, Data.gauge_apply_of_le _ _ hi]
  have e₁ := hg ((S.cells i hi).centre b.2)
  have e₂ := hg ((S.cells i hi).centre (b.2 + unit _ b.1))
  rw [h₁] at e₁
  rw [h₂] at e₂
  exact (congrArg₂ (fun p q ↦ p * Data.averages hr M i b.1 b.2 * q⁻¹) e₁ e₂).trans (by simp)

/-- **The transformation `u(x)⁻¹ u(x')`**, `x'` the block centre of `x`: it is `1` on `𝐁`, and it
differs from `u⁻¹` by a transformation which is constant on the blocks (Core `lem:reference-field`,
the transformation of `W` to the minimiser). -/
def centreGauge {Γ : Type*} [Group Γ] (D : DomainSeq S e he R) (u : Site S.size → Γ)
    (x : Site S.size) : Γ :=
  (u x)⁻¹ * u (bc D.toDomSeq x)

/-- `u(x)⁻¹ u(x')` is `1` at the block centres. -/
@[simp]
theorem centreGauge_bc {Γ : Type*} [Group Γ] (u : Site S.size → Γ) (x : Site S.size) :
    D.centreGauge u (bc D.toDomSeq x) = 1 := by
  rw [centreGauge, bc_bc, inv_mul_cancel]

/-- **A configuration which is gauge equivalent to a minimal one, on a smaller support** (Core
`lem:reference-field`(ii), by `prop:comparison`(i) and `lem:two-minimisers`(i)).  Let `M^u` be on
`W` the minimal configuration of `D` in the axial gauge for regular data, and let its averages be
regular on `Y ⊆ W` for a sequence `D'` with smaller domains.  With `g(x) = u(x)⁻¹ u(x')`, `x'` the
block centre of `x` in `D'`, the configuration `M^{g⁻¹}` is on `Y` the minimal configuration of `D'`
in the axial gauge for its own averages, and these are regular. -/
theorem MinimiserUniquenessHyp.restrict_gauge_centreGauge [NeZero N] [NeZero R] [NeZero R']
    {hG : G.LieInput} {a₀v a₁v B₃ : ℝ} {𝔱 : TransportRule G S}
    (H : D.MinimiserUniquenessHyp hr W hG a₀v a₁v B₃) (hW : D.HasCollar W)
    (H' : D'.MinimiserUniquenessHyp hr Y hG a₀v a₁v B₃) (hY : D'.HasCollar Y) (hYW : Y ⊆ W)
    (hΩ : ∀ j, D'.Ω j ⊆ D.Ω j) {V : Data G S} (hV : IsRegularData hr D W V a₁v)
    {M : GField G S.size} {u : Site S.size → G.carrier}
    (hM : restrict W (M.gauge u) = axialMinimiser hr D W hG 𝔱 a₀v a₁v V)
    (hreg : IsRegularData hr D' Y (Data.averages hr (M.gauge u)) a₁v) :
    IsRegularData hr D' Y (Data.averages hr (M.gauge (D'.centreGauge u)⁻¹)) a₁v ∧
      restrict Y (M.gauge (D'.centreGauge u)⁻¹) =
        axialMinimiser hr D' Y hG 𝔱 a₀v a₁v (Data.averages hr (M.gauge (D'.centreGauge u)⁻¹)) := by
  set c : Site S.size → G.carrier := fun x ↦ (u (bc D'.toDomSeq x))⁻¹ with hc
  have e : M.gauge (D'.centreGauge u)⁻¹ = (M.gauge u).gauge c := by
    rw [GField.gauge_gauge]
    refine congrArg M.gauge (funext fun x ↦ ?_)
    simp [centreGauge, hc]
  have key := H.restrict_eq_axialMinimiser_averages hW H' hY hYW hΩ hV hM hreg
  rw [e, Data.averages_gauge]
  refine ⟨(isRegularData_gauge_iff hr D' Y _ c a₁v).2 hreg, ?_⟩
  rw [H'.axialMinimiser_gauge hreg c fun F hF ↦ hF.gauge_bc fun x ↦ (u x)⁻¹, ← key]
  exact restrict_gauge _ _ _

/-! ### The moved minimiser at real rows -/

/-- **The background field at real rows is a minimal configuration in the axial gauge up to the
transformation `w_B`** (Core, `thm:background-field`(iii)): there are numbers `c > 0` and `C ≥ 1`,
depending on `G`, `r_G` and `L` only, with the following property.  Let `U` be the minimal
configuration of `D` on a support `W` in the axial gauge for data `V` regular with a constant
`ε₁ ≤ c` such that `C ε₁ ≤ a^v_1`, and the base of the background field on the polydisc of radius
`ρ`.  For real rows `B` in it with `2‖B‖ ≤ ε₁` the configuration `W_B = e^{ia₀𝓗(𝔟_B)}U` and `w_B`
have values in `G`, and `W_B^{w_B}` is the minimal configuration in the axial gauge for data regular
with the constant `C ε₁`. -/
theorem IsSupportBackgroundBase.exists_gauge_moveGauge_eq_axialMinimiser [NeZero N]
    (hr : G.IsLogRadius r) (hG : G.LieInput) (L : ℕ) :
    ∃ c C : ℝ, 0 < c ∧ 1 ≤ C ∧ ∀ {S : Scales}, S.L = L → ∀ {e : ℕ} {he : e ≤ S.mT} {R : ℕ}
      [NeZero R] {D : DomainSeq S e he R} {eM₁ : ℕ} {heM₁ : eM₁ ≤ S.mT + S.k} {R₂ : ℕ}
      (W : D.Support eM₁ heM₁ R₂), 1 ≤ eM₁ → 5 < R₂ → ∀ {a₀v a₁v B₃ : ℝ},
      D.MinimiserUniquenessHyp hr W.sites hG a₀v a₁v B₃ → D.HasCollar W.sites →
      ∀ {V : Data G S} {U : GField G S.size} {ρ B₆ ε₁ : ℝ}, 0 ≤ ε₁ → ε₁ ≤ c → C * ε₁ ≤ a₁v →
      IsRegularData hr D W.sites V ε₁ →
      restrict W.sites U =
        axialMinimiser hr D W.sites hG (TransportRule.mean S hr hG) a₀v a₁v V →
      D.IsSupportBackgroundBase hG W.sites a₀v V U ρ B₆ →
      ∀ {B : LBond D.toSeqDom → Matrix (Fin N) (Fin N) ℂ}, B ∈ rowPolydisc G _ ρ →
      2 * ‖B‖ ≤ ε₁ → ∃ (V' : Data G S) (M : GField G S.size) (u : Site S.size → G.carrier),
        IsRegularData hr D W.sites V' (C * ε₁) ∧
        M.toConfig = expMul (S.spacing 0 : ℂ) (D.backgroundForm hG W.sites V U ρ B₆ B) U.toConfig ∧
        (∀ x, (u x : (Matrix (Fin N) (Fin N) ℂ)ˣ) =
          D.moveGauge (D.backgroundForm hG W.sites V U ρ B₆ B) U.toConfig x) ∧
        restrict W.sites (M.gauge u) =
          axialMinimiser hr D W.sites hG (TransportRule.mean S hr hG) a₀v a₁v V' := by
  obtain ⟨c, C, hc, hC, hreg⟩ := exists_isRegularData_of_deviationOnLayersLe hr hG L
  refine ⟨min c (1 / 2), C, by positivity, hC, ?_⟩
  intro S hS e he R _ D eM₁ heM₁ R₂ W heM hR₂ a₀v a₁v B₃ H hW V U ρ B₆ ε₁ hε hεc hCε hV hU h B
    hB hBε
  have hB₁ : ‖B‖ ≤ 1 / 2 := by linarith [hεc.trans (min_le_right _ _)]
  have hlog (x : LBond D.toSeqDom) : ‖B x‖ < Real.log 2 :=
    ((norm_le_pi_norm B x).trans hB₁).trans_lt (by linarith [Real.log_two_gt_d9])
  -- data with values in `G` which are `e^{iB}V` on the layers
  obtain ⟨V', hV'⟩ := Data.exists_toLayer_eq (D := D)
    (V := fun x ↦ expU (Complex.I • B x) * V.toLayer D x)
    fun x ↦ mul_mem (GaugeGroup.expU_I_smul_mem (hB.1 x)) (V.toLayer_mem D x)
  have hrows : D.dataRows V' V = B := funext fun x ↦
    layerRows_eq_of_eq_expU_mul (hlog x) (congrFun hV' x)
  have hnear (x : LBond D.toSeqDom) :
      ‖((V'.toLayer D x * (V.toLayer D x)⁻¹ : GLN) : Mat) - 1‖ ≤ ε₁ := by
    rw [congrFun hV' x, mul_inv_cancel_right]
    exact (norm_expU_I_smul_sub_one_le_two_mul ((norm_le_pi_norm B x).trans (by linarith))).trans
      ((mul_le_mul_of_nonneg_left (norm_le_pi_norm B x) zero_le_two).trans hBε)
  have hdev : V'.DeviationOnLayersLe D W.sites V ε₁ := by
    refine (Data.deviationOnLayersLe_iff hε).2 fun j hj b hb _ _ ↦ ?_
    have h' := hnear (D.toLBond hj b hb)
    rw [Data.toLayer_toLBond, Data.toLayer_toLBond] at h'
    exact h'
  have hV'reg := hreg hS D H.two_mul_L_le W heM hR₂ hε (hεc.trans (min_le_left _ _)) hV hdev
  -- the two configurations
  set F := D.backgroundForm hG W.sites V U ρ B₆ B with hF
  have hform : D.complexAxialForm hG W.sites V U ρ B₆ (V'.toLayer D) = F := by
    rw [complexAxialForm, layerRows_toLayer, hrows, hF, backgroundForm]
  refine ⟨V', fun μ x ↦ ⟨_, h.isGField_backgroundForm hB μ x⟩,
    fun x ↦ ⟨_, h.moveGauge_backgroundForm_mem hB x⟩, hV'reg, rfl, fun _ ↦ rfl, ?_⟩
  funext b
  refine Subtype.ext (Eq.trans ?_ (complexAxialMinimiser_toLayer H hW h
    (hV.mono ((le_mul_of_one_le_left hε hC).trans hCε)) hU (hV'reg.mono hCε)
    (by rw [hrows]; exact hB) (fun x ↦ (hnear x).trans_lt ?_) b.2))
  · rw [complexAxialMinimiser_eq_gauge, hform]
    simp only [Config.gauge, AverageHolo.moveC, Pi.smul_apply, smul_smul]
    rfl
  · linarith [hεc.trans (min_le_right _ _)]

end DomainSeq

end CoreLean.WilsonLoop
