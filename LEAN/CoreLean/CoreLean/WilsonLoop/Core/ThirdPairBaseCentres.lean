module

public import CoreLean.WilsonLoop.Core.AverageOrderMoved
public import CoreLean.WilsonLoop.Core.ThirdPairBaseReference

/-!
# The transformation of the third pair to a base, at the centres of the blocks

Core, the proof of `prop:third-pair-base`.  The gauge transformation `u^♭` which takes the gauge
field `U_R` of the third pair to the gauge field of a base of a chain of a lower order has at the
centres of the blocks the values `s` of `eq:third-base-centres`, which are formed from the gauge
transformations `w''`, `w̃` and `ṽ` of the third pair and from the transformation `h₀` of the third
link, all with values in `G`.  With them the transformation `g = u^♭t` between the third
configuration `c₁` and the configuration `W^♭ = c₁^g` of the base is near the identity at the
centres (`eq:third-base-centre-bound`).

## Main definitions

* `ThirdPairData.centreGauge`: the function `s`.

## Main statements

* `ThirdPairData.centreGauge_mem`: `s` has its values in `G`.
* `ThirdPairData.centreGauge_mul_gauge_of_mem`, `centreGauge_mul_gauge_of_mem_siteNbhd`,
  `centreGauge_mul_gauge_of_notMem`: the product `st` in the three cases.
* `Label.IsThirdPairOperation.norm_transition_sub_one_le`: `ϖ` is near the identity between the
  two gauges.
* `Label.IsThirdPairOperation.norm_centreGauge_mul_gauge_sub_one_le`: the bound.

## References

* Core, `prop:third-pair-base`, `eq:third-base-centres`, `eq:third-base-centre-bound`,
  `eq:third-pair`, `prop:third-configuration`, `lem:chain-link`.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks CubeGrid LatticeKappa SmallFieldBlocks

variable {N : ℕ} {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

namespace ThirdPairData

variable {S : Scales} (D : ThirdPairData N S)

/-- **The values of `u^♭` at the centres of the blocks** (Core, `eq:third-base-centres`): `w''w̃` in
`𝒲₂`, `1` within the distance `ρ` of `𝒲₂`, in the Core `5M_c a_h`, and `h₀ṽ⁻¹` at the other sites,
with the transformation `h₀` of the third link, which in the Core is continued to be constant on the
blocks of that link. -/
def centreGauge (ρ : ℕ) (h₀ : Site S.size → GLN) (x : Site S.size) : GLN :=
  if x ∈ D.hole then D.realGauge x * D.coreGauge x
  else if x ∈ siteNbhd D.hole ρ then 1
  else h₀ x * (D.boxGauge x)⁻¹

variable {D} {ρ : ℕ} {h₀ : Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ} {x : Site S.size}

/-- `s` has its values in `G`. -/
theorem centreGauge_mem (hw : ∀ x, D.realGauge x ∈ G.carrier)
    (hw' : ∀ x, D.surfaceGauge x ∈ G.carrier) (hv : ∀ x, D.boxGauge x ∈ G.carrier)
    (hh₀ : ∀ x, h₀ x ∈ G.carrier) (x : Site S.size) :
    D.centreGauge ρ h₀ x ∈ G.carrier := by
  unfold centreGauge
  split_ifs
  · exact mul_mem (hw x) (coreGauge_mem hw' x)
  · exact one_mem _
  · exact mul_mem (hh₀ x) (inv_mem (hv x))

/-- In `𝒲₂` the product `st` is `w'⁻¹`. -/
theorem centreGauge_mul_gauge_of_mem (hx : x ∈ D.hole) :
    D.centreGauge ρ h₀ x * D.gauge x = (D.innerGauge x)⁻¹ := by
  rw [centreGauge, ite_eq_left hx, gauge, ite_eq_left hx]
  group

/-- Next to `𝒲₂`, where `χ_♯ = 1`, the product `st` is `κ₁⁻¹`. -/
theorem centreGauge_mul_gauge_of_mem_siteNbhd (hx : x ∉ D.hole) (hx' : x ∈ siteNbhd D.hole ρ)
    (hχ : D.smooth x = 1) : D.centreGauge ρ h₀ x * D.gauge x = (D.nearGauge x)⁻¹ := by
  rw [centreGauge, ite_eq_right hx, ite_eq_left hx', gauge, ite_eq_right hx, ite_eq_left hχ,
    one_mul]

/-- **At the other sites** `st = (h₀ṽ⁻¹) e^{-iχ_♯λ} (h₀ṽ⁻¹)⁻¹ (k₁h₀⁻¹)⁻¹` (Core, the proof of
`eq:third-base-centre-bound`). -/
theorem centreGauge_mul_gauge_of_notMem (hx : x ∉ siteNbhd D.hole ρ)
    (h : D.smooth x = 1 → ‖(D.transition x : Mat) - 1‖ < 1) :
    D.centreGauge ρ h₀ x * D.gauge x = h₀ x * (D.boxGauge x)⁻¹ * expU (Complex.I • D.twist x) *
      (h₀ x * (D.boxGauge x)⁻¹)⁻¹ * (D.frameGauge x * (h₀ x)⁻¹)⁻¹ := by
  have hx₀ : x ∉ D.hole := fun h ↦ hx (subset_siteNbhd _ _ h)
  rw [centreGauge, ite_eq_right hx₀, ite_eq_right hx, gauge_of_notMem hx₀ h]
  group

/-- **The factor `e^{-iχ_♯λ}` is within `4‖ϖ - 1‖` of the identity**, for `ϖ` within `1/4` of it. -/
theorem norm_expU_twist_sub_one_le {δ : ℝ} (hχ : D.smooth x ∈ Set.Icc 0 1)
    (h : ‖(D.transition x : Mat) - 1‖ ≤ δ) (hδ : δ ≤ 1 / 4) :
    ‖((expU (Complex.I • D.twist x) : GLN) : Mat) - 1‖ ≤ 4 * δ := by
  have h₁ : ‖(D.smooth x : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg hχ.1]
    exact hχ.2
  have h₂ := RegularAverages.norm_LogM_le (h.trans (by linarith))
  have h₃ : ‖D.twist x‖ ≤ 2 * δ := by
    rw [twist, norm_neg, norm_smul, logTransition, norm_smul, norm_neg, Complex.norm_I, one_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) h₁).trans (by linarith)
  exact (norm_expU_I_smul_sub_one_le_two_mul (h₃.trans (by linarith))).trans (by linarith)

end ThirdPairData

/-! ### The bound at the centres -/

/-- Conjugation by an element of `G` keeps the distance from the identity. -/
theorem norm_conj_sub_one_le_of_mem_carrier {h u : GLN} {δ : ℝ} (hh : h ∈ G.carrier)
    (hu : ‖(u : Mat) - 1‖ ≤ δ) : ‖((h * u * h⁻¹ : GLN) : Mat) - 1‖ ≤ δ := by
  have hU := isU_of_mem hh
  have := Units.norm_conj_sub_one_le h (K := 1) ((mul_le_mul hU.norm_le_one hU.inv.norm_le_one
    (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)) hu
  simpa using this

/-- The distances from the identity of the factors of `k₁ = e h₀ υ g⁻¹`, for `h₀` with values in
`G`: `k₁h₀⁻¹` is within `2(a + b + 2c)` of the identity (Core, the proof of
`eq:third-base-centre-bound`). -/
theorem norm_frame_mul_inv_sub_one_le {e h υ g : GLN} {a b c : ℝ} (hh : h ∈ G.carrier)
    (he : ‖(e : Mat) - 1‖ ≤ a) (hυ : ‖(υ : Mat) - 1‖ ≤ b) (hg : ‖(g : Mat) - 1‖ ≤ c)
    (hs : a + b + 2 * c ≤ 1 / 4) :
    ‖((e * h * υ * g⁻¹ * h⁻¹ : GLN) : Mat) - 1‖ ≤ 2 * (a + b + 2 * c) := by
  have ha := (norm_nonneg _).trans he
  have hb := (norm_nonneg _).trans hυ
  have hc := (norm_nonneg _).trans hg
  have hg' := Units.norm_inv_sub_one_le_two_mul g hg (by linarith)
  have e₁ : e * h * υ * g⁻¹ * h⁻¹ = e * (h * υ * h⁻¹) * (h * g⁻¹ * h⁻¹) := by group
  rw [e₁, Units.val_mul, Units.val_mul]
  refine (norm_mul_mul_sub_one_le he (norm_conj_sub_one_le_of_mem_carrier hh hυ)
    (norm_conj_sub_one_le_of_mem_carrier hh hg')).trans ?_
  nlinarith [mul_nonneg ha hb, mul_nonneg ha hc, mul_nonneg hb hc,
    mul_nonneg (mul_nonneg ha hb) hc]

namespace Label.IsThirdPairOperation

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
  {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {Y : Finset (C.pi n ℓ.ord_le).Idx} {eMc : ℕ}
  {hG : G.LieInput} {β β' t e eb α₀ M : ℝ} {cr W₁ V : Config N C.size}
  {H₁ H₂ y₁ S₀ T₁ A H : Form1 N C.size} {v : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
  {w : Site C.size → G.carrier}
  {h₀ : Finset (C.pi n ℓ.ord_le).Idx → GaugeTransform G.carrier (C.cellNum n)}
  {D : ThirdPairData N C.toScales} {f h₁ υ g : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
  {a b c : ℝ} {y : Site C.size}

/-- **`ϖ` is near the identity between the two gauges** (Core, `prop:third-pair`(iii)): at the sites
of the domain `Y₁` farther than `5M_c a_h` from `𝒲₂` at which `χ_♯` does not vanish. -/
theorem norm_transition_sub_one_le
    (h : ℓ.IsThirdPairOperation P 𝒳 Y hG eMc β β' t e eb α₀ cr W₁ V H₁ H₂ y₁ S₀ T₁ A H v w h₀ D)
    (hB : ℓ.IsThirdPairBounded P 𝒳 Y eMc β M T₁ D) (hL : 4 ≤ C.L)
    (hy : y ∈ (C.pi n ℓ.ord_le).unionSites Y)
    (hy₅ : y ∉ siteNbhd D.hole (5 * C.L ^ eMc * C.L ^ P.oldOrder n)) (hχ : D.smooth y ≠ 0) :
    ‖(D.transition y : Mat) - 1‖ ≤ M := by
  have hD := h.isThirdPairData
  obtain ⟨k₀, k₁, k₂⟩ := thirdPair_numbers (C := C) n P hL h.fourteen_le h.eMc_add_two_le
  have hy₆ : y ∈ siteNbhd D.hole ((6 * C.L ^ eMc - 2) * C.L ^ P.oldOrder n) := by
    by_contra hy₆
    exact hχ (hD.isSmoothCutoff.eq_zero y hy₆)
  have h₆ := IsThirdPairData.outer_add_le (P := P) (n := n) (Nat.one_le_pow eMc _ C.L_pos)
  have hy₈ : y ∈ siteNbhd D.hole (8 * C.L ^ eMc * C.L ^ P.oldOrder n) :=
    siteNbhd_mono Subset.rfl (by simp only [mul_assoc] at h₆ ⊢; omega) hy₆
  have hyS : y ∈ ℓ.thirdSurface P 𝒳 Y :=
    mem_inter.2 ⟨hy, mem_inter.2 ⟨siteNbhd_mono Subset.rfl (by rw [mul_assoc]; omega)
      (hD.hole_eq ▸ hy₈), mem_siteNbhd.2 ⟨y, mem_compl.2 fun h' ↦
        hy₅ (subset_siteNbhd _ _ (hD.hole_eq ▸ h')), by simp⟩⟩⟩
  exact hB.transition_le y hyS
    (fun h' ↦ hy₅ (siteNbhd_mono Subset.rfl (by simp only [add_mul, mul_assoc]; omega) h')) hy₈

/-- **The transformation at the centres of the blocks** (Core, `eq:third-base-centre-bound`): at a
site `y` of the domain `Y₁` the product `s(y)t(y)` is within `8e + 4M + 5(a + b + 2c)` of the
identity, for the number `M` of `prop:third-pair`(iii), if outside `𝒲₂`, farther than `5M_c a_h`
from it, the transformation `k₁` of the frame of `c₁` is `e h₀ υ g₁⁻¹` with `h₀` in `G` and
`e`, `υ` and `g₁` within `a`, `b` and `c` of the identity (`lem:chain-link`,
`prop:third-configuration`(iii), `lem:collar-flow`). -/
theorem norm_centreGauge_mul_gauge_sub_one_le
    (h : ℓ.IsThirdPairOperation P 𝒳 Y hG eMc β β' t e eb α₀ cr W₁ V H₁ H₂ y₁ S₀ T₁ A H v w h₀ D)
    (hB : ℓ.IsThirdPairBounded P 𝒳 Y eMc β M T₁ D) (hL : 4 ≤ C.L) (he : e ≤ 1 / 8)
    (hM₀ : 0 ≤ M) (hM : M ≤ 1 / 16) (hh₁ : ∀ x, h₁ x ∈ G.carrier) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hs : a + b + 2 * c ≤ 1 / 4) (hy : y ∈ (C.pi n ℓ.ord_le).unionSites Y)
    (hk : y ∉ siteNbhd (ℓ.chainNbhd P.toOperationParams 𝒳 2)
        (5 * C.L ^ eMc * C.L ^ P.oldOrder n) →
      D.frameGauge y = f y * h₁ y * υ y * (g y)⁻¹ ∧ ‖(f y : Mat) - 1‖ ≤ a ∧
        ‖(υ y : Mat) - 1‖ ≤ b ∧ ‖(g y : Mat) - 1‖ ≤ c) :
    ‖((D.centreGauge (5 * C.L ^ eMc * C.L ^ P.oldOrder n) h₁ y * D.gauge y : GLN) : Mat) - 1‖ ≤
      8 * e + 4 * M + 5 * (a + b + 2 * c) := by
  have he₀ := h.bound_nonneg
  have hD := h.isThirdPairData
  have hI := h.isThirdPairInside
  obtain ⟨k₀, k₁, k₂⟩ := thirdPair_numbers (C := C) n P hL h.fourteen_le h.eMc_add_two_le
  have hdecay (z : Site C.size) :
      oldLayerDecay C.L (P.oldOrder n) (ℓ.toDomainSeq.toDomSeq.sc z) * e ≤ e :=
    mul_le_of_le_one_left he₀ (oldLayerDecay_le_one C.toScales _ _)
  by_cases hyW : y ∈ ℓ.chainNbhd P.toOperationParams 𝒳 2
  · have hb : ‖(D.innerGauge y : Mat) - 1‖ ≤ e := by
      by_cases hy' : y ∈ ℓ.supportPlus
      · exact (hI.innerGauge_le y (h.areSmallOld.mem_thirdBoxInner h.isUnionOfComponents hy
          (k := 0) (subset_siteNbhd _ _ hyW) (fun _ ↦ hy') (by omega))).trans (hdecay y)
      have hr := h.areSmallOld.mem_thirdBox_of_dinf_le h.isUnionOfComponents hy
        (k := 0) (subset_siteNbhd _ _ hyW) (z := y) (by simp)
      have hz : y ∉ ℓ.Ω 1 := fun h ↦ hy' (ℓ.mem_supportPlus_of_dinf_le h (by simp))
      rw [(hI.gauges_one y (mem_sdiff.2 ⟨hr, hz⟩)).1]
      simpa using he₀
    rw [ThirdPairData.centreGauge_mul_gauge_of_mem (hD.hole_eq ▸ hyW)]
    refine (Units.norm_inv_sub_one_le_two_mul _ hb
      (by linarith)).trans ?_
    linarith
  have hyK {k : ℕ} (hk₂ : k ≤ chainWidth C n P.toOperationParams / 4)
      (hyk : y ∈ siteNbhd (ℓ.chainNbhd P.toOperationParams 𝒳 2) k) : y ∈ ℓ.thirdSurface P 𝒳 Y :=
    mem_inter.2 ⟨hy, mem_inter.2 ⟨siteNbhd_mono Subset.rfl hk₂ hyk,
      mem_siteNbhd.2 ⟨y, mem_compl.2 hyW, by simp⟩⟩⟩
  have hyD : y ∉ D.hole := hD.hole_eq ▸ hyW
  by_cases hy₅ : y ∈ siteNbhd (ℓ.chainNbhd P.toOperationParams 𝒳 2)
      (5 * C.L ^ eMc * C.L ^ P.oldOrder n)
  · have hyS := hyK (by rw [mul_assoc]; omega) hy₅
    have hyI := thirdSurface_subset_thirdBoxInner h.areSmallOld h.isUnionOfComponents hyS
    have hy₅' : y ∈ siteNbhd D.hole (5 * C.L ^ eMc * C.L ^ P.oldOrder n) := hD.hole_eq ▸ hy₅
    rw [ThirdPairData.centreGauge_mul_gauge_of_mem_siteNbhd hyD hy₅'
      (hD.isSmoothCutoff.eq_one y hy₅')]
    have hκ : ‖(D.nearGauge y : Mat) - 1‖ ≤ 4 * e := by
      rw [ThirdPairData.nearGauge, Units.val_mul, Units.val_mul]
      refine (norm_mul_mul_sub_one_le ((hI.innerGauge_le y hyI).trans (hdecay y))
        ((hI.realGauge_le y hyI).trans (hdecay y)) (hI.surfaceGauge_le y hyS)).trans ?_
      nlinarith [mul_nonneg he₀ he₀, mul_nonneg (mul_nonneg he₀ he₀) he₀]
    refine (Units.norm_inv_sub_one_le_two_mul _ hκ (by linarith)).trans ?_
    linarith
  have hy₅' : y ∉ siteNbhd D.hole (5 * C.L ^ eMc * C.L ^ P.oldOrder n) := hD.hole_eq ▸ hy₅
  -- the factor `e^{-iχ_♯λ}`, which is `1` beyond `6M_c a_h`
  have hE : ‖((expU (Complex.I • D.twist y) : GLN) : Mat) - 1‖ ≤ 4 * M ∧
      (D.smooth y = 1 → ‖(D.transition y : Mat) - 1‖ < 1) := by
    by_cases hχ : D.smooth y = 0
    · refine ⟨?_, fun h' ↦ absurd (hχ.symm.trans h') zero_ne_one⟩
      rw [ThirdPairData.twist, hχ]
      simpa using hM₀
    · have hϖ := h.norm_transition_sub_one_le hB hL hy hy₅' hχ
      exact ⟨ThirdPairData.norm_expU_twist_sub_one_le (hD.isSmoothCutoff.mem_Icc y) hϖ
        (by linarith), fun _ ↦ hϖ.trans_lt (by linarith)⟩
  obtain ⟨hk₁, hf, hυ, hg⟩ := hk hy₅
  rw [ThirdPairData.centreGauge_mul_gauge_of_notMem hy₅' hE.2, hk₁, Units.val_mul]
  have hu : h₁ y * (D.boxGauge y)⁻¹ ∈ G.carrier :=
    mul_mem (hh₁ y) (inv_mem (hD.boxGauge_mem h.isSecondBoxes.gauge_mem y))
  have hq := norm_frame_mul_inv_sub_one_le (hh₁ y) hf hυ hg hs
  have hq' := Units.norm_inv_sub_one_le_two_mul _ hq (by linarith)
  have hF := norm_conj_sub_one_le_of_mem_carrier hu hE.1
  have hs₀ : 0 ≤ a + b + 2 * c := by positivity
  have hp := one_add_norm_mul_sub_one
    ((h₁ y * (D.boxGauge y)⁻¹ * expU (Complex.I • D.twist y) * (h₁ y * (D.boxGauge y)⁻¹)⁻¹ : GLN) :
      Mat) (((f y * h₁ y * υ y * (g y)⁻¹ * (h₁ y)⁻¹)⁻¹ : GLN) : Mat)
  have hp' := hp.trans (mul_le_mul (add_le_add_right hF 1) (add_le_add_right hq' 1)
    (by positivity) (by positivity))
  nlinarith [mul_nonneg hs₀ (by linarith : (0 : ℝ) ≤ 1 / 16 - M)]

end Label.IsThirdPairOperation

end CoreLean.WilsonLoop

end
