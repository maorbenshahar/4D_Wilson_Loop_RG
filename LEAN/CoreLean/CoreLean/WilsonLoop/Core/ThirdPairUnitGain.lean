module

public import CoreLean.WilsonLoop.Core.ThirdPairMoved
public import CoreLean.WilsonLoop.Core.UnitRegularField

/-!
# The gain of finer units in `𝒲₂ ∪ K₂`

Core, `eq:unit-gain`: at a site `x` of `𝒲₂ ∪ K₂` in the layer `j ≤ h` of the old sequence, a bound
`λ_j e` in the unit `a_j` is the bound `𝗐(x; a) e` in a unit `a ≤ a_j`, with the gain
`𝗐(x; a) = λ_j a/a_j ≤ 1`, `λ_j = L^{-16 max{h - j - 2, 0}}`.

## Main definitions

* `Label.unitGain`: the number `𝗐(x; a)`.
* `Label.unitGainOn`: the number `𝗐_S(a')`, the supremum over the sites of `S` in `𝒲₂ ∪ K₂`.

## Main statements

* `Label.AreSmallOld.sc_label_eq_oldOrder`: the layer on `K₂` is `h`.
* `Label.AreSmallOld.unitGain_eq_of_mem_thirdSurface`: `𝗐(x; a) = a/a_h` on `K₂`.
* `Label.unitGain_le_mul_div`: `𝗐(x; a) ≤ L² a/a_h`.
* `Label.unitGain_le_unitGainOn`, `Label.unitGainOn_le`, `Label.unitGainOn_eq_zero`: the supremum.
* `Label.AreSmallOld.unitGainOn_le_mul_div`: `𝗐_S(a') ≤ L² b/a_h` for units of at most `b`.
* `Label.pow_mul_le_unitGain`: bounds in the unit of the layer of a neighbouring site.

## References

* Core, `eq:unit-gain`, `prop:third-inside`.
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks CubeGrid LatticeKappa SmallFieldBlocks Transports

/-- `λ_j = 1` for `h ≤ j + 2`. -/
theorem oldLayerDecay_eq_one {L h j : ℕ} (hj : h ≤ j + 2) : oldLayerDecay L h j = 1 := by
  rw [oldLayerDecay, show h - j - 2 = 0 by omega, mul_zero, pow_zero, inv_one]

/-- `λ_j a_j⁻¹ ≤ L² a_h⁻¹` for `j ≤ h` (Core, after `eq:unit-gain`). -/
theorem oldLayerDecay_div_spacing_le (S : Scales) {h j : ℕ} (hj : j ≤ h) :
    oldLayerDecay S.L h j / S.spacing j ≤ (S.L : ℝ) ^ 2 / S.spacing h := by
  have h := spacing_pow_mul_oldLayerDecay_le_pow S (k := 1) (by norm_num) hj
  rw [pow_one, pow_one, mul_one] at h
  rw [div_le_div_iff₀ (S.spacing_pos _) (S.spacing_pos _), mul_comm]
  exact h

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
  {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {Y : Finset (C.pi n ℓ.ord_le).Idx}
  {S : Finset (Site C.size)} {a' : Site C.size → ℝ} {x z : Site C.size} {a b c : ℝ}

namespace Label

variable (ℓ P) in
/-- **The gain `𝗐(x; a) = λ_{o(x)} a/a_{o(x)}`** (Core, `eq:unit-gain`) of a unit `a` at a site `x`
in the layer `o(x)` of the label. -/
def unitGain (x : Site C.size) (a : ℝ) : ℝ :=
  oldLayerDecay C.L (P.oldOrder n) (ℓ.toDomainSeq.toDomSeq.sc x) *
    (a / C.spacing (ℓ.toDomainSeq.toDomSeq.sc x))

variable (ℓ P 𝒳 Y) in
/-- **The number `𝗐_S(a')`** (Core, after `eq:unit-gain`): the supremum of `𝗐(x; a'(x))` over the
sites `x` of `S` in `𝒲₂ ∪ K₂`, and zero if there is none. -/
def unitGainOn (S : Finset (Site C.size)) (a' : Site C.size → ℝ) : ℝ :=
  ⨆ x : ↥(S ∩ (ℓ.chainNbhd P.toOperationParams 𝒳 2 ∪ ℓ.thirdSurface P 𝒳 Y)),
    ℓ.unitGain P x (a' x)

/-! ### The gain at a site -/

theorem unitGain_nonneg (ha : 0 ≤ a) : 0 ≤ ℓ.unitGain P x a :=
  mul_nonneg (oldLayerDecay_nonneg _ _ _) (div_nonneg ha (C.spacing_pos _).le)

theorem unitGain_mono (h : a ≤ b) : ℓ.unitGain P x a ≤ ℓ.unitGain P x b :=
  mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h (C.spacing_pos _).le)
    (oldLayerDecay_nonneg _ _ _)

/-- `𝗐(x; a) ≤ 1` for a unit of at most that of the layer (Core, `eq:unit-gain`). -/
theorem unitGain_le_one (ha : 0 ≤ a) (h : a ≤ C.spacing (ℓ.toDomainSeq.toDomSeq.sc x)) :
    ℓ.unitGain P x a ≤ 1 :=
  (mul_le_of_le_one_left (div_nonneg ha (C.spacing_pos _).le)
    (oldLayerDecay_le_one C.toScales _ _)).trans ((div_le_one (C.spacing_pos _)).2 h)

/-- **`𝗐(x; a) ≤ L² a/a_h`** in the layers `j ≤ h` (Core, after `eq:unit-gain`). -/
theorem unitGain_le_mul_div (hx : ℓ.toDomainSeq.toDomSeq.sc x ≤ P.oldOrder n) (ha : 0 ≤ a) :
    ℓ.unitGain P x a ≤ (C.L : ℝ) ^ 2 * (a / C.spacing (P.oldOrder n)) := by
  have h := mul_le_mul_of_nonneg_right (oldLayerDecay_div_spacing_le C.toScales hx) ha
  rw [unitGain]
  calc _ = oldLayerDecay C.L (P.oldOrder n) (ℓ.toDomainSeq.toDomSeq.sc x) /
        C.spacing (ℓ.toDomainSeq.toDomSeq.sc x) * a := by ring
    _ ≤ _ := h
    _ = _ := by ring

/-- **A bound in the unit of the layer of a neighbouring site, in a finer unit** (Core, the proof of
`lem:third-gauge-regular`): if `a` is at most the unit at `x`, and the layers of `x` and `z` differ
by one at most, a quantity with the bound `λ_j e a_j^{-k}`, `1 ≤ k ≤ 16`, for the layer `j` of `z`,
is at most `L¹⁶ 𝗐(x; a) e a^{-k}`. -/
theorem pow_mul_le_unitGain {q e : ℝ} {k : ℕ} (hk₁ : 1 ≤ k) (hk : k ≤ 16) (he : 0 ≤ e) (ha : 0 ≤ a)
    (hax : a ≤ C.spacing (ℓ.toDomainSeq.toDomSeq.sc x))
    (h₁ : ℓ.toDomainSeq.toDomSeq.sc z ≤ ℓ.toDomainSeq.toDomSeq.sc x + 1)
    (h₂ : ℓ.toDomainSeq.toDomSeq.sc x ≤ ℓ.toDomainSeq.toDomSeq.sc z + 1)
    (hq : C.spacing (ℓ.toDomainSeq.toDomSeq.sc z) ^ k * q ≤
      oldLayerDecay C.L (P.oldOrder n) (ℓ.toDomainSeq.toDomSeq.sc z) * e) :
    a ^ k * q ≤ (C.L : ℝ) ^ 16 * ℓ.unitGain P x a * e := by
  set i := ℓ.toDomainSeq.toDomSeq.sc z
  set j := ℓ.toDomainSeq.toDomSeq.sc x with hj
  have hi := C.spacing_pos i
  have hj₀ := C.spacing_pos j
  have hdec := oldLayerDecay_mul_inv_spacing_pow_le C.toScales (P.oldOrder n) hk h₁ h₂
  have hq' : q ≤ oldLayerDecay C.L (P.oldOrder n) i * (C.spacing i)⁻¹ ^ k * e := by
    rw [inv_pow, mul_right_comm, ← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm]
    exact hq
  have hr₀ : 0 ≤ a / C.spacing j := div_nonneg ha hj₀.le
  have hr : (a / C.spacing j) ^ k ≤ a / C.spacing j :=
    pow_le_of_le_one hr₀ ((div_le_one hj₀).2 hax) (by omega)
  calc a ^ k * q ≤ a ^ k * (oldLayerDecay C.L (P.oldOrder n) i * (C.spacing i)⁻¹ ^ k * e) := by
        gcongr
    _ ≤ a ^ k * ((C.L : ℝ) ^ 16 *
        (oldLayerDecay C.L (P.oldOrder n) j * (C.spacing j)⁻¹ ^ k) * e) := by gcongr
    _ = (C.L : ℝ) ^ 16 * (oldLayerDecay C.L (P.oldOrder n) j * (a / C.spacing j) ^ k) * e := by
        rw [div_pow, inv_pow]; ring
    _ ≤ (C.L : ℝ) ^ 16 * (oldLayerDecay C.L (P.oldOrder n) j * (a / C.spacing j)) * e := by
        have := oldLayerDecay_nonneg C.L (P.oldOrder n) j
        gcongr

/-! ### The supremum over a set -/

theorem unitGain_le_unitGainOn (hx : x ∈ S)
    (hx' : x ∈ ℓ.chainNbhd P.toOperationParams 𝒳 2 ∪ ℓ.thirdSurface P 𝒳 Y) :
    ℓ.unitGain P x (a' x) ≤ ℓ.unitGainOn P 𝒳 Y S a' :=
  le_ciSup (f := fun x : ↥(S ∩ (ℓ.chainNbhd P.toOperationParams 𝒳 2 ∪ ℓ.thirdSurface P 𝒳 Y)) ↦
    ℓ.unitGain P x (a' x)) (Set.finite_range _).bddAbove ⟨x, mem_inter.2 ⟨hx, hx'⟩⟩

theorem unitGainOn_le (hc : 0 ≤ c) (h : ∀ x ∈ S,
    x ∈ ℓ.chainNbhd P.toOperationParams 𝒳 2 ∪ ℓ.thirdSurface P 𝒳 Y → ℓ.unitGain P x (a' x) ≤ c) :
    ℓ.unitGainOn P 𝒳 Y S a' ≤ c :=
  Real.iSup_le (fun x ↦ h x (mem_inter.1 x.2).1 (mem_inter.1 x.2).2) hc

theorem unitGainOn_nonneg (ha : ∀ x ∈ S, 0 ≤ a' x) : 0 ≤ ℓ.unitGainOn P 𝒳 Y S a' :=
  Real.iSup_nonneg fun x ↦ unitGain_nonneg (ha x (mem_inter.1 x.2).1)

/-- `𝗐_S(a') = 0` if `S` does not meet `𝒲₂ ∪ K₂`. -/
theorem unitGainOn_eq_zero
    (h : Disjoint S (ℓ.chainNbhd P.toOperationParams 𝒳 2 ∪ ℓ.thirdSurface P 𝒳 Y)) :
    ℓ.unitGainOn P 𝒳 Y S a' = 0 := by
  have : IsEmpty ↥(S ∩ (ℓ.chainNbhd P.toOperationParams 𝒳 2 ∪ ℓ.thirdSurface P 𝒳 Y)) :=
    ⟨fun x ↦ disjoint_left.1 h (mem_inter.1 x.2).1 (mem_inter.1 x.2).2⟩
  exact Real.iSup_of_isEmpty _

theorem unitGainOn_le_one (ha : ∀ x ∈ S, 0 ≤ a' x)
    (h : ∀ x ∈ S, a' x ≤ C.spacing (ℓ.toDomainSeq.toDomSeq.sc x)) :
    ℓ.unitGainOn P 𝒳 Y S a' ≤ 1 :=
  unitGainOn_le zero_le_one fun x hx _ ↦ unitGain_le_one (ha x hx) (h x hx)

namespace AreSmallOld

variable (h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳) (hY : Cubes.IsUnionOfComponents 𝒳 Y)
include h𝒳 hY

/-- **On `K₂` the layer of the old sequence is `h`** (Core, after `eq:unit-gain`). -/
theorem sc_label_eq_oldOrder (hx : x ∈ ℓ.thirdSurface P 𝒳 Y) :
    ℓ.toDomainSeq.toDomSeq.sc x = P.oldOrder n := by
  have hb := thirdBoxInner_subset_thirdBox (thirdSurface_subset_thirdBoxInner h𝒳 hY hx)
  refine le_antisymm (h𝒳.sc_label_le_oldOrder hb) ?_
  have h := h𝒳.chainCollar_subset_chainOldΩ (mem_chainCollar.2 ⟨(mem_inter.1 (mem_inter.1 hb).1).2,
    disjoint_left.1 h𝒳.disjoint_thirdSurface_chainNbhd_one hx⟩)
  rwa [chainOldΩ_of_le_oldOrder le_rfl, ← le_sc_iff] at h

/-- **`𝗐(x; a) = a/a_h` on `K₂`** (Core, after `eq:unit-gain`). -/
theorem unitGain_eq_of_mem_thirdSurface (hx : x ∈ ℓ.thirdSurface P 𝒳 Y) (a : ℝ) :
    ℓ.unitGain P x a = a / C.spacing (P.oldOrder n) := by
  rw [unitGain, h𝒳.sc_label_eq_oldOrder hY hx, oldLayerDecay_eq_one (by omega), one_mul]

/-- **`𝗐_S(a') ≤ L² b/a_h`** for a set `S` in `Y₁` and units of at most `b` (Core, after
`eq:unit-gain`). -/
theorem unitGainOn_le_mul_div (hS : S ⊆ (C.pi n ℓ.ord_le).unionSites Y) (hb : 0 ≤ b)
    (ha : ∀ x ∈ S, 0 ≤ a' x) (h : ∀ x ∈ S, a' x ≤ b) :
    ℓ.unitGainOn P 𝒳 Y S a' ≤ (C.L : ℝ) ^ 2 * (b / C.spacing (P.oldOrder n)) := by
  have hh := C.spacing_pos (P.oldOrder n)
  refine unitGainOn_le (by positivity) fun x hx hx' ↦ ?_
  have hbox : x ∈ ℓ.thirdBoxRegion P 𝒳 Y := (mem_union.1 hx').elim
    (fun h ↦ h𝒳.mem_thirdBox_of_dinf_le hY (hS hx) (k := 0) (subset_siteNbhd _ _ h) (by simp))
    fun h ↦ (mem_inter.1 (thirdBoxInner_subset_thirdBox (thirdSurface_subset_thirdBoxInner
      h𝒳 hY h))).1
  refine (unitGain_le_mul_div (h𝒳.sc_label_le_oldOrder_of_mem_region hbox) (ha x hx)).trans ?_
  have := h x hx
  gcongr

end AreSmallOld

end Label

end CoreLean.WilsonLoop

end
