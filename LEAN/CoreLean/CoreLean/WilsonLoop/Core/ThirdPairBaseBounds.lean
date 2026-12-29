module

public import CoreLean.WilsonLoop.Core.ThirdPairBaseReference
public import CoreLean.WilsonLoop.Core.TwoUnitBound

/-!
# The bounds of the third configuration over the gauge field of the third pair

Core, `prop:third-pair-base`, "The first and the third condition".  The form `A''` with
`R = e^{ia₀A''}U_R` of the third pair satisfies the first and the third condition of `eq:base` in
the units of an operation of a lower order.  There are three cases.

* In `𝒲₂` and within `M_c a_h` of it the bounds are those of `prop:third-pair`(v), in the unit of
  the layer of the label.
* At the other sites within `9M_c a_h` of `𝒲₂` they are those of `prop:third-pair`(iii), in the unit
  `a_h` at the trivial gauge field, converted to `U_R = e^{ia₀A_R}`.
* At the sites farther than `(9M_c - 2)a_h` the form is `Ad_ṽ A'₁`, with the bounds of `A'₁` which
  the proposition assumes.

In the first two cases a finer unit `a` gives the factor `𝗐(x; a)`, which is `eq:third-base-reset`.

## Main statements

* `Label.IsThirdPairOperation.isUnitBoundAt_form`: the first two cases, in the unit of the layer.
* `Label.IsThirdPairOperation.isTwoUnitBoundAt_form_of_far`: the third case.
* `Label.IsThirdPairOperation.exists_isTwoUnitBoundAt_gauge`: `eq:third-base-reset`.
* `Label.IsThirdPairOperation.exists_isTwoUnitBoundAt_gauge_max`: the first and the third condition
  with the constant `τ₁`.
* `Label.IsThirdPairOperation.eqOnBondsIn_config_and_form_mem`: `R = e^{ia₀A''}U_R` on the bonds
  of the domain `Y₁`, with values of `A''` in `𝔤^c`.

## Implementation notes

* **The set where the two sources of the bounds meet.**  `prop:third-pair`(iii) bounds `A''` within
  `9M_c a_h` of `𝒲₂`, and the third case begins at `(9M_c - 2)a_h`, so that no site is left out.
* **A spacing greater than `a_h`.**  The spacing `b` is at most the unit of the old sequence.  Where
  this is `a_j` with `j > h`, the site is at a distance greater than `M a_{j-1}` from `𝒲₂`, by
  `eq:separation`, so that also then the sites within `b` lie beyond `8M_c a_h`.

## References

* Core, `prop:third-pair-base`, `eq:third-base-reset`, `prop:third-pair`, `eq:separation`.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks CubeGrid LatticeKappa SmallFieldBlocks Transports

variable {N : ℕ} {G : GaugeGroup N}

namespace Label

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
  {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {Y : Finset (C.pi n ℓ.ord_le).Idx} {eMc : ℕ}

/-- The sites of `Y₁` outside `𝒲₂` and near it lie in `K₂`. -/
theorem mem_thirdSurface_of_mem_siteNbhd {x : Site C.size} {k : ℕ}
    (hx : x ∈ (C.pi n ℓ.ord_le).unionSites Y) (hx₀ : x ∉ ℓ.chainNbhd P.toOperationParams 𝒳 2)
    (hx' : x ∈ siteNbhd (ℓ.chainNbhd P.toOperationParams 𝒳 2) k)
    (hk : k ≤ chainWidth C n P.toOperationParams / 4) : x ∈ ℓ.thirdSurface P 𝒳 Y :=
  mem_inter.2 ⟨hx, mem_inter.2 ⟨siteNbhd_mono Subset.rfl hk hx',
    mem_siteNbhd.2 ⟨x, mem_compl.2 hx₀, by simp⟩⟩⟩

/-- The sites of `Y₁` within `9M_c a_h` of `𝒲₂` lie in `𝒲₂ ∪ K₂`. -/
theorem mem_union_thirdSurface_of_mem_siteNbhd (hL : 4 ≤ C.L) (h14 : 14 ≤ C.L ^ eMc)
    (heMc : eMc + 2 ≤ C.eM) {x : Site C.size} (hx : x ∈ (C.pi n ℓ.ord_le).unionSites Y)
    (hx' : x ∈ siteNbhd (ℓ.chainNbhd P.toOperationParams 𝒳 2)
      (9 * C.L ^ eMc * C.L ^ P.oldOrder n)) :
    x ∈ ℓ.chainNbhd P.toOperationParams 𝒳 2 ∪ ℓ.thirdSurface P 𝒳 Y := by
  obtain ⟨-, -, k₂⟩ := thirdPair_numbers (C := C) n P hL h14 heMc
  by_cases hxW : x ∈ ℓ.chainNbhd P.toOperationParams 𝒳 2
  · exact mem_union_left _ hxW
  · exact mem_union_right _ (mem_thirdSurface_of_mem_siteNbhd hx hxW hx'
      (by rw [mul_assoc]; omega))

namespace IsThirdPairOperation

variable [NeZero N] {hG : G.LieInput} {β β' t e eb α₀ M : ℝ} {cr W₁ V : Config N C.size}
  {H₁ H₂ y₁ S₀ T₁ A H : Form1 N C.size} {v : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
  {w : Site C.size → G.carrier}
  {h₀ : Finset (C.pi n ℓ.ord_le).Idx → GaugeTransform G.carrier (C.cellNum n)}
  {D : ThirdPairData N C.toScales}

/-- **`A''` near `𝒲₂`, in the unit of the layer** (Core, `prop:third-pair-base`, "The first and the
third condition", the first two cases), over the gauge field `U_R`. -/
theorem isUnitBoundAt_form
    (h : ℓ.IsThirdPairOperation P 𝒳 Y hG eMc β β' t e eb α₀ cr W₁ V H₁ H₂ y₁ S₀ T₁ A H v w h₀ D)
    (hB : ℓ.IsThirdPairBounded P 𝒳 Y eMc β M T₁ D) (hL : 4 ≤ C.L) (he : e ≤ 1 / 1536)
    (hM₀ : 0 ≤ M) (hM : M ≤ 1 / 32) {x : Site C.size} (hx : x ∈ (C.pi n ℓ.ord_le).unionSites Y)
    (hx' : x ∈ siteNbhd (ℓ.chainNbhd P.toOperationParams 𝒳 2)
      (9 * C.L ^ eMc * C.L ^ P.oldOrder n)) :
    IsUnitBoundAt C.toScales D.gaugeField D.form
      (ℓ.toDomainSeq.toDomSeq.sc x) (C.L ^ ℓ.toDomainSeq.toDomSeq.sc x) β x
      (oldLayerDecay C.L (P.oldOrder n) (ℓ.toDomainSeq.toDomSeq.sc x) * (125 * e + 3 * M))
      (oldLayerDecay C.L (P.oldOrder n) (ℓ.toDomainSeq.toDomSeq.sc x) * (125 * e + 3 * M)) := by
  have he₀ := h.bound_nonneg
  have hD := h.isThirdPairData
  have h𝒳 := h.areSmallOld
  have hY := h.isUnionOfComponents
  obtain ⟨k₀, k₁, k₂⟩ := thirdPair_numbers (C := C) n P hL h.fourteen_le h.eMc_add_two_le
  set lam := oldLayerDecay C.L (P.oldOrder n) (ℓ.toDomainSeq.toDomSeq.sc x) with hl
  have hl₀ : 0 ≤ lam := oldLayerDecay_nonneg _ _ _
  by_cases hnear : x ∈ siteNbhd (ℓ.chainNbhd P.toOperationParams 𝒳 2)
      (C.L ^ eMc * C.L ^ P.oldOrder n)
  · have key := h.isThirdPairInside.isUnitBoundAt_form hD h𝒳 hY hL h.fourteen_le h.eMc_add_two_le
      h.isGField_half h.exponent_le_one he he₀ hx hnear
    exact key.mono (by nlinarith) (by nlinarith)
  have hxW : x ∉ ℓ.chainNbhd P.toOperationParams 𝒳 2 := fun h' ↦ hnear (subset_siteNbhd _ _ h')
  have hxK := mem_thirdSurface_of_mem_siteNbhd hx hxW hx' (by rw [mul_assoc]; omega)
  have hj := h𝒳.sc_label_eq_oldOrder hY hxK
  have hl₁ : lam = 1 := by rw [hl, hj, oldLayerDecay_eq_one (by omega)]
  have hf := hB.form_le x hxK (hD.hole_eq ▸ hx') fun h' ↦ absurd (hD.hole_eq ▸ h') hxW
  have hg := hB.gaugeForm_le x hxK
  have hin (p) (hp : d1 x p ≤ C.L ^ P.oldOrder n) : IsInnerSite (ℓ.thirdSurface P 𝒳 Y) p :=
    isInnerSite_of_forall_dinf_le (r := C.L ^ P.oldOrder n)
      (fun z hz ↦ mem_thirdSurface_of_dinf_le h𝒳 hY hxK hxW hx' hz (by rw [mul_assoc]; omega))
      ((dinf_le_d1 x p).trans hp)
  have key := (hf.expMul (fun _ _ ↦ one_mem _ : IsGField G 1) le_rfl h.exponent_le_one hM
    hg.unitNorm_le).congr_config hin (U' := D.gaugeField) fun b hb ↦ by
      rw [hB.gaugeField_eq b hb, expMul]
      exact mul_one _
  rw [hj, hl₁, one_mul]
  exact key.mono (by linarith) (by linarith)

omit [NeZero N] in
/-- **The sites within the spacing `b` of a site which is farther than `(9M_c - 2)a_h` from `𝒲₂`
lie beyond `8M_c a_h`** (Core, the proof of `prop:third-pair-base`), with two bonds to spare, if `b`
is at most the unit of the old sequence. -/
theorem notMem_siteNbhd_of_spacing_le
    (h : ℓ.IsThirdPairOperation P 𝒳 Y hG eMc β β' t e eb α₀ cr W₁ V H₁ H₂ y₁ S₀ T₁ A H v w h₀ D)
    (hL : 28 ≤ C.L) {x p : Site C.size} {b : ℝ}
    (hx : x ∉ siteNbhd (ℓ.chainNbhd P.toOperationParams 𝒳 2)
      ((9 * C.L ^ eMc - 2) * C.L ^ P.oldOrder n))
    (hb : b ≤ (h.areSmallOld.chainOldSeq hL).spacingAt x)
    (hp : C.spacing 0 * dinf x p ≤ b + 2 * C.spacing 0) :
    p ∉ siteNbhd (ℓ.chainNbhd P.toOperationParams 𝒳 2) (8 * C.L ^ eMc * C.L ^ P.oldOrder n) := by
  obtain ⟨k₀, k₁, k₂⟩ := thirdPair_numbers (C := C) n P (by omega) h.fourteen_le h.eMc_add_two_le
  set s := (h.areSmallOld.chainOldSeq hL).toDomSeq.sc x with hs
  have hd : dinf x p ≤ C.L ^ s + 2 := by
    have h₀ := C.spacing_pos 0
    have e₁ : C.spacing s = C.L ^ s * C.spacing 0 := by
      have := C.spacing_div_spacing s 0
      rw [div_eq_iff h₀.ne'] at this
      simpa using this
    have h₁ : C.spacing 0 * dinf x p ≤ C.spacing 0 * ((C.L ^ s + 2 : ℕ) : ℝ) := by
      push_cast
      calc _ ≤ C.spacing s + 2 * C.spacing 0 := hp.trans (by gcongr; exact hb)
        _ = _ := by rw [e₁]; ring
    exact_mod_cast le_of_mul_le_mul_left h₁ h₀
  rcases le_or_gt s (P.oldOrder n) with hsh | hsh
  · have h₂ := Nat.pow_le_pow_right C.L_pos hsh
    refine notMem_siteNbhd_of_dinf_le hx (hd.trans (Nat.add_le_add_right h₂ 2)) ?_
    simp only [tsub_mul, mul_assoc]
    omega
  · intro hp'
    obtain ⟨z, hz, hpz⟩ := mem_siteNbhd.1 hp'
    have hxs : x ∈ ℓ.chainOldΩ P.toOperationParams 𝒳 s :=
      (h.areSmallOld.chainOldSeq hL).toDomSeq.mem_sc x
    have h₁ := h.areSmallOld.distGE_chainNbhd_chainOldΩ_of_lt hL hsh z hz x hxs
    have h₂ := dinf_triangle x p z
    rw [dinf_comm x z] at h₂
    obtain ⟨i, hi⟩ : ∃ i, s = i + 1 := ⟨s - 1, by omega⟩
    rw [hi, Nat.add_sub_cancel] at h₁
    rw [hi, pow_succ] at hd
    have h₃ : C.L ^ P.oldOrder n ≤ C.L ^ i := Nat.pow_le_pow_right C.L_pos (by omega)
    have h₄ : C.L ^ eMc * C.L ^ 2 ≤ C.M := by
      rw [← pow_add]
      exact Nat.pow_le_pow_right C.L_pos h.eMc_add_two_le
    have h₅ := Nat.mul_le_mul_right (C.L ^ i) h₄
    have h₆ : 0 < C.L ^ i := pow_pos C.L_pos _
    have h₇ := Nat.mul_le_mul_left (8 * C.L ^ eMc) h₃
    have h₈ : 8 * C.L ^ eMc + C.L + 2 ≤ C.L ^ eMc * C.L ^ 2 := by
      have j₁ := Nat.mul_le_mul_left (C.L ^ eMc) hL
      have j₂ := Nat.mul_le_mul_right C.L h.fourteen_le
      have j₃ := Nat.mul_le_mul_left (C.L ^ eMc * C.L) hL
      rw [sq, ← mul_assoc]
      omega
    have h₉ := Nat.mul_le_mul_right (C.L ^ i) h₈
    have h₁₀ : (8 * C.L ^ eMc + C.L + 2) * C.L ^ i =
        8 * C.L ^ eMc * C.L ^ i + C.L ^ i * C.L + 2 * C.L ^ i := by ring
    omega

/-- **`A''` far from `𝒲₂`** (Core, `prop:third-pair-base`, "The first and the third condition", the
last case): there it is `Ad_ṽ A'₁` over `U_R = U^ṽ`, with `W₁ = e^{ia₀A'₁}U`, and has the bounds of
`A'₁`. -/
theorem isTwoUnitBoundAt_form_of_far
    (h : ℓ.IsThirdPairOperation P 𝒳 Y hG eMc β β' t e eb α₀ cr W₁ V H₁ H₂ y₁ S₀ T₁ A H v w h₀ D)
    (hL : 28 ≤ C.L) {A₁ : Form1 N C.size}
    (hW : EqOnBondsIn ((C.pi n ℓ.ord_le).unionSites Y \ ℓ.chainNbhd P.toOperationParams 𝒳 2) W₁
      (expMul (C.spacing 0 : ℂ) A₁ D.base))
    (hA : ∀ b ∈ bondsIn ((C.pi n ℓ.ord_le).unionSites Y \ ℓ.chainNbhd P.toOperationParams 𝒳 2),
      C.spacing 0 * ‖A₁ b.1 b.2‖ < Real.log 2) {x : Site C.size} {a b β₁ σ : ℝ}
    (hx : x ∉ siteNbhd (ℓ.chainNbhd P.toOperationParams 𝒳 2)
      ((9 * C.L ^ eMc - 2) * C.L ^ P.oldOrder n))
    (hb₀ : 0 ≤ b) (hb : b ≤ (h.areSmallOld.chainOldSeq hL).spacingAt x)
    (hY : ∀ p, C.spacing 0 * dinf x p ≤ b + 2 * C.spacing 0 → p ∈ (C.pi n ℓ.ord_le).unionSites Y)
    (H₀ : IsTwoUnitBoundAt C.toScales D.base A₁ a b β₁ x σ) :
    IsTwoUnitBoundAt C.toScales D.gaugeField D.form a b β₁ x σ := by
  have hD := h.isThirdPairData
  have hv := h.isSecondBoxes.gauge_mem
  obtain ⟨-, -, e₁, e₂⟩ := hD.eq_frame_of_far hG hv h.isThirdPairInput.third_eq
    (hD.hole_eq ▸ hW) (hD.hole_eq ▸ hA)
  refine ((IsTwoUnitBoundAt.gauge_iff (hD.boxGauge_mem hv)).2 H₀).congr hb₀ fun p hp μ ↦ ?_
  have h₀ := C.spacing_pos 0
  have hin (q : Site C.size) (hq : dinf x q ≤ d1 x p + 2) :
      q ∈ (C.pi n ℓ.ord_le).unionSites Y \
        siteNbhd D.hole (8 * C.L ^ eMc * C.L ^ P.oldOrder n) := by
    have hq' : C.spacing 0 * dinf x q ≤ b + 2 * C.spacing 0 :=
      (mul_le_mul_of_nonneg_left (by exact_mod_cast hq : (dinf x q : ℝ) ≤ d1 x p + 2) h₀.le).trans
        (by linarith)
    exact mem_sdiff.2 ⟨hY q hq', hD.hole_eq ▸ h.notMem_siteNbhd_of_spacing_le hL hx hb hq'⟩
  have d₀ := dinf_le_d1 x p
  have d₁ (q : Site C.size) (ν) : dinf x (q + unit _ ν) ≤ dinf x q + 1 :=
    (dinf_triangle x q _).trans (Nat.add_le_add_left (dinf_self_add_unit q ν) _)
  have hbond (q : Site C.size) (hq : dinf x q ≤ d1 x p + 1) (ν : Fin 4) :
      (ν, q) ∈ bondsIn ((C.pi n ℓ.ord_le).unionSites Y \
        siteNbhd D.hole (8 * C.L ^ eMc * C.L ^ P.oldOrder n)) :=
    mem_bondsIn.2 ⟨hin q (by omega), hin _ ((d₁ q ν).trans (by omega))⟩
  exact ⟨(e₁ _ (hbond p (by omega) μ)).symm, (e₂ _ (hbond p (by omega) μ)).symm,
    fun ν ↦ (e₂ _ (hbond _ ((d₁ p ν).trans (by omega)) μ)).symm⟩

/-- **`R = e^{ia₀A''}U_R` on the bonds of the domain `Y₁`, with values of `A''` in `𝔤^c`** (Core,
`prop:third-pair`, as `prop:third-pair-base` uses it): the first two conditions of `eq:base`.  The
fields `T''` and `A'₁` have their values in `𝔤^c` by hypothesis. -/
theorem eqOnBondsIn_config_and_form_mem
    (h : ℓ.IsThirdPairOperation P 𝒳 Y hG eMc β β' t e eb α₀ cr W₁ V H₁ H₂ y₁ S₀ T₁ A H v w h₀ D)
    (hB : ℓ.IsThirdPairBounded P 𝒳 Y eMc β M T₁ D) (hL : 4 ≤ C.L) (he : e ≤ 1 / 1536)
    (hM : M ≤ 1 / 256) {A₁ : Form1 N C.size}
    (hW : EqOnBondsIn ((C.pi n ℓ.ord_le).unionSites Y \ ℓ.chainNbhd P.toOperationParams 𝒳 2) W₁
      (expMul (C.spacing 0 : ℂ) A₁ D.base))
    (hA : ∀ b ∈ bondsIn ((C.pi n ℓ.ord_le).unionSites Y \ ℓ.chainNbhd P.toOperationParams 𝒳 2),
      A₁ b.1 b.2 ∈ G.lieC ∧ C.spacing 0 * ‖A₁ b.1 b.2‖ < Real.log 2)
    (hT : ∀ b ∈ bondsIn (ℓ.thirdSurface P 𝒳 Y),
      D.nearForm T₁ (5 * C.L ^ eMc * C.L ^ P.oldOrder n) b.1 b.2 ∈ G.lieC) :
    ∀ b ∈ bondsIn ((C.pi n ℓ.ord_le).unionSites Y),
      D.config b.1 b.2 = expMul (C.spacing 0 : ℂ) D.form D.gaugeField b.1 b.2 ∧
        D.form b.1 b.2 ∈ G.lieC := by
  intro b hb
  have he₀ := h.bound_nonneg
  have hD := h.isThirdPairData
  have hI := h.isThirdPairInside
  have h𝒳 := h.areSmallOld
  have hY := h.isUnionOfComponents
  have hv := hD.boxGauge_mem h.isSecondBoxes.gauge_mem
  have h14 := h.fourteen_le
  have heMc := h.eMc_add_two_le
  obtain ⟨k₀, k₁, k₂⟩ := thirdPair_numbers (C := C) n P hL h14 heMc
  obtain ⟨m₁, m₂⟩ := mem_bondsIn.1 hb
  have step := dinf_self_add_unit b.2 b.1
  by_cases hnear : b.2 ∈ siteNbhd (ℓ.chainNbhd P.toOperationParams 𝒳 2)
      (C.L ^ eMc * C.L ^ P.oldOrder n)
  · -- in `𝒲₂` and next to it
    have hb' : b ∈ bondsIn (ℓ.thirdNear P 𝒳 Y eMc) := mem_bondsIn.2
      ⟨mem_thirdNear_of_dinf_le h𝒳 hY hL h14 heMc m₁ hnear (by simp),
        mem_thirdNear_of_dinf_le h𝒳 hY hL h14 heMc m₁ hnear (step.trans (by omega))⟩
    obtain ⟨-, e₂, e₃⟩ := hI.eqOnBondsIn hD h𝒳 hY hL h14 heMc he he₀
    exact ⟨e₂ b hb', e₃ b hb' ▸ hI.insideForm_mem h𝒳 hY hL h14 heMc hG he he₀ b hb'⟩
  have hbW : b.2 ∉ ℓ.chainNbhd P.toOperationParams 𝒳 2 := fun h' ↦ hnear (subset_siteNbhd _ _ h')
  by_cases hmid : b.2 ∈ siteNbhd (ℓ.chainNbhd P.toOperationParams 𝒳 2)
      (9 * C.L ^ eMc * C.L ^ P.oldOrder n)
  · -- on `K₂`, where both are exponentials
    have hb₁ := mem_thirdSurface_of_mem_siteNbhd m₁ hbW hmid (by rw [mul_assoc]; omega)
    have hb₂ : b ∈ bondsIn (ℓ.thirdSurface P 𝒳 Y) := mem_bondsIn.2
      ⟨hb₁, mem_thirdSurface_of_dinf_le h𝒳 hY hb₁ hbW hmid step (by rw [mul_assoc]; omega)⟩
    have small {F : Form1 N C.size} (hF : IsUnitBoundAt C.toScales 1 F (P.oldOrder n)
        (C.L ^ P.oldOrder n) β b.2 M M) : C.spacing 0 * ‖F b.1 b.2‖ ≤ 1 / 256 :=
      (mul_le_mul_of_nonneg_right (C.spacing_monotone (P.oldOrder n).zero_le)
        (norm_nonneg _)).trans (((mul_norm_le_unitNorm (U := 1) (C.spacing_pos _).le b.1).trans
          (hF.unitNorm_le b.2 (by simp [d1_self]))).trans hM)
    have sT := small (hB.nearForm_le b.2 hb₁ (hD.hole_eq ▸ hmid))
    have sA := small (hB.gaugeForm_le b.2 hb₁)
    have eU := hB.gaugeField_eq b hb₂
    have eF := ThirdPairData.form_eq_movedForm sT sA (hB.config_eq b hb₂) eU
    have sA' : C.spacing 0 * ‖(-D.gaugeForm) b.1 b.2‖ < 1 / 4 := by
      rw [Pi.neg_apply, Pi.neg_apply, norm_neg]
      linarith
    refine ⟨?_, ?_⟩
    · rw [expMul, eF, expU_movedForm (by linarith) sA', eU, hB.config_eq b hb₂, Pi.neg_apply,
        Pi.neg_apply, smul_neg, RetainedSmallField.expU_neg, inv_mul_cancel_right]
    · have smul (c : ℂ) {Z : Matrix (Fin N) (Fin N) ℂ} (hZ : Z ∈ G.lieC) : c • Z ∈ G.lieC :=
        (G.lieCSubmodule hG).smul_mem c hZ
      have hn (Z : Matrix (Fin N) (Fin N) ℂ) : ‖(C.spacing 0 : ℂ) • Z‖ = C.spacing 0 * ‖Z‖ := by
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (C.spacing_pos 0).le]
      have hg : D.gaugeForm b.1 b.2 ∈ G.lieC := (G.lieCSubmodule hG).add_mem
        (smul _ (G.lie_subset_lieC
          (hD.boxForm_eq ▸ h.isSecondBoxes.secondBoxForm_mem b.1 b.2)))
        (smul _ (G.lie_subset_lieC (hI.surface_mem b.1 b.2)))
      rw [eF, movedForm_apply]
      exact smul _ (psi_mem_lieC hG (smul _ (hT b hb₂))
        (smul _ ((G.lieCSubmodule hG).neg_mem hg)) (by rw [hn]; linarith) (by rwa [hn]))
  · -- far from `𝒲₂`
    have far (x : Site C.size) (hx : dinf b.2 x ≤ 1) :
        x ∉ siteNbhd D.hole (8 * C.L ^ eMc * C.L ^ P.oldOrder n) :=
      hD.hole_eq ▸ notMem_siteNbhd_of_dinf_le hmid hx (by simp only [mul_assoc]; omega)
    have hb' : b ∈ bondsIn ((C.pi n ℓ.ord_le).unionSites Y \
        siteNbhd D.hole (8 * C.L ^ eMc * C.L ^ P.oldOrder n)) := mem_bondsIn.2
      ⟨mem_sdiff.2 ⟨m₁, far _ (by simp)⟩, mem_sdiff.2 ⟨m₂, far _ step⟩⟩
    have hsub {r : ℕ} (hr : r ≤ 8 * C.L ^ eMc * C.L ^ P.oldOrder n) :
        (C.pi n ℓ.ord_le).unionSites Y \ siteNbhd D.hole (8 * C.L ^ eMc * C.L ^ P.oldOrder n) ⊆
          (C.pi n ℓ.ord_le).unionSites Y \ siteNbhd D.hole r :=
      sdiff_subset_sdiff Subset.rfl (siteNbhd_mono Subset.rfl hr)
    have hb₀ : b ∈ bondsIn ((C.pi n ℓ.ord_le).unionSites Y \
        ℓ.chainNbhd P.toOperationParams 𝒳 2) := hD.hole_eq ▸ bondsIn_mono
      (sdiff_subset_sdiff Subset.rfl (subset_siteNbhd _ _)) hb'
    obtain ⟨e₀, -, e₁, e₂⟩ := hD.eq_frame_of_far hG h.isSecondBoxes.gauge_mem
      h.isThirdPairInput.third_eq (hD.hole_eq ▸ hW) (hD.hole_eq ▸ fun b hb ↦ (hA b hb).2)
    refine ⟨?_, ?_⟩
    · rw [e₀ b (bondsIn_mono (hsub (Nat.mul_le_mul_right _ (by omega))) hb'), expMul, e₁ b hb',
        e₂ b hb', Config.gauge, hW b hb₀, expMul, Config.gauge, AdF1, ← Ad_smul, ← expU_conj]
      group
    · rw [e₂ b hb', AdF1]
      exact GaugeGroup.Ad_mem_lieC_of_mem_lieCStabilizer
        (GaugeGroup.carrier_le_lieCStabilizer (hv _)) (hA b hb₀).1

/-- **`eq:third-base-reset`** (Core), over the gauge field `U_R` and any transform of it with values
in `G`: at the sites in `𝒲₂` or within `9M_c a_h` of it, for numbers `0 < b ≤ a` of at most the unit
of the old sequence, `A''` satisfies the first and the third condition of `eq:base` with the
constant `K 𝗐(x; a) e`.  The constant `K` depends on `N` only. -/
theorem exists_isTwoUnitBoundAt_gauge (N : ℕ) [NeZero N] : ∃ K > 0, ∃ ρ > 0,
    ∀ {G : GaugeGroup N} {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
      {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {Y : Finset (C.pi n ℓ.ord_le).Idx} {eMc : ℕ}
      {hG : G.LieInput} {β β' t e eb α₀ : ℝ} {cr W₁ V : Config N C.size}
      {H₁ H₂ y₁ S₀ T₁ A H : Form1 N C.size} {v : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
      {w : Site C.size → G.carrier}
      {h₀ : Finset (C.pi n ℓ.ord_le).Idx → GaugeTransform G.carrier (C.cellNum n)}
      {D : ThirdPairData N C.toScales}
      (h : ℓ.IsThirdPairOperation P 𝒳 Y hG eMc β β' t e eb α₀ cr W₁ V H₁ H₂ y₁ S₀ T₁ A H v w h₀ D)
      (hL : 28 ≤ C.L), e ≤ ρ → ∀ {u : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ},
      (∀ x, u x ∈ G.carrier) → ∀ {x : Site C.size} {a b : ℝ},
      x ∈ (C.pi n ℓ.ord_le).unionSites Y →
      x ∈ siteNbhd (ℓ.chainNbhd P.toOperationParams 𝒳 2) (9 * C.L ^ eMc * C.L ^ P.oldOrder n) →
      0 < b → b ≤ a → a ≤ (h.areSmallOld.chainOldSeq hL).spacingAt x →
      IsTwoUnitBoundAt C.toScales (D.gaugeField.gauge u) (AdF1 u D.form) a b β x
        (K * ℓ.unitGain P x a * e) := by
  obtain ⟨K, hK, ρ, hρ, key⟩ := IsThirdPairInput.exists_isThirdPairBounded N
  refine ⟨125 + 3 * K, by positivity, min ρ (min (1 / 1536) (1 / (32 * K))), by positivity,
    fun {G C n ℓ P 𝒳 Y eMc hG β β' t e eb α₀ cr W₁ V H₁ H₂ y₁ S₀ T₁ A H v w h₀ D} h hL he {u} hu
      {x a b} hx hx' hb hba ha ↦ ?_⟩
  have he₀ := h.bound_nonneg
  have h𝒳 := h.areSmallOld
  have he₂ := he.trans ((min_le_right _ _).trans (min_le_left _ _))
  have he₃ : K * e ≤ 1 / 32 := by
    have := mul_le_mul_of_nonneg_left (he.trans ((min_le_right _ _).trans (min_le_right _ _))) hK.le
    rwa [show K * (1 / (32 * K)) = 1 / 32 by field_simp] at this
  have hB := key h.isThirdPairInput h.isGField_base hG (by omega) h.fourteen_le h.eMc_add_two_le
    h𝒳 h.isUnionOfComponents h.isThirdPairData h.isThirdPairNear h.isSecondBoxes
    h.exponent_nonneg h.exponent_le h.exponent_le_one h.base_nonneg h.spacing_div_mul_le
    (he.trans (min_le_left _ _))
  have hxW := mem_union_thirdSurface_of_mem_siteNbhd (P := P) (𝒳 := 𝒳) (by omega) h.fourteen_le
    h.eMc_add_two_le hx hx'
  rw [h𝒳.spacingAt_chainOldSeq_eq hL hxW] at ha
  refine (IsTwoUnitBoundAt.gauge_iff hu).2 (((h.isUnitBoundAt_form hB (by omega) he₂ (by positivity)
    he₃ hx hx').isTwoUnitBoundAt le_rfl hb hba ha h.exponent_nonneg).mono hb.le (le_of_eq ?_))
  rw [unitGain]
  ring

/-- **The first and the third condition of the base with the constant `τ₁`** (Core,
`prop:third-pair-base`), over the transform `U_R^u` by a transformation `u` with values in `G`: if
`A'₁` with `W₁ = e^{ia₀A'₁}U` satisfies them with the constant `σ` at the sites of `S` farther than
`(9M_c - 2)a_h` from `𝒲₂`, then `Ad_u A''` satisfies them at the sites of `S` with the constant
`max(σ, K e 𝗐_S(a'))`. -/
theorem exists_isTwoUnitBoundAt_gauge_max (N : ℕ) [NeZero N] : ∃ K > 0, ∃ ρ > 0,
    ∀ {G : GaugeGroup N} {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
      {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {Y : Finset (C.pi n ℓ.ord_le).Idx} {eMc : ℕ}
      {hG : G.LieInput} {β β' t e eb α₀ : ℝ} {cr W₁ V : Config N C.size}
      {H₁ H₂ y₁ S₀ T₁ A H : Form1 N C.size} {v : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
      {w : Site C.size → G.carrier}
      {h₀ : Finset (C.pi n ℓ.ord_le).Idx → GaugeTransform G.carrier (C.cellNum n)}
      {D : ThirdPairData N C.toScales}
      (h : ℓ.IsThirdPairOperation P 𝒳 Y hG eMc β β' t e eb α₀ cr W₁ V H₁ H₂ y₁ S₀ T₁ A H v w h₀ D)
      (hL : 28 ≤ C.L), e ≤ ρ → ∀ {A₁ : Form1 N C.size},
      EqOnBondsIn ((C.pi n ℓ.ord_le).unionSites Y \ ℓ.chainNbhd P.toOperationParams 𝒳 2) W₁
        (expMul (C.spacing 0 : ℂ) A₁ D.base) →
      (∀ b ∈ bondsIn ((C.pi n ℓ.ord_le).unionSites Y \ ℓ.chainNbhd P.toOperationParams 𝒳 2),
        C.spacing 0 * ‖A₁ b.1 b.2‖ < Real.log 2) →
      ∀ {S : Finset (Site C.size)} {a' b' : Site C.size → ℝ} {σ : ℝ},
      S ⊆ (C.pi n ℓ.ord_le).unionSites Y → (∀ x ∈ S, 0 < b' x ∧ b' x ≤ a' x) →
      (∀ x ∈ S, a' x ≤ (h.areSmallOld.chainOldSeq hL).spacingAt x) →
      (∀ x ∈ S, ∀ p, C.spacing 0 * dinf x p ≤ b' x + 2 * C.spacing 0 →
        p ∈ (C.pi n ℓ.ord_le).unionSites Y) →
      (∀ x ∈ S, x ∉ siteNbhd (ℓ.chainNbhd P.toOperationParams 𝒳 2)
          ((9 * C.L ^ eMc - 2) * C.L ^ P.oldOrder n) →
        IsTwoUnitBoundAt C.toScales D.base A₁ (a' x) (b' x) β x σ) →
      ∀ {u : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}, (∀ x, u x ∈ G.carrier) → ∀ x ∈ S,
        IsTwoUnitBoundAt C.toScales (D.gaugeField.gauge u) (AdF1 u D.form) (a' x) (b' x) β x
          (max σ (K * ℓ.unitGainOn P 𝒳 Y S a' * e)) := by
  obtain ⟨K, hK, ρ, hρ, key⟩ := exists_isTwoUnitBoundAt_gauge N
  refine ⟨K, hK, ρ, hρ,
    fun {G C n ℓ P 𝒳 Y eMc hG β β' t e eb α₀ cr W₁ V H₁ H₂ y₁ S₀ T₁ A H v w h₀ D} h hL he {A₁} hW hA
      {S a' b' σ} hS hb ha hball hσ {u} hu x hx ↦ ?_⟩
  obtain ⟨hb₀, hba⟩ := hb x hx
  by_cases hx' : x ∈ siteNbhd (ℓ.chainNbhd P.toOperationParams 𝒳 2)
      (9 * C.L ^ eMc * C.L ^ P.oldOrder n)
  · refine (key h hL he hu (hS hx) hx' hb₀ hba (ha x hx)).mono hb₀.le (le_max_of_le_right ?_)
    have hxW := mem_union_thirdSurface_of_mem_siteNbhd (P := P) (𝒳 := 𝒳) (by omega) h.fourteen_le
      h.eMc_add_two_le (hS hx) hx'
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (unitGain_le_unitGainOn hx hxW)
      hK.le) h.bound_nonneg
  · have hx₂ : x ∉ siteNbhd (ℓ.chainNbhd P.toOperationParams 𝒳 2)
        ((9 * C.L ^ eMc - 2) * C.L ^ P.oldOrder n) := fun h' ↦
      hx' (siteNbhd_mono Subset.rfl (Nat.mul_le_mul_right _ (Nat.sub_le _ _)) h')
    exact (IsTwoUnitBoundAt.gauge_iff hu).2 ((h.isTwoUnitBoundAt_form_of_far hL hW hA hx₂ hb₀.le
      (hba.trans (ha x hx)) (hball x hx) (hσ x hx hx₂)).mono hb₀.le (le_max_left _ _))

end IsThirdPairOperation

end Label

end CoreLean.WilsonLoop

end
