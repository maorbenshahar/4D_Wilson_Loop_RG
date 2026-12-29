module

public import CoreLean.WilsonLoop.Core.AverageOrderMoved
public import CoreLean.WilsonLoop.Core.ThirdPairEntry

/-!
# The five numbers of the second entry of the third pair

Core (`Continuum Limit Drafts/BALABAN_CORE.tex`), `prop:third-pair`(iv): the five numbers
`eq:local-divergence-size` of the forms `K_R`, `ψ_R`, `p_R` of `𝕁_R` over `U_R`, formed with `a_h`
at the sites of `K'₂`, those of `K₂` which lie in `𝒲₂` or within `9M_c a_h` of it.

## Main statements

* `Label.IsThirdPairData.isOfSizeOn_entry`: they are at most
  `9(1 + 192(M + e))(γ + 512N M)`, if those of the forms of the current of `W₁` are at most `γ`, and
  `T''` and `A_R` have the bounds of
  `prop:third-pair`(iii) with the number `M`.
* `Label.IsThirdPairData.isFormOf_and_isOfSizeOn_entry_of_isChainEntry`: the same for the forms
  `K + K₁`, `ψ`, `p + p₁` of the Core, from the numbers `ρ₀` of the current of the base and the
  conclusion of `eq:chain-entry`.

## Implementation notes

* **The change of the background** to `U_R` is made before the cut-off, on `Y₁ ∖ 𝒲₂` for the forms
  of `𝕁_{W₁}` and on `K₂` for those of `T''`, since `U^ṽ` and `U_R` are close only there.
* **The sites of `𝒲₂`** in `K'₂` may lie next to the boundary of `K₂`.  There `θ_∂ = 1`, and the
  forms are those of the current of `e^{ia₀T''}` on `K₂` (`SecondEntryForms.IsOfSizeOn.of_near`).

## References

* Core, `prop:third-pair`(iv), `eq:chain-entry`, `eq:local-divergence-size`.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks CubeGrid LatticeKappa SmallFieldBlocks SecondEntryForms

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

namespace ThirdPairData

variable {S : Scales} (D : ThirdPairData N S) {G : GaugeGroup N} (hG : G.LieInput)
  (V K X : Finset (Site S.size)) (W₁ : Config N S.size) (F : SecondEntryForms N S.size)
  (T : Form1 N S.size)

/-- The forms of `Ad_ṽ 𝕁_{W₁}` over `U_R`, on a set `V`. -/
private def frameEntry : SecondEntryForms N S.size :=
  (F.gauge D.boxGauge).withConfig (S.spacing 0 : ℂ) D.gaugeField V
    fun b ↦ Ad (D.boxGauge b.1.2) (current (S.spacing 0 : ℂ) hG W₁ b.1.1 b.1.2)

/-- The forms of `J(e^{ia₀T})` over `U_R`, on a set `K`. -/
private def nearEntry : SecondEntryForms N S.size :=
  (ofMove (S.spacing 0 : ℂ) hG 1 1 T).withConfig (S.spacing 0 : ℂ) D.gaugeField K
    fun b ↦ current (S.spacing 0 : ℂ) hG (expMul (S.spacing 0 : ℂ) T 1) b.1.1 b.1.2 -
      current (S.spacing 0 : ℂ) hG 1 b.1.1 b.1.2

/-- The sum of the two forms, each with its cut-off. -/
private def sumEntry : SecondEntryForms N S.size :=
  (D.frameEntry hG V W₁ F).cutoff (S.spacing 0 : ℂ) D.gaugeField (fun x ↦ 1 - D.cutoff x) +
    (D.nearEntry hG K T).cutoff (S.spacing 0 : ℂ) D.gaugeField D.cutoff

variable {D hG V K X W₁ F T}

/-- The sum has the form `ψ_R`. -/
private theorem sumEntry_ψ :
    (D.sumEntry hG V K W₁ F T).ψ = (D.entry hG X F T).ψ := by
  funext x
  simp [sumEntry, frameEntry, nearEntry, entry, AdF0]

/-- The remainder of a cut-off of forms `F` of `J` over the configuration itself. -/
private theorem cutoff_p_eq {a : ℂ} {U : Config N S.size} {χ : Site S.size → ℝ}
    {E : SecondEntryForms N S.size} {b : Fin 4 × Site S.size} {J : Mat}
    (h : χ b.2 ≠ 0 → J = Ds2 a U E.K b.1 b.2 + D0 a U E.ψ b.1 b.2 + E.p b.1 b.2) :
    (E.cutoff a U χ).p b.1 b.2 = (χ b.2 : ℂ) • J - Ds2 a U (E.cutoff a U χ).K b.1 b.2 -
      D0 a U (E.cutoff a U χ).ψ b.1 b.2 := by
  have e : (χ b.2 : ℂ) • J =
      (χ b.2 : ℂ) • (Ds2 a U E.K b.1 b.2 + D0 a U E.ψ b.1 b.2 + E.p b.1 b.2) := by
    by_cases hχ : χ b.2 = 0
    · simp [hχ]
    · rw [← h hχ]
  rw [e]
  rfl

/-- The sum has the remainder `p_R` at an interior bond, if the current of `R` is the sum of the two
currents there. -/
private theorem sumEntry_p {b : Fin 4 × Site S.size} (hb : b ∈ innerBondsIn X)
    (hV : 1 - D.cutoff b.2 ≠ 0 → b ∈ innerBondsIn V) (hK : D.cutoff b.2 ≠ 0 → b ∈ innerBondsIn K)
    (hJ : current (S.spacing 0 : ℂ) hG D.config b.1 b.2 =
      ((1 - D.cutoff b.2 : ℝ) : ℂ) •
          Ad (D.boxGauge b.2) (current (S.spacing 0 : ℂ) hG W₁ b.1 b.2) +
        (D.cutoff b.2 : ℂ) • (current (S.spacing 0 : ℂ) hG (expMul (S.spacing 0 : ℂ) T 1) b.1 b.2 -
          current (S.spacing 0 : ℂ) hG 1 b.1 b.2)) :
    (D.sumEntry hG V K W₁ F T).p b.1 b.2 = (D.entry hG X F T).p b.1 b.2 := by
  have h₁ := cutoff_p_eq (χ := fun x ↦ 1 - D.cutoff x) (E := D.frameEntry hG V W₁ F)
    (U := D.gaugeField) (b := b) (a := (S.spacing 0 : ℂ))
    (J := Ad (D.boxGauge b.2) (current (S.spacing 0 : ℂ) hG W₁ b.1 b.2))
    fun h ↦ apply_eq_secondEntry_withConfig (F := F.gauge D.boxGauge) (a := (S.spacing 0 : ℂ))
      (U := D.gaugeField)
      (J := fun b ↦ Ad (D.boxGauge b.1.2) (current (S.spacing 0 : ℂ) hG W₁ b.1.1 b.1.2)) (hV h)
  have h₂ := cutoff_p_eq (χ := D.cutoff) (E := D.nearEntry hG K T)
    (U := D.gaugeField) (b := b) (a := (S.spacing 0 : ℂ))
    (J := current (S.spacing 0 : ℂ) hG (expMul (S.spacing 0 : ℂ) T 1) b.1 b.2 -
      current (S.spacing 0 : ℂ) hG 1 b.1 b.2)
    fun h ↦ apply_eq_secondEntry_withConfig (F := ofMove (S.spacing 0 : ℂ) hG 1 1 T)
      (a := (S.spacing 0 : ℂ)) (U := D.gaugeField) (J := fun b ↦
      current (S.spacing 0 : ℂ) hG (expMul (S.spacing 0 : ℂ) T 1) b.1.1 b.1.2 -
        current (S.spacing 0 : ℂ) hG 1 b.1.1 b.1.2) (hK h)
  have hs : (D.sumEntry hG V K W₁ F T).p b.1 b.2 = current (S.spacing 0 : ℂ) hG D.config b.1 b.2 -
      Ds2 (S.spacing 0 : ℂ) D.gaugeField (D.sumEntry hG V K W₁ F T).K b.1 b.2 -
        D0 (S.spacing 0 : ℂ) D.gaugeField (D.sumEntry hG V K W₁ F T).ψ b.1 b.2 := by
    simp only [sumEntry, add_p, add_K, add_ψ, Pi.add_apply, Ds2_add, D0_add]
    rw [h₁, h₂, hJ]
    abel
  rw [hs, sumEntry_ψ (X := X), entry, withConfig_p_of_mem hb]
  rfl

end ThirdPairData

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
  {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {Y : Finset (C.pi n ℓ.ord_le).Idx} {eMc : ℕ}
  {G : GaugeGroup N} {v : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ} {A : Form1 N C.size}
  {D : ThirdPairData N C.toScales} {β β' M e t γ : ℝ} {W₁ : Config N C.size} {T₁ : Form1 N C.size}
  {F : SecondEntryForms N C.size}
  {h₀ : Finset (C.pi n ℓ.ord_le).Idx → GaugeTransform G.carrier (C.cellNum n)}

namespace Label

/-- **The unit of the label next to `𝒲₂`** is `a_h` at least (Core, `def:third-link`): the sites
outside `𝒲₂` within `σ` of it lie in `Ω_h`. -/
theorem AreSmallOld.oldOrder_le_sc_label (h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳) {x : Site
    C.size} (hx₀ : x ∉ ℓ.chainNbhd P.toOperationParams 𝒳 2)
    (hx : x ∈ siteNbhd (ℓ.chainNbhd P.toOperationParams 𝒳 2) (chainWidth C n P.toOperationParams)) :
    P.oldOrder n ≤ ℓ.toDomainSeq.toDomSeq.sc x := by
  have h := (mem_sdiff.1 (h𝒳.mem_sdiff_of_mem_siteNbhd_chainNbhd hx₀ hx)).1
  rwa [chainOldΩ_of_le_oldOrder le_rfl, ← le_sc_iff] at h

namespace IsThirdPairData

/-- The set `Y₁ ∖ 𝒲₂`. -/
local notation "𝒴" =>
  (CubeGrid.unionSites (C.pi n ℓ.ord_le) Y \ ℓ.chainNbhd P.toOperationParams 𝒳 2)

/-- The radius `5M_c a_h` of the field `T''`. -/
local notation "ρ₅" => (5 * C.L ^ eMc * C.L ^ P.oldOrder n)

/-- `a_h‖e^{ia₀B} - 1‖ ≤ 2m a₀` for a form with `a_h‖B‖ ≤ m ≤ 1`, in numbers of sites. -/
private theorem pow_mul_norm_expU_sub_one_le {S : Scales} {j : ℕ} {B : Mat} {m : ℝ}
    (hB : S.spacing j * ‖B‖ ≤ m) (hm : m ≤ 1) :
    ((S.L ^ j : ℕ) : ℝ) * ‖((expU ((Complex.I * (S.spacing 0 : ℂ)) • B) : GLN) : Mat) - 1‖ ≤
      2 * m := by
  have h₀ := S.spacing_pos 0
  have hL : (1 : ℝ) ≤ (S.L : ℝ) ^ j := one_le_pow₀ (by exact_mod_cast S.L_pos)
  have e : ‖(S.spacing 0 : ℂ) • B‖ = S.spacing 0 * ‖B‖ := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg h₀.le]
  have hB' : (S.L : ℝ) ^ j * (S.spacing 0 * ‖B‖) ≤ m := by
    rwa [← mul_assoc, ← S.spacing_eq_pow_mul j]
  have h1 : ‖(S.spacing 0 : ℂ) • B‖ ≤ 1 := by
    rw [e]
    exact ((le_mul_of_one_le_left (by positivity) hL).trans hB').trans hm
  have h := norm_expU_I_smul_sub_one_le_two_mul h1
  rw [smul_smul, e] at h
  push_cast
  calc _ ≤ (S.L : ℝ) ^ j * (2 * (S.spacing 0 * ‖B‖)) := by gcongr
    _ ≤ 2 * m := by linarith

variable [NeZero N] (hD : ℓ.IsThirdPairData P 𝒳 Y eMc v A D) (hL : 4 ≤ C.L)
  (h14 : 14 ≤ C.L ^ eMc) (heMc : eMc + 2 ≤ C.eM) (h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳)
  (hY : Cubes.IsUnionOfComponents 𝒳 Y) (hG : G.LieInput)
  (hv : ℓ.IsSecondBoxes P 𝒳 Y β' t D.base h₀ v A)
  (hc : EqOnBondsIn ((C.pi n ℓ.ord_le).unionSites Y \ D.hole) D.third (W₁.gauge D.frameGauge))
  (hGc : G.carrier ≤ G.complexified) (hB : ℓ.IsThirdPairBounded P 𝒳 Y eMc β M T₁ D)
  (hU : IsGField G D.base) (hUR : IsGField G D.gaugeField) (hβ₀ : 0 ≤ β) (hβ : β ≤ β')
  (hβ₁ : β ≤ 1) (ht₀ : 0 ≤ t) (ht : C.spacing (P.oldOrder n) / C.spacing n * t ≤ e)
  (hF : F.IsFormOf G (C.spacing 0 : ℂ) D.base
    ((C.pi n ℓ.ord_le).unionSites Y \ ℓ.chainNbhd P.toOperationParams 𝒳 2)
    fun b ↦ current (C.spacing 0 : ℂ) hG W₁ b.1.1 b.1.2)
  {x : Site C.size} (hx : x ∈ ℓ.thirdSurface P 𝒳 Y)
  (hx' : x ∈ siteNbhd D.hole (9 * C.L ^ eMc * C.L ^ P.oldOrder n))

include hD hL h14 heMc h𝒳 hY hv hB hU hUR hβ₀ hβ hβ₁ ht₀ ht hF hx hx' in
/-- The forms of `Ad_ṽ 𝕁_{W₁}` over `U_R` at a site outside `𝒲₂`. -/
private theorem isOfSizeOn_frameEntry (hx₀ : x ∉ D.hole) (he : e ≤ 1) (hM : M ≤ 1)
    (hγ : 0 ≤ γ) (hs : F.IsOfSizeOn D.base 𝒴 {x} (P.oldOrder n) β γ) :
    (D.frameEntry hG 𝒴 W₁ F).IsOfSizeOn D.gaugeField 𝒴 {x} (P.oldOrder n) β
      ((1 + 64 * (M + e)) * γ) := by
  have hv' := hD.boxGauge_mem hv.gauge_mem
  have h1 : IsGField G (1 : Config N C.size) := fun _ _ ↦ G.carrier.one_mem
  have hA := IsThirdPairInput.isUnitBoundAt_boxForm hL h14 heMc h𝒳 hY hD hv hβ₀ hβ ht₀ ht hx
  have hAR := hB.gaugeForm_le x hx
  have he₀ := hA.nonneg
  have hM₀ := hAR.nonneg
  have h₀ : 1 ≤ C.L ^ P.oldOrder n := Nat.one_le_pow _ _ C.L_pos
  have hcl : AreCloseBackgrounds (D.base.gauge D.boxGauge) D.gaugeField 𝒴 {x}
      (C.L ^ P.oldOrder n) (2 * (2 * M + 2 * e)) := by
    refine areCloseBackgrounds_of_norm_sub_le h₀ (fun b _ ↦ Config.gauge_mem hU hv' _ _)
      (fun b _ ↦ hUR b.1 b.2) fun y hy b hb hd ↦ ?_
    obtain rfl := mem_singleton.1 hy
    have hb' : b ∈ bondsIn (ℓ.thirdSurface P 𝒳 Y) := by
      have h := (dinf_le_d1 y b.2).trans hd
      exact mem_bondsIn.2 ⟨hD.mem_thirdSurface_of_dinf_le hL h14 heMc h𝒳 hY hx hx₀ hx' (by omega),
        hD.mem_thirdSurface_of_dinf_le hL h14 heMc h𝒳 hY hx hx₀ hx'
          ((dinf_triangle _ _ _).trans (add_le_add h (dinf_self_add_unit _ _)) |>.trans (by omega))⟩
    have h₁ := pow_mul_norm_expU_sub_one_le ((hAR.mul_norm_le h1 hd b.1).1) hM
    have h₂ := pow_mul_norm_expU_sub_one_le ((hA.mul_norm_le h1 hd b.1).1) he
    rw [hB.gaugeField_eq b hb', hD.base_gauge_eq_expU_boxForm h𝒳 hY hv hb']
    refine (mul_le_mul_of_nonneg_left (?_ : _ ≤ _) (Nat.cast_nonneg _)).trans
      ((mul_add _ _ _).trans_le (add_le_add h₁ h₂))
    rw [← sub_sub_sub_cancel_right _ _ (1 : Mat)]
    exact norm_sub_le _ _
  exact ((hs.gauge fun y _ ↦ G.unitary _ (hv' y)).withConfig (hF.gauge fun y _ ↦ hv' y) hcl
    ((P.oldOrder_le n).trans ℓ.ord_le) (by positivity) hγ hβ₀ hβ₁).mono_const
      (le_of_eq (by ring))

include hB hβ₀ hβ₁ hx hx' in
/-- The forms of `J(e^{ia₀T''})` over `U_R` at a site of `K'₂`. -/
private theorem isOfSizeOn_nearEntry (hGc : G.carrier ≤ G.complexified)
    (hT : ∀ b ∈ bondsIn (ℓ.thirdSurface P 𝒳 Y), D.nearForm T₁ ρ₅ b.1 b.2 ∈ G.lieC)
    (hM : M ≤ 1 / (48 * √N)) :
    (D.nearEntry hG (ℓ.thirdSurface P 𝒳 Y) (D.nearForm T₁ ρ₅)).IsOfSizeOn D.gaugeField
      (ℓ.thirdSurface P 𝒳 Y) {x} (P.oldOrder n) β ((1 + 192 * M) * (512 * N * M)) := by
  have h1 : IsGField G (1 : Config N C.size) := fun _ _ ↦ G.carrier.one_mem
  have hAR := hB.gaugeForm_le x hx
  have hM₀ := hAR.nonneg
  have h₀ : 1 ≤ C.L ^ P.oldOrder n := Nat.one_le_pow _ _ C.L_pos
  have hN₁ : 1 ≤ √(N : ℝ) := Real.one_le_sqrt.2 (by
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne N))
  have hM' : M ≤ 1 / 32 := hM.trans (one_div_le_one_div_of_le (by norm_num) (by linarith))
  have hs := isOfSizeOn_ofMove_of_isUnitBoundAt (t := 0) hG hGc h1 (hB.nearForm_le x hx hx') hT
    (fun μ ν y _ ↦ by simp [plaq_eq, SupportCont.hs_zero]) (by positivity) hM
  have hcl : AreCloseBackgrounds 1 D.gaugeField (ℓ.thirdSurface P 𝒳 Y) {x}
      (C.L ^ P.oldOrder n) (12 * M) := by
    refine areCloseBackgrounds_of_eqOnBondsIn_expMul (a := C.spacing 0) (c := D.gaugeForm) h₀
      (C.spacing_pos 0).le hM₀ hM' (fun b _ ↦ h1 b.1 b.2) (fun b hb ↦ ?_) fun y hy b _ hd ↦ ?_
    · rw [hB.gaugeField_eq b hb, expMul, Pi.one_apply, Pi.one_apply, mul_one]
    · obtain rfl := mem_singleton.1 hy
      have h := (hAR.mul_norm_le h1 hd b.1).1
      rw [C.spacing_eq_pow_mul, mul_assoc] at h
      exact_mod_cast h
  exact (hs.withConfig (isFormOf_ofMove (C.spacing 0 : ℂ) hG (fun _ _ ↦ one_mem _)
    (fun _ _ ↦ one_mem _) hT) hcl ((P.oldOrder_le n).trans ℓ.ord_le) (by positivity)
      (by positivity) hβ₀ hβ₁).mono_const (le_of_eq (by ring))

include hD hL h14 heMc h𝒳 hY hv hc hB hU hUR hβ₀ hβ hβ₁ ht₀ ht hF hx hx' hGc

/-- **The five numbers of `K_R`, `ψ_R`, `p_R`** (Core, `prop:third-pair`(iv)) at a site of `K'₂`, in
the unit `a_h`: if those of the forms `F` of the second entry `𝕁_{W₁}` over `U` are at most `γ` at
the sites of `K'₂` outside `𝒲₂`, and if `(a_h/a_n)t ≤ e` and the bounds of `prop:third-pair`(iii)
hold with the number `M`, they are at most `9(1 + 192(M + e))(γ + 512N M)`. -/
theorem isOfSizeOn_entry
    (hT : ∀ b ∈ bondsIn (ℓ.thirdSurface P 𝒳 Y),
      D.nearForm T₁ (5 * C.L ^ eMc * C.L ^ P.oldOrder n) b.1 b.2 ∈ G.lieC)
    (he : e ≤ 1) (hM : M ≤ 1 / (48 * √N)) (hγ : 0 ≤ γ)
    (hs : x ∉ D.hole → F.IsOfSizeOn D.base ((C.pi n ℓ.ord_le).unionSites Y \
      ℓ.chainNbhd P.toOperationParams 𝒳 2) {x} (P.oldOrder n) β γ) :
    (D.entry hG (ℓ.thirdOuter P 𝒳 Y) F
        (D.nearForm T₁ (5 * C.L ^ eMc * C.L ^ P.oldOrder n))).IsOfSizeOn D.gaugeField
      (ℓ.thirdOuter P 𝒳 Y) {x} (P.oldOrder n) β
        (9 * (1 + 192 * (M + e)) * (γ + 512 * N * M)) := by
  have h₀ : 1 ≤ C.L ^ P.oldOrder n := Nat.one_le_pow _ _ C.L_pos
  have hM₀ := (hB.gaugeForm_le x hx).nonneg
  have he₀ := (IsThirdPairInput.isUnitBoundAt_boxForm
    hL h14 heMc h𝒳 hY hD hv hβ₀ hβ ht₀ ht hx).nonneg
  have hN₁ : 1 ≤ √(N : ℝ) := Real.one_le_sqrt.2 (by
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne N))
  have hM' : M ≤ 1 := hM.trans ((div_le_one (by positivity)).2 (by linarith))
  have hθ := hD.isHoleCutoff.isUnitCutoff
  have hnear := isOfSizeOn_nearEntry hG hB hβ₀ hβ₁ hx hx' hGc hT hM
  have hNM : 0 ≤ 512 * N * M := by positivity
  -- the remainder is that of the two parts
  have hp (μ : Fin 4) (hb : (μ, x) ∈ innerBondsIn (ℓ.thirdOuter P 𝒳 Y)) :
      (D.entry hG (ℓ.thirdOuter P 𝒳 Y) F (D.nearForm T₁ ρ₅)).p μ x =
        (D.sumEntry hG 𝒴 (ℓ.thirdSurface P 𝒳 Y) W₁ F (D.nearForm T₁ ρ₅)).p μ x := by
    refine (ThirdPairData.sumEntry_p hb (fun h ↦ mem_innerBondsIn_of_forall_mem hb fun z hz hd ↦
      hD.mem_sdiff_of_cutoff_ne_one h14 (fun h' ↦ h (by rw [h', sub_self])) hz
        (hd.trans one_le_two)) (fun h ↦ mem_innerBondsIn_of_forall_mem hb fun z hz hd ↦
          hD.mem_thirdSurface_of_cutoff_ne_zero hL h14 heMc h hz (hd.trans one_le_two)) ?_).symm
    rw [hD.current_config_eq_cutoff hL h14 heMc hG hv.gauge_mem hc hB hb,
      dStarD_add_currentRemainder]
  by_cases hx₀ : x ∈ D.hole
  · -- at a site of `𝒲₂` the cut-off is one at all the sites which enter
    have hone {z : Site C.size} (hz : dinf x z ≤ C.L ^ P.oldOrder n) : D.cutoff z = 1 :=
      hD.isHoleCutoff.eq_one z (mem_siteNbhd.2 ⟨x, hx₀, by rw [dinf_comm]; nlinarith⟩)
    have hz₀ {z : Site C.size} (hz : d1 x z ≤ C.L ^ P.oldOrder n) : D.cutoff z = 1 :=
      hone ((dinf_le_d1 x z).trans hz)
    refine (hnear.of_near (fun z hz hd ↦ ?_) (fun z hz μ ν ↦ ?_) (fun z hz ↦ ?_)
      fun μ hb ↦ ?_).mono_const ?_
    · rcases mem_union.1 hz with h | h
      · obtain ⟨k₀, k₁, k₂⟩ := thirdPair_numbers (C := C) n P hL h14 heMc
        obtain ⟨hzY, hz₂⟩ := mem_sdiff.1 h
        rw [hD.hole_eq] at hx₀
        exact mem_inter.2 ⟨hzY, mem_inter.2 ⟨mem_siteNbhd.2 ⟨x, hx₀, by rw [dinf_comm]; omega⟩,
          mem_siteNbhd.2 ⟨z, mem_compl.2 hz₂, by simp⟩⟩⟩
      · exact h
    · simp [ThirdPairData.entry, ThirdPairData.nearEntry, hz₀ hz]
    · simp [ThirdPairData.entry, ThirdPairData.nearEntry, hz₀ hz]
    · have h₁ : D.cutoff x = 1 := hone (by simp)
      have h₂ : D.cutoff (x + unit _ μ) = 1 := hone ((dinf_self_add_unit _ _).trans h₀)
      have h₃ (ν : Fin 4) : D.cutoff (x - unit _ ν) = 1 := hone ((dinf_self_sub_unit _ _).trans h₀)
      rw [hp μ hb, ThirdPairData.sumEntry, add_p, Pi.add_apply, Pi.add_apply,
        cutoff_p_eq_zero (by simp [h₁]) (by simp [h₂]) (fun ν _ ↦ by simp [h₃ ν]), cutoff_p_apply]
      simp [h₁, h₂, h₃]
    · have : (1 + 192 * M) * (512 * N * M) ≤ (1 + 192 * (M + e)) * (γ + 512 * N * M) := by
        gcongr <;> linarith
      nlinarith [mul_nonneg (by positivity : 0 ≤ 1 + 192 * (M + e)) (add_nonneg hγ hNM)]
  · have hframe := isOfSizeOn_frameEntry hD hL h14 heMc h𝒳 hY hG hv hB hU hUR hβ₀ hβ hβ₁ ht₀ ht hF
      hx hx' hx₀ he hM' hγ (hs hx₀)
    have hsurf {z : Site C.size} (hz : z ∈ siteNbhd {x} (C.L ^ P.oldOrder n + 2)) :
        z ∈ ℓ.thirdSurface P 𝒳 Y := by
      obtain ⟨w, hw, hzw⟩ := mem_siteNbhd.1 hz
      rw [mem_singleton.1 hw, dinf_comm] at hzw
      exact hD.mem_thirdSurface_of_dinf_le hL h14 heMc h𝒳 hY hx hx₀ hx' (by omega)
    have h₁ : ((D.frameEntry hG 𝒴 W₁ F).cutoff (C.spacing 0 : ℂ) D.gaugeField
        fun x ↦ 1 - D.cutoff x).IsOfSizeOn D.gaugeField (ℓ.thirdOuter P 𝒳 Y) {x} (P.oldOrder n) β
          ((1 + 8 * 1) * ((1 + 64 * (M + e)) * γ)) := by
      refine IsOfSizeOn.cutoff (X₀ := 𝒴) hβ₀ hβ₁ (by positivity) zero_le_one hUR
        hθ.one_sub.mem_Icc hθ.one_sub.abs_sub_le (fun _ _ _ ↦ le_rfl) (fun z hz hd w hw ↦ ?_)
          fun _ _ _ ↦ hframe
      refine mem_sdiff.2 ⟨(mem_inter.1 (hsurf hw)).1, fun h ↦ hz ?_⟩
      obtain ⟨w', hw', hd'⟩ := mem_siteNbhd.1 hw
      rw [mem_singleton.1 hw'] at hd'
      rw [← hD.hole_eq] at h
      rw [hD.isHoleCutoff.eq_one z (mem_siteNbhd.2 ⟨w, h, ?_⟩), sub_self]
      have h₂ := dinf_triangle z x w
      rw [dinf_comm z x, dinf_comm x w] at h₂
      have h₃ := (dinf_le_d1 x z).trans hd
      nlinarith
    have h₂ : ((D.nearEntry hG (ℓ.thirdSurface P 𝒳 Y) (D.nearForm T₁ ρ₅)).cutoff
        (C.spacing 0 : ℂ) D.gaugeField D.cutoff).IsOfSizeOn D.gaugeField (ℓ.thirdOuter P 𝒳 Y) {x}
          (P.oldOrder n) β ((1 + 8 * 1) * ((1 + 192 * M) * (512 * N * M))) :=
      IsOfSizeOn.cutoff hβ₀ hβ₁ (by positivity) zero_le_one hUR hθ.mem_Icc hθ.abs_sub_le
        (fun _ _ _ ↦ le_rfl) (fun _ _ _ _ hw ↦ hsurf hw) fun _ _ _ ↦ hnear
    refine ((h₁.add h₂).of_near (F' := D.entry hG (ℓ.thirdOuter P 𝒳 Y) F (D.nearForm T₁ ρ₅))
      (fun _ hz _ ↦ hz) (fun z _ μ ν ↦ rfl)
      (fun z _ ↦ (congrFun ThirdPairData.sumEntry_ψ z).symm) hp).mono_const ?_
    have k₁ : (1 + 64 * (M + e)) * γ ≤ (1 + 192 * (M + e)) * γ := by gcongr; norm_num
    have k₂ : (1 + 192 * M) * (512 * N * M) ≤ (1 + 192 * (M + e)) * (512 * N * M) := by
      gcongr
      linarith
    linarith

omit hF

/-- **`𝕁_R = D^*_{U_R}K_R + D_{U_R}ψ_R + p_R` and the five numbers** (Core, `prop:third-pair`(iv)),
for the forms `K + K₁`, `ψ`, `p + p₁` of `𝕁_{W₁}`: `F₀ = (K, ψ, p)` are forms of the current of the
base `W₀`, whose five numbers in the unit `a_n` are at most `ρ₀`, and `K₁` and `p₁` are those of
`eq:chain-entry` in the units of the label, with `q(x) ≤ Q` at the sites of `K'₂` outside `𝒲₂`.  The
reference field `U₁` of the third link is `U` on the bonds of `Y₁ ∖ 𝒲₂`. -/
theorem isFormOf_and_isOfSizeOn_entry_of_isChainEntry {U₁ W₀ : Config N C.size} {y₁ : Form1 N
    C.size} {F₀ : SecondEntryForms N C.size} {q : Site C.size → ℝ} {Q ρ₀ : ℝ}
    (hT : ∀ b ∈ bondsIn (ℓ.thirdSurface P 𝒳 Y),
      D.nearForm T₁ (5 * C.L ^ eMc * C.L ^ P.oldOrder n) b.1 b.2 ∈ G.lieC)
    (he : e ≤ 1) (hM : M ≤ 1 / (48 * √N)) (hρ₀ : 0 ≤ ρ₀) (hQ : 0 ≤ Q)
    (hU₁ : EqOnBondsIn ((C.pi n ℓ.ord_le).unionSites Y \ ℓ.chainNbhd P.toOperationParams 𝒳 2) U₁
      D.base) (hE : IsChainEntry ℓ.toDomainSeq hG U₁ W₀ y₁ ((C.pi n ℓ.ord_le).unionSites Y \
      ℓ.chainNbhd P.toOperationParams 𝒳 2) β q)
    (hW : EqOnBondsIn ((C.pi n ℓ.ord_le).unionSites Y \ ℓ.chainNbhd P.toOperationParams 𝒳 2) W₁
      (expMul (C.spacing 0 : ℂ) y₁ W₀))
    (hF₀ : F₀.IsFormOf G (C.spacing 0 : ℂ) D.base ((C.pi n ℓ.ord_le).unionSites Y \
      ℓ.chainNbhd P.toOperationParams 𝒳 2) fun b ↦ current (C.spacing 0 : ℂ) hG W₀ b.1.1 b.1.2)
    (hs₀ : x ∉ D.hole → F₀.IsOfSizeOn D.base ((C.pi n ℓ.ord_le).unionSites Y \
      ℓ.chainNbhd P.toOperationParams 𝒳 2) {x} n β ρ₀)
    (hq : x ∉ D.hole → q x ≤ Q) :
    (D.entry hG (ℓ.thirdOuter P 𝒳 Y) (F₀ + .ofMove (C.spacing 0 : ℂ) hG U₁ W₀ y₁)
        (D.nearForm T₁ (5 * C.L ^ eMc * C.L ^ P.oldOrder n))).IsFormOf G (C.spacing 0 : ℂ)
      D.gaugeField (ℓ.thirdOuter P 𝒳 Y)
        (fun b ↦ current (C.spacing 0 : ℂ) hG D.config b.1.1 b.1.2) ∧
    (D.entry hG (ℓ.thirdOuter P 𝒳 Y) (F₀ + .ofMove (C.spacing 0 : ℂ) hG U₁ W₀ y₁)
        (D.nearForm T₁ (5 * C.L ^ eMc * C.L ^ P.oldOrder n))).IsOfSizeOn D.gaugeField
      (ℓ.thirdOuter P 𝒳 Y) {x} (P.oldOrder n) β (9 * (1 + 192 * (M + e)) *
        ((C.spacing (P.oldOrder n) / C.spacing n) ^ 2 * ρ₀ + 5125 * N * Q + 512 * N * M)) := by
  have hF' := (hE.isFormOf_add hW (hF₀.congr hU₁.symm)).congr hU₁
  refine ⟨hD.isFormOf_entry hL h14 heMc hG hv.gauge_mem hc hGc hB hU hUR hF' hT,
    hD.isOfSizeOn_entry hL h14 heMc h𝒳 hY hG hv hc hGc hB hU hUR hβ₀ hβ hβ₁ ht₀ ht hF' hx hx' hT he
      hM (by positivity) fun hx₀ ↦ ?_⟩
  have hqQ := hq hx₀
  have hsc : P.oldOrder n ≤ ℓ.toDomainSeq.toDomSeq.sc x := by
    obtain ⟨k₀, k₁, k₂⟩ := thirdPair_numbers (C := C) n P hL h14 heMc
    rw [hD.hole_eq] at hx₀ hx'
    exact h𝒳.oldOrder_le_sc_label hx₀ (siteNbhd_mono subset_rfl (by rw [mul_assoc]; omega) hx')
  have hxV : x ∈ 𝒴 := mem_sdiff.2 ⟨(mem_inter.1 hx).1, by rwa [← hD.hole_eq]⟩
  have hq₀ : 0 ≤ 5125 * N * q x := mul_nonneg (by positivity) (hE.nonneg hxV)
  refine ((hs₀ hx₀).of_scale_le (P.oldOrder_le n) hρ₀ hβ₀).add
    ((((hE.isOfSizeOn hxV).of_scale_le hsc hq₀ hβ₀).congr hU₁
      ((P.oldOrder_le n).trans ℓ.ord_le)).mono_const ?_)
  have hr : (C.spacing (P.oldOrder n) / C.spacing (ℓ.toDomainSeq.toDomSeq.sc x)) ^ 2 ≤ 1 :=
    pow_le_one₀ (div_nonneg (C.spacing_pos _).le (C.spacing_pos _).le)
      ((div_le_one (C.spacing_pos _)).2 (C.spacing_monotone hsc))
  exact (mul_le_of_le_one_left hq₀ hr).trans (by gcongr)

end IsThirdPairData

end Label

end CoreLean.WilsonLoop

end
