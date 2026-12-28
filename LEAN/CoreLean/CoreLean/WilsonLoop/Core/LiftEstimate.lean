module

public import CoreLean.WilsonLoop.Core.BondLiftCurrentSize
public import CoreLean.WilsonLoop.Core.CutSourceLiftPart
public import CoreLean.WilsonLoop.Core.SiteCutoff

/-!
# The estimate of the lifts of the source of the third field

Core `lem:cut-source-size` uses the bound `R³‖μ‖_∞ ≤ Cr`, `R = a_h`, of the data `μ(c) = I_c^TJ(𝐔)`
of the source of the third field at a configuration `𝐔 = e^{ia₀𝔞}V` near the surface
(`Label.HasLiftEstimate`).  This file proves it, with constants which depend on `L` and `G` only.

The datum `μ(c)` reads `𝐔` near the blocks of `c` only, where `V = 1`.  A cut-off of `𝔞` at the
distance `2a_h` from the centre of `c` gives a form on the whole lattice with the same bounds, to
which the estimate `exists_norm_bondLiftAdjoint_current_le` for all scales applies.

## Main statements

* `CoreLean.WilsonLoop.exists_form_eq_near`: the cut-off of a form near a site.
* `CoreLean.WilsonLoop.Label.exists_hasLiftEstimate`: the estimate of the lifts.

## References

* Core `lem:cut-source-size`, `def:chain-fields`.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open AverageHolo Blocks RelativeAverage SequenceAverages SequenceIndex SequenceOperators
  PairConcrete Transports

variable {N : ℕ}

/-- **The cut-off of a form near a site**: a form `X` with `R‖X‖ ≤ r` and `R²‖∂X‖ ≤ r` within
`4R` of a site `x₀` is equal, within `2R` of `x₀`, to a form of the whole lattice with `R‖X₀‖ ≤ r`
and `R²‖∂X₀‖ ≤ 2r`. -/
theorem exists_form_eq_near {n : ℕ} [NeZero n] {x₀ : Site n} {R : ℕ} (hR : R ≠ 0) {r : ℝ}
    (hr : 0 ≤ r) {X : Form1 N n} (hX : ∀ z ∈ siteNbhd {x₀} (4 * R), ∀ i, R * ‖X i z‖ ≤ r)
    (hd : ∀ z ∈ siteNbhd {x₀} (4 * R), ∀ i σ, (R : ℝ) ^ 2 * ‖X i (z + unit n σ) - X i z‖ ≤ r) :
    ∃ X₀ : Form1 N n, (∀ z ∈ siteNbhd {x₀} (2 * R), ∀ i, X₀ i z = X i z) ∧ R * ‖X₀‖ ≤ r ∧
      ∀ i z σ, (R : ℝ) ^ 2 * ‖X₀ i (z + unit n σ) - X₀ i z‖ ≤ 2 * r := by
  have hR0 : (0 : ℝ) < R := by exact_mod_cast Nat.pos_of_ne_zero hR
  set χ := siteCutoff {x₀} (2 * R) R
  have hχ (z) : 0 ≤ χ z ∧ χ z ≤ 1 := siteCutoff_mem_Icc hR z
  have hχ0 {z} (hz : z ∉ siteNbhd {x₀} (4 * R)) : χ z = 0 :=
    siteCutoff_eq_zero hR (by rwa [show 2 * R + 2 * R = 4 * R by ring])
  have hχd (z σ) : R * |χ (z + unit n σ) - χ z| ≤ 1 := by
    have h := mul_le_mul_of_nonneg_left (abs_siteCutoff_add_sub_le (A := {x₀}) (r := 2 * R) hR z σ)
      hR0.le
    rwa [mul_inv_cancel₀ hR0.ne'] at h
  refine ⟨fun i z ↦ (χ z : ℂ) • X i z, fun z hz i ↦ ?_, ?_, fun i z σ ↦ ?_⟩
  · simp only [χ, siteCutoff_eq_one hR hz, Complex.ofReal_one, one_smul]
  · rw [← le_div_iff₀' hR0]
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i ↦
      (pi_norm_le_iff_of_nonneg (by positivity)).2 fun z ↦ ?_
    rw [le_div_iff₀' hR0, norm_smul, Complex.norm_real, Real.norm_of_nonneg (hχ z).1]
    by_cases hz : z ∈ siteNbhd {x₀} (4 * R)
    · exact (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm_nonneg _) (hχ z).2)
        hR0.le).trans (hX z hz i)
    · rw [hχ0 hz, zero_mul, mul_zero]
      exact hr
  · dsimp only
    by_cases hz : z ∈ siteNbhd {x₀} (4 * R)
    · rw [show (χ (z + unit n σ) : ℂ) • X i (z + unit n σ) - (χ z : ℂ) • X i z =
        (χ (z + unit n σ) : ℂ) • (X i (z + unit n σ) - X i z) +
          ((χ (z + unit n σ) - χ z : ℝ) : ℂ) • X i z by push_cast; module]
      have h₁ : ‖(χ (z + unit n σ) : ℂ) • (X i (z + unit n σ) - X i z)‖ ≤
          ‖X i (z + unit n σ) - X i z‖ := by
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (hχ _).1]
        exact mul_le_of_le_one_left (norm_nonneg _) (hχ _).2
      have h₂ : (R : ℝ) ^ 2 * ‖((χ (z + unit n σ) - χ z : ℝ) : ℂ) • X i z‖ ≤ r := by
        rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
        calc _ = (R * |χ (z + unit n σ) - χ z|) * (R * ‖X i z‖) := by ring
          _ ≤ 1 * r := mul_le_mul (hχd z σ) (hX z hz i) (by positivity) zero_le_one
          _ = r := one_mul r
      have h₃ := mul_le_mul_of_nonneg_left ((norm_add_le
        ((χ (z + unit n σ) : ℂ) • (X i (z + unit n σ) - X i z))
          (((χ (z + unit n σ) - χ z : ℝ) : ℂ) • X i z)).trans (add_le_add_left h₁ _))
        (by positivity : 0 ≤ (R : ℝ) ^ 2)
      linarith [hd z hz i σ]
    · rw [hχ0 hz, Complex.ofReal_zero, zero_smul, sub_zero, norm_smul, Complex.norm_real,
        Real.norm_of_nonneg (hχ _).1]
      by_cases hz' : z + unit n σ ∈ siteNbhd {x₀} (4 * R)
      · have h₁ := hχd z σ
        rw [hχ0 hz, sub_zero, abs_of_nonneg (hχ _).1] at h₁
        calc _ = (R * χ (z + unit n σ)) * (R * ‖X i (z + unit n σ)‖) := by ring
          _ ≤ 1 * r := mul_le_mul h₁ (hX _ hz' i) (by positivity) zero_le_one
          _ ≤ 2 * r := by linarith
      · rw [hχ0 hz', zero_mul, mul_zero]
        linarith

section

variable [NeZero N] {G : GaugeGroup N} {C : CubeSystem} {e R : ℕ} {he : e ≤ C.mT} [NeZero R]
  {D : DomainSeq C.toScales e he R}

omit [NeZero N] in
/-- The blocks of a bond of the layers lie within `2L^j` of its centre, with their neighbours. -/
theorem DomainSeq.dinf_lbondCentre_add_one_le {c : LBond D.toSeqDom} {x : Site C.size}
    (hx : x ∈ C.bondCells c.2.1 (c.1.2.2, D.lbondSite c)) :
    dinf x (D.lbondCentre c) + 1 ≤ 2 * C.L ^ c.1.1 := by
  have h₁ : dinf x (D.lbondCentre c) ≤ (C.L ^ c.1.1 - 1) / 2 + C.L ^ c.1.1 :=
    C.dinf_centre_le_of_mem_bondCells hx (Or.inl rfl)
  have h₂ : 0 < C.L ^ c.1.1 := pow_pos C.L_pos _
  omega

/-- **The lift `I_c^TJ(U)` reads the configuration within `2L^j` of the centre of `c`** (Core, after
`def:chain-fields`), for a configuration `e^{iX}` there. -/
theorem DomainSeq.bondLiftAdjoint_current_cast_eq (hG : G.LieInput) {c : LBond D.toSeqDom}
    {U : Config N C.size} {X : Form1 N C.size}
    (hU : EqOnBondsIn (siteNbhd {D.lbondCentre c} (2 * C.L ^ c.1.1)) U (UX X)) :
    bondLiftAdjoint hG (U.cast D.size_eq_N0)
        (Form1.cast D.size_eq_N0 (current (C.spacing 0 : ℂ) hG U)) c =
      bondLiftAdjoint hG (UX (Form1.cast D.size_eq_N0 X))
        (current (aC D.toSeqDom) hG (UX (Form1.cast D.size_eq_N0 X))) c := by
  have hE := D.size_eq_N0
  have hcast : UX (Form1.cast hE X) = (UX X : Config N C.size).cast hE := by
    funext i z
    rw [Config.cast_apply_eq]
    simp only [UX, moveC, Form1.cast_apply_eq, oneC]
  rw [hcast]
  refine bondLiftAdjoint_congr _ (fun i z hz ↦ ?_) fun i z hz ↦ ?_
  · obtain ⟨h₁, h₂⟩ := Label.AreSmallOld.mem_bondCells_of_mem_Bc hz
    rw [Config.cast_apply_eq, Config.cast_apply_eq]
    exact hU (i, _) (mem_bondsIn.2 ⟨mem_siteNbhd.2 ⟨_, mem_singleton_self _,
      (Nat.le_succ _).trans (dinf_lbondCentre_add_one_le h₁)⟩, mem_siteNbhd.2
        ⟨_, mem_singleton_self _, (Nat.le_succ _).trans (dinf_lbondCentre_add_one_le h₂)⟩⟩)
  · rw [Form1.cast_apply_eq, aC, D.a0_toSeqDom]
    have h := current_cast (h := hE) (C.spacing 0 : ℂ) hG (UX X) i (z.cast hE.symm)
    rw [Site.cast_cast, Site.cast_rfl] at h
    rw [h]
    refine current_congr_of_eqOnBondsIn _ _ hU (b := (i, _)) (innerBondsIn_mono (fun y hy ↦ ?_)
      (mk_mem_innerBondsIn_siteNbhd (mem_singleton_self _) i))
    obtain ⟨w, hw, hyw⟩ := mem_siteNbhd.1 hy
    obtain rfl := mem_singleton.1 hw
    exact mem_siteNbhd.2 ⟨_, mem_singleton_self _, (dinf_triangle _ _ _).trans
      ((add_le_add hyw le_rfl).trans ((Nat.add_comm _ _).trans_le
        (dinf_lbondCentre_add_one_le (Label.AreSmallOld.mem_bondCells_of_mem_Bc hz).1)))⟩

/-- **The estimate of the lifts for a field near the bond** (Core, the proof of
`lem:cut-source-size`): there are `r₀ > 0` and `K`, depending on `G` and `L` only, such that the
datum `μ(c) = I_c^TJ(U)` at a bond `c` of spacing `R` has `R³‖μ(c)‖ ≤ Kr`, if within `2R` of the
centre of `c` the configuration is `e^{ia₀A}`, and within `4R` of it `R|A| ≤ r`, `R²|∂A| ≤ r`, for
`r ≤ r₀`. -/
theorem exists_norm_bondLiftAdjoint_current_cast_le (G : GaugeGroup N) [CompactSpace G.carrier]
    {L : ℕ} (hL : 3 ≤ L) : ∃ r₀ > (0 : ℝ), ∃ K > (0 : ℝ), ∀ {C : CubeSystem}, C.L = L →
      ∀ {e R : ℕ} {he : e ≤ C.mT} [NeZero R] (D : DomainSeq C.toScales e he R) (hG : G.LieInput)
        (c : LBond D.toSeqDom) {U : Config N C.size} {A : Form1 N C.size} {r : ℝ}, 0 ≤ r → r ≤ r₀ →
        EqOnBondsIn (siteNbhd {D.lbondCentre c} (2 * C.L ^ c.1.1)) U
          (UX ((C.spacing 0 : ℂ) • A)) →
        (∀ z ∈ siteNbhd {D.lbondCentre c} (4 * C.L ^ c.1.1), ∀ i,
          C.spacing c.1.1 * ‖A i z‖ ≤ r) →
        (∀ z ∈ siteNbhd {D.lbondCentre c} (4 * C.L ^ c.1.1), ∀ i,
          C.spacing c.1.1 ^ 2 * ‖gradU (C.spacing 0 : ℂ) 1 A i z‖ ≤ r) →
        C.spacing c.1.1 ^ 3 * ‖bondLiftAdjoint hG (U.cast D.size_eq_N0)
          (Form1.cast D.size_eq_N0 (current (C.spacing 0 : ℂ) hG U)) c‖ ≤ K * r := by
  obtain ⟨r₀, hr₀, K, hK, H⟩ :=
    exists_norm_bondLiftAdjoint_current_le G (h := (L - 1) / 2) (by omega)
  refine ⟨r₀ / 2, by positivity, K * 2, by positivity,
    fun {C} hCL {e R he} _ D hG c {U A r} hr hrr hU hA hd ↦ ?_⟩
  have hR0 : C.L ^ c.1.1 ≠ 0 := (pow_pos C.L_pos _).ne'
  have ha₀ := C.spacing_pos 0
  have hah : C.spacing c.1.1 = (C.L ^ c.1.1 : ℕ) * C.spacing 0 := by
    rw [C.spacing_eq_pow_mul, Nat.cast_pow]
  obtain ⟨X₀, hX₀, hsize, hdiff⟩ := exists_form_eq_near (X := (C.spacing 0 : ℂ) • A)
    (x₀ := D.lbondCentre c) hR0 hr (fun z hz i ↦ by
      rw [Pi.smul_apply, Pi.smul_apply, norm_smul, Complex.norm_real,
        Real.norm_of_nonneg ha₀.le, ← mul_assoc, ← hah]
      exact hA z hz i) fun z hz i σ ↦ by
      have h := hd z hz (σ, i)
      rw [gradU, Dfw, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg ha₀.le, hah] at h
      simp only [Pi.one_apply, Ad_one] at h
      simp only [Pi.smul_apply, ← smul_sub]
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg ha₀.le]
      refine le_of_eq_of_le ?_ h
      field_simp
  have hU' : EqOnBondsIn (siteNbhd {D.lbondCentre c} (2 * C.L ^ c.1.1)) U (UX X₀) :=
    fun b hb ↦ (hU b hb).trans (by simp only [UX, moveC, hX₀ _ (mem_bondsIn.1 hb).1])
  rw [D.bondLiftAdjoint_current_cast_eq hG hU']
  have hLc : ((D.toSeqDom.L : ℝ)) ^ c.1.1 = (C.L ^ c.1.1 : ℕ) := (Nat.cast_pow _ _).symm
  have hac : c.ac = C.spacing c.1.1 := by
    rw [hah, ← hLc, ← D.a0_toSeqDom]
    exact WalkFamilies.sp_eq_a0 _
  have hnorm : ‖Form1.cast D.size_eq_N0 X₀‖ ≤ ‖X₀‖ :=
    (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i ↦
      (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun z ↦ by
        rw [Form1.cast_apply_eq]
        exact (norm_le_pi_norm (X₀ i) _).trans (norm_le_pi_norm X₀ i)
  have h := H (S := D.toSeqDom) (congrArg (fun L ↦ (L - 1) / 2) hCL) hG c
    (X := Form1.cast D.size_eq_N0 X₀) (r := 2 * r) (by linarith) (by
      rw [hLc]
      exact ((mul_le_mul_of_nonneg_left hnorm (Nat.cast_nonneg _)).trans hsize).trans (by linarith))
    fun ρ z σ ↦ by
      rw [hLc, Form1.cast_apply_eq, Form1.cast_apply_eq, Site.cast_add_unit]
      exact hdiff ρ _ σ
  rw [hac] at h
  linarith

end

namespace Label

variable [NeZero N] {G : GaugeGroup N}

section

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : OperationParams}
  {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {Y : Finset (C.pi n ℓ.ord_le).Idx}
  {h𝒳 : ℓ.AreSmallOld P 𝒳} {𝔟 : BoundaryParams C G} {hL : 28 ≤ C.L}

omit [NeZero N] in
/-- The sites within `4a_h` of the centre of a contributing bond are sites of the domain near the
surface, and are farther than `a₀` from `𝒲₂`. -/
theorem AreSmallOld.siteNbhd_lbondCentre_subset (he : 1 ≤ 𝔟.eMc)
    (hY : ∀ X ∈ 𝒳, (X ∩ Y).Nonempty → X ⊆ Y) {c : LBond outerSeq[h𝒳, hL, 𝔟].toSeqDom}
    (hc : c ∈ ℓ.liftBonds P 𝒳 𝔟.eMc outerSeq[h𝒳, hL, 𝔟])
    (hcY : C.bondCells c.2.1 (c.1.2.2, DomainSeq.lbondSite _ c) ⊆ (C.pi n ℓ.ord_le).unionSites Y) :
    siteNbhd {DomainSeq.lbondCentre _ c} (4 * C.L ^ P.oldOrder n) ⊆
      ℓ.surfaceSites P 𝒳 Y 𝔟.eMc \ siteNbhd (ℓ.chainNbhd P 𝒳 2) 1 := fun z hz ↦ by
  have hzx : dinf z (DomainSeq.lbondCentre _ c) ≤ 4 * C.L ^ P.oldOrder n := by
    obtain ⟨y, hy, hzy⟩ := mem_siteNbhd.1 hz
    rwa [mem_singleton.1 hy] at hzy
  have hx₀ : DomainSeq.lbondCentre _ c ∈ C.bondCells c.2.1 (c.1.2.2, DomainSeq.lbondSite _ c) :=
    C.centre_mem_bondCells_left c.2.1 (c.1.2.2, DomainSeq.lbondSite _ c)
  have h28 := twentyEight_mul_pow_le_pow_eMc_mul_pow hL he (P.oldOrder n)
  have hpos : 0 < C.L ^ P.oldOrder n := pow_pos C.L_pos _
  have h9 := (h𝒳.mem_and_notMem_siteNbhd_of_mem_liftBonds hL 𝔟.M₁_le 𝔟.eMc_add_two_le he hc hx₀).1
  refine mem_sdiff.2 ⟨mem_inter.2 ⟨h𝒳.siteNbhd_subset_unionSites 𝔟 hL hY
    (mem_inter.2 ⟨hcY hx₀, h9⟩) (mem_siteNbhd.2 ⟨_, mem_singleton_self _, hzx.trans (by omega)⟩),
      ?_⟩, fun h ↦ hc.2.1 ?_⟩
  · obtain ⟨w, hw, hyw⟩ := mem_siteNbhd.1 hc.2.2
    exact mem_siteNbhd.2 ⟨w, hw, (dinf_triangle _ _ _).trans ((add_le_add hzx hyw).trans
      (by omega))⟩
  · obtain ⟨w, hw, hzw⟩ := mem_siteNbhd.1 h
    exact mem_siteNbhd.2 ⟨w, hw, (dinf_triangle _ _ _).trans ((add_le_add
      ((dinf_comm _ _).trans_le hzx) hzw).trans (by omega))⟩

end

/-- **The estimate of the lifts** (Core, the proof of `lem:cut-source-size`: "`R³‖μ‖_∞ ≤ Cr`"),
with numbers `C_μ` and `r₀` which depend on `L` and `G` only. -/
theorem exists_hasLiftEstimate (G : GaugeGroup N) [CompactSpace G.carrier] (L : ℕ) :
    ∃ Cμ ≥ (0 : ℝ), ∃ r₀ > (0 : ℝ), HasLiftEstimate G L Cμ r₀ := by
  rcases lt_or_ge L 28 with hL₀ | hL₀
  · refine ⟨0, le_rfl, 1, one_pos, ?_⟩
    intro C n ℓ P 𝒳 Y hCL h𝒳 𝔟 hL
    omega
  obtain ⟨r₀, hr₀, K, hK, H⟩ := exists_norm_bondLiftAdjoint_current_cast_le G (L := L) (by omega)
  refine ⟨K, hK.le, r₀, hr₀, ?_⟩
  intro C n ℓ P 𝒳 Y hCL h𝒳 𝔟 hL he hY β r V A hr hrr HA c hc hcY
  have hball := AreSmallOld.siteNbhd_lbondCentre_subset he hY hc hcY
  have hj : c.1.1 = P.oldOrder n := hc.1
  have h := H hCL _ 𝔟.hG c (U := expMul (C.spacing 0 : ℂ) A V) (A := A) hr hrr
  rw [hj] at h
  rw [AreSmallOld.pairLiftData, Set.indicator_of_mem hc]
  refine h (fun b hb ↦ ?_) (fun z hz i ↦ HA.mul_norm_le hr (mem_sdiff.1 (hball hz)).1 i)
    fun z hz i ↦ (sq_mul_norm_gradU_le_unitNorm (C.spacing_pos (P.oldOrder n)).le i).trans
      (HA.unitNorm_le z (hball hz))
  obtain ⟨hT, hW⟩ := mem_sdiff.1 (hball (siteNbhd_mono subset_rfl (by omega) (mem_bondsIn.1 hb).1))
  have hV := HA.eq_one b (fun h ↦ hW (subset_siteNbhd _ _ (mem_bondsIn.1 h).1)) hT
  simp only [expMul, hV, UX, moveC, oneC, Pi.smul_apply, smul_smul]

end Label

end CoreLean.WilsonLoop
