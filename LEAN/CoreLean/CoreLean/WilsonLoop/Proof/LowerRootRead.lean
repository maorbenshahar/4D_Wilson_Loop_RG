module

public import CoreLean.WilsonLoop.Core.ConstructionClassRoots
public import CoreLean.WilsonLoop.Core.LayerRepresentativeBase
public import CoreLean.WilsonLoop.Core.SupportFieldRestrict
public import CoreLean.WilsonLoop.Proof.LowerRootRegular

/-!
# The lower readings at the minimiser roots

Core `prop:lower-scale-chain`, "The smoothness of the pairs", case (a), at the first representative
`W₀ = e^{ia₀𝓗(𝔟_B)}U` of a minimiser root of `def:evaluation-pairs`(i): on the cube `Q_*(□)` of a
cell of the layer `i ≥ j + 2` the pair `(W₀, J(W₀))`, or its transform by a gauge transformation
with values in `G`, has the data of `lem:base-smooth` with any given bound.  The gauge of the cell
is that of `U`, whose plaquettes are small (`LowerRootRegular`), and the field `𝓗(𝔟_B)` has the
bounds of `eq:background-bounds` in the layers, in proportion to the numbers `β_l` of the class
(`eq:layer-weighted-data`).

## Main statements

* `exists_move_of_hasFormBounds_cell`: the bounds of `lem:base-smooth` on `Q_*(□)` for a form with
  small bounds of `eq:background-bounds` over a regular field.
* `MinimiserRoot.IsAdmissible.hasFormBounds_backgroundForm`: the bounds of the field of a root in
  the layers.
* `exists_baseRead_minimiserRoot`: the first representative of a root.
* `exists_baseRead_minimiserRoot_zero`: the case `B = 0`, the kind of the backgrounds, without the
  margin about the cube and without the decay of the background field.

## Implementation notes

* **The unit.**  The neighbourhood of `Q_*(□)` lies in the domain of the index `i - 1` and need not
  lie in that of the index `i`.  So all bounds are formed in the unit `a_{i-1}`; those in the unit
  `a_i` follow with a factor `2L³`, which the smallness of the numbers absorbs.
* **The margin.**  The Hölder bound of the first differences of `𝓗(𝔟_B)` on `Q_*(□)` uses the field
  at the sites within the distance `2a_{i-1}` of the cube.  The Core has the distance `M a_n` from
  the complement of the domain of the chain.

## References

Core `prop:lower-scale-chain`, `lem:base-smooth`, `def:evaluation-pairs`(i), `eq:background-bounds`,
`thm:background-field`(iv), `lem:layer-representative` ("The field in the layers").
-/

@[expose] public section

noncomputable section

namespace CoreLean.WilsonLoop

open LatticePaths Blocks Finset LatticeKappa WalkLocal

open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

/-- **A small form over a regular field on the cube of a cell** (Core `prop:lower-scale-chain`,
case (a); `lem:base-smooth`, `eq:background-bounds`): for a block size which is not too small and
every `s > 0` there is an `η > 0` such that a form `F` with the four bounds of
`eq:background-bounds` with the constant `η` in the unit `a_{i-1}` near `Q_*(□)`, over a gauge field
which agrees there with a field of `𝔘_W(η)` for a sequence of domains about the cell, has on
`Q_*(□)` the bounds of `lem:base-smooth` with the constant `s` in the unit `a_i` of the layer
`i ≥ j + 2` of the cell. -/
theorem exists_move_of_hasFormBounds_cell [ConnectedSpace G.carrier] (hG : G.LieInput) {L : ℕ}
    (hL : 16 ≤ L) :
    ∃ m₀ : ℕ, ∀ {βd : ℝ}, βd ∈ Set.Ioo (-1 : ℝ) 1 → ∀ {s : ℝ}, 0 < s → ∀ {eM : ℕ}, m₀ ≤ eM →
      ∃ η : ℝ, 0 < η ∧ ∀ {C : CubeSystem}, C.L = L → C.eM = eM → ∀ {n : ℕ} (ℓ : Label C n) {j : ℕ}
        {hj : j ≤ C.k} {b : (C.pi j hj).Idx}, j + 2 ≤ ℓ.cellLayer hj b →
      ∀ {e : ℕ} {he : e ≤ C.mT} {R : ℕ} [NeZero R] (D : DomainSeq C.toScales e he R),
        C.eM ≤ e → 27 ≤ R → siteBox ((C.pi j hj).centre b)
          (2 * (C.M * C.L ^ (ℓ.cellLayer hj b - 1))) ⊆ D.Ω (ℓ.cellLayer hj b - 1) →
      ∀ {W : Finset (Site C.size)}, D.Ω 1 ⊆ W →
      ∀ {U V : GField G C.size}, SupportField.restrict W V ∈ regularFields D W hG η →
        EqOnBondsIn (siteNbhd (ℓ.lowerCellCube hj b) (2 * C.L ^ (ℓ.cellLayer hj b - 1)))
          U.toConfig V.toConfig →
      ∀ {F : Form1 N C.size}, (∀ e ∈ bondsIn (ℓ.lowerCellCube hj b), F e.1 e.2 ∈ G.lieC) →
        (∀ z ∈ siteNbhd (ℓ.lowerCellCube hj b) (2 * C.L ^ (ℓ.cellLayer hj b - 1)),
          HasFormBounds U.toConfig F (C.spacing (ℓ.cellLayer hj b - 1)) η z) →
        BaseSmooth.Move hG (ℓ.lowerCellCube hj b) (C.spacing (ℓ.cellLayer hj b)) βd s U.toConfig F
          (expMul (C.spacing 0 : ℂ) F U.toConfig) := by
  obtain ⟨m₀, c, B₀, B', hc, hB₀, _, H⟩ :=
    exists_boxGauge_of_mem_regularFields (G := G) hG (L := L) (by omega)
  refine ⟨m₀, fun {βd} hβd {s} hs {eM} heM ↦ ?_⟩
  set M : ℝ := (L : ℝ) ^ eM with hM
  have hL₀ : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have hL₁ : (1 : ℝ) ≤ L := by exact_mod_cast (by omega : 1 ≤ L)
  have hM₀ : 0 < M := by positivity
  have hN : (1 : ℝ) ≤ Real.sqrt N := Real.one_le_sqrt.2 (by exact_mod_cast NeZero.one_le)
  have hcut : 0 < retainedVectorSchauderGaugeCutoff N := by
    unfold retainedVectorSchauderGaugeCutoff; positivity
  -- the constant of the base, in units of `η`
  set A₀ : ℝ := 3 * (B₀ * M) + L ^ 2 with hA₀
  have hA₁ : 1 ≤ A₀ := (one_le_pow₀ hL₁).trans (le_add_of_nonneg_left (by positivity))
  set K : ℝ := |referenceBaseConst N 1 ((1 + βd) / 2)| with hK
  have hη : 0 < min (min (c / M) (retainedVectorSchauderGaugeCutoff N / A₀))
      (min (1 / (512 * Real.sqrt N * (A₀ + 2))) (s / (2 * L ^ 3 * (K + 1) * (A₀ + 1)))) := by
    positivity
  refine ⟨_, hη, ?_⟩
  set η : ℝ := min (min (c / M) (retainedVectorSchauderGaugeCutoff N / A₀))
      (min (1 / (512 * Real.sqrt N * (A₀ + 2))) (s / (2 * L ^ 3 * (K + 1) * (A₀ + 1))))
  have hη₁ : M * η ≤ c := (le_div_iff₀' hM₀).1 ((min_le_left _ _).trans (min_le_left _ _))
  have hη₂ : A₀ * η ≤ retainedVectorSchauderGaugeCutoff N :=
    (le_div_iff₀' (by positivity)).1 ((min_le_left _ _).trans (min_le_right _ _))
  have hη₃ : 512 * Real.sqrt N * (A₀ + 2) * η ≤ 1 :=
    (le_div_iff₀' (by positivity)).1 ((min_le_right _ _).trans (min_le_left _ _))
  have hη₄ : 2 * L ^ 3 * (K + 1) * (A₀ + 1) * η ≤ s :=
    (le_div_iff₀' (by positivity)).1 ((min_le_right _ _).trans (min_le_right _ _))
  intro C hCL hCe n ℓ j hj b hi e he R _ D heD hR hD W hW U V hV hUV F hF hFb
  have hin : ℓ.cellLayer hj b ≤ n := ℓ.topLayer_le _
  have hnk := ℓ.ord_le
  have hρ := ℓ.four_mul_lowerCellCube_radius_le (hCL ▸ hL) hi
  obtain ⟨p, hp⟩ : ∃ p, ℓ.cellLayer hj b = p + 1 := ⟨ℓ.cellLayer hj b - 1, by omega⟩
  rw [hp, Nat.add_sub_cancel] at hD hUV hFb hρ
  have hpk : p ≤ C.k := by omega
  have hCM : (C.M : ℝ) = M := by rw [hM, ← hCL, ← hCe]; exact Nat.cast_pow _ _
  have hCL' : (C.L : ℝ) = L := by exact_mod_cast hCL
  have hM16 : 16 ≤ C.M :=
    (hCL ▸ hL : 16 ≤ C.L).trans (Nat.le_self_pow (by have := C.eM₂_add_two_le; omega) _)
  have hP : 1 ≤ C.L ^ p := Nat.pos_of_ne_zero (pow_ne_zero _ C.L_pos.ne')
  have hMP : 16 * C.L ^ p ≤ C.M * C.L ^ p := Nat.mul_le_mul_right _ hM16
  have hQD : ℓ.lowerCellCube hj b ⊆ D.Ω p := (siteBox_mono _ (by omega)).trans hD
  have hDW : D.Ω p ⊆ W := (D.Ω_anti (by omega : 1 ≤ p)).trans hW
  have hQ := subset_siteNbhd (ℓ.lowerCellCube hj b) (2 * C.L ^ p)
  have hsize : 2 * (C.M * C.L ^ p) ≤ C.size := by
    change 2 * (C.L ^ C.eM * C.L ^ p) ≤ 2 * C.L ^ (C.mT + C.k)
    rw [← pow_add]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right C.L_pos (by have := C.eM_le_mT; omega))
  -- the gauge of the unit about a site of the cube
  have hgauge (x) (hx : x ∈ ℓ.lowerCellCube hj b) : HasUnitGaugeOn G (C.spacing 0) (C.spacing p)
      U.toConfig (siteBox x (2 * C.L ^ p)) (3 * (B₀ * (C.M * η))) := by
    obtain ⟨x₀, hx₀⟩ := exists_box_eq_siteBox x (ρ := 2 * C.L ^ p + 2) (by omega)
    have hsub : siteNbhd (siteBox x (2 * C.L ^ p + 2)) (C.M * C.L ^ p) ⊆ D.Ω p := fun z hz ↦ by
      obtain ⟨y, hy, hzy⟩ := mem_siteNbhd.1 hz
      refine hD (mem_siteBox.2 ?_)
      have h₁ := mem_siteBox.1 hy
      have h₂ := mem_siteBox.1 hx
      have h₃ := dinf_triangle z y ((C.pi j hj).centre b)
      have h₄ := dinf_triangle y x ((C.pi j hj).centre b)
      omega
    obtain ⟨v, A, h⟩ := H (S := C.toScales) hCL D (M := C.M)
      (by rw [CubeSystem.M, hCL, hCe]; exact Nat.pow_le_pow_right (by omega) heM)
      (Nat.pow_le_pow_right C.L_pos heD) hR hpk (x₀ := x₀)
      (q := 2 * (2 * C.L ^ p + 2) + 1) (by omega) (by omega) (by omega) hW
      (by rw [hx₀]; exact subset_inter (hsub.trans hDW) hsub) hη.le (by rw [hCM]; exact hη₁) hV
    rw [hx₀] at h
    have hball : siteBox x (2 * C.L ^ p + 2) ⊆ W :=
      (subset_siteNbhd _ _).trans (hsub.trans hDW)
    refine (h.hasUnitGaugeOn (by positivity) fun y hy ↦ ?_).congr ?_
    · have hy' := mem_siteBox.1 hy
      have hs (z : Site C.size) (μ : Fin 4) : dinf (z + unit _ μ) x ≤ dinf z x + 1 :=
        (dinf_triangle _ z _).trans (by
          have := (dinf_comm (z + unit C.size μ) z).trans_le (dinf_self_add_unit z μ)
          omega)
      refine fun ν ↦ ⟨mem_bondsIn.2
        ⟨mem_siteBox.2 (hy'.trans (by omega)), mem_siteBox.2 ?_⟩,
          fun μ ↦ mem_bondsIn.2 ⟨mem_siteBox.2 ?_, mem_siteBox.2 ?_⟩⟩
      · exact (hs y ν).trans (by omega)
      · exact (hs y μ).trans (by omega)
      · exact (hs _ ν).trans ((Nat.add_le_add_right ((hs y μ).trans (Nat.succ_le_succ hy')) 1).trans
          (by omega))
    · have h₁ : siteBox x (2 * C.L ^ p) ⊆ siteNbhd (ℓ.lowerCellCube hj b) (2 * C.L ^ p) :=
        fun z hz ↦ mem_siteNbhd.2 ⟨x, hx, mem_siteBox.1 hz⟩
      exact (hUV.mono h₁).trans ((SupportField.eqOnBondsIn_toConfig_extend_restrict W V 1).symm.mono
        ((siteBox_mono _ (by omega)).trans hball))
  have hAη : 3 * (B₀ * (C.M * η)) ≤ A₀ * η := by
    rw [hCM, hA₀, add_mul]
    nlinarith [mul_nonneg (sq_nonneg (L : ℝ)) hη.le]
  have hηA : η ≤ A₀ * η := le_mul_of_one_le_left hη.le hA₁
  have key := BaseSmooth.move_of_hasFormBounds (U := U) (F := F) (t := A₀ * η) (τ := η)
    C.two_le_mT hpk hG (GaugeGroup.carrier_le_complexified G) hβd
    (fun x hx ↦ (hgauge x hx).mono hAη) (by positivity) hη₂ (fun y μ ν hne hy ↦ ?_)
    (fun e he ↦ ?_) hF hη.le hFb (le_trans (le_of_eq (by ring)) hη₃)
  · have hq := key.mul_unit U.isGField_toConfig (C.spacing_pos p) (q := C.L)
      (by rw [hCL']; exact hL₁) (mul_nonneg ?_ (by positivity)) ⟨hβd.1.le, hβd.2.le⟩
    · rw [hp, C.spacing_succ]
      refine hq.mono ?_ (mul_nonneg (Nat.cast_nonneg _) (C.spacing_pos p).le)
      refine le_trans ?_ hη₄
      rw [hCL']
      have h₁ : referenceBaseConst N 1 ((1 + βd) / 2) ≤ K + 1 := by
        rw [hK]; linarith [le_abs_self (referenceBaseConst N 1 ((1 + βd) / 2))]
      calc _ ≤ 2 * (L : ℝ) ^ 3 * ((K + 1) * (A₀ * η + η)) := by gcongr
        _ = _ := by ring
    · have := InteriorSchauder.CI_nonneg (β := (1 + βd) / 2) (by linarith [hβd.1])
        (by linarith [hβd.2])
      rw [referenceBaseConst]
      positivity
  · have hy' := hy.trans (hQD.trans hDW)
    have h₁ := D.plaqDev_extend_le_of_mem_plaqCorners (x := y) hG hη.le hV V
      (Nat.mul_pos (NeZero.pos R) (pow_pos C.L_pos _)) hne hy' (mem_plaqCorners_self ..)
    rw [SupportField.extend_restrict] at h₁
    have hsc : p ≤ D.toDomSeq.sc y :=
      (D.toDomSeq.mem_iff y p).1 (D.mem_toDomSeq_Ω.2 (hQD (hy (mem_plaqCorners_self ..))))
    have hpos := C.spacing_pos p
    have hs₀ := C.spacing_pos 0
    have h₂ : C.spacing 0 / D.spacingAt y ≤ C.spacing 0 / C.spacing p :=
      div_le_div_of_nonneg_left hs₀.le hpos (C.spacing_monotone hsc)
    have h₃ : plaqDev U (y, μ, ν) = plaqDev V (y, μ, ν) := by
      refine NNReal.eq ?_
      change CoreLean.hs _ = CoreLean.hs _
      rw [plaq_congr_of_bondsIn hUV (hy.trans hQ)]
    rw [h₃]
    refine h₁.trans ?_
    have h₄ : 0 ≤ C.spacing 0 / D.spacingAt y := (div_pos hs₀ (D.spacingAt_pos y)).le
    rw [hCL']
    gcongr
    exact le_add_of_nonneg_left (by positivity)
  · have he' := innerBondsIn_mono (hQD.trans hDW) he
    have hb := mem_bondsIn.1 (innerBondsIn_subset_bondsIn _ he)
    have h₁ := hV.2 p hpk e he' (mem_bondsIn.2 ⟨hQD hb.1, hQD hb.2⟩)
    rw [current_congr_of_eqOnBondsIn _ hG
        (SupportField.eqOnBondsIn_toConfig_extend_restrict W V 1) he',
      ← current_congr_of_eqOnBondsIn _ hG hUV (innerBondsIn_mono hQ he),
      le_div_iff₀' (pow_pos (C.spacing_pos p) 3)] at h₁
    exact h₁.trans hηA

section Root

variable {C : CubeSystem} {A : ConstructionNumbers C G} {R : ℕ} [NeZero R] {d : MinimiserRoot A R}
  {n m p : ℕ} {ℓ : Label C n} {X : Finset (Site C.size)}

/-- **The field of a minimiser root in the layers** (Core `lem:layer-representative`, "The field in
the layers"; `thm:background-field`(iv), `eq:layer-weighted-data`): at the sites of `X` in the
domain of the index `p ≤ m` of the label the form `𝓗(𝔟_B)` has the four bounds of
`eq:background-bounds` in the unit `a_p`, with a constant proportional to a bound `w` of `β_p`. -/
theorem MinimiserRoot.IsAdmissible.hasFormBounds_backgroundForm (h : d.IsAdmissible ℓ m X)
    (hK : A.K.IsMinimalOrbit A.boundary.hr A.boundary.hG)
    (hb : HasSupportMovedMinimiser A.K A.boundary.hr A.boundary.hG A.Kd) {C₀ : ℝ} (hC₀ : 0 ≤ C₀)
    (hdec : HasSupportFieldDecay A.K A.boundary.hr A.boundary.hG A.Kd C₀)
    (hr1 : summationR1 C.L (1 / 2) (A.Kd.δ₂ / 2) ≤ ((C.L ^ A.boundary.eMc : ℕ) : ℝ)) (hp : p ≤ m)
    {w : ℝ} (hw : 0 ≤ w) (hβw : d.β p ≤ w) {z : Site C.size} (hz : z ∈ X) (hzp : z ∈ ℓ.Ω p) :
    HasFormBounds d.U.toConfig (d.D.backgroundForm A.boundary.hG d.W.sites
      (Data.averages A.boundary.hr d.U) d.U (A.Kd.Cd * d.εB) A.Kd.B₆ d.B) (C.spacing p)
      (8 * C₀ * summationC1 C.L (1 / 2) (A.Kd.δ₂ / 2) * w) z := by
  have hf := A.K.fits_of_le rfl A.boundary.heMc A.compatible.R₂_mul_M₁_le (NeZero.pos R) h.block d.D
  have H := hK.minimiserHyp hf d.W
  have he := h.threshold.1.trans h.le_εB
  have hV := h.averages.mono h.le_εB
  have ha := hV.mono (A.Kd.le_of_Cd'_mul_le he h.small)
  have hmin : IsMinimal A.boundary.hr d.D d.W.sites A.boundary.hG A.K.a₀v
      (Data.averages A.boundary.hr d.U) (SupportField.restrict d.W.sites d.U) := by
    rw [DomainSeq.eq_axialMinimiser_averages H h.regular h.axial h.critical ha]
    exact H.isMinimal_axialMinimiser _ ha
  have hd := hdec d.D hf _ d.W (A.compatible.L_mul_R₂_mul_M₁_le.trans
    (Nat.pow_le_pow_right C.L_pos h.block)) h.separation _ _ d.εB he h.small hV hmin d.U rfl
  have hRMe : C.L ^ A.boundary.eMc ≤ R * C.L ^ d.e :=
    (Nat.pow_le_pow_right C.L_pos h.block).trans (Nat.le_mul_of_pos_left _ (NeZero.pos R))
  have hlayer : p ≤ d.D.toDomSeq.sc z := (le_min hp ((ℓ.toDomainSeq.toDomSeq.mem_iff z p).1
    (ℓ.toDomainSeq.mem_toDomSeq_Ω.2 hzp))).trans (h.layers z hz)
  exact hd.hasFormBounds_of_layerWeightedLE (β := fun _ ↦ w) (n := p) (Y := X)
    (h.isSupportBackgroundBase hK hb) A.Kd.δ₂_pos hC₀ (by have := H.two_mul_L_le; omega)
    (hr1.trans (by exact_mod_cast hRMe))
    ⟨h.rows, fun x hx ↦ ⟨(h.weighted x hx).1, fun i hi ↦ ((h.weighted x hx).2 i
      (hi.trans (min_le_min_right _ hp))).trans ((h.β_mono (Set.mem_Iic.2 ((hi.trans
        (min_le_left _ _)).trans hp)) (Set.mem_Iic.2 hp) (hi.trans (min_le_left _ _))).trans hβw)⟩⟩
    hw (fun _ _ ↦ le_rfl) hz le_rfl hlayer

end Root

/-- **The lower readings at a minimiser root** (Core `prop:lower-scale-chain`, case (a);
`def:evaluation-pairs`(i), `lem:base-smooth`): for a block size which is not too small and every
`t > 0` there is an `η > 0` with the following property.  Let a root of the class of the minimisers
with a function `B` with values in `𝔤^c` be admissible for the label at the order `m` on a set `X`,
and let `X` contain the sites within the distance `2a_{i-1}` of the cube `Q_*(□)` of a cell of a
layer `j + 2 ≤ i ≤ m`.  If the numbers `α_{i-1}` and `β_{i-1}` of the root are at most `a` and `w`,
and the multiples `2L²B₃ a` and `8C₀c₁ w` are at most `η`, then an argument which reads on `Q_*(□)`
the pair `(W₀, J(W₀))` of the first representative, or its transform by a gauge transformation with
values in `G`, has the data of `lem:base-smooth` with the bound `t`. -/
theorem exists_baseRead_minimiserRoot [ConnectedSpace G.carrier] {L : ℕ} (hL : 16 ≤ L) :
    ∃ m₀ : ℕ, ∀ {βd : ℝ}, βd < 1 → ∀ {t : ℝ}, 0 < t → ∀ {eM : ℕ}, m₀ ≤ eM → ∃ η : ℝ, 0 < η ∧
      ∀ {C : CubeSystem}, C.L = L → C.eM = eM → 32 * C.M * C.L ^ C.k ≤ C.size →
      ∀ {A : ConstructionNumbers C G}, A.K.IsMinimalOrbit A.boundary.hr A.boundary.hG →
        HasSupportMovedMinimiser A.K A.boundary.hr A.boundary.hG A.Kd → ∀ {C₀ : ℝ}, 0 ≤ C₀ →
        HasSupportFieldDecay A.K A.boundary.hr A.boundary.hG A.Kd C₀ →
        summationR1 C.L (1 / 2) (A.Kd.δ₂ / 2) ≤ ((C.L ^ A.boundary.eMc : ℕ) : ℝ) →
      ∀ {R : ℕ} [NeZero R] {d : MinimiserRoot A R} {n m : ℕ} {ℓ : Label C n}
        {X : Finset (Site C.size)}, d.IsAdmissible ℓ m X →
      ∀ {j : ℕ} {hj : j ≤ C.k} {b : (C.pi j hj).Idx}, j + 2 ≤ ℓ.cellLayer hj b →
        ℓ.cellLayer hj b ≤ m →
        siteNbhd (ℓ.lowerCellCube hj b) (2 * C.L ^ (ℓ.cellLayer hj b - 1)) ⊆ X →
      ∀ {a : ℝ}, 0 ≤ a → d.α (ℓ.cellLayer hj b - 1) ≤ a →
        (C.L : ℝ) ^ 2 * a ≤ regAvgSmallConst G A.boundary.r C.L →
        2 * ((C.L : ℝ) ^ 2 * a) ≤ A.K.εStar A.Kd A.boundary.eMc →
        2 * (C.L : ℝ) ^ 2 * A.K.B₃ * a ≤ η →
      ∀ {w : ℝ}, 0 ≤ w → d.β (ℓ.cellLayer hj b - 1) ≤ w →
        8 * C₀ * summationC1 C.L (1 / 2) (A.Kd.δ₂ / 2) * w ≤ η →
      ∀ (u : Site C.size → G.carrier) {Pe : Type*} {T : TermArgument N C.size Pe},
        (T.pairOn (ℓ.lowerCellCube hj b)).EqOnInterior
          ((PairOn.ofCurrent (C.spacing 0) A.boundary.hG (ℓ.lowerCellCube hj b)
            d.firstRepresentative).gauge fun x ↦ u x) →
      ∀ β' ∈ Set.Ioc 0 βd, Nonempty (T.BaseRead (C := C) A.boundary.hG (ℓ.lowerCellCube hj b) j
        (ℓ.cellLayer hj b) βd t β') := by
  have hG : G.LieInput := G.lieInput_of_compactSpace
  obtain ⟨m₁, H₁⟩ := exists_hasCurrentGauge_minimiserRoot (G := G) hG hL
  obtain ⟨m₂, H₂⟩ := exists_move_of_hasFormBounds_cell (G := G) hG hL
  refine ⟨max m₁ m₂, fun {βd} hβd {t} ht {eM} heM ↦ ?_⟩
  -- for `β_d ≤ 0` there is no exponent `β'`
  rcases le_or_gt βd 0 with hβ₀ | hβ₀
  · refine ⟨1, one_pos, ?_⟩
    intros
    rename_i hβ'
    exact absurd (hβ'.1.trans_le hβ'.2) hβ₀.not_gt
  obtain ⟨s, hs, hst⟩ := exists_base_smooth_le (G := G) hG ht
  obtain ⟨η₁, hη₁, H₁⟩ := H₁ hβd hs.1 ((le_max_left _ _).trans heM)
  obtain ⟨η₂, hη₂, H₂⟩ := H₂ (βd := βd) ⟨by linarith, hβd⟩ hs.1 ((le_max_right _ _).trans heM)
  refine ⟨min η₁ η₂, lt_min hη₁ hη₂, ?_⟩
  intro C hCL hCe hT A hK hb C₀ hC₀ hdec hr1 R _ d n m ℓ X h j hj b hi him hX a ha hαa hc hs' haη
    w hw hβw hwη u Pe T hA β' hβ
  have hQX : ℓ.lowerCellCube hj b ⊆ X := (subset_siteNbhd _ _).trans hX
  have hg := H₁ hCL hCe hK h hi him hQX ha hαa hc hs' (haη.trans (min_le_left _ _)) u β' hβ
  obtain ⟨e, he, S, _, D, W, V, heM', hS, hD, hW, hV, hUV⟩ :=
    h.exists_regularField hK hi him hQX ha hαa hc hs'
  have hbase := h.isSupportBackgroundBase hK hb
  have hmove := H₂ hCL hCe ℓ hi D heM' hS hD hW
    (regularFields_mono (haη.trans (min_le_right _ _)) hV) (hUV.mono hX)
    (F := d.D.backgroundForm A.boundary.hG d.W.sites (Data.averages A.boundary.hr d.U) d.U
      (A.Kd.Cd * d.εB) A.Kd.B₆ d.B) (fun e _ ↦ hbase.backgroundForm_mem_lieC h.rows e.1 e.2)
    fun z hz ↦ ((h.hasFormBounds_backgroundForm hK hb hC₀ hdec hr1 (by omega) hw hβw (hX hz)
      ?_).mono (C.spacing_pos _).le le_rfl (hwη.trans (min_le_right _ _)))
  · have hU (μ : Fin 4) (x : Site C.size) :
        d.U.toConfig.gauge (fun x ↦ (u x : (Matrix (Fin N) (Fin N) ℂ)ˣ)) μ x ∈ G.carrier :=
      G.carrier.mul_mem (G.carrier.mul_mem (u _).2 (d.U μ x).2) (G.carrier.inv_mem (u _).2)
    have hsm := hg.isSmoothPair (βd := βd) hU hs.1.le hβ
    rw [← C.spacing_div_spacing_eq_inv_pow (by omega)] at hsm
    refine TermArgument.baseRead_of_move_eqOnInterior (fun e _ ↦ hU e.1 e.2) (hA.trans ?_)
      (isGeodesicallyConvexAt_siteBox _ (Label.lowerCellCube_small (by omega) hT) _) hs hst hsm
      (hmove.gauge u)
    rw [← PairOn.ofCurrent_gauge_of_mem_carrier _ _ _ fun z ↦ (u z).2]
    rfl
  · refine Label.siteBox_centre_subset_Ω hi (mem_siteBox.2 ?_)
    obtain ⟨y, hy, hzy⟩ := mem_siteNbhd.1 hz
    have h₁ := mem_siteBox.1 hy
    have h₂ := ℓ.four_mul_lowerCellCube_radius_le (hCL ▸ hL) hi
    have h₃ : C.L ^ (ℓ.cellLayer hj b - 1) ≤ C.M * C.L ^ (ℓ.cellLayer hj b - 1) :=
      Nat.le_mul_of_pos_left _ (pow_pos C.L_pos _)
    have h₄ := dinf_triangle z y ((C.pi j hj).centre b)
    omega

/-- **The lower readings at a real minimiser root with `B = 0`** (Core `prop:lower-scale-chain`,
case (a); `def:evaluation-pairs`(i): "the backgrounds of the densities satisfy them with `B = 0`"):
as `exists_baseRead_minimiserRoot`, for the pair `(U, J(U))` of the base itself, for every set `X`
which contains the cube `Q_*(□)`, and without conditions on the background field. -/
theorem exists_baseRead_minimiserRoot_zero [ConnectedSpace G.carrier] {L : ℕ} (hL : 16 ≤ L) :
    ∃ m₀ : ℕ, ∀ {βd : ℝ}, βd < 1 → ∀ {t : ℝ}, 0 < t → ∀ {eM : ℕ}, m₀ ≤ eM → ∃ η : ℝ, 0 < η ∧
      ∀ {C : CubeSystem}, C.L = L → C.eM = eM → 32 * C.M * C.L ^ C.k ≤ C.size →
      ∀ {A : ConstructionNumbers C G}, A.K.IsMinimalOrbit A.boundary.hr A.boundary.hG →
      ∀ {R : ℕ} [NeZero R] {d : MinimiserRoot A R} {n m : ℕ} {ℓ : Label C n}
        {X : Finset (Site C.size)}, d.IsAdmissible ℓ m X → d.B = 0 →
      ∀ {j : ℕ} {hj : j ≤ C.k} {b : (C.pi j hj).Idx}, j + 2 ≤ ℓ.cellLayer hj b →
        ℓ.cellLayer hj b ≤ m → ℓ.lowerCellCube hj b ⊆ X →
      ∀ {a : ℝ}, 0 ≤ a → d.α (ℓ.cellLayer hj b - 1) ≤ a →
        (C.L : ℝ) ^ 2 * a ≤ regAvgSmallConst G A.boundary.r C.L →
        2 * ((C.L : ℝ) ^ 2 * a) ≤ A.K.εStar A.Kd A.boundary.eMc →
        2 * (C.L : ℝ) ^ 2 * A.K.B₃ * a ≤ η →
      ∀ (u : Site C.size → G.carrier) {Pe : Type*} {T : TermArgument N C.size Pe},
        (T.pairOn (ℓ.lowerCellCube hj b)).EqOnInterior
          ((PairOn.ofCurrent (C.spacing 0) A.boundary.hG (ℓ.lowerCellCube hj b)
            d.firstRepresentative).gauge fun x ↦ u x) →
      ∀ β' ∈ Set.Ioc 0 βd, Nonempty (T.BaseRead (C := C) A.boundary.hG (ℓ.lowerCellCube hj b) j
        (ℓ.cellLayer hj b) βd t β') := by
  have hG : G.LieInput := G.lieInput_of_compactSpace
  obtain ⟨m₀, H⟩ := exists_hasCurrentGauge_minimiserRoot (G := G) hG hL
  refine ⟨m₀, fun {βd} hβd {t} ht {eM} heM ↦ ?_⟩
  obtain ⟨s, hs, hst⟩ := exists_base_smooth_le (G := G) hG ht
  obtain ⟨η, hη, H⟩ := H hβd hs.1 heM
  refine ⟨η, hη, ?_⟩
  intro C hCL hCe hT A hK R _ d n m ℓ X h hB j hj b hi him hX a ha hαa hc hs' haη u Pe T hA β' hβ
  have hg := H hCL hCe hK h hi him hX ha hαa hc hs' haη u β' hβ
  have hU (μ : Fin 4) (x : Site C.size) :
      d.U.toConfig.gauge (fun x ↦ (u x : (Matrix (Fin N) (Fin N) ℂ)ˣ)) μ x ∈ G.carrier :=
    G.carrier.mul_mem (G.carrier.mul_mem (u _).2 (d.U μ x).2) (G.carrier.inv_mem (u _).2)
  have hsm := hg.isSmoothPair (βd := βd) hU hs.1.le hβ
  rw [← C.spacing_div_spacing_eq_inv_pow (by omega)] at hsm
  refine TermArgument.baseRead_of_eqOnInterior (fun e _ ↦ hU e.1 e.2) (hA.trans ?_)
    (isGeodesicallyConvexAt_siteBox _ (Label.lowerCellCube_small (by omega) hT) _) hs hst hsm
    (hg.norm_current_le (by omega) hs.1.le)
  rw [← PairOn.ofCurrent_gauge_of_mem_carrier _ _ _ fun z ↦ (u z).2, d.firstRepresentative_zero hB]

end CoreLean.WilsonLoop

end
