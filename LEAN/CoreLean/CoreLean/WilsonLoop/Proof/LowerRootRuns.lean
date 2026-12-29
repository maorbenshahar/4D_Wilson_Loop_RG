module

public import CoreLean.WilsonLoop.Core.ConstructionClassBackground
public import CoreLean.WilsonLoop.Proof.LowerRootRead
public import CoreLean.WilsonLoop.Proof.RegularNearSum
public import CoreLean.WilsonLoop.Proof.RunBackgroundConditions

/-!
# The lower readings at the minimiser roots of the runs

Core `prop:lower-scale-chain`, "The smoothness of the pairs", case (a), for the class of the
minimisers of a chain run (`ParameterConstants.ChainRunSetting.constructionNumbers`): the readings
of the first representatives have the data of `lem:base-smooth` with every given bound, uniformly
for small `γ`.  No condition on the numbers of the root remains.  By `def:evaluation-pairs`(i) its
plaquettes are at most `α_l ≤ K_b ε̄_l`, and its rows have the bounds `β_l ≤ 4C₃' ρ_{1,l}`; the
thresholds `ε̄_l` of the cascade and the radii `ρ_{1,l}` of the tube are coupling thresholds, which
tend to zero with `γ`.

## Main statements

* `ParameterConstants.TubeSetting.eventually_backgroundRadii_le`: the radii `ρ₀` and `ρ₁` of the
  constructions are small for small `γ`.
* `eventually_exists_le_plaquettes_minimiserRoot`: the plaquettes of the roots are small for small
  `γ`.
* `exists_eventually_baseRead_minimiserRoot`: the readings for radii `ρ₁` below a number which does
  not depend on `γ`.
* `exists_eventually_baseRead_minimiserRoot_tubeRadii`: the readings with the radii of the tube.

## References

Core `prop:lower-scale-chain`, `def:evaluation-pairs`(i), `prop:history-regular`(ii),
`eq:cascade-factor`, `lem:base-smooth`.
-/

@[expose] public section

noncomputable section

namespace CoreLean.WilsonLoop

open Filter Finset LatticeKappa

open scoped Matrix.Norms.L2Operator Topology

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

/-- **The radii of the sets of the constructions are small for small `γ`** (Core
`def:evaluation-pairs`, `prop:chain-membership`): the radii `ρ_{0,i}` and `ρ_{1,i}` are at most the
coupling thresholds `α₀`, `α₁` of the reference couplings, for all the choices of the numbers `f`,
`C_J` and `c_E` at once. -/
theorem ParameterConstants.TubeSetting.eventually_backgroundRadii_le {L : ℕ}
    (C : PreCouplingConstants L) {c₀ c₁ : ℝ} (h₀ : 0 < c₀) (h₁ : 0 < c₁) :
    C.EventuallyForallTubeSettings fun _ S ↦ ∀ {f CJ cE : ℝ} (hf : 1 ≤ f) (hJ : 1 ≤ CJ)
      (hc : 0 < cE) (i : ℕ), (S.backgroundRadii hf hJ hc).ρ₀ i ≤ c₀ ∧
        (S.backgroundRadii hf hJ hc).ρ₁ i ≤ c₁ := by
  refine (((eventually_couplingThreshold_ref C.Cα₀ C.q₀ (eventually_le_nhds h₀)).atConstants
    C).and ((eventually_couplingThreshold_ref C.Cα₁ C.q₁ (eventually_le_nhds h₁)).atConstants
      C)).mono fun γ hγ S h f CJ cE hf hJ hc i ↦ ⟨?_, ?_⟩
  · exact (div_le_self (S.couplingThreshold_ref_pos C.Cα₀_pos _ i).le hf).trans (h.1 i)
  · exact (div_le_self (S.couplingThreshold_ref_pos C.Cα₁_pos _ i).le hf).trans (h.2 i)

/-- The conditions on the plaquettes of a root hold for small numbers, at the numbers of
`thm:minimiser` (Core `prop:lower-scale-chain`, "for `γ` small"). -/
private theorem exists_forall_le_cut {L : ℕ} [NeZero L] {r : ℝ} (hr : G.IsLogRadius r)
    (K : MinimiserConstants G r L) (Kd : BackgroundFieldNumbers) (eMc : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ≤ δ, (L : ℝ) ^ 2 * x ≤ regAvgSmallConst G r L ∧
      2 * ((L : ℝ) ^ 2 * x) ≤ K.εStar Kd eMc ∧ 2 * (L : ℝ) ^ 2 * K.B₃ * x ≤ η := by
  have hL : (0 : ℝ) < L := by exact_mod_cast NeZero.pos L
  have h₁ := regAvgSmallConst_pos G hr.pos (NeZero.pos L)
  have h₂ := K.εStar_pos Kd eMc
  have hB := K.B₃_nonneg
  refine ⟨min (regAvgSmallConst G r L / L ^ 2) (min (K.εStar Kd eMc / (2 * L ^ 2))
    (η / (2 * L ^ 2 * (K.B₃ + 1)))), by positivity, fun x hx ↦ ⟨?_, ?_, ?_⟩⟩
  · exact (le_div_iff₀' (by positivity)).1 (hx.trans (min_le_left _ _))
  · rw [← mul_assoc]
    exact (le_div_iff₀' (by positivity)).1
      (hx.trans ((min_le_right _ _).trans (min_le_left _ _)))
  · rcases le_total x 0 with h | h
    · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) h).trans hη.le
    · refine le_trans ?_ ((le_div_iff₀' (by positivity)).1
        (hx.trans ((min_le_right _ _).trans (min_le_right _ _))))
      gcongr
      linarith

/-- **The plaquettes of the minimiser roots of the runs are small for small `γ`** (Core
`prop:lower-scale-chain`, case (a); `def:evaluation-pairs`(i): "`α_l ≤ K_b ε̄_l`"): for every
`η > 0`, uniformly for small `γ`, the plaquette number `α_l` of every admissible root of the run is
at most a number `x ≥ 0` which satisfies the conditions of `lem:layer-base`(i) and
`2L²B₃ x ≤ η`. -/
theorem eventually_exists_le_plaquettes_minimiserRoot {L : ℕ} [NeZero L]
    (C : PreCouplingConstants L) (P : ZeroCouplingSetting G L) (eMc : ℕ) (O : OldTestsConstants)
    (Hc : HistoryPlaquetteConstants) (b : ConstructionBounds) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ γ in 𝓝[>] (0 : ℝ), ∀ (hγ : C.IsSmallCoupling γ)
      (Z : (C.toParameterConstants γ hγ).ChainRunSetting G P eMc O Hc) (ρ : EvaluationRadii)
      {R : ℕ} [NeZero R] {d : MinimiserRoot (Z.constructionNumbers ρ b) R} {n m : ℕ}
      {ℓ : Label Z.setting.cubeSystem n} {X : Finset (Site Z.setting.cubeSystem.size)},
      d.IsAdmissible ℓ m X → ∀ l ≤ Z.k, ∃ x : ℝ, 0 ≤ x ∧ d.α l ≤ x ∧
        (L : ℝ) ^ 2 * x ≤ regAvgSmallConst G Z.runData.c.r L ∧
        2 * ((L : ℝ) ^ 2 * x) ≤ Z.runData.c.minimiser.εStar b.Kd Z.runData.c.eMc ∧
        2 * (L : ℝ) ^ 2 * Z.runData.c.minimiser.B₃ * x ≤ η := by
  obtain ⟨δ, hδ, hcut⟩ := exists_forall_le_cut P.isLogRadius P.K b.Kd eMc hη
  set B : ℝ := max (Hc.Kb P.K.B₃) 1
  have hB : 0 < B := zero_lt_one.trans_le (le_max_right _ _)
  have hsmall := ((tendsto_couplingThreshold (C.cascadeCoeff * C.A₀)
    (C.p₀ + C.cascadeExponent + 1)).const_mul B)
  rw [mul_zero] at hsmall
  filter_upwards [C.eventually_forall_chainRunSetting_ref P eMc O Hc
    (hsmall.eventually (eventually_le_nhds hδ))] with γ hsmall
  intro hγ Z ρ R _ d n m ℓ X h l hl
  -- the numbers of `thm:minimiser` of the run are those of the setting
  have hcut' := Z.hasPreCouplingNumbers.transport (hr := P.isLogRadius)
    (p := fun r _ K eMc _ ↦ ∀ x ≤ δ, (L : ℝ) ^ 2 * x ≤ regAvgSmallConst G r L ∧
      2 * ((L : ℝ) ^ 2 * x) ≤ K.εStar b.Kd eMc ∧ 2 * (L : ℝ) ^ 2 * K.B₃ * x ≤ η) hcut
  refine ⟨B * (C.toParameterConstants γ hγ).admissibleConstants.cascadeBackgroundThreshold L
    Z.setting.ref l, (mul_pos hB (AdmissibleConstants.cascadeBackgroundThreshold_pos C.odd_L.pos
      (Z.setting.ref_pos _) (Z.setting.ref_lt_one _))).le,
    (h.α_le _ hl).trans_eq (congrArg (B * ·) (Z.setting.εbar_stepNumbers Z.run.x _)), hcut' _ ?_⟩
  rw [show (C.toParameterConstants γ hγ).admissibleConstants.cascadeBackgroundThreshold L
    Z.setting.ref l = couplingThreshold (C.cascadeCoeff * C.A₀)
      (C.p₀ + C.cascadeExponent + 1) (Z.setting.ref l) from
    AdmissibleConstants.cascadeBackgroundThreshold_eq_couplingThreshold (Z.setting.ref_pos _)
      (Z.setting.ref_lt_one _)]
  exact hsmall hγ Z _

/-- **The lower readings at the minimiser roots of the runs** (Core `prop:lower-scale-chain`, case
(a); `def:evaluation-pairs`(i)): for a block size which is not too small, the numbers of
`thm:background-field` with its decay, and every `β_d < 1` and `t > 0` there is a `c > 0` such that
uniformly for small `γ` and for all radii with `ρ_{1,i} ≤ c`, `i ≤ k`, the following holds.  An
argument which reads on the cube `Q_*(□)` of a cell of a layer `j + 2 ≤ i ≤ m` the pair of the first
representative of a root of the class of the minimisers of the run at the order `m`, or its
transform by a gauge transformation with values in `G`, has the data of `lem:base-smooth` with the
bound `t`.  The set `X` of the root contains the sites within the distance `2a_{i-1}` of the
cube. -/
theorem exists_eventually_baseRead_minimiserRoot [ConnectedSpace G.carrier] {L : ℕ} [NeZero L]
    (hL : 16 ≤ L) :
    ∃ m₀ : ℕ, ∀ (C : PreCouplingConstants L), m₀ ≤ C.m → ∀ (P : ZeroCouplingSetting G L) (eMc : ℕ)
      (O : OldTestsConstants) (Hc : HistoryPlaquetteConstants) (b : ConstructionBounds),
      HasSupportMovedMinimiser P.K P.isLogRadius G.lieInput_of_compactSpace b.Kd →
      ∀ {C₀ : ℝ}, 0 ≤ C₀ →
      HasSupportFieldDecay P.K P.isLogRadius G.lieInput_of_compactSpace b.Kd C₀ →
      summationR1 L (1 / 2) (b.Kd.δ₂ / 2) ≤ ((L ^ eMc : ℕ) : ℝ) →
      ∀ {βd : ℝ}, βd < 1 → ∀ {t : ℝ}, 0 < t → ∃ c : ℝ, 0 < c ∧ ∀ᶠ γ in 𝓝[>] (0 : ℝ),
        ∀ (hγ : C.IsSmallCoupling γ)
          (Z : (C.toParameterConstants γ hγ).ChainRunSetting G P eMc O Hc) (ρ : EvaluationRadii),
          (∀ i ≤ Z.k, ρ.ρ₁ i ≤ c) →
        ∀ {R : ℕ} [NeZero R] {d : MinimiserRoot (Z.constructionNumbers ρ b) R} {n m : ℕ}
          {ℓ : Label Z.setting.cubeSystem n} {X : Finset (Site Z.setting.cubeSystem.size)},
          d.IsAdmissible ℓ m X →
        ∀ {j : ℕ} {hj : j ≤ Z.k} {q : (Z.setting.cubeSystem.pi j hj).Idx},
          j + 2 ≤ ℓ.cellLayer hj q → ℓ.cellLayer hj q ≤ m →
          siteNbhd (ℓ.lowerCellCube hj q) (2 * L ^ (ℓ.cellLayer hj q - 1)) ⊆ X →
        ∀ (u : Site Z.setting.cubeSystem.size → G.carrier) {Pe : Type*}
          {A : TermArgument N Z.setting.cubeSystem.size Pe},
          (A.pairOn (ℓ.lowerCellCube hj q)).EqOnInterior
            ((PairOn.ofCurrent (Z.scales.spacing 0) Z.runData.c.hG (ℓ.lowerCellCube hj q)
              d.firstRepresentative).gauge fun x ↦ u x) →
        ∀ β' ∈ Set.Ioc 0 βd, Nonempty (A.BaseRead (C := Z.setting.cubeSystem) Z.runData.c.hG
          (ℓ.lowerCellCube hj q) j (ℓ.cellLayer hj q) βd t β') := by
  obtain ⟨m₀, H⟩ := exists_baseRead_minimiserRoot (G := G) hL
  refine ⟨m₀, ?_⟩
  intro C hm₀ P eMc O Hc b hb C₀ hC₀ hdec hr1 βd hβd t ht
  obtain ⟨η, hη, H⟩ := H hβd ht hm₀
  set S : ℝ := 8 * C₀ * summationC1 L (1 / 2) (b.Kd.δ₂ / 2)
  have hC₃ : 0 < b.C₃' := zero_lt_one.trans_le b.one_le
  refine ⟨η / (4 * b.C₃' * (|S| + 1)), by positivity, ?_⟩
  filter_upwards [eventually_exists_le_plaquettes_minimiserRoot C P eMc O Hc b hη] with γ hplaq
  intro hγ Z ρ hρ R _ d n m ℓ X h j hj q hi him hX u Pe A hA β' hβ
  have hik : ℓ.cellLayer hj q - 1 ≤ Z.k :=
    (Nat.sub_le _ _).trans ((ℓ.topLayer_le _).trans ℓ.ord_le)
  -- the numbers of `thm:minimiser` of the run are those of the setting
  obtain ⟨hb', hdec'⟩ := Z.hasPreCouplingNumbers.transport
    (p := fun _ hr K _ _ ↦ HasSupportMovedMinimiser K hr Z.runData.c.hG b.Kd ∧
      HasSupportFieldDecay K hr Z.runData.c.hG b.Kd C₀) ⟨hb, hdec⟩
  obtain ⟨x, hx, hαx, h₁, h₂, h₃⟩ := hplaq hγ Z ρ h _ hik
  have hT : 32 * Z.setting.cubeSystem.M * Z.setting.cubeSystem.L ^ Z.setting.cubeSystem.k ≤
      Z.setting.cubeSystem.size := by
    have h : 32 * (Z.setting.cubeSystem.M : ℝ) * L ^ Z.setting.k ≤ Z.setting.cubeSystem.size :=
      (Z.admits.le_half_size le_rfl).trans (half_le_self (Nat.cast_nonneg _))
    exact_mod_cast h
  have hβ₁ := h.β_le (ℓ.cellLayer hj q - 1) (by omega)
  have hρ₀ := ρ.ρ₁_pos (ℓ.cellLayer hj q - 1)
  refine H (C := Z.setting.cubeSystem) rfl rfl hT (A := Z.constructionNumbers ρ b)
    Z.isMinimalOrbit hb' hC₀ hdec' ?_ h hi him hX hx hαx h₁ h₂ h₃
    (w := 4 * b.C₃' * ρ.ρ₁ (ℓ.cellLayer hj q - 1)) (by positivity) hβ₁ ?_ u hA β' hβ
  · exact hr1.trans_eq (congrArg (fun e : ℕ ↦ ((L ^ e : ℕ) : ℝ))
      Z.hasPreCouplingNumbers.eMc_eq.symm)
  · have h₄ := (le_div_iff₀' (by positivity)).1 (hρ _ hik)
    refine le_trans ?_ h₄
    calc S * (4 * b.C₃' * ρ.ρ₁ (ℓ.cellLayer hj q - 1))
        ≤ (|S| + 1) * (4 * b.C₃' * ρ.ρ₁ (ℓ.cellLayer hj q - 1)) := by
          gcongr
          linarith [le_abs_self S]
      _ = _ := by ring

/-- **The lower readings at the minimiser roots of the runs, with the radii of the tube** (Core
`prop:lower-scale-chain`, case (a); `prop:chain-membership`): the conclusion of
`exists_eventually_baseRead_minimiserRoot` holds uniformly for small `γ` at the radii
`TubeSetting.backgroundRadii` of the constructions, since they tend to zero with `γ`. -/
theorem exists_eventually_baseRead_minimiserRoot_tubeRadii [ConnectedSpace G.carrier] {L : ℕ}
    [NeZero L] (hL : 16 ≤ L) :
    ∃ m₀ : ℕ, ∀ (C : PreCouplingConstants L), m₀ ≤ C.m → ∀ (P : ZeroCouplingSetting G L) (eMc : ℕ)
      (O : OldTestsConstants) (Hc : HistoryPlaquetteConstants) (b : ConstructionBounds),
      HasSupportMovedMinimiser P.K P.isLogRadius G.lieInput_of_compactSpace b.Kd →
      ∀ {C₀ : ℝ}, 0 ≤ C₀ →
      HasSupportFieldDecay P.K P.isLogRadius G.lieInput_of_compactSpace b.Kd C₀ →
      summationR1 L (1 / 2) (b.Kd.δ₂ / 2) ≤ ((L ^ eMc : ℕ) : ℝ) →
      ∀ {βd : ℝ}, βd < 1 → ∀ {t : ℝ}, 0 < t → ∀ᶠ γ in 𝓝[>] (0 : ℝ),
        ∀ (hγ : C.IsSmallCoupling γ)
          (Z : (C.toParameterConstants γ hγ).ChainRunSetting G P eMc O Hc)
          {f CJ cE : ℝ} (hf : 1 ≤ f) (hJ : 1 ≤ CJ) (hc : 0 < cE),
        ∀ {R : ℕ} [NeZero R]
          {d : MinimiserRoot (Z.constructionNumbers (Z.setting.backgroundRadii hf hJ hc) b) R}
          {n m : ℕ} {ℓ : Label Z.setting.cubeSystem n}
          {X : Finset (Site Z.setting.cubeSystem.size)}, d.IsAdmissible ℓ m X →
        ∀ {j : ℕ} {hj : j ≤ Z.k} {q : (Z.setting.cubeSystem.pi j hj).Idx},
          j + 2 ≤ ℓ.cellLayer hj q → ℓ.cellLayer hj q ≤ m →
          siteNbhd (ℓ.lowerCellCube hj q) (2 * L ^ (ℓ.cellLayer hj q - 1)) ⊆ X →
        ∀ (u : Site Z.setting.cubeSystem.size → G.carrier) {Pe : Type*}
          {A : TermArgument N Z.setting.cubeSystem.size Pe},
          (A.pairOn (ℓ.lowerCellCube hj q)).EqOnInterior
            ((PairOn.ofCurrent (Z.scales.spacing 0) Z.runData.c.hG (ℓ.lowerCellCube hj q)
              d.firstRepresentative).gauge fun x ↦ u x) →
        ∀ β' ∈ Set.Ioc 0 βd, Nonempty (A.BaseRead (C := Z.setting.cubeSystem) Z.runData.c.hG
          (ℓ.lowerCellCube hj q) j (ℓ.cellLayer hj q) βd t β') := by
  obtain ⟨m₀, H⟩ := exists_eventually_baseRead_minimiserRoot (G := G) hL
  refine ⟨m₀, fun C hm₀ P eMc O Hc b hb C₀ hC₀ hdec hr1 βd hβd t ht ↦ ?_⟩
  obtain ⟨c, hc₀, H⟩ := H C hm₀ P eMc O Hc b hb hC₀ hdec hr1 hβd ht
  filter_upwards [H, ParameterConstants.TubeSetting.eventually_backgroundRadii_le C one_pos hc₀]
    with γ H h
  intro hγ Z f CJ cE hf hJ hc
  exact H hγ Z _ fun i _ ↦ (h hγ Z.setting hf hJ hc i).2

end CoreLean.WilsonLoop

end
